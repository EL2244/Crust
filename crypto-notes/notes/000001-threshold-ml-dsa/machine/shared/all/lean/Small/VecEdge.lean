import Small.VecBase
/-! Before and after a loop in lanes: spreading values, adding lanes, events. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir
variable {E : Env} {enter : Fn → Nat → Ir.St → Out} {fp frame n : Nat} {σ σ' σ'' : Ir.St} {w : W}

theorem skip_turns (u : List (List Nat)) (κ : Unit → Tr) : Turns (K.skip u.length κ) (u.map .leak) [] (κ ()) := by
  unfold K.skip
  generalize 0 = j
  induction u generalizing j with
  | nil => exact .refl _
  | cons l u ih => exact Turns.get_leak (k := fun _ => K.rep _ u.length (j + 1) κ) l (ih (j + 1))
theorem puts_turns (l : List Nat) (κ : Unit → Tr) : Turns (K.puts l κ) [] (leaks1 l) (κ ()) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact ih.put [a]
theorem noLeak_leaks1 (l : List Nat) : noLeak (leaks1 l) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem number_length (l : List Nat) : ∀ n, (number l n).length = l.length := by
  induction l with
  | nil => intro _; rfl
  | cons y l ih => intro n; simp [number, ih]
theorem number_mem {l : List Nat} : ∀ {n y a}, (y, a) ∈ number l n → y ∈ l ∧ n ≤ a ∧ a + 2 ≤ n + 2 * l.length := by
  induction l with
  | nil => nofun
  | cons z l ih =>
    intro n y a h
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨List.mem_cons_self, Nat.le_refl _, by simp only [List.length_cons]; omega⟩
    · obtain ⟨p, q, r⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ p, by omega, by simp only [List.length_cons]; omega⟩
theorem lookup_mem {m : VMap} {y a : Nat} (h : m.lookup y = some a) : (y, a) ∈ m := by
  induction m with
  | nil => cases h
  | cons p m ih =>
    obtain ⟨z, b⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [beq_iff_eq.1 e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem number_inj {l : List Nat} : ∀ {n y z a}, (y, a) ∈ number l n → (z, a) ∈ number l n → y = z := by
  induction l with
  | nil => nofun
  | cons x l ih =>
    intro n y z a h h'
    rcases List.mem_cons.1 h with h | h <;> rcases List.mem_cons.1 h' with h' | h'
    · cases h; cases h'; rfl
    · cases h; have := (number_mem h').2.1; omega
    · cases h'; have := (number_mem h).2.1; omega
    · exact ih h h'
theorem number_lookup {l : List Nat} {y : Nat} (h : y ∈ l) : ∀ n, ∃ a, (number l n).lookup y = some a := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    intro n
    rw [number, List.lookup_cons]
    split
    · exact ⟨_, rfl⟩
    · rename_i e
      exact ih ((List.mem_cons.1 h).resolve_left (by simpa using e)) _
theorem number_none {l : List Nat} {y n : Nat} (h : y ∉ l) : (number l n).lookup y = none := by
  cases e : (number l n).lookup y with
  | none => rfl
  | some a => exact absurd (number_mem (lookup_mem e)).1 h

/-- Code for each pair that writes only its two variables. -/
theorem each_sound {f : Nat → Nat → Code} {P : Nat → Nat → Prop} {n0 : Nat} (l : List Nat) : ∀ {n σ1}, n0 ≤ n → Same n0 σ σ1 →
    (∀ y ∈ l, ∀ a σ1, n0 ≤ a → Same n0 σ σ1 → ∃ σ2, exec E enter fp frame (f y a) σ1 = some ([], false, σ2) ∧ Same a σ1 σ2 ∧ P y (σ2.var a)) →
    ∃ σ2, exec E enter fp frame (each f (number l n)) σ1 = some ([], false, σ2) ∧ Same n σ1 σ2 ∧ ∀ y a, (y, a) ∈ number l n → P y (σ2.var a) := by
  induction l with
  | nil => intro n σ1 _ _ _; exact ⟨σ1, exec_skip, .refl _ _, nofun⟩
  | cons y l ih =>
    intro n σ1 hn h1 h
    obtain ⟨σ2, a1, a2, a3⟩ := h y List.mem_cons_self n σ1 hn h1
    obtain ⟨σ3, b1, b2, b3⟩ := ih (n := n + 2) (by omega) (h1.trans a2 hn) fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨σ3, exec_seq a1 b1, a2.trans b2 (by omega), fun z a hz => ?_⟩
    rcases List.mem_cons.1 hz with hz | hz
    · cases hz; rw [b2.var _ (by omega)]; exact a3
    · exact b3 z a hz
theorem spread_sound {a : Nat} {o : Opd} (ho : o.val σ < w.lim) :
    ∃ σ2, exec E enter fp frame (spread w a o) σ = some ([], false, σ2) ∧ Same a σ σ2 ∧ ∀ l < LN w, lane w.bits l (σ2.var a) = o.val σ := by
  unfold spread
  split
  · subst w
    refine ⟨_, exec_seq exec_mul exec_dup, (Same.set (by omega)).trans (.set (Nat.le_refl _)) (Nat.le_refl _),
      fun l hl => ?_⟩
    have : o.val σ < 2 ^ 16 := ho
    rw [var_set_same, var_set_same, show o.val σ % 2 ^ 32 * (Opd.val σ (.lit 65537) % 2 ^ 32) % 2 ^ 32 % 2 ^ 32 = o.val σ * 65537 by
      rw [show Opd.val σ (.lit 65537) % 2 ^ 32 = 65537 from rfl]; omega]
    exact lane_splat16 this hl
  split
  · subst w
    refine ⟨_, exec_seq exec_mul exec_dup, (Same.set (by omega)).trans (.set (Nat.le_refl _)) (Nat.le_refl _),
      fun l hl => ?_⟩
    have : o.val σ < 2 ^ 8 := ho
    rw [var_set_same, var_set_same, show o.val σ % 2 ^ 32 * (Opd.val σ (.lit 16843009) % 2 ^ 32) % 2 ^ 32 % 2 ^ 32 = o.val σ * 16843009 by
      rw [show Opd.val σ (.lit 16843009) % 2 ^ 32 = 16843009 from rfl]; omega]
    exact lane_splat8 this hl
  · refine ⟨_, exec_seq (exec_mov _ _) exec_dup, (Same.set (by omega)).trans (.set (Nat.le_refl _)) (Nat.le_refl _),
      fun l hl => ?_⟩
    rw [lim_eq] at ho
    rw [var_set_same, var_set_same, Nat.mod_eq_of_lt ho, LN_bits]
    exact lane_splat ho hl

/-- Memory has changed at most in the 16 bytes from a on. -/
structure Scr (a : Nat) (s s' : Ir.St) : Prop where
  size : s'.mem.size = s.mem.size
  mem : ∀ b, ¬(a ≤ b ∧ b < a + 16) → rd s'.mem b = rd s.mem b
  read : s'.read = s.read
  write : s'.write = s.write
  done : s'.done = s.done
theorem Scr.trans {a : Nat} (h : Scr a σ σ') (h' : Scr a σ' σ'') : Scr a σ σ'' :=
  ⟨h'.size.trans h.size, fun b k => (h'.mem b k).trans (h.mem b k), h'.read.trans h.read, h'.write.trans h.write, h'.done.trans h.done⟩
theorem Kept.scr {G a} (h : Kept G n σ σ') : Scr a σ σ' := ⟨by rw [h.mem], fun _ _ => by rw [h.mem], h.read, h.write, h.done⟩
theorem gather_sound {scr y t : Nat} (hy : y ≠ t) (hi : inside σ.write (fp + scr) 16 = true) (k : Nat) (hk : k ≤ LN w) :
    ∃ σ2, exec E enter fp frame (gather w scr y t k) σ = some (leaks1 ((List.range k).map fun l => fp + scr + l <<< sh w), false, σ2) ∧
      Same 0 σ σ2 ∧ (∀ z, z ≠ y → z ≠ t → σ2.var z = σ.var z) ∧
      σ2.var y % 2 ^ w.bits = (σ.var y + sumTo (fun l => load σ.mem (fp + scr + nb w * l) (nb w)) k) % 2 ^ w.bits := by
  induction k with
  | zero => exact ⟨σ, exec_skip, .refl _ _, fun _ _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨σ2, a1, a2, a4, a3⟩ := ih (by omega)
    have e := LN_nb w
    have b : nb w * (k + 1) ≤ nb w * LN w := Nat.mul_le_mul_left _ hk
    have at_ : Ref.at fp σ2 ⟨none, none, 0, scr + k <<< sh w⟩ = fp + scr + k <<< sh w := by simp only [Ref.at, Option.elim]; omega
    have c1 := exec_get (E := E) (enter := enter) (frame := frame) (k := nb w) (v := t) at_ (inside_right (by
      rw [a2.write]; exact inside_sub hi (Nat.le_add_right _ _) (by rw [shl_sh, Nat.mul_comm k]; rw [Nat.mul_succ] at b; omega)))
    refine ⟨_, (exec_seq a1 (exec_seq c1 exec_add)).trans (by rw [List.range_succ, List.map_append, leaks1_append]; rfl),
      a2.trans ((Same.set (Nat.zero_le _)).trans (.set (Nat.zero_le _)) (Nat.le_refl _)) (Nat.le_refl _),
      fun z p q => ((var_set_ne _ _ p).trans (var_set_ne _ _ q)).trans (a4 z p q), ?_⟩
    rw [var_set_same, sumTo, ← Nat.add_assoc, Nat.add_mod (σ.var y + _), ← a3, ← Nat.add_mod, a2.mem, shl_sh, Nat.mul_comm k]
    simp only [Opd.val, var_set_same, var_set_ne _ _ hy]
    generalize load σ.mem _ _ = q
    generalize σ2.var y = r
    cases w <;> simp only [W.bits] <;> omega
theorem total_sound {scr y v : Nat} (hy : y ≠ v + 1) (hi : inside σ.write (fp + scr) 16 = true) (hs : fp + scr + 16 ≤ σ.mem.size) :
    ∃ σ2, exec E enter fp frame (total w scr y v) σ =
        some (leaks1 ((fp + scr) :: (List.range (16 / nb w)).map fun l => fp + scr + l <<< sh w), false, σ2) ∧ Scr (fp + scr) σ σ2 ∧
      (∀ z, z ≠ y → z ≠ v + 1 → σ2.var z = σ.var z) ∧
      σ2.var y = (σ.var y + sumTo (fun l => lane w.bits l (σ.var v)) (LN w)) % 2 ^ w.bits := by
  have at_ : Ref.at fp σ ⟨none, none, 0, scr⟩ = fp + scr := by simp only [Ref.at, Option.elim]; omega
  have c1 := exec_put (E := E) (enter := enter) (frame := frame) (o := .var v) at_ hi
  have lanes : ∀ l < LN w, load (store σ.mem (fp + scr) (σ.var v) 16) (fp + scr + nb w * l) (nb w) = lane w.bits l (σ.var v) := fun l hl => by
    rw [bits_nb, ← load_store_lane (m := σ.mem) (a := fp + scr) (by rw [LN_nb]; exact hs) hl, LN_nb]
  have out : ∀ b, ¬(fp + scr ≤ b ∧ b < fp + scr + 16) → rd (store σ.mem (fp + scr) (σ.var v) 16) b = rd σ.mem b :=
    fun b hb => rd_store_out (by omega)
  have size : (store σ.mem (fp + scr) (σ.var v) 16).size = σ.mem.size := size_store
  rw [Opd.val] at c1
  generalize store σ.mem (fp + scr) (σ.var v) 16 = M at c1 lanes out size
  obtain ⟨σ2, a1, a2, a4, a3⟩ := gather_sound (E := E) (enter := enter) (frame := frame) (w := w) (σ := { σ with mem := M }) hy hi (LN w) (Nat.le_refl _)
  refine ⟨σ2.set y (σ2.var y % 2 ^ (8 * nb w)), (exec_seq c1 (exec_seq a1 exec_low)).trans (by rw [List.append_nil]; rfl),
    ⟨(congrArg Array.size a2.mem).trans size, fun b hb => (congrArg (rd · b) a2.mem).trans (out b hb), a2.read, a2.write, a2.done⟩,
    fun z p q => (var_set_ne _ _ p).trans (a4 z p q), ?_⟩
  rw [var_set_same, ← bits_nb, a3, sumTo_congr lanes]

theorem rounds_step {f : Ir.St → Out} {test : Ir.St → Bool} {t u : Events} (h : f σ = some (t, false, σ')) (ht : test σ' = true)
    (h' : rounds f test n σ' = some (u, false, σ'')) : rounds f test (n + 1) σ = some (t ++ u, false, σ'') := by
  simp only [rounds, h, Out.andThen, ht, if_true, h', Option.map_some]
theorem rounds_last {f : Ir.St → Out} {test : Ir.St → Bool} {t : Events} (h : f σ = some (t, false, σ')) (ht : test σ' = false) :
    rounds f test 1 σ = some (t, false, σ') := by
  simp only [rounds, h, Out.andThen, ht, Bool.false_eq_true, if_false, if_true, Option.map_some, List.append_nil]

end Small.Vec
