import Sponge.PermDef
/-! The run of the permutation in the intermediate form. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {π : Sponge.St → Sponge.St} {E : Env} {enter : Fn → Nat → Ir.St → Out} {fp frame : Nat}

theorem num_lt (l : List (Fin 256)) : l.foldr (fun b a => b.val + 256 * a) 0 < 2 ^ (8 * l.length) := by
  induction l with
  | nil => exact Nat.one_pos
  | cons b l ih => have := b.isLt; rw [List.foldr_cons, List.length_cons, pow_succ8]; omega
theorem num_byte (l : List (Fin 256)) (i : Nat) (h : i < l.length) :
    l.foldr (fun b a => b.val + 256 * a) 0 / 256 ^ i % 256 = l[i].val := by
  induction l generalizing i with
  | nil => cases h
  | cons b l ih =>
    have := b.isLt
    rw [List.foldr_cons]
    cases i with
    | zero => simp only [Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]; omega
    | succ i =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, show ∀ a, (b.val + 256 * a) / 256 = a from fun a => by omega]
      exact ih i (Nat.lt_of_succ_lt_succ h)
theorem number_lt (x : Sponge.St) : number x < 2 ^ 1600 := by
  have := num_lt (List.ofFn x)
  rwa [List.length_ofFn] at this
theorem number_byte (x : Sponge.St) (i : Fin 200) : number x / 256 ^ i.val % 256 = (x i).val := by
  rw [number, num_byte _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
theorem number_inj {x y : Sponge.St} (h : number x = number y) : x = y :=
  funext fun i => Fin.ext (by rw [← number_byte, ← number_byte, h])
/-- The state at address a. -/
def stateAt (m : Array Nat) (a : Nat) : Sponge.St := fun j => .ofNat 256 (rd m (a + j))
theorem load_number (m : Array Nat) (a : Nat) : load m a 200 = number (stateAt m a) :=
  load_of_bytes (fun j hj => by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    exact (number_byte (stateAt m a) ⟨j, hj⟩).symm) (number_lt _)

def addIf (w c v : Nat) : Code :=
  .seq (.ins (.alu .xor w 4 (.var 2) (.lit c))) (.seq (.ins (.alu .add (w + 1) 4 (.var 4) (.lit (2 ^ w - 1))))
    (.seq (.ins (.alu .mulh (w + 1) 4 (.var 4) (.lit 2))) (.seq (.ins (.alu .xor w 4 (.var 4) (.lit 1)))
      (.seq (.ins (.alu .mul w 4 (.var 4) (.lit v))) (.ins (.alu .add w 3 (.var 3) (.var 4)))))))
theorem permAt_eq (x : Sponge.St) : permAt π x = addIf 1600 (number x) (number (π x)) := rfl
theorem exec_quiet {op : Alu} {w d : Nat} {a b : Opd} (s : Ir.St) (h : loud w op = false) :
    exec E enter fp frame (.ins (.alu op w d a b)) s = some ([], false, s.set d (op.eval w (a.val s % 2 ^ w) (b.val s % 2 ^ w))) := by
  rw [Ir.exec]
  have : ¬(op = .div ∧ b.val s % 2 ^ w = 0) := fun e => by rw [e.1] at h; cases h
  simp only [Ins.run, this, if_false, Ins.loud, h]; rfl
theorem is_zero {B t : Nat} (h : t < B) (h2 : 2 ≤ B) :
    (t % (B * 2) + (B - 1) % (B * 2)) % (B * 2) % (B * 2) * (2 % (B * 2)) / (B * 2) = if t = 0 then 0 else 1 := by
  rw [Nat.mod_eq_of_lt (show t < B * 2 by omega), Nat.mod_eq_of_lt (show B - 1 < B * 2 by omega), Nat.mod_mod,
    Nat.mod_eq_of_lt (show t + (B - 1) < B * 2 by omega), Nat.mod_eq_of_lt (show 2 < B * 2 by omega)]
  split
  · exact Nat.div_eq_of_lt (by omega)
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
/-- All but variables 3 and 4 stay. -/
structure Rest (s s' : Ir.St) : Prop where
  mem : s'.mem = s.mem
  read : s'.read = s.read
  write : s'.write = s.write
  done : s'.done = s.done
  var : ∀ y < 3, s'.var y = s.var y
theorem exec_addIf {w c v : Nat} (hw : 64 < w) (s : Ir.St) (hc : c < 2 ^ w) (hx : s.var 2 < 2 ^ w)
    (hv : s.var 3 + (if s.var 2 = c then v else 0) < 2 ^ w) (hv' : v < 2 ^ w) :
    ∃ s', exec E enter fp frame (addIf w c v) s = some ([], false, s') ∧ Rest s s' ∧ s'.var 3 = s.var 3 + if s.var 2 = c then v else 0 := by
  have n1 : loud (w + 1) .mulh = false := by simp [loud]; omega
  have n2 : loud w .mul = false := by simp [loud]; omega
  refine ⟨_, exec_seq (exec_quiet s rfl) (exec_seq (exec_quiet _ rfl) (exec_seq (exec_quiet _ n1) (exec_seq (exec_quiet _ rfl)
    (exec_seq (exec_quiet _ n2) (exec_quiet _ rfl))))), ⟨rfl, rfl, rfl, rfl, fun y hy => ?_⟩, ?_⟩
  · simp only [var_set_ne _ _ (show y ≠ 3 by omega), var_set_ne _ _ (show y ≠ 4 by omega)]
  · have two : 2 ≤ 2 ^ w := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 1 ≤ w by omega) : 2 ^ 1 ≤ 2 ^ w)
    simp only [var_set_same, var_set_ne _ _ (show 3 ≠ 4 by omega), Opd.val, Alu.eval, Nat.pow_succ]
    generalize hB : 2 ^ w = B at *
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hc, is_zero (hB ▸ Nat.xor_lt_two_pow (hB ▸ hx) (hB ▸ hc)) two, Nat.mod_eq_of_lt hv',
      Nat.mod_eq_of_lt (show 1 < B by omega)]
    by_cases e : s.var 2 = c
    · simp only [e, if_true, Nat.xor_self] at hv ⊢
      rw [Nat.zero_mod, Nat.zero_xor, Nat.mod_eq_of_lt (show 1 < B by omega), Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hv',
        Nat.mod_eq_of_lt (show s.var 3 < B by omega), Nat.mod_eq_of_lt hv]
    · have : s.var 2 ^^^ c ≠ 0 := fun z => e (by
        have := congrArg (· ^^^ c) z
        simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using this)
      simp only [e, this, if_false] at hv ⊢
      rw [Nat.mod_eq_of_lt (show 1 < B by omega), Nat.xor_self, Nat.zero_mod, Nat.zero_mul, Nat.zero_mod, Nat.zero_mod, Nat.add_zero,
        Nat.mod_mod, Nat.mod_eq_of_lt (show s.var 3 < B from hv), Nat.add_zero]
open Classical in
theorem exec_fold (y : Sponge.St) : ∀ (L : List Sponge.St) (s : Ir.St), L.Nodup → s.var 2 = number y → s.var 3 < 2 ^ 1600 →
    (y ∈ L → s.var 3 = 0) → ∃ s', exec E enter fp frame (L.foldr (fun x => .seq (permAt π x)) .skip) s = some ([], false, s') ∧ Rest s s' ∧
      s'.var 3 = s.var 3 + if y ∈ L then number (π y) else 0
  | [], s, _, _, _, _ => ⟨s, by rw [List.foldr_nil, Ir.exec], ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, by simp⟩
  | x :: L, s, hn, h2, h3, h0 => by
    rw [List.nodup_cons] at hn
    have lt : s.var 3 + (if s.var 2 = number x then number (π x) else 0) < 2 ^ 1600 := by
      split
      · rename_i e
        rw [h0 (by rw [number_inj (h2.symm.trans e)]; exact List.mem_cons_self), Nat.zero_add]; exact number_lt _
      · exact h3
    obtain ⟨s1, e1, r1, v1⟩ := exec_addIf (E := E) (enter := enter) (fp := fp) (frame := frame) (by decide) s (number_lt x)
      (h2 ▸ number_lt y) lt (number_lt _)
    obtain ⟨s2, e2, r2, v2⟩ := exec_fold y L s1 hn.2 ((r1.var 2 (by decide)).trans h2) (v1 ▸ lt) fun hy => by
      rw [v1, h0 (List.mem_cons_of_mem _ hy), if_neg fun e => hn.1 (by rw [← number_inj (h2.symm.trans e)]; exact hy)]
    refine ⟨s2, by rw [List.foldr_cons, permAt_eq]; exact exec_seq e1 e2, ⟨r2.mem.trans r1.mem, r2.read.trans r1.read,
      r2.write.trans r1.write, r2.done.trans r1.done, fun z hz => (r2.var z hz).trans (r1.var z hz)⟩, ?_⟩
    rw [v2, v1, h2]
    by_cases e : y = x
    · subst e; simp [hn.1]
    · have : number y ≠ number x := fun z => e (number_inj z)
      simp [e, this]

theorem exec_none {a b : Code} {s s' : Ir.St} {t} (h : exec E enter fp frame a s = some (t, false, s'))
    (h' : exec E enter fp frame b s' = none) : exec E enter fp frame (.seq a b) s = none := by
  rw [Ir.exec, h, Out.andThen, h']; rfl
/-- The run of the body. -/
theorem perm_exec {io a : Nat} (s : Ir.St) (h0 : s.var 0 = io) (h1 : s.var 1 = a) :
    (inside s.write a 200 = false → exec E enter fp frame (permFn π).body s = none) ∧ (inside s.write a 200 = true →
      ∃ s', exec E enter fp frame (permFn π).body s = some ([.leak [io % 2 ^ 64, 1], .leak [a], .leak [a]], false, s') ∧
        s'.mem = store s.mem a (number (π (stateAt s.mem a))) 200 ∧ s'.read = s.read ∧ s'.write = s.write ∧ s'.done = s.done) := by
  have e0 : ∃ v, exec E enter fp frame (.ins (.alu .div 64 3 (.var 0) (.lit 1))) s = some ([.leak [io % 2 ^ 64, 1]], false, s.set 3 v) :=
    ⟨_, by rw [Ir.exec, ← h0]; rfl⟩
  obtain ⟨v, e0⟩ := e0
  have at_ : ∀ u : Ir.St, u.var 1 = a → Ref.at fp u ⟨some 1, none, 0, 0⟩ = a := fun u h => by simp [Ref.at, h]
  have a1 : (s.set 3 v).var 1 = a := (var_set_ne _ _ (by decide)).trans h1
  by_cases g : inside (s.read ++ s.write) a 200 = true
  · have e1 := exec_get (E := E) (enter := enter) (fp := fp) (frame := frame) (y := 2) (r := ⟨some 1, none, 0, 0⟩) (s := s.set 3 v) (k := 200)
      (by rw [at_ _ a1]; exact g)
    rw [at_ _ a1, show (s.set 3 v).mem = s.mem from rfl, load_number] at e1
    generalize hy : stateAt s.mem a = y at e1 ⊢
    have e2 : exec E enter fp frame (.ins (.mov 3 (.lit 0))) ((s.set 3 v).set 2 (number y)) =
        some ([], false, ((s.set 3 v).set 2 (number y)).set 3 0) := by rw [Ir.exec]; rfl
    obtain ⟨s3, e3, r3, v3⟩ := exec_fold (π := π) (E := E) (enter := enter) (fp := fp) (frame := frame) y (MM.univ _)
      (((s.set 3 v).set 2 (number y)).set 3 0) MM.nodup_univ ((var_set_ne _ _ (by decide)).trans (var_set_same ..))
      (by rw [var_set_same]; exact Nat.two_pow_pos _) fun _ => var_set_same ..
    rw [var_set_same, if_pos (MM.mem_univ y), Nat.zero_add] at v3
    have a3 : s3.var 1 = a := (r3.var 1 (by decide)).trans ((var_set_ne _ _ (by decide)).trans ((var_set_ne _ _ (by decide)).trans a1))
    have w3 : s3.write = s.write := r3.write
    refine ⟨fun n => exec_none e0 (exec_none e1 (exec_none e2 (exec_none e3 ?_))), fun p => ?_⟩
    · rw [Ir.exec]; simp only [Ins.run, at_ _ a3, w3, n]; rfl
    · have e4 := exec_put (E := E) (enter := enter) (fp := fp) (frame := frame) (q := ⟨some 1, none, 0, 0⟩) (o := .var 3) (s := s3) (k := 200)
        (by rw [at_ _ a3, w3]; exact p)
      rw [at_ _ a3] at e4
      refine ⟨_, exec_seq e0 (exec_seq e1 (exec_seq e2 (exec_seq e3 e4))), ?_, r3.read, w3, r3.done⟩
      have : Opd.val s3 (.var 3) = number (π y) := v3
      have m3 : s3.mem = s.mem := r3.mem
      rw [this, m3]
  · refine ⟨fun _ => exec_none e0 ?_, fun p => absurd (inside_right p) g⟩
    have : exec E enter fp frame (.ins (.get 200 2 ⟨some 1, none, 0, 0⟩)) (s.set 3 v) = none := by
      rw [Ir.exec]; simp only [Ins.run, at_ _ a1]; rw [if_neg (show ¬inside ((s.set 3 v).read ++ (s.set 3 v).write) a 200 = true from g)]; rfl
    rw [Ir.exec, this]; rfl
theorem rd_perm (m : Array Nat) (a : Nat) (y : Sponge.St) (x : Nat) :
    rd (store m a (number y) 200) x = rd (splice m a (.ofFn fun i => (y i).val)) x := by
  rw [rd_store, rd_splice, Array.size_ofFn]
  split
  · rename_i h
    rw [rd_of_lt (by rw [Array.size_ofFn]; omega), Array.getElem_ofFn]
    exact number_byte y ⟨x - a, by omega⟩
  · rfl
theorem permFn_run {dep io a : Nat} {s s' : Ir.St} {t b} (hv : s.var = Ir.bind [0, 1] [io, a])
    (h : run E dep (permFn π) fp s = some (t, b, s')) : b = false ∧ t = [.leak [io % 2 ^ 64, 1], .leak [a], .leak [a]] ∧ inside s.write a 200 = true ∧
      s'.done = s.done ∧ s'.mem.size = s.mem.size ∧ ∀ x, rd s'.mem x =
        rd (splice s.mem a (.ofFn fun i => (π (fun j => .ofNat 256 (rd s.mem (a + j))) i).val)) x := by
  cases dep with
  | zero => cases h
  | succ dep =>
    rw [run] at h
    obtain ⟨k1, k2⟩ := perm_exec (π := π) (E := E) (enter := run E dep) (fp := fp) (frame := (permFn π).frame) (io := io) (a := a) s
      (by rw [hv]; rfl) (by rw [hv]; rfl)
    cases g : inside s.write a 200
    · rw [k1 g] at h; cases h
    · obtain ⟨u, e, m1, -, -, m2⟩ := k2 g
      rw [e] at h; cases h
      exact ⟨rfl, rfl, rfl, m2, by rw [m1, size_store], fun x => by rw [m1]; exact rd_perm ..⟩
end Small
