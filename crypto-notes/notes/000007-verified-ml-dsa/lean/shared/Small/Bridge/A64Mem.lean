import Small.Bridge.A64Base
/-! AArch64: loads and stores. -/
namespace Small.A64
open Bridge
open Isa Isa.Core
open Isa.A64 (Ins xLoc spLoc width Addr)

/-- sp is a multiple of 16. -/
theorem aligned {s σ} (h : Rel view s σ) (n nx ld) : ((Addr.eval.req n).map (E.eval (fun _ => 0) nx σ.reg ld)).all (· != 0) = true := by
  unfold Addr.eval.req; split
  · have e : σ.reg spLoc &&& 15 = 0 := by
      apply BitVec.eq_of_toNat_eq
      have : s.reg 31 % 16 = 0 := h.align
      rw [BitVec.toNat_and, ← Rel.sp h]; exact (Nat.and_two_pow_sub_one_eq_mod _ 4).trans this
    show [W.ofBool (σ.reg spLoc &&& 15 = 0)].all _ = true
    rw [e]; rfl
  · rfl
theorem base_xs {n n'} (h : xs n = some n') : ∃ l, Isa.A64.base n = some (.reg l) ∧ ∀ s σ, Rel view s σ → s.reg n' = (σ.reg l).toNat := by
  rcases xs_some.1 h with ⟨rfl, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨_, rfl, fun _ _ => Rel.sp⟩
  · exact ⟨xLoc n', by simp [Isa.A64.base, k.ne, k.1], fun _ _ r => Rel.x r k⟩
theorem address_eval {a a'} (h : address a = some a') : a.writes = false ∧ ∃ e n, a.eval = some (e, [], Addr.eval.req n) ∧
    ∀ s σ nx, Rel view s σ → (ev nx σ e).toNat = a'.at s := by
  unfold address at h
  split at h
  · rename_i n k
    split at h <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
    obtain ⟨n', hn, rfl⟩ := h
    obtain ⟨l, hl, v⟩ := base_xs hn
    refine ⟨rfl, _, n, by simp only [Addr.eval, hl]; rfl, fun s σ nx r => ?_⟩
    show (σ.reg l + BitVec.ofNat 64 k).toNat = (s.reg n' + 0 <<< 0 + k) % 2 ^ 64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, v s σ r, Nat.add_mod_mod]; rfl
  · rename_i n m k
    split at h <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq, x_some] at h
    obtain ⟨n', hn, m', ⟨hm, rfl⟩, rfl⟩ := h
    obtain ⟨l, hl, v⟩ := base_xs hn
    refine ⟨rfl, _, n, by simp only [Addr.eval, hl, rd_x hm, if_neg (Nat.not_lt.2 ‹k ≤ 4›)]; rfl, fun s σ nx r => ?_⟩
    have e : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt (by omega)
    show (σ.reg l + if (BitVec.ofNat 64 k).toNat < 64 then σ.reg (xLoc m') <<< (BitVec.ofNat 64 k).toNat else 0).toNat =
      (s.reg n' + s.reg m' <<< k + 0) % 2 ^ 64
    rw [e, if_pos (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, v s σ r, Rel.x r hm, Nat.add_mod_mod]; rfl
  · cases h

theorem Rel.store {s σ} (h : Rel view s σ) {a : W} {n v ws} (k : Holds (store s.mem a.toNat v n) (σ.mem.write a n ws)) :
    Rel view { s with mem := store s.mem a.toNat v n } { σ with mem := σ.mem.write a n ws } :=
  ⟨⟨h.size.1, by rw [size_store]; exact h.size.2⟩, h.reg, k, h.flag, h.align⟩
/-- The words ws hold the n low bytes of register d. -/
def Stores (n d : Nat) (ws : List E) : Prop := ∀ s σ nx, Rel view s σ → ∀ a : W, a.toNat + n ≤ s.mem.size →
  Holds (store s.mem a.toNat (s.reg d) n) (σ.mem.write a n (ws.map (ev nx σ)))
theorem stores_x {n t} (ht : X t) (hn : n ≤ 8) : Stores n t [(E.reg (xLoc t)).trunc (8 * n)] := fun s σ nx r a k =>
  r.holds.store8 r.size.2 hn k (by rw [eval_trunc _ _ _ _ _ _ (by omega), Nat.mod_mod, Rel.x r ht]; rfl)
theorem stores_q {t} (ht : Q t) : Stores 16 (32 + t) [Isa.A64.lane t 0, Isa.A64.lane t 1] := fun s σ nx r a k =>
  r.holds.store16 r.size.2 k (Rel.q r ht)

/-- The steps of the model with a load, and with a store. -/
theorem step_load {s σ} (r : Rel view s σ) (e n b sets nx u) :
    Micro.step { acc := some { addr := e, size := n, load := true }, sets := sets, require := Addr.eval.req b } (fun _ => 0) nx u σ =
      some (⟨setAll σ.reg (sets.map fun p => (p.1, E.eval (fun _ => 0) nx σ.reg (σ.mem.word (ev nx σ e) n) p.2)), σ.mem, nx⟩,
        ⟨σ.rip, ev nx σ e, n, false, []⟩) := by
  simp only [Micro.step, Nat.mod_one, aligned r, List.map_nil, List.append_nil]; rfl
theorem step_store {s σ} (r : Rel view s σ) (e n b w ws sets ls nx u) :
    Micro.step { acc := some { addr := e, size := n, store := w :: ws }, sets := sets, leaks := ls, require := Addr.eval.req b } (fun _ => 0) nx u σ =
      some (⟨setAll σ.reg (sets.map fun p => (p.1, ev nx σ p.2)), σ.mem.write (ev nx σ e) n ((w :: ws).map (ev nx σ)), nx⟩,
        ⟨σ.rip, ev nx σ e, n, true, ls.map (ev nx σ)⟩) := by
  simp only [Micro.step, Nat.mod_one, aligned r, List.map_nil, List.append_nil]; rfl

theorem size_le {n} (h : size n = true) : n ≤ 8 ∧ (n == 1 || n == 2 || n == 4 || n == 8) = true := by
  rcases of_decide_eq_true h with rfl | rfl | rfl | rfl <;> decide

/-- A load into register d, which is not sp. -/
theorem acts_get {a' e n b d sets} (he : ∀ s σ nx, Rel view s σ → (ev nx σ e).toNat = Adr.at s a') (hd : d < 64 ∧ d ≠ 31)
    (h : ∀ s σ nx (a : W), Rel view s σ → a.toNat + n ≤ s.mem.size →
      let L := List.map (fun p : Loc × E => (p.1, E.eval (fun _ => 0) nx σ.reg (σ.mem.word a n) p.2)) sets
      Rel view (s.set d (load s.mem a.toNat n)) ⟨setAll σ.reg L, σ.mem, nx⟩ ∧
        ∀ p ∈ L, p.1 ∈ Machine.a64.seen ∨ p.1 ∈ Machine.a64.upper ∧ p.2 = 0) :
    Acts { acc := some { addr := e, size := n, load := true }, sets := sets, require := Addr.eval.req b } (.get n d (.mem a')) := by
  intro R s σ nx t l u r w p g _
  simp only [Mop.run, Src.val, ← he s σ nx r] at g
  split at g <;> cases g
  have i := ‹inside .. = true›
  obtain ⟨x, y⟩ := h s σ nx _ r (w.read i)
  refine ⟨_, _, step_load r .., x, p, rfl, ?_, keeps_of rfl y⟩
  rw [Rel.reg_set r hd.1, if_neg hd.2.symm]
  simp [Machine.Rights.allow, i]
/-- A store. -/
theorem acts_put {a' e n b d w ws} (he : ∀ s σ nx, Rel view s σ → (ev nx σ e).toNat = Adr.at s a')
    (h : Stores n d (w :: ws)) :
    Acts { acc := some { addr := e, size := n, store := w :: ws }, require := Addr.eval.req b } (.put n a' d) := by
  intro R s σ nx t l u r w p g _
  simp only [Mop.run, ← he s σ nx r] at g
  split at g <;> cases g
  have i := ‹inside .. = true›
  have x := Rel.store r (h s σ nx r _ (w.write i))
  refine ⟨_, _, step_store r .., Rel.same x rfl rfl rfl rfl rfl, p, rfl, ?_, keeps_of (L := []) rfl nofun⟩
  simp [Machine.Rights.allow, i, State.reg]
/-- The address 16 bytes below sp. -/
abbrev below : E := .add (.reg spLoc) (.c (.ofInt 64 (-16)))
/-- A push of n bytes. -/
theorem acts_push {n d w ws} (hn : (if d < 32 then 8 else 16) = n) (x : Stores n d (w :: ws))
    (y : ∀ s σ nx, Rel view s σ → ∀ ip a,
      (Mop.push 31 16 d).shows ip [a, s.reg d] = ip :: a :: n :: 1 :: (w :: ws).map fun y => (ev nx σ y).toNat) :
    Acts { acc := some { addr := below, size := n, store := w :: ws }, sets := [(spLoc, below)], leaks := w :: ws, require := Addr.eval.req 32 }
      (.push 31 16 d) := by
  intro R s σ nx t l u r w p g _
  simp only [Mop.run, pushed, hn] at g
  split at g <;> cases g
  obtain ⟨k, i⟩ := ‹_ ∧ _›
  have n16 : n ≤ 16 := by split at hn <;> omega
  have n8 : 8 ≤ n := by split at hn <;> omega
  have al : s.reg 31 % 16 = 0 := r.align
  have e : (ev nx σ below).toNat = s.reg 31 - 16 := by
    have := (σ.reg spLoc).isLt
    rw [Rel.sp r] at k ⊢
    show (σ.reg spLoc + 18446744073709551600#64).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have b := w.stack i
  have z := Rel.store (Rel.setsp r (ev nx σ below) nx (by omega)) (x s σ nx r (ev nx σ below) (by omega))
  rw [e] at z
  refine ⟨_, _, step_store r .., z, p, ?_, ?_, keeps_of rfl fun p hp => ?_⟩
  · rw [y s σ nx r, Machine.words, e, List.map_map]; rfl
  · have : State.reg { s.set 31 (s.reg 31 - 16) with mem := store s.mem (s.reg 31 - 16) (s.reg d) n } 31 = s.reg 31 - 16 :=
      (Rel.reg_set r (by omega) _ 31).trans (if_pos rfl)
    rw [this, Machine.Rights.allow]
    simp only [e, show s.reg 31 - (s.reg 31 - 16) = 16 by omega, if_pos (show s.reg 31 - 16 < s.reg 31 by omega), i, n16, n8, Nat.le_refl, and_self, decide_true]
  · cases List.mem_singleton.1 hp; exact .inl seen_sp

theorem push_x {t} (ht : X t) :
    Does view (ins (.st 8 t (.pre 32 (-16)))) (.push 31 16 t) := by
  have := ht.1
  refine (acts_push (if_pos (by omega)) (stores_x ht (Nat.le_refl 8)) fun s σ nx r ip a => ?_).does ?_
  · rw [Mop.shows, if_pos (by omega), Rel.x r ht]; rfl
  · sem_simp [ht.ne, rd_x ht, Isa.A64.storeFrom, Addr.eval, Addr.base, Isa.A64.base, E.trunc]; rfl
theorem push_q {t} (ht : Q t) :
    Does view (ins (.vstr 16 t (.pre 32 (-16)))) (.push 31 16 (32 + t)) := by
  refine (acts_push (if_neg (by omega)) (stores_q ht) fun s σ nx r ip a => ?_).does ?_
  · have := (σ.reg (.v t 0)).isLt
    rw [Mop.shows, if_neg (by omega), Rel.q r ht, wide]
    show ip :: [a, 16, 1, _ % _, _ / _] = [ip, a, 16, 1, (σ.reg (.v t 0)).toNat, (σ.reg (.v t 1)).toNat]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    congr 6 <;> omega
  · sem_simp [Nat.not_le.2 ht.1, Isa.A64.storeFrom, Addr.eval, Isa.A64.base]; rfl
theorem pop_x {t} (ht : X t) :
    Does view (ins (.ld 8 false true t (.post 32 16))) (.pop 31 16 t) := by
  let L := [(spLoc, E.add (.reg spLoc) (.c 16)), (xLoc t, .m 0)]
  refine Acts.does (μ := { acc := some { addr := .reg spLoc, size := 8, load := true }, sets := L, require := Addr.eval.req 32 }) ?_ ?_
  · intro R s σ nx t' l u r w p g mv
    simp only [Mop.run, popped] at g
    split at g <;> cases g
    rename_i i
    have := ht.1
    have al : s.reg 31 % 16 = 0 := r.align
    have b := w.stack i
    have sz := r.size.2
    have sp := Rel.sp r
    have e : (σ.reg spLoc + 16).toNat = s.reg 31 + 16 := by rw [BitVec.toNat_add, ← sp]; exact Nat.mod_eq_of_lt (by omega : _ + 16 < _)
    have r' := Rel.setsp r (σ.reg spLoc + 16) nx (by omega)
    have z := Rel.setx r' ht (σ.mem.word (σ.reg spLoc) 8 0) nx
    rw [r.holds.word (by omega) (by omega), e, ← sp] at z
    rw [e] at r'
    have f : ((s.set 31 (s.reg 31 + 16)).set t (load s.mem (s.reg 31) 8)).reg 31 = s.reg 31 + 16 := by
      rw [Rel.reg_set r' (by omega), if_neg (by omega), Rel.reg_set r (by omega), if_pos rfl]
    refine ⟨_, _, step_load r .., z, p, by rw [sp]; rfl, ?_, keeps_of rfl fun p hp => ?_⟩
    · have top : s.reg 31 + 16 ≤ R.stack.1 + R.stack.2 := by simp [Machine.inside] at i; exact i.2
      rw [f, Machine.Rights.allow, if_neg (by omega)]
      simp only [Nat.add_sub_cancel_left, i, top, show (ev nx σ (.reg spLoc)).toNat = s.reg 31 from sp.symm]
      exact decide_eq_true ⟨.inr trivial, .inr (decide_eq_true (.inr ⟨trivial, by omega, trivial⟩))⟩
    · simp only [L, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact .inl seen_sp
      · exact .inl (seen_x t ht.1 ht.2)
  · sem_simp [ht.ne, wr_x ht, Isa.A64.loadInto, Addr.eval, Addr.base, Isa.A64.base, E.trunc, List.filter, bne, L]
theorem ldr {n sf t a a'} (hn : size n = true ∧ (n = 8 → sf = true)) (ht : X t) (ha : address a = some a') :
    Does view (ins (.ld n false sf t a)) (.get n t (.mem a')) := by
  obtain ⟨w, e, b, he, v⟩ := address_eval ha
  obtain ⟨n8, ok⟩ := size_le hn.1
  have := ht.1
  refine (acts_get (b := b) (sets := [(xLoc t, .m 0)]) v (by omega) fun s σ nx a r k => ⟨?_, fun p hp => ?_⟩).does ?_
  · have z := Rel.setx r ht (σ.mem.word a n 0) nx
    rwa [r.holds.word n8 k] at z
  · cases List.mem_singleton.1 hp; exact .inl (seen_x t ht.1 ht.2)
  · sem_simp [ht.ne, wr_x ht, Isa.A64.loadInto, he, w, ok, E.trunc, List.filter, bne, eq_true hn.2]
theorem str {n t a a'} (hn : size n = true) (ht : X t) (ha : address a = some a') :
    Does view (ins (.st n t a)) (.put n a' t) := by
  obtain ⟨w, e, b, he, v⟩ := address_eval ha
  obtain ⟨n8, ok⟩ := size_le hn
  refine (acts_put (b := b) v (stores_x ht n8)).does ?_
  sem_simp [ht.ne, rd_x ht, Isa.A64.storeFrom, he, w, ok]
theorem ldr_q {t a a'} (ht : Q t) (ha : address a = some a') :
    Does view (ins (.vldr 16 t a)) (.get 16 (32 + t) (.mem a')) := by
  obtain ⟨_, e, b, he, v⟩ := address_eval ha
  obtain ⟨v0, v1, v2, v3⟩ := seen_v t ht.1 ht.2
  have := ht.1
  refine (acts_get (b := b) (sets := Isa.A64.vset t 128 .m) v (by omega) fun s σ nx a r k => ⟨?_, fun p hp => ?_⟩).does ?_
  · have z := Rel.setq r ht (σ.mem.word a 16 0) (σ.mem.word a 16 1) nx
    rwa [r.holds.word16 k] at z
  · have hp : p ∈ [(Loc.v t 0, _), (Loc.v t 1, _), (Loc.v t 2, 0), (Loc.v t 3, 0)] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact .inl v0
    · exact .inl v1
    · exact .inr ⟨v2, rfl⟩
    · exact .inr ⟨v3, rfl⟩
  · sem_simp [Nat.not_le.2 ht.1, he]
theorem ldr_low {n t a a'} (hn : n = 1 ∨ n = 2 ∨ n = 4) (ht : Q t) (ha : address a = some a') :
    Does view (ins (.vldr n t a)) (.get n (32 + t) (.mem a')) := by
  obtain ⟨_, e, b, he, v⟩ := address_eval ha
  obtain ⟨v0, v1, v2, v3⟩ := seen_v t ht.1 ht.2
  have := ht.1
  refine (acts_get (b := b) (sets := Isa.A64.vset t 64 .m) v (by omega) fun s σ nx a r k => ⟨?_, fun p hp => ?_⟩).does ?_
  · have z := Rel.setq r ht (σ.mem.word a n 0) 0 nx
    rwa [r.holds.word (by omega) k] at z
  · have hp : p ∈ [(Loc.v t 0, _), (Loc.v t 1, _), (Loc.v t 2, 0), (Loc.v t 3, 0)] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact .inl v0
    · exact .inl v1
    · exact .inr ⟨v2, rfl⟩
    · exact .inr ⟨v3, rfl⟩
  · rcases hn with rfl | rfl | rfl <;> sem_simp [Nat.not_le.2 ht.1, he] <;> rfl
theorem str_q {t a a'} (ht : Q t) (ha : address a = some a') :
    Does view (ins (.vstr 16 t a)) (.put 16 a' (32 + t)) := by
  obtain ⟨_, e, b, he, v⟩ := address_eval ha
  refine (acts_put (b := b) v (stores_q ht)).does ?_
  sem_simp [Nat.not_le.2 ht.1, Isa.A64.storeFrom, he]

end Small.A64
