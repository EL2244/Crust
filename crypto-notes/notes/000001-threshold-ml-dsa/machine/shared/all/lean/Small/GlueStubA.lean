import Small.GlueSeg
/-! The stub up to its call. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

/-- The registers around the call: spv in sp, lr in register 30. -/
def rho (T : Target) (k : Nat) (v : Nat → Nat) (caller vs : List Nat) (fp sp spv lr r : Nat) : Nat :=
  if r = T.sp then spv else if r = T.fp then fp
  else if r = via T then caller.getD k 0 else if r = arg T 0 then caller.getD 0 0
  else if r ∈ T.args.take (arity k) then vs.getD (T.args.idxOf r) 0
  else if T.pushes ∧ r = 3 then sp else if T.pushes ∧ r = 10 then sp % 16 else if !T.pushes ∧ r = 30 then lr
  else if r ∈ T.free ++ T.own then 0 else v r
theorem stubRegs_eq (T k v caller vs fp sp next) : stubRegs T k v caller vs fp sp next = (if T.pushes then sp % 16 else fp) :: 0 ::
    (List.range 64).map (rho T k v caller vs fp sp (if T.pushes then sp / 16 * 16 - 8 else sp - 16) next) := rfl
def Fits (T : Target) (k : Nat) : Prop :=
  (via T ≠ T.sp ∧ via T < 32 ∧ via T ≠ T.fp ∧ via T ∉ spare T k ∧ via T ∈ T.free) ∧
  (∀ j < arity k, arg T j ≠ T.sp ∧ arg T j < 32 ∧ arg T j ≠ T.fp ∧ arg T j ≠ via T ∧ arg T j ∉ spare T k ∧ arg T j ∈ T.free ∧
    T.args.idxOf (arg T j) = j ∧ arg T j ∈ T.args.take (arity k) ∧ arg T j ≠ (if T.pushes then 3 else 30) ∧ arg T j ≠ 10) ∧
  (∀ r ∈ T.args.take (arity k), ∃ j < arity k, r = arg T j) ∧ (∀ r ∈ spare T k, r ≠ T.sp ∧ r < 64) ∧
  T.sp ∉ T.free ++ T.own ∧ T.fp ∉ T.free ++ T.own ∧ T.sp ≠ T.fp ∧ costs (stubIn T k 0 0 0 0) ≤ 80
instance (T : Target) (k : Nat) : Decidable (Fits T k) := by unfold Fits; infer_instance
theorem Two.fits {T : Target} (h : Two T) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 3) : Fits T k := by
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl <;> rcases this with rfl | rfl | rfl <;> decide
theorem Two.cases {T : Target} (h : Two T) :
    T.pushes = true ∧ T.sp = 4 ∧ T.fp = 15 ∧ 3 ∈ T.own ∧ 3 ∉ T.free ∧ 10 ∈ T.free ∧ 0 ∈ T.free ∨
    T.pushes = false ∧ T.sp = 31 ∧ T.fp = 28 ∧ 30 ∈ T.free ∧ 0 ∈ T.free := by
  rcases h with rfl | rfl
  · exact .inl (by decide)
  · exact .inr (by decide)
theorem stubIn_pats (T k io fp sp ra) : (stubIn T k io fp sp ra).map (·.1) = (stubIn T k 0 0 0 0).map (·.1) := by
  cases h : T.pushes <;> simp [stubIn, h, pushes, Function.comp_def]
theorem stubOut_pats (T k sp ok) : (stubOut T k sp ok).map (·.1) = (stubOut T k 0 1).map (·.1) := by
  cases h : T.pushes <;> by_cases e : k = 1 <;> simp [stubOut, h, e, pops, back]
theorem costs_pats {ps qs : List (Pat × List Nat)} (h : ps.map (·.1) = qs.map (·.1)) : costs ps = costs qs := by
  have : ∀ l : List (Pat × List Nat), costs l = ((l.map (·.1)).map Pat.cost).sum := fun l => by simp [costs, Function.comp_def]
  rw [this, this, h]

variable {c : Call} {N : Next} {m0 : Array Nat} {m : State} {Q : State → Prop}
theorem Tri.args (hN : Covers c N) (hL : Lay c m0.size) (d : Nat → Nat) {fp : Nat} (js : List Nat) (hf : m.reg c.T.fp = fp)
    (hd : ∀ j ∈ js, d j ≠ c.T.sp ∧ d j < 32 ∧ d j ≠ c.T.fp ∧ inside (c.rights.read ++ c.rights.write) (fp + (8 * j + 8)) 8 = true)
    (hi : ∀ i ∈ js, ∀ j ∈ js, d i = d j → i = j)
    (h : ∀ m' : State, m'.mem = m.mem → (∀ j ∈ js, m'.reg (d j) = Small.load m.mem (fp + (8 * j + 8)) 8) →
      (∀ r, (∀ j ∈ js, r ≠ d j) → m'.reg r = m.reg r) → Q m') :
    Tri c N m0 (js.map fun j => (.op (.get 8 (d j) (.mem (at0 c.T.fp (8 * j + 8)))), [fp + (8 * j + 8)])) m Q := by
  induction js generalizing m with
  | nil => exact .nil (h m rfl nofun fun _ _ => rfl)
  | cons j js ih =>
    obtain ⟨a1, a2, a3, a4⟩ := hd j List.mem_cons_self
    refine Tri.cons (Tri.load hN hL ⟨a1, a2⟩ (by rw [hf]) a4 fun m1 e1 _ e3 => ?_)
    refine ih (by rw [e3, if_neg a3.symm, hf]) (fun i hi => hd i (List.mem_cons_of_mem _ hi))
      (fun a x b y => hi a (List.mem_cons_of_mem _ x) b (List.mem_cons_of_mem _ y)) fun m2 f1 f2 f3 => h m2 (f1.trans e1) (fun i x => ?_) fun r x => ?_
    · by_cases y : i ∈ js
      · rw [f2 i y, e1]
      · obtain rfl : i = j := (List.mem_cons.1 x).resolve_right y
        rw [f3 _ fun a z e => y (hi _ x _ (List.mem_cons_of_mem _ z) e ▸ z), e3, if_pos rfl]
    · rw [f3 r fun a z => x a (List.mem_cons_of_mem _ z), e3, if_neg (x j List.mem_cons_self)]

/-- The loads and the clearing. -/
theorem Tri.core (hN : Covers c N) (hL : Lay c m0.size) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 3) (hF : Fits c.T k) {fp : Nat} {vs : List Nat}
    (hf : m.reg c.T.fp = fp) (hw : c.P.work ≤ fp ∧ fp + 40 ≤ c.P.work + c.work)
    (hv : ∀ j < arity k, Small.load m.mem (fp + 8 * j) 8 = vs.getD j 0) (h0 : vs.getD 0 0 = c.P.io)
    (hs : ∀ j < 4, Small.load m.mem (c.P.io + 8 * j) 8 = c.P.caller.getD j 0) {ps : List (Pat × List Nat)}
    (h : ∀ m' : State, m'.mem = m.mem → m'.reg (via c.T) = c.P.caller.getD k 0 → m'.reg (arg c.T 0) = c.P.caller.getD 0 0 →
      (∀ j < arity k, j ≠ 0 → m'.reg (arg c.T j) = vs.getD j 0) → (∀ r ∈ spare c.T k, m'.reg r = 0) →
      (∀ r, r ∉ spare c.T k → r ≠ via c.T → (∀ j < arity k, r ≠ arg c.T j) → m'.reg r = m.reg r) → Tri c N m0 ps m' Q) :
    Tri c N m0 ([(.op (.get 8 (via c.T) (.mem (at0 c.T.fp 0))), [fp]), (.op (.get 8 (arg c.T 0) (.mem (at0 (via c.T) 0))), [c.P.io]),
      (.op (.get 8 (via c.T) (.mem (at0 (via c.T) (8 * k)))), [c.P.io + 8 * k])] ++
      (((List.range (arity k - 1)).map fun j => (.op (.get 8 (arg c.T (j + 1)) (.mem (at0 c.T.fp (8 * j + 8)))), [fp + (8 * j + 8)])) ++
      (Small.wipes (spare c.T k) ++ ps))) m Q := by
  obtain ⟨⟨v1, v2, v3, v4, -⟩, fa, -, fs, -⟩ := hF
  have ar : 4 ≤ arity k ∧ arity k ≤ 5 := by unfold arity; split <;> omega
  have io : ∀ j < 4, inside (c.rights.read ++ c.rights.write) (c.P.io + 8 * j) 8 = true := fun j hj =>
    inside_left (inside_iff.2 ⟨(c.P.io, 32), by simp [Call.rights], by simp only; omega, by simp only; omega⟩)
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := fa 0 (by omega)
  refine Tri.cons (Tri.load hN hL ⟨v1, v2⟩ (by rw [hf]; rfl) (inside_right (inside_work hw.1 (by omega))) fun m1 e1 _ e3 => ?_)
  have r1 : m1.reg (via c.T) = c.P.io := by rw [e3, if_pos rfl, ← h0, ← hv 0 (by omega)]; rfl
  refine Tri.cons (Tri.load hN hL ⟨b1, b2⟩ (by rw [r1]; rfl) (io 0 (by omega)) fun m2 f1 _ f3 => ?_)
  refine Tri.cons (Tri.load hN hL ⟨v1, v2⟩ (by rw [f3, if_neg b4.symm, r1]) (io k (by omega)) fun m3 g1 _ g3 => ?_)
  rw [List.append_eq, List.nil_append]
  refine Tri.append (Tri.args hN hL (fun j => arg c.T (j + 1)) _ (by rw [g3, if_neg v3.symm, f3, if_neg b3.symm, e3, if_neg v3.symm, hf])
    (fun j hj => ?_) (fun i hi j hj e => ?_) fun m4 k1 k2 k3 => ?_)
  · have := List.mem_range.1 hj
    obtain ⟨a1, a2, a3, -⟩ := fa (j + 1) (by omega)
    exact ⟨a1, a2, a3, inside_right (inside_work (by omega) (by omega))⟩
  · have := List.mem_range.1 hi; have := List.mem_range.1 hj
    have x := (fa (i + 1) (by omega)).2.2.2.2.2.2.1
    have y := (fa (j + 1) (by omega)).2.2.2.2.2.2.1
    rw [e, y] at x; omega
  refine Tri.append (Tri.wipes hN _ fs fun m5 n1 n3 => ?_)
  have mm : m3.mem = m.mem := g1.trans (f1.trans e1)
  have ne : ∀ j ∈ List.range (arity k - 1), arg c.T 0 ≠ arg c.T (j + 1) := fun j hj e => by
    have := List.mem_range.1 hj
    have x := (fa 0 (by omega)).2.2.2.2.2.2.1
    have y := (fa (j + 1) (by omega)).2.2.2.2.2.2.1
    rw [e, y] at x; omega
  refine h m5 (n1.trans (k1.trans mm)) ?_ ?_ (fun j hj h0 => ?_) (fun r hr => by rw [n3, if_pos hr]) fun r x y z => ?_
  · rw [n3, if_neg v4, k3 _ fun j hj => (fa (j + 1) (by have := List.mem_range.1 hj; omega)).2.2.2.1.symm, g3, if_pos rfl, f1, e1, hs k (by omega)]
  · rw [n3, if_neg b5, k3 _ ne, g3, if_neg b4, f3, if_pos rfl, e1, ← hs 0 (by omega)]; rfl
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [n3, if_neg (fa _ hj).2.2.2.2.1, k2 j (List.mem_range.2 (by omega)), mm, ← hv _ hj]; rfl
  · rw [n3, if_neg x, k3 r fun j hj => z _ (by have := List.mem_range.1 hj; omega), g3, if_neg y, f3, if_neg (z 0 (by omega)), e3, if_neg y]

/-- The registers from pointwise facts. -/
theorem rho_of {T : Target} {k : Nat} (hF : Fits T k) {v : Nat → Nat} {caller vs : List Nat} {fp sp spv lr : Nat} {g : Nat → Nat}
    (h1 : g T.sp = spv) (h2 : g T.fp = fp) (h3 : g (via T) = caller.getD k 0) (h4 : g (arg T 0) = caller.getD 0 0)
    (h5 : ∀ j < arity k, j ≠ 0 → g (arg T j) = vs.getD j 0) (h6 : ∀ r ∈ spare T k, g r = 0)
    (h7 : T.pushes = true → g 3 = sp ∧ g 10 = sp % 16) (h8 : T.pushes = false → g 30 = lr)
    (h9 : ∀ r, r ∉ T.free ++ T.own → r ≠ T.sp → r ≠ T.fp → g r = v r) (r : Nat) : g r = rho T k v caller vs fp sp spv lr r := by
  obtain ⟨-, fa, ft, -⟩ := hF
  unfold rho
  split; · subst r; exact h1
  split; · subst r; exact h2
  split; · subst r; exact h3
  split; · subst r; exact h4
  split
  · rename_i a b
    obtain ⟨j, x, rfl⟩ := ft r b
    rw [(fa j x).2.2.2.2.2.2.1]; exact h5 j x fun e => a (by rw [e])
  split; · rename_i a; rw [a.2]; exact (h7 a.1).1
  split; · rename_i a; rw [a.2]; exact (h7 a.1).2
  split; · rename_i a; rw [a.2]; exact h8 (by simpa using a.1)
  split
  · rename_i a1 _ a2 a3 a4 a5 a6
    refine h6 r (List.mem_filter.2 ⟨a6, ?_⟩)
    cases p : T.pushes <;> simp_all
  · exact h9 r ‹_› ‹_› ‹_›

/-- The state before the call. -/
structure Before (c : Call) (k : Nat) (vs : List Nat) (fp sp ra : Nat) (m m1 : State) : Prop where
  mem : ∀ x, ¬(c.rights.stack.1 ≤ x ∧ x < sp) → rd m1.mem x = rd m.mem x
  flag : m1.flag = some (if c.T.pushes then sp % 16 else fp, 0)
  reg : ∀ r, m1.reg r = rho c.T k (rd c.P.regs) c.P.caller vs fp sp (if c.T.pushes then sp / 16 * 16 else sp - 16) ra r
  lr : c.T.pushes = false → Small.load m1.mem (sp - 16) 8 = ra

theorem stub_in (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 3) {fp sp ra : Nat} {vs : List Nat}
    (hf : m.reg c.T.fp = fp) (hp : m.reg c.T.sp = sp) (hw : c.P.work ≤ fp ∧ fp + 40 ≤ c.P.work + c.work)
    (hd : c.rights.stack.1 + 16 ≤ sp ∧ sp ≤ c.top ∧ sp % 8 = 0) (hr : c.T.pushes = false → m.reg 30 = ra)
    (ho : ∀ r, r ∉ c.T.free ++ c.T.own → r ≠ c.T.sp → r ≠ c.T.fp → m.reg r = rd c.P.regs r)
    (hv : ∀ j < arity k, Small.load m.mem (fp + 8 * j) 8 = vs.getD j 0) (h0 : vs.getD 0 0 = c.P.io)
    (hs : ∀ j < 4, Small.load m.mem (c.P.io + 8 * j) 8 = c.P.caller.getD j 0) :
    Tri c N m0 (stubIn c.T k c.P.io fp sp ra) m (Before c k vs fp sp ra m) := by
  have hF := hT.fits hk
  have ⟨⟨v1, _, v3, _, v5⟩, fa, _, fs, s1, s2, s3, _⟩ := hF
  have sub : ∀ r ∈ spare c.T k, r ∈ c.T.free ++ c.T.own := fun r hr => (List.mem_filter.1 hr).1
  have out : ∀ {m' m'' : State}, (∀ r, r ∉ spare c.T k → r ≠ via c.T → (∀ j < arity k, r ≠ arg c.T j) → m'.reg r = m''.reg r) →
      ∀ r, r ∉ c.T.free ++ c.T.own → m'.reg r = m''.reg r := fun h r x =>
    h r (fun y => x (sub r y)) (fun y => x (y ▸ List.mem_append_left _ v5))
      fun j y z => x (z ▸ List.mem_append_left _ (fa j y).2.2.2.2.2.1)
  have ar : 4 ≤ arity k ∧ arity k ≤ 5 := by unfold arity; split <;> omega
  have st := hL.stack
  have sz := hL.size
  unfold stubIn
  rcases hT.cases with ⟨p, e1, e2, t1, t2, t3, -⟩ | ⟨p, e1, e2, t1, -⟩
  · simp only [p, if_true, List.nil_append, List.append_assoc]
    refine Tri.core hN hL hk hF hf hw hv h0 hs fun m1 a1 a2 a3 a4 a5 a6 => ?_
    have vi : via c.T = 0 := by simp [via, p]
    have n3 : 3 ∉ spare c.T k ∧ 10 ∉ spare c.T k := by simp [spare, p]
    have na : ∀ j < arity k, arg c.T j ≠ 3 ∧ arg c.T j ≠ 10 := fun j x => by
      have := (fa j x).2.2.2.2.2.2.2.2; rwa [p] at this
    have q1 : m1.reg c.T.sp = sp := (out a6 _ s1).trans hp
    have l64 : sp % 2 ^ (8 * 8) = sp := Nat.mod_eq_of_lt (by omega)
    refine Tri.cons (Tri.set (d := 3) (v := sp) (f := m1.flag) hN (fun x => ?_) (by omega) (by show sp < 2 ^ 64; omega) fun m2 b1 _ b3 => ?_)
    · show some (State.set _ 3 (m1.reg c.T.sp % 2 ^ (8 * 8)), []) = _
      rw [q1, l64]; rfl
    have q2 : m2.reg c.T.sp = sp := by rw [b3, if_neg (by omega), q1]
    refine Tri.cons (Tri.set (d := 10) (v := sp) (f := m2.flag) hN (fun x => ?_) (by omega) (by show sp < 2 ^ 64; omega) fun m3 c1 _ c3 => ?_)
    · show some (State.set _ 10 (m2.reg c.T.sp % 2 ^ (8 * 8)), []) = _
      rw [q2, l64]; rfl
    have an : (sp % 2 ^ 32) &&& 8 = sp % 16 := by
      have : sp % 2 ^ 32 % 2 ^ 4 = sp % 16 := by omega
      have h8 : (8 : Nat) = 8 &&& (2 ^ 4 - 1) := by decide
      rw [h8, Nat.and_comm 8, ← Nat.and_assoc, Nat.and_two_pow_sub_one_eq_mod, this]
      have : sp % 16 = 0 ∨ sp % 16 = 8 := by omega
      rcases this with e | e <;> rw [e] <;> decide
    refine Tri.cons (Tri.set (d := 10) (v := sp % 16) (f := none) hN (fun x => ?_) (by omega) (by show sp % 16 < 2 ^ 64; omega)
      fun m4 d1 _ d3 => ?_)
    · show some ({ State.set _ 10 ((m3.reg 10 % 2 ^ 32) &&& 8) with flag := none }, []) = _
      rw [c3, if_pos rfl, an]; rfl
    have q4 : m4.reg 10 = sp % 16 := by rw [d3, if_pos rfl]
    have q5 : ∀ r, r ≠ 3 → r ≠ 10 → m4.reg r = m1.reg r := fun r x y => by rw [d3, if_neg y, c3, if_neg y, b3, if_neg x]
    have q6 : m4.reg 3 = sp := by rw [d3, if_neg (by decide), c3, if_neg (by decide), b3, if_pos rfl]
    have mm : m4.mem = m.mem := d1.trans (c1.trans (b1.trans a1))
    have fin : ∀ m' : State, m'.flag = some (sp % 16, 0) → m'.reg c.T.sp = sp / 16 * 16 → (∀ r, r ≠ c.T.sp → m'.reg r = m4.reg r) →
        (∀ x, ¬(c.rights.stack.1 ≤ x ∧ x < sp) → rd m'.mem x = rd m.mem x) → Before c k vs fp sp ra m m' := fun m' x y z w => by
      refine ⟨w, by rw [p, x]; rfl, rho_of hF (by rw [p, y]; rfl) ?_ ?_ ?_ (fun j u u' => ?_) (fun r u => ?_) (fun _ => ?_) (by simp [p]) fun r u1 u2 u3 => ?_,
        by simp [p]⟩
      · rw [z _ s3.symm, q5 _ (by omega) (by omega), out a6 _ s2, hf]
      · rw [z _ v1, q5 _ (by omega) (by omega), a2]
      · rw [z _ (fa 0 (by omega)).1, q5 _ (na 0 (by omega)).1 (na 0 (by omega)).2, a3]
      · rw [z _ (fa j u).1, q5 _ (na j u).1 (na j u).2, a4 j u u']
      · rw [z _ (fs r u).1, q5 _ (fun e => n3.1 (e ▸ u)) (fun e => n3.2 (e ▸ u)), a5 r u]
      · rw [z _ (by omega), z _ (by omega), q6, q4]; exact ⟨rfl, rfl⟩
      · rw [z _ u2, q5 _ (fun e => u1 (by rw [e]; exact List.mem_append_right _ t1)) (fun e => u1 (by rw [e]; exact List.mem_append_left _ t3)), out a6 r u1, ho r u1 u2 u3]
    have q7 : m4.reg c.T.sp = sp := by rw [q5 _ (by omega) (by omega), q1]
    have w : (if sp % 16 = 0 then 1 else 0) = (Cond.eq.holds (m4.reg 10) 0).toNat := by
      rw [q4]; by_cases z : sp % 16 = 0 <;> simp [Cond.holds, z]
    rw [w]
    refine Tri.unless hN hL (.inl ⟨rfl, by decide⟩) (fun z m5 i => ?_) fun z m5 i => ?_
    · have z : sp % 16 = 0 := by simpa [Cond.holds, q4] using z
      exact fin m5 (by rw [i.2.2, q4]) (by rw [i.reg]; show m4.reg _ = _; omega) (fun r _ => i.reg r) fun x _ => by rw [i.2.1]; show rd m4.mem x = _; rw [mm]
    · have z : sp % 16 = 8 := by have : sp % 16 ≠ 0 := by simpa [Cond.holds, q4] using z
                                 omega
      have pc : pace c.T = 8 := by simp [pace, p]
      have := Tri.pushes (m := m5) (m0 := m0) (Q := Before c k vs fp sp ra m) hN hL hT (fun _ => 8) [10] (sp := sp) ((i.reg _).trans q7)
        (fun r x => by rw [List.mem_singleton.1 x]; exact ⟨by omega, by decide, (i.reg _).trans (q4.trans z)⟩)
        (by simp only [pc, List.length_singleton]; omega) fun m6 j1 j2 j3 _ => by
          simp only [pc, List.length_singleton] at j1 j3
          exact fin m6 (by rw [j2, i.2.2, q4]) (by omega) (fun r x => (j1.reg r (by simpa using x)).trans (i.reg r))
            fun x y => by rw [j1.mem x (by omega), i.2.1]; show rd m4.mem x = _; rw [mm]
      simpa only [Small.pushes, pc] using this
  · simp only [p, Bool.false_eq_true, if_false, List.append_assoc]
    have pc : pace c.T = 16 := by simp [pace, p]
    refine Tri.append (Tri.pushes hN hL hT _ [30] hp (fun r x => by rw [List.mem_singleton.1 x]; exact ⟨by omega, by decide, hr p⟩)
      (by simp only [pc, List.length_singleton]; omega) fun m1 j1 _ j3 j4 => ?_)
    simp only [pc, List.length_singleton] at j1 j3 j4
    have far : ∀ a, inside (c.rights.read ++ c.rights.write) a 8 = true → Small.load m1.mem a 8 = Small.load m.mem a 8 := fun a x =>
      load_same fun i y z => by rw [j1.mem i fun u => hL.st (by omega) (by omega) (inside_sub x y (by omega))]
    refine Tri.core hN hL hk hF ((j1.reg _ (by simpa using s3.symm)).trans hf) hw
      (fun j x => (far _ (inside_right (inside_work (by omega) (by omega)))).trans (hv j x)) h0
      (fun j x => (far _ (inside_left (inside_iff.2 ⟨(c.P.io, 32), by simp [Call.rights], by simp only; omega, by simp only; omega⟩))).trans (hs j x))
      fun m2 a1 a2 a3 a4 a5 a6 => ?_
    have q : m2.reg c.T.fp = fp := by rw [out a6 _ s2, j1.reg _ (by simpa using s3.symm), hf]
    refine Tri.cmp hN (by decide) fun m3 b1 b2 b3 => ⟨fun x y => ?_, by rw [b2, q, p]; rfl, rho_of hF ?_ ?_ ?_ ?_ (fun j u u' => ?_)
      (fun r u => ?_) (by simp [p]) (fun _ => ?_) fun r u1 u2 u3 => ?_, fun _ => ?_⟩
    · rw [b1, a1, j1.mem x (by omega)]
    · rw [b3, out a6 _ s1, j3, p]; rfl
    · rw [b3, q]
    · rw [b3, a2]
    · rw [b3, a3]
    · rw [b3, a4 j u u']
    · rw [b3, a5 r u]
    · rw [b3, a6 30 (by simp [spare, p]) (by simp [via, p]) fun j x e => by
        have := (fa j x).2.2.2.2.2.2.2.2.1; rw [p] at this; exact this e.symm, j1.reg _ (by simp; omega), hr p]
    · rw [b3, out a6 r u1, j1.reg r (by simpa using u2), ho r u1 u2 u3]
    · rw [b1, a1]; exact j4 0 30 rfl

end Small
