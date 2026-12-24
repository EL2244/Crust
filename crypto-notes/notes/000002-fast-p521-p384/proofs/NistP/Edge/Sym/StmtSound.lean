import NistP.Edge.Sym.ExprSound
/-!
# The executor is sound: statements
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word
variable {E : Env} {P : Program} {X : Outside} {F : Calls} {n : Nat}

/-- The joined outcome is that of the arm that is taken. -/
def Joined (σ : Nat → W) (c : SV) (x z r : Out) : Prop :=
  match (if den σ c ≠ 0 then x else z) with
  | .next a => ∃ l, r = .next l ∧ den σ l = den σ a
  | .ret a => ∃ l, r = .ret l ∧ ∀ Γ s y, a.Is Γ σ s y → l.Is Γ σ s y

theorem joinOut_good (σ : Nat → W) (c : SV) (x z : Out) : Good F σ (joinOut c x z) (Joined σ c x z) := by
  cases x <;> cases z <;> simp only [joinOut]
  · refine (op_good _ _ _ _).bind' fun _ => .pure' fun h => ?_
    by_cases d : den σ c = 0 <;> simp only [Joined, d, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;>
      exact ⟨_, rfl, by rw [h]; simp only [Isa.Op.eval]; split <;> first | rfl | contradiction⟩
  · exact .fail'
  · exact .fail'
  · refine (mergeE_good _ _ _).bind' fun _ => .pure' fun h => ?_
    by_cases d : den σ c = 0 <;> simp only [Joined, d, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] at h ⊢ <;>
      exact ⟨_, rfl, h⟩

section
variable {Γ : Ctx} {σ : Nat → W} {u t : S} {x r : Out}
  (k : ∀ v m, Rel Γ σ u v m → Rel Γ σ t v m ∧ ∀ (a : V) y, a.Is Γ σ u y → a.Is Γ σ t y)
  (q : match x with
    | .next a => ∃ l, r = .next l ∧ den σ l = den σ a
    | .ret a => ∃ l, r = .ret l ∧ ∀ Γ s y, a.Is Γ σ s y → l.Is Γ σ s y)
include k q

theorem OnJump.join {j v m} (h : OnJump Γ σ x u j v m) : OnJump Γ σ r t j v m := by
  cases j with
  | cont => exact h
  | brk =>
    obtain ⟨R, l, rfl, h⟩ := h
    obtain ⟨l', rfl, q⟩ := q
    exact ⟨(k _ _ R).1, l', rfl, q.trans h⟩
  | ret y =>
    obtain ⟨R, l, rfl, h⟩ := h
    obtain ⟨l', rfl, q⟩ := q
    exact ⟨(k _ _ R).1, l', rfl, q _ _ _ ((k _ _ R).2 _ _ h)⟩

theorem joined {c v m} (h : Wp P X c v m (OnEnd Γ σ x u) (OnJump Γ σ x u)) : Wp P X c v m (OnEnd Γ σ r t) (OnJump Γ σ r t) :=
  h.mono (fun _ _ _ h => by
    obtain ⟨R, l, e, h⟩ := h
    obtain ⟨l', e', q⟩ : ∃ l', r = .next l' ∧ den σ l' = den σ l := by subst e; exact q
    exact ⟨(k _ _ R).1, l', e', q ▸ h⟩) fun _ _ _ h => h.join k q
end

theorem branchS {c : SV} {x y : SM Out} {a b : Code} (ha : SimS E P X F x a) (hb : SimS E P X F y b) :
    Sim E P F (branch c x y (joinOut c)) fun Γ σ r t v m =>
      Wp P X (if den σ c ≠ 0 then a else b) v m (OnEnd Γ σ r t) (OnJump Γ σ r t) :=
  branch_sim ha hb (fun σ => joinOut_good σ c) fun Γ σ x z r u t v m q k h => by
    by_cases d : den σ c ≠ 0 <;> simp only [Joined, d, ne_eq, not_false_eq_true, ite_true, ite_false] at h q ⊢ <;>
      exact joined k q h

theorem pure_sim {α : Type} (a : α) : Sim E P F (pure a) fun Γ σ r t v m => r = a ∧ Rel Γ σ t v m := fun s r t e => by
  replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
  exact ⟨.refl _, fun _ _ _ _ _ _ R => ⟨rfl, R⟩⟩

theorem plain_sim {x : SM V} {c : Code} (h : SimE E P X F x c) : SimS E P X F (do let _ ← x; pure (.next (cst 1))) c := by
  intro s r t e
  replace e := bind_some e; obtain ⟨y, s1, e1, e⟩ := e
  replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
  exact ⟨(h _ _ _ e1).1, fun Γ σ v m G f R => Wp.never (h.first e1 G (.refl _) f R fun _ _ _ R _ => ⟨R, _, rfl, den_one σ⟩)⟩

theorem SimS.to {x : SM Out} {c c' : Code} (h : SimS E P X F x c) (k : ∀ {v m Q J}, Wp P X c v m Q J → Wp P X c' v m Q J) :
    SimS E P X F x c' := fun s r t e => ⟨(h s r t e).1, fun Γ σ v m G f R => k ((h s r t e).2 Γ σ v m G f R)⟩

theorem stmt_step (I : Ind E P X F n) (c : Code) : SimS E P X F (stmt E (n + 1) c) c := by
  cases c
  case brk =>
    intro s r t e
    simp only [stmt] at e
    replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨.refl _, fun _ σ _ _ _ _ R => Wp.brk ⟨R, _, rfl, den_zero σ⟩⟩
  case ret a =>
    intro s r t e
    simp only [stmt] at e
    replace e := bind_some e; obtain ⟨y, s1, e1, e⟩ := e
    replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨(I.expr a _ _ _ e1).1, fun Γ σ v m G f R =>
      Wp.ret (Wp.never ((I.expr a).first e1 G (.refl _) f R fun _ _ _ R h => ⟨R, _, rfl, h⟩))⟩
  case seq a b =>
    rw [stmt.eq_def]
    dsimp only
    split
    · cases returns _
      · exact I.both _ _
      · exact (I.stmt _).to Wp.iteSeq
    · cases breaks _
      · exact I.both _ _
      · exact (I.stmt _).to Wp.assoc
    · exact I.both _ _
  case ite c a b =>
    intro s r t e
    simp only [stmt] at e
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    replace e := bind_some e; obtain ⟨y, s2, e2, e⟩ := e
    obtain ⟨rfl, k1, k2⟩ := condAt_some e2
    split at e
    · exact ite_key (I.expr c) e1 (K := fun _ => true) (I.stmt a _ _ _ e) fun _ _ _ => k1 _ rfl
    · exact ite_key (I.expr c) e1 (K := fun _ => false) (I.stmt b _ _ _ e) fun _ _ _ => k1 _ rfl
    · rename_i w neg
      replace e := bind_some e; obtain ⟨o, s3, e3, e⟩ := e
      replace e3 := peek_some e3; obtain ⟨-, rfl⟩ := e3
      refine ite_key (I.expr c) e1 (K := fun σ => decide (den σ w ≠ 0) != neg) ?_ fun _ _ _ => cond_inr (k2 _ rfl)
      split at e
      · rename_i nz
        replace e := bind_some e; obtain ⟨_, s4, e4, e⟩ := e
        obtain ⟨l4, k4⟩ := assume_some (F := F) e4
        have h : Le F s4 t ∧ ∀ Γ σ v m, Γ.Ok E P → Fine F σ t → Rel Γ σ s4 v m → Wp P X (if (nz != neg) = true then a else b) v m (OnEnd Γ σ r t) (OnJump Γ σ r t) := by
          cases d : nz != neg <;> rw [d] at e
          · exact I.stmt b _ _ _ e
          · exact I.stmt a _ _ _ e
        exact ⟨l4.trans h.1, fun Γ σ v m G f R => by rw [(k4 σ (h.1.fine σ f)).1]; exact h.2 Γ σ v m G f ((k4 σ (h.1.fine σ f)).2 _ _ _ R)⟩
      · cases neg
        · simpa using branchS (I.stmt a) (I.stmt b) _ _ _ e
        · simpa using branchS (I.stmt b) (I.stmt a) _ _ _ e
  case scope x k al body =>
    intro s r t e
    simp only [stmt] at e
    replace e := bind_some e; obtain ⟨y, s1, e1, e⟩ := e
    split at e
    case h_2 => exact (fail_some e).elim
    replace e := bind_some e; obtain ⟨_, s2, e2, e⟩ := e
    replace e2 := peek_some e2; obtain ⟨rfl, rfl⟩ := e2
    replace e := bind_some e; obtain ⟨p, s3, e3, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s4, e4, e⟩ := e
    replace e := bind_some e; obtain ⟨o, s5, e5, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s6, e6, e⟩ := e
    replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
    have l3 := (birth_le (F := F) e3).1
    have l4 := (setVar_le (F := F) e4).1
    have l5 := I.stmt body _ _ _ e5
    have l6 := pop_le (F := F) e6
    refine ⟨(I.expr k _ _ _ e1).1.trans (l3.trans (l4.trans (l5.1.trans l6))), fun Γ σ v m G f R =>
      Wp.scope (Wp.never ((I.expr k).first e1 G (l3.trans (l4.trans (l5.1.trans l6))) f R fun _ v m R h => ?_))⟩
    cases h
    have b := birth_rel e3 R
    have a := setVar_rel e4 b.1 b.2
    refine ⟨a.1, (l5.2 Γ σ _ _ G (l6.fine σ f) a.2).mono (fun _ _ _ h => ?_) fun j _ _ h => ?_⟩
    · exact ⟨R.size.2 ▸ (pop_rel e6 R.size.1 h.1 G).1, h.2⟩
    · cases j with
      | cont => exact h
      | brk => exact ⟨R.size.2 ▸ (pop_rel e6 R.size.1 h.1 G).1, h.2⟩
      | ret y =>
        obtain ⟨R', l, rfl, h⟩ := h
        exact ⟨R.size.2 ▸ (pop_rel e6 R.size.1 R' G).1, l, rfl, R.size.2 ▸ (pop_rel e6 R.size.1 R' G).2 _ _ h⟩
  case loop a b =>
    rw [stmt.eq_def]
    dsimp only
    split
    · exact I.outline _ _ _ _
    · exact I.loop _ _
  all_goals rw [stmt.eq_def]; exact plain_sim (I.expr _)

theorem both_step (I : Ind E P X F n) (a b : Code) : SimS E P X F (both E (n + 1) a b) (.seq a b) := by
  intro s r t e
  simp only [both] at e
  replace e := bind_some e; obtain ⟨y, s1, e1, e⟩ := e
  have h := I.stmt a _ _ _ e1
  split at e
  · replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨h.1, fun Γ σ v m G f R => Wp.seq ((h.2 Γ σ v m G f R).mono (fun _ _ _ k => by obtain ⟨_, _, k, _⟩ := k; cases k) fun _ _ _ k => k)⟩
  · have l := I.rest _ _ _ _ _ e
    refine ⟨h.1.trans l.1, fun Γ σ v m G f R => Wp.seq ((h.2 Γ σ v m G (l.1.fine σ f) R).mono (fun _ _ _ k => ?_) fun j _ _ k => ?_)⟩
    · obtain ⟨R, _, q, d⟩ := k
      cases q
      simpa only [if_pos d] using l.2 Γ σ _ _ G f R
    · cases j with
      | cont => exact k
      | ret => obtain ⟨_, _, k, _⟩ := k; cases k
      | brk =>
        obtain ⟨R, _, q, d⟩ := k
        cases q
        simpa only [if_neg (not_not_intro d)] using l.2 Γ σ _ _ G f R

theorem rest_step (I : Ind E P X F n) (l : SV) (b : Code) : Sim E P F (rest E (n + 1) l b) fun Γ σ a t v m =>
    if den σ l ≠ 0 then Wp P X b v m (OnEnd Γ σ a t) (OnJump Γ σ a t) else OnJump Γ σ a t .brk v m := by
  rw [rest.eq_def]
  dsimp only
  split
  · rename_i w
    intro s r t e
    by_cases c : w = 0
    · subst c
      replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
      exact ⟨.refl _, fun _ _ _ _ _ _ R => (if_neg (not_not_intro rfl)).mpr ⟨R, _, rfl, rfl⟩⟩
    · rw [show (w == 0) = false from by simpa using c] at e
      exact ⟨(I.stmt b _ _ _ e).1, fun Γ σ v m G f R => (if_pos (show den σ (.c w) ≠ 0 from c)).mpr ((I.stmt b _ _ _ e).2 Γ σ v m G f R)⟩
  · exact branch_sim (I.stmt b) (pure_sim _) (fun σ => joinOut_good σ l) fun Γ σ x z r u t v m q k h => by
      by_cases d : den σ l ≠ 0 <;> simp only [Joined, d, ne_eq, not_false_eq_true, ite_true, ite_false] at h q ⊢
      · exact joined k q h
      · exact OnJump.join k q (j := .brk) ⟨h.2, _, h.1, den_zero σ⟩

theorem again (I : Ind E P X F n) (body next : Code) : Sim E P F (do let _ ← expr E n next; loop E n body next) fun Γ σ a t v m =>
    Wp P X next v m (fun _ v m => Wp P X (.loop body next) v m (OnEnd Γ σ a t) (OnJump Γ σ a t)) Never := by
  intro s r t e
  replace e := bind_some e; obtain ⟨y, s1, e1, e⟩ := e
  have l := I.loop _ _ _ _ _ e
  exact ⟨(I.expr _ _ _ _ e1).1.trans l.1, fun Γ σ v m G f R => (I.expr _).first e1 G l.1 f R fun _ _ _ R _ => l.2 Γ σ _ _ G f R⟩

theorem loop_step (I : Ind E P X F n) (body next : Code) : SimS E P X F (loop E (n + 1) body next) (.loop body next) := by
  intro s r t e
  simp only [loop] at e
  replace e := bind_some e; obtain ⟨y, s1, e1, e⟩ := e
  have h := I.stmt body _ _ _ e1
  have key : ∀ l, y = .next l → (Le F s1 t ∧ ∀ Γ σ v m, Γ.Ok E P → Fine F σ t → Rel Γ σ s1 v m → if den σ l ≠ 0 then
      Wp P X next v m (fun _ v m => Wp P X (.loop body next) v m (OnEnd Γ σ r t) (OnJump Γ σ r t)) Never
      else OnEnd Γ σ r t .unset v m) → Le F s t ∧ ∀ Γ σ v m, Γ.Ok E P → Fine F σ t → Rel Γ σ s v m →
        Wp P X (.loop body next) v m (OnEnd Γ σ r t) (OnJump Γ σ r t) := fun l hy k => by
    subst hy
    refine ⟨h.1.trans k.1, fun Γ σ v m G f R => Wp.unroll ((h.2 Γ σ v m G (k.1.fine σ f) R).mono (fun _ _ _ z => ?_) fun j _ _ z => ?_)⟩
    · obtain ⟨R, _, q, d⟩ := z
      cases q
      exact (if_pos d).mp (k.2 Γ σ _ _ G f R)
    · cases j with
      | cont => exact z.elim
      | ret => obtain ⟨_, _, z, _⟩ := z; cases z
      | brk =>
        obtain ⟨R, _, q, d⟩ := z
        cases q
        exact ⟨nofun, (if_neg (not_not_intro d)).mp (k.2 Γ σ _ _ G f R)⟩
  split at e
  · replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
    refine ⟨h.1, fun Γ σ v m G f R => Wp.unroll ((h.2 Γ σ v m G f R).mono (fun _ _ _ k => ?_) fun j _ _ k => ?_)⟩
    · obtain ⟨_, _, k, _⟩ := k; cases k
    · cases j with
      | cont => exact k.elim
      | brk => obtain ⟨_, _, k, _⟩ := k; cases k
      | ret => exact ⟨nofun, k⟩
  · rename_i w
    refine key _ rfl ?_
    by_cases c : w = 0
    · subst c
      replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
      exact ⟨.refl _, fun _ σ _ _ _ _ R => (if_neg (not_not_intro rfl)).mpr ⟨R, _, rfl, den_one σ⟩⟩
    · rw [show (w == 0) = false from by simpa using c] at e
      have a := again I _ _ _ _ _ e
      exact ⟨a.1, fun Γ σ v m G f R => (if_pos (show den σ (.c w) ≠ 0 from c)).mpr (a.2 Γ σ v m G f R)⟩
  · rename_i l _
    refine key l rfl (branch_sim (K := fun Γ σ r t v m => if den σ l ≠ 0 then
      Wp P X next v m (fun _ v m => Wp P X (.loop body next) v m (OnEnd Γ σ r t) (OnJump Γ σ r t)) Never else OnEnd Γ σ r t .unset v m)
      (again I body next) (pure_sim _) (fun σ => joinOut_good σ l) (fun Γ σ x z r u t v m q k h => ?_) _ _ _ e)
    by_cases d : den σ l ≠ 0 <;> simp only [Joined, d, ne_eq, not_false_eq_true, ite_true, ite_false] at h q ⊢
    · exact h.mono (fun _ _ _ h => joined k q h) fun _ _ _ h => h
    · obtain ⟨rfl, R⟩ := h
      obtain ⟨l', rfl, q⟩ := q
      exact ⟨(k _ _ R).1, l', rfl, q ▸ den_one σ⟩

theorem turn_step (I : Ind E P X F n) (b next : Code) (i k : Nat) : Sim E P F (turn E (n + 1) b next i k) fun Γ σ _ t =>
    Turned P X b next fun v m => Rel Γ σ t v m ∧ v.getD i .unset = .int (σ k + 1).toNat := by
  intro s r t e
  simp only [turn] at e
  replace e := bind_some e; obtain ⟨y, s1, e1, e⟩ := e
  split at e
  case h_2 => replace e := bind_some e; obtain ⟨_, _, e, _⟩ := e; exact (fail_some e).elim
  replace e := bind_some e; obtain ⟨_, s2, e2, e⟩ := e
  replace e2 := check_some e2; obtain ⟨e2, rfl⟩ := e2
  obtain rfl := eq_of_beq e2
  replace e := bind_some e; obtain ⟨_, s3, e3, e⟩ := e
  replace e := bind_some e; obtain ⟨_, s4, e4, e⟩ := e
  replace e4 := peek_some e4; obtain ⟨rfl, rfl⟩ := e4
  replace e := bind_some e; obtain ⟨a, s5, e5, e⟩ := e
  replace e5 := some?_some e5; obtain ⟨e5, rfl⟩ := e5
  replace e := bind_some e; obtain ⟨z, s6, e6, e⟩ := e
  replace e := check_some e; obtain ⟨rfl, rfl⟩ := e
  obtain ⟨l6, r6, q⟩ := lift_sim (F := F) (Q := fun σ r => r = true → den σ a.v = σ k + 1) e6 fun σ =>
    (op_good _ _ _ _).bind' fun _ => (same_good _ _).mono fun _ h1 h2 h3 => (h1 h3).trans h2
  have h := I.stmt b _ _ _ e1
  have l3 := (I.expr _ _ _ _ e3).1
  refine ⟨h.1.trans (l3.trans l6), fun Γ σ v m G f R => (h.2 Γ σ v m G ((l3.trans l6).fine σ f) R).mono (fun _ _ _ z => ?_) fun j _ _ z => ?_⟩
  · refine (I.expr _).first e3 G l6 f z.1 fun _ _ _ R _ => ⟨r6 _ _ _ _ R, ?_⟩
    obtain ⟨w, h1, h2⟩ := getP_has R e5
    rw [h2.2, h1.1, q σ f rfl]
  · cases j with
    | cont => exact z
    | ret => obtain ⟨_, _, z, _⟩ := z; cases z
    | brk => obtain ⟨_, _, q, d⟩ := z; cases q; exact den_one σ d

theorem asked_some {x : SM V} {c : Code} (h : SimE E P X F x c) (p : pureCode c = true) {s a t} (e : asked x s = some (a, t)) :
    Le F s t ∧ (∃ b f, t = { s with b, fault := f }) ∧ ∀ Γ σ v m, Γ.Ok E P → Fine F σ t → Rel Γ σ s v m →
      Wp P X c v m (fun y v' m' => v' = v ∧ m' = m ∧ ∃ u, a.Is Γ σ u y) Never := by
  obtain ⟨⟨a', u⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  cases e2
  have l := h _ _ _ e1
  exact ⟨⟨l.1.b, fun σ f => l.1.fine σ f, Nat.le_refl _, fun r _ k => by cases r <;> exact k⟩, ⟨_, _, rfl⟩,
    fun Γ σ v m G f R => (Wp.keeps p (l.2 Γ σ v m G f R)).mono (fun _ _ _ k => ⟨k.1, k.2.1, u, k.2.2.2⟩) fun _ _ _ k => k⟩

theorem Turned.mono {b next Q Q' v m} (h : Turned P X b next Q v m) (k : ∀ v m, Q v m → Q' v m) : Turned P X b next Q' v m :=
  Wp.mono h (fun _ _ _ h => h.mono (fun _ => k) fun _ _ _ h => h) fun _ _ _ h => h

theorem limit_ok {s i k p} (e : limitOk s i k p = true) : ∃ x, ∃ cap : Nat → Nat, x ≠ i ∧
    (∀ Γ t v m n, Holding Γ t v m p n → v.getD x .unset = .int (cap n)) ∧
    ∀ Γ σ v m, Rel Γ σ s v m → ∀ {n}, decide ((σ k).toNat < cap n) = decide ((σ k).toNat < n) := by
  cases p with
  | cell => cases e
  | var x => exact ⟨x, id, by simpa [limitOk] using e, fun _ _ _ _ _ h => h.2, fun _ _ _ _ _ _ => rfl⟩
  | capped x c =>
    simp only [limitOk, Bool.and_eq_true, bne_iff_ne, Option.any_eq_true, beq_iff_eq, Nat.blt_eq] at e
    obtain ⟨e1, a, g, e2, e3⟩ := e
    refine ⟨x, (min · c), e1, fun _ _ _ _ _ h => h.2, fun Γ σ v m R n => ?_⟩
    obtain ⟨j, h, _⟩ := getP_has R g
    have : (σ k).toNat < c := by have := h.1; rw [e2] at this; exact Nat.lt_of_le_of_lt (this ▸ h.2) e3
    simp only [decide_eq_decide]; omega

theorem once_step (I : Ind E P X F n) {c b next i k lim s u t} (e : once E (n + 1) c b next i k lim s = some (u, t))
    (p : pureCode c = true) : Le F s t ∧
    ∃ lm : Option Nat, ∀ Γ σ v m, Γ.Ok E P → Fine F σ t → Rel Γ σ s v m → ∃ due L,
      (∀ x, lm = some x → x ≠ i ∧ v.getD x .unset = .int L) ∧ due = (lm.isNone || decide ((σ k).toNat < L)) ∧
      Wp P X c v m (fun y v' m' => v' = v ∧ m' = m ∧ y.truth = some due) Never ∧
      if due then Turned P X b next (fun v m => Rel Γ σ t v m ∧ v.getD i .unset = .int (σ k + 1).toNat ∧
        ∀ x, lm = some x → v.getD x .unset = .int L) v m else Rel Γ σ t v m := by
  simp only [once] at e
  replace e := bind_some e; obtain ⟨y, s1, e1, e⟩ := e
  replace e := bind_some e; obtain ⟨z, s2, e2, e⟩ := e
  replace e2 := some?_some e2; obtain ⟨e2, rfl⟩ := e2
  obtain ⟨l1, ⟨b1, f1, rfl⟩, h1⟩ := asked_some (I.expr c) p e1
  split at e
  · have h := I.turn _ _ _ _ _ _ _ e
    refine ⟨l1.trans h.1, none, fun Γ σ v m G f R => ⟨true, 0, nofun, rfl,
      (h1 Γ σ v m G (h.1.fine σ f) R).mono (fun _ _ _ ⟨a, b, _, c⟩ => ⟨a, b, cond_inl e2 c⟩) fun _ _ _ h => h, ?_⟩⟩
    exact Turned.mono (h.2 Γ σ v m G f (R.withB _ _)) fun _ _ h => ⟨h.1, h.2, nofun⟩
  case h_3 => exact (fail_some e).elim
  rename_i due x
  replace e := bind_some e; obtain ⟨_, s3, e3, e⟩ := e
  replace e3 := peek_some e3; obtain ⟨rfl, rfl⟩ := e3
  replace e := bind_some e; obtain ⟨a, s4, e4, e⟩ := e
  replace e4 := some?_some e4; obtain ⟨e4, rfl⟩ := e4
  replace e := bind_some e; obtain ⟨_, s8, e8, e⟩ := e
  replace e8 := need_some e8; obtain ⟨e8, rfl⟩ := e8
  replace e := bind_some e; obtain ⟨z, s5, e5, e⟩ := e
  replace e := bind_some e; obtain ⟨_, s6, e6, e⟩ := e
  replace e6 := check_some e6; obtain ⟨rfl, rfl⟩ := e6
  replace e := bind_some e; obtain ⟨_, s7, e7, e⟩ := e
  replace e := need_some e; obtain ⟨e, rfl⟩ := e
  obtain ⟨l5, r5, q⟩ := lift_sim (F := F) (Q := fun σ r => r = true → den σ due = Isa.Op.eval .ltu (σ k) (den σ a.v) 0) e5 fun σ =>
    (op_good _ _ _ _).bind' fun _ => (same_good _ _).mono fun _ h1 h2 h3 => (h1 h3).trans h2
  have h := branch_sim (K := fun Γ σ _ t v m => if den σ due ≠ 0 then
      Turned P X b next (fun v m => Rel Γ σ t v m ∧ v.getD i .unset = .int (σ k + 1).toNat) v m else Rel Γ σ t v m)
    (Q := fun _ _ _ _ => True) (I.turn b next i k) (pure_sim ()) (fun _ _ _ => .pure' trivial) (fun Γ σ x z r u t v m _ k h => by
      by_cases d : den σ due ≠ 0 <;> simp only [d, ne_eq, not_false_eq_true, ite_true, ite_false] at h ⊢
      · exact h.mono fun _ _ h => ⟨(k _ _ h.1).1, h.2⟩
      · exact (k _ _ h.2).1) _ _ _ e7
  simp only [Option.any_eq_true, beq_iff_eq] at e
  obtain ⟨a', g, ga⟩ := e
  obtain ⟨y, cap, xi, hc, hk⟩ := limit_ok e8
  refine ⟨l1.trans (l5.trans h.1), some y, fun Γ σ v m G f R => ?_⟩
  obtain ⟨L, a1, a2⟩ := getP_has (R.withB b1 f1) e4
  have d : decide (den σ due ≠ 0) = decide ((σ k).toNat < cap L) := by
    rw [q σ (h.1.fine σ f) rfl, hk Γ σ v m (R.withB b1 f1), a1.1]
    by_cases c : (σ k).toNat < (den σ a.v).toNat <;> simp [Isa.Op.eval, W.ofBool, BitVec.ult, c]
  refine ⟨_, cap L, fun _ z => by cases z; exact ⟨xi, hc _ _ _ _ _ a2⟩, rfl,
    (h1 Γ σ v m G ((l5.trans h.1).fine σ f) R).mono (fun _ _ _ ⟨a, b, _, c⟩ => ⟨a, b, by rw [cond_inr e2 c, d]; simp⟩) fun _ _ _ h => h, ?_⟩
  have k := h.2 Γ σ v m G f (r5 _ _ _ _ (R.withB _ _))
  simp only [Option.isNone_some, Bool.false_or, ← d, decide_eq_true_eq]
  split <;> rename_i c
  · replace k := (if_pos c).mp k
    refine k.mono fun v m k => ⟨k.1, k.2, fun _ z => ?_⟩
    cases z
    obtain ⟨L', b1, b2⟩ := getP_has k.1 g
    rw [hc _ _ _ _ _ b2, b1.1, ga, a1.1]
  · exact (if_neg c).mp k

end NistP.Edge.Sym
