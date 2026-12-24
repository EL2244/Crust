import Nunatak.Engine.Keygen.Proof.Sound.History
/-! # A false statement that passes shows the bad event

The verifier that passes its test took the other verifier's final with its own digests, so both finals stand on one chain.
Their records are those of the proof that the run's name names, unless two inputs of SHA3-512 meet. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Sound
open Classical Finset Function Common Nunatak.Protocol
variable {G : FieldQ} {κ : Kem} {Yb : Type} {F : Str32 → Name → Yb × KRec G} {c : Party} {expandA : Rho → Mat}

theorem roles_third (e : Roles) {a b : Role} (h : a ≠ b) : third (e a) (e b) = e (third b a) := by
  have key : ∀ x y z : Fin 3, x ≠ y → z ≠ x → z ≠ y → third x y = z := by decide
  have h2 : ∀ a b : Fin 3, a ≠ b → third b a ≠ a ∧ third b a ≠ b := by decide
  exact key _ _ _ (e.injective.ne h) (e.injective.ne (h2 a b h).1) (e.injective.ne (h2 a b h).2)

section Steps
variable {coins : Party → Party → κ.Coins} {i : Party} {vals : Str64 → Name → Option (Yb × KRec G)} {T : Table G κ}
  {d : KRec G} {st st' : PState G κ} {ib out : Outbox G κ} {ext : Over} {p : Fin 3}
theorem step_sends (hs : st.stage = (if p = 2 then 3 else 2) + 1) (ha : st.role ≠ p)
    (h : Ok (allowed F c coins i vals T) (st.step ext expandA ib) (out, st')) :
    Sends F c vals T d st' out p (st.roles (third p st.role)) := by
  unfold PState.step at h
  rw [hs] at h
  obtain ⟨a, e⟩ : ∃ a, st.role = a := ⟨_, rfl⟩
  rw [e] at ha ⊢
  fin_cases p <;> fin_cases a
  exacts [absurd rfl ha, round₃_E₁ e h, (round₃_E₂ e h).1, round₃_D e h, absurd rfl ha, (round₃_E₂ e h).2,
    (round₄_D e h).2, (round₄_E₁ e h).2, absurd rfl ha]
theorem step_tests (hs : st.stage = (if p = 2 then 3 else 2) + 2) (ha : st.role ≠ p)
    (h : Ok (allowed F c coins i vals T) (st.step ext expandA ib) (out, st')) :
    Tests F c vals T d st' ib p (st.roles (third p st.role)) := by
  unfold PState.step at h
  rw [hs] at h
  obtain ⟨a, e⟩ : ∃ a, st.role = a := ⟨_, rfl⟩
  rw [e] at ha ⊢
  fin_cases p <;> fin_cases a
  exacts [absurd rfl ha, (round₄_E₁ e h).1, (round₄_E₂ e h).1, (round₄_D e h).1, absurd rfl ha, (round₄_E₂ e h).2,
    round₅_D e h, round₅_E₁ e h, absurd rfl ha]
end Steps

variable {r : Run G κ Yb} {T : Table G κ}
/-- A verifier that passed its test, and the other verifier, hold finals on one chain that pass. -/
theorem finals_of_test (hr : RunInv F c expandA r T) {i : Party} (hi : i ≠ c)
    (hs : (if r.roles.symm c = 2 then 3 else 2) + 2 < (r.party i).stage) (d : KRec G) :
    3 ≤ (r.party (third i c)).stage ∧ (r.party i).sid = (r.party (third i c)).sid ∧ ∃ g f f',
      Mine F c r.tables.2 T d (r.party i) (r.roles.symm c) g f' ∧ Mine F c r.tables.2 T d (r.party (third i c)) (r.roles.symm c) g f ∧
      ((r.party i).role = firstRole (r.roles.symm c) → Passes f' f) ∧
      ((r.party i).role ≠ firstRole (r.roles.symm c) → Passes f f') := by
  set p := r.roles.symm c with hp
  set k := (if p = 2 then 3 else 2) with hk
  have k2 : 2 ≤ k := by rw [hk]; split_ifs <;> omega
  have hc : c = r.roles p := by rw [hp, Equiv.apply_symm_apply]
  have role : ∀ {j : Party} {st : PState G κ}, j ≠ c → st.me = j → st.roles = r.roles →
      st.role ≠ p ∧ st.roles (third p st.role) = third j c := fun {j st} hj e1 e2 => by
    have e : st.role ≠ p := fun e => hj (by rw [hc, ← e, PState.role, e1, e2, Equiv.apply_symm_apply])
    refine ⟨e, ?_⟩
    rw [e2, ← roles_third _ e, ← hc, PState.role, e1, e2, Equiv.apply_symm_apply]
  obtain ⟨n, st, ib, H⟩ := hr i hi
  have hh := third_ne i c hi
  obtain ⟨n', st', ib', H'⟩ := hr _ hh.1
  rw [H.stage] at hs
  obtain ⟨a1, a2, -, -, a3⟩ := H.base (m := k + 2) (by omega)
  obtain ⟨b1, b2⟩ := role hi a1 a2
  have t := (step_tests (d := d) a3 b1 (H.step (k + 2) hs)).congr (H.same (m := k + 3) (by omega) (by omega))
  rw [b2] at t
  obtain ⟨hd, B, g, f, f', t1, t2, t3, t4, t5⟩ := t
  obtain ⟨l1, l2⟩ := H.link (k + 2) hs _ t1
  have lt := H'.lt_of_sent l1
  obtain ⟨a1', a2', -, -, a3'⟩ := H'.base (m := k + 1) (by omega)
  obtain ⟨b1', b2'⟩ := role hh.1 a1' a2'
  have s := (step_sends (d := d) a3' b1' (H'.step (k + 1) (by omega))).congr (H'.same (m := k + 2) (by omega) (by omega))
  rw [b2', third_third i c hi] at s
  obtain ⟨hd', B', g', f'', s1, s2, s3, s4⟩ := s _ l1
  cases s1
  rw [t2] at s2; cases s2
  rw [t3] at s3; cases s3
  refine ⟨by rw [H'.stage]; omega, ?_, g, f, f', t4, s4, t5⟩
  rw [← l2 (by omega)]
  exact (H.same (p := p) (m := k + 2) (by omega) (by omega)).2.2.1

variable [Fintype Yb] [Nonempty Yb]
theorem RunInv.me (hr : RunInv F c expandA r T) {i : Party} (hi : i ≠ c) : (r.party i).me = i ∧ (r.party i).roles = r.roles := by
  obtain ⟨n, st, ib, H⟩ := hr i hi
  exact ⟨H.party.1.trans (H.base le_rfl).1, H.party.2.1.trans (H.base le_rfl).2.1⟩
/-- The relations of the run are those of the proof at the verifiers' records. -/
theorem holds_of (hr : RunInv F c expandA r T) {δ : Str64} {x : Dealt ⊕ ModPair} {lv : Levels G}
    (hx : stmtIn (bodyOf (r.party (r.roles (secondRole (r.roles.symm c)))) (r.roles.symm c)) = some (r.roles.symm c, δ, x, lv))
    (h : (mkInst (r.roles.symm c) (valOf F c r.tables.2 (Classical.arbitrary _) (r.party (r.roles (firstRole (r.roles.symm c)))))
      (valOf F c r.tables.2 (Classical.arbitrary _) (r.party (r.roles (secondRole (r.roles.symm c)))))).Holds x) :
    r.Holds F c := by
  have val : ∀ i, i ≠ c → valOf F c r.tables.2 (Classical.arbitrary _) (r.party i) =
      fun K => r.values F c i (r.roles (lacking K)) := fun i hi => by
    funext K; unfold valOf; rw [(hr.me hi).2]; rfl
  obtain ⟨p, rfl⟩ := r.roles.surjective c
  rw [Equiv.symm_apply_apply] at hx h
  have n1 : r.roles (firstRole p) ≠ r.roles p := r.roles.injective.ne (firstRole_ne p)
  have n2 : r.roles (secondRole p) ≠ r.roles p := r.roles.injective.ne (secondRole_ne p)
  rw [val _ n1, val _ n2] at h
  rw [bodyOf, (hr.me n2).2] at hx
  unfold Run.Holds
  fin_cases p
  · simp only [Fin.zero_eta, if_true]
    split
    next o lv' e =>
      replace hx := (congrArg stmtIn e).symm.trans hx
      cases hx; exact h
    next => trivial
  · simp only [Fin.mk_one, EmbeddingLike.apply_eq_iff_eq, Fin.reduceEq, if_true, if_false]
    split
    next δ' d' lv' e =>
      replace hx := (congrArg stmtIn e).symm.trans hx
      cases hx; exact h
    next => trivial
  · simp only [Fin.reduceFinMk, EmbeddingLike.apply_eq_iff_eq, Fin.reduceEq, if_true, if_false]
    split
    next δ' d' lv' f e =>
      replace hx := (congrArg stmtIn e).symm.trans hx
      cases hx; exact h
    next => trivial

/-- **A false statement that passes shows the bad event**, whatever the tables drawn in advance. -/
theorem bad_of_false (hE : 2 ^ 16 < Fintype.card G.E) {vs : List (View G κ Yb)} {k : ℕ} (hk : vs[k]? = some (view c r))
    (hr : RunInv F c expandA r T) (hf : FalsePassed F c r) (ρ : Recs G) (ω : Starts G) :
    Coll vs T ∨ Esc T ω (Own F c vs T ρ) := by
  by_cases hC : Coll vs T
  · exact .inl hC
  refine .inr ?_
  set p := r.roles.symm c with hp
  have hc : c = r.roles p := by rw [hp, Equiv.apply_symm_apply]
  obtain ⟨i, hi, hs⟩ : ∃ i, i ≠ c ∧ (if p = 2 then 3 else 2) + 2 < (r.party i).stage := by
    have h := hf.1
    unfold Run.Passed at h
    by_cases e : p = 2
    · rw [if_pos (e ▸ hc)] at h
      rw [if_pos e]
      exact h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    · rw [if_neg fun e' => e (by rw [hp, e', Equiv.symm_apply_apply])] at h
      rw [if_neg e]
      exact h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have hh := third_ne i c hi
  let d := ρ ((view c r).fresh, (r.party i).sid)
  obtain ⟨h3, hsid, g, f, f', m1, m2, hP⟩ := finals_of_test hr hi hs d
  have all : ∀ j, j ≠ c → 3 ≤ (r.party j).stage ∧ (r.party j).sid = (r.party i).sid := fun j hj => by
    have : ∀ i j c : Party, i ≠ c → j ≠ c → j = i ∨ j = third i c := by decide
    rcases this i j c hi hj with rfl | rfl
    · exact ⟨by split_ifs at hs <;> omega, rfl⟩
    · exact ⟨h3, hsid.symm⟩
  have key : ∀ j, j ≠ c → ∃ b₀ b₁, T (.sha r.roles b₀ b₁) = some (r.party i).sid ∧ (b₀ j).1 = (r.party j).fresh ∧
      (r.party j).keys (third j c) = keyOf F c r.coins j b₀ b₁ (r.party i).sid := fun j hj => by
    obtain ⟨n, st, ib, H⟩ := hr j hj
    have := H.key hj (H.stage ▸ (all j hj).1)
    rwa [(all j hj).2] at this
  have c1 : c + 1 ≠ c := add_one_ne c
  have c2 : c + 2 ≠ c := add_two_ne c
  obtain ⟨b₀, b₁, e1, e2, -⟩ := key _ c1
  have key' : ∀ j, j ≠ c → (b₀ j).1 = (r.party j).fresh ∧
      (r.party j).keys (third j c) = keyOf F c r.coins j b₀ b₁ (r.party i).sid := fun j hj => by
    obtain ⟨b₀', b₁', e1', h⟩ := key j hj
    have : Call.sha (G := G) r.roles b₀ b₁ = .sha r.roles b₀' b₁' := by
      by_contra ne; exact hC (.inr (.inl ⟨_, _, _, _, _, _, _, ne, e1, e1'⟩))
    obtain ⟨-, rfl, rfl⟩ := Call.sha.inj this
    exact h
  have n1 : r.roles (firstRole p) ≠ c := fun e => firstRole_ne p (r.roles.injective (e.trans hc))
  have n2 : r.roles (secondRole p) ≠ c := fun e => secondRole_ne p (r.roles.injective (e.trans hc))
  have role : ∀ a, r.roles a ≠ c → (r.party (r.roles a)).role = a := fun a ha => by
    rw [PState.role, (hr.me ha).1, (hr.me ha).2, Equiv.symm_apply_apply]
  have val : ∀ a, r.roles a ≠ c → ∀ K, lacking K ≠ a → valOf F c r.tables.2 d (r.party (r.roles a)) K =
      valAt F c r.tables.2 d (fun _ => keyOf F c r.coins (r.roles a) b₀ b₁ (r.party i).sid) (r.party i).sid
        (r.roles (lacking K)) := fun a ha K hK => by
    unfold valOf valAt
    rw [(hr.me ha).2, (all _ ha).2]
    split_ifs with e
    · rfl
    · have : ∀ x y z : Fin 3, x ≠ y → z ≠ x → z ≠ y → third x y = z := by decide
      rw [← (key' _ ha).2, this _ _ _ ha (r.roles.injective.ne hK) e]
  have own : Own F c vs T ρ (r.party i).sid (mkInst p (valOf F c r.tables.2 d (r.party (r.roles (firstRole p))))
      (valOf F c r.tables.2 d (r.party (r.roles (secondRole p))))) :=
    ⟨k, view c r, b₀, b₁, hk, e1, Prod.ext (key' _ c1).1 (key' _ c2).1, 
      mkInst_congr p (val _ n1) (val _ n2 _ (lacking_second p ▸ (second_ne_first p).symm))⟩
  have fin : ∃ a₁ a₂, Mine F c r.tables.2 T d (r.party (r.roles (firstRole p))) p g a₁ ∧
      Mine F c r.tables.2 T d (r.party (r.roles (secondRole p))) p g a₂ ∧ Passes a₁ a₂ := by
    obtain ⟨a, rfl⟩ := r.roles.surjective i
    have ha : a ≠ p := fun e => hi (e ▸ hc.symm)
    rw [role a hi] at hP
    rw [hc, roles_third _ ha, ← hc] at m2
    have : ∀ p a : Fin 3, a ≠ p → (a = firstRole p ∧ third p a = secondRole p) ∨
        (a ≠ firstRole p ∧ a = secondRole p ∧ third p a = firstRole p) := by decide
    rcases this p a ha with ⟨e, e'⟩ | ⟨ne, e, e'⟩
    · exact ⟨f', f, e ▸ m1, e' ▸ m2, hP.1 e⟩
    · exact ⟨f, f', e' ▸ m2, e ▸ m1, hP.2 ne⟩
  obtain ⟨a₁, a₂, m1, m2, hP⟩ := fin
  obtain ⟨-, m1, ind⟩ := m1.resolve_right fun h => h.1 (role _ n1)
  obtain ⟨-, m2⟩ := m2.resolve_left fun h => absurd ((role _ n2).symm.trans h.1) (second_ne_first p)
  rw [(all _ n1).2] at m1
  rw [(all _ n2).2] at m2
  refine esc_of_finals hE own m1 m2 hP (fun δ x lv hx h => hf.2 (holds_of hr hx ?_)) ω
  rw [← ind, mkInst_congr p (fun _ _ => rfl) (val₂' := valOf F c r.tables.2 d (r.party (r.roles (secondRole p))))]
  · exact h
  · unfold valOf valAt
    rw [(hr.me n2).2, lacking_second, if_neg n1, if_neg n1]

end Nunatak.Engine.Keygen.Sound
