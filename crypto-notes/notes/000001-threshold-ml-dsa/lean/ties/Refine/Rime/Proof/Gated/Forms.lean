import Refine.Rime.Proof.Gated.Eval
import Refine.Rime.Proof.KeygenForms
/-! # Bound sessions: the rounds of key generation as expressions in the values of the hash -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
set_option linter.unusedSectionVars false
open Classical Common Rime.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) (p : Description (G φ κ)) (s : Key) (i : Party (G φ κ)) (draw rs : Dig)
theorem run_round1 (fresh : Key) : let d : Dig := Tie.hk O (.run s (pid O p) fresh); let r : Dig := Tie.hk O (.draw d (pid O p) .role)
    run O fresh (BoundSessions.Model.round1 p s i) = some (.one (firstAt O p i d r), .one d r (firstAt O p i d r)) := by
  intro d r
  simp only [BoundSessions.Model.round1, run_bind, run_H, run_lift, value_sample, Option.bind_some]
  rw [run_mapM_some O fresh _ _ (fun j => Tie.hk O (.dealDigest (pid O p) i j (seedsAt O r i j))) fun j _ => by
    simp only [run_bind, run_dealSeeds, Option.bind_some, run_H]; rfl]
  rfl

theorem run_one (mine : FirstEntry) (e : Party (G φ κ) → FirstEntry) (h : ∀ j, Shaped j (.one (e j))) :
    let vw₁ := viewOf O (pid O p) 1 fun j => .one (e j)
    run O () (BoundSessions.Model.round tests p s i (.one draw rs mine) (.one e)) = if e i = mine ∧ firstBlame O p e = none then
      (secondSig O s i draw rs vw₁).map fun x => (.two (secondAt O draw rs vw₁, x), some (.two draw rs vw₁ e (secondAt O draw rs vw₁, x)))
      else none := by
  intro vw₁
  simp only [BoundSessions.Model.round, tests, run_bind, run_H, Option.bind_some, run_test, if_true, run_all, ite_bind, run_view, run_identitySign,
    run_pure, ite_some_iff, List.mem_filter, decide_eq_true_eq]
  have key : (∀ j ∈ parties (G φ κ), ∀ k, k ∈ above j ∧ sent j k = [] → (e j).deal j k = some (Tie.hk O (.dealDigest (pid O p) j k []))) ↔
      firstBlame O p e = none := by
    simp only [firstBlame, unnamed_none]
    exact forall₂_congr fun j _ => ⟨fun a ⟨k, b, c, d⟩ => d (a k ⟨b, c⟩), fun a k b => not_not.1 fun d => a ⟨k, b.1, b.2, d⟩⟩
  by_cases h1 : e i = mine
  · rw [if_pos ⟨h1, h⟩]
    by_cases h2 : firstBlame O p e = none
    · rw [if_pos (by exact key.2 h2), if_pos ⟨h1, h2⟩, Option.map_eq_bind]; rfl
    · rw [if_neg (by exact fun c => h2 (key.1 c)), if_neg fun c => h2 c.2]
  · rw [if_neg fun c => h1 c.1, if_neg fun c => h1 c.1]

theorem run_two (vw₁ : Dig) (e₁ mine) (e : Party (G φ κ) → SecondEntry (G φ κ) × B 4627) :
    let vw₂ := viewOf O vw₁ 2 fun j => .two (e j).1
    let x : Key × Dig := Tie.hk O (.rho vw₁ fun j => (e j).1.coin)
    let e₂ := fun j => (e j).1
    run O () (BoundSessions.Model.round tests p s i (.two draw rs vw₁ e₁ mine) (.two e)) = if e i = mine ∧ secondBlame O p vw₁ e₁ e = none then
      (piecesAt O i rs x.2).map fun E => let m := thirdAt O i draw rs vw₂ x.1 x.2 e₂ E
        (.three m ((above i).map (parcelAt O i draw rs vw₂ e₂)),
          some (.three draw rs vw₁ vw₂ e₁ x.1 x.2 (fun j => if i < j then (giveAt O i draw vw₂ e₂ j, upAt O i draw vw₂ e₂ j) else 0) m))
      else none := by
  intro vw₂ x e₂
  simp only [BoundSessions.Model.round, tests, run_bind, run_H, Option.bind_some, run_test, run_all, ite_bind, run_view, ite_some_iff,
    secondBlame, orElse_none, naming_none, unnamed_none, run_expandA]
  by_cases h1 : e i = mine
  swap
  · rw [if_neg h1, if_neg fun c => h1 c.1]
  rw [if_pos h1]
  split
  swap
  · rename_i c; rw [if_neg fun d => c fun j hj => not_not.1 (d.2.1 j hj)]
  rename_i c1
  split
  swap
  · rename_i c; rw [if_neg fun d => c fun j => not_not.1 (d.2.2.1 j (mem_parties j))]
  rename_i c2
  split
  swap
  · rename_i c; rw [if_neg fun d => c fun j hj => not_not.1 (d.2.2.2 j hj)]
  rename_i c3
  rw [if_pos ⟨h1, fun j hj => not_not.2 (c1 j hj), fun j _ => not_not.2 (c2 j), fun j hj => not_not.2 (c3 j hj)⟩, run_mapM]
  simp only [run_bind, run_H, Option.bind_some, run_piece, piecesAt, Tie.run_piece]
  rw [Option.map_eq_bind]
  refine congrArg _ (funext fun E => ?_)
  rw [run_mapM_some O () _ _ (fun j => (parcelAt O i draw rs vw₂ e₂ j, tagAt O i draw rs vw₂ e₂ j, giveAt O i draw vw₂ e₂ j, upAt O i draw vw₂ e₂ j))
    (fun j _ => by
      simp only [run_bind, run_H, Option.bind_some, run_dealSeeds, run_test, Bool.false_eq_true, false_imp_iff, if_true, run_pure]
      rfl), Option.bind_some, zip_map,
    run_mapM_some O () _ _ (fun y => pairIdAt O i x.2 y.2.2.2.1 y.1) (fun y _ => by
      simp only [run_bind, run_H, Option.bind_some, run_keyId]; rfl), Option.bind_some]
  simp only [run_ite, run_bind, run_H, Option.bind_some, run_test, Bool.false_eq_true, false_imp_iff, if_true, run_pure, run_keyId,
    List.map_map, above_map, Function.comp_def, thirdAt, imagesAt, openingAt]
  have hu : (fun j => (Option.map (fun y : Parcel (G φ κ) × Dig × Dig × Dig => y.2.2) (if i < j then
      some (parcelAt O i draw rs vw₂ e₂ j, tagAt O i draw rs vw₂ e₂ j, giveAt O i draw vw₂ e₂ j, upAt O i draw vw₂ e₂ j) else none)).getD 0) =
      fun j => if i < j then (giveAt O i draw vw₂ e₂ j, upAt O i draw vw₂ e₂ j) else 0 := funext fun j => by split <;> rfl
  rw [hu]
  split <;> rfl

/-- The lock of a pair on a view. -/
def lockAt (ps V : Dig) : Seed := hk O (.lock ps V)
/-- The entry of round 4 from the values of pairs ps: the locked opening, then the locks for the dealers below. -/
def lockedAt (vw₂ vw₃ : Dig) (ps : Party (G φ κ) → Dig) : List Seed :=
  (openingAt O i rs vw₂).elim [] (fun op => [BoundSessions.unlock op ((above i).map fun j => lockAt O (ps j) vw₃)]) ++
    (BoundSessions.dealers i).map fun j => lockAt O (ps j) vw₃
theorem run_three (vw₁ vw₂ : Dig) (x : Party (G φ κ) → Parcel (G φ κ)) (e₁ rho sid upper mine) (e : Party (G φ κ) → ThirdEntry (G φ κ))
    (h : Tie.Fits i 3 (.three e x)) : let vw₃ := viewOf O vw₂ 3 fun j => .three (e j)
    let m := lockedAt O i rs vw₂ vw₃ fun j => if j < i then downAt O i draw vw₁ vw₂ x j else (upper j).2
    run O () (BoundSessions.Model.round tests p s i (.three draw rs vw₁ vw₂ e₁ rho sid upper mine) (.three e x)) =
      if e i = mine ∧ (∀ j ∈ below i, Tagged O i draw vw₁ vw₂ x e j) ∧ ∀ j ∈ below i, Dealt O p i draw vw₁ vw₂ x e₁ j then
        some (.four m, some (.four draw rs vw₂ vw₃ rho sid e
          (fun j => if j < i then Tie.hk O (.give (downAt O i draw vw₁ vw₂ x j)) else (upper j).1)
          (fun j => if j < i then gotAt O i draw vw₁ vw₂ x j else []) m))
      else none := by
  intro vw₃ m
  simp only [BoundSessions.Model.round, run_bind, run_H, Option.bind_some, run_test, ite_bind]
  by_cases h1 : e i = mine
  swap
  · rw [if_neg fun c => h1 c.1, if_neg fun c => h1 c.1]
  rw [if_pos ⟨h1, h.2.2, h.2.1⟩]
  by_cases c : e i = mine ∧ (∀ j ∈ below i, Tagged O i draw vw₁ vw₂ x e j) ∧ ∀ j ∈ below i, Dealt O p i draw vw₁ vw₂ x e₁ j
  · rw [if_pos c, run_mapM_some O () _ _ (fun j => (gotAt O i draw vw₁ vw₂ x j, (Tie.hk O (.give (downAt O i draw vw₁ vw₂ x j)) : Dig),
        downAt O i draw vw₁ vw₂ x j)) (fun j hj => by
        simp only [run_bind, run_H, Option.bind_some, run_test, ite_bind, run_pure]
        rw [if_pos (by exact c.2.1 j hj), if_pos (by exact c.2.2 j hj)]; rfl)]
    have e1 : ∀ j, (Option.map (fun y : List Key × Dig × Dig => y.2) (if j < i then some (gotAt O i draw vw₁ vw₂ x j,
        (Tie.hk O (.give (downAt O i draw vw₁ vw₂ x j)) : Dig), downAt O i draw vw₁ vw₂ x j) else none)).getD (upper j) =
        (if j < i then Tie.hk O (.give (downAt O i draw vw₁ vw₂ x j)) else (upper j).1,
          if j < i then downAt O i draw vw₁ vw₂ x j else (upper j).2) := fun j => by split <;> rfl
    have e2 : ∀ j, (Option.map (fun y : List Key × Dig × Dig => y.1) (if j < i then some (gotAt O i draw vw₁ vw₂ x j,
        (Tie.hk O (.give (downAt O i draw vw₁ vw₂ x j)) : Dig), downAt O i draw vw₁ vw₂ x j) else none)).getD [] =
        if j < i then gotAt O i draw vw₁ vw₂ x j else [] := fun j => by split <;> rfl
    simp only [Option.bind_some, run_view, below_map, e1, e2, run_ite, run_bind, run_pure, run_H]
    have lk (l : List (Party (G φ κ))) (f : Party (G φ κ) → Dig) (V : Dig) : run O () (l.mapM fun j => BoundSessions.H (.lock (f j) V)) =
        some (l.map fun j => lockAt O (f j) V) := run_mapM_some O () l _ _ fun _ _ => run_H O () _
    erw [lk (above i), lk (BoundSessions.dealers i)]
    simp only [below_map, e1, m, lockedAt, openingAt]
    split <;> rfl
  · rw [if_neg c, run_mapM_none O () _ _ ?_]; · rfl
    by_contra d
    push Not at d
    refine c ⟨h1, fun j hj => ?_, fun j hj => ?_⟩ <;> have := d j hj <;>
      simp only [run_bind, run_H, Option.bind_some, run_test, ite_bind, run_pure] at this <;> by_contra n
    · exact this (if_neg (by exact n))
    · apply this; split
      · exact if_neg (by exact n)
      · rfl
/-- The view after round 4. -/
def lastView (vw₃ : Dig) (e : Party (G φ κ) → List Seed) : Dig := hk O (.view vw₃ 4 ((parties _).map fun j => hk O (.entry (.ofFour (e j)))) [])
theorem run_four (vw₂ vw₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party (G φ κ) → ThirdEntry (G φ κ)) (ps : Party (G φ κ) → Dig)
    (got : Party (G φ κ) → List Key) (hρ : ρ ∈ served) (mine) (l : Party (G φ κ) → List Seed)
    (h : ∀ j, (l j).length = BoundSessions.fourLength j) : let e := BoundSessions.openingOf l
    let P := published O vw₂ e₃ e rho sid; let vw₄ := lastView O vw₃ l
    let b := boxAt O s i (keyNameAt O p vw₄ P) (flat (secretAt O i rs ps got))
    run O () (BoundSessions.Model.round tests p s i (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) (.four l)) =
      if l i = mine ∧ fourthBlame O vw₂ e₃ e = none then (Tie.run O () (load P i (secretAt O i rs ps got))).bind fun _ =>
        (φ.sign (Tie.hk O (.identity s)) (context "certify") (B.bytes (n := 64) (Tie.hk O (.certify (keyNameAt O p vw₄ P) (number i) b)))
          (Tie.hk O (.draw draw vw₄ .sig))).map fun x => (.certification vw₄ P (b, x), none)
      else none := by
  intro e P vw₄ b
  obtain ⟨t1, t2, -⟩ := masked_sizes hρ
  rw [BoundSessions.Model.round, run_bind, run_test, ite_bind]
  by_cases h1 : l i = mine
  swap
  · rw [if_neg fun c => h1 c.1, if_neg fun c => h1 c.1]
  rw [if_pos ⟨h1, h⟩, run_bind]
  have key := fourthBlame_none O vw₂ e₃ e
  by_cases h2 : ∀ j ∈ parties (G φ κ), ¬ ∃ op ∈ e j, (e₃ j).images.map (·.1) ≠ some (Tie.hk O (.image vw₂ j op)).1
  swap
  · rw [if_neg fun c => h2 (key.1 c.2).1, run_mapM_none O () _ _ ?_]; · rfl
    push Not at h2
    obtain ⟨j, hj, op, ho, hn⟩ := h2
    refine ⟨j, hj, ?_⟩
    rw [show BoundSessions.openingOf l j = some op from ho]
    simp only [Option.elim_some, run_bind, run_H, Option.bind_some, run_test]
    rw [if_neg (by exact hn)]; rfl
  rw [run_mapM_some O () _ _ (fun j => (e j).elim [] fun op => List.ofFn (Tie.hk O (.image vw₂ j op)).2) (fun j hj => by
    show run O () ((e j).elim _ _) = _
    cases ho : e j with
    | none => rfl
    | some op =>
      simp only [Option.elim_some, run_bind, run_H, Option.bind_some, run_test]
      rw [if_pos (by exact not_not.1 fun c => h2 j hj ⟨op, ho, c⟩)]; rfl), Option.bind_some]
  have hi : ∀ C : PieceSet (G φ κ), (do
      let j ← dealer C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[(dealtBy j).idxOf C]?) (← (← ((parties (G φ κ)).map fun j => (e j).elim [] fun op =>
        List.ofFn (Tie.hk O (.image vw₂ j op)).2)[j.val]?)[(dealtBy j).idxOf C]?))) = imageOf O vw₂ e₃ e C := fun C => by
    unfold imageOf
    cases dealer C with
    | none => rfl
    | some j =>
      simp only [parties_map, Option.bind_eq_bind, Option.bind_some]
      cases e j <;> cases (e₃ j).images <;> simp
  have hi' := funext fun C => congrArg (Option.getD · 0) (hi C)
  beta_reduce at hi'
  dsimp only
  rw [hi', run_bind, run_test, ite_bind]
  simp only [hi]
  have h3 : (∀ C, (imageOf O vw₂ e₃ e C).isSome) ↔ ∀ j ∈ parties (G φ κ), ¬ ∃ C ∈ dealtBy j, imageOf O vw₂ e₃ e C = none := by
    refine ⟨fun a j _ ⟨C, _, c⟩ => by simpa [c] using a C, fun a C => ?_⟩
    obtain ⟨j, hj⟩ := dealer_some (G := G φ κ) (by show 1 ≤ ρ.t; omega) t2 C
    exact Option.isSome_iff_ne_none.2 fun c => a j (mem_parties j) ⟨C, (mem_dealtBy j C).2 hj, c⟩
  by_cases h4 : ∀ C, (imageOf O vw₂ e₃ e C).isSome
  swap
  · rw [if_neg h4, if_neg fun c => h4 (h3.2 (key.1 c.2).2)]
  rw [if_pos h4, if_pos ⟨h1, key.2 ⟨h2, h3.1 h4⟩⟩]
  rw [run_bind, run_view, Option.bind_some, run_bind, run_H, Option.bind_some, run_bind, run_H, Option.bind_some, run_bind, run_H,
    Option.bind_some, run_bind, run_mapM_some O () _ _ (fun j => Tie.hk O (.pairKey (ps j))) (fun _ _ => rfl), Option.bind_some, run_bind,
    run_mapM_some O () _ _ (heldSeedAt O i rs got) (fun C hC => by
      obtain ⟨j, hj, -⟩ := dealer_le ((mem_held i C).1 hC)
      simp only [heldSeedAt, hj, Option.elim_some]; split <;> rfl), Option.bind_some]
  have hb := unbox_boxAt O s i (keyNameAt O p vw₄ P) (flat (secretAt O i rs ps got)) (by
    rw [flat_length, secretAt_length]; exact Nat.mul_le_mul_left _ (secretLength_le i))
  rw [run_bind, run_H, Option.bind_some, run_bind, run_H, Option.bind_some, run_bind, run_H, Option.bind_some, run_bind]
  erw [run_unbox, hb]
  simp only [run_bind, run_H, run_test, Option.bind_some, keys_flat, run_discard, run_load', Option.map_map, tests, Bool.false_eq_true, false_imp_iff, if_true, run_identitySign, run_pure,
    Option.bind_map]
  refine congrArg _ (funext fun _ => ?_)
  rw [Option.map_eq_bind]; rfl
end Rime.Tie.Gated
