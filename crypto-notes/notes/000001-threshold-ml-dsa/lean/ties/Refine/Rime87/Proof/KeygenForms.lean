import Refine.Rime87.Proof.Entries
import Refine.Rime87.Proof.Eval
/-! # The rounds of key generation as expressions in the values of the hash -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Common Rime.Mldsa87.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) (p : Description (G φ κ)) (s : Key) (i : Party (G φ κ))

theorem masked_sizes (h : ρ ∈ served) : 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 8 :=
  (allowed_sizes ρ (served_rows h)).1
theorem naming_none {l : List (Party (G φ κ))} {P : Party (G φ κ) → Prop} : naming l P = none ↔ ∀ j ∈ l, ¬ P j := by
  simp [naming]
theorem unnamed_none {l : List (Party (G φ κ))} {P : Party (G φ κ) → Prop} : unnamed l P = none ↔ ∀ j ∈ l, ¬ P j := by
  simp [unnamed]
theorem orElse_none {α : Type} {a b : Option α} : (a <|> b) = none ↔ a = none ∧ b = none := by cases a <;> simp
theorem zip_map {ι α : Type} (l : List ι) (g : ι → α) : l.zip (l.map g) = l.map fun j => (j, g j) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem below_map {G : Setting} {α : Type} (i j : Party G) (g : Party G → α) :
    ((below i).map g)[j.val]? = if j < i then some (g j) else none := by
  split
  · rw [List.getElem?_map, below_get i j ‹_›]; rfl
  · exact List.getElem?_eq_none (by rw [List.length_map, below_length]; exact Fin.le_def.1 (not_lt.1 ‹_›))
theorem above_map {G : Setting} {α : Type} (i j : Party G) (g : Party G → α) :
    ((above i).map g)[(above i).idxOf j]? = if i < j then some (g j) else none := by
  split
  · rw [List.getElem?_map, List.getElem?_idxOf ((mem_above ..).2 ‹_›)]; rfl
  · rw [List.idxOf_eq_length (by simpa using ‹¬ i < j›)]; simp
theorem parties_map {G : Setting} {α : Type} (j : Party G) (g : Party G → α) : ((parties G).map g)[j.val]? = some (g j) := by
  simp [parties]

/-! ## Round 1 -/
variable (draw rs : Dig)
def firstAt : FirstEntry := ⟨hk O (.draw draw (pid O p) .nonce), hk O (.coin (pid O p) i (hk O (.dealDraw rs .coin))),
  (above i).map fun j => hk O (.dealDigest (pid O p) i j (seedsAt O rs i j))⟩
theorem run_round1 (fresh : Key) : let d : Dig := hk O (.run s (pid O p) fresh); let r : Dig := hk O (.draw d (pid O p) .role)
    run O fresh (Model.round1 p s i) = some (.one (firstAt O p i d r), .one d r (firstAt O p i d r)) := by
  intro d r
  simp only [Model.round1, run_bind, run_H, run_lift, value_sample, Option.bind_some]
  rw [run_mapM_some O fresh _ _ (fun j => hk O (.dealDigest (pid O p) i j (seedsAt O r i j))) fun j _ => by
    simp only [run_bind, run_dealSeeds, Option.bind_some, run_H]; rfl]
  rfl

/-! ## The reply to round 1 -/
def secondAt (vw₁ : Dig) : SecondEntry (G φ κ) := ⟨φ.ek (hk O (.draw draw vw₁ .kem)), hk O (.dealDraw rs .coin)⟩
def secondSig (vw₁ : Dig) : Option (B 4627) := φ.sign (hk O (.identity s)) (context "round")
  (B.bytes (n := 64) (hk O (.round vw₁ 2 (number i) (hk O (.entry (.two (secondAt O draw rs vw₁))))))) (hk O (.draw draw vw₁ .sig))
theorem run_one (mine : FirstEntry) (e : Party (G φ κ) → FirstEntry) (h : ∀ j, Shaped j (.one (e j))) :
    let vw₁ := viewOf O (pid O p) 1 fun j => .one (e j)
    run O () (Model.round tests p s i (.one draw rs mine) (.one e)) = if e i = mine ∧ firstBlame O p e = none then
      (secondSig O s i draw rs vw₁).map fun x => (.two (secondAt O draw rs vw₁, x), some (.two draw rs vw₁ e (secondAt O draw rs vw₁, x)))
      else none := by
  intro vw₁
  simp only [Model.round, tests, run_bind, run_H, Option.bind_some, run_test, if_true, run_all, ite_bind, run_view, run_identitySign,
    run_pure, ite_some_iff, List.mem_filter, decide_eq_true_eq]
  have key : (∀ j ∈ parties (G φ κ), ∀ k, k ∈ above j ∧ sent j k = [] → (e j).deal j k = some (hk O (.dealDigest (pid O p) j k []))) ↔
      firstBlame O p e = none := by
    simp only [firstBlame, unnamed_none]
    exact forall₂_congr fun j _ => ⟨fun a ⟨k, b, c, d⟩ => d (a k ⟨b, c⟩), fun a k b => not_not.1 fun d => a ⟨k, b.1, b.2, d⟩⟩
  by_cases h1 : e i = mine
  · rw [if_pos ⟨h1, h⟩]
    by_cases h2 : firstBlame O p e = none
    · rw [if_pos (by exact key.2 h2), if_pos ⟨h1, h2⟩, Option.map_eq_bind]; rfl
    · rw [if_neg (by exact fun c => h2 (key.1 c)), if_neg fun c => h2 c.2]
  · rw [if_neg fun c => h1 c.1, if_neg fun c => h1 c.1]

/-! ## The reply to round 2 -/
section
variable (vw₂ : Dig) (rho : Key) (sid : Dig) (e : Party (G φ κ) → SecondEntry (G φ κ))
def encAt (j : Party (G φ κ)) : B 1568 × Key := φ.enc (e j).ek (hk O (.draw draw vw₂ (.m (number j) (e j).ek)))
def upAt (j : Party (G φ κ)) : Dig := hk O (.pair (encAt O draw vw₂ e j).2 vw₂ (number i) (number j) (encAt O draw vw₂ e j).1)
def parcelAt (j : Party (G φ κ)) : Parcel (G φ κ) :=
  ((encAt O draw vw₂ e j).1, hide (seedsAt O rs i j) (hk O (.pad (upAt O i draw vw₂ e j))))
def tagAt (j : Party (G φ κ)) : Dig := hk O (.tag (upAt O i draw vw₂ e j) (parcelAt O i draw rs vw₂ e j).2)
def giveAt (j : Party (G φ κ)) : Dig := hk O (.give (upAt O i draw vw₂ e j))
def piecesAt : Option (List (Fin 64 × Pair)) := (dealtBy i).mapM fun C => run O () (piece (hk O (.dealDraw rs (.seed C))) sid C)
def openingAt : Option Seed := if dealtBy i = [] then none else some (hk O (.dealDraw rs (.opening vw₂)))
def imagesAt (E : List (Fin 64 × Pair)) : Option (Dig × List Wide) := (openingAt O i rs vw₂).map fun op =>
  ((hk O (.image vw₂ i op)).1, List.zipWith Wide.xor (E.map fun y => Wide.of (image (O.matrix rho) y.2))
    (List.ofFn (hk O (.image vw₂ i op)).2))
def rootIdAt : Dig := keyIdAt O (hk O (.rootKey (hk O (.dealDraw rs .root)))).1 sid i i
def pairIdAt (ps : Dig) (j : Party (G φ κ)) : Dig := keyIdAt O (hk O (.pairKey ps)) sid i j
def thirdAt (E : List (Fin 64 × Pair)) : ThirdEntry (G φ κ) := ⟨(above i).map (tagAt O i draw rs vw₂ e), rootIdAt O i rs sid,
  (above i).map fun j => pairIdAt O i sid (giveAt O i draw vw₂ e j) j, none, imagesAt O i rs vw₂ rho E⟩
end
theorem run_two (vw₁ : Dig) (e₁ mine) (e : Party (G φ κ) → SecondEntry (G φ κ) × B 4627) :
    let vw₂ := viewOf O vw₁ 2 fun j => .two (e j).1
    let x : Key × Dig := hk O (.rho vw₁ fun j => (e j).1.coin)
    let e₂ := fun j => (e j).1
    run O () (Model.round tests p s i (.two draw rs vw₁ e₁ mine) (.two e)) = if e i = mine ∧ secondBlame O p vw₁ e₁ e = none then
      (piecesAt O i rs x.2).map fun E => let m := thirdAt O i draw rs vw₂ x.1 x.2 e₂ E
        (.three m ((above i).map (parcelAt O i draw rs vw₂ e₂)),
          some (.three draw rs vw₁ vw₂ e₁ x.1 x.2 (fun j => if i < j then giveAt O i draw vw₂ e₂ j else 0) m))
      else none := by
  intro vw₂ x e₂
  simp only [Model.round, tests, run_bind, run_H, Option.bind_some, run_test, run_all, ite_bind, run_view, ite_some_iff,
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
  simp only [run_bind, run_H, Option.bind_some]
  rw [Option.map_eq_bind]
  refine congrArg _ (funext fun E => ?_)
  rw [run_mapM_some O () _ _ (fun j => (parcelAt O i draw rs vw₂ e₂ j, tagAt O i draw rs vw₂ e₂ j, giveAt O i draw vw₂ e₂ j))
    (fun j _ => by
      simp only [run_bind, run_H, Option.bind_some, run_dealSeeds, run_test, Bool.false_eq_true, false_imp_iff, if_true, run_pure]
      rfl), Option.bind_some, zip_map,
    run_mapM_some O () _ _ (fun y => pairIdAt O i x.2 y.2.2.2 y.1) (fun y _ => by
      simp only [run_bind, run_H, Option.bind_some, run_keyId]; rfl), Option.bind_some]
  simp only [run_ite, run_bind, run_H, Option.bind_some, run_test, Bool.false_eq_true, false_imp_iff, if_true, run_pure, run_keyId,
    List.map_map, above_map, Function.comp_def, thirdAt, imagesAt, openingAt]
  have hu : (fun j => (Option.map (fun y : Parcel (G φ κ) × Dig × Dig => y.2.2) (if i < j then
      some (parcelAt O i draw rs vw₂ e₂ j, tagAt O i draw rs vw₂ e₂ j, giveAt O i draw vw₂ e₂ j) else none)).getD 0) =
      fun j => if i < j then giveAt O i draw vw₂ e₂ j else 0 := funext fun j => by split <;> rfl
  rw [hu]
  split <;> rfl

/-! ## The reply to round 3 -/
section
variable (vw₁ vw₂ : Dig) (x : Party (G φ κ) → Parcel (G φ κ))
def downAt (j : Party (G φ κ)) : Dig := hk O (.pair (φ.dec (hk O (.draw draw vw₁ .kem)) (x j).1) vw₂ (number j) (number i) (x j).1)
def gotAt (j : Party (G φ κ)) : List Key := hide (x j).2 (hk O (.pad (downAt O i draw vw₁ vw₂ x j)))
def Tagged (e : Party (G φ κ) → ThirdEntry (G φ κ)) (j : Party (G φ κ)) : Prop :=
  (e j).tags[(above j).idxOf i]? = some (hk O (.tag (downAt O i draw vw₁ vw₂ x j) (x j).2))
def Dealt (e₁ : Party (G φ κ) → FirstEntry) (j : Party (G φ κ)) : Prop :=
  (e₁ j).deal j i = some (hk O (.dealDigest (pid O p) j i (gotAt O i draw vw₁ vw₂ x j)))
theorem run_three (e₁ rho sid upper mine) (e : Party (G φ κ) → ThirdEntry (G φ κ)) (h : Fits i 3 (.three e x)) :
    run O () (Model.round tests p s i (.three draw rs vw₁ vw₂ e₁ rho sid upper mine) (.three e x)) =
      if e i = mine ∧ (∀ j ∈ below i, Tagged O i draw vw₁ vw₂ x e j) ∧ ∀ j ∈ below i, Dealt O p i draw vw₁ vw₂ x e₁ j then
        some (.four (openingAt O i rs vw₂), some (.four draw rs vw₂ (viewOf O vw₂ 3 fun j => .three (e j)) rho sid e
          (fun j => if j < i then hk O (.give (downAt O i draw vw₁ vw₂ x j)) else upper j)
          (fun j => if j < i then gotAt O i draw vw₁ vw₂ x j else []) (openingAt O i rs vw₂)))
      else none := by
  simp only [Model.round, run_bind, run_H, Option.bind_some, run_test, ite_bind]
  by_cases h1 : e i = mine
  swap
  · rw [if_neg fun c => h1 c.1, if_neg fun c => h1 c.1]
  rw [if_pos ⟨h1, h.2.2, h.2.1⟩]
  by_cases c : e i = mine ∧ (∀ j ∈ below i, Tagged O i draw vw₁ vw₂ x e j) ∧ ∀ j ∈ below i, Dealt O p i draw vw₁ vw₂ x e₁ j
  · rw [if_pos c, run_mapM_some O () _ _ (fun j => (gotAt O i draw vw₁ vw₂ x j, (hk O (.give (downAt O i draw vw₁ vw₂ x j)) : Dig)))
      (fun j hj => by
        simp only [run_bind, run_H, Option.bind_some, run_test, ite_bind, run_pure]
        rw [if_pos (by exact c.2.1 j hj), if_pos (by exact c.2.2 j hj)]; rfl)]
    simp only [Option.bind_some, run_view, below_map, run_ite, run_pure, run_map, run_H, openingAt, Option.map_some]
    have e1 : ∀ j, (Option.map (fun y : List Key × Dig => y.2) (if j < i then some (gotAt O i draw vw₁ vw₂ x j,
        (hk O (.give (downAt O i draw vw₁ vw₂ x j)) : Dig)) else none)).getD (upper j) =
        if j < i then hk O (.give (downAt O i draw vw₁ vw₂ x j)) else upper j := fun j => by split <;> rfl
    have e2 : ∀ j, (Option.map (fun y : List Key × Dig => y.1) (if j < i then some (gotAt O i draw vw₁ vw₂ x j,
        (hk O (.give (downAt O i draw vw₁ vw₂ x j)) : Dig)) else none)).getD [] =
        if j < i then gotAt O i draw vw₁ vw₂ x j else [] := fun j => by split <;> rfl
    simp only [run_bind, run_pure, run_map, run_H, Option.bind_some, Option.map_some, e1, e2]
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
end

/-! ## The reply to round 4 -/
section
variable (vw₂ vw₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party (G φ κ) → ThirdEntry (G φ κ)) (ps : Party (G φ κ) → Dig)
  (got : Party (G φ κ) → List Key)
def heldSeedAt (C : PieceSet (G φ κ)) : Key := (dealer C).elim 0 fun j =>
  if j = i then hk O (.dealDraw rs (.seed C)) else (got j).getD ((sent j i).idxOf C) 0
def secretAt : List Key := hk O (.dealDraw rs .root) :: ((others i).map fun j => hk O (.pairKey (ps j))) ++ (held i).map (heldSeedAt O i rs got)
theorem secretAt_length : (secretAt O i rs ps got).length = secretLength i := by
  simp [secretAt, secretLength]; omega
def boxAt (gid : Dig) (secret : Bytes) : Box :=
  (xorBytes secret (hk O (.box s (hk O (.mac s gid (number i) secret)))).bytes, hk O (.mac s gid (number i) secret))
theorem unbox_boxAt (gid : Dig) (secret : Bytes) (h : secret.length ≤ 32 * (G φ κ).width) :
    run O () (unbox s gid (number i) (boxAt O s i gid secret)) = some secret := by
  have : unmasked O s (boxAt O s i gid secret) = secret := xorBytes_twice _ _ (by simpa using h)
  rw [run_unbox, this, if_pos (by rfl)]
def keyNameAt (vw : Dig) (P : Public (G φ κ)) : Dig := hk O (.group (pid O p) vw (hk O (.publicValues P)))
theorem fourthBlame_none (e : Party (G φ κ) → Option Seed) : fourthBlame O vw₂ e₃ e = none ↔
    (∀ j ∈ parties (G φ κ), ¬ ∃ op ∈ e j, (e₃ j).images.map (·.1) ≠ some (hk O (.image vw₂ j op)).1) ∧
      ∀ j ∈ parties (G φ κ), ¬ ∃ C ∈ dealtBy j, imageOf O vw₂ e₃ e C = none := by
  rw [fourthBlame, orElse_none, unnamed_none, unnamed_none]
theorem run_four (hρ : ρ ∈ served) (mine) (e : Party (G φ κ) → Option Seed) (h : ∀ j, Shaped j (.four (e j))) :
    let P := published O vw₂ e₃ e rho sid; let vw₄ := viewOf O vw₃ 4 fun j => .four (e j)
    let b := boxAt O s i (keyNameAt O p vw₄ P) (flat (secretAt O i rs ps got))
    run O () (Model.round tests p s i (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) (.four e)) =
      if e i = mine ∧ fourthBlame O vw₂ e₃ e = none then (run O () (load P i (secretAt O i rs ps got))).bind fun _ =>
        (φ.sign (hk O (.identity s)) (context "certify") (B.bytes (n := 64) (hk O (.certify (keyNameAt O p vw₄ P) (number i) b)))
          (hk O (.draw draw vw₄ .sig))).map fun x => (.certification vw₄ P (b, x), none)
      else none := by
  intro P vw₄ b
  obtain ⟨t1, t2, -⟩ := masked_sizes hρ
  rw [Model.round, run_bind, run_test, ite_bind]
  by_cases h1 : e i = mine
  swap
  · rw [if_neg fun c => h1 c.1, if_neg fun c => h1 c.1]
  rw [if_pos ⟨h1, h⟩, run_bind]
  have key := fourthBlame_none O vw₂ e₃ e
  by_cases h2 : ∀ j ∈ parties (G φ κ), ¬ ∃ op ∈ e j, (e₃ j).images.map (·.1) ≠ some (hk O (.image vw₂ j op)).1
  swap
  · rw [if_neg fun c => h2 (key.1 c.2).1, run_mapM_none O () _ _ ?_]; · rfl
    push Not at h2
    obtain ⟨j, hj, op, ho, hn⟩ := h2
    refine ⟨j, hj, ?_⟩
    rw [show e j = some op from ho]
    simp only [Option.elim_some, run_bind, run_H, Option.bind_some, run_test]
    rw [if_neg hn]; rfl
  rw [run_mapM_some O () _ _ (fun j => (e j).elim [] fun op => List.ofFn (hk O (.image vw₂ j op)).2) (fun j hj => by
    cases ho : e j with
    | none => rfl
    | some op =>
      simp only [Option.elim_some, run_bind, run_H, Option.bind_some, run_test]
      rw [if_pos (not_not.1 fun c => h2 j hj ⟨op, ho, c⟩)]; rfl), Option.bind_some]
  have hi : ∀ C : PieceSet (G φ κ), (do
      let j ← dealer C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[(dealtBy j).idxOf C]?) (← (← ((parties (G φ κ)).map fun j => (e j).elim [] fun op =>
        List.ofFn (hk O (.image vw₂ j op)).2)[j.val]?)[(dealtBy j).idxOf C]?))) = imageOf O vw₂ e₃ e C := fun C => by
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
    Option.bind_some, run_bind, run_mapM_some O () _ _ (fun j => hk O (.pairKey (ps j))) (fun _ _ => rfl), Option.bind_some, run_bind,
    run_mapM_some O () _ _ (heldSeedAt O i rs got) (fun C hC => by
      obtain ⟨j, hj, -⟩ := dealer_le ((mem_held i C).1 hC)
      simp only [heldSeedAt, hj, Option.elim_some]; split <;> rfl), Option.bind_some]
  have hb := unbox_boxAt O s i (keyNameAt O p vw₄ P) (flat (secretAt O i rs ps got)) (by
    rw [flat_length, secretAt_length]; exact Nat.mul_le_mul_left _ (secretLength_le i))
  rw [run_bind, run_H, Option.bind_some, run_bind, run_H, Option.bind_some, run_bind, run_H, Option.bind_some, run_bind]
  erw [hb]
  simp only [run_bind, run_H, run_test, Option.bind_some, keys_flat, run_discard, tests, Bool.false_eq_true, false_imp_iff, if_true, run_identitySign, run_pure,
    Option.bind_map]
  refine congrArg _ (funext fun _ => ?_)
  rw [Option.map_eq_bind]; rfl
end
end Rime.Mldsa87.MaskedForm.Tie
