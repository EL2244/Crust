import Stateless.Proof.Sessions.Inv
/-! # What the steps after the rounding read

Two records of values, `v` and `v'`, that agree where a settled session can read them (`Agree`): everywhere on the low
part and on honest pieces, on `ψ` at the first attempt of a nonce that passes (T1) and (T2), and on the lacking piece's
opening at the attempt that signs. The steps after the rounding then give the same answers under both, if the claims
that `v` takes from the corrupt party are true (`OkTrue`) and the facts of the session's list hold of `v` (`FactsP`). -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

namespace Reads
section Preds
variable (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (S : Session) (v : Values)

/-- The attempt passes (T1) and (T2) on the values `v`. -/
def LowP (i : Item) : Prop := PassesLow t (chal H pk v S i) (v.w1 i) (v.total i).low
/-- The attempt passes (T3) on the values `v`. -/
def RespP (i : Item) : Prop := ∀ k, InResponseWindow ((v.total i).resp k)
/-- The attempt is the first of its nonce that passes (T1) and (T2). -/
def StarP (i : Item) : Prop := (∀ a < i.2, ¬ LowP H pk t S v (i.1, a)) ∧ LowP H pk t S v i
/-- The attempt signs. -/
def SignsP (i : Item) : Prop := StarP H pk t S v i ∧ RespP v i
/-- Every nonce below `ν` fails. -/
def LowerFailP (ν : Index) : Prop := ∀ ν' < ν, ∀ a, ¬ SignsP H pk t S v (ν', a)
/-- The facts that the session's list needs hold of `v`. -/
def FactsP : Prop := ∀ ν : Index, (∀ r ∈ S.items ν, ∀ a : Index, (a : ℕ) < r.1 → ¬ LowP H pk t S v (ν, a)) ∧
  (S.items ν = none → (∃ ν' > ν, (S.items ν').isSome) →
    (∀ a, ¬ SignsP H pk t S v (ν, a)) ∨ ∀ a, ¬ LowP H pk t S v (ν, a))
/-- A claim of `J` that `v` takes is true on its polynomials. -/
def OkTrue (J : Party) : Prop := ∀ i W cl, v.ok J W i cl → ∀ p ∈ cl.ps, cl.val p = v.part W i p
end Preds

section Agree
variable (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (J : Party) (S : Session) (v v' : Values)
/-- What `v'` has of `v` on a session whose listed attempts are settled. -/
structure Agree : Prop where
  w1 : ∀ i, S.Lists i → v'.w1 i = v.w1 i
  g : ∀ i, S.Lists i → v'.g i.1 = v.g i.1
  total : ∀ i, S.Lists i → ∀ p, (p.isRight ∨ StarP H pk t S v i) → v'.total i p = v.total i p
  part : ∀ i, S.Lists i → ∀ W p, (W ≠ J ∨ p.isRight ∨ StarP H pk t S v i) → v'.part W i p = v.part W i p
  ok : ∀ i, S.Lists i → ∀ P W cl, W ≠ J → (v'.ok P W i cl ↔ v.ok P W i cl)
  tag : ∀ i, S.Lists i → ∀ P W ps, P ≠ J → (∀ p ∈ ps, v'.part W i p = v.part W i p) → v'.tag P W i ps = v.tag P W i ps
  opens : ∀ i, S.Lists i → ∀ W, (W ≠ J ∨ (SignsP H pk t S v i ∧ LowerFailP H pk t S v i.1)) → v'.opens W i = v.opens W i
end Agree

/-! ## Basic reads -/
section Basic
variable {H : Bytes → Out} {pk : PK} {t : Vec 6 Fq} {J : Party} {S : Session} {v v' : Values}

theorem mem_lowPolys {p : Poly} : p ∈ lowPolys ↔ p.isRight := by simp [lowPolys]
theorem mem_respPolys {p : Poly} : p ∈ respPolys ↔ p.isLeft := by simp [respPolys]

theorem chal_agree (hA : Agree H pk t J S v v') {i : Item} (hi : S.Lists i) : chal H pk v' S i = chal H pk v S i := by
  simp only [chal, hA.w1 i hi]

theorem seen_low_true {W : Party} {i : Item} {cl : Claim} (h : ∀ p ∈ lowPolys, cl.val p = v.part W i p) :
    (seen v W i cl).low = (v.total i).low := by
  funext k
  simp only [Polys.low, seen]
  rw [h _ (mem_lowPolys.2 rfl), sub_add_cancel]

theorem seen_resp_true {W : Party} {i : Item} {cl : Claim} {k : Fin (5 * 256)} (h : cl.val (.inl k.divNat) = v.part W i (.inl k.divNat)) :
    (seen v W i cl).resp k = (v.total i).resp k := by
  simp only [Polys.resp, seen]
  rw [h, sub_add_cancel]

theorem seen_low_agree (hA : Agree H pk t J S v v') {W : Party} {i : Item} (hi : S.Lists i) (cl : Claim) :
    (seen v' W i cl).low = (seen v W i cl).low := by
  funext k
  simp only [Polys.low, seen]
  rw [hA.total i hi _ (Or.inl rfl), hA.part i hi W _ (Or.inr (Or.inl rfl))]

theorem seen_resp_agree (hA : Agree H pk t J S v v') {W : Party} {i : Item} (hi : S.Lists i)
    (hs : StarP H pk t S v i) (hW : W ≠ J ∨ StarP H pk t S v i) (cl : Claim) :
    (seen v' W i cl).resp = (seen v W i cl).resp := by
  funext k
  simp only [Polys.resp, seen]
  rw [hA.total i hi _ (Or.inr hs), hA.part i hi W _ (hW.elim Or.inl fun h => Or.inr (Or.inr h))]

theorem low6_agree (hA : Agree H pk t J S v v') (m : Claims) {i : Item} (hi : S.Lists i) :
    low6 v' S m i = low6 v S m i := by
  simp only [low6]
  cases m i with
  | none => rfl
  | some cl => exact seen_low_agree hA hi cl

theorem pass7_agree (hA : Agree H pk t J S v v') (m : Claims) {i : Item} (hi : S.Lists i) :
    Pass7 H pk t v' S m i ↔ Pass7 H pk t v S m i := by
  simp only [Pass7, chal_agree hA hi, hA.w1 i hi, low6_agree hA m hi]

theorem upTo_congr {O O' : Item → Prop} (h : ∀ i, S.Lists i → (O' i ↔ O i)) (i : Item) :
    UpTo S O' i ↔ UpTo S O i := by
  simp only [UpTo]
  exact and_congr_right fun _ => forall_congr' fun a => forall_congr' fun _ =>
    forall_congr' fun hl => not_congr (h _ hl)

theorem upTo_pass7_agree (hA : Agree H pk t J S v v') (m : Claims) (i : Item) :
    UpTo S (Pass7 H pk t v' S m) i ↔ UpTo S (Pass7 H pk t v S m) i :=
  upTo_congr (fun _ hi => pass7_agree hA m hi) i

theorem claimOf_agree (hA : Agree H pk t J S v v') {P W : Party} {i : Item} (hi : S.Lists i) (hP : P ≠ J)
    {ps : Finset Poly} (hps : ∀ p ∈ ps, v'.part W i p = v.part W i p) : claimOf v' P W i ps = claimOf v P W i ps := by
  simp only [claimOf, hA.tag i hi P W ps hP hps]
  congr 1; funext p; split_ifs with h
  · exact hps p h
  · rfl
end Basic

/-! ## The first attempt that passes, and the nonces that fail -/
section Truth
variable {H : Bytes → Out} {pk : PK} {t : Vec 6 Fq} {J : Party} {S : Session} {v v' : Values}

theorem starP_unique {ν : Index} {a a' : Index} (h : StarP H pk t S v (ν, a)) (h' : StarP H pk t S v (ν, a')) :
    a = a' := by
  rcases lt_trichotomy a a' with l | e | l
  · exact absurd h.2 (h'.1 a l)
  · exact e
  · exact absurd h'.2 (h.1 a' l)

/-- An attempt that passes (T1) and (T2), with every listed attempt before it failing, is the first that passes, if the
facts of the list hold. -/
theorem starP_of (hF : FactsP H pk t S v) {i : Item} (hi : S.Lists i) (hl : LowP H pk t S v i)
    (hb : ∀ a < i.2, S.Lists (i.1, a) → ¬ LowP H pk t S v (i.1, a)) : StarP H pk t S v i := by
  refine ⟨fun a ha => ?_, hl⟩
  by_cases hla : S.Lists (i.1, a)
  · exact hb a ha hla
  · obtain ⟨r, hr, h1, h2⟩ := hi
    have : (a : ℕ) < r.1 := by
      by_contra hc
      exact hla ⟨r, hr, not_lt.1 hc, lt_trans (Fin.lt_def.1 ha) h2⟩
    exact (hF i.1).1 r hr a this

theorem upTo_before {O : Item → Prop} {i : Item} (hu : UpTo S O i) {a : Index} (ha : a < i.2) (hl : S.Lists (i.1, a)) :
    UpTo S O (i.1, a) :=
  ⟨hl, fun a' ha' hl' => hu.2 a' (lt_trans ha' ha) hl'⟩

/-- The first listed attempt that meets `O`, where `O` is (T1) and (T2) on the listed attempts up to it, is the first
that passes. -/
theorem starP_of_upTo (hF : FactsP H pk t S v) {O : Item → Prop}
    (hO : ∀ j, UpTo S O j → (O j ↔ LowP H pk t S v j)) {i : Item} (hu : UpTo S O i) (ho : O i) :
    StarP H pk t S v i :=
  starP_of hF hu.1 ((hO i hu).1 ho) fun a ha hl h =>
    hu.2 a ha hl (((hO _ (upTo_before hu ha hl)).2 h))

/-- The nonces below a listed one fail, if each listed nonce either opened a first pass that fails (T3) or has no pass
among its listed attempts and lists up to the last attempt. -/
theorem lowerFailP_of (hF : FactsP H pk t S v) {O Fl : Item → Prop}
    (hO : ∀ j, UpTo S O j → (O j ↔ LowP H pk t S v j)) (hFl : ∀ j, UpTo S O j → O j → Fl j → ¬ RespP v j)
    {ν : Index} (hν : (S.items ν).isSome) (h : LowerFailed S O Fl ν) : LowerFailP H pk t S v ν := by
  intro ν' hν' a hs
  cases hr : S.items ν' with
  | some r =>
    rcases h ν' hν' r hr with ⟨a0, hu, ho, hf⟩ | ⟨hn, hr2⟩
    · have s0 := starP_of_upTo hF hO hu ho
      have e := starP_unique hs.1 s0
      subst e
      exact hFl _ hu ho hf hs.2
    · by_cases ha : (a : ℕ) < r.1
      · exact (hF ν').1 r hr a ha hs.1.2
      · have hl : S.Lists (ν', a) := ⟨r, hr, not_lt.1 ha, lt_of_lt_of_le a.2 hr2⟩
        have hu : UpTo S O (ν', a) := ⟨hl, fun a' _ hl' => hn a' hl'⟩
        exact hn a hl ((hO _ hu).2 hs.1.2)
  | none =>
    rcases (hF ν').2 hr ⟨ν, hν', hν⟩ with h1 | h1
    · exact h1 a hs
    · exact h1 a hs.1.2

/-- What a fact says of the values `v`. -/
def TrueFactP (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (S : Session) (v : Values) : Fact → Prop
  | .rounded _ => True
  | .failedAttempt i => ¬ LowP H pk t S v i
  | .failedNonce ν => ∀ a, ¬ SignsP H pk t S v (ν, a)

theorem failedNonce_of {i : Item} (hs : StarP H pk t S v i) (hr : ¬ RespP v i) :
    TrueFactP H pk t S v (.failedNonce i.1) := fun a ha => by
  have e := starP_unique ha.1 (show StarP H pk t S v (i.1, i.2) from hs)
  subst e; exact hr ha.2

/-- A nonce fails if its last attempt is listed and fails, with every listed attempt before it, where `O` is (T1) and (T2)
on the listed attempts up to the first that meets it, if the facts of the list hold. -/
theorem failedNonce_last (hF : FactsP H pk t S v) {O : Item → Prop}
    (hO : ∀ j, UpTo S O j → (O j ↔ LowP H pk t S v j)) {i : Item} (hu : UpTo S O i) (hn : ¬ O i)
    (hl : (i.2 : ℕ) = 1023) : TrueFactP H pk t S v (.failedNonce i.1) := by
  intro a ha
  have hlow := ha.1.2
  obtain ⟨r, hr, h1, h2⟩ := hu.1
  by_cases hlt : (a : ℕ) < r.1
  · exact (hF i.1).1 r hr a hlt hlow
  have hla : S.Lists (i.1, a) := ⟨r, hr, not_lt.1 hlt, by have := a.2; omega⟩
  rcases lt_or_eq_of_le (show a ≤ i.2 from Fin.le_def.2 (by have := a.2; omega)) with h | h
  · exact hu.2 a h hla ((hO _ (upTo_before hu h hla)).2 hlow)
  · subst h; exact hn ((hO i hu).2 hlow)
end Truth

/-! ## Steps 6 and 7 -/
section Seven
variable {H : Bytes → Out} {pk : PK} {t : Vec 6 Fq} {J : Party} {S : Session} {v v' : Values}

/-- A polynomial that a claim of step 7 on a failing attempt names is one of `ψ'`. The lemma is stated for any index, since
a statement about `firstLow` itself makes Lean evaluate it. -/
theorem mem_lowSet {o : Option (Fin 6)} {p : Poly} (h : p ∈ o.elim lowPolys fun q => ({.inr q} : Finset Poly)) :
    p.isRight := by
  cases o with
  | none => simpa [lowPolys] using h
  | some q => simp only [Option.elim, Finset.mem_singleton] at h; subst h; rfl

theorem lowSet_ne_univ (o : Option (Fin 6)) : (o.elim lowPolys fun q => ({.inr q} : Finset Poly)) ≠ univ := by
  intro e
  have h : (Sum.inl 0 : Poly) ∈ o.elim lowPolys fun q => ({.inr q} : Finset Poly) := by rw [e]; exact Finset.mem_univ _
  exact absurd (mem_lowSet h) (by simp)

/-- Each listed attempt has a claim on `ψ'` of piece `E₁` that is true. -/
def TrueLow (v : Values) (S : Session) (m : Claims) : Prop :=
  ∀ i, S.Lists i → ∃ cl ∈ m i, ∀ p ∈ lowPolys, cl.val p = v.part S.E₁ i p

theorem pass7_true {m : Claims} (hT : TrueLow v S m) {i : Item} (hi : S.Lists i) :
    Pass7 H pk t v S m i ↔ LowP H pk t S v i := by
  obtain ⟨cl, hc, h⟩ := hT i hi
  simp only [Pass7, LowP, low6, Option.mem_def.1 hc, Option.elim, seen_low_true h]

theorem pass7_low {m : Claims} (hT : TrueLow v S m) :
    ∀ j, UpTo S (Pass7 H pk t v S m) j → (Pass7 H pk t v S m j ↔ LowP H pk t S v j) :=
  fun _ hu => pass7_true hT hu.1

theorem trueLow_send6 : TrueLow v S (send6 v S) := fun i hi =>
  ⟨claimOf v S.E₂ S.E₁ i lowPolys, by simp [send6, hi], fun p hp => by simp [claimOf, hp]⟩

theorem trueLow_of_takes6 (hok : OkTrue v J) (hE : S.E₂ = J) {m : Claims} (h : Takes6 v S m) : TrueLow v S m :=
  fun i hi => by
    obtain ⟨cl, hc, hps, hk⟩ := h i hi
    rw [hE] at hk
    exact ⟨cl, hc, fun p hp => hok i _ cl hk p (hps ▸ hp)⟩

theorem send6_agree (hA : Agree H pk t J S v v') (hE : S.E₂ ≠ J) : send6 v' S = send6 v S := by
  funext i; simp only [send6]
  split_ifs with hi
  · exact congrArg some (claimOf_agree hA hi hE fun p hp => hA.part i hi _ _ (Or.inr (Or.inl (mem_lowPolys.1 hp))))
  · rfl

theorem takes6_agree (hA : Agree H pk t J S v v') (hE : S.E₁ ≠ J) (m : Claims) : Takes6 v' S m ↔ Takes6 v S m := by
  simp only [Takes6]
  exact forall_congr' fun i => forall_congr' fun hi => exists_congr fun cl => and_congr_right fun _ =>
    and_congr_right fun _ => hA.ok i hi _ _ cl hE

theorem send7_agree (hA : Agree H pk t J S v v') (hF : FactsP H pk t S v) (hE : S.E₁ ≠ J) {m : Claims}
    (hT : TrueLow v S m) : send7 H pk t v' S m = send7 H pk t v S m := by
  funext i; simp only [send7, upTo_pass7_agree hA m i]
  by_cases hu : UpTo S (Pass7 H pk t v S m) i
  · rw [if_pos hu, if_pos hu, propext (pass7_agree hA m hu.1), low6_agree hA m hu.1]
    refine congrArg some (claimOf_agree hA hu.1 hE fun p hp => hA.part i hu.1 _ _ (Or.inr ?_))
    by_cases h1 : Pass7 H pk t v S m i
    · exact Or.inr (starP_of_upTo hF (pass7_low hT) hu h1)
    · rw [if_neg h1] at hp
      revert hp; generalize firstLow (low6 v S m i) = o; intro hp
      exact Or.inl (mem_lowSet hp)
  · rw [if_neg hu, if_neg hu]

theorem facts7_agree (hA : Agree H pk t J S v v') (m : Claims) : facts7 H pk t v' S m = facts7 H pk t v S m := by
  ext f
  show (∃ i, UpTo S (Pass7 H pk t v' S m) i ∧ ¬ Pass7 H pk t v' S m i ∧
      (f = .failedAttempt i ∨ (f = .failedNonce i.1 ∧ (i.2 : ℕ) = 1023))) ↔
    (∃ i, UpTo S (Pass7 H pk t v S m) i ∧ ¬ Pass7 H pk t v S m i ∧
      (f = .failedAttempt i ∨ (f = .failedNonce i.1 ∧ (i.2 : ℕ) = 1023)))
  refine exists_congr fun i => ?_
  rw [upTo_pass7_agree hA m i]
  exact and_congr_right fun hu => and_congr_left fun _ => not_congr (pass7_agree hA m hu.1)

theorem facts7_true (hF : FactsP H pk t S v) {m : Claims} (hT : TrueLow v S m) :
    ∀ f ∈ facts7 H pk t v S m, TrueFactP H pk t S v f := by
  rintro f ⟨i, hu, hn, rfl | ⟨rfl, hl⟩⟩
  · exact fun h => hn ((pass7_true hT hu.1).2 h)
  · exact failedNonce_last hF (pass7_low hT) hu hn hl
end Seven

/-! ## Step 8 -/
section Eight
variable {H : Bytes → Out} {pk : PK} {t : Vec 6 Fq} {J : Party} {S : Session} {v v' : Values}

/-- The message of step 7 is true where it is checked, and its first opened attempt is the first that passes. -/
def Good8 (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (v : Values) (S : Session) (m : Claims) : Prop :=
  (∀ i, UpTo S (Opens m) i → (Opens m i ↔ LowP H pk t S v i)) ∧
  ∀ i cl, UpTo S (Opens m) i → m i = some cl → ∀ p ∈ cl.ps, cl.val p = v.part S.E₂ i p

theorem opens_of {m : Claims} {i : Item} {cl : Claim} (h : m i = some cl) : Opens m i ↔ cl.ps = univ := by
  simp [Opens, h]

theorem passesLow_not {c : Fin 256 → ℤ} {w : Vec 6 (ZMod 16)} {x : Vec 6 Fq} :
    ¬ PassesLow t c w x ↔ (¬ ∀ k, InLowWindow (x k)) ∨ ¬ FewHints t c w x := by
  simp only [PassesLow, not_and_or]

theorem takes7_agree (hA : Agree H pk t J S v v') (hE : S.E₂ ≠ J) (m : Claims) :
    Takes7 H pk t v' S m ↔ Takes7 H pk t v S m := by
  simp only [Takes7]
  refine forall_congr' fun i => forall_congr' fun hu => exists_congr fun cl => and_congr_right fun _ => ?_
  rw [hA.ok i hu.1 _ _ cl hE, seen_low_agree hA hu.1 cl, chal_agree hA hu.1, hA.w1 i hu.1]

theorem good8_of_takes7 (hok : OkTrue v J) (hE : S.E₁ = J) {m : Claims} (h : Takes7 H pk t v S m) :
    Good8 H pk t v S m := by
  have tr : ∀ i cl, UpTo S (Opens m) i → m i = some cl → ∀ p ∈ cl.ps, cl.val p = v.part S.E₂ i p := by
    intro i cl hu hc
    obtain ⟨cl', hc', hk, -⟩ := h i hu
    rw [Option.mem_def, hc] at hc'; cases hc'
    rw [hE] at hk
    exact hok i _ cl hk
  refine ⟨fun i hu => ?_, tr⟩
  obtain ⟨cl, hc, -, hcond⟩ := h i hu
  have hc' : m i = some cl := hc
  have ht := tr i cl hu hc'
  rw [opens_of hc']
  simp only at hcond
  split_ifs at hcond with hp
  · refine ⟨fun _ => ?_, fun _ => hp⟩
    simp only [LowP]; rw [← seen_low_true fun p _ => ht p (hp ▸ Finset.mem_univ p)]; exact hcond
  · refine ⟨fun e => absurd e hp, fun hl => ?_⟩
    exfalso
    rcases hcond with ⟨k, hk, hw⟩ | ⟨hsub, hf⟩
    · have e : (seen v S.E₂ i cl).low k = (v.total i).low k := by
        simp only [Polys.low, seen]; rw [ht _ hk, sub_add_cancel]
      exact hw (e ▸ hl.1 k)
    · rw [seen_low_true fun p hp => ht p (hsub hp)] at hf
      exact hf hl.2

theorem lowPolys_ne_univ : lowPolys ≠ (univ : Finset Poly) := by
  intro e
  have h : (Sum.inl 0 : Poly) ∈ lowPolys := by rw [e]; exact Finset.mem_univ _
  simp [lowPolys] at h

theorem opens_send7 {m6 : Claims} {i : Item} :
    Opens (send7 H pk t v S m6) i ↔ UpTo S (Pass7 H pk t v S m6) i ∧ Pass7 H pk t v S m6 i := by
  simp only [Opens, send7]
  by_cases hu : UpTo S (Pass7 H pk t v S m6) i
  · rw [if_pos hu]
    by_cases hp : Pass7 H pk t v S m6 i
    · simp [claimOf, hu, hp]
    · rw [if_neg hp]
      simp only [claimOf, Option.mem_def, Option.some.injEq, exists_eq_left', hp, and_false, iff_false]
      exact lowSet_ne_univ _
  · simp [hu]

theorem good8_send7 {m6 : Claims} (hT : TrueLow v S m6) :
    Good8 H pk t v S (send7 H pk t v S m6) := by
  refine ⟨fun i hu => ?_, fun i cl _ hc p hp => ?_⟩
  · rw [opens_send7]
    constructor
    · rintro ⟨-, h⟩; exact (pass7_true hT hu.1).1 h
    · intro hl
      refine ⟨⟨hu.1, fun a ha hla => ?_⟩, (pass7_true hT hu.1).2 hl⟩
      -- the least listed attempt before `i` that passes would open
      have key : ∀ k : ℕ, ∀ a : Index, (a : ℕ) = k → a < i.2 → S.Lists (i.1, a) → ¬ Pass7 H pk t v S m6 (i.1, a) := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro a hk ha hla hp
          have hup : UpTo S (Pass7 H pk t v S m6) (i.1, a) :=
            ⟨hla, fun a' ha' hla' => ih a' (hk ▸ ha') a' rfl (lt_trans ha' ha) hla'⟩
          exact hu.2 a ha hla (opens_send7.2 ⟨hup, hp⟩)
      exact key a a rfl ha hla
  · simp only [send7] at hc
    by_cases hu : UpTo S (Pass7 H pk t v S m6) i
    · rw [if_pos hu] at hc
      obtain rfl := Option.some.inj hc
      simp only [claimOf] at hp ⊢
      simp [hp]
    · rw [if_neg hu] at hc; exact absurd hc (by simp)

theorem lowerFailed_congr {O O' Fl Fl' : Item → Prop} (hO : ∀ j, S.Lists j → (O' j ↔ O j))
    (hFl : ∀ j, UpTo S O j → O j → (Fl' j ↔ Fl j)) (ν : Index) :
    LowerFailed S O' Fl' ν ↔ LowerFailed S O Fl ν := by
  simp only [LowerFailed]
  refine forall_congr' fun ν' => forall_congr' fun _ => forall_congr' fun r => forall_congr' fun _ => or_congr ?_ ?_
  · refine exists_congr fun a => ?_
    rw [upTo_congr hO]
    exact and_congr_right fun hu => by rw [hO _ hu.1]; exact and_congr_right fun ho => hFl _ hu ho
  · exact and_congr_left fun _ => forall_congr' fun a => forall_congr' fun hl => not_congr (hO _ hl)

theorem fails8_agree (hA : Agree H pk t J S v v') (hE : S.E₂ ≠ J) (m : Claims) {i : Item} (hi : S.Lists i)
    (hs : StarP H pk t S v i) : Fails8 v' S m i ↔ Fails8 v S m i := by
  simp only [Fails8, seen_resp_agree hA hi hs (Or.inl hE)]

theorem fails8_resp {m : Claims} (hG : Good8 H pk t v S m) {i : Item} (hu : UpTo S (Opens m) i) (ho : Opens m i) :
    Fails8 v S m i ↔ ¬ RespP v i := by
  obtain ⟨cl, hc, hp⟩ := ho
  have hc' : m i = some cl := hc
  have e : ∀ k, (seen v S.E₂ i cl).resp k = (v.total i).resp k := fun k =>
    seen_resp_true (hG.2 i cl hu hc' _ (hp ▸ Finset.mem_univ _))
  unfold Fails8 RespP
  rw [hc']
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left', e, not_forall]

theorem resp8_agree (hA : Agree H pk t J S v v') (hE : S.E₂ ≠ J) (m : Claims) {i : Item} (hi : S.Lists i)
    (hs : StarP H pk t S v i) : resp8 v' S m i = resp8 v S m i := by
  simp only [resp8]
  cases m i with
  | none => rfl
  | some cl => exact seen_resp_agree hA hi hs (Or.inl hE) cl

theorem send8_agree (hA : Agree H pk t J S v v') (hF : FactsP H pk t S v) (hE : S.E₂ ≠ J) {m : Claims}
    (hG : Good8 H pk t v S m) : send8 v' S m = send8 v S m := by
  funext i; simp only [send8]
  by_cases h : UpTo S (Opens m) i ∧ Opens m i
  · rw [if_pos h, if_pos h]
    have hi := h.1.1
    have hs := starP_of_upTo hF hG.1 h.1 h.2
    have hlf : LowerFailed S (Opens m) (Fails8 v' S m) i.1 ↔ LowerFailed S (Opens m) (Fails8 v S m) i.1 :=
      lowerFailed_congr (fun _ _ => Iff.rfl) (fun j hu ho => fails8_agree hA hE m hu.1 (starP_of_upTo hF hG.1 hu ho)) _
    have hcl : ∀ ps : Finset Poly, claimOf v' S.E₂ S.E₁ i ps = claimOf v S.E₂ S.E₁ i ps := fun ps =>
      claimOf_agree hA hi hE fun p _ => hA.part i hi _ _ (Or.inr (Or.inr hs))
    rw [propext (fails8_agree hA hE m hi hs), propext hlf, resp8_agree hA hE m hi hs]
    simp only [hcl]
    by_cases h1 : Fails8 v S m i
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : LowerFailed S (Opens m) (Fails8 v S m) i.1
      · rw [if_pos h2, if_pos h2]
        refine congrArg (fun o => some (_, some o)) (hA.opens i hi _ ?_)
        by_cases hE1 : S.E₁ = J
        · refine Or.inr ⟨⟨hs, not_not.1 ((fails8_resp hG h.1 h.2).not.1 h1)⟩, ?_⟩
          refine lowerFailP_of hF hG.1 (fun j hu ho hf => (fails8_resp hG hu ho).1 hf) ?_ h2
          obtain ⟨r, hr, -⟩ := hi; exact Option.isSome_iff_exists.2 ⟨r, hr⟩
        · exact Or.inl hE1
      · rw [if_neg h2, if_neg h2]
  · rw [if_neg h, if_neg h]

theorem facts8_agree (hA : Agree H pk t J S v v') (hF : FactsP H pk t S v) (hE : S.E₂ ≠ J) {m : Claims}
    (hG : Good8 H pk t v S m) : facts8 v' S m = facts8 v S m := by
  ext f
  show (∃ i, UpTo S (Opens m) i ∧ ((¬ Opens m i ∧ (f = .failedAttempt i ∨ (f = .failedNonce i.1 ∧ (i.2 : ℕ) = 1023))) ∨
      (f = .failedNonce i.1 ∧ Opens m i ∧ Fails8 v' S m i))) ↔
    (∃ i, UpTo S (Opens m) i ∧ ((¬ Opens m i ∧ (f = .failedAttempt i ∨ (f = .failedNonce i.1 ∧ (i.2 : ℕ) = 1023))) ∨
      (f = .failedNonce i.1 ∧ Opens m i ∧ Fails8 v S m i)))
  refine exists_congr fun i => and_congr_right fun hu => or_congr_right ?_
  exact and_congr_right fun _ => and_congr_right fun ho =>
    fails8_agree hA hE m hu.1 (starP_of_upTo hF hG.1 hu ho)

theorem facts8_true (hF : FactsP H pk t S v) {m : Claims} (hG : Good8 H pk t v S m) :
    ∀ f ∈ facts8 v S m, TrueFactP H pk t S v f := by
  rintro f ⟨i, hu, ⟨hn, rfl | ⟨rfl, hl⟩⟩ | ⟨rfl, ho, hf⟩⟩
  · exact fun h => hn ((hG.1 i hu).2 h)
  · exact failedNonce_last hF hG.1 hu hn hl
  · exact failedNonce_of (starP_of_upTo hF hG.1 hu ho) ((fails8_resp hG hu ho).1 hf)
end Eight

/-! ## Step 9 -/
section Nine
variable {H : Bytes → Out} {A : Mat} {pk : PK} {t : Vec 6 Fq} {J : Party} {S : Session} {v v' : Values}

/-- The message of step 6 is true on the listed attempts, and the message of step 8 is true where it is checked. -/
def Good9 (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (v : Values) (S : Session) (m6 : Claims) (m8 : Finals) : Prop :=
  TrueLow v S m6 ∧ ∀ i e, UpTo S (Pass7 H pk t v S m6) i → Pass7 H pk t v S m6 i → m8 i = some e →
    ∀ p ∈ e.1.ps, e.1.val p = v.part S.E₁ i p

theorem fails9_agree (hA : Agree H pk t J S v v') (hE : S.E₁ ≠ J) (m8 : Finals) {i : Item} (hi : S.Lists i)
    (hs : StarP H pk t S v i) : Fails9 v' S m8 i ↔ Fails9 v S m8 i := by
  simp only [Fails9, seen_resp_agree hA hi hs (Or.inl hE)]

theorem fails9_resp {m6 : Claims} {m8 : Finals} (hG : Good9 H pk t v S m6 m8) {i : Item}
    (hu : UpTo S (Pass7 H pk t v S m6) i) (hp : Pass7 H pk t v S m6 i) (hf : Fails9 v S m8 i) : ¬ RespP v i := by
  obtain ⟨e, he, k, hk, hw⟩ := hf
  have e' : (seen v S.E₁ i e.1).resp k = (v.total i).resp k := seen_resp_true (hG.2 i e hu hp he _ hk)
  exact fun h => hw (e' ▸ h k)

theorem resp_of_fails9 {m6 : Claims} {m8 : Finals} (hG : Good9 H pk t v S m6 m8) {i : Item}
    (hu : UpTo S (Pass7 H pk t v S m6) i) (hp : Pass7 H pk t v S m6 i) {e : Claim × Option (Vec 5 (ZMod 8) × Vec 5 ℤ)}
    (he : m8 i = some e) (hps : e.1.ps = respPolys) (hf : ¬ Fails9 v S m8 i) : RespP v i := by
  intro k
  by_contra hw
  refine hf ⟨e, he, k, hps ▸ mem_respPolys.2 rfl, fun h => hw ?_⟩
  rwa [seen_resp_true (hG.2 i e hu hp he _ (hps ▸ mem_respPolys.2 rfl))] at h

theorem lowerFailed9_agree (hA : Agree H pk t J S v v') (hF : FactsP H pk t S v) (hE : S.E₁ ≠ J) {m6 : Claims}
    (hT : TrueLow v S m6) (m8 : Finals) (ν : Index) :
    LowerFailed S (Pass7 H pk t v' S m6) (Fails9 v' S m8) ν ↔ LowerFailed S (Pass7 H pk t v S m6) (Fails9 v S m8) ν :=
  lowerFailed_congr (fun _ hi => pass7_agree hA m6 hi)
    (fun _ hu ho => fails9_agree hA hE m8 hu.1 (starP_of_upTo hF (pass7_low hT) hu ho)) ν

theorem takes8_agree (hA : Agree H pk t J S v v') (hF : FactsP H pk t S v) (hE : S.E₁ ≠ J) {m6 : Claims}
    (hT : TrueLow v S m6) (m8 : Finals) : Takes8 H pk t v' S m6 m8 ↔ Takes8 H pk t v S m6 m8 := by
  simp only [Takes8]
  refine forall_congr' fun i => ?_
  rw [upTo_pass7_agree hA m6 i]
  refine forall_congr' fun hu => ?_
  rw [pass7_agree hA m6 hu.1, lowerFailed9_agree hA hF hE hT m8]
  refine forall_congr' fun hp => and_congr_left fun _ => forall_congr' fun e => forall_congr' fun _ => ?_
  have hs := starP_of_upTo hF (pass7_low hT) hu hp
  exact and_congr (hA.ok i hu.1 _ _ _ hE) (or_congr_left (fails9_agree hA hE m8 hu.1 hs))

theorem ite_some_congr {α : Type} {C C' : Prop} [Decidable C] [Decidable C'] {a a' : α} (hC : C' ↔ C) (ha : C → a' = a) :
    (if C' then some a' else none) = (if C then some a else none) := by
  by_cases h : C
  · rw [if_pos (hC.2 h), if_pos h, ha h]
  · rw [if_neg (mt hC.1 h), if_neg h]

theorem send9_agree (hA : Agree H pk t J S v v') (hF : FactsP H pk t S v) (hE : S.E₁ ≠ J) {m6 : Claims}
    {m8 : Finals} (hG : Good9 H pk t v S m6 m8) : send9 H A pk t v' S m6 m8 = send9 H A pk t v S m6 m8 := by
  funext i
  simp only [send9]
  rcases hm : m8 i with _ | ⟨cl, _ | ⟨u, mm⟩⟩
  · rfl
  · rfl
  simp only []
  -- the signature that both sides form once the attempt signs
  have hsig : ∀ (hu : UpTo S (Pass7 H pk t v S m6) i) (hp : Pass7 H pk t v S m6 i), cl.ps = respPolys →
      ¬ Fails9 v S m8 i → LowerFailed S (Pass7 H pk t v S m6) (Fails9 v S m8) i.1 →
      signature A t (ctOf H (muOf H pk S.msg) (v'.w1 i)) (chal H pk v' S i) (v'.g i.1)
          (v'.w1 i, low6 v' S m6 i, (seen v' S.E₁ i cl).resp)
          (ditherSum (update (fun j => (v'.opens j i).1) S.E₁ u)) (fun k => ∑ j, update (fun j => (v'.opens j i).2) S.E₁ mm j k) =
        signature A t (ctOf H (muOf H pk S.msg) (v.w1 i)) (chal H pk v S i) (v.g i.1)
          (v.w1 i, low6 v S m6 i, (seen v S.E₁ i cl).resp)
          (ditherSum (update (fun j => (v.opens j i).1) S.E₁ u)) (fun k => ∑ j, update (fun j => (v.opens j i).2) S.E₁ mm j k) := by
    intro hu hp hps hf hlf
    have hi := hu.1
    have hs := starP_of_upTo hF (pass7_low hG.1) hu hp
    have hsg : SignsP H pk t S v i := ⟨hs, resp_of_fails9 hG hu hp hm hps hf⟩
    have hlp : LowerFailP H pk t S v i.1 := by
      refine lowerFailP_of hF (pass7_low hG.1) (fun j hu' hp' hf' => fails9_resp hG hu' hp' hf') ?_ hlf
      obtain ⟨r, hr, -⟩ := hi; exact Option.isSome_iff_exists.2 ⟨r, hr⟩
    have ho : ∀ j, j ≠ S.E₁ → v'.opens j i = v.opens j i := fun j _ => hA.opens i hi j
      (if hj : j = J then Or.inr ⟨hsg, hlp⟩ else Or.inl hj)
    have h1 : update (fun j => (v'.opens j i).1) S.E₁ u = update (fun j => (v.opens j i).1) S.E₁ u := by
      funext j; by_cases hj : j = S.E₁
      · subst hj; simp
      · simp [update_of_ne hj, ho j hj]
    have h2 : update (fun j => (v'.opens j i).2) S.E₁ mm = update (fun j => (v.opens j i).2) S.E₁ mm := by
      funext j; by_cases hj : j = S.E₁
      · subst hj; simp
      · simp [update_of_ne hj, ho j hj]
    rw [h1, h2, hA.w1 i hi, chal_agree hA hi, hA.g i hi, low6_agree hA m6 hi, seen_resp_agree hA hi hs (Or.inl hE)]
  refine ite_some_congr ?iff ?eq
  case eq => rintro ⟨hu, hp, hps, hf, hlf, -⟩; exact hsig hu hp hps hf hlf
  rw [upTo_pass7_agree hA m6 i]
  refine and_congr_right fun hu => ?_
  rw [pass7_agree hA m6 hu.1]
  refine and_congr_right fun hp => and_congr_right fun hps => ?_
  have hs := starP_of_upTo hF (pass7_low hG.1) hu hp
  rw [fails9_agree hA hE m8 hu.1 hs]
  refine and_congr_right fun hf => ?_
  rw [lowerFailed9_agree hA hF hE hG.1 m8]
  refine and_congr_right fun hlf => ?_
  rw [hsig hu hp hps hf hlf]

theorem facts9_agree (hA : Agree H pk t J S v v') (hF : FactsP H pk t S v) (hE : S.E₁ ≠ J) {m6 : Claims}
    (hT : TrueLow v S m6) (m8 : Finals) : facts9 H pk t v' S m6 m8 = facts9 H pk t v S m6 m8 := by
  ext f; simp only [facts9, Set.mem_ofPred_eq]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [upTo_pass7_agree hA m6 i]
  refine and_congr_right fun hu => ?_
  rw [pass7_agree hA m6 hu.1]
  exact and_congr_right fun hp => fails9_agree hA hE m8 hu.1 (starP_of_upTo hF (pass7_low hT) hu hp)

theorem facts9_true (hF : FactsP H pk t S v) {m6 : Claims} {m8 : Finals} (hG : Good9 H pk t v S m6 m8) :
    ∀ f ∈ facts9 H pk t v S m6 m8, TrueFactP H pk t S v f := by
  rintro f ⟨i, rfl, hu, hp, hf⟩
  exact failedNonce_of (starP_of_upTo hF (pass7_low hG.1) hu hp) (fails9_resp hG hu hp hf)

/-- The checks of step 9 agree: once (T3) holds at a release, the attempt signs and its lower nonces fail, so the openings
of the lacking piece agree too. -/
theorem sound9_agree (hA : Agree H pk t J S v v') (hF : FactsP H pk t S v) (hE : S.E₁ ≠ J) {m6 : Claims}
    {m8 : Finals} (hG : Good9 H pk t v S m6 m8) : Sound9 H A pk t v' S m6 m8 ↔ Sound9 H A pk t v S m6 m8 := by
  unfold Sound9
  refine forall_congr' fun i => forall_congr' fun cl => forall_congr' fun u => forall_congr' fun mm =>
    forall_congr' fun hm => ?_
  rw [upTo_pass7_agree hA m6 i]
  refine forall_congr' fun hu => ?_
  have hi := hu.1
  rw [pass7_agree hA m6 hi]
  refine forall_congr' fun hp => ?_
  rw [hA.ok i hi _ _ cl hE]
  refine forall_congr' fun _ => forall_congr' fun hps => ?_
  rw [lowerFailed9_agree hA hF hE hG.1 m8]
  refine forall_congr' fun hlf => ?_
  have hs := starP_of_upTo hF (pass7_low hG.1) hu hp
  have hψ : ∀ k, (seen v S.E₁ i cl).resp k = (v.total i).resp k := fun k =>
    seen_resp_true (hG.2 i (cl, some (u, mm)) hu hp hm _ (by rw [hps]; exact mem_respPolys.2 rfl))
  have hψ' : (seen v' S.E₁ i cl).resp = (seen v S.E₁ i cl).resp := seen_resp_agree hA hi hs (Or.inl hE) cl
  dsimp only
  rw [hψ']
  refine and_congr_right fun _ => and_congr_right fun hr => ?_
  have hsg : SignsP H pk t S v i := ⟨hs, fun k => hψ k ▸ hr k⟩
  have hlp : LowerFailP H pk t S v i.1 := by
    refine lowerFailP_of hF (pass7_low hG.1) (fun j hu' hp' hf' => fails9_resp hG hu' hp' hf') ?_ hlf
    obtain ⟨r, hr', -⟩ := hi; exact Option.isSome_iff_exists.2 ⟨r, hr'⟩
  have ho : ∀ j, j ≠ S.E₁ → v'.opens j i = v.opens j i := fun j _ => hA.opens i hi j
    (if hj : j = J then Or.inr ⟨hsg, hlp⟩ else Or.inl hj)
  have h1 : update (fun j => (v'.opens j i).1) S.E₁ u = update (fun j => (v.opens j i).1) S.E₁ u := by
    funext j; by_cases hj : j = S.E₁
    · subst hj; simp
    · simp [update_of_ne hj, ho j hj]
  have h2 : update (fun j => (v'.opens j i).2) S.E₁ mm = update (fun j => (v.opens j i).2) S.E₁ mm := by
    funext j; by_cases hj : j = S.E₁
    · subst hj; simp
    · simp [update_of_ne hj, ho j hj]
  have hsig : sig9 H A pk t v' S m6 i cl u mm = sig9 H A pk t v S m6 i cl u mm := by
    unfold sig9
    rw [h1, h2, hA.w1 i hi, chal_agree hA hi, hA.g i hi, low6_agree hA m6 hi, hψ']
  rw [hsig, h1, hA.g i hi, chal_agree hA hi, hA.w1 i hi]

theorem good9_of_takes (hok : OkTrue v J) (hE : S.E₂ = J) {m6 : Claims} {m8 : Finals} (h6 : Takes6 v S m6)
    (h8 : Takes8 H pk t v S m6 m8) : Good9 H pk t v S m6 m8 := by
  refine ⟨trueLow_of_takes6 hok hE h6, fun i e hu hp he => ?_⟩
  have := ((h8 i hu hp).1 e he).1
  rw [hE] at this
  exact hok i _ _ this

theorem good9_send8 {m6 : Claims} (hT : TrueLow v S m6) (m7 : Claims) : Good9 H pk t v S m6 (send8 v S m7) := by
  refine ⟨hT, fun i e _ _ he p hp => ?_⟩
  simp only [send8] at he
  by_cases h1 : UpTo S (Opens m7) i ∧ Opens m7 i
  · rw [if_pos h1] at he
    by_cases h2 : Fails8 v S m7 i
    · rw [if_pos h2] at he; obtain rfl := Option.some.inj he; simp only [claimOf] at hp ⊢; simp [hp]
    · rw [if_neg h2] at he
      by_cases h3 : LowerFailed S (Opens m7) (Fails8 v S m7) i.1
      · rw [if_pos h3] at he; obtain rfl := Option.some.inj he; simp only [claimOf] at hp ⊢; simp [hp]
      · rw [if_neg h3] at he; exact absurd he (by simp)
  · rw [if_neg h1] at he; exact absurd he (by simp)
end Nine
end Reads
end Stateless.Sessions
