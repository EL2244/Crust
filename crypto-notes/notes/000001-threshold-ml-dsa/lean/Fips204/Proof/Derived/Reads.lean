import Fips204.Proof.Derived.Programs
import Common.Threshold.Proof.Fixed
/-! # The programs compute the standard's functions

Under fixed oracles at which pub and priv both answer from a table T, each program of Programs returns the value of the
standard's own function at the hashes that read T. -/
noncomputable section
namespace Fips204
variable {p : Params} {X X' : Xof} {b : Bound}

/-! ## More congruences -/

/-- The public key, and the secret key as a function of tr. -/
def keyPart (p : Params) (X : Xof) (b : Bound) (xi : Bytes) : Option (Bytes × (Bytes → Bytes)) :=
  let x := X.h (xi ++ integerToBytes p.k 1 ++ integerToBytes p.l 1) 128
  (expandA p X b (part x 0 32)).bind fun A => (expandS p X b (part x 32 64)).bind fun s =>
    let t := add ((matrixVectorNTT A ((modq s.1).map ntt)).map intt) (modq s.2)
    some (pkEncode p (part x 0 32) (t.map (·.map fun r => (power2Round r).1)),
      fun tr => skEncode p ⟨part x 0 32, part x 96 32, tr, s.1, s.2, t.map (·.map fun r => (power2Round r).2)⟩)
theorem keyGenInternal_eq (xi : Bytes) :
    keyGenInternal p X b xi = (keyPart p X b xi).bind fun k => some (k.1, k.2 (X.h k.1 64)) := by
  simp only [keyPart, Option.bind_assoc, Option.bind_some]; rfl
theorem keyPart_congr {xi : Bytes} (hG : X.G = X'.G)
    (h0 : X.H (xi ++ integerToBytes p.k 1 ++ integerToBytes p.l 1) = X'.H (xi ++ integerToBytes p.k 1 ++ integerToBytes p.l 1))
    (hS : ∀ y ∈ expandSPoints p (part (X'.h (xi ++ integerToBytes p.k 1 ++ integerToBytes p.l 1) 128) 32 64), X.H y = X'.H y) :
    keyPart p X b xi = keyPart p X' b xi := by
  unfold keyPart
  rw [h_congr h0]
  dsimp only
  rw [expandA_congr hG, expandS_congr hS]

/-- The input of the commitment hash. -/
def commit (p : Params) (A : Vector (Vector Rq p.l) p.k) (mu : Bytes) (y : Vector R p.l) : Bytes :=
  mu ++ w1Encode p (((matrixVectorNTT A ((modq y).map ntt)).map intt).map (·.map (highBits p)))
/-- Lines 18 to 30 of Algorithm 7, from the nonce, the commitment hash and the challenge. -/
def respond (p : Params) (A : Vector (Vector Rq p.l) p.k) (s1 : Vector Rq p.l) (s2 t0 : Vector Rq p.k) (y : Vector R p.l)
    (ct : Bytes) (c : R) : Option (Option (Bytes × Vector Rq p.l × Vector R2 p.k)) := do
  let y := modq y
  let w := (matrixVectorNTT A (y.map ntt)).map intt
  let c := ntt (toRq c)
  let cs1 := (scalarVectorNTT c s1).map intt
  let cs2 := (scalarVectorNTT c s2).map intt
  let z := add y cs1
  let r0 := (sub w cs2).map (·.map (lowBits p))
  if norm (centre z) ≥ p.gamma1 - p.beta ∨ norm r0 ≥ p.gamma2 - p.beta then return none
  let ct0 := (scalarVectorNTT c t0).map intt
  let h := Vector.zipWith (Vector.zipWith (makeHint p)) (neg ct0) (add (sub w cs2) ct0)
  if norm (centre ct0) ≥ p.gamma2 ∨ (h.toList.map (·.count true)).sum > p.omega then return none
  return some (ct, z, h)
theorem attempt_split (A s1 s2 t0 mu r k) : attempt p X b A s1 s2 t0 mu r k =
    (sampleInBall p X b (X.h (commit p A mu (expandMask p X r k)) (p.lambda / 4))).bind
      (respond p A s1 s2 t0 (expandMask p X r k) (X.h (commit p A mu (expandMask p X r k)) (p.lambda / 4))) := rfl
theorem attempt_congr {A s1 s2 t0 mu r k} (hM : ∀ y ∈ maskPoints p r k, X.H y = X'.H y)
    (hx : X.H (commit p A mu (expandMask p X' r k)) = X'.H (commit p A mu (expandMask p X' r k)))
    (hc : X.H (X'.h (commit p A mu (expandMask p X' r k)) (p.lambda / 4)) =
      X'.H (X'.h (commit p A mu (expandMask p X' r k)) (p.lambda / 4))) :
    attempt p X b A s1 s2 t0 mu r k = attempt p X' b A s1 s2 t0 mu r k := by
  rw [attempt_split, attempt_split, expandMask_congr hM, h_congr hx, sampleInBall_congr hc]

/-- The input of the verifier's last hash. -/
def recommit (p : Params) (pk mu sig : Bytes) (A : Vector (Vector Rq p.l) p.k) (c : R) (h : Vector R2 p.k) : Bytes :=
  mu ++ w1Encode p (Vector.zipWith (Vector.zipWith (useHint p)) h (approximation p A (sigDecode p sig).2.1 c (pkDecode p pk).2))
theorem verifyMu_congr {pk mu sig : Bytes} (hG : X.G = X'.G) (hc : X.H (sigDecode p sig).1 = X'.H (sigDecode p sig).1)
    (hx : ∀ A c h, expandA p X' b (pkDecode p pk).1 = some A → sampleInBall p X' b (sigDecode p sig).1 = some c →
      (sigDecode p sig).2.2 = some h → X.H (recommit p pk mu sig A c h) = X'.H (recommit p pk mu sig A c h)) :
    verifyMu p X b pk mu sig = verifyMu p X' b pk mu sig := by
  rw [verifyMu_eq, verifyMu_eq, expandA_congr hG, sampleInBall_congr hc]
  split
  · rfl
  cases hh : (sigDecode p sig).2.2 with
  | none => rfl
  | some h =>
    cases hA : expandA p X' b (pkDecode p pk).1 with
    | none => rfl
    | some A =>
      cases hb : sampleInBall p X' b (sigDecode p sig).1 with
      | none => rfl
      | some c =>
        have := h_congr (hx A c h hA hb hh) (p.lambda / 4)
        simp only [Option.elim_some, Option.bind_some]
        rw [← recommit, this]

namespace Derived
open Common Common.Threshold.Witness
variable {Q α β : Type} {R : Q → Type} {G : Bytes → ℕ → Fin 256} {T : Bytes → Long}

/-! ## Lists of reads -/

/-- Each answer in the list is the table's. -/
def Consistent (T : Bytes → Long) (L : List (Bytes × Long)) : Prop := ∀ e ∈ L, T e.1 = e.2
theorem Consistent.nil : Consistent T [] := fun _ h => nomatch h
theorem Consistent.cons {L : List (Bytes × Long)} (h : Consistent T L) (y : Bytes) : Consistent T ((y, T y) :: L) := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  exacts [rfl, h e he]
theorem Consistent.reads {L : List (Bytes × Long)} (h : Consistent T L) (ys : List Bytes) :
    Consistent T ((ys.map fun y => (y, T y)) ++ L) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 he; rfl
  · exact h e he
theorem patch_H {L : List (Bytes × Long)} (h : Consistent T L) {y : Bytes} (hy : y ∈ L.map Prod.fst) :
    (patch G L).H y = (xofOf T G).H y := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  cases hf : L.find? (·.1 = e.1) with
  | none => exact absurd (List.find?_eq_none.1 hf e he) (by simp)
  | some e' =>
    have h1 : e'.1 = e.1 := by simpa using List.find?_some hf
    have h2 := h e' (List.mem_of_find?_eq_some hf)
    show ((L.find? (·.1 = e.1)).map fun e => stream e.2).getD _ = stream (T e.1)
    rw [hf, ← h1, h2]; rfl
theorem expandA_patch (T : Bytes → Long) (L : List (Bytes × Long)) (rho : Bytes) :
    expandA ml65 (patch G L) b rho = expandA ml65 (xofOf T G) b rho := expandA_congr rfl rho
theorem first_eq (y : Bytes) (n : ℕ) : first (T y) n = (xofOf T G).h y n := rfl

/-! ## Values at fixed oracles -/

variable {g : (x : Q) → R x}
theorem val_bind {u : Prog Q R α} {k : α → Prog Q R β} {a : α} (h : fixed g u = .pure a) : fixed g (u >>= k) = fixed g (k a) := by
  rw [fixed_bind, h, PMF.pure_bind]
theorem val_readAll {read : Bytes → Prog Q R Long} (h : ∀ y, fixed g (read y) = .pure (T y)) (ys : List Bytes) :
    fixed g (readAll read ys) = .pure (ys.map fun y => (y, T y)) := by
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [readAll, val_bind (h y), val_bind ih]; rfl

variable {pub priv : Bytes → Prog Q R Long} (hpub : ∀ y, fixed g (pub y) = .pure (T y))
  (hpriv : ∀ y, fixed g (priv y) = .pure (T y))
include hpub hpriv

theorem keyGenP_val (xi : Bytes) :
    fixed g (keyGenP G b pub priv xi) = .pure (keyGenInternal ml65 (xofOf T G) b xi) := by
  unfold keyGenP
  rw [val_bind (hpriv _), val_bind (val_readAll hpriv _)]
  generalize hy : xi ++ integerToBytes ml65.k 1 ++ integerToBytes ml65.l 1 = y0
  generalize hL : (y0, T y0) :: (expandSPoints ml65 (part (first (T y0) 128) 32 64)).map (fun y => (y, T y)) = L
  have cL : Consistent T L := by
    rw [← hL, ← List.append_nil (List.map _ _)]; exact (Consistent.nil.reads _).cons _
  have part (L' : List (Bytes × Long)) (c : Consistent T L') (s : L ⊆ L') :
      keyPart ml65 (patch G L') b xi = keyPart ml65 (xofOf T G) b xi := by
    refine keyPart_congr rfl (patch_H c ?_) fun y hy' => patch_H c ?_
    · rw [hy]; exact List.mem_map.2 ⟨(y0, T y0), s (hL ▸ List.mem_cons_self), rfl⟩
    · rw [hy, ← first_eq] at hy'
      exact List.mem_map.2 ⟨(y, T y), s (hL ▸ List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hy', rfl⟩)), rfl⟩
  dsimp only
  rw [keyGenInternal_eq (X := patch G L), keyGenInternal_eq (X := xofOf T G), part L cL (List.Subset.refl _)]
  cases hk : keyPart ml65 (xofOf T G) b xi with
  | none => rfl
  | some k =>
    simp only [Option.bind_some]
    rw [val_bind (hpub _), keyGenInternal_eq, part _ (cL.cons _) (List.subset_cons_self _ _), hk, Option.bind_some,
      h_congr (patch_H (cL.cons k.1) List.mem_cons_self)]
    rfl

theorem attemptP_val (A s1 s2 t0 mu rho'' kappa) {L : List (Bytes × Long)} (cL : Consistent T L) :
    ∃ L', Consistent T L' ∧ fixed g (attemptP G b pub priv A s1 s2 t0 mu rho'' kappa L) =
      .pure (attempt ml65 (xofOf T G) b A s1 s2 t0 mu rho'' kappa, L') := by
  unfold attemptP
  rw [val_bind (val_readAll hpriv _)]
  generalize hL : (maskPoints ml65 rho'' kappa).map (fun y => (y, T y)) ++ L = L1
  have c1 : Consistent T L1 := hL ▸ cL.reads _
  have m1 (y) (hy : y ∈ maskPoints ml65 rho'' kappa) : y ∈ L1.map Prod.fst :=
    List.mem_map.2 ⟨(y, T y), hL ▸ List.mem_append_left _ (List.mem_map.2 ⟨y, hy, rfl⟩), rfl⟩
  dsimp only
  rw [expandMask_congr fun y hy => patch_H c1 (m1 y hy), ← commit, val_bind (hpub _), val_bind (hpub _)]
  generalize hx : commit ml65 A mu (expandMask ml65 (xofOf T G) rho'' kappa) = x
  have c3 := (c1.cons x).cons (first (T x) (ml65.lambda / 4))
  refine ⟨_, c3, ?_⟩
  rw [attempt_congr (X' := xofOf T G) (fun y hy => patch_H c3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (m1 y hy))))
    (by rw [hx]; exact patch_H c3 (List.mem_cons_of_mem _ List.mem_cons_self))
    (by rw [hx, ← first_eq]; exact patch_H c3 List.mem_cons_self)]
  rfl

theorem attemptsP_val (A s1 s2 t0 mu rho'') (n kappa : ℕ) {L : List (Bytes × Long)} (cL : Consistent T L) :
    fixed g (attemptsP G b pub priv A s1 s2 t0 mu rho'' n kappa L) =
      .pure (attempts ml65 (attempt ml65 (xofOf T G) b A s1 s2 t0 mu rho'') n kappa) := by
  induction n generalizing kappa L with
  | zero => rfl
  | succ n ih =>
    obtain ⟨L', c', e⟩ := attemptP_val (G := G) (b := b) hpub hpriv A s1 s2 t0 mu rho'' kappa cL
    rw [attemptsP, val_bind e, attempts]
    rcases attempt ml65 (xofOf T G) b A s1 s2 t0 mu rho'' kappa with _ | _ | a
    exacts [rfl, ih _ c', rfl]

theorem signP_val (sk M rnd : Bytes) :
    fixed g (signP G b pub priv sk M rnd) = .pure (signInternal ml65 (xofOf T G) b sk M rnd) := by
  unfold signP signInternal signMu
  rw [val_bind (hpub _)]
  dsimp only
  rw [val_bind (hpriv _), expandA_patch T, first_eq (G := G), first_eq (G := G)]
  cases expandA ml65 (xofOf T G) b (skDecode ml65 sk).rho with
  | none => rfl
  | some A =>
    dsimp only
    rw [val_bind (attemptsP_val hpub hpriv _ _ _ _ _ _ _ _ Consistent.nil)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases attempts ml65 _ b.tries 0 <;> rfl

omit hpriv in
theorem verifyP_val (pk M sig : Bytes) :
    fixed g (verifyP G b pub pk M sig) = .pure (verifyInternal ml65 (xofOf T G) b pk M sig) := by
  unfold verifyP verifyInternal
  rw [val_bind (hpub _), val_bind (hpub _)]
  dsimp only
  rw [val_bind (hpub _), val_bind (hpub _), first_eq (G := G), first_eq (G := G)]
  generalize hm : (xofOf T G).h pk 64 ++ M = ym
  have c0 := ((Consistent.nil (T := T)).cons pk |>.cons ym).cons (sigDecode ml65 sig).1
  rw [expandA_patch T, sampleInBall_congr (X' := xofOf T G) (patch_H c0 List.mem_cons_self)]
  refine congrArg PMF.pure (verifyMu_congr rfl (patch_H (c0.cons _) (List.mem_cons_of_mem _ List.mem_cons_self)) ?_)
  intro A c h hA hc hh
  refine patch_H (c0.cons _) ?_
  rw [hA, hc, hh]
  exact List.mem_cons_self

end Derived
end Fips204
