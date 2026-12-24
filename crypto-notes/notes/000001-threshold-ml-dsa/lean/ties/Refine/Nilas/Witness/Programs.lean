import Fips204.Proof.Derived.Reads
import Fips204.Proof.Derived.Counts
/-! # The standard's algorithms for each parameter set, as programs that read H

These are the programs of `Fips204.Proof.Derived.Programs` for any set `p`, with one routine that reads H. -/
noncomputable section
namespace Refine.Nilas.Programs
open Common Common.Threshold.Witness Fips204
open Fips204.Derived (patch first readAll Consistent patch_H first_eq val_bind val_readAll calls_readAll)
variable {Q : Type} {R : Q → Type}

section Defs
variable (p : Fips204.Params) (G : Bytes → ℕ → Fin 256) (b : Bound) (read : Bytes → Prog Q R Long)
/-- KeyGen_internal: the seed's expansion, ExpandS, then H(pk). -/
def keyGenP (xi : Bytes) : Prog Q R (Option (Bytes × Bytes)) := do
  let y0 := xi ++ integerToBytes p.k 1 ++ integerToBytes p.l 1
  let o0 ← read y0
  let L ← readAll read (expandSPoints p (part (first o0 128) 32 64))
  let L := (y0, o0) :: L
  match keyGenInternal p (patch G L) b xi with
  | none => pure none
  | some (pk, _) => do
    let t ← read pk
    pure (keyGenInternal p (patch G ((pk, t) :: L)) b xi)

/-- One pass of the signer's loop: ExpandMask, the commitment hash and SampleInBall. -/
def attemptP (A : Vector (Vector Rq p.l) p.k) (s1 : Vector Rq p.l) (s2 t0 : Vector Rq p.k) (mu rho'' : Bytes)
    (kappa : ℕ) (L : List (Bytes × Long)) : Prog Q R (Option (Option (Bytes × Vector Rq p.l × Vector R2 p.k)) × List (Bytes × Long)) := do
  let M ← readAll read (maskPoints p rho'' kappa)
  let L := M ++ L
  let y := modq (expandMask p (patch G L) rho'' kappa)
  let w1 := ((matrixVectorNTT A (y.map ntt)).map intt).map (·.map (highBits p))
  let x := mu ++ w1Encode p w1
  let o ← read x
  let L := (x, o) :: L
  let ct := first o (p.lambda / 4)
  let oc ← read ct
  let L := (ct, oc) :: L
  pure (attempt p (patch G L) b A s1 s2 t0 mu rho'' kappa, L)

/-- The loop of Algorithm 7, for at most n passes. -/
def attemptsP (A : Vector (Vector Rq p.l) p.k) (s1 : Vector Rq p.l) (s2 t0 : Vector Rq p.k) (mu rho'' : Bytes) :
    (n kappa : ℕ) → List (Bytes × Long) → Prog Q R (Option (Bytes × Vector Rq p.l × Vector R2 p.k))
  | 0, _, _ => pure none
  | n + 1, kappa, L => do
    let (r, L) ← attemptP p G b read A s1 s2 t0 mu rho'' kappa L
    match r with
    | none => pure none
    | some (some a) => pure (some a)
    | some none => attemptsP A s1 s2 t0 mu rho'' n (kappa + p.l) L

/-- Sign_internal: mu, rho'', then the loop. -/
def signP (sk M rnd : Bytes) : Prog Q R (Option Bytes) := do
  let s := skDecode p sk
  let om ← read (s.tr ++ M)
  let mu := first om 64
  let or ← read (s.K ++ rnd ++ mu)
  let rho'' := first or 64
  match expandA p (patch G []) b s.rho with
  | none => pure none
  | some A => do
    let r ← attemptsP p G b read A ((modq s.s1).map ntt) ((modq s.s2).map ntt) ((modq s.t0).map ntt) mu rho'' b.tries 0 []
    pure (r.map fun v => sigEncode p v.1 (centre v.2.1) v.2.2)

/-- Verify_internal: H(pk), mu, SampleInBall's answer, and H(mu ‖ w1Encode(w1')). It always makes the four
reads, where the standard may stop before the last. -/
def verifyP (pk M sig : Bytes) : Prog Q R (Option Bool) := do
  let tr ← read pk
  let om ← read (first tr 64 ++ M)
  let mu := first om 64
  let ct := (sigDecode p sig).1
  let oc ← read ct
  let L := [(ct, oc), (first tr 64 ++ M, om), (pk, tr)]
  let A := (expandA p (patch G L) b (pkDecode p pk).1).getD (Vector.replicate _ (Vector.replicate _ 0))
  let c := (sampleInBall p (patch G L) b ct).getD (Vector.replicate _ 0)
  let h := (sigDecode p sig).2.2.getD (Vector.replicate _ (Vector.replicate _ false))
  let x := mu ++ w1Encode p (Vector.zipWith (Vector.zipWith (useHint p)) h
    (approximation p A (sigDecode p sig).2.1 c (pkDecode p pk).2))
  let o ← read x
  pure (verifyMu p (patch G ((x, o) :: L)) b pk mu sig)

end Defs
variable {p : Fips204.Params} {G : Bytes → ℕ → Fin 256} {b : Bound}

section Values
variable {g : (x : Q) → R x} {T : Bytes → Long} {read : Bytes → Prog Q R Long} (h : ∀ y, fixed g (read y) = .pure (T y))
include h

theorem keyGenP_val (xi : Bytes) :
    fixed g (keyGenP p G b read xi) = .pure (keyGenInternal p (xofOf T G) b xi) := by
  unfold keyGenP
  rw [val_bind (h _), val_bind (val_readAll h _)]
  generalize hy : xi ++ integerToBytes p.k 1 ++ integerToBytes p.l 1 = y0
  generalize hL : (y0, T y0) :: (expandSPoints p (part (first (T y0) 128) 32 64)).map (fun y => (y, T y)) = L
  have cL : Consistent T L := by
    rw [← hL, ← List.append_nil (List.map _ _)]; exact (Consistent.nil.reads _).cons _
  have part (L' : List (Bytes × Long)) (c : Consistent T L') (s : L ⊆ L') :
      keyPart p (patch G L') b xi = keyPart p (xofOf T G) b xi := by
    refine keyPart_congr rfl (patch_H c ?_) fun y hy' => patch_H c ?_
    · rw [hy]; exact List.mem_map.2 ⟨(y0, T y0), s (hL ▸ List.mem_cons_self), rfl⟩
    · rw [hy, ← first_eq] at hy'
      exact List.mem_map.2 ⟨(y, T y), s (hL ▸ List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hy', rfl⟩)), rfl⟩
  dsimp only
  rw [keyGenInternal_eq (X := patch G L), keyGenInternal_eq (X := xofOf T G), part L cL (List.Subset.refl _)]
  cases hk : keyPart p (xofOf T G) b xi with
  | none => rfl
  | some k =>
    simp only [Option.bind_some]
    rw [val_bind (h _), keyGenInternal_eq, part _ (cL.cons _) (List.subset_cons_self _ _), hk, Option.bind_some,
      h_congr (patch_H (cL.cons k.1) List.mem_cons_self)]
    rfl

theorem attemptP_val (A s1 s2 t0 mu rho'' kappa) {L : List (Bytes × Long)} (cL : Consistent T L) :
    ∃ L', Consistent T L' ∧ fixed g (attemptP p G b read A s1 s2 t0 mu rho'' kappa L) =
      .pure (attempt p (xofOf T G) b A s1 s2 t0 mu rho'' kappa, L') := by
  unfold attemptP
  rw [val_bind (val_readAll h _)]
  generalize hL : (maskPoints p rho'' kappa).map (fun y => (y, T y)) ++ L = L1
  have c1 : Consistent T L1 := hL ▸ cL.reads _
  have m1 (y) (hy : y ∈ maskPoints p rho'' kappa) : y ∈ L1.map Prod.fst :=
    List.mem_map.2 ⟨(y, T y), hL ▸ List.mem_append_left _ (List.mem_map.2 ⟨y, hy, rfl⟩), rfl⟩
  dsimp only
  rw [expandMask_congr fun y hy => patch_H c1 (m1 y hy), ← commit, val_bind (h _), val_bind (h _)]
  generalize hx : commit p A mu (expandMask p (xofOf T G) rho'' kappa) = x
  have c3 := (c1.cons x).cons (first (T x) (p.lambda / 4))
  refine ⟨_, c3, ?_⟩
  rw [attempt_congr (X' := xofOf T G) (fun y hy => patch_H c3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (m1 y hy))))
    (by rw [hx]; exact patch_H c3 (List.mem_cons_of_mem _ List.mem_cons_self))
    (by rw [hx, ← first_eq]; exact patch_H c3 List.mem_cons_self)]
  rfl

theorem attemptsP_val (A s1 s2 t0 mu rho'') (n kappa : ℕ) {L : List (Bytes × Long)} (cL : Consistent T L) :
    fixed g (attemptsP p G b read A s1 s2 t0 mu rho'' n kappa L) =
      .pure (attempts p (attempt p (xofOf T G) b A s1 s2 t0 mu rho'') n kappa) := by
  induction n generalizing kappa L with
  | zero => rfl
  | succ n ih =>
    obtain ⟨L', c', e⟩ := attemptP_val (p := p) (G := G) (b := b) h A s1 s2 t0 mu rho'' kappa cL
    rw [attemptsP, val_bind e, attempts]
    rcases attempt p (xofOf T G) b A s1 s2 t0 mu rho'' kappa with _ | _ | a
    exacts [rfl, ih _ c', rfl]

theorem signP_val (sk M rnd : Bytes) :
    fixed g (signP p G b read sk M rnd) = .pure (signInternal p (xofOf T G) b sk M rnd) := by
  unfold signP signInternal signMu
  rw [val_bind (h _)]
  dsimp only
  rw [val_bind (h _), expandA_congr (X := patch G _) (X' := xofOf T G) rfl, first_eq (G := G), first_eq (G := G)]
  cases expandA p (xofOf T G) b (skDecode p sk).rho with
  | none => rfl
  | some A =>
    dsimp only
    rw [val_bind (attemptsP_val h _ _ _ _ _ _ _ _ Consistent.nil)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases attempts p _ b.tries 0 <;> rfl

theorem verifyP_val (pk M sig : Bytes) :
    fixed g (verifyP p G b read pk M sig) = .pure (verifyInternal p (xofOf T G) b pk M sig) := by
  unfold verifyP verifyInternal
  rw [val_bind (h _), val_bind (h _)]
  dsimp only
  rw [val_bind (h _), val_bind (h _), first_eq (G := G), first_eq (G := G)]
  generalize hm : (xofOf T G).h pk 64 ++ M = ym
  have c0 := ((Consistent.nil (T := T)).cons pk |>.cons ym).cons (sigDecode p sig).1
  rw [expandA_congr (X := patch G _) (X' := xofOf T G) rfl, sampleInBall_congr (X' := xofOf T G) (patch_H c0 List.mem_cons_self)]
  refine congrArg PMF.pure (verifyMu_congr rfl (patch_H (c0.cons _) (List.mem_cons_of_mem _ List.mem_cons_self)) ?_)
  intro A c u hA hc hh
  refine patch_H (c0.cons _) ?_
  rw [hA, hc, hh]
  exact List.mem_cons_self

end Values

section Counts
variable {o : Q → Bool} {a : ℕ} {read : Bytes → Prog Q R Long} (h : ∀ y, (read y).Calls o a)
include h
theorem calls_keyGenP (xi : Bytes) : (keyGenP p G b read xi).Calls o ((p.l + p.k + 2) * a) := by
  refine (h _).bind_le (b := (p.l + p.k) * a + a) (fun _ => ?_) (by ring_nf; rfl)
  refine Prog.Calls.bind ((calls_readAll h _).mono (by simp [expandSPoints, Nat.add_comm p.k])) fun L => ?_
  dsimp only
  split
  · exact .pure _ _
  · exact (h _).bind_le (b := 0) (fun _ => .pure _ _) le_rfl
theorem calls_attemptP (A s1 s2 t0 mu rho'' kappa L) :
    (attemptP p G b read A s1 s2 t0 mu rho'' kappa L).Calls o ((p.l + 2) * a) := by
  refine ((calls_readAll h _).mono (b := p.l * a) (by simp [maskPoints])).bind_le (b := a + (a + 0)) (fun _ => ?_) (by ring_nf; rfl)
  exact (h _).bind fun _ => (h _).bind fun _ => .pure _ _
theorem calls_attemptsP (A s1 s2 t0 mu rho'') (n kappa : ℕ) (L) :
    (attemptsP p G b read A s1 s2 t0 mu rho'' n kappa L).Calls o (n * ((p.l + 2) * a)) := by
  induction n generalizing kappa L with
  | zero => exact .pure _ _
  | succ n ih =>
    refine (calls_attemptP h A s1 s2 t0 mu rho'' kappa L).bind_le (b := n * ((p.l + 2) * a)) (fun r => ?_) (by ring_nf; rfl)
    obtain ⟨_ | _ | x, L'⟩ := r
    exacts [.pure _ _, ih _ _, .pure _ _]
theorem calls_signP (sk M rnd : Bytes) : (signP p G b read sk M rnd).Calls o (a + a + b.tries * ((p.l + 2) * a)) := by
  refine (h _).bind_le (b := a + (b.tries * ((p.l + 2) * a) + 0)) (fun _ => (h _).bind fun _ => ?_) (by omega)
  dsimp only
  split
  · exact .pure _ _
  · exact (calls_attemptsP h _ _ _ _ _ _ _ _ _).bind fun _ => .pure _ _
theorem calls_verifyP (pk M sig : Bytes) : (verifyP p G b read pk M sig).Calls o (4 * a) :=
  (h _).bind_le (b := a + (a + (a + 0))) (fun _ => (h _).bind fun _ => (h _).bind fun _ => (h _).bind fun _ => .pure _ _)
    (by omega)
end Counts
end Refine.Nilas.Programs
