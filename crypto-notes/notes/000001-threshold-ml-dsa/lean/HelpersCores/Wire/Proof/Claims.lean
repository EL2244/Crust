import HelpersCores.Wire.Proof.Points
/-! # The sums of inputs, from true values -/
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.KeyOnly
open NunatakCores (Profile Parties Chal)
variable {p : Profile} {Γ : Parties} {L : Locks} {C : Cast p Γ L} (ok : C.Ok) (okΓ : Γ.Ok) (X : Front C) (A : Mat)
include ok

theorem sum_helpers {M : Type} [AddCommGroup M] [Module Fq M] (hR : #X.R = C.h + 1) (v : M) (ν : C.Helper → M) :
    ∑ a ∈ X.R \ C.bad, weightAt C.pt X.R a • point C.pt C.plus v ν a = v - rest C.pt X.R C.bad ν :=
  sum_points ok.points.1 (fun a => (ok.points.2.2.2.1 a).1) ok.helpers.2.1 hR ok.helpers.1 v ν
theorem stored_point (ξ : Vec 5 Fq) (x : Vec 6 Fq) (a : C.Helper) : point C.pt C.plus x X.x a - 2 • A.app (point C.pt C.plus ξ X.xi a) - X.offset A =
    point C.pt C.plus (x - 2 • A.app ξ - X.offset A) (fun a => X.x a - 2 • A.app (X.xi a) - X.offset A) a := by
  have := point_map (pt := C.pt) (C := C.plus) ((2 : ℕ) • A.lin) ξ X.xi a
  rw [point_sub (ν := fun a => X.x a - 2 • A.app (X.xi a)) (ν' := fun _ => X.offset A), point_sub (ν := X.x) (ν' := fun a => 2 • A.app (X.xi a)),
    point_const ok.points.1 fun a => (ok.points.2.2.2.1 a).1]
  simp only [LinearMap.smul_apply, show ∀ v, A.lin v = A.app v from fun _ => rfl] at this
  rw [this]
include okΓ
theorem sum_shares {M : Type} [AddCommGroup M] [Module Fq M] (v : M) (ν : Γ.Party → M) :
    ∑ j ∈ Γ.honest X.crew, X.share v ν j = v - rest C.holder (Γ.signers X.crew) Γ.C ν := by
  exact sum_points (pt := C.holder) ok.points.2.2.1 ok.points.2.2.2.2 (h := #C.named) rfl (R := Γ.signers X.crew) (D := Γ.C)
    ((okΓ.size.2 _).trans ok.holders.2.symm) ok.holders.1 v ν
theorem resp_sum (hR : #X.R = C.h + 1) (ξ s : Vec 5 Fq) (c : Chal) :
    ∑ j ∈ Γ.honest X.crew, 8 • scale c (X.share s X.key.s j) + ∑ a ∈ X.R \ C.bad, weightAt C.pt X.R a • point C.pt C.plus ξ X.xi a =
      ξ + 8 • scale c s - X.knownResp c := by
  rw [sum_helpers ok X hR, ← smul_sum, ← scale_sum, sum_shares ok okΓ, Front.knownResp, scale_sub, smul_sub]; abel
theorem low_sum (hR : #X.R = C.h + 1) (ξ s : Vec 5 Fq) (x : Vec 6 Fq) (c : Chal) :
    ∑ j ∈ Γ.honest X.crew, 2 • A.app (8 • scale c (X.share s X.key.s j)) + (∑ a ∈ X.R \ C.bad, 2 • A.app (weightAt C.pt X.R a • point C.pt C.plus ξ X.xi a) +
      ∑ a ∈ X.R \ C.bad, weightAt C.pt X.R a • (point C.pt C.plus x X.x a - 2 • A.app (point C.pt C.plus ξ X.xi a) - X.offset A)) =
      2 • A.app (ξ + 8 • scale c s) + (x - 2 • A.app ξ - X.offset A) - X.knownLow A c := by
  simp only [stored_point ok]
  rw [sum_helpers ok X hR, ← add_assoc, ← smul_sum, ← smul_sum, ← smul_add, ← app_sum, ← app_sum, ← app_add, resp_sum ok okΓ X hR, Front.knownLow, app_sub, smul_sub]
  abel
theorem lock_sum {ε : ℝ} (okL : L.Ok ε) (hP : #X.panel = 2 * C.h + 1) (K : L.Key) (i : Γ.Party) (ξ : Vec 5 Fq) (x : Vec 6 Fq) (s : Pair) (W : High) (c : Chal) :
    ∑ j ∈ Γ.honest X.crew, ((StagedHelpers.along c (X.share (K.1 * L.pack (8 • modq s.1, 16 • A.app (modq s.1))) (X.key.σ i) j), 0) : L.Tag) +
      ∑ a ∈ X.panel \ C.bad, X.product a (point C.pt C.plus K.1 (X.key.points i · |>.1) a, point C.pt' C.plus K.2 (X.key.points i · |>.2) a)
        (point C.pt C.plus ξ X.xi a) (point C.pt C.plus x X.x a) (point C.pt' C.plus (C.enter W) X.top a) =
      L.tag K ((ξ + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2) + 16 • scale c (Common.image A s)), W) - X.knownLock c i := by
  have first := sum_products ok.points.1 (fun a => (ok.points.2.2.2.1 a).1) ok.helpers.2.1 hP ok.helpers.1 (inner.compl₂ L.pack) K.1 (X.key.points i · |>.1)
    (ξ, x) fun a => (X.xi a, X.x a)
  have second := sum_products ok.points.2.1 (fun a => (ok.points.2.2.2.1 a).2) ok.helpers.2.1 hP ok.helpers.1 (inner.compl₂ C.place) K.2 (X.key.points i · |>.2)
    (C.enter W) X.top
  have pair (a) : point C.pt C.plus (ξ, x) (fun a => (X.xi a, X.x a)) a = (point C.pt C.plus ξ X.xi a, point C.pt C.plus x X.x a) :=
    Prod.ext (point_map (LinearMap.fst Fq (Vec 5 Fq) (Vec 6 Fq)) (ξ, x) _ a) (point_map (LinearMap.snd Fq (Vec 5 Fq) (Vec 6 Fq)) (ξ, x) _ a)
  have along (v : Fin 256 → L.F) (ν) : ∑ j ∈ Γ.honest X.crew, StagedHelpers.along c (X.share v ν j) =
      StagedHelpers.along c v - StagedHelpers.along c (rest C.holder (Γ.signers X.crew) Γ.C ν) := by
    simp only [StagedHelpers.along]
    rw [sum_comm, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ => by rw [← smul_sum, ← Finset.sum_apply, sum_shares ok okΓ, Pi.sub_apply, smul_sub]
  have key : StagedHelpers.along c (K.1 * L.pack (8 • modq s.1, 16 • A.app (modq s.1))) =
      ∑ n, K.1 n * L.pack (8 • scale c (modq s.1), 16 • scale c (A.app (modq s.1))) n := sum_congr rfl fun n _ => by
    rw [← scale_nsmul, ← scale_nsmul, okL.first.acts c (8 • modq s.1, 16 • A.app (modq s.1)), Pi.mul_apply, mul_smul_comm]
  simp only [pair, HelpersCores.inner, LinearMap.compl₂_apply, LinearMap.mk₂_apply, smul_eq_mul, ok.wires] at first second
  refine Prod.ext ?_ ?_ <;> simp only [Front.product, Front.knownLock, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum, Locks.tag]
  · rw [first, along, key]
    have : ∑ n, K.1 n * L.pack (ξ + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2) + 16 • scale c (Common.image A s)) n =
        ∑ n, K.1 n * L.pack (ξ, x) n + ∑ n, K.1 n * L.pack (8 • scale c (modq s.1), 16 • scale c (A.app (modq s.1))) n := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [← mul_add, ← Pi.add_apply (L.pack _), ← map_add]
      refine congrArg (fun v => K.1 n * L.pack v n) (Prod.ext rfl ?_)
      simp only [Prod.snd_add, Common.image, scale_add, smul_add]; abel
    rw [this]; abel
  · rw [second]; simp
end HelpersCores.Wire
