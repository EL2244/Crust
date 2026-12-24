import Nunatak.Whole.Proof.Split
import Nunatak.Engine.Proof.Wire.Join
/-! # The claims of the whole from those of its layers -/
noncomputable section
namespace Nunatak.Whole
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L : ℕ}

theorem front_others (c : Party) (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G) (expandA : Rho → Mat) (j : ℕ) :
    Front (X := linked G κ L) id (others c prf expandA j) j := by
  refine ⟨⟨fun i s => ?_, fun i p x s => ?_, fun i s => ?_⟩, fun shut x s => ?_⟩
  · simp only [askRun, serve_call, others, if_true]
  · simp only [askRun, serve_call, others, if_true, Option.map_id_fun, id_map]
  · simp only [askRun, serve_map, serve_call, others, if_true, Functor.map_map]
  · have pass : ∀ x : RunCall G κ L, (∀ k i, x ≠ .inl (.inr (.share k i))) → (∀ k i p y, x ≠ .inl (.inr (.batch k i p y))) →
        ((call x : RunProg G κ L _).serve (others c prf expandA j) s).Calls isRead 0 := fun x h h' => by
      rw [serve_call]
      exact others_calls c expandA prf j x s (own_zero (fun _ => rfl) _) (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
        (fun _ _ e => absurd e (h _ _)) (fun _ _ _ _ e => absurd e (h' _ _ _ _)) fun _ _ _ => le_rfl
    rcases x with (x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
    case inr =>
      simp only [guard]; split
      · trivial
      · exact pass _ (by simp) (by simp)
    all_goals first | trivial | exact pass _ (by simp) (by simp)
theorem plants : Plants := by
  intro _ H expandA G κ F M e e' L C Fw prf c strong B j N hN
  exact plants_of c prf H expandA C e e' Fw B (front_others c prf expandA j) strong [] (PMF.map_id _) hN
/-- From the byte game with random records to signing's game, for the forger over any front. -/
theorem random_le (wb : Wire.Bounded) [EarlyRule] {H expandA} {X : Runs L} {Y S : Type} [Fintype Y] [Nonempty Y]
    (C : Wire.Code F M L) (Fw) (c : Party) (prf : PairKey → Keygen.Name → Y × Keygen.KRec G)
    (front : (x : X.O) → S → KeyProg G κ Y (X.RO x × S)) (s₀ : S) (strong : Bool) (j : ℕ) {B : Forger X F M (.plain H expandA)}
    {m r : ℕ} {b : Budget} (hc : B.Counts m r) (hw : B.Within b) :
    (World.plain H expandA).Pr (aside (fun _ => unif (Wire.Record F M L))
      (Wire.openProg (.plain H expandA) (corrupt c) C Fw strong (toBytes c prf expandA front s₀ H j B))) ≤
      (World.plain H expandA).Pr (Protocol.game _ M strong (corrupt c) (sim _ (corrupt c) (Wire.seeds Fw)
        (Wire.toLink (corrupt c) C Fw (toBytes c prf expandA front s₀ H j B)))) + slipBound F b + Wire.linkLoss m r := by
  have t := fun {o m} (h : B.BatchCalls o m) => toBytes_calls c H expandA prf front s₀ j B h
  have h3 := wb H expandA F M L C Fw strong (corrupt c) (toBytes c prf expandA front s₀ H j B) m r b
    (fun y => ⟨t hc.1 y, t hc.2 y⟩) fun y => ⟨t hw.1 y, t hw.2.1 y, t hw.2.2.1 y, t hw.2.2.2.1 y, t hw.2.2.2.2.1 y,
      t hw.2.2.2.2.2.1 y, t hw.2.2.2.2.2.2.1 y, t hw.2.2.2.2.2.2.2.1 y, t hw.2.2.2.2.2.2.2.2.1 y, t hw.2.2.2.2.2.2.2.2.2 y⟩
  have e1 : (World.plain H expandA).env.Pr (Prod.fst <$> (Wire.openProg (.plain H expandA) (corrupt c) C Fw strong
      (toBytes c prf expandA front s₀ H j B)).serve (Common.Channels.underKeys Fw) fun _ => none) =
      (World.plain H expandA).Pr (Wire.game (.plain H expandA) (corrupt c) C Fw strong (toBytes c prf expandA front s₀ H j B)) := by
    simp only [World.Pr, Wire.pr_val, Wire.first_end]
  simp only [Common.Channels.prfMany, e1] at h3
  unfold World.Pr at h3 ⊢; linarith
/-- The whole from key generation's claim at one run, the planted key, and the byte game's bound by counts. -/
theorem realizes_of (kg : Keygen.Realizes) (wb : Wire.Bounded) : Realizes := by
  intro _ H expandA G κ F M e e' L C K kgr c strong B J d q m r b hG hB hc hw W Fw prf S
  refine (splits H expandA G κ F M e e' L C Fw prf c strong B J).trans (Finset.sum_le_sum fun j _ => ?_)
  have hn := oneRun_calls c e e' Fw H expandA C prf strong j B hB
  have h1 := kg G κ _ prf expandA c (oneRun c e e' Fw prf expandA H C strong j B) 1 d (q + 200 * d) hG
    (hn.1.of_le (by rintro (x | _ | _ | _ | _ | _) hx <;> exact hx))
    (hn.2.1.of_le (by rintro (x | _ | _ | _ | _ | _) hx <;> exact hx)) hn.2.2
  have h2 := plants H expandA G κ F M e e' L C Fw prf c strong B j b.reads hw.2.2.2.2.1
  have h3 := random_le wb C Fw c prf (X := linked G κ L) (others c prf expandA j) [] strong j hc hw
  have h4 := le_abs_self (Keygen.realPr prf c expandA (oneRun c e e' Fw prf expandA H C strong j B) -
    Keygen.idealPr prf c expandA (oneRun c e e' Fw prf expandA H C strong j B))
  rw [Finset.sum_range_one] at h1
  simp only [keygenLoss, engineLoss, S, W, bytesAt] at h2 ⊢
  linarith
theorem requests_pass [EarlyRule] {H expandA} {X : Runs L} {Y S : Type} [Fintype Y] [Nonempty Y] (C : Wire.Code F M L) (Fw)
    (c : Party) (prf : PairKey → Keygen.Name → Y × Keygen.KRec G) (front : (x : X.O) → S → KeyProg G κ Y (X.RO x × S)) (s₀ : S)
    (j : ℕ) {B : Forger X F M (.plain H expandA)} {N : ℕ} (h : B.Requests N) : (sim _ (corrupt c) (Wire.seeds Fw)
      (Wire.toLink (corrupt c) C Fw (toBytes c prf expandA front s₀ H j B))).Requests N :=
  sim_requests (Wire.toLink_requests fun y => toBytes_calls c H expandA prf front s₀ j B h y)
theorem unforgeable_of (r : Realizes) (pu : Protocol.Unforgeable65) : Unforgeable := by
  intro _ H expandA G κ F M e e' L C K kgr c B J d q m r' N P b hG hB hc hw hN hP W Fw prf B' w
  refine (r H expandA G κ F M e e' L C K kgr c false B J d q m r' b hG hB hc hw).trans (Finset.sum_le_sum fun j _ => ?_)
  have h2 := pu H expandA M (corrupt c) N P _ (requests_pass C Fw c prf (X := linked G κ L) (others c prf expandA j) [] j hN) hP
  simp only [B', w, W, Fw, prf, bytesAt] at h2 ⊢
  linarith
theorem strongUnforgeable_of (r : Realizes) (pu : Protocol.StrongUnforgeable65) : StrongUnforgeable := by
  intro _ H expandA G κ F M e e' L C K kgr c B J d q m r' N P b hG hB hc hw hN hP W Fw prf B' w
  refine (r H expandA G κ F M e e' L C K kgr c true B J d q m r' b hG hB hc hw).trans (Finset.sum_le_sum fun j _ => ?_)
  have h2 := pu H expandA M (corrupt c) N P _ (requests_pass C Fw c prf (X := linked G κ L) (others c prf expandA j) [] j hN) hP
  simp only [B', w, W, Fw, prf, bytesAt] at h2 ⊢
  linarith
end Nunatak.Whole
