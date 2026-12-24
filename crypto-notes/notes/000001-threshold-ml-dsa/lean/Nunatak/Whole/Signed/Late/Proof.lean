import Nunatak.Whole.Signed.Late.Statement
import Nunatak.Whole.Signed.Proof.Top
import Nunatak.Whole.Late.Proof.Top
import Nunatak.Engine.Keygen.Proof.Signed.Order
/-! # The bounds by instances, with signed broadcasts -/
noncomputable section
namespace Nunatak.Whole.Signed.Late
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both)
open Nunatak.Whole.Bound (pairAt paired pairs)
open Nunatak.Whole.Late (atRun firsts Met Instances)
open Nunatak.Engine.Keygen.Bind (draws Clash law_leaves)
open Nunatak.Engine.Keygen.Signed (Scheme Said Note bases level flat Forged Collides Hit low)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party)

theorem wins_base {y : ℕ × Prop} {N : List (Note κ Γ)} (h : Wins c y N) (nf : ¬ Forged N) : Bound.Wins c y (bases N) := by
  obtain ⟨g, i, n, e, pa, no, op⟩ := h
  refine ⟨g, i, n.toNote, by rw [bases, List.getElem?_map, e]; rfl, pa.resolve_right fun f => nf ⟨n, List.mem_of_getElem? e, i, f⟩, no,
    fun a n' p x => ?_⟩
  rw [bases, List.getElem?_map, Option.map_eq_some_iff] at x
  obtain ⟨m, a₁, rfl⟩ := x
  exact op a m p a₁
theorem met_level {run} {N : List (Keygen.Bind.Note κ)} (h : Met c run N) : Met c run (N.map level) := by
  obtain ⟨cl, ⟨i, hi, n, e, pa⟩, only⟩ := h
  refine ⟨Keygen.Signed.clean_level.2 cl, ⟨i, hi, _, level_at.2 ⟨n, e, rfl⟩, pa⟩, fun a m x p => ?_⟩
  obtain ⟨u, a₁, rfl⟩ := level_at.1 x
  exact only a u a₁ p
theorem wider : Wider := by
  intro _ H expandA G κ Γ F M e e' L L' C D nm Mac Fw prf c code dg strong B J pl
  rw [chance, ← Keygen.Signed.same_game, later, Keygen.Signed.timed_eq c D nm Mac prf expandA dg pl,
    Keygen.Signed.timed_eq c D nm Mac prf expandA dg pl]
  exact Env.pr_mono_map _ _ fun y _ ⟨⟨g, i, n, e, pa, no, op⟩, j⟩ => ⟨⟨g, i, n, e, pa, no, fun a n' p x o => absurd o (op a n' p x)⟩, j⟩
open Nunatak.Engine.Keygen.Signed (Forged Collides) in
theorem back : Back := by
  intro _ H expandA G κ Γ _ F M e e' L L' C D nm Mac Fw prf c code dg strong B J n₁ n pl hs
  have hn := outside_calls c e e' Fw expandA H C strong B (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hs.2
  refine (Keygen.Signed.timed_le c D nm Mac prf expandA dg pl _ (A₁ := fun y _ N => (Wins c y N ∧ y.1 ∈ J) ∨ (Forged N ∨ Collides N))
    (A₂ := fun _ past N => ¬ Forged N ∧ Keygen.Bind.Stale c past (bases N)) ?first).trans
    (add_le_add ((Keygen.Signed.same_game G κ Γ _ L' D nm Mac prf expandA c code dg _
      (fun y N => (Wins c y N ∧ y.1 ∈ J) ∨ (Forged N ∨ Collides N)) _).trans_le ?second)
      (Keygen.Signed.recent G κ Γ _ L' D nm Mac prf expandA c code dg _ _ n pl
        (hn.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h))))
  case first =>
    rintro y past s t ⟨⟨g, i, m, x, pa, no, op⟩, j⟩
    by_cases f : Forged (s.map (·.note))
    · exact .inl (.inr (.inl f))
    refine (Classical.em _).elim (fun z => .inr ⟨f, z⟩) fun ns => .inl (.inl ⟨⟨g, i, m, x, pa, no, fun a n' p x' o =>
      ns ⟨_, _, a, ?_, p, op a n' p x' o⟩⟩, j⟩)
    refine (Keygen.Bind.passed_cases (t.2 (not_exists.1 (mt Keygen.Signed.forged_iff.2 f))) (n := m.toNote) (k := pairAt c y.1 i) ?_
      (pa.resolve_right fun z => f ⟨m, List.mem_of_getElem? x, i, z⟩)).1
    rw [List.getElem?_map, Option.map_eq_some_iff] at x
    obtain ⟨r, er, rfl⟩ := x
    exact Keygen.Bind.at_note (Keygen.Signed.at_base er)
  refine le_trans ?_ (add_le_add le_rfl (Keygen.Signed.forged_le c D nm Mac prf expandA dg pl (outside c e e' Fw expandA H C strong B)))
  rw [chance, Keygen.Signed.chance, Keygen.Signed.chance, Keygen.Signed.chance]
  exact Env.pr_le_add_of_imp _ _ fun _ _ => id
theorem reduces : Reduces := by
  intro _ H expandA G κ Γ _ F M e e' L L' C D nm Mac Fw prf c code dg strong B J n₁ n pl ⟨h₁, hn⟩
  have hn := outside_calls c e e' Fw expandA H C strong B (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hn
  refine (Keygen.Signed.timed_le c D nm Mac prf expandA dg pl _ (A₁ := fun y _ N => (Wins c y N ∧ y.1 ∈ J) ∨ Forged N)
    (A₂ := fun _ past N => ¬ Forged N ∧ Keygen.Bind.Stale c past (bases N)) ?first).trans
    (add_le_add ((Keygen.Signed.same_game G κ Γ _ L' D nm Mac prf expandA c code dg _ (fun y N => (Wins c y N ∧ y.1 ∈ J) ∨ Forged N)
      _).trans_le ?second) (Keygen.Signed.recent G κ Γ _ L' D nm Mac prf expandA c code dg _ _ n pl
        (hn.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h))))
  case first =>
    rintro y past s t ⟨⟨g, i, m, x, pa, no, op⟩, j⟩
    by_cases f : Forged (s.map (·.note))
    · exact .inl (.inr f)
    refine (Classical.em _).elim (fun z => .inr ⟨f, z⟩) fun ns => .inl (.inl ⟨⟨g, i, m, x, pa, no, fun a n' p x' o =>
      ns ⟨_, _, a, ?_, p, op a n' p x' o⟩⟩, j⟩)
    refine (Keygen.Bind.passed_cases (t.2 (not_exists.1 (mt Keygen.Signed.forged_iff.2 f))) (n := m.toNote) (k := pairAt c y.1 i) ?_
      (pa.resolve_right fun z => f ⟨m, List.mem_of_getElem? x, i, z⟩)).1
    rw [List.getElem?_map, Option.map_eq_some_iff] at x
    obtain ⟨r, er, rfl⟩ := x
    exact Keygen.Bind.at_note (Keygen.Signed.at_base er)
  have fg := Keygen.Signed.forged_le c D nm Mac prf expandA dg pl (outside c e e' Fw expandA H C strong B)
  have cl := (Keygen.Signed.strip_le c D nm Mac prf expandA dg pl (fun _ b => Clash c b) (outside c e e' Fw expandA H C strong B)).trans
    (Keygen.Bind.clash_rare c D nm Mac prf expandA flat _ (Keygen.Signed.strip_starts c code dg
      (hn.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h))))
  have st := Keygen.Signed.strip_le c D nm Mac prf expandA dg pl
    (fun y b => (y.2 ∧ y.1 ∈ J) ∧ Met c (pairAt c y.1) (b.map (·.note))) (outside c e e' Fw expandA H C strong B)
  have inv := Keygen.Signed.play_inv c D nm Mac prf expandA dg pl (outside c e e' Fw expandA H C strong B)
  rw [strip_outside] at st
  have fp := Bound.first_pairs c D nm Mac prf expandA flat e e' Fw H C strong _ (stripped_starts c code dg B
    (h₁.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h)))
  let p := (Bound.outside c e e' Fw expandA H C strong (stripped c code dg B)).serve
    (Keygen.Bind.hostOn c D nm Mac prf expandA flat fun _ => draws) []
  let A (k : ℕ) (y : (ℕ × Prop) × Instances G κ L L') : Prop := (y.1.1 = k ∧ y.1.2) ∧ Met c (pairAt c k) (y.2.map (·.note))
  have b := (Env.pr_mono_map (Env.random Keygen.Call.law) p (A := fun y => (y.1.2 ∧ y.1.1 ∈ J) ∧ Met c (pairAt c y.1.1) (y.2.map (·.note)))
    (B := fun y => ∃ k ∈ pairs J n₁, A k y) fun y hy h =>
      ⟨_, mem_filter.2 ⟨mem_range.2 (law_leaves _ fp y hy h.1.1 h.2.1), h.1.2⟩, ⟨rfl, h.1.1⟩, h.2⟩).trans
    ((Keygen.Bind.pr_exists_le (Env.random Keygen.Call.law) p (pairs J n₁) A).trans (sum_le_sum fun k _ =>
      Whole.Late.pair_le c D nm Mac prf expandA flat k e e' Fw H C strong _))
  rw [Keygen.Signed.chance] at fg
  rw [add_assoc, add_assoc, ← add_assoc (forgeries ..), Keygen.Signed.chance]
  refine le_trans ?_ (add_le_add (st.trans b) (add_le_add fg cl))
  generalize Keygen.Signed.play c code D nm Mac prf expandA dg (outside c e e' Fw expandA H C strong B) = g at inv ⊢
  refine (Env.pr_le_add_of_imp (Env.random Keygen.Call.law) g (C := fun y => (Forged (y.2.map (·.note)) ∨ Collides (y.2.map (·.note))) ∨
    Clash c (y.2.map low) ∧ ∀ j, ¬ Hit y.2 j) fun y hy h => (Classical.em _).elim .inr fun no => .inl ?_).trans
    (add_le_add le_rfl (Env.pr_le_add_of_imp _ g fun _ _ => id))
  have nf : ¬ Forged (y.2.map (·.note)) := fun f => no (.inl (.inl f))
  replace h := h.resolve_right nf
  have clear := not_exists.1 (mt Keygen.Signed.forged_iff.2 nf)
  have eb : bases (y.2.map (·.note)) = (y.2.map Keygen.Signed.Run.base).map (·.note) := by simp only [bases, List.map_map]; rfl
  obtain ⟨w, m⟩ := Whole.Late.wins_met c ((law_leaves _ inv y hy).1.2 clear) (eb ▸ wins_base c h.1 nf)
    (fun x => no (.inl (.inr (Keygen.Signed.collides_of x)))) fun x => no (.inr ⟨Keygen.Signed.clash_low x, clear⟩)
  refine ⟨⟨⟨w, h.2⟩, ?_⟩, clear⟩
  have := met_level c (eb ▸ m : Met c _ (bases (y.2.map (·.note))))
  rwa [← Keygen.Signed.low_notes] at this
theorem counts : Counts := by
  intro H expandA G κ Γ F M L L' D nm Mac prf c code dg B one
  obtain ⟨a, b, z⟩ := Whole.Late.counts H expandA G κ F M L L' D nm Mac prf c flat (stripped c code dg B) fun _ _ => trivial
  refine ⟨fun k d q h => ?_, fun j o m h => b j o m (stripped_batch c code dg B h), fun k => ⟨fun d q h =>
    Bytes.recount ((z k).1 d (q + d) (stripped_generates c code dg B one h)) (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl),
    fun o m h => (z k).2 o m (stripped_batch c code dg B h)⟩⟩
  have := a k d (q + d) (stripped_generates c code dg B one h)
  rwa [show q + d + 301 * d = q + 302 * d by omega] at this
theorem realizes_of (hr : Rare) (kg : Keygen.Wire.Realizes) (wb : Wire.Bounded) : Realizes := by
  intro _ H expandA G κ Γ _ F M e e' L L' C D nm Mac K ι c code dg strong B J n₁ n d q m r b pl one hn hB hc hw W Fw prf B₁ S
  have flat1 : ∀ ρ hs, ((flat : Keygen.Bind.Digest G κ) ρ hs).Calls (fun _ => true) 1 := fun _ _ => trivial
  let A (k : ℕ) := Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (Whole.Late.onPair c D nm Mac prf expandA flat k B₁)
  let I (k : ℕ) := Keygen.idealPr prf c expandA (Keygen.Wire.toLink D nm Mac prf c (A k))
  have pair (k : ℕ) : Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0} (Whole.Late.onPair c D nm Mac prf expandA flat k B₁) ≤
      I k + Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA (A k) (d + 2) (q + 302 * d) := by
    refine (Bytes.one_le c D nm Mac prf expandA e e' Fw H C strong _ 0).trans ?_
    have gen := Whole.Late.onPair_generates c D nm Mac prf expandA flat k B₁ flat1 (stripped_generates c code dg B one hB)
    rw [show q + d + 301 * d = q + 302 * d by omega] at gen
    have hA := Bytes.oneRun_calls c D nm Mac prf expandA e e' Fw H C strong 0 _ gen
    have h1 := kg G κ _ L' D nm Mac prf expandA c (A k) 1 (d + 2) (q + 302 * d + 300 * (d + 2)) (Bound.card_field ι)
      (hA.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
      (hA.2.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h)) hA.2.2
    have h2 := Bytes.Kmac.loss_le ι D nm Mac c expandA K (d + 2) (q + 302 * d)
      (A := A k) (hA.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
    have h4 := (abs_le.1 h1).2
    rw [Finset.sum_range_one, show q + 302 * d + 300 * (d + 2) + (d + 2) = q + 302 * d + 301 * (d + 2) by omega] at h4
    simp only [Bytes.keygenLoss] at h2
    simp only [I, A, prf] at h2 h4 ⊢
    linarith
  have t := fun j {o m} (h : B.BatchCalls o m) => Whole.Late.atRun_calls c D nm Mac prf expandA flat H B₁ j (stripped_batch c code dg B h)
  have run (j : ℕ) : ∑ k ∈ pairs J n₁ with k.unpair.1 = j, I k ≤
      W.Pr (Protocol.game W M strong (corrupt c) (S j)) + engineLoss F b m r := by
    have h1 := Whole.Late.merges H expandA G κ F M e e' L L' C D nm Mac Fw prf c flat strong B₁ j b.reads _ flat1
      (fun k (hk : k ∈ (pairs J n₁).filter fun k => k.unpair.1 = j) => (mem_filter.1 hk).2) (stripped_batch c code dg B hw.2.2.2.2.1)
    have h2 := Whole.Late.random_le wb C Fw c strong (atRun c D nm Mac prf expandA flat H j B₁) (fun y => ⟨t j hc.1 y, t j hc.2 y⟩)
      fun y => ⟨t j hw.1 y, t j hw.2.1 y, t j hw.2.2.1 y, t j hw.2.2.2.1 y, t j hw.2.2.2.2.1 y, t j hw.2.2.2.2.2.1 y,
        t j hw.2.2.2.2.2.2.1 y, t j hw.2.2.2.2.2.2.2.1 y, t j hw.2.2.2.2.2.2.2.2.1 y, t j hw.2.2.2.2.2.2.2.2.2 y⟩
    simp only [engineLoss, S, W, I, A] at h1 h2 ⊢
    linarith
  refine (reduces H expandA G κ Γ F M e e' L L' C D nm Mac Fw prf c code dg strong B J n₁ n pl hn).trans
    (add_le_add (binding_le c hr pl hB ((sum_le_sum fun k _ => pair k).trans ?_)) le_rfl)
  rw [sum_add_distrib, ← sum_fiberwise_of_maps_to (t := firsts J n₁) (g := fun k => k.unpair.1) fun k hk => mem_image_of_mem _ hk]
  exact add_le_add_left (sum_le_sum fun j _ => run j) _
theorem unforgeable_of (r : Realizes) (pu : Protocol.Unforgeable65) (ps : Protocol.StrongUnforgeable65) : Unforgeable := by
  intro K _ H expandA G κ Γ _ F M e e' L L' C D nm Mac ι c code dg B J n₁ n d q m r' N P b pl one hn hB hc hw hN hP W Fw prf A B' w rare keygen
  have rq (j) : (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (atRun c D nm Mac prf expandA flat H j A))).Requests N :=
    sim_requests (Wire.toLink_requests fun y => Whole.Late.atRun_calls c D nm Mac prf expandA flat H A j (stripped_batch c code dg B hN) y)
  have four {x x' y z u : ℝ} (h : x ≤ x') : x + y + z + u ≤ x' + (y + z + u) := by linarith
  refine ⟨(r H expandA G κ Γ F M e e' L L' C D nm Mac K ι c code dg false B J n₁ n d q m r' b pl one hn hB hc hw).trans
      (four (sum_le_sum fun j _ => ?_)),
    (r H expandA G κ Γ F M e e' L L' C D nm Mac K ι c code dg true B J n₁ n d q m r' b pl one hn hB hc hw).trans
      (four (sum_le_sum fun j _ => ?_))⟩
  · have h2 := pu H expandA M (corrupt c) N P _ (rq j) hP
    simp only [rare, B', w, W, Fw, prf, A] at h2 ⊢
    linarith
  · have h2 := ps H expandA M (corrupt c) N P _ (rq j) hP
    simp only [rare, B', w, W, Fw, prf, A] at h2 ⊢
    linarith
end Nunatak.Whole.Signed.Late
