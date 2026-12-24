import Refine.Nunatak.Proof.Total.Answers
import Refine.Nunatak.Proof.Total.Contract
import Refine.Nunatak.Statement.Dealer
/-! # The dealer returns on all bytes -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical

variable [X : nunatak.Ext] (D : Defined)
include D
theorem holdsSeed {keys : nunatak.engine.Keys} (k : KeysOk keys) (roles : Roles) (K : Piece)
    (h : keys.party.val ≠ (roles (lacking K)).val) :
    ∃ s, HoldsSeed keys roles K s (seedOf X (bytes (keys.pair.val[(roles (lacking K)).val]!).val)) :=
  (k.2.2 _ (roles (lacking K)).isLt h.symm).imp fun _ hs => ⟨hs, seeded D _⟩
theorem dealer_returns (H : Deals) (keys) (x : Slice U8) (k : KeysOk keys) (s : Short x) : nunatak.engine.dealer keys x ⦃ o =>
    ∀ one two, o = .Ok (one, two) → one.val.length + two.val.length < 2 ^ 40 ⦄ := by
  by_cases c : ∃ (rq : Request) (t : Bytes), rq.plan.Ok ∧ rq.plan.old.Nodup ∧ t.length = 64 ∧
      bytes x.val = requestBytes (bytes keys.tr.val) rq ++ t
  swap
  · exact WP.spec_mono (H.malformed keys x s fun rq t a o b e => c ⟨rq, t, a, o, b, e⟩) fun r e _ _ e' => by rw [e] at e'; cases e'
  obtain ⟨rq, t, ok, once, l, e⟩ := c
  by_cases p : keys.party.val = (rq.plan.roles 0).val
  swap
  · exact WP.spec_mono (H.other keys x rq t ok once l e p) fun r e _ _ e' => by rw [e] at e'; cases e'
  have ne (K : Piece) (h : lacking K ≠ 0) : keys.party.val ≠ (rq.plan.roles (lacking K)).val := fun x =>
    h (rq.plan.roles.injective (Fin.ext (x.symm.trans p)))
  obtain ⟨a, ha⟩ := holdsSeed D k rq.plan.roles 0 (ne 0 (by decide))
  obtain ⟨b, hb⟩ := holdsSeed D k rq.plan.roles 1 (ne 1 (by decide))
  obtain ⟨A, hA⟩ := k.2.1
  obtain ⟨sA, sB, g, asked⟩ : ∃ sA sB g, Asked keys rq A a b sA sB g :=
    ⟨_, _, _, ok, p, hA, ha, hb, D.coinWords, answers D _ _ fun _ _ => 0, digests D _ ok _ _, ⟨sealsOne D _ ok _ _,
      sealsTwo D _ ok _ _⟩, once⟩
  by_cases u : t = tagsOn sA sB (g (.sid rq))
  swap
  · exact WP.spec_mono (H.untagged keys x rq _ _ _ t ok once p asked.a.seed asked.b.seed asked.oracles l e u) fun r e _ _ e' => by rw [e] at e'; cases e'
  refine WP.spec_mono (H.deals keys x rq A a b _ _ _ asked (u ▸ e)) ?_
  rintro _ ⟨y₁, y₂, v, rfl, -, -, l₁, -, l₂⟩ _ _ ⟨⟩
  have l₁ := congrArg List.length l₁
  have l₂ := congrArg List.length l₂
  have := twoLen_lt ok
  simp only [List.length_drop, bytes_length, b32Bytes_length] at l₁ l₂
  omega

end Refine.Nunatak.Engine
