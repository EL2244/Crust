import Refine.Chain.Proof.Game
/-! # Each vote that the model allows passes -/
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical Common chain_core
open _root_.Consensus (Suite Term Passes quorum)

theorem toHeader_injective {a b : header.Header} (h : toHeader a = toHeader b) : a = b := by
  cases a; cases b
  simp only [toHeader, _root_.Consensus.Header.mk.injEq, Reading.num_eq] at h
  obtain ⟨rfl, h1, h2, h3, h4⟩ := h
  rw [dig_injective h1, dig_injective h2, dig_injective h3, dig_injective h4]

theorem checked_passes {S : Suite} [Ext] (hA : Agrees S) {c L T top} (hc : InTerm S c L T top)
    (lists : List (vote.Subject × Slice Std.U8)) (hs : ∀ x ∈ lists, payloadLength x.1 + 90 ≤ Usize.max)
    (hl : ∀ x ∈ lists, ∃ cert, Listed T.size (quorum T.size) (Rust.bytes x.2.val) cert)
    (hp : ∀ x ∈ lists, Passes S T (toSubject x.1) (certOf T (quorum T.size) x.2)) :
    checked c.committee c.domain lists ⦃ b => b = true ⦄ := by
  obtain ⟨h1, h2, h3, hdom, hseats, hF, hfit⟩ := hc
  induction lists with
  | nil => exact (spec_ok _).2 rfl
  | cons x rest ih =>
    have hx := hs x List.mem_cons_self
    unfold checked
    refine spec_bind (committee_size_spec c.committee) fun n hn => ?_
    rw [hseats] at hn
    refine spec_bind (quorum_spec n (hn ▸ hfit.2.2.1)) fun q hq => ?_
    refine spec_bind (body_spec x.1 (by omega)) fun y hy => ?_
    refine spec_bind (list_check_spec hA _ _ _ q x.2 hF (body_fits hy hx)) fun good hgood => ?_
    refine spec_bind (ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)) (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      fun z hz => hp z (List.mem_cons_of_mem _ hz)) fun more hmore => (spec_ok _).2 ?_
    obtain ⟨cert, hcert⟩ := hl x List.mem_cons_self
    have hpass := hp x List.mem_cons_self
    rw [certOf_eq hcert] at hpass
    rw [hmore, (hgood.2 T _ hseats hdom (by rw [Rust.deref_val, hy])).2 ⟨cert, by rw [hq, hn]; exact hcert, hpass⟩]
    rfl

theorem votes_pass : VotesPass := by
  intro G _ hA log ns i k j L s block parent lists c T top hk hc hL hx hl ⟨hlive, _, hholds, hlists, hrule⟩
  have h2 : 2 ≤ L.val := hL ▸ hc.2.1
  have hx1 : payloadLength s + 90 ≤ Usize.max := hx.1
  unfold judge Nodes.at
  simp only [hk]
  rw [if_neg (not_not.2 hL)]
  refine spec_bind (own_committee c) fun K hK => spec_bind (own_domain c) fun d hd => ?_
  subst hK hd
  refine spec_bind (checked_passes hA hc lists hx.2 hl fun x hx =>
    (hlists _ (List.mem_map.2 ⟨x, hx, rfl⟩)).1) fun good hgood => ?_
  refine spec_bind (header_digest_spec hA block) fun x hx' => spec_bind (header_digest_spec hA parent) fun y hy' => ?_
  refine spec_bind (epoch_spec L block.height (by omega)) fun e he => ?_
  refine spec_bind (follows_spec hA L parent block) fun link hlink => ?_
  refine spec_bind (is_last_spec L block.height (by omega)) fun last hlast => ?_
  refine spec_bind (body_spec s (by omega)) fun b hb => ?_
  refine spec_bind (message_spec c.domain j b.deref (body_fits hb hx1)) fun m _ => (spec_ok _).2 ?_
  rw [if_pos]
  · rfl
  refine ⟨hlive, hholds, hgood, ?_⟩
  cases s with
  | Notarize p =>
    obtain ⟨f1, f2, v1, v2, v3, f3⟩ := hrule
    refine ⟨⟨hx' ▸ f1, he.trans (hL ▸ f2), f3.imp (hlink.2 G rfl hL.symm h2).2 fun r => ?_⟩, v1, v2, hy' ▸ v3⟩
    exact ⟨toHeader_injective r.1, hlast.2 (hL ▸ r.2)⟩
  | _ => exact hrule

end Refine.Chain
