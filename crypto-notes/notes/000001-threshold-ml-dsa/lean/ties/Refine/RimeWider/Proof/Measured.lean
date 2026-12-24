import Refine.RimeWider.Proof.Measured.Calls
import Refine.RimeWider.Proof.Measured.Classes
import Refine.RimeWider.Proof.Keys
/-! # A party loaded for measurements -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Keys (need_pos need_neg try_gives residual_eq vec_to)

namespace Measured
variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : group.Group} {g : Group} (hg : IsGroup φ x g) (i : U16)
include hX hg
/-- Either form of the party, before the list is set. -/
theorem unchecked_spec (hi : i.val ∈ g.ρ.parties) (seeds : Slice U8) (hl : seeds.val.length = 32 * (g.ρ.held φ i.val).length)
    (l : Slice U64) (hq : Holding (l.val.map (setOf ·.val)) g.ρ i.val) : parts.unchecked x i seeds l ⦃ (Gives (fun y a =>
      a.g = g ∧ ∀ v : alloc.vec.Vec U64, v.val = l.val → IsListed φ (l.val.map (setOf ·.val)) { y with «only» := some v } a) ·
      (expanded φ g i.val (bytes seeds.val))) ⦄ := by
  have owner {a} (e : expanded φ g i.val (bytes seeds.val) = .ok a) : a.g = g ∧ a.i = i.val := by
    unfold expanded at e
    dsimp only at e
    generalize every (g.ρ.held φ i.val) _ = o at e
    generalize every (g.ρ.own φ i.val) _ = o' at e
    cases o <;> cases o' <;> cases e
    exact ⟨rfl, rfl⟩
  have kept (nc : ¬ Cached (l.val.map (setOf ·.val)) g.ρ) : party.Signer.unchecked x i seeds ⦃ (Gives (fun y a =>
      a.g = g ∧ ∀ v : alloc.vec.Vec U64, v.val = l.val → IsListed φ (l.val.map (setOf ·.val)) { y with «only» := some v } a) ·
      (expanded φ g i.val (bytes seeds.val))) ⦄ := by
    refine spec_mono (Load.unchecked_spec hX hg i hi seeds hl) ?_
    unfold Load.seedAt
    rintro _ (⟨y, p, ζ, rfl, hp, hn, hy⟩ | ⟨rfl, h⟩)
    · simp only [expanded, hp, hn, must, Bind.bind, Except.bind, pure, Except.pure]
      exact ⟨rfl, fun v ev => ⟨⟨hy.group, hy.party, hy.keys⟩, ⟨v, rfl, by rw [ev]⟩, hq,
        .inl ⟨⟨⟨hy.group, hy.party, hy.keys⟩, hy.holds, hy.kept⟩, nc⟩⟩⟩
    · rcases h with h | h
      · simp only [expanded, h, must, Bind.bind, Except.bind]; rfl
      · simp only [expanded, h]
        generalize every (g.ρ.held φ i.val) _ = o
        cases o <;> rfl
  have he := hg.row.estimates
  have hf := hg.row.sizes.2.2.2.2.1
  unfold parts.unchecked
  rcases e2 : g.ρ.estimates with ⟨β₀, β₁, β₂⟩ | count <;> rcases e1 : x.row.estimates with _ | _ <;> rw [e1, e2] at he <;>
    try exact he.elim
  · simp only [bind_tc_ok, uncurry_apply_pair, if_true]
    rw [← e1]
    split_ifs with c1 c2
    · have c1 : l.val.length = 1 := by scalar_tac
      have c : Cached (l.val.map (setOf ·.val)) g.ρ := ⟨by simpa using c1, by rw [← hf, c2]; rfl, by rw [Row.form, e2]⟩
      obtain ⟨s, es⟩ := List.length_eq_one_iff.1 c1
      refine spec_bind (AllLive.Tie.slice_index l _ (by simp [c1])) fun t et => ?_
      obtain rfl : t = s := by rw [et, es]; rfl
      refine spec_mono (for_set_spec hX hg e2 i hi seeds hl t (hq _ (by simp [es]))) fun r hr => ?_
      cases r <;> cases e : expanded φ g i.val (bytes seeds.val) <;> rw [e] at hr <;> try exact hr
      obtain ⟨k, z, ef, hb⟩ := hr
      obtain ⟨o1, o2⟩ := owner e
      exact ⟨o1, fun v ev => ⟨⟨k.group, k.party, k.keys⟩, ⟨v, rfl, by rw [ev]⟩, by rw [o1, o2]; exact hq,
        .inr ⟨o1 ▸ c, t, z, ef, by simp [es], hb⟩⟩⟩
    · exact kept fun c => c2 (UScalar.eq_of_val_eq (by rw [hf, c.2.1]; rfl))
    · exact kept fun c => c1 (UScalar.eq_of_val_eq (by simpa using c.1))
  · simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, ite_self]
    rw [← e1]
    exact kept fun c => by have := c.2.2; rw [Row.form, e2] at this; cases this

omit hg in
theorem load_spec {y : params.Row} {ρ : Row} (hF : Fills φ ρ) (h : IsRow y ρ) (seed : Array U8 64#usize) (record : Slice U8)
    (e : Values) (parcel : Slice U8) (l : Slice U64) (hl : l.length < 2 ^ 31) :
    parts.load_checking y seed i record e parcel l ⦃ (Gives (IsLimited φ (l.val.map (setOf ·.val))) ·
      (loadChecking φ (l.val.map (setOf ·.val)) ρ (bytes seed.val) i.val (bytes record.val) (owned e.val) (bytes parcel.val))) ⦄ := by
  unfold parts.load_checking loadChecking
  simp only [Keys.tested_eq h, bind_tc_ok, if_true]
  refine spec_bind (clone_spec h) ?_
  rintro _ rfl
  refine spec_bind (Dealer.trusted_spec hX hF h record e) fun r hr => try_gives hr ?_ residual_eq
  rintro x g ⟨hg, rfl⟩
  have ⟨_, ht, hn, _⟩ := hg.row.sizes
  dsimp only
  split
  · rename_i c0
    rw [need_neg fun h => by have := mem_parties.1 h.1; rw [c0] at this; simp at this]; exact (spec_ok _).2 rfl
  rename_i c0
  split
  · rw [need_neg fun h => by have := mem_parties.1 h.1; scalar_tac]; exact (spec_ok _).2 rfl
  have hi : i.val ∈ g.ρ.parties := by rw [mem_parties]; scalar_tac
  step as ⟨b1, e1⟩
  split
  · rename_i c1
    rw [need_neg fun h => h.2.1 (by simpa [e1] using c1)]; exact (spec_ok _).2 rfl
  rename_i c1
  have ne : l.val.map (setOf ·.val) ≠ [] := by simpa [e1] using c1
  refine spec_bind (quorums_spec _ _ l i (by rw [hn]; exact (tame hg.row.listed).sizes.2.2.1)) fun b2 e2 => ?_
  replace e2 : b2 = true ↔ Holding (l.val.map (setOf ·.val)) g.ρ i.val := by
    rw [e2, ht, hn, Holding, List.forall_mem_map]; simp only [Row.Quorum, and_assoc]
  split
  swap
  · rename_i c2; rw [need_neg fun h => c2 (e2.2 h.2.2)]; exact (spec_ok _).2 rfl
  rename_i c2
  have hq := e2.1 c2
  rw [need_pos ⟨hi, ne, hq⟩]
  refine spec_bind (Keys.opened_spec hX hg seed i hi parcel) fun r hr => try_gives hr ?_ residual_eq
  rintro v _ ⟨lv, rfl⟩
  dsimp only
  refine spec_bind (with_spec l i) fun mine em => ?_
  replace em : mine.val = l.val := em.trans (List.filter_eq_self.2 fun s hs => decide_eq_true (hq _ (List.mem_map_of_mem hs)).2)
  step as ⟨k, hk⟩
  refine spec_bind (vec_to v k (by scalar_tac)) fun s hs => ?_
  rw [show k.val = 32 * (g.ρ.held φ i.val).length by scalar_tac] at hs
  have el : mine.deref.val = l.val := (deref_val _).trans em
  refine spec_bind (unchecked_spec hX hg i hi s (by rw [hs, List.length_take]; omega) mine.deref (el ▸ hq)) fun r hr => ?_
  rw [hs, el] at hr
  refine try_gives hr ?_ residual_eq
  rintro y a ⟨rfl, hy⟩
  dsimp only
  rw [Rows.clone_vec _ mine fun _ => rfl, bind_tc_ok]
  have hw := hy mine em
  refine spec_bind (checked_in_spec hw mine.deref (el ▸ hl)) fun b3 e3 => ?_
  replace e3 : b3 = true ↔ ∀ S ∈ l.val.map (setOf ·.val), KeyCheck a.g.ρ (a.rest φ S) := by
    rw [e3, el, List.forall_mem_map]
    exact ⟨fun k s hs => (k.1 s hs).2.1, fun k => ⟨fun s hs => ⟨hw.holding _ (List.mem_map_of_mem hs), k s hs,
      fun _ => List.mem_map_of_mem hs⟩, fun _ => k⟩⟩
  split
  · rename_i c3; rw [need_pos (e3.1 c3)]; exact (spec_ok _).2 ⟨hw, e3.1 c3⟩
  · rename_i c3; rw [need_neg (mt e3.2 c3)]; exact (spec_ok _).2 rfl
end Measured

open Measured in
theorem measuredClaims [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {R : Links} (e₀ : R.group = IsGroup φ)
    (e₁ : R.committed = IsCommitted) (e₂ : R.revealed = IsRevealed) (e₃ : R.flagged = IsFlagged) (e₄ : R.limited = IsLimited φ) :
    MeasuredClaims φ R where
  load _ _ s i record e parcel l h hF hl := e₄ ▸ Measured.load_spec hX i hF h s record e parcel l hl
  signer Λ x a h := by
    rw [e₄] at h
    exact {
      checked := ⟨h.holding, h.checked⟩
      shows := ⟨(spec_ok _).2 (e₀ ▸ h.group), (spec_ok _).2 h.party.1, cached_spec h.toIsListed, Load.sets_spec h.toIsKeyed⟩
      checkedIn := fun l hl => spec_mono (Measured.checked_in_spec h.toIsListed l hl) fun _ hb =>
        hb.trans ⟨And.left, fun k => ⟨k, fun _ => h.checked⟩⟩
      key := Keys.pair_key_spec h.toIsKeyed
      share := Measured.parts_share_spec h.toIsListed
      commit := e₁ ▸ Session.commit_spec hX h.toIsKeyed
      reveal := e₁ ▸ e₂ ▸ Measured.reveal_spec h.toIsListed hX
      flag := e₂ ▸ e₃ ▸ Measured.flag_spec h hX
      respond := e₃ ▸ Session.respond_spec hX h.toIsKeyed }
end Refine.RimeWider
