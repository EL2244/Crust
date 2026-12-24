import Refine.RimeWider.Proof.Load.Checked
import Refine.RimeWider.Proof.Load.Draws
/-! # Load -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index slice_index slice_range vec_range vec_range_mut)
open Finset (Icc)

theorem share_spec [rime_wider.Ext] {φ : Fns} {x : party.Signer} {a : Signer} (h : IsKept φ x a) (s : U64)
    (hq : a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val) :
    party.Signer.share x s ⦃ y => Both φ a.g.ρ a.piece a.noise a.i y (setOf s.val) ⦄ := by
  have hi := h.party
  unfold party.Signer.share
  rw [h.kept, ← hi.1]
  exact share_and_rest_spec h.group.fills h.group.row x.i (hi.1 ▸ hi.2) _ _ _ _ (by simp only [deref_val]; rw [hi.1]; exact h.holds) s
    (by rw [hi.1]; exact hq)
theorem key_spec [rime_wider.Ext] {φ : Fns} {x : party.Signer} {a : Signer} (h : IsKeyed φ x a) (j : U16) (hj : j.val ∈ a.g.ρ.parties) :
    party.Signer.key x j ⦃ k => bytes k.val = a.key j.val ⦄ := by
  have ⟨j1, j2⟩ := mem_parties.1 hj
  have len : x.keys.val.length = a.g.ρ.N := by simpa [Row.parties] using congrArg List.length h.keys
  unfold party.Signer.key
  step as ⟨i, ei⟩
  simp only [lift, bind_tc_ok]
  generalize e1 : core.convert.num.FromUsizeU16.from i = i1
  have e1 : i1.val = j.val - 1 := by rw [← e1, core.convert.num.FromUsizeU16.from_val_eq]; omega
  refine spec_mono (vec_index x.keys i1 (by omega)) fun k ek => ?_
  have e := congrArg (·[i1.val]?) h.keys
  simp only [List.getElem?_map, Row.parties, List.getElem?_range' (show i1.val < a.g.ρ.N by omega),
    List.getElem?_eq_getElem (show i1.val < x.keys.val.length by omega), Option.map_some, Option.some.injEq] at e
  rw [ek, getElem!_pos x.keys.val _ (by omega), e]
  congr 1; omega

namespace Load
theorem groups_of_spec (noises : Slice (U64 × alloc.vec.Vec SignedPoly)) :
    party.groups_of noises ⦃ v => v.val = noises.val.map (·.1) ⦄ := by
  have hn := noises.property
  unfold party.groups_of party.groups_of_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U64) => o.val = (noises.val.take k).map (·.1)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' o hm e l1
    have hm : m.val < noises.val.length := by simpa using hm
    have lo : o.val.length = m.val := by rw [l1, List.length_map, List.length_take]; omega
    simp only [party.groups_of_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index noises m hm) ?_
    rintro ⟨s, y⟩ es
    step as ⟨o1, e1⟩
    exact ⟨_, rfl, by rw [e1, l1, take_succ_get _ hm, List.map_append, ← es]; rfl⟩
  · rintro it it' o e l1
    simp only [party.groups_of_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at l1
theorem noises_groups {φ : Fns} {ρ : Row} {i : ℕ} {v : List (U64 × alloc.vec.Vec SignedPoly)} {ζ : ℕ → Pair} (h : Noises φ ρ i v ζ) :
    nats (v.map (·.1)) = (ρ.own φ i).map (bitset (ρ.groups φ)[·]!) := by
  unfold Noises at h
  generalize ρ.own φ i = l at h
  induction h with
  | nil => rfl
  | cons k _ ih => simp only [nats, List.map_cons] at ih ⊢; rw [ih, k.1]
theorem noises_congr {φ : Fns} {ρ : Row} {i : ℕ} {v : List (U64 × alloc.vec.Vec SignedPoly)} {ζ ζ' : ℕ → Pair} (h : Noises φ ρ i v ζ)
    (e : ∀ n ∈ ρ.own φ i, ζ' n = ζ n) : Noises φ ρ i v ζ' := by
  unfold Noises at h ⊢
  generalize ρ.own φ i = l at h e
  induction h with
  | nil => exact .nil
  | cons k _ ih => exact .cons (by rw [e _ (by simp)]; exact k) (ih fun n hn => e n (by simp [hn]))

section
variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem residuals_of_spec {x : params.Row} {ρ : Row} (hF : Fills φ ρ) (h : IsRow x ρ) (i : U16) (hi : i.val ∈ ρ.parties)
    (held : Slice U64) (pieces : Slice I32) (noises : Slice (U64 × alloc.vec.Vec SignedPoly)) {p ζ : ℕ → Pair}
    (hp : Pieces φ ρ i.val held.val pieces.val p) (hn : Noises φ ρ i.val noises.val ζ) :
    party.residuals_of x held pieces noises ⦃ v => Holds φ ρ i.val held.val pieces.val noises.val v.val p ζ ⦄ := by
  have he := h.estimates
  unfold party.residuals_of
  cases e1 : x.estimates <;> cases e2 : ρ.estimates <;> rw [e1, e2] at he <;> try exact he.elim
  · refine spec_mono (wiped_new_spec _ _) fun v ev => ⟨hp, hn, ?_⟩
    rw [e2, ev]; rfl
  · refine spec_bind (groups_of_spec noises) fun v ev => ?_
    refine spec_bind (hX.weights x ρ i.val _ held _ _ h e2 hi he.1 (by rw [hp.held, List.map_map]; rfl)
      (by rw [deref_val, ev]; exact noises_groups hn)) fun w ew => ?_
    refine spec_mono (residuals_spec hF h i hi held pieces noises e2 hp hn _ (by rw [deref_val]; exact ew)) fun r er => ⟨hp, hn, ?_⟩
    rw [e2]; exact er
variable {x : group.Group} {g : Group} (hg : IsGroup φ x g) (i : U16) (hi : i.val ∈ g.ρ.parties) (seeds : Slice U8)
  (hl : seeds.val.length = 32 * (g.ρ.held φ i.val).length)
include hg hi hl
theorem unchecked_spec :
    let seed := seedAt φ g.ρ i.val (bytes seeds.val)
    let P := every (g.ρ.held φ i.val) fun m => piece φ g.ρ (seed m) g.salt m
    let N := every (g.ρ.own φ i.val) (noise φ g.ρ seed g.salt)
    party.Signer.unchecked x i seeds ⦃ r => (∃ y p ζ, r = .Ok y ∧ P = some p ∧ N = some ζ ∧ IsDrawn φ y ⟨g, i.val, p, ζ, fun j =>
      if j = i.val then φ.H "own-key" [le 2 i.val, bytes seeds.val] 32 else keyOf φ g.ρ seed {i.val, j}⟩) ∨
      r = .Err .Nobody ∧ (P = none ∨ N = none) ⦄ := by
  intro seed P N
  have hF := hg.fills
  have big := usize_big
  have hρ := hg.row.listed
  have most := (held_length (φ := φ) hρ i.val).trans (tame hρ).counts.1
  have n64 := (tame hρ).sizes.2.2.1
  have ⟨i1, i2⟩ := mem_parties.1 hi
  unfold party.Signer.unchecked
  refine spec_bind (one_spec i (by omega)) fun s es => ?_
  refine spec_bind (holding_spec _ s (l := g.ρ.holders φ) (by rw [deref_val]; exact hg.holders)
    fun S hS => (holders_mem hF hρ hS).2.trans (Finset.Icc_subset_Icc_right n64)) fun mine em => ?_
  rw [es] at em
  replace em : nats mine.val = g.ρ.held φ i.val := em
  have lm : mine.val.length = (g.ρ.held φ i.val).length := by rw [← em, nats_length]
  step as ⟨n, en⟩
  rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; scalar_tac)]
  refine spec_bind (held_at_spec _ _ (l := g.ρ.holders φ) (by rw [deref_val]; exact hg.holders)
    fun m hm => by rw [deref_val, em] at hm; exact (mem_holding.1 hm).1) fun held eh => ?_
  rw [deref_val, em] at eh
  refine spec_bind (pieces_of_spec hX hg seeds hl _ (by rw [deref_val]; exact em)) ?_
  rintro ⟨pieces, drawn⟩ ⟨d1, d2⟩
  refine spec_bind (noises_spec hX hg seeds hl i rfl _ (by rw [deref_val]; exact eh)) fun r er => ?_
  split_ifs at er with c
  · obtain ⟨v, rfl, hv⟩ := er
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (keys_of_spec hX hF hρ _ (by rw [deref_val]; exact eh) seeds hl _ i hg.row.sizes.2.2.1 rfl hi) fun keys ek => ?_
    cases drawn
    · exact (spec_ok _).2 (.inr ⟨rfl, .inl (if_neg fun k => by simpa using d1.2 k)⟩)
    · obtain ⟨p1, p2⟩ := d2 rfl
      have hp : Pieces φ g.ρ i.val held.val pieces.val fun m =>
          if m ∈ g.ρ.held φ i.val then (piece φ g.ρ (seed m) g.salt m).getD 0 else 0 :=
        ⟨eh, by rw [List.map_congr_left fun m hm => if_pos hm]; exact p1, fun m hm => by rw [if_pos hm]; exact p2 m hm⟩
      have hn := noises_congr hv (ζ' := fun n => if n ∈ g.ρ.own φ i.val then (noise φ g.ρ seed g.salt n).getD 0 else 0)
        fun n hn => if_pos hn
      refine spec_bind (residuals_of_spec hX hF hg.row i hi _ _ _ (by simp only [deref_val]; exact hp)
        (by simp only [deref_val]; exact hn)) fun res er => ?_
      simp only [deref_val] at er
      exact (spec_ok _).2 (.inl ⟨_, _, _, rfl, if_pos (d1.1 rfl), if_pos c, ⟨⟨hg, ⟨rfl, hi⟩, ek⟩, er, rfl⟩, rfl⟩)
  · subst er
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 (.inr ⟨rfl, .inr (if_neg c)⟩)
end
end Load
open Load in
theorem assemble_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : group.Group} {g : Group} (hg : IsGroup φ x g)
    (i : U16) (hi : i.val ∈ g.ρ.parties) (seeds : Slice U8) (hl : seeds.val.length = 32 * (g.ρ.held φ i.val).length) :
    party.Signer.assemble x i seeds ⦃ (Gives (IsSigner φ) · (assemble φ g i.val (bytes seeds.val))) ⦄ := by
  unfold party.Signer.assemble
  refine spec_bind (unchecked_spec hX hg i hi seeds hl) ?_
  unfold seedAt
  rintro _ (⟨y, p, ζ, rfl, hp, hn, hy⟩ | ⟨rfl, h⟩)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (checked_spec hy.toIsKept) fun b eb => ?_
    simp only [assemble, expanded, hp, hn, must, need, Bind.bind, Except.bind, pure, Except.pure]
    split_ifs with c c' c'
    · exact (spec_ok _).2 ⟨hy, c'⟩
    · exact absurd (eb.1 c) c'
    · exact absurd (eb.2 c') c
    · exact (spec_ok _).2 rfl
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    refine (spec_ok _).2 ?_
    rcases h with h | h
    · simp only [assemble, expanded, h, must, Bind.bind, Except.bind]; rfl
    · simp only [assemble, expanded, h]
      generalize every (g.ρ.held φ i.val) _ = o
      cases o <;> rfl
end Refine.RimeWider
