import Refine.LargeEngine.Proof.Supply.Pairs
import Refine.LargeEngine.Proof.Supply.Spans
import Refine.LargeEngine.Proof.Wedged
import Refine.LargeEngine.Proof.Trios
/-! Deal on keys of three, and by code. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls
variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {p : Pool} [L : HeldLaws H p.ρ] (hp : p.Ok)
theorem push_few {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < 3) : v.push x ⦃ r => r.val = v.val ++ [x] ⦄ :=
  alloc.vec.Vec.push_spec v x (by have := @usize_big; scalar_tac)
include hp
theorem clear_spec {y : Planes Self (UScalar ty)} {c : Grid} (hy : Holds p.ρ y c) (e : c.planes = p.t.n.val * coords p.ρ) (me w : Usize)
    (hme : me.val < p.t.n.val) (hw : w.val = coords p.ρ) : supply.on_groups_loop0 H ⟨0#usize, w⟩ me w y ⦃ r => Holds p.ρ r (c.without p.ρ me.val) ⦄ := by
  have := L.toLaws
  have := Calls.wide
  have := hy.caps.1
  unfold supply.on_groups_loop0
  refine index_loop _ (fun k (s : Planes _ _) => Holds p.ρ s (swapped (coords p.ρ) c me.val k fun _ _ => 0)) _ _ _ _ (by simp)
    (holds_eq hy rfl rfl fun _ _ _ _ => by simp [swapped]) ?_ ?_
  · rintro k it it' v hk nx a
    rw [hw] at hk
    have lt : me.val * coords p.ρ + k.val < c.planes := e ▸ index_lt hme hk
    have : me.val * w.val < 2 ^ 16 := by rw [hw]; omega
    simp only [supply.on_groups_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    rw [hw] at hi
    step as ⟨j, hj⟩
    refine spec_bind (Planes.plane_mut_spec _ _ _ a j (by simp only [swapped]; omega)) fun ⟨s, back⟩ ⟨hs, hb⟩ =>
      spec_bind L.zero fun z hz => spec_bind (clear_plane _ s hz hs.length) fun s' hs' =>
      (spec_ok _).2 ⟨_, rfl, holds_eq (hb _ _ hs') rfl rfl fun a _ l _ => ?_⟩
    rw [hj, hi]; exact swapped_succ hk c (fun _ _ => 0) a l
  · rintro it it' v nx a
    simp only [supply.on_groups_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, holds_eq a rfl rfl fun a _ l _ => ?_⟩
    simp only [swapped, Grid.without, hw, Nat.mod_lt a (coords_pos p.ρ), and_true]
    split <;> rfl
theorem groups_deal (code : Code) (hc : CodeOk p.t.slots.val code) (hρ : ringOf code = p.ρ) (sound : Sound p.t) (count first me : Usize)
    (ec : count.val = p.count) (ef : first.val = p.first) (hme : me.val < p.t.n.val) {st : supply.Streams} {s : Taps} (hs : IsStreams st s)
    (fit : s.Fit p.t) (ne : p.ρ ≠ .Huge) (serves : Serves p.t (kindOf code) p.words) (trio : s.trio.length = (groupsOf p.t.n.val me.val).length)
    {d : supply.Dealt Self (UScalar ty)} (hd : IsDealt d p (coords p.ρ) (p.empty (coords p.ρ))) {out : text.Text} {l : Bits} (ho : Wrote out l)
    (hl : l.length < 2 ^ 59) (without : U64) {y} (hy : p.onGroups me.val code s = some y) :
    supply.on_groups H (p.t, me) st (code, count, first) (kindOf code, d) out without ⦃ r st' out' =>
      AreData r.val y.1 ∧ Wrote out' (l ++ y.2.1) ∧ IsStreams st' y.2.2 ⦄ := by
  have := L.toLaws
  have W : Fact Words64 := ⟨L.words64⟩
  have := Calls.wide
  have use := hρ ▸ kind_in_use hc
  have small := words_lt hp
  have := hp.2.2.1
  have t := sizes hp.1
  simp only [Pool.onGroups, Option.bind_eq_bind, Option.bind_eq_some_iff] at hy
  obtain ⟨x, hx, hy⟩ := hy
  have sh := wedge_shape hp trio hx
  have aims := sound.2 _ _ _ ne use serves.1 hme
  have wedged := fun o k h h' => wedged_holds H.BaseInst p.ρ ne p.t (kindOf code) me o k hp.1 use hme h h'
  unfold supply.on_groups
  simp only [L.ring, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  step as ⟨w, hw⟩
  refine spec_bind ((wedged out l ho (by omega)).1 p st.groups.slice s.trio d _ x rfl rfl hp serves hs.2.2 trio hd hx)
    fun ⟨slots, s1, wire, o⟩ ⟨h1, h2, h3, h4⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  step as ⟨n, hn⟩
  have : p.t.slots.val * lanes p.ρ ≤ 256 * 4 := Nat.mul_le_mul (by omega) (by cases p.ρ <;> simp [lanes])
  refine spec_bind (words_spec _ hp h1.sizes.1) fun k hk => spec_bind (Planes.new_spec _ n k (by omega) (by omega)) fun z hz =>
    spec_bind (mix_spec _ hp h1 without) fun m hm => spec_bind (held H hm) fun e he => ?_
  rw [hn, hk] at hz
  refine spec_bind (push_few _ e (by simp)) fun all hall => ?_
  have hall : all.val = [e] := by simpa using hall
  have hs1 : IsStreams { st with groups := ⟨s1⟩ } { s with trio := x.2.2.2 } := ⟨hs.1, hs.2.1, h4⟩
  have lo : (l ++ x.2.2.1).length < 2 ^ 59 + 2 ^ 57 := by have := sh.2.1; rw [List.length_append]; omega
  have list := fun u g (hu : Holds p.ρ u g) (e : g.planes = _) (e' : g.count = p.words) =>
    (wedged o _ h3 lo).2 u g serves.1 aims hu e (by omega)
  have cases : (p.Deals me.val ∧ ∃ u g, slots = some u ∧ x.2.1 = some g ∧ Holds p.ρ u g ∧ g.planes = slotsOf p.t (kindOf code) * coords p.ρ ∧
      g.count = p.words) ∨ (¬ p.Deals me.val ∧ slots = none ∧ x.2.1 = none) := by
    have := sh.2.2.2
    split at this
    · obtain ⟨g, e, h⟩ := this
      rw [e] at h2
      cases slots
      · cases h2
      · exact .inl ⟨‹_›, _, g, rfl, e, h2, h⟩
    · rw [this] at h2
      cases slots
      · exact .inr ⟨‹_›, rfl, this⟩
      · cases h2
  rcases code with ⟨ρ, a⟩ | ρ | ⟨ρ, b⟩ | ρ <;> simp only [Option.pure_def, Option.some.injEq, Option.bind_eq_some_iff] at hy <;> dsimp only
  · subst hy
    rcases cases with ⟨-, u, g, rfl, e, hu, e₁, e₂⟩ | ⟨-, rfl, e⟩ <;> simp only [e, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
    · obtain ⟨⟨_, o'⟩, e', -, h⟩ := spec_imp_exists ((list u g hu e₁ e₂).1 (by simp [kindOf]))
      simp only [e', bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨by simpa [hall, AreData] using he, by simpa using h, hs1⟩
    · simp only [bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨by simpa [hall, AreData] using he, by simpa using h3, hs1⟩
  · obtain ⟨c, hc', rfl⟩ := hy
    have r := read_shape (s := { s with trio := x.2.2.2 }) fit hc'
    refine spec_bind (read_spec _ hp count first me ec ef hme hs1 fit hc') fun ⟨⟨a', d'⟩, st2⟩ ⟨ha', hd', hs2⟩ => ?_
    rcases cases with ⟨deals, u, g, rfl, e, hu, e₁, e₂⟩ | ⟨deals, rfl, e⟩ <;>
      simp only [e, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Std.uncurry_apply_pair, deals, if_true, if_false]
    · have lt : me.val * coords p.ρ + coords p.ρ ≤ c.1.planes := r.1 ▸ succ_mul_le hme
      have := ha'.caps.1
      have : me.val * w.val < 2 ^ 16 := by rw [hw]; omega
      step as ⟨i, hi⟩
      rw [hw] at hi
      refine spec_bind (Planes.rows_spec _ _ _ ha' i w (by omega)) fun own hown => spec_bind (clear_spec H hp ha' r.1 me w hme hw) fun c1 h5 =>
        covered_spec H hp ne h5 r.1 _ _ fun v hv => ?_
      rw [hi, hw] at hown
      have ms := aimed_shape (κ := .Gate) (me := me.val) hp e₂ (some (p.covered me.val c.1, c.1.rows (me.val * coords p.ρ) (coords p.ρ)))
      have pl : (aimMap p.t p.ρ .Gate me.val).cols = coords p.ρ := gate_length ..
      refine spec_bind ((list u g hu e₁ e₂).2 v own _ _ rfl hv hown rfl rfl (r.2.1.trans e₂.symm) (r.2.1.trans e₂.symm)) fun ⟨q, o'⟩ ⟨h6, h7⟩ =>
        spec_bind (columns_loop H hp _ me w q h6 hd' hme hw.le (by rw [hw, ← pl]; exact ms.1.ge) (fun _ => deals) ms.2.1 fun _ _ => rfl) fun d2 hd2 => ?_
      rw [hw] at hd2
      conv at hd2 => enter [4, 4, 3]; rw [← pl, ← ms.1]
      refine spec_bind (mix_spec _ hp (add_rows .. ▸ hd2) without) fun m' hm' => spec_bind (held H hm') fun e' he' => ?_
      exact spec_bind (push_few _ _ (by simp [hall])) fun all' hall' => (spec_ok _).2 ⟨by simpa [hall', hall, AreData] using ⟨he, he'⟩, by simpa using h7, hs2⟩
    · refine spec_bind (mix_spec _ hp hd' without) fun m' hm' => spec_bind (held H hm') fun e' he' => ?_
      exact spec_bind (push_few _ _ (by simp [hall])) fun all' hall' => (spec_ok _).2 ⟨by simpa [hall', hall, AreData] using ⟨he, he'⟩, by simpa using h3, hs2⟩
  · rcases serves.1 with ⟨_, h, -⟩ | h <;> cases h
  · obtain ⟨z', hz', rfl⟩ := hy
    have nq : p.ρ ≠ .Q := by rw [← hρ]; rcases hc with rfl | rfl <;> simp [ringOf]
    simp only [Pool.zeroCover, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hz'
    obtain ⟨x', hx', rfl⟩ := hz'
    generalize hA : (x.2.1.map fun slots => aimed p.t p.ρ (kindOf (.Lift ρ)) me.val slots none).getD (.zero (p.t.slots.val * lanes p.ρ) p.words, []) = A
    refine spec_bind (Pₘ := fun (v, o', u) => v = ⟨s1⟩ ∧ Wrote o' (l ++ x.2.2.1 ++ A.2) ∧ Holds p.ρ u A.1 ∧ A.1.planes = p.t.slots.val * lanes p.ρ ∧
      A.1.count = p.words ∧ A.2.length ≤ 1664 * p.count + 2 ^ 21) ?_ fun ⟨v, o', u⟩ ⟨e, h5, h6, h7, h8, h9⟩ => ?_
    · subst hA
      rcases cases with ⟨-, u, g, rfl, e, hu, e₁, e₂⟩ | ⟨-, rfl, e⟩ <;> simp only [e, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
      · have ms := aimed_shape (κ := .Wire .Lanes) (me := me.val) hp e₂ none
        exact spec_bind ((list u g hu e₁ e₂).1 (by simp [kindOf])) fun ⟨_, o'⟩ ⟨h, h'⟩ =>
          (spec_ok _).2 ⟨rfl, h', h, ms.1.trans (lanes_length ..), ms.2⟩
      · exact (spec_ok _).2 ⟨rfl, by simpa using h3, hz, rfl, rfl, by simp⟩
    subst e
    have : Laws base.Bit.Insts.Large_engineBaseBaseU64 ({ p with ρ := .Bit } : Pool).ρ := lawsBit
    refine spec_bind (read_spec (p := { p with ρ := .Bit }) _ (bits_ok hp) count first me ec ef hme hs1 fit hx') fun ⟨⟨a', d'⟩, st2⟩ ⟨ha', hd', hs2⟩ =>
      spec_bind (parity_spec _ u _ h6) fun q hq => spec_bind (zeroCover_spec hp nq sound.1 count first me ec ef hme (s := { s with trio := x.2.2.2 }) fit hx' ha' hd' hq
        h7 h8 h5 (by rw [List.length_append]; omega) without) fun ⟨⟨c, _⟩, o2⟩ ⟨h10, h11⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    exact spec_bind (push_few _ _ (by simp [hall])) fun all' hall' => (spec_ok _).2 ⟨by simpa [hall', hall, AreData] using ⟨he, h10⟩, by simpa using h11, hs2⟩
theorem deal_on_spec (code : Code) (hc : CodeOk p.t.slots.val code) (hρ : ringOf code = p.ρ) (sound : Sound p.t) (count first me : Usize)
    (ec : count.val = p.count) (ef : first.val = p.first) (hme : me.val < p.t.n.val) {st : supply.Streams} {s : Taps} (hs : IsStreams st s)
    (fit : s.Fit p.t) (trio : s.trio = [] ∨ s.trio.length = (groupsOf p.t.n.val me.val).length) {out : text.Text} {l : Bits} (ho : Wrote out l)
    (hl : l.length < 2 ^ 59) (without : U64) {y} (hy : deal p.t me.val code p.count p.first s = some y) :
    supply.deal_on H p.t me st (code, count, first) out without ⦃ r st' out' => AreData r.val y.1 ∧ Wrote out' (l ++ y.2.1) ∧ IsStreams st' y.2.2 ⦄ := by
  have := L.toLaws
  have W : Fact Words64 := ⟨L.words64⟩
  have t := sizes hp.1
  have small := words_lt hp
  simp only [deal, hρ] at hy
  have pairs := fun h => pairs_spec H hp code hc hρ sound.1 count first me ec ef hme hs fit ho hl without (y := y) h
  obtain ⟨v, e, hv⟩ := spec_imp_exists (parts_spec code)
  obtain ⟨x, e', hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v 0#usize (by cases code <;> simp [hv, partsOf]))
  have k : x = (ringOf code, some (kindOf code)) := by cases code <;> simp [hx, hv, partsOf, ringOf, kindOf]
  unfold supply.deal_on
  simp only [L.ring, bind_tc_ok, e, alloc.vec.Vec.index_slice_index, e', k, lift, Std.uncurry_apply_pair]
  step as ⟨w, hw⟩
  refine spec_bind (new_spec _ hp count first w ec ef (by rw [hw]; exact Nat.le_mul_of_pos_left _ (by omega))) fun d hd => ?_
  rw [hw] at hd
  step as ⟨b, hb⟩
  have em : b = true ↔ s.trio = [] := by
    rw [hb, ← List.length_eq_zero_iff, ← hs.2.2.length_eq]; simp
  split
  · exact pairs (by rwa [if_neg fun h => h.1 (em.1 ‹_›)] at hy)
  · step as ⟨b1, h1⟩
    split
    · refine spec_bind (words_spec _ hp hd.sizes.1) fun n hn => spec_bind ((trios_holds W.out p.t hp.1).1 (kindOf code) n (by omega)) fun b2 h2 => ?_
      rw [hn] at h2
      have ne : s.trio ≠ [] := mt em.2 ‹_›
      split
      · exact groups_deal H hp code hc hρ sound count first me ec ef hme hs fit (h1.1 ‹_›) (h2.1 ‹_›) (trio.resolve_left ne) hd ho hl without
          (by rwa [if_pos ⟨ne, h1.1 ‹_›, h2.1 ‹_›⟩] at hy)
      · exact pairs (by rwa [if_neg fun h => ‹¬ _› (h2.2 h.2.2)] at hy)
    · exact pairs (by rwa [if_neg fun h => ‹¬ _› (h1.2 h.2.1)] at hy)

end Refine.LargeEngine.Proof.Supply
