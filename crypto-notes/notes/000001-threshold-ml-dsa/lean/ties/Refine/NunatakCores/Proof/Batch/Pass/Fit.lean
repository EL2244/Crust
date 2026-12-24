import Refine.NunatakCores.Proof.Batch.Pass
import Refine.NunatakCores.Statement.Party
/-! # What a pass leaves has the lengths and ranges that signing needs -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
variable {sh : key.Share} {b : batch.Batch} {y : State}

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {r : List β} (h : List.Forall₂ R l r) {c : β} (hc : c ∈ r) : ∃ a ∈ l, R a c := by
  induction h with
  | nil => cases hc
  | cons e _ ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, List.mem_cons_self, e⟩
    · obtain ⟨a, h1, h2⟩ := ih hc; exact ⟨a, List.mem_cons_of_mem _ h1, h2⟩
theorem forall₂_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} {l : List α} {r : List β} (h : List.Forall₂ (fun a c => f a = g c) l r) :
    l.map f = r.map g := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [List.map_cons, List.map_cons, e, ih]
theorem news_index (o : items.Order) : ((news o).map (·.1)).Sublist (List.range (origins o).flatten.length) := by
  rw [List.range_eq_range', ← List.zipIdx_map_snd 0 (origins o).flatten, news]
  generalize (origins o).flatten.zipIdx = l
  induction l with
  | nil => exact .slnil
  | cons a l ih =>
    obtain ⟨x | _, i⟩ := a
    · exact ih.cons_cons _
    · exact ih.cons _
theorem Prepares.signs (h : Prepares sh b y) {j : ℕ} (e : y.rank = some j) : Signs sh.group.profile sh.me.val y.order.signers.val := by
  obtain ⟨a1, -, a3, a4⟩ := h.layout.2.accepts.1.2.2.2.1
  refine ⟨a1, Nat.lt_pow_two_of_testBit _ fun i hi => ?_, ?_⟩
  · by_contra c
    have c : y.order.signers.val.testBit i = true := by simpa using c
    have i32 : i < 32 := by
      by_contra g
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le y.order.signers.hBounds (Nat.pow_le_pow_right (by omega) (by simpa using g)))] at c
      cases c
    have := (SeedEngine.Proof.mem_members.1 (a3 (SeedEngine.Proof.mem_members.2 ⟨i32, c⟩))).2
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a4 (Nat.pow_le_pow_right (by omega) hi))] at this
    cases this
  · rw [h.rank.2, rankOf] at e
    by_contra c
    rw [if_neg c] at e; cases e

theorem item_fits (h : Prepares sh b y) {k i a : ℕ} (hk : k < attempts y.order) (hi : i ≤ sh.group.profile.stages.val) {v : Item}
    (e : item sh.group.profile y k i a = .ok v) {m : ℕ} {x : items.Item} (hx : IsItem m x v) :
    FitHeld sh.group.profile sh.me.val x ∧ x.signers = y.order.signers ∧ x.part.val = i := by
  have bl := h.layout.2.row.block_eq
  simp only [item, bind_ok, pure_ok] at e
  obtain ⟨bits, -, rfl⟩ := e
  obtain ⟨-, x1, -, x2, x3, -, x4, x5⟩ := hx
  have lx := x3.length
  by_cases g : 0 < i
  · rw [if_pos g] at x1 x2 x3 x4 lx
    dsimp only at x1 x2 x4 lx
    refine ⟨⟨⟨by omega, ⟨?_, x3.1⟩, by omega⟩, fun a ha => ?_⟩, UScalar.eq_of_val_eq x1, x2⟩
    · rw [if_neg (by omega), lx, chunk_length]
      rw [h.core.2, ← Nat.mul_succ, ← bl.1, ← Nat.mul_assoc, Nat.mul_comm]
      refine Nat.mul_le_mul_right _ ?_
      have := Nat.mul_le_mul_right sh.group.profile.stages.val (show k + 1 ≤ attempts y.order from hk)
      rw [Nat.succ_mul, Nat.mul_comm k] at this; omega
    · have : a.val ∈ nats x.g.val := List.mem_map_of_mem ha
      rw [x4] at this; cases this
  · rw [if_neg g] at x1 x2 x3 x4 x5 lx
    dsimp only at x1 x2 x4 x5 lx
    refine ⟨⟨⟨by omega, ⟨?_, x3.1⟩, fun _ t => ?_⟩, fun a ha => ?_⟩, UScalar.eq_of_val_eq x1, by omega⟩
    · rw [if_pos x2, lx, chunk_length (by rw [h.nonce.2]; omega)]
    · rw [x1] at t
      rw [h.rank.2, rankOf, if_pos t, Option.isSome_some, if_pos rfl] at x5
      rw [← chunk_length (l := y.own) (n := 1280) (k := k) (by rw [h.own.2]; omega), ← x5, nats, List.length_map]
    · have : a.val ∈ nats x.g.val := List.mem_map_of_mem ha
      exact h.g.2.2 _ (chunk_mem (x4 ▸ this))

theorem attempt_fits (h : Prepares sh b y) {j k : ℕ} (hk : k < attempts y.order) {v : Attempt} (e : attempt sh.group.profile y j k = .ok v)
    {x : items.Attempt} (hx : IsAttempt (deg sh.group.profile) x v) : FitAttempt sh.group.profile x := by
  have lays := h.layout.2
  have row := lays.row
  have bl := row.block_eq
  simp only [attempt, bind_ok, pure_ok, need_ok] at e
  obtain ⟨w, ew, -, ⟨-, -, -, -, lm, ld, lj⟩, listed, -, rfl⟩ := e
  obtain ⟨-, x1, x2, ⟨x3, x4⟩, x5, x6, x7, x8⟩ := hx
  dsimp only at x1 x2 x4 x5 x7 x8
  obtain ⟨lw, ew⟩ := mapM_range ew
  have c1 : (chunk y.mask 1280 k).length = 1280 := chunk_length (by omega)
  refine ⟨?_, ⟨x2.length_eq.trans lw, fun z hz => ?_⟩, ⟨?_, x3⟩, ?_, x6.1.1, ?_, fun e => ?_⟩
  · rw [← chunk_length (l := y.difference) (n := 1536) (k := k) (by omega), ← x1, nats, List.length_map]
  · obtain ⟨c, hc, pl⟩ := forall₂_left x2.flip hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have := (byPlaces_ok row (sized_size _ 1) (ew i (lw ▸ hi))).2.1
    rw [getElem!_pos w i hi, show size sh.group.profile 1 = block sh.group.profile by simp [size], bl.1] at this
    rw [pl.1, this]
  · rw [← lays.tags.1, ← List.length_map (f := elF), ← elsF, x4, List.length_map]
  · rw [← lays.tags.1, ← List.length_map (f := elK), ← elsK, x5, List.length_map]
  · rw [← List.length_map (f := (·.val)), x7, List.length_map, c1]
  · have wide : 1 < width sh.group.profile 1 := by
      by_contra c
      rw [releaseBits, if_neg c] at e; cases e
    have ex : sh.group.profile.form = .Exact := by
      cases f : sh.group.profile.form with
      | Exact => rfl
      | Coarse => rw [(row.coarse f).2.2 1] at wide; omega
    rw [if_pos wide] at lj
    refine ⟨fun a ha => ?_, by rw [x8.length, chunk_length (by omega)], x8.1⟩
    obtain ⟨c, hc, ec⟩ := List.mem_map.1 (x7 ▸ List.mem_map_of_mem ha : a.val ∈ (chunk y.mask 1280 k).map fun a : ℕ => Fips204.modpm a q)
    have := h.masks.2.2 ex c (chunk_mem hc)
    rw [← ec]
    simp only [Common.modpm, show ((q : ℕ) : ℤ) = 8380417 from rfl]
    omega

/-- What made gives fits the memory of a party. -/
theorem made_fits (h : Prepares sh b y) {d} {made : List (ℕ × Item)} {ready : List Attempt}
    (e1 : (news y.order).mapM (fun i => (i.1, ·) <$> item sh.group.profile y (i.1 / (1 + sh.group.profile.stages.val))
      (i.1 % (1 + sh.group.profile.stages.val)) i.2) = .ok made)
    (e2 : y.rank.elim (pure []) (fun j => (List.range (attempts y.order)).mapM (attempt sh.group.profile y j)) = .ok ready)
    {z : items.Made} (hz : IsMade (deg sh.group.profile) z (d, made, ready)) : FitMade sh.group.profile sh.me.val y.order z := by
  have lays := h.layout.2
  have bl := lays.row.block_eq
  have fl := lays.from_length
  have g1 := (origins_get lays).1
  have m1 := mapM_forall₂ e1
  have sub := news_index y.order
  have idx : z.items.val.map (·.1.val) = (news y.order).map (·.1) :=
    (forall₂_map_eq (hz.2.1.imp fun _ _ e => e.1)).trans (forall₂_map_eq (m1.imp fun _ _ e => by
      obtain ⟨v, -, rfl⟩ := map_ok.1 e; rfl)).symm
  refine ⟨fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨c, hc, e, hi⟩ := forall₂_left hz.2.1.flip hx
    obtain ⟨i, hi', ei⟩ := forall₂_left m1 hc
    obtain ⟨v, ev, rfl⟩ := map_ok.1 ei
    have lt := List.mem_range.1 (sub.subset (List.mem_map_of_mem hi'))
    rw [e]
    exact item_fits h (by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega) (Nat.le_of_lt_succ (Nat.add_comm 1 _ ▸ Nat.mod_lt _ (by omega))) ev hi
  · refine List.Nodup.of_map (·.val) ?_
    rw [List.map_map]
    exact idx ▸ List.nodup_range.sublist sub
  · have := sub.length_le
    rw [← idx, List.length_map, List.length_range, g1] at this
    exact this.trans (Nat.mul_le_mul fl.2.2.1 (show _ ≤ 7 by omega))
  · have ln : (named y.order).length = attempts y.order := List.length_map _
    cases er : y.rank with
    | none =>
      rw [er] at e2; cases e2
      rw [List.forall₂_nil_right_iff.1 hz.2.2]; simp
    | some j =>
      rw [er] at e2
      have m2 := mapM_forall₂ e2
      refine ⟨by rw [ln, hz.2.2.length_eq, ← m2.length_eq, List.length_range], fun a ha => ⟨?_, h.signs er⟩⟩
      obtain ⟨c, hc, hi⟩ := forall₂_left hz.2.2.flip ha
      obtain ⟨k, hk, ek⟩ := forall₂_left m2 hc
      exact attempt_fits h (List.mem_range.1 hk) ek hi

end Refine.NunatakCores.Prep
