import Refine.Serac.Proof.Joined.Plans
import Refine.Serac.Proof.Joined.KeygenCalls
import Refine.Serac.Proof.Profile.Facts
import Refine.Serac.Proof.Blank
import Refine.NunatakCores.Proof.Layout.Batch
/-! # The program of key generation returns, and what its plan holds -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine.program (Plan Wire Public)
open Refine.SeedEngine.Batch (Ring node IsWire RunOk FlowOk StandsBy)
open Refine.NunatakCores (Serves Given Disclosed)
open serac.keygen (program.Layout compare.Tree)
open Refine.Serac.Keygen (runs widths)

section
variable (P : Plan)
/-- The wire stands after round t, and outlasts the check. -/
def Stays (w : Wire) (ring : Ring) (k t : ℕ) : Prop := IsWire P w.val ring k ∧ StandsBy P w.val t ∧ w.val < P.own_wires.val
/-- It is a source, or the wire of a kept place. -/
def Drew (w : Wire) (ring : Ring) (k : ℕ) : Prop := Stays P w ring k 0 ∧ ∃ G a, (node P w.val).op = .Drawn G a
def Got (w : Wire) (ring : Ring) (k t : ℕ) : Prop := Stays P w ring k t ∧ (node P w.val).op = .Shown
/-- The reply of an open place of round t or an earlier one. -/
def Said (u : Public) (ring : Ring) (k t : ℕ) : Prop := Disclosed P u ring k ∧ (Batch.shown P u.val).ready.val ≤ t
/-- A given wire that opens in the next round. -/
def Shows (ring : Ring) (t k : ℕ) (x : Wire × Public) : Prop := Given P x.1 ring k t 0 ∧ Said P x.2 ring k (t + 1)
def Cubed (ring : Ring) (k : ℕ) (x : Wire × Wire × Public) : Prop := Drew P x.1 ring k ∧ Got P x.2.1 ring k 1 ∧ Said P x.2.2 ring k 2
/-- The levels of a tree on count numbers of this many bits. -/
def Climbs (t : compare.Tree) (count bits first : ℕ) : Prop := t.from.val = first ∧ List.Forall₂ (fun (a : ℕ × ℕ) (x : Array Wire 3#usize × Wire) =>
  (∀ w ∈ x.1.val, Given P w .P (2 * count * (a.1 / 2)) (first + a.2) 0) ∧ Got P x.2 .P (2 * count * (a.1 / 2)) (first + a.2 + 1))
  (widths bits).zipIdx t.levels.val
end
/-- The layout L names these wires and public vectors of the plan P. -/
structure KeyLays (p : profile.Profile) (L : program.Layout) (P : Plan) : Prop where
  row : Row p ∧ Serves P.terms p.cores
  parties : P.parties.preparers.val = everyone p ∧ P.parties.outsiders = 0#u32
  trits : List.Forall₂ (Cubed P .P) (runs p 2568) L.trits_p.val ∧ List.Forall₂ (Cubed P .Residue) (runs p 3080) L.trits_q.val
  bits : Drew P L.bits.1 .P 196 ∧ Said P L.bits.2 .P 196 1
  tags : L.tags.val.length = tagged p ∧ ∀ v (h : v < L.tags.val.length), let x := L.tags.val[v]
    Drew P x.1 .F 256 ∧ Drew P x.2 .K 24 ∧ (node P x.1.val).known.val = 2 ^ v ∧ (node P x.2.val).known.val = 2 ^ v
  mask : Stays P L.mask.1 .P 1280 0 ∧ (node P L.mask.1.val).op ≠ .Given ∧ Stays P L.mask.2.1 .Residue 1280 0 ∧
    L.mask.2.2.val.length = slots p ∧ ∀ w ∈ L.mask.2.2.val, Drew P w (.Z 17#usize) 1280
  moves : List.Forall₂ (Shows P .P 2) (runs p 1280) L.moves.val
  zeros : Given P L.zeros.val[0]! .P 128 0 0 ∧ Given P L.zeros.val[1]! .P 1 0 0
  key : Given P L.s1 .P 1280 2 0 ∧ Got P L.gamma .P 128 3 ∧ Given P L.squares.1 .P 256 3 0 ∧ Got P L.squares.2 .P 1 4
  trees : Climbs P L.trees.val[0]! 12 9 1 ∧ Climbs P L.trees.val[1]! 4 49 7
  tests : Shows P .P 5 12 L.under ∧ Shows P .P 6 2 L.sums ∧ (∀ w ∈ L.inside.val, Given P w .P 1 13 0) ∧ Said P L.passes .P 1 14
  rho : Said P L.rho .Bit 256 15
  sigmas : (∀ w ∈ L.factor, Given P w .F 256 2 0) ∧ L.sigmas.val.length = tagged p ∧ ∀ w ∈ L.sigmas.val, Got P w .F 256 15
  t : List.Forall₂ (Shows P .Residue 15) (runs p 1536) L.t.val

/-! ## The script -/
namespace Key
open Refine.NunatakCores.Proof hiding widths
open Refine.SeedEngine.Batch.Build (word vec Extends Keeps)
open seed_engine.program (Program Form Family)
open Refine.Serac.Keygen (Calls product)
abbrev State := Program × ℕ
def Within [Kd] (p : profile.Profile) (c : State) (n : ℕ) : Prop := Sized c.1 n ∧ Serves c.1.plan.terms p.cores
def Past (c c' : State) : Prop := Extends c.1 c'.1
theorem counted [Kd] {p} : Counted (Within p) Past := ⟨fun _ => .refl _, Extends.trans, fun ⟨⟨⟨k, a, b⟩, d⟩, e⟩ h => ⟨⟨⟨k, a.trans h, b⟩, d⟩, e⟩⟩
def Drawn (c : State) (w : Wire) (ring : Ring) (k : ℕ) : Prop := Ready c.1 w ring k 0 ∧ ∃ G a, (node c.1.plan w.val).op = .Drawn G a
def Gift (c : State) (w : Wire) (ring : Ring) (k t : ℕ) : Prop := Ready c.1 w ring k t ∧ Given c.1.plan w ring k t 0
def Kept (c : State) (w : Wire) (ring : Ring) (k t : ℕ) : Prop := Ready c.1 w ring k t ∧ (node c.1.plan w.val).op = .Shown
variable {c c' : State} {w a b : Wire} {u : Public} {ring : Ring} {k t n : ℕ} {P : Plan}
theorem Past.trans {a b c} (x : Past a b) (y : Past b c) : Past a c := Extends.trans x y
theorem Past.grows (e : Past c c') : Grows c.1.plan c'.1.plan := grows_of_extends e
theorem Ready.later (h : Ready c.1 w ring k t) (e : Past c c') : Ready c'.1 w ring k t :=
  have x := Batch.Build.Extends.node e h.2.1.1
  ⟨h.1.later e, e.grows.isWire h.2.1, e.grows.ready h.2.1.1 ▸ h.2.2.1, fun r => ⟨x.2.2.2.2.2.1.trans (h.2.2.2 r).1, x.2.2.2.2.2.2.1.trans (h.2.2.2 r).2⟩⟩
theorem Ready.mono {x t'} (h : Ready x w ring k t) (l : t ≤ t') : Ready x w ring k t' := ⟨h.1, h.2.1, h.2.2.1.trans l, h.2.2.2⟩
theorem Drawn.later (h : Drawn c w ring k) (e : Past c c') : Drawn c' w ring k := ⟨h.1.later e, e.grows.op h.1.2.1.1 ▸ h.2⟩
theorem Gift.later (h : Gift c w ring k t) (e : Past c c') : Gift c' w ring k t := ⟨h.1.later e, e.grows.given h.2⟩
theorem Gift.ready (h : Gift c w ring k t) : Ready c.1 w ring k t := h.1
theorem Kept.later (h : Kept c w ring k t) (e : Past c c') : Kept c' w ring k t := ⟨h.1.later e, e.grows.op h.1.2.1.1 ▸ h.2⟩
theorem said_grows {P' : Plan} (h : Said P u ring k t) (g : Grows P P') : Said P' u ring k t := ⟨g.opened h.1, (g.shown _ h.1.choose_spec.1.1.1).2 ▸ h.2⟩
theorem Ready.stays (h : Ready c.1 w ring k t) (e : Keeps c.1 P) (F : FlowOk P := by assumption) : Stays P w ring k t :=
  have s := h.1.stands e F
  ⟨(grows_of_keeps e).isWire h.2.1, ⟨s.1, (grows_of_keeps e).ready h.2.1.1 ▸ h.2.2.1, s.2.2⟩, e.fixed.2.2 ▸ h.2.1.1⟩
theorem Drawn.drew (h : Drawn c w ring k) (e : Keeps c.1 P) (F : FlowOk P := by assumption) : Drew P w ring k :=
  ⟨h.1.stays e F, (grows_of_keeps e).op h.1.2.1.1 ▸ h.2⟩
theorem Kept.got (h : Kept c w ring k t) (e : Keeps c.1 P) (F : FlowOk P := by assumption) : Got P w ring k t :=
  ⟨h.1.stays e F, (grows_of_keeps e).op h.1.2.1.1 ▸ h.2⟩
theorem Gift.given (h : Gift c w ring k t) (e : Keeps c.1 P) : Given P w ring k t 0 := (grows_of_keeps e).given h.2
theorem formed_product {x e} (ha : Ready x a ring k t) (hb : Ready x b ring k t) (he : ∀ y ∈ e, Ready x y ring k t) (hk : 0 < k ∧ k ≤ 4096)
    (hr : Rings ring := by first | assumption | simp [Rings]) (ht : t ≤ 16 := by omega) : Formed x (product a b e) ring k t := by
  have v : (vec [(a, b)]).val = [(a, b)] := vec_val (by simp)
  have fw : Batch.formWires (product a b e) = [a.val, b.val] ++ e.toList.map (·.val) := by simp [Batch.formWires, product, v]
  refine ⟨⟨by simp [fw], by simp [product, v], hr, hk.1, hk.2, ht⟩, fun w hw => ?_, nofun⟩
  simp [fw] at hw
  rcases hw with rfl | rfl | ⟨y, hy, rfl⟩
  exacts [⟨_, rfl, ha⟩, ⟨_, rfl, hb⟩, ⟨_, rfl, he y hy⟩]
theorem formed_linear {x s} (ha : Ready x a ring k t) (hk : 0 < k ∧ k ≤ 4096)
    (hs : ∀ y ∈ s, ring = .P ∧ k ≤ 256 ∧ ∃ m ≤ 16, Ready x y.1 .P (256 * m) t ∧ Ready x y.2 .P (256 * m) t)
    (hr : Rings ring := by first | assumption | simp [Rings]) (ht : t ≤ 16 := by omega) : Formed x ⟨vec [], some a, s⟩ ring k t :=
  have fw : Batch.formWires ⟨vec [], some a, s⟩ = [a.val] := by simp [Batch.formWires]
  ⟨⟨by simp [fw], by simp, hr, hk.1, hk.2, ht⟩, fun _ hw => ⟨a, List.mem_singleton.1 (fw ▸ hw), ha⟩, hs⟩
theorem call_ok {α : Type} (g : Program → Result (α × Program)) (c : State) {Q : α → Program → Prop} {R : α → State → Prop}
    (h : g c.1 ⦃ a x => Q a x ⦄) (k : ∀ a x, Q a x → R a (x, c.2) := by exact fun _ _ q => q) : Keygen.call g c ⦃ a d => R a d ⦄ :=
  spec_bind h fun ⟨_, _⟩ q => .ret (k _ _ q)
theorem panel_ok {p} (hp : Row p) (hs : Serves c.1.plan.terms p.cores) (f) : Keygen.panel p f c ⦃ U d => Seats c.1 f U ∧ d = (c.1, c.2 + 1) ⦄ := by
  have z := hp.sizes
  refine .ret ⟨?_, rfl⟩
  unfold Seats
  rw [show c.1.plan.terms.f.val = Serac.f p from congrArg (·.val) hs.2.1, show c.1.plan.terms.n.val = N p from congrArg (·.val) hs.1]
  generalize e : (if f.products.val = [] ∧ f.star = none then 1 else 2) * Serac.f p = m
  have hm : m + 1 ≤ N p := by split at e <;> omega
  have inj : Set.InjOn (fun i => (c.2 + i) % N p) (Finset.range (m + 1) : Set ℕ) := fun i hi j hj q => by
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ q) (by omega) (by omega)
  rw [← Finset.sum_image (f := (2 ^ ·)) inj]
  have lt : ∀ j ∈ (Finset.range (m + 1)).image fun i => (c.2 + i) % N p, j < N p := fun j hj => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj; exact Nat.mod_lt _ (by omega)
  have small := Nat.lt_pow_two_of_testBit (n := N p) _ fun j hj => Bool.eq_false_iff.2 fun q => (lt j ((testBit_sum _ j).1 q)).not_ge hj
  rw [Batch.Build.set_val (small.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))]
  refine ⟨?_, small⟩
  rw [show members _ = _ from Finset.ext fun j => SeedEngine.Proof.mem_members.trans ⟨fun q => (testBit_sum _ j).1 q.2, fun q => ⟨by have := lt j q; omega, (testBit_sum _ j).2 q⟩⟩,
    Finset.card_image_of_injOn inj, Finset.card_range]
  omega
theorem runs_le {p : profile.Profile} (hp : Row p) {count : ℕ} (h : 25 ≤ count) : ∀ k ∈ runs p count, 0 < k ∧ k ≤ count := fun k hk => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
  have z := hp.sizes
  have : i * count / N p + 1 ≤ (i + 1) * count / N p := by
    rw [← Nat.add_div_right _ (by omega)]; exact Nat.div_le_div_right (by rw [Nat.add_mul]; omega)
  exact ⟨by omega, (Nat.sub_le ..).trans (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (List.mem_range.1 hi)))⟩
theorem forall₂_then {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop} (g : ∀ a b c, R a b → S b c → T a c) {l m o}
    (x : List.Forall₂ R l m) (y : List.Forall₂ S m o) : List.Forall₂ T l o := by
  induction x generalizing o with
  | nil => cases y; exact .nil
  | cons r _ ih => cases y with | cons s y => exact .cons (g _ _ _ r s) (ih y)
theorem forall₂_from {α β : Type} {R : α → β → Prop} {l m} (x : List.Forall₂ R l m) : ∀ b ∈ m, ∃ a ∈ l, R a b := by
  induction x with
  | nil => simp
  | cons r _ ih => simpa using ⟨.inl r, fun b hb => .inr (by simpa using ih b hb)⟩

variable [Kd] (W : Words64) {p : profile.Profile} (hp : Row p) (h : Within p c n)
include W h
theorem source_ok (hn : n + unit < 2 ^ 31) {y} (hr : Rings ring) (hk : 0 < k ∧ k ≤ 4096)
    (hy : y = .All ∨ ∃ v < N p, v < 32 ∧ y = .Known (word v) 0#u32) : Keygen.source y ring k c ⦃ w d => Within p d (n + unit) ∧ Past c d ∧
      Drawn d w ring k ∧ (node d.1.plan w.val).known.val = NunatakCores.knowers d.1.plan y ⦄ :=
  call_ok (Program.source · y ring (word k)) c (source_call W h.1 hn hr hk (by rwa [h.2.1])) fun _ _ ⟨a, e, l, s, G, i, o, _⟩ =>
    ⟨⟨a, e.fixed.1 ▸ h.2⟩, e, ⟨l, G, i, o⟩, s.2.2⟩
theorem given_ok (hn : n + unit < 2 ^ 31) (hr : Rings ring) (hk : 0 < k ∧ k ≤ 4096) (ht : t ≤ 16) :
    Keygen.given ring k t c ⦃ w d => Within p d (n + unit) ∧ Past c d ∧ Gift d w ring k t ⦄ :=
  call_ok (Program.given · ring (word k) (word t) 0#u32) c (given_call W h.1 hn hr hk ht) fun _ _ q => ⟨⟨q.1, q.2.1.fixed.1 ▸ h.2⟩, q.2⟩
include hp
theorem keep_ok (hn : n + unit < 2 ^ 31) {f after} (hf : Formed c.1 f ring k t) (ha : after ≤ 16) :
    Keygen.keep p f after c ⦃ w d => Within p d (n + unit) ∧ Past c d ∧ Kept d w ring k (max t after + 1) ⦄ :=
  then_spec (panel_ok hp h.2 f) fun U _ e => e.2 ▸ call_ok (Program.keep · f U (word after)) (c.1, c.2 + 1) (keep_call W h.1 hn hf e.1 ha)
    fun _ _ q => ⟨⟨q.1, q.2.1.fixed.1 ▸ h.2⟩, q.2⟩
theorem open_ok (hn : n + unit < 2 ^ 31) {f after} (hf : Formed c.1 f ring k t) (ha : after ≤ 16) : Keygen.open p f after c ⦃ u d =>
    Within p d (n + unit) ∧ Past c d ∧ Said d.1.plan u ring k (max t after + 1) ∧ d.1.plan.lines.val ≠ [] ⦄ :=
  then_spec (panel_ok hp h.2 f) fun U _ e => e.2 ▸ call_ok (Program.open · f U (word after)) (c.1, c.2 + 1) (open_call W h.1 hn hf e.1 ha)
    fun _ _ q => ⟨⟨q.1, q.2.1.fixed.1 ▸ h.2⟩, q.2⟩
theorem shows_ok (hn : n + 2 * unit < 2 ^ 31) (hr : Rings ring) (hk : 0 < k ∧ k ≤ 4096) (ht : t ≤ 16) :
    Keygen.shows p ring k t c ⦃ x d => Within p d (n + 2 * unit) ∧ Past c d ∧ Shows d.1.plan ring t k x ⦄ :=
  then_spec (given_ok W h (by omega) hr hk ht) fun _ _ ⟨a, e, g⟩ => then_spec (open_ok W hp a (by omega) (formed_linear g.ready hk (by simp)) (by omega))
    fun _ _ ⟨a', e', s, _⟩ => .ret ⟨counted.mono a' (by omega), e.trans e', (g.later e').2, by simpa using s⟩
theorem tree_ok {count bits first : ℕ} (hn : n + 32 * unit < 2 ^ 31) (hc : 0 < count ∧ count ≤ 12 ∧ bits ≤ 49 ∧ first ≤ 7) :
    Keygen.tree p count bits first c ⦃ x d => Within p d (n + 32 * unit) ∧ Past c d ∧ x.from.val = first ∧
      List.Forall₂ (fun (a : ℕ × ℕ) (x : Array Wire 3#usize × Wire) => (∀ w ∈ x.1.val, Gift d w .P (2 * count * (a.1 / 2)) (first + a.2)) ∧
        Kept d x.2 .P (2 * count * (a.1 / 2)) (first + a.2 + 1)) (widths bits).zipIdx x.levels.val ⦄ := by
  have l : (widths bits).zipIdx.length ≤ 8 := by simpa [widths] using List.length_filter_le _ ((List.range 8).map _)
  have : (widths bits).zipIdx.length * (4 * unit) ≤ 8 * (4 * unit) := Nat.mul_le_mul_right _ l
  refine then_spec (counted.mapM _ _ (fun (a : ℕ × ℕ) (x : Array Wire 3#usize × Wire) d => (∀ w ∈ x.1.val, Gift d w .P (2 * count * (a.1 / 2)) (first + a.2)) ∧
    Kept d x.2 .P (2 * count * (a.1 / 2)) (first + a.2 + 1)) (4 * unit) h (by omega)
    (fun _ _ _ _ e a => ⟨fun w m => (a.1 w m).later e, a.2.later e⟩) fun a ha d m _ s b => ?_) fun levels d ⟨s, e, r⟩ => ?_
  · obtain ⟨hi, ea⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 ha)
    obtain ⟨i, -, ei⟩ := List.mem_map.1 (List.mem_of_mem_filter (ea ▸ List.getElem_mem hi : a.1 ∈ widths bits))
    have : a.1 ≤ 49 := ei ▸ Nat.div_le_of_le_mul (by have := Nat.one_le_two_pow (n := i); nlinarith [Nat.sub_le (bits + 2 ^ i) 1, Nat.sub_add_cancel (show 1 ≤ bits + 2 ^ i by omega)])
    have : 1 < a.1 := by simpa using (List.mem_filter.1 (ea ▸ List.getElem_mem hi : a.1 ∈ widths bits)).2
    have hk : 0 < 2 * count * (a.1 / 2) ∧ 2 * count * (a.1 / 2) ≤ 4096 := ⟨Nat.mul_pos (by omega) (by omega),
      (Nat.mul_le_mul (show 2 * count ≤ 24 by omega) (show a.1 / 2 ≤ 25 by omega)).trans (by norm_num)⟩
    have ht : first + a.2 ≤ 16 := by simp at l; omega
    have rp : Rings .P := by simp [Rings]
    refine then_spec (given_ok W s (by omega) rp hk ht) fun x1 _ ⟨s1, e1, g1⟩ => then_spec (given_ok W s1 (by omega) rp hk ht) fun x2 _ ⟨s2, e2, g2⟩ =>
      then_spec (given_ok W s2 (by omega) rp hk ht) fun x3 _ ⟨s3, e3, g3⟩ => then_spec (keep_ok W hp s3 (by omega)
        (formed_product (g1.later (e2.trans e3)).ready (g2.later e3).ready (by rintro _ ⟨⟩; exact g3.ready) hk) (by omega)) fun y _ ⟨s4, e4, g4⟩ =>
      .ret ⟨counted.mono s4 (by omega), e1.trans (e2.trans (e3.trans e4)), ?_, by simpa using g4⟩
    simpa [Array.make] using ⟨g1.later (e2.trans (e3.trans e4)), g2.later (e3.trans e4), g3.later e4⟩
  · exact .ret ⟨counted.mono s (by omega), e, Batch.Build.word_val (by omega), by rwa [vec_val (by rw [← r.length_eq]; omega)]⟩
theorem runs_ok {count : ℕ} (hn : n + 50 * unit < 2 ^ 31) (hr : Rings ring) (hk : 25 ≤ count ∧ count ≤ 4096) (ht : t ≤ 16) :
    (runs p count).mapM (Keygen.shows p ring · t) c ⦃ l d => Within p d (n + 50 * unit) ∧ Past c d ∧
      List.Forall₂ (Shows d.1.plan ring t) (runs p count) l ⦄ := by
  have : (runs p count).length * (2 * unit) ≤ 25 * (2 * unit) := Nat.mul_le_mul_right _ (by simpa [runs] using hp.sizes.2.2.2.2.2.2.1)
  exact weaken (counted.mapM _ _ (fun k x d => Shows d.1.plan ring t k x) (2 * unit) h (by omega)
    (fun _ _ _ _ e a => ⟨e.grows.given a.1, said_grows a.2 e.grows⟩) fun k m d _ _ s b => shows_ok W hp s b hr ((runs_le hp hk.1 k m).imp_right (·.trans hk.2)) ht)
    fun _ _ a => ⟨counted.mono a.1 (by omega), a.2⟩
theorem trits_ok {count : ℕ} (hn : n + 75 * unit < 2 ^ 31) (hr : Rings ring) (hk : 25 ≤ count + 8 ∧ count + 8 ≤ 4096) :
    Keygen.trits p ring count c ⦃ l d => Within p d (n + 75 * unit) ∧ Past c d ∧ List.Forall₂
      (fun k (x : Wire × Wire × Public) => Drawn d x.1 ring k ∧ Kept d x.2.1 ring k 1 ∧ Said d.1.plan x.2.2 ring k 2) (runs p (count + 8)) l ⦄ := by
  have l : (runs p (count + 8)).length ≤ 25 := by simpa [runs] using hp.sizes.2.2.2.2.2.2.1
  have : (runs p (count + 8)).length * (2 * unit) ≤ 25 * (2 * unit) := Nat.mul_le_mul_right _ l
  refine then_spec (counted.mapM _ _ (fun k (x : Wire × Wire) d => (0 < k ∧ k ≤ 4096) ∧ Drawn d x.1 ring k ∧ Kept d x.2 ring k 1) (2 * unit) h (by omega)
    (fun _ _ _ _ e a => ⟨a.1, a.2.1.later e, a.2.2.later e⟩) fun k m d _ _ s b => ?_) fun kept c1 ⟨s1, e1, r1⟩ => ?_
  · have hk := (runs_le hp hk.1 k m).imp_right (·.trans hk.2)
    exact then_spec (source_ok W s (by omega) hr hk (.inl rfl)) fun a _ ⟨s1, e1, g1, _⟩ =>
      then_spec (keep_ok W hp s1 (by omega) (formed_product g1.1 g1.1 (by simp) hk) (by omega)) fun _ _ ⟨s2, e2, g2⟩ =>
        .ret ⟨counted.mono s2 (by omega), e1.trans e2, hk, g1.later e2, g2⟩
  have : kept.length * unit ≤ 25 * unit := Nat.mul_le_mul_right _ (r1.length_eq ▸ l)
  refine weaken (counted.mapM _ _ (fun (x : Wire × Wire) (y : Wire × Wire × Public) d => y.1 = x.1 ∧ y.2.1 = x.2 ∧
      ∀ k, IsWire c1.1.plan x.1.val ring k → Said d.1.plan y.2.2 ring k 2) (unit) s1 (by omega)
    (fun _ _ _ _ e a => ⟨a.1, a.2.1, fun k i => said_grows (a.2.2 k i) e.grows⟩) fun x m d _ e s b => ?_) fun out c2 ⟨s2, e2, r2⟩ =>
      ⟨counted.mono s2 (by omega), e1.trans e2, forall₂_then (fun k x y a b => ?_) r1 r2⟩
  · obtain ⟨k, -, hk, g1, g2⟩ := forall₂_from r1 x m
    exact then_spec (open_ok W hp s b (formed_product ((g1.later e).1.mono (by omega)) (g2.later e).1 (by simp) hk) (by omega)) fun _ _ ⟨s1, e1, u, _⟩ =>
      .ret ⟨s1, e1, rfl, rfl, fun k' i => (i.2.2.symm.trans g1.1.2.1.2.2) ▸ u⟩
  · rw [b.1, b.2.1]
    exact ⟨a.2.1.later e2, a.2.2.later e2, b.2.2 k a.2.1.1.2.1⟩
omit h in
theorem calls_ok (h : Within p c 1) (hs : c.1.plan.terms.slots.val = slots p) : Keygen.calls p c ⦃ L d => Past c d ∧ (∃ n, Within p d n) ∧ d.1.plan.lines.val ≠ [] ∧
    ∀ P, Keeps d.1 P → FlowOk P → Row p ∧ Serves P.terms p.cores → P.parties.preparers.val = everyone p ∧ P.parties.outsiders = 0#u32 → KeyLays p L P ⦄ := by
  have un := unit_eq
  have z := hp.sizes
  have tg : tagged p ≤ N p := by unfold tagged; split <;> omega
  have rp : Rings .P := by simp [Rings]
  have rq : Rings .Residue := by simp [Rings]
  have rf : Rings .F := by simp [Rings]
  unfold Keygen.calls
  refine then_spec (trits_ok W hp h (by omega) rp (by omega)) fun tp c1 ⟨s1, e1, r1⟩ => ?_
  refine then_spec (trits_ok W hp s1 (by omega) rq (by omega)) fun tq c2 ⟨s2, e2, r2⟩ => ?_
  refine then_spec (source_ok W s2 (by omega) rp (by omega) (.inl rfl)) fun a c3 ⟨s3, e3, r3, _⟩ => ?_
  refine then_spec (open_ok W hp s3 (by omega) (formed_product r3.1 r3.1 (by simp) (by omega)) (by omega)) fun sq c4 ⟨s4, e4, r4, q4⟩ => ?_
  refine then_spec (counted.mapM' _ _ (fun v (x : Wire × Wire) d => (Drawn d x.1 .F 256 ∧ (node d.1.plan x.1.val).known.val = 2 ^ v) ∧
      Drawn d x.2 .K 24 ∧ (node d.1.plan x.2.val).known.val = 2 ^ v) (2 * unit) 25 (50 * unit) s4 (by simp; omega) (by omega) (by omega)
    (fun _ _ _ _ e a => ⟨⟨a.1.1.later e, (e.grows.node _ a.1.1.1.2.1.1).2.2.2.2.1 ▸ a.1.2⟩, a.2.1.later e, (e.grows.node _ a.2.1.1.2.1.1).2.2.2.2.1 ▸ a.2.2⟩)
    fun v hv d m _ s b => ?_) fun tags c5 ⟨s5, e5, l5, r5, q5⟩ => ?_
  · have hv' : v < N p := (List.mem_range.1 hv).trans_le tg
    have hv : v < 32 := by omega
    have kn : ∀ P, NunatakCores.knowers P (.Known (word v) 0#u32) = 2 ^ v := fun _ => by rw [NunatakCores.knowers, Batch.Build.word_val (by omega)]
    exact then_spec (source_ok W s (by omega) rf (by omega) (.inr ⟨v, hv', hv, rfl⟩)) fun x _ ⟨s1, e1, g1, k1⟩ =>
      then_spec (source_ok W s1 (by omega) (by simp [Rings]) (by omega) (.inr ⟨v, hv', hv, rfl⟩)) fun y _ ⟨s2, e2, g2, k2⟩ =>
        .ret ⟨counted.mono s2 (by omega), e1.trans e2, ⟨g1.later e2, (e2.grows.node _ g1.1.2.1.1).2.2.2.2.1 ▸ k1.trans (kn _)⟩, g2, k2.trans (kn _)⟩
  simp only [List.length_range] at l5
  refine then_spec (call_ok (Program.source_small · 1280#usize) c5 (R := fun r d => Within p d (204 * unit) ∧ Past c5 d ∧
    (Ready d.1 r.1 .P 1280 0 ∧ (node d.1.plan r.1.val).op ≠ .Given) ∧ Ready d.1 r.2.1 .Residue 1280 0 ∧
      r.2.2.val.length = c5.1.plan.terms.slots.val ∧ ∀ w ∈ r.2.2.val, Drawn d w (.Z 17#usize) 1280) (small_call W s5.1 (by omega))
    fun _ _ ⟨q, e, ⟨a, _, _, o⟩, b, d⟩ => ⟨counted.mono ⟨q, e.fixed.1 ▸ s5.2⟩ (by omega), e, ⟨a, by simp [o]⟩, b.1, d⟩)
    fun r c6 ⟨s6, e6, m1, m2, m3, m4⟩ => ?_
  refine then_spec (runs_ok W hp s6 (by omega) rp (by omega) (by omega)) fun moves c7 ⟨s7, e7, r7⟩ => ?_
  refine then_spec (given_ok W s7 (by omega) rp (by omega) (by omega)) fun z0 c8 ⟨s8, e8, r8⟩ => ?_
  refine then_spec (given_ok W s8 (by omega) rp (by omega) (by omega)) fun z1 c9 ⟨s9, e9, r9⟩ => ?_
  refine then_spec (given_ok W s9 (by omega) rp (by omega) (by omega)) fun k1 c10 ⟨s10, e10, r10⟩ => ?_
  refine then_spec (given_ok W s10 (by omega) rp (by omega) (by omega)) fun rest c11 ⟨s11, e11, r11⟩ => ?_
  refine then_spec (keep_ok W hp s11 (by omega) (formed_linear (t := 2) ((r8.later (e9.trans (e10.trans e11))).ready.mono (by omega)) (by omega)
    (by rintro _ ⟨⟩; exact ⟨rfl, by omega, 5, by omega, (r10.later e11).ready, (r10.later e11).ready⟩)) (by omega)) fun gm c12 ⟨s12, e12, r12⟩ => ?_
  refine then_spec (keep_ok W hp s12 (by omega) (formed_linear (t := 3) ((r9.later (e10.trans (e11.trans e12))).ready.mono (by omega)) (by omega)
    (by rintro _ ⟨⟩; exact ⟨rfl, by omega, 1, by omega, (r11.later e12).ready, (r11.later e12).ready⟩)) (by omega)) fun y2 c13 ⟨s13, e13, r13⟩ => ?_
  refine then_spec (tree_ok W hp s13 (by omega) (by omega)) fun t0 c14 ⟨s14, e14, f14, r14⟩ => ?_
  refine then_spec (shows_ok W hp s14 (by omega) rp (by omega) (by omega)) fun under c15 ⟨s15, e15, r15⟩ => ?_
  refine then_spec (shows_ok W hp s15 (by omega) rp (by omega) (by omega)) fun sums c16 ⟨s16, e16, r16⟩ => ?_
  refine then_spec (tree_ok W hp s16 (by omega) (by omega)) fun t1 c17 ⟨s17, e17, f17, r17⟩ => ?_
  refine then_spec (given_ok W s17 (by omega) rp (by omega) (by omega)) fun b0 c18 ⟨s18, e18, r18⟩ => ?_
  refine then_spec (given_ok W s18 (by omega) rp (by omega) (by omega)) fun b1 c19 ⟨s19, e19, r19⟩ => ?_
  refine then_spec (open_ok W hp s19 (by omega) (formed_product (r18.later e19).ready r19.ready (by simp) (by omega)) (by omega))
    fun passes c20 ⟨s20, e20, r20, _⟩ => ?_
  refine then_spec (source_ok W s20 (by omega) (by simp [Rings]) (by omega) (.inl rfl)) fun rs c21 ⟨s21, e21, r21, _⟩ => ?_
  refine then_spec (open_ok W hp s21 (by omega) (formed_linear r21.1 (by omega) (by simp)) (by omega)) fun rho c22 ⟨s22, e22, r22, _⟩ => ?_
  have e522 := e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans (e17.trans
    (e18.trans (e19.trans (e20.trans (e21.trans e22)))))))))))))))
  refine then_spec (P := fun (x : Option Wire) d => Within p d (334 * unit) ∧ Past c22 d ∧ (x = none ↔ tags = []) ∧ ∀ w ∈ x, Gift d w .F 256 2) ?_
    fun factor c23 ⟨s23, e23, n23, r23⟩ => ?_
  · split
    · exact .ret ⟨counted.mono s22 (by omega), Extends.refl _, by simpa, by simp⟩
    · exact map_spec (given_ok W s22 (by omega) rf (by omega) (by omega)) fun w d u =>
        ⟨counted.mono u.1 (by omega), u.2.1, by simpa, by rintro _ ⟨⟩; exact u.2.2⟩
  refine then_spec (P := fun (x : List (List Wire)) d => Within p d (359 * unit) ∧ Past c23 d ∧ x.flatten.length = tags.length ∧
    ∀ w ∈ x.flatten, Kept d w .F 256 15) ?_ fun sg c24 ⟨s24, e24, l24, r24⟩ => ?_
  · cases factor with
    | none => exact .ret ⟨counted.mono s23 (by omega), Extends.refl _, by simp [n23.1 rfl], by simp⟩
    | some x =>
      simp only [Option.toList_some, List.mapM_cons, List.mapM_nil, pure_bind]
      refine then_spec (counted.mapM' _ _ (fun _ w d => Kept d w .F 256 15) unit 25 (25 * unit) s23 (by omega) (by omega) (by omega)
        (fun _ _ _ _ e a => a.later e) fun v hv d m e s b => ?_) fun out d ⟨s, e, l, _, r⟩ =>
          .ret ⟨counted.mono s (by omega), e, by simpa using l, by simpa using fun w hw => (r w hw).choose_spec.2⟩
      obtain ⟨_, -, g, -⟩ := q5 v hv
      exact keep_ok W hp s b (formed_product (t := 2) ((g.1.later (e522.trans (e23.trans e))).1.mono (by omega)) ((r23 x rfl).later e).ready (by simp) (by omega))
        (by omega)
  refine then_spec (runs_ok W hp s24 (by omega) rq (by omega) (by omega)) fun tt c25 ⟨s25, e25, r25⟩ => ?_
  have g24 := e25
  have g23 := e24.trans g24
  have g22 := e23.trans g23
  have g20 := e21.trans (e22.trans g22)
  have g19 := e20.trans g20
  have g18 := e19.trans g19
  have g17 := e18.trans g18
  have g16 := e17.trans g17
  have g15 := e16.trans g16
  have g14 := e15.trans g15
  have g13 := e14.trans g14
  have g12 := e13.trans g13
  have g11 := e12.trans g12
  have g10 := e11.trans g11
  have g9 := e10.trans g10
  have g8 := e9.trans g9
  have g7 := e8.trans g8
  have g6 := e7.trans g7
  have g5 := e6.trans g6
  have g4 := e5.trans g5
  have g3 := e4.trans g4
  have g2 := e3.trans g3
  have g1 := e2.trans g2
  have short : ∀ {β : Type} {R : ℕ → β → Prop} {k l}, List.Forall₂ R (runs p k) l → (vec l).val = l :=
    fun r => vec_val (by rw [← r.length_eq]; simp only [runs, List.length_map, List.length_range]; omega)
  refine .ret ⟨e1.trans g1, ⟨_, s25⟩, fun e => q4 (List.prefix_nil.1 (e ▸ g4.lists.2.2.1)), fun P k F row parties => ?_⟩
  have said : ∀ {d u ring n t}, Said d.1.plan u ring n t → Past d c25 → Said P u ring n t :=
    fun a e => said_grows (said_grows a e.grows) (grows_of_keeps k)
  have shows : ∀ {d x ring n t}, Shows d.1.plan ring t n x → Past d c25 → Shows P ring t n x :=
    fun a e => ⟨(grows_of_keeps k).given (e.grows.given a.1), said a.2 e⟩
  have v5 := vec_val (l := tags) (by omega)
  have v24 := vec_val (l := sg.flatten) (by omega)
  refine ⟨row, parties, ⟨?_, ?_⟩, ⟨(r3.later g3).drew k, said r4 g4⟩, ⟨by rw [v5, l5], fun v hv => ?_⟩,
    ⟨(m1.1.later g6).stays k, ?_, (m2.later g6).stays k, ?_, fun w hw => ((m4 w hw).later g6).drew k⟩, ?_,
    ⟨(r8.later g8).given k, (r9.later g9).given k⟩, ⟨(r10.later g10).given k, (r12.later g12).got k, (r11.later g11).given k, (r13.later g13).got k⟩,
    ⟨⟨f14, r14.imp fun _ _ a => ⟨fun w m => ((a.1 w m).later g14).given k, (a.2.later g14).got k⟩⟩,
      f17, r17.imp fun _ _ a => ⟨fun w m => ((a.1 w m).later g17).given k, (a.2.later g17).got k⟩⟩,
    ⟨shows r15 g15, shows r16 g16, ?_, said r20 g20⟩, said r22 g22,
    ⟨fun w hw => ((r23 w hw).later g23).given k, by rw [v24, l24, l5], fun w hw => ((r24 w (v24 ▸ hw)).later g24).got k⟩, ?_⟩
  · rw [short r1]; exact r1.imp fun _ _ a => ⟨(a.1.later g1).drew k, (a.2.1.later g1).got k, said a.2.2 g1⟩
  · rw [short r2]; exact r2.imp fun _ _ a => ⟨(a.1.later g2).drew k, (a.2.1.later g2).got k, said a.2.2 g2⟩
  · have hv' : v < tags.length := by simpa [v5] using hv
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := r5 v (by simpa [l5] using hv') hv'
    have kn : ∀ {w : Wire} {ring n}, Drawn c5 w ring n → (node P w.val).known = (node c5.1.plan w.val).known := fun a =>
      ((grows_of_keeps k).node _ (a.later g5).1.2.1.1).2.2.2.2.1.trans (g5.grows.node _ a.1.2.1.1).2.2.2.2.1
    simp only [v5, List.getElem_range] at a2 a4 ⊢
    exact ⟨(a1.later g5).drew k, (a3.later g5).drew k, kn a1 ▸ a2, kn a3 ▸ a4⟩
  · rw [(grows_of_keeps k).op (m1.1.later g6).2.1.1, g6.grows.op m1.1.2.1.1]; exact m1.2
  · rw [m3, (e1.trans (e2.trans (e3.trans (e4.trans e5)))).grows.terms, hs]
  · rw [short r7]; exact r7.imp fun _ _ a => shows a g7
  · simpa [Array.make] using ⟨(r18.later g18).given k, (r19.later g19).given k⟩
  · rw [short r25]; exact r25.imp fun _ _ a => shows a (Extends.refl _)
end Key

open Refine.NunatakCores.Proof Batch.Build in
theorem keygen_passes (W : Words64) {p : profile.Profile} {t} (ht : Valid t) (hp : Row p) (hv : Serves t p.cores) :
    ∃ a, Keygen.program p t = .ok (.Ok a) ∧ a.2.terms = t ∧ RunOk a.2 ∧ FlowOk a.2 ∧ KeyLays p a.1 a.2 ∧ Guarded p (everyone p) a.2 := by
  have z := hp.sizes
  have tn : t.n.val = N p := congrArg (·.val) hv.1
  have tf : t.f.val = f p := congrArg (·.val) hv.2.1
  have ts : t.slots.val = slots p := congrArg (·.val) hv.2.2
  have big : ∀ m ≤ 25, (NunatakCores.word32 (2 ^ m - 1)).val = 2 ^ m - 1 := fun m h => set_val (by
    have : 2 ^ m ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) h
    omega)
  have cd : ∀ m ≤ 25, card (NunatakCores.word32 (2 ^ m - 1)) = m := fun m h => by
    rw [card, big m h, show members (2 ^ m - 1) = Finset.range m from Finset.ext fun j => by simp [SeedEngine.Proof.mem_members]; omega, Finset.card_range]
  obtain ⟨m, m1, m2, em⟩ : ∃ m, f p < m ∧ m ≤ N p ∧ (if p.sealed then NunatakCores.word32 (everyone p) else NunatakCores.word32 (2 ^ (f p + 1) - 1)) =
      NunatakCores.word32 (2 ^ m - 1) := by
    split
    exacts [⟨N p, by omega, le_rfl, rfl⟩, ⟨f p + 1, by omega, by omega, rfl⟩]
  set A := NunatakCores.word32 (everyone p) with hA
  have ok : (new t (crew p A (NunatakCores.word32 (2 ^ (f p + 1) - 1)) A)).refused = false := by
    have := (by decide : ∀ l ∈ allRows, l[3]! = 1 ∨ 3 * l[2]! < l[1]!) _ hp.mem
    simp only [new, Bool.not_eq_false', decide_eq_true_iff, em]
    simp only [hA, everyone, Within, cd _ z.2.2.2.2.2.2.1, cd m (by omega), big _ z.2.2.2.2.2.2.1,
      big m (by omega), tn, tf, ts, Nat.and_two_pow_sub_one_eq_mod]
    have p1 := Nat.two_pow_pos (N p)
    have p2 : 2 ^ m ≤ 2 ^ N p := Nat.pow_le_pow_right (by norm_num) m2
    have p3 := Nat.two_pow_pos m
    refine ⟨by simp, by simp, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), by omega, by omega, this, ?_⟩
    by_cases o : slots p = 1 <;> simp [o]
  have vA : A.val = everyone p := big (N p) (by omega)
  letI : Key.Kd := ⟨Batch.Build.kindOf (begun p.sealed t (crew p A (NunatakCores.word32 (2 ^ (f p + 1) - 1)) A) A).plan⟩
  obtain ⟨⟨L, c⟩, e1, e, ⟨_, ⟨⟨n, -, b⟩, fine⟩, -⟩, lined, l⟩ := spec_imp_exists (Key.calls_ok W hp (c := (_, 0))
    ⟨⟨⟨1, le_rfl, begun_built ht (one_slot hv.2.2 ..)⟩, begun_ok ok fun _ => ⟨Nat.and_self _, by rw [hA, everyone, cd _ z.2.2.2.2.2.2.1]; omega⟩,
    ⟨rfl, rfl⟩, vA.trans (congrArg (2 ^ · - 1) tn.symm), by simp [begun, new], by simp [begun, new], by simp [begun, new], rfl⟩, hv⟩ ts)
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (Key.finish_call ⟨⟨n, le_rfl, b⟩, fine⟩ lined)
  obtain ⟨f1, f2⟩ := closes_holds W _ n b
  obtain ⟨r1, r2, -, k, -⟩ := f2 P hP
  have et : P.terms = t := k.fixed.1.trans e.fixed.1
  have q := k.fixed.2.1.trans e.fixed.2
  refine ⟨(L, P), ?_, et, r1, r2, l P k r2 ⟨hp, et ▸ hv⟩ ⟨by rw [q]; exact vA, congrArg (·.outsiders) q⟩,
    vA ▸ begun_kept fine.kind k r1.plain⟩
  simp only [Keygen.program, if_pos (And.intro hp hv), blank_eq W p ht, bind_tc_ok]
  refine (congrArg (· >>= _) e1).trans ?_
  rw [bind_tc_ok]
  show (c.1.finish >>= _) = _
  rw [f1, hP, bind_tc_ok]; rfl
theorem keygen_plan (W : Words64) (p : profile.Profile) {t} (ht : Valid t) : Keygen.program p t ⦃ r => match r with
    | .Ok a => a.2.terms = t ∧ RunOk a.2 ∧ FlowOk a.2 ∧ KeyLays p a.1 a.2 ∧ Guarded p (everyone p) a.2
    | .Err e => e = .Order ⦄ := by
  by_cases h : Row p ∧ Serves t p.cores
  · obtain ⟨a, e, u⟩ := keygen_passes W ht h.1 h.2
    exact NunatakCores.Proof.spec_of_eq e u
  · rw [Keygen.program, if_neg h]; exact .ret rfl

end Refine.Serac.Proof.Joined
