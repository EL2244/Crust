import Refine.Serac.Proof.Joined.Wide
import Refine.Serac.Proof.Joined.KitScripts
import Refine.Serac.Proof.Profile.Facts
/-! # The program for kits returns, and what its plan holds -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Form)
open Refine.SeedEngine.Batch (Ring node step IsWire IsShown RunOk FlowOk)
open Refine.SeedEngine.Batch.Build (word vec word_val Keeps)
open Refine.NunatakCores (Build Build.call Build.act Build.times Build.source Build.given Build.open latest word32 Source Given Wired Disclosed Output Serves)
open Refine.NunatakCores.Proof
open nunatak_cores.circuit (Builder)
attribute [local instance] anyRing

/-- A wire that stands from the start. -/
def Early (c : Builder) (w : Wire) (ring : Ring) (k : ℕ) : Prop := Alive c w ∧ Wired c.P w ring k 0 0
/-- A source modulo 2^b with the reply to its square. -/
def Squared (c : Builder) (k : ℕ) (y : Wire × Public) : Prop :=
  ∃ b, Early c y.1 (.Z b) k ∧ Disclosed c.P y.2 (.Z b) k ∧ (Batch.shown c.P y.2.val).ready.val = 1
def Revealed (c : Builder) (k : ℕ) (u : Public) : Prop := IsShown c.P u.val .Bit k ∧ (Batch.shown c.P u.val).given = true ∧ (Batch.shown c.P u.val).ready.val = 2
/-- The wires of a slot with k kits. -/
structure KitSlot (k : ℕ) (l : kits.Slot) (c : Builder) : Prop where
  mask : Early c l.mask.1 .P k ∧ Early c l.mask.2 (.Z 41#usize) k
  lifted : ∀ y ∈ l.lifted.val, Squared c k y
  covered : Given c.P l.covered.1 (.Z 41#usize) k 1 0
  opened : Disclosed c.P l.covered.2.1 (.Z 41#usize) k ∧ (Batch.shown c.P l.covered.2.1.val).ready.val ≤ 2
  bits : ∀ u ∈ l.covered.2.2.val, Revealed c k u
  products : ∀ w ∈ l.products.val.tail, Alive c w ∧ Output c.P w k
def KitPair (n : ℕ) (x : Wire × Wire) (c : Builder) : Prop := Early c x.1 .P (6 * n) ∧ Early c x.2 .K n
structure KitsBuilt (p : profile.Profile) (S A : U32) (count : Usize) (L : kits.Layout) (c : Builder) : Prop where
  sets : L.sets = (S, A) ∧ L.count = count
  slots : List.Forall₂ (fun s l => KitSlot (inSlot p count.val s) l c) (filled p count.val) L.slots.val
  first : List.Forall₂ (KitPair · · c) (if p.kind = .First then [1, count.val, count.val * T p] else []) L.first.val

section
variable {c c' : Builder} (e : Any c c') {k : ℕ}
include e
theorem Early.later {w ring} (h : Early c w ring k) : Early c' w ring k := ⟨e.live h.1, e.grows.wired h.2⟩
theorem Squared.later {y} (h : Squared c k y) : Squared c' k y :=
  let ⟨b, h1, h2, h3⟩ := h; ⟨b, h1.later e, e.grows.opened h2, shown_grows e.grows h2.choose_spec.1.1 ▸ h3⟩
theorem Revealed.later {u} (h : Revealed c k u) : Revealed c' k u := ⟨e.grows.isShown h.1, shown_grows e.grows h.1 ▸ h.2⟩
theorem KitSlot.later {l} (h : KitSlot k l c) : KitSlot k l c' :=
  ⟨⟨h.mask.1.later e, h.mask.2.later e⟩, fun y hy => (h.lifted y hy).later e, e.grows.given h.covered,
    ⟨e.grows.opened h.opened.1, shown_grows e.grows h.opened.1.choose_spec.1.1 ▸ h.opened.2⟩, fun u hu => (h.bits u hu).later e,
    fun w hw => ⟨e.live (h.products w hw).1, e.grows.output (h.products w hw).2⟩⟩
end
theorem digits_usable : ∀ k ∈ [320, 384, 480], (∀ g < 10, Usable (digitCells k g) 4 47) ∧ ∃ i < 47, MoulinCores.Circuits.bitAt (topCell k) i = 1 := by
  decide +kernel
theorem w41 : word 41 = 41#usize := (Batch.Build.word_eq (x := 41#usize) rfl).symm
theorem w2 : word 2 = 2#usize := (Batch.Build.word_eq (x := 2#usize) rfl).symm

variable (W : Words64) {M n lanes : ℕ} {c : Builder}
include W
section
variable (h : St M c n) (hl : lanes ≤ M) (hM : 1024 ≤ M)
include h hl hM
theorem fair_total (hn : n + 1700 * M < 2 ^ 31) : Build.times 557 (Build.source .All .Bit lanes) c ⦃ out c' => St M c' (n + 1700 * M) ∧ Any c c' ∧
    out.length = 557 ∧ ∀ w ∈ out, Bits lanes c' w ⦄ := by
  refine spec_mono ((countedJ M fun _ => True).mapM (List.range 557) _ (fun _ w d => Bits lanes d w) (3 * M) h (by rw [List.length_range]; omega)
    (fun _ _ _ _ e a => e.bits a) fun _ _ d m _ s hm => spec_mono (source_ok W s (f := .All) (by omega) (.inl rfl) trivial) fun ⟨w, d'⟩ ⟨a, b, l, o⟩ =>
      ⟨a.mono (by omega), b.any, Source.bits l o⟩) fun ⟨out, d⟩ ⟨s, x, g⟩ => ⟨s.mono (by rw [List.length_range]; omega), x, ?_, forall₂_out g fun _ _ a => a⟩
  rw [← g.length_eq, List.length_range]
theorem lifted_total {A : ℕ} (hn : n + 800 * M < 2 ^ 31) : (List.range 41).mapM (m := Build) (fun i => do
      let x ← square A (41 - i) lanes
      pure (x, ← Build.call (Program.low · x.1))) c ⦃ out c' => St M c' (n + 800 * M) ∧ Any c c' ∧ out.length = 41 ∧
    ∀ y ∈ out, Squared c' lanes y.1 ∧ Bits lanes c' y.2 ⦄ := by
  refine spec_mono ((countedJ M fun _ => True).mapM (List.range 41) _ (fun _ (y : (Wire × Public) × Wire) d => Squared d lanes y.1 ∧ Bits lanes d y.2)
    (18 * M) h (by rw [List.length_range]; omega) (fun _ _ _ _ e a => ⟨a.1.later e, e.bits a.2⟩) fun i hi d m _ s hm => ?_) fun ⟨out, d⟩ ⟨s, x, g⟩ =>
    ⟨s.mono (by rw [List.length_range]; omega), x, by rw [← g.length_eq, List.length_range], forall₂_out g fun _ _ a => a⟩
  have := List.mem_range.1 hi
  refine seq (square_total W s (b := 41 - i) (by omega) (by omega) (by omega)) fun y d1 ⟨t1, u1, v1, v2, v3, v4⟩ => ?_
  refine seq (low_ok W t1 (by omega) v1 v2) fun w d2 ⟨t2, u2, v5⟩ => .ret ⟨t2.mono (by omega), u1.trans u2, ?_, v5⟩
  exact Squared.later u2 ⟨_, ⟨v1, v2.1⟩, v3, v4⟩
theorem shown_total (hn : n + 100 * M < 2 ^ 31) : Build.times 41 (Build.call (Program.given_public · (word lanes) 2#usize)) c ⦃ out c' =>
    St M c' (n + 100 * M) ∧ Any c c' ∧ out.length = 41 ∧ ∀ u ∈ out, Revealed c' lanes u ⦄ := by
  refine spec_mono ((countedJ M fun _ => True).mapM (List.range 41) _ (fun _ u d => Revealed d lanes u) (2 * M) h (by rw [List.length_range]; omega)
    (fun _ _ _ _ e a => a.later e) fun _ _ d m _ s hm => spec_mono (w2 ▸ given_public_ok W s (k := lanes) (t := 2) (by omega)) fun ⟨u, d'⟩ ⟨a, b, o⟩ =>
      ⟨a.mono (by omega), b.any, o⟩) fun ⟨out, d⟩ ⟨s, x, g⟩ => ⟨s.mono (by rw [List.length_range]; omega), x, ?_, forall₂_out g fun _ _ a => a⟩
  rw [← g.length_eq, List.length_range]
omit hl hM in
theorem outputs_total {l : List Wire} (hn : n + l.length < 2 ^ 31) (g : ∀ w ∈ l, Bits lanes c w) :
    (l.forM fun w => Build.act (Program.output · w)) c ⦃ _u c' => St M c' (n + l.length) ∧ Any c c' ∧ ∀ w ∈ l, Output c'.P w lanes ⦄ := by
  induction l generalizing c n with
  | nil => exact .ret ⟨h, (countedJ M _).refl _, by simp⟩
  | cons a l ih =>
    rw [List.length_cons] at hn ⊢
    refine seq (output_ok W h (by omega) (g a (by simp))) fun _ d ⟨s, x, o⟩ => ?_
    refine spec_mono (ih s (by omega) fun w hw => x.bits (g w (by simp [hw]))) fun ⟨_, d'⟩ ⟨s', x', o'⟩ => ⟨s'.mono (by omega), x.any.trans x', ?_⟩
    simpa using ⟨x'.grows.output o, o'⟩
theorem coin_built {k : ℕ} (hk : k ∈ [320, 384, 480]) {fair : List Wire} (hn : n + 4300 * M < 2 ^ 31) (lf : fair.length = 557) (g : ∀ w ∈ fair, Bits lanes c w) :
    Draw.coin sums k fair c ⦃ out c' => St M c' (n + 4300 * M) ∧ Any c c' ∧ out.length = 41 ∧ ∀ w ∈ out, Bits lanes c' w ⦄ := by
  have S := sum_steady W hl (by omega)
  generalize e : M + 8 = L at S
  obtain ⟨K, eK⟩ : ∃ K, K = 358 * L := ⟨_, rfl⟩
  have le : n + (11 * K + 204 * L) ≤ n + 4300 * M := by omega
  refine spec_mono (coin_total S.toSteady (K := K) (fun g hg b d m lb s hm hb => ?_) (fun b d m lb s hm hb => ?_) fair h (le.trans_lt hn) lf g)
    fun ⟨_, d⟩ ⟨s, o⟩ => ⟨s.mono le, o⟩
  · have q : (4 * 2 ^ 4 + 6 * 47 + 12) * L = K := by omega
    have := draw_total S (further := []) ((digits_usable k hk).1 g hg) s (by omega) (by rw [q]; exact hm) lb (by simp) hb (by simp)
    rwa [q] at this
  · obtain ⟨i, hi, q⟩ := (digits_usable k hk).2
    exact spec_mono (below_total S s (by rw [lb]; omega) (by simp) (by simp) hb ⟨i, lb ▸ hi, .inr ((names_or_one (n := 0) (values := [topCell k]) (j := 0)
      (by omega) rfl (by omega) q).resolve_left fun ⟨_, _, _, _⟩ => by omega)⟩) fun ⟨w, d'⟩ ⟨a, o⟩ => ⟨a.mono (by rw [lb]; omega), o⟩
theorem cells_built {e : List Public} {β E : List Wire} (hn : n + 900 * M < 2 ^ 31) (le : e.length = 41) (lβ : β.length = 41) (lE : E.length = 41)
    (he : ∀ u ∈ e, Pubs lanes c u) (hβ : ∀ w ∈ β, Bits lanes c w) (hE : ∀ w ∈ E, Bits lanes c w) :
    Draw.cells sums e β E c ⦃ out c' => St M c' (n + 900 * M) ∧ Any c c' ∧ out.length = 64 ∧ ∀ w ∈ out, Bits lanes c' w ⦄ := by
  have S := sum_steady W hl (by omega)
  generalize q : M + 8 = L at S
  obtain ⟨K, eK⟩ : ∃ K, K = 256 * L := ⟨_, rfl⟩
  have most : n + (600 * (L + 1) + K) ≤ n + 900 * M := by omega
  refine spec_mono (cells_total S.toSteady (K := K) (fun b d m lb s hm hb => ?_) e β E h (most.trans_lt hn) le lβ lE
    (fun u hu => ⟨he u hu, trivial⟩) hβ hE) fun ⟨_, d⟩ ⟨s, o⟩ => ⟨s.mono most, o⟩
  have q : 2 ^ 6 * (4 * L) = K := by omega
  have := products_total S s (by rintro rfl; simp at lb) lb.le (by rw [lb, q]; exact hm) hb
  rwa [lb, q] at this
theorem kitSlot_total {k A U : ℕ} (hk : k ∈ [320, 384, 480]) (hn : n + 8000 * M < 2 ^ 31) :
    Kits.slot k A U lanes c ⦃ l c' => St M c' (n + 8000 * M) ∧ Any c c' ∧ KitSlot lanes l c' ⦄ := by
  unfold Kits.slot
  refine seq (sourceDown_ok W h (by omega)) fun mask c1 ⟨s1, x1, m1, m2, m3, m4⟩ => ?_
  refine seq (fair_total W s1 hl hM (by omega)) fun fair c2 ⟨s2, x2, l2, g2⟩ => ?_
  refine seq (lifted_total W s2 hl hM (by omega)) fun lifted c3 ⟨s3, x3, l3, g3⟩ => ?_
  refine seq (given_wide W s3 (by omega) (w41 ▸ ringed_z (b := 41) (by omega) le_rfl) (by simp)) fun cov c4 ⟨s4, x4, l4, g4⟩ => ?_
  refine seq (open_wide W s4 (star := none) (t := 1) hl (by omega) (by omega) ⟨l4, g4.1.1, g4.1.2.1.le⟩ (by simp)) fun e c5 ⟨s5, x5, d5, r5⟩ => ?_
  have two : 2 ≤ latest c5.P := by
    obtain ⟨y, ⟨-, -, hy, q⟩, -⟩ := d5
    have : (step c5.P y).round.val ≤ latest c5.P := Batch.Proof.Safe.le_foldr_max (List.mem_map_of_mem (Batch.Proof.Safe.step_mem hy))
    have := g4.1.2.1
    have := r5.2
    rw [q] at this; omega
  refine seq (shown_total W s5 hl hM (by omega)) fun bits c6 ⟨s6, x6, l6, g6⟩ => ?_
  have y6 := x3.trans (x4.trans (x5.trans x6))
  refine seq (coin_built W s6 hl hM hk (by omega) l2 fun w hw => y6.bits (g2 w hw)) fun coin c7 ⟨s7, x7, l7, g7⟩ => ?_
  have y7 := x4.trans (x5.trans (x6.trans x7))
  refine seq (cells_built W s7 hl hM (by omega) l6 (by rw [List.length_map, l3]) l7
    (fun u hu => let a := (g6 u hu).later x7; ⟨a.1, a.2.2 ▸ two.trans (x6.trans x7).grows.latest⟩)
    (fun w hw => let ⟨y, hy, q⟩ := List.mem_map.1 hw; q ▸ y7.bits (g3 y hy).2) g7) fun out c8 ⟨s8, x8, l8, g8⟩ => ?_
  have len : out.tail.length = 63 := by rw [List.length_tail, l8]
  refine seq (outputs_total W s8 (by omega) fun w hw => g8 w (List.mem_of_mem_tail hw)) fun _ c9 ⟨s9, x9, g9⟩ => ?_
  have z := x8.trans x9
  refine .ret ⟨s9.mono (by omega), x1.trans (x2.trans (x3.trans (y7.trans z))), ⟨Early.later (x2.trans (y6.trans (x7.trans z))) ⟨m1, m2.1⟩,
    Early.later (x2.trans (y6.trans (x7.trans z))) ⟨m3, m4⟩⟩, fun y hy => ?_, (x5.trans (x6.trans (x7.trans z))).grows.given g4, ?_, fun u hu => ?_, fun w hw => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (mem_vec hy)
    exact (g3 a ha).1.later (y7.trans z)
  · have g := (x6.trans (x7.trans z)).grows
    exact ⟨g.opened d5, shown_grows g d5.choose_spec.1.1 ▸ r5.1⟩
  · exact (g6 u (mem_vec hu)).later (x7.trans z)
  · rw [vec_val (by omega)] at hw
    exact ⟨x9.live (g8 w (List.mem_of_mem_tail hw)).1, g9 w hw⟩
end
theorem kits_script {p : profile.Profile} (S A : U32) (U : ℕ) (count : Usize) (hp : Row p) (hc : count.val ≤ M) (hM : 1024 ≤ M) (hn : 80000 * M < 2 ^ 31)
    (s : St M c 1) (ht : c.P.terms.slots.val = slots p) : (do
      let all ← bySlot p count.val (Kits.slot p.scale.val A.val U)
      pure (⟨(S, A), count, vec all, vec (← Kits.first p count.val)⟩ : kits.Layout)) c ⦃ a c' => St M c' (80000 * M) ∧ Any c c' ∧ KitsBuilt p S A count a c' ⦄ := by
  have hs : slots p ≤ 9 ∧ T p ≤ 17 ∧ p.scale.val ∈ [320, 384, 480] := by have := hp.sizes; simp; omega
  have most := Nat.mul_le_mul_right (8000 * M + 1) hs.1
  refine seq (bySlot_total W KitSlot s (p := p) (count := count.val) (K := 8000 * M) ht (by omega) (fun _ _ _ _ e a => a.later e)
    fun k _ hk d m _ s hm => kitSlot_total W s (by omega) hM hs.2.2 hm) fun all c1 ⟨s1, x1, g1⟩ => ?_
  have big := Nat.mul_le_mul hc hs.2.1
  have three : (if p.kind = .First then [1, count.val, count.val * T p] else []).length ≤ 3 := by split <;> simp
  have room := Nat.mul_le_mul_right (2000 * M) three
  refine seq ((countedJ M fun _ => True).mapM _ _ KitPair (2000 * M) s1 (by omega)
    (fun _ _ _ _ e a => ⟨a.1.later e, a.2.later e⟩) fun m hm d j _ s hj => ?_) fun more c2 ⟨s2, x2, g2⟩ => ?_
  · have : m ≤ 17 * M := by split at hm <;> simp at hm; omega
    refine seq (source_wide W s (by omega) (by simp [Ringed])) fun a d1 ⟨t1, u1, v1, v2⟩ => ?_
    refine seq (source_wide W t1 (by omega) (by simp [Ringed])) fun b d2 ⟨t2, u2, v3, v4⟩ => ?_
    exact .ret ⟨t2.mono (by omega), u1.trans u2, Early.later u2 ⟨v1, v2.1⟩, v3, v4.1⟩
  refine .ret ⟨s2.mono (by omega), x1.trans x2, ⟨rfl, rfl⟩, ?_, ?_⟩
  · rw [vec_val (by rw [← g1.length_eq]; simp [filled]; omega)]
    exact g1.imp fun _ _ a => a.later x2
  · rw [vec_val (by rw [← g2.length_eq]; omega)]; exact g2

/-- The program returns, and a plan keeps the rules and holds these wires. -/
theorem kits_plan {p : profile.Profile} {t} (S A : U32) (count : Usize) (hp : Row p) (hv : Valid t) :
    ∃ r, Kits.program p t S A count = .ok r ∧ ∀ a, r = .Ok a → RunOk a.2 ∧ FlowOk a.2 ∧ a.2.terms = t ∧ a.2.parties.outsiders = 0#u32 ∧
      (Serves t p.cores ∧ Guarded p S.val a.2) ∧ ∃ c, KitsBuilt p S A count a.1 c ∧ Keeps c.program a.2 := by
  unfold Kits.program
  split
  swap
  · exact ⟨_, rfl, fun _ e => nomatch e⟩
  rename_i takes
  obtain ⟨r, e, g⟩ := planned_total W (p := p) (S := S) (KitsBuilt p S A count) hv takes.1.2.2 fun c s ht _ =>
    kits_script W (M := 1024) S A _ count hp takes.2.2.2.2.2.2 le_rfl (by norm_num) s (by rw [ht]; exact congrArg _ takes.1.2.2)
  exact ⟨r, e, fun a q => let ⟨a1, a2, a3, _, a5, a6, a7⟩ := g a q; ⟨a1, a2, a3, a5, ⟨takes.1, a6⟩, a7⟩⟩

end Refine.Serac.Proof.Joined
