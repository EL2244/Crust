import Refine.Serac.Statement.Kinds
import Refine.Serac.Statement.Joined
import Refine.Serac.Proof.Attempts
import Refine.Serac.Proof.Blank
import Refine.NunatakCores.Proof.Layout.Wide
import Refine.Serac.Proof.Joined.Distinct
import Refine.NunatakCores.Proof.Layout.Batch
/-! # The program of attempts returns, and what its plan holds -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Cut)
open Refine.SeedEngine.Batch (node step IsWire IsShown listed RunOk FlowOk StandsBy coefficients operands)
open Refine.SeedEngine.Batch.Build (word vec)
open Refine.NunatakCores (lists keeps placesIn groupsIn Serves Deals Source Given Output Placed Replies Loose signer word32)
open nunatak_cores.layout (Slot)
open nunatak_cores.profile (Roles)
open serac.attempts (Layout)
open Refine.Serac.Attempts (lanes carries)

/-- The round of the cut place, its cut, and the roles. -/
def cutAt (l : List Bool) : ℕ := if 0 < l.count false then 2 else 1
def cutFor (p : profile.Profile) : Cut := ⟨1536#usize, p.cores.cell_bits, word (kept p), word32 (2 ^ (p.cores.cell_bits.val - 5) + T p / 2)⟩
def rolesFor (p : profile.Profile) (S A : U32) (τ : ℕ) : Roles := ⟨S, A, vec ((order p S.val τ).map word)⟩
/-- The wires of slot s. W stands before round last. -/
structure SlotLays (P : Plan) (p : profile.Profile) (r : Roles) (l : List Bool) (last s : ℕ) (x : Slot) : Prop where
  blocks : ∀ y ∈ x.blocks, NunatakCores.Makes P p.cores r 1 s (l.count false) y
  carried : ∀ w ∈ (lists x.carried.val)[1]!, Given P w .Bit (l.count true * placesIn p.cores 1 s) 0 0
  dithers : ∀ i (h : i < x.dithers.val.length), Source P x.dithers.val[i] .Bit (lanes p.cores l s) (NunatakCores.own (signer r (i / 4)))
  j : ∀ u ∈ x.j.val, IsShown P u.val .Bit (lanes p.cores l s) ∧ (Batch.shown P u.val).given = true ∧ (Batch.shown P u.val).ready.val = cutAt l
  w : ∀ w ∈ x.w.val, Output P w (lanes p.cores l s) ∧ (node P w.val).ready.val < last
/-- What a party reads at the end in a slot. -/
def lasting (x : Slot) : List Wire := x.w.val ++ x.blocks.toList.flatMap (·.kept.val)
/-- The layout L names these wires, public vectors and places of the plan P, for n attempts with the carried flags l. The tags lie in
round last. -/
structure Lays (p : profile.Profile) (l : List Bool) (n : ℕ) (S A : U32) (τ : ℕ) (L : Layout) (P : Plan) (last : ℕ) : Prop where
  row : Row p ∧ Serves P.terms p.cores ∧ Chosen p S.val ∧ A.val = everyone p ∧ τ < T p
  parties : P.parties.preparers = A ∧ P.parties.outsiders = 0#u32
  deals : Deals p.cores (rolesFor p S A τ) ∧ nats (rolesFor p S A τ).order.val = order p S.val τ
  shaped : Attempts.Shaped p l L ∧ L.signers = S ∧ l.length = n * stages p ∧ 1 ≤ n ∧ n ≤ 128
  slots : ∀ s (h : s < L.slots.val.length), SlotLays P p (rolesFor p S A τ) l last s L.slots.val[s]
  difference : Placed P L.difference.1 (.Cut (cutFor p)) .Residue (n * 1536) S.val (cutAt l) ∧
    Replies P L.difference.2.1 .Residue (n * 1536) L.difference.1.val ∧ (step P L.difference.1.val).public = some L.difference.2.1
  voids : (step P L.difference.1.val).voids = some L.difference.2.2 ∧ Replies P L.difference.2.2 .Bit (n * T p) L.difference.1.val
  /-- No other place has a reply of the cut. -/
  alone : ∀ q < P.steps.val.length, q ≠ L.difference.1.val → L.difference.2.1 ∉ repliesOf (step P q) ∧ L.difference.2.2 ∉ repliesOf (step P q)
  tags : ∀ v (h : v < L.tags.val.length), Loose P L.tags.val[v].residues .F n (listed S.val)[v]! A.val last ∧
    Loose P L.tags.val[v].bits .K n (listed S.val)[v]! A.val last
  /-- What a party reads at the end outlasts the check. -/
  own : (∀ x ∈ L.slots.val, ∀ w ∈ lasting x, w.val < P.own_wires.val) ∧
    ∀ t ∈ L.tags.val, t.residues.2.val < P.own_wires.val ∧ t.bits.2.val < P.own_wires.val
  /-- J' stands before the tags. -/
  late : cutAt l < last
  stands : ∀ x ∈ L.slots.val, ∀ w ∈ lasting x, StandsBy P w.val (node P w.val).ready.val
  /-- Given bits and the bits of sets stand from the start, the bits of J' are the only public coefficients, and no sum reads what a reply
  uses up. -/
  flow : ∀ w < P.own_wires.val, ((node P w).op = .Given → (node P w).ring = .Bit → (node P w).ready.val = 0) ∧
    ((∀ U, (node P w).op = .OfSet U → (node P w).ready.val = 0) ∧ ∀ a, (node P w).op = .Low a → (node P w).ready.val = 0) ∧ (∀ u ∈ coefficients (node P w).op, ∃ x ∈ L.slots.val, u ∈ nats x.j.val) ∧
    ∀ a ∈ operands (node P w).op, StandsBy P a (node P a).ready.val

/-! ## The script -/
section
open Refine.NunatakCores.Proof hiding placesIn_eq
open Refine.NunatakCores (latest Build Cores Numbered block)
open nunatak_cores.circuit (Builder)
variable {p : profile.Profile} {r : Roles} {l : List Bool} {c : Builder} {n s : ℕ}
/-- The bound on the lanes of one slot. -/
def lanesRoom (p : profile.Profile) : ℕ := 207360 / slots p
theorem lanesRoom_all : ∀ x ∈ shapes, ∀ t ∈ [1, 2, 3], ∀ s < x.2, 10000 ≤ 207360 / x.2 ∧
    128 * t * ((runs' x.1 x.2 (1536 / t) s).map (·.2)).sum ≤ 207360 / x.2 := by decide +kernel
theorem room_facts (h : Row p) (hs : s < slots p) (hl : l.length ≤ 128 * stages p) : 10000 ≤ lanesRoom p ∧ slots p * lanesRoom p ≤ 207360 ∧
    lanes p.cores l s ≤ lanesRoom p ∧ 0 < groupsIn p.cores 1 s ∧ groupsIn p.cores 1 s ≤ placesIn p.cores 1 s := by
  have e : placesIn p.cores 1 s = ((NunatakCores.runs p.cores (block p.cores) s).map (·.2)).sum := by
    rw [Att.placesIn_eq, ← Att.spread_slot h hs, spread_length]
  have := lanesRoom_all _ h.cores.shape (stages p) h.stages_mem s hs
  have g : 0 < (NunatakCores.runs p.cores (block p.cores) s).length := by rw [runs_length]; exact h.cores.lines_le.1
  have m : (NunatakCores.runs p.cores (block p.cores) s)[0]! ∈ NunatakCores.runs p.cores (block p.cores) s := by simp [g]
  refine ⟨this.1, Nat.mul_div_le .., (Nat.mul_le_mul_right _ hl).trans (e ▸ this.2), h.cores.run_pos (Att.sized_block _) hs _ m, ?_⟩
  exact e ▸ List.single_le_sum (by simp) _ (List.mem_map_of_mem m)
/-- The wires of slot s before the cut. -/
structure Lowered (c : Builder) (p : profile.Profile) (r : Roles) (l : List Bool) (s : ℕ) (x : Slot) : Prop where
  blocks : ∀ y ∈ x.blocks, NunatakCores.Makes c.P p.cores r 1 s (l.count false) y ∧ ∀ w ∈ y.kept.val, Bits (l.count false * placesIn p.cores 1 s) c w
  carried : ∀ w ∈ (lists x.carried.val)[1]!, NunatakCores.Proof.Live c w ∧ Given c.P w .Bit (l.count true * placesIn p.cores 1 s) 0 0
  dithers : ∀ i (h : i < x.dithers.val.length), NunatakCores.Proof.Live c x.dithers.val[i] ∧
    Source c.P x.dithers.val[i] .Bit (lanes p.cores l s) (NunatakCores.own (signer r (i / 4)))
theorem Lowered.later {J c' x} (e : ExtJ J c c') (h : Lowered c p r l s x) : Lowered c' p r l s x :=
  ⟨fun y a => ⟨e.grows.makes (h.blocks y a).1, fun w b => e.bits ((h.blocks y a).2 w b)⟩,
    fun w a => ⟨e.live (h.carried w a).1, e.grows.given (h.carried w a).2⟩, fun i a => ⟨e.live (h.dithers i a).1, e.grows.source (h.dithers i a).2⟩⟩
theorem SlotLays.later {P P' : Plan} {last x} (h : SlotLays P p r l last s x) (g : Grows P P') : SlotLays P' p r l last s x :=
  ⟨fun y a => g.makes (h.blocks y a), fun w a => g.given (h.carried w a), fun i a => g.source (h.dithers i a),
    fun u a => ⟨g.isShown (h.j u a).1, (g.shown _ (h.j u a).1.1).2 ▸ (h.j u a).2⟩, fun w a => ⟨g.output (h.w w a).1, g.ready (h.w w a).1.1.1 ▸ (h.w w a).2⟩⟩
variable (W : Words64) (h : Row p) (hs : s < slots p) (hl : l.length ≤ 128 * stages p) (ht : Serves c.P.terms p.cores)
  (a : St (lanesRoom p) c n)
include W h hs hl ht a
theorem lower_total (hr : Deals p.cores r) (hS : Chosen p r.signers.val) (hn : n + 7090 * lanesRoom p < 2 ^ 31) :
    Attempts.lower p.cores r l s c ⦃ x c' => St (lanesRoom p) c' (n + 7090 * lanesRoom p) ∧ Ext c c' ∧ Att.Low p l s x ∧ Lowered c' p r l s x ⦄ := by
  obtain ⟨hM, -, hk, g0, g1⟩ := room_facts h hs hl
  have cn := Att.counts_add l
  have z := h.sizes
  have kp := (Att.keeps_facts h).2
  have k0 : ∀ b, l.count b * placesIn p.cores 1 s ≤ lanesRoom p := fun b => (Nat.mul_le_mul_right _ List.count_le_length).trans hk
  suffices m : Attempts.lower p.cores r l s c ⦃ x c' => St (lanesRoom p) c' (n + 7090 * lanesRoom p) ∧ Ext c c' ∧ Lowered c' p r l s x ⦄ by
    obtain ⟨⟨x, c'⟩, e, u⟩ := spec_imp_exists m
    exact spec_of_eq e ⟨u.1, u.2.1, Att.lower_low h hs e, u.2.2⟩
  set M := lanesRoom p
  unfold Attempts.lower
  refine then_spec (turn_ok W a (by omega) (ht.2.2 ▸ hs)) fun _ c1 ⟨a1, e1⟩ => ?_
  refine then_spec (P := fun (x : Option nunatak_cores.layout.Fresh) d => St M d (n + 1 + 7000 * M) ∧ Ext c1 d ∧ ∀ y ∈ x,
    NunatakCores.Makes d.P p.cores r 1 s (l.count false) y ∧ ∀ w ∈ y.kept.val, Bits (l.count false * placesIn p.cores 1 s) d w) ?_
    fun blocks c2 ⟨a2, e2, r2⟩ => ?_
  · split
    · exact map_spec (fresh_total W h.cores hr hs (e1.grows.terms ▸ ht.1) ‹_› hM (k0 _) ((Nat.mul_le_mul_left _ g1).trans (k0 _)) a1 (by omega))
        fun y d u => ⟨u.1, u.2.1, by rintro _ ⟨⟩; exact u.2.2⟩
    · exact .ret ⟨a1.mono (by omega), .refl _, by simp⟩
  generalize eb : (if 0 < l.count true then keeps p.cores else 0) = nb
  have : nb ≤ 13 := by rw [← eb]; split <;> omega
  have : nb * (M + 1) ≤ 13 * (M + 1) := Nat.mul_le_mul_right _ ‹_›
  have := k0 true
  refine then_spec (times_each nb (M + 1) _ (fun w c => NunatakCores.Proof.Live c w ∧ Given c.P w .Bit (l.count true * placesIn p.cores 1 s) 0 0) a2 (by omega)
    (fun _ _ _ e a => ⟨e.live a.1, e.grows.given a.2⟩) fun d m _ a b =>
      spec_mono (given_ok W a (by omega) (.inl rfl) (by norm_num)) fun ⟨_, _⟩ u => ⟨u.1.mono (by omega), u.2⟩) fun old c3 ⟨a3, e3, l3, r3⟩ => ?_
  have : 4 * (p.cores.f.val + 1) * (2 * lanes p.cores l s + 3) ≤ 36 * (2 * M + 3) := Nat.mul_le_mul (by simp only [f] at z; omega) (by omega)
  refine then_spec (range_ok _ _ _ (fun i w c => NunatakCores.Proof.Live c w ∧ Source c.P w .Bit (lanes p.cores l s) (NunatakCores.own (signer r (i / 4)))) a3 (by omega)
    (fun _ _ _ _ e a => ⟨e.live a.1, e.grows.source a.2⟩) fun i hi d m _ a b => source_ok W a b (.inl rfl) (plain_own ?_)) fun u c4 ⟨a4, e4, l4, r4⟩ => ?_
  · have : i / 4 < (listed r.signers.val).length := by rw [hS.length]; simp only [f] at z; omega
    exact signer_eq this ▸ listed_small (List.getElem_mem _)
  have v1 := NunatakCores.Proof.vec_val (l := old) (by omega)
  have v2 := NunatakCores.Proof.vec_val (l := u) (by simp only [f] at z; omega)
  refine .ret ⟨a4.mono (by omega), e1.trans (e2.trans (e3.trans e4)), fun y hy => ⟨(e3.trans e4).grows.makes (r2 y hy).1,
    fun w hw => (e3.trans e4).bits ((r2 y hy).2 w hw)⟩, fun w hw => ?_, by simpa only [v2] using r4⟩
  have hw : w ∈ old := by simpa [lists, v1] using hw
  exact ⟨e4.live (r3 w hw).1, e4.grows.given (r3 w hw).2⟩
theorem upper_total {count : ℕ} {x : Slot} (hc : 1 ≤ count ∧ count ≤ 128 ∧ l.length = count * stages p) (lo : Att.Low p l s x) (lw : Lowered c p r l s x)
    (hk : cutAt l ≤ latest c.P) (hn : n + 731 * lanesRoom p < 2 ^ 31) :
    Attempts.upper p.cores (Attempts.parts p count l) (cutAt l) s x c ⦃ y c' => St (lanesRoom p) c' (n + 731 * lanesRoom p) ∧
      ExtJ (· ∈ nats y.1.j.val) c c' ∧ (∀ w ∈ lasting y.1, NunatakCores.Proof.Live c' w) ∧ y.2 ≤ latest c'.P + 1 ∧
      ∀ last, y.2 ≤ last → SlotLays c'.P p r l last s y.1 ⦄ := by
  obtain ⟨hM, -, hk', g0, g1⟩ := room_facts h hs hl
  have pl := Att.placesIn_le p s
  have bf := Att.block_facts h
  have σ := h.stages
  have big : l.length < 2 ^ 32 := by have : 128 * stages p ≤ 128 * 3 := Nat.mul_le_mul_left _ σ.2; omega
  have fl : (Attempts.parts p count l).flatMap (·.drop 1) = Attempts.origins l := by
    rw [List.flatMap_map]; exact Att.chunks_flat _ _ _ (by rw [Att.origins_length, hc.2.2])
  obtain ⟨-, c0, -, b0, -, n0, d0⟩ := lo
  set M := lanesRoom p
  unfold Attempts.upper
  refine then_spec (turn_ok W a (by omega) (ht.2.2 ▸ hs)) fun _ c1 ⟨a1, e1⟩ => ?_
  have lw1 := lw.later e1
  have h1 : (nats x.counts.val)[1]! = placesIn p.cores 1 s ∧ 0 < placesIn p.cores 1 s ∧ placesIn p.cores 1 s ≤ 1536 :=
    ⟨by simp [c0, NunatakCores.bare, nats, Batch.Build.word_val (show placesIn p.cores 1 s < 2 ^ 32 by omega)], by omega, by omega⟩
  have h2 : ((Attempts.parts p count l).flatMap (·.drop 1)).length * placesIn p.cores 1 s = lanes p.cores l s ∧ lanes p.cores l s ≤ M :=
    ⟨by rw [fl, Att.origins_length]; rfl, hk'⟩
  have h3 : ∀ y ∈ (Attempts.parts p count l).flatMap (·.drop 1), Supplies c1 p.cores x y := by
    rw [fl]
    rintro (y | ⟨y, z⟩) hy
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (b0.2 (by have := Att.new_lt big hy; omega))
      exact ⟨z, hz, (lw1.blocks z hz).1.kept.1.ge, fun w hw => ⟨_, (lw1.blocks z hz).2 w hw⟩⟩
    · refine ⟨by rw [n0, if_pos (by have := Att.carried_lt big hy; omega)], fun w hw => ?_⟩
      obtain ⟨u, v⟩ := lw1.carried w hw
      exact ⟨_, u, v.1.1, by rw [v.1.2.1]; omega⟩
  have h4 : x.dithers.val.length = 4 * NunatakCores.T p.cores ∧ ∀ w ∈ x.dithers.val, Bits (lanes p.cores l s) c1 w :=
    ⟨d0, fun w hw => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact Source.bits (lw1.dithers i hi).1 (lw1.dithers i hi).2⟩
  have hN := Att.numbered h hc.2.1 hc.2.2
  have kl := hk.trans e1.grows.latest
  refine then_spec (top_total W h.cores hN h1 h2 h3 h4 kl hM a1 (by omega)) fun y c2 ⟨a2, e2, ey, ⟨_, rj⟩, lw', rw'⟩ => ?_
  refine then_spec (range_ok 4 1 _ (fun i t c => ∃ h : i < y.w.val.length, Output c.P y.w.val[i] (lanes p.cores l s) ∧
    t = (node c.P y.w.val[i].val).ready.val + 1) a2 (by omega) (fun _ _ _ _ e ⟨a, b, d⟩ => ⟨a, e.grows.output b, e.grows.ready b.1.1 ▸ d⟩)
    fun i hi d q ed a b => ?_) fun ready c3 ⟨a3, e3, l3, r3⟩ => ?_
  · refine then_spec (item_here d (by omega)) fun x _ ⟨u, v⟩ => ?_
    subst u v
    refine then_spec (output_ok W a b (ed.bits (rw' _ (List.getElem_mem _)))) fun _ d2 ⟨a2, e2, o2⟩ => ?_
    refine then_spec (ready_ok W a2 o2.1.1) fun _ _ ⟨u, v⟩ => ?_
    subst u v
    have := o2.2.2.trans (a2.latest_le hM b)
    have : M ≤ 207360 := Nat.div_le_self ..
    unfold NunatakCores.Build.after; rw [if_pos (by omega)]
    exact .ret ⟨a2, e2, by omega, o2, rfl⟩
  have e := e2.trans e3.any
  have lw3 := lw1.later e
  have eb : y.blocks = x.blocks ∧ y.carried = x.carried ∧ y.dithers = x.dithers := by rw [ey]; exact ⟨rfl, rfl, rfl⟩
  have le : ∀ i (hi : i < ready.length), ready[i] ≤ ready.foldr max 0 := fun i hi => Batch.Build.le_most (List.getElem_mem _)
  refine .ret ⟨a3.mono (by omega), e1.any.trans e, fun w hw => ?_, Batch.Build.most_le fun x hx => ?_, fun last hl => ⟨?_, ?_, ?_, fun u hu => ?_, fun w hw => ?_⟩⟩
  · rcases List.mem_append.1 hw with hw | hw
    · exact e3.live (rw' w hw).1
    · obtain ⟨z, hz, hw⟩ := List.mem_flatMap.1 hw
      exact ((lw3.blocks z (eb.1 ▸ Option.mem_toList.1 hz)).2 w hw).1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨_, a, b⟩ := r3 i hi; have := a.2.2; omega
  · exact fun z hz => (lw3.blocks z (eb.1 ▸ hz)).1
  · exact fun w hw => (lw3.carried w (eb.2.1 ▸ hw)).2
  · simp only [eb.2.2]; exact fun i hi => (lw3.dithers i hi).2
  · exact ⟨e3.grows.isShown (rj u hu).1, (e3.grows.shown _ (rj u hu).1.1).2 ▸ (rj u hu).2⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    dsimp only at hi
    obtain ⟨_, a, b⟩ := r3 i (by omega)
    exact ⟨a, (b ▸ le i (by omega) : _ + 1 ≤ _).trans hl⟩
end

open Refine.NunatakCores.Proof Refine.NunatakCores Batch.Build in
/-- Lays up to the terms, the shape and the end of the caller's wires. -/
theorem calls_total (W : Words64) {p : profile.Profile} (h : Row p) {r : Roles} {l : List Bool} {count : ℕ} {c : nunatak_cores.circuit.Builder}
    (hr : Deals p.cores r) (hS : Chosen p r.signers.val) (hc : 1 ≤ count ∧ count ≤ 128 ∧ l.length = count * stages p)
    (ht : Serves c.P.terms p.cores) (a : St (lanesRoom p) c 1) :
    Attempts.calls p r count l c ⦃ L c' => ExtJ (fun u => ∃ x ∈ L.slots.val, u ∈ nats x.j.val) c c' ∧ (∃ n, NunatakCores.Proof.Whole c'.program n) ∧
      (∀ x ∈ L.slots.val, ∀ w ∈ lasting x, NunatakCores.Proof.Live c' w) ∧ L.signers = r.signers ∧ ∃ last, cutAt l < last ∧
      (∀ s (h : s < L.slots.val.length), SlotLays c'.P p r l last s L.slots.val[s]) ∧
      (Placed c'.P L.difference.1 (.Cut (cutFor p)) .Residue (count * 1536) r.signers.val (cutAt l) ∧
        Replies c'.P L.difference.2.1 .Residue (count * 1536) L.difference.1.val ∧ (step c'.P L.difference.1.val).public = some L.difference.2.1 ∧
        (step c'.P L.difference.1.val).voids = some L.difference.2.2 ∧ Replies c'.P L.difference.2.2 .Bit (count * T p) L.difference.1.val) ∧
      ∀ v (h : v < L.tags.val.length), Loose c'.P L.tags.val[v].residues .F count (listed r.signers.val)[v]! c.wide.val last ∧
        Loose c'.P L.tags.val[v].bits .K count (listed r.signers.val)[v]! c.wide.val last ⦄ := by
  have z := h.sizes
  have hl : l.length ≤ 128 * stages p := hc.2.2 ▸ Nat.mul_le_mul_right _ hc.2.1
  obtain ⟨hM, hκ, -⟩ := room_facts (s := 0) h (by omega) hl
  have hR : lanesRoom p ≤ 207360 := Nat.div_le_self ..
  have mul : ∀ k, slots p * (k * lanesRoom p) = k * (slots p * lanesRoom p) := fun k => by ring
  have ca : cutAt l ≤ 2 := by unfold cutAt; split <;> omega
  unfold Attempts.calls
  dsimp only
  refine then_spec (range_ok _ (7090 * lanesRoom p) _ (fun s x c => Att.Low p l s x ∧ Lowered c p r l s x) a (by rw [mul]; omega)
    (fun _ _ _ _ e a => ⟨a.1, a.2.later e⟩) fun s hs d m e a b => lower_total W h hs hl (e.grows.terms ▸ ht) a hr hS b)
    fun low c1 ⟨a1, e1, l1, r1⟩ => ?_
  rw [mul] at a1
  refine then_spec (cut_ok W a1 (t := cutAt l) (y := cutFor p) (by omega) (by omega)) fun df c2 ⟨a2, e2, d1, d2, d3, d4, d5⟩ => ?_
  rw [show max (cutFor p).group.val 1 = 1536 from rfl, Nat.mul_div_cancel _ (by norm_num), hS.1] at d5
  have kl : cutAt l ≤ latest c2.P := by have := replies_le d2; rwa [d2.2.2.2, d1.2.2.2.2.2] at this
  have e02 := e1.trans e2
  refine then_spec (list_okJ low.zipIdx (731 * lanesRoom p) _ (fun x (y : Slot × ℕ) c => (∀ w ∈ lasting y.1, NunatakCores.Proof.Live c w) ∧
      y.2 ≤ latest c.P + 1 ∧ ∀ last, y.2 ≤ last → SlotLays c.P p r l last x.2 y.1) (fun y u => u ∈ nats y.1.j.val) a2
    (by simp only [List.length_zipIdx, l1, mul]; omega) (fun _ _ _ _ _ e a => ⟨fun w hw => e.live (a.1 w hw),
      a.2.1.trans (by have := e.grows.latest; omega), fun t ht => (a.2.2 t ht).later e.grows⟩)
    fun x hx d m J e a b => ?_) fun high c3 ⟨a3, e3, l3, r3⟩ => ?_
  · obtain ⟨hs, ex⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)
    have y := r1 _ hs
    rw [ex] at y
    exact upper_total W h (by omega) hl ((e02.any.trans e).grows.terms ▸ ht) a hc y.1 (y.2.later (e2.any.trans e)) (kl.trans e.grows.latest) b
  simp only [List.length_zipIdx, l1, mul] at a3 l3
  rw [foldr_max]
  generalize el : max (most (high.map (·.2))) _ = last
  have le : ∀ s (hs : s < high.length), high[s].2 ≤ last := fun s hs =>
    el ▸ (le_most (List.mem_map_of_mem (List.getElem_mem _))).trans (le_max_left ..)
  have ll : last ≤ latest c3.P + 1 := el ▸ max_le (most_le fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hy
    exact (r3 s (by simp; omega) hs).2.1) (Nat.succ_le_succ (kl.trans e3.grows.latest))
  have lb := a3.latest_le hM (by omega)
  have e03 := e02.any.trans e3
  refine then_spec (turn_ok W a3 (by omega) (by rw [e03.grows.terms, ht.2.2]; exact z.2.2.2.2.2.2.2.1)) fun _ c4 ⟨a4, e4⟩ => ?_
  refine then_spec (P := fun g e => g = c4 ∧ e = c4) (.ret ⟨rfl, rfl⟩) fun _ _ ⟨u, v⟩ => ?_
  rw [u, v]
  have ew : c4.wide = word32 c.wide.val := (e4.2.1.1.trans e03.2.1.1).trans (set_eq rfl)
  rw [ew]
  generalize eu : (if p.kind = .First then listed r.signers.val else []) = all
  have la : all.length ≤ 5 ∧ ∀ v (h : v < all.length), all[v] = (listed r.signers.val)[v]! := by
    subst eu; split
    · exact ⟨hS.length ▸ (h.first ‹_›).2.2.2, fun v hv => (getElem!_pos _ v hv).symm⟩
    · simp
  have : all.length * (48 * lanesRoom p) ≤ 5 * (48 * lanesRoom p) := Nat.mul_le_mul_right _ la.1
  refine then_spec (list_ok _ (48 * lanesRoom p) _ (fun (v : ℕ) (t : nunatak_cores.layout.Tags) d => Loose d.P t.residues .F count v c.wide.val last ∧
      Loose d.P t.bits .K count v c.wide.val last) a4 (by omega) (fun _ _ _ _ e a => ⟨e.grows.loose a.1, e.grows.loose a.2⟩)
    fun v hv d m e a b => ?_) fun tags c5 ⟨a5, e5, l5, r5⟩ => ?_
  · have := (e4.trans e).grows.latest
    refine then_spec (loose_ok W a (by omega) (by omega) (.inr rfl) (by scalar_tac)) fun x d1 ⟨a1, f1, g1⟩ => ?_
    have := f1.grows.latest
    exact then_spec (loose_ok W a1 (by omega) (by omega) (.inl rfl) (by scalar_tac)) fun y d2 ⟨a2, f2, g2⟩ =>
      .ret ⟨a2.mono (by omega), f1.trans f2, f2.grows.loose g1, g2⟩
  have v1 := NunatakCores.Proof.vec_val (l := high.map (·.1)) (by simp; omega)
  have v2 := NunatakCores.Proof.vec_val (l := tags) (by omega)
  have e35 := e4.trans e5
  have g := (e3.trans e35.any).grows
  have st := g.step_eq d1.1
  refine .ret ⟨(e03.trans e35.any).weaken fun u ⟨y, hy, hu⟩ => ⟨y.1, by rw [v1]; exact List.mem_map_of_mem hy, hu⟩, ⟨_, a5.1⟩, fun x hx w hw => ?_, rfl,
    last, el ▸ Nat.lt_of_succ_le (le_max_right ..), fun s hs => ?_,
    ⟨g.placed d1, g.replies d2, st.2 ▸ d3, st.2 ▸ d4, g.replies d5⟩, fun v hv => ?_⟩
  · rw [v1] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hy
    exact e35.live ((r3 s (by simp; omega) hs).1 w hw)
  · have hs' : s < high.length := by simpa [v1] using hs
    have y := (r3 s (by simp; omega) hs').2.2 _ (le s hs')
    simp only [List.getElem_zipIdx, Nat.zero_add] at y
    simpa only [v1, List.getElem_map] using y.later e35.grows
  · have hv' : v < tags.length := by simpa [v2] using hv
    have y := r5 v (l5 ▸ hv') hv'
    rw [la.2] at y
    simpa only [v2] using y

variable [X : serac.Ext]
open Refine.NunatakCores.Proof Batch.Build in
theorem attempts_plan (W : Words64) {p t} (S A : U32) (τ : ℕ) {names} (hp : Row p) (ht : Valid t) (hn : Attempts.Sized p names) :
    Attempts.program p t S A τ (lists names.val) ⦃ r => match r with
      | .Ok a => a.2.terms = t ∧ RunOk a.2 ∧ FlowOk a.2 ∧ ((if p.sealed then Batch.GuardedFields a.2 else Batch.OnFields a.2) ∧ Guarded p S.val a.2) ∧
          ∃ last, Lays p (carries (lists names.val)) names.val.length S A τ a.1 a.2 last
      | .Err e => e = .Order ⦄ := by
  have z := hp.sizes
  suffices m : Attempts.program p t S A τ (lists names.val) ⦃ r => match r with
      | .Ok a => a.2.terms = t ∧ RunOk a.2 ∧ FlowOk a.2 ∧ ((if p.sealed then Batch.GuardedFields a.2 else Batch.OnFields a.2) ∧ Guarded p S.val a.2) ∧
          τ < T p ∧ ∃ last, Attempts.Shaped p (carries (lists names.val)) a.1 →
          Lays p (carries (lists names.val)) names.val.length S A τ a.1 a.2 last
      | .Err e => e = .Order ⦄ by
    obtain ⟨r, e, u⟩ := spec_imp_exists m
    refine spec_of_eq e ?_
    cases r with
    | Err => exact u
    | Ok a =>
      obtain ⟨u1, u2, u3, u5, hτ, last, u4⟩ := u
      obtain ⟨x, -, rfl, v⟩ := spec_imp_exists (attemptsLaysOut_holds W p t S A (word τ) names _ hp ht hn (by rwa [word_val (by omega)]))
      exact ⟨u1, u2, u3, u5, last, u4 (v _ rfl)⟩
  unfold Attempts.program
  split
  swap; · exact .ret rfl
  obtain ⟨hS, hA, hτ, hv, h0⟩ := ‹_ ∧ _›
  obtain ⟨ol, om⟩ := Att.order_facts hp hS τ
  have vo : (rolesFor p S A τ).order.val = (order p S.val τ).map word := NunatakCores.Proof.vec_val (by simp; omega)
  have no : nats (rolesFor p S A τ).order.val = order p S.val τ := by
    rw [vo, nats, List.map_map]
    exact (List.map_congr_left fun j hj => word_val (by have := om j hj; omega)).trans (List.map_id _)
  have hr : Deals p.cores (rolesFor p S A τ) := Att.deals hp (by simp [vo, ol]) fun j hj => om _ (no ▸ List.mem_map_of_mem hj)
  have ln : (lists names.val).length = names.val.length := by simp [lists]
  have hc : 1 ≤ names.val.length ∧ names.val.length ≤ 128 ∧ (carries (lists names.val)).length = names.val.length * stages p :=
    ⟨ln ▸ List.length_pos_iff.2 h0, hn.1, (Att.carries_at hn).1⟩
  dsimp only
  refine spec_bind (spec_of_eq (Q := fun x => x = _) (blank_eq W p ht ..) rfl) ?_
  rintro _ rfl
  rw [ln]
  refine spec_bind (calls_total W hp (r := rolesFor p S A τ) (c := ⟨_, A⟩) hr hS hc hv
    ⟨⟨⟨1, le_rfl, begun_built ht (one_slot hv.2.2 ..)⟩, by simp [begun, Batch.Build.new]⟩, by simp [NunatakCores.latest, begun, Batch.Build.new]⟩) ?_
  rintro ⟨L, c⟩ ⟨e, ⟨_, ⟨n, -, b⟩, tidy⟩, live, es, last, late, sl, df, tg⟩
  obtain ⟨f1, f2⟩ := closes_holds W _ n b
  refine spec_bind (spec_of_eq (Q := fun x => x = _) f1 rfl) ?_
  rintro _ rfl
  cases hP : Batch.Build.finish c.program with
  | none => exact .ret rfl
  | some P =>
    obtain ⟨r1, r2, -, k, -⟩ := f2 P hP
    have s0 : S.val ≠ 0 := fun c => by have := hS.1; simp [c, members] at this; omega
    have g := grows_of_keeps k
    have et : P.terms = t := k.fixed.1.trans e.1.fixed.1
    have q := k.fixed.2.1.trans e.1.fixed.2
    have st := g.step_eq df.1.1
    refine .ret ⟨et, r1, r2, ⟨begun_fields W b hP (fun y hy => (tidy y hy).2 trivial) e.2.1.2 s0, begun_kept e.2.1.2 k r1.plain⟩, hτ, last, fun sh => ⟨⟨hp, et ▸ hv, hS, hA, hτ⟩, ⟨by rw [q]; rfl, by rw [q]; rfl⟩, ⟨hr, no⟩, ⟨sh, es, hc.2.2, hc.1, hc.2.1⟩,
      fun s hs => (sl s hs).later g, ⟨g.placed df.1, g.replies df.2.1, st.2 ▸ df.2.2.1⟩, ⟨st.2 ▸ df.2.2.2.1, g.replies df.2.2.2.2⟩,
      fun q hq ne => ⟨reply_alone b k df.1.1 (by simp [repliesOf, st.2, df.2.2.1]) hq ne, reply_alone b k df.1.1 (by simp [repliesOf, st.2, df.2.2.2.1]) hq ne⟩,
      fun v hv => ⟨g.loose (tg v hv).1, g.loose (tg v hv).2⟩, ⟨fun x hx w hw => k.fixed.2.2 ▸ (live x hx w hw).1.1, fun x hx => ?_⟩, late,
      fun x hx w hw => Lives.stands (live x hx w hw) k r2, fun w hw => ?_⟩⟩
    · obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hx
      rw [k.fixed.2.2]
      exact ⟨(tg v hv).1.2.2.1, (tg v hv).2.2.2.1⟩
    · rw [k.fixed.2.2] at hw
      obtain ⟨-, u1, -, u2, -, u3, -⟩ := g.node w hw
      have m : node c.program.plan w ∈ c.program.plan.nodes.val := by simp [node, hw]
      rw [u1, u2, u3]
      exact ⟨(tidy _ m).1.1.1, (tidy _ m).1.1.2, (e.2.2 _ m).resolve_right (by simp [begun, Batch.Build.new]), fun a ha => ((tidy _ m).1.2 a ha).stands k r2⟩

theorem plansAttempts' : PlansAttempts := fun W p t S A τ names hp ht hn => by
  obtain ⟨r, e, u⟩ := spec_imp_exists (attempts_plan W S A τ hp ht hn)
  refine ⟨r, e, ?_⟩
  rintro a rfl
  obtain ⟨-, R, -, F, last, L⟩ := u
  obtain ⟨d, d1, d2⟩ := L.difference
  refine ⟨F.1, d.1, ?_, d2, L.voids.1, d1.1, L.voids.2.1⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, K⟩ := R.plain.steps _ d.1
  rw [d.2.1] at K
  exact K.2.2.1.1

end Refine.Serac.Proof.Joined
