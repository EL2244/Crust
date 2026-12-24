import ExactSeeds.Robust.Witness.PointsSigned
/-! # Control: the forms on which a holder answers

A corrupt prover signs any summary. Its veil hides the answers only if they lie on a polynomial of degree `f` that stays the same at all times. So a
holder answers only on forms of degree one, in points of the ring of the answer, on the key and on outputs of batches on which a preparer is ready.
Each control drops this test and takes a form that breaks one of the three rules. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open RobustTools (Affine Lies veil holding only)
open Shares (Rg Seat Place Product Wire)
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}

/-- The form that multiplies two points. -/
def times (c : Rg) (w w' : Wire c) (h : G.Store) : G.K c := reads c w 0 h * reads c w' 0 h
/-- The form in the ring `c` that tells whether a point of the ring `c'` is zero. -/
def across (c c' : Rg) (w : Wire c') (h : G.Store) : G.K c := if h.wire c' w 0 = 0 then 0 else 1
/-- The answer of `l` less the known part of the veil. -/
def net (known : G.Streams) (j : G.H) (sm : G.Dg) (c : Rg) (l : G.H) (z : G.K c) : G.K c := z - veilPoint known j sm l c
/-- A combination of values of two holders in which multiples of the polynomial with zeros on `C⁺` cancel. -/
def crossed (c : Rg) (l l' : G.H) (z z' : G.K c) : G.K c := rise c 0 l' * z - rise c 0 l * z'

section Values
variable (full : G.corrupt = G.plus.1) (d d' : Dealt G) (hid known : G.Streams) (y : G.Summary) (j l l' : G.H) (st sm : G.Dg) {c c' : Rg}
include full in
/-- If `f` holders are corrupt, the hidden part of the veil cancels in the combination of two answers. -/
theorem crossed_answers (c : Rg) : crossed c l l' (net known y.j sm c l (answerOf d (hid.mix known) y sm l c))
    (net known y.j sm c l' (answerOf d (hid.mix known) y sm l' c)) =
      crossed c l l' (formPoint d (hid.mix known) y l c) (formPoint d (hid.mix known) y l' c) := by
  simp only [crossed, net, answerOf, veil_full full]; ring
include full in
/-- **Control: degree two.** Let `f` holders be corrupt, with zeros as their points on two wires. On the form that multiplies the points of these
wires, two answers give the product of the two values times a public factor, whatever the hidden streams are. -/
theorem times_shows {w w' : Wire c} (z : ∀ i ∈ G.corrupt, d.named i c w 0 = 0 ∧ d.named i c w' 0 = 0) :
    let y := onStore j st c (times c w w')
    crossed c l l' (net known j sm c l (answerOf d (hid.mix known) y sm l c)) (net known j sm c l' (answerOf d (hid.mix known) y sm l' c)) =
      G.emb c (G.up c (d.val c w * d.val c w')) * (rise c 0 l * rise c 0 l' * (rise c 0 l - rise c 0 l')) := by
  refine (crossed_answers full d hid known _ l l' sm c).trans ?_
  simp only [crossed, formPoint, onStore_at, times, reads_rise d _ fun i hi => (z i (full ▸ hi)).1,
    reads_rise d _ fun i hi => (z i (full ▸ hi)).2, map_mul]
  ring
include full in
/-- **Control: another ring.** Let `f` holders be corrupt, with zeros as their points on a wire. On the form in any ring that tells whether a point
of this wire is zero, the answers of two honest holders tell whether the value is zero, up to a public factor, whatever the hidden
streams are. -/
theorem across_shows (V : G.Valid) {w : Wire c'} (z : ∀ i ∈ G.corrupt, d.named i c' w 0 = 0) (hl : l ∉ G.corrupt) (hl' : l' ∉ G.corrupt) :
    let y := onStore j st c (across c c' w)
    crossed c l l' (net known j sm c l (answerOf d (hid.mix known) y sm l c)) (net known j sm c l' (answerOf d (hid.mix known) y sm l' c)) =
      (if d.val c' w = 0 then 0 else 1) * (rise c 0 l' - rise c 0 l) := by
  have inj : Injective (G.emb c') := by
    haveI : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
    cases c'
    exacts [V.embeds, G.embP.injective, G.embQ.injective]
  have one {i} (hi : i ∉ G.corrupt) : (d.own (hid.mix known) i).wire c' w 0 = 0 ↔ d.val c' w = 0 := by
    rw [← map_eq_zero_iff _ inj, ← reads, reads_rise d _ fun i hi => z i (full ▸ hi), mul_eq_zero, or_iff_left (rise_ne _ _ (full ▸ hi)),
      map_eq_zero_iff _ inj, map_eq_zero_iff _ (up_injective c')]
  refine (crossed_answers full d hid known _ l l' sm c).trans ?_
  simp only [crossed, formPoint, onStore_at, across, one hl, one hl']
  ring
/-- **Control: a batch that is not ready.** Let a holder answer twice on one summary that reads a wire, under one digest, first while the value is
zero and then after the batch has gone on, with the same named points. The difference of its answers is the new value times a public factor,
whatever the streams are. -/
theorem changed_shows (t : G.Streams) {w : Wire c} (n : G.Sl) (z : d.val c w = 0) (same : ∀ i ∈ G.plus.1, d'.named i c w n = d.named i c w n) :
    let y := onStore j st c (reads c w n)
    answerOf d' t y sm l c - answerOf d t y sm l c = G.emb c (G.up c (d'.val c w)) * rise c n l := by
  simp only [answerOf, add_sub_add_right_eq_sub, formPoint, onStore_at]
  refine (eq_rise ((shares_reads d' t c w n).sub (shares_reads d t c w n)) (fun i hi => ?_) l).trans (by rw [z, map_zero, map_zero, sub_zero])
  rw [reads, reads, show (d'.own t i).wire = d'.named i from wires_mem _ _ hi, show (d.own t i).wire = d.named i from wires_mem _ _ hi,
    same i hi, sub_self]

/-! ## What the test gives -/

variable {y} {m : G.Mem ρ} (adm : m.Admits y)
include adm
theorem lies_formPoint (t : G.Streams) (c : Rg) : Lies (G.ptsK c) Set.univ Γ.f (formPoint d t y · c) := by
  obtain ⟨a, ha, k, e⟩ := adm c
  simp only [formPoint, e]
  refine (lies_forms d.val d.named t ha).add ?_
  choose v hv using fun i => (lies_cells t c i).shares 0
  exact (RobustTools.Lies.of_shares (Shares.sum univ fun i _ => (hv i).mul_const _)).congr fun l _ =>
    (LinearMap.pi_apply_eq_sum_univ k (cells t l c)).symm
/-- **Contrast: degree.** On an admitted summary the answers of all holders lie on one polynomial of degree at most `f` in each ring. -/
theorem admitted_lies (t : G.Streams) (c : Rg) : Lies (G.ptsK c) Set.univ Γ.f (answerOf d t y sm · c) :=
  (lies_formPoint d adm t c).add (RobustTools.Proof.Veil.lies _)
include full in
/-- **Contrast: nothing shows.** Let `f` holders be corrupt. On an admitted summary the combination of two answers follows from the named points and
known streams of the corrupt holders, whatever the values and the hidden streams are. -/
theorem admitted_known (c : Rg) :
    let own (i : G.H) := y.Δ c (store (d.named i) known i, cells known i c)
    let pt (i : G.H) := (G.ptsK c).fill ((G.slotsK c).a 0) G.corrupt 0 own i
    crossed c l l' (net known y.j sm c l (answerOf d (hid.mix known) y sm l c)) (net known y.j sm c l' (answerOf d (hid.mix known) y sm l' c)) =
      crossed c l l' (pt l) (pt l') := by
  intro own pt
  obtain ⟨v, hv⟩ := (lies_formPoint d adm (hid.mix known) c).shares ((G.slotsK c).a 0)
  have k : Sh (G.ptsK c) ((G.slotsK c).a 0) Γ.f pt 0 :=
    (Points.shares_fill ((G.slotsK c).slot 0) _ _ _ _).mono (full ▸ G.plus.2.le)
  have e := eq_rise (hv.sub k) fun i hi => sub_eq_zero.2 (by
    rw [formPoint, own_known full.subset d hid known (full ▸ hi), cells_known hid known (full ▸ hi)]
    exact (Points.fill_mem ((G.slotsK c).slot 0) 0 own (full ▸ hi)).symm)
  rw [crossed_answers full, crossed, crossed, sub_eq_iff_eq_add.1 (e l), sub_eq_iff_eq_add.1 (e l')]
  ring
/-- **Contrast: answers stay.** An answer on an admitted summary does not change if values and named points stay on the key and on the outputs of
batches on which a preparer is ready, under the same streams. -/
theorem admitted_stays (t : G.Streams) (same : ∀ c w, m.Out c w → d'.val c w = d.val c w ∧ ∀ i, d'.named i c w = d.named i c w) :
    answerOf d' t y sm l = answerOf d t y sm l := funext fun c => by
  obtain ⟨a, ha, k, e⟩ := adm c
  simp only [answerOf, formPoint, e]
  congr 2
  exact forms_read ha (d.own t l) (x := (d'.own t l).wire) (x' := (d.own t l).wire) fun w o => funext fun n => by
    simp only [Dealt.own, store, wires, (same c w o).1, (same c w o).2]
end Values

/-! ## The test refuses the three forms -/

section Refused
variable (m : G.Mem ρ) (j : G.H) (st : G.Dg) {c c' : Rg}
/-- The store with all points zero. -/
def blank : G.Store := ⟨0, 0, 0, 0, 0⟩
/-- **Contrast.** The form that multiplies the points of two wires is not admitted. -/
theorem times_refused {w w' : Wire c} (ne : w ≠ w') : ¬ m.Admits (onStore j st c (times c w w')) := fun h => by
  have := forms_add (mem_of_admits h) blank (Pi.single c (Pi.single w 1)) (Pi.single c (Pi.single w' 1))
  simp [times, reads, ne, ne.symm] at this
/-- **Contrast.** The form that reads a point of another ring is not admitted. -/
theorem across_refused (ne : c ≠ c') (w : Wire c') : ¬ m.Admits (onStore j st c (across c c' w)) := fun h => by
  have := forms_read (mem_of_admits h) blank (x := 0) (x' := Pi.single c' 1) fun w _ => by simp [Pi.single_eq_of_ne ne]
  haveI one := (G.emb c').domain_nontrivial
  simp [across] at this
/-- **Contrast.** The form that reads a wire is admitted exactly if this is a wire of the key or an output of a batch on which a preparer is ready. -/
theorem reads_admitted (w : Wire c) (n : G.Sl) : m.Admits (onStore j st c (reads c w n)) ↔ m.Out c w := by
  refine ⟨fun h => by_contra fun o => ?_, fun h => admits_onStore j st (reads_mem h n)⟩
  have := forms_read (mem_of_admits h) blank (x := 0) (x' := Pi.single c (Pi.single w 1)) fun w' k => by
    simp [Pi.single_eq_of_ne fun e : w' = w => o (e ▸ k)]
  simp [reads] at this
/-- **Contrast.** The parties refuse an answer on a summary that is not admitted. -/
theorem unadmitted_refused {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle hash pk)
    (side : G.Side ρ Q R τ) (x : τ) (l : G.H) {y : G.Summary} (h : ¬ m.Admits y) :
    front up oracle hash pk side (.inr (.answer l y)) (m, x) = pure (.refused, m, x) := by
  simp only [front]; exact if_neg fun k => h k.2.2
end Refused
end ExactSeeds.Robust.Witness.Controls
