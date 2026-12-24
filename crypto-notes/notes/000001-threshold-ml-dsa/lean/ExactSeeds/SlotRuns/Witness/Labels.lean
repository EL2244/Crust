import ExactSeeds.SlotRuns.Witness.LabelsRun
import ExactSeeds.SlotRuns.Witness.LabelsIdeal
import ExactSeeds.SlotRuns.Proof.Premises
import ExactSeeds.SlotRuns.Proof.Top
import ExactSeeds.SlotRuns.Proof.TopFigures
import Common.Tools.Challenge
/-! # Control in the game: the attempt in the labels of masks

Three honest holders run two attempts of one batch through Top and Fetch, in any slots and with Fetch under pads. If the labels of masks do
not name the attempt, the masks cancel in the difference of the two sums at each place of Fetch. What is left is an entry of `c s₂` or zero,
less an entry of `c' s₂` or zero, so it is small. Against the simulator it is small by chance only. So the coordinator alone tells the changed
game from the simulator, and the claim `Realizes` fails for such parties. The control is on the simulator of the statement, and says nothing on
other simulators or on a packed Fetch. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open Shares.Witness (leaves_bind three three_valid Rows)
open Shares.Witness.Choices (Within)

/-- The residues modulo `p` of the integers from `-n` to `n`. -/
def small (n : ℕ) : Finset Fp := (Icc (-n : ℤ) n).image Int.cast
theorem card_small (n : ℕ) : #(small n) ≤ 2 * n + 1 := card_image_le.trans (by rw [Int.card_Icc]; omega)
theorem small_zero : small 0 = {0} := by simp [small]
/-- The tables whose entries are all such residues. -/
def smallRows (σ : Slots) (n : ℕ) : Finset (Rows σ) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => small n
theorem share_small (σ : Slots) (n : ℕ) : ((#(smallRows σ n) : ENNReal) / Fintype.card (Rows σ)).toReal ≤
    ((2 * n + 1) / 1021) ^ (24 * σ.low.slots) := by
  have c : (#(small n) : ℝ) ≤ 2 * n + 1 := by exact_mod_cast card_small n
  have e : #(smallRows σ n) = #(small n) ^ (24 * σ.low.slots) := by
    rw [smallRows, Fintype.card_piFinset_const, Fintype.card_piFinset_const, ← pow_mul]; rfl
  have e' : Fintype.card (Rows σ) = 1021 ^ (24 * σ.low.slots) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]; rfl
  rw [e, e', ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_pow]
  push_cast; gcongr
/-- A program whose results all meet `P` does so with chance one. -/
theorem mean_leaves {Q α : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (E : Env Q R) :
    mean (E.law p) (fun y => ind (P y)) = 1 :=
  le_antisymm (mean_ind_le_one ..) ((E.mean_law ..).symm ▸ le_mean _ fun s _ => le_mean _ fun r hr => (ind_pos (lawWith_leaves h s r hr)).ge)

section Forms
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {A : Mat} {key : Pair} {held : Held ρ} {η : ℕ}
/-- A test slot whose vector `b` has one entry 1 at most fetches an entry of `c s₂`, or zero. -/
theorem form_small (short : size key.2 ≤ η) (named : G.H → G.Wires) (s : G.Seen) (j : Fin (Γ.σ.count .low)) (h : ℕ)
    (b : ∃ o, (held.slot s.name .low j).b = unit o) (c : ∃ o, s.c = sampleInBall o) :
    ∃ v : ℤ, |v| ≤ 49 * η ∧ Dealt.form ⟨Wire.value A key held, named⟩ s ⟨.low, j⟩ h = v := by
  obtain ⟨o, b⟩ := b
  obtain ⟨y, c⟩ := c
  by_cases i : ∃ ι < 64, o = some ι
  · obtain ⟨ι, i, rfl⟩ := i
    rw [form_key named s j h i b, entry, c]
    split_ifs
    · exact ⟨_, by exact_mod_cast size_le_iff_abs.1 (size_scale_challenge_int y short) _, rfl⟩
    · exact ⟨0, by positivity, Int.cast_zero.symm⟩
  · have e : Dealt.form ⟨Wire.value A key held, named⟩ s ⟨.low, j⟩ h =
        ∑ n ∈ range 64, (held.slot s.name .low j).b n * pick (scale s.c fun k => (key.2 k : Fp)) 64 h n := rfl
    refine ⟨0, by positivity, ?_⟩
    rw [e, b, Int.cast_zero]
    exact sum_eq_zero fun n hn => by rw [unit, if_neg fun e => i ⟨n, mem_range.1 hn, e⟩, zero_mul]
end Forms

namespace Picks
variable {σ : Slots} {G : Engine (three σ)} {ρ : Rule} (x : Picks G ρ) (H : Bytes → Out) (E : Rho → Mat) {cap : ℕ} (a : Rho × Mat)
  {s : Pair} {η : ℕ}
/-- **The changed game.** Let `s₂` have size at most `η`. Whatever the slots, the streams, the draws and the oracle are, the program gets all
messages, and each difference is the residue of an integer of size at most `98 η`. If `s₂` is zero, each difference is zero. -/
theorem twin_dropped (V : Padded G) (l : 2 ≤ G.most) (cp : 2 ≤ cap) (short : size s.2 ≤ η) :
    Leaves (fun y => Within (smallRows σ (98 * η)) y.1) (onReading unlabelled ρ (.plain H E) ∅ cap a s (x.twin (.plain H E))) := by
  refine fun hid => leaves_bind (k := fun y => pure _) (x.twin_runs unlabelled H E a s hid l cp) ?_
  rintro y ⟨named, known, v, ⟨⟨w, view⟩, sub, req, batch, seen⟩, hot, e⟩
  refine ⟨_, Fintype.mem_piFinset.2 fun j => Fintype.mem_piFinset.2 fun h => ?_, e⟩
  have holds (b : Fin G.most) (lt : b.val < 2) : v.Holds (image a.2 s) b (fetchAt j h) :=
    holds_fetch rfl view sub (by rw [req]; exact lt) rfl
  have all : 2 * (three σ).f < #v.req.O := by rw [req]; simp [both]
  have sum (b : ℕ) (lt : b < 2) (d t) : Msg.on (∑ i, (speech a.2 (image a.2 s) d t v i).1) b (fetchAt j h) =
      heard a.2 (image a.2 s) d t v ⟨b, by omega⟩ (fetchAt j h) := by
    have e : v.senders (image a.2 s) b (fetchAt j h) = univ := (senders_fetch (holds ⟨b, by omega⟩ lt)).trans (by rw [req]; rfl)
    rw [Msg.on, dif_pos (by omega), heard, e, Finset.sum_apply, Finset.sum_apply]
  have form (b : ℕ) (lt : b < 2) := form_small (A := a.2) (held := y.2.2.values) short named (v.seen b) j h
    (by rw [(seen b lt).1]; exact hot ..) (seen b lt).2
  obtain ⟨z₀, b₀, e₀⟩ := form 0 (by omega)
  obtain ⟨z₁, b₁, e₁⟩ := form 1 (by omega)
  rw [gap, sum 0 (by omega), sum 1 (by omega), labels_dropped (V j h) (holds _ (by simp)) (holds _ (by simp)) all all batch, e₀, e₁,
    ← Int.cast_sub]
  refine mem_image_of_mem _ (mem_Icc.2 (abs_le.1 ((abs_sub z₀ z₁).trans ?_)))
  push_cast; omega
/-- **Control.** With no attempt in the labels of masks, the program tells the parties from the simulator over the ideal engine. -/
theorem twin_apart (V : Padded G) (l : 2 ≤ G.most) (cp : 2 ≤ cap) (short : size s.2 ≤ η) :
    let W : World := .plain H E
    1 - ((196 * η + 1) / 1021 : ℝ) ^ (24 * σ.low.slots) ≤ statDist (W.env.law (onReading unlabelled ρ W ∅ cap a s (x.twin W)))
      (W.env.law (onValues ρ W ∅ cap a s (G.simulated ρ W ∅ (a, image a.2 s) (x.twin W)))) := by
  intro W
  refine le_trans ?_ ((le_abs_self _).trans (abs_mean_sub_le _ _ (φ := fun y => ind (Within (smallRows σ (98 * η)) y.1)) fun _ => ind_le_one _))
  rw [mean_leaves (x.twin_dropped H E a V l cp short), ENNReal.toReal_one]
  refine sub_le_sub_left ((ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by simp)) (x.twin_ideal W l V ∅ cap a s _)).trans
    ((share_small σ _).trans_eq ?_)) 1
  push_cast; ring
/-- **Under a key with `s₂ = 0`** the distance is at least `1 - 1/1021`, for all numbers of test slots. -/
theorem twin_apart_zero (V : Padded G) (l : 2 ≤ G.most) (cp : 2 ≤ cap) (zero : s.2 = 0) :
    let W : World := .plain H E
    1 - 1 / 1021 ≤ statDist (W.env.law (onReading unlabelled ρ W ∅ cap a s (x.twin W)))
      (W.env.law (onValues ρ W ∅ cap a s (G.simulated ρ W ∅ (a, image a.2 s) (x.twin W)))) := by
  refine le_trans (sub_le_sub_left ?_ 1) (x.twin_apart H E a (η := 0) V l cp (by simp [zero, size]))
  rw [Nat.cast_zero, mul_zero, zero_add]
  exact pow_le_of_le_one (by norm_num) (by norm_num) (by have := σ.low.pos; omega)
/-- **Contrast.** With the attempt in the labels the program is within `bound` of the simulator, and the simulator leaves it without a
result with at most this chance. So the control does not rest on a refusal. -/
theorem twin_kept {k : ℕ} (F : G.Fits ∅ k) (l : 2 ≤ G.most) (cp : 2 ≤ cap) (s : Pair) :
    let W : World := .plain H E
    let ideal := W.env.law (onValues ρ W ∅ cap a s (G.simulated ρ W ∅ (a, image a.2 s) (x.twin W)))
    statDist (W.env.law (G.onShares ρ W ∅ cap a s (x.twin W))) ideal ≤ G.bound ⟨0, 6, 1, 0, 0⟩ k ∧
      1 - G.bound ⟨0, 6, 1, 0, 0⟩ k ≤ (mean ideal fun y => ind (y.1 ≠ none)).toReal := by
  intro W ideal
  have near := Proof.realizes H E _ G ρ ∅ cap k a s _ (x.twin W) _ F (x.twin_counts W)
  have some : Leaves (fun y => y.1 ≠ none) (G.onShares ρ W ∅ cap a s (x.twin W)) := by
    rw [← onReading_id]
    exact fun hid => leaves_bind (k := fun y => pure _) (x.twin_runs id H E a s hid l cp) fun y ⟨_, _, _, _, _, e⟩ n => nomatch e.symm.trans n
  have := (le_abs_self _).trans ((abs_mean_sub_le _ _ (φ := fun y => ind (y.1 ≠ none)) fun _ => ind_le_one _).trans near)
  rw [mean_leaves some, ENNReal.toReal_one] at this
  exact ⟨near, by linarith⟩
end Picks

set_option exponentiation.threshold 700 in
/-- **The control at the sizes of the design.** Among three honest holders, on any number of slots up to 253, there is an engine at the sizes of
the design that meets all premises, admits all layouts, packs no place and has short verdicts if `brief` is set. On it the program keeps to
counts at which `bound` is under `2⁻¹²³`, or `2⁻⁸⁷` with `brief`. In any slots and for each key whose `s₂` has size at most 4 the changed game is at
distance at least `1 - 2⁻²³⁶` from the simulator. -/
theorem labels_met (κ : ℕ) (pos : 1 ≤ κ) (few : κ ≤ 253) (brief : Bool) : ∃ G : Engine (three design), G.Fits ∅ (least brief) ∧ G.Sized ∧
    G.kappa = κ ∧ (∀ L, G.admits L) ∧ (∀ c y, ¬ G.packs c y) ∧
    (brief → Fintype.card (G.Vd .two) = 2 ^ 160 ∧ Fintype.card (G.Vd .short) = 1021 ^ 16 ∧ Fintype.card (G.Vd .long) = q ^ 7) ∧
    G.bound ⟨0, 6, 1, 0, 0⟩ (least brief) < 1 / 2 ^ margin brief ∧
    ∀ (ρ : Rule) (x : Picks G ρ) (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat) (s : Pair), size s.2 ≤ 4 →
      let W : World := .plain H E
      Counts.Bound ⟨0, 6, 1, 0, 0⟩ (x.twin W) ∧ 1 - 1 / 2 ^ 236 ≤ statDist (W.env.law (onReading unlabelled ρ W ∅ 2 a s (x.twin W)))
        (W.env.law (onValues ρ W ∅ 2 a s (G.simulated ρ W ∅ (a, image a.2 s) (x.twin W)))) := by
  obtain ⟨G, z, most, -, -, two, -, -, -, all, -, packs, -, cut, fits⟩ := Proof.premisesMet (three design) κ false false false brief
    (three_valid _) rfl pos (by change 3 + κ ≤ 256; omega) nofun nofun
  obtain ⟨U, fits⟩ := fits ∅ (by simp)
  have z' : ({ G with plus := U } : Engine (three design)).Sized := ⟨z.two, z.short, z.long, z.digest, z.mac, z.most⟩
  have free (c y) : ¬ G.packs c y := fun p => Bool.false_ne_true ((packs c y).1 p).1
  refine ⟨_, fits, z', two, all, free, cut, Proof.runsBound _ _ _ brief z' (by decide) (by decide) (Nat.zero_le _) (by decide),
    fun ρ x H E a s short => ⟨x.twin_counts _, ?_⟩⟩
  refine le_trans (sub_le_sub_left ?_ 1) (x.twin_apart H E a (fun _ _ => free _ _) (most ▸ by norm_num : 2 ≤ G.most) le_rfl short)
  rw [show design.low.slots = 26 from rfl]; norm_num
/-- **`Realizes` fails if the labels of masks do not name the attempt.** -/
theorem realizes_needs_labels : ¬ RealizesReading fun _ => unlabelled := fun claim => by
  obtain ⟨G, fits, -, -, -, -, -, bound, far⟩ := labels_met 2 (by decide) (by decide) false
  let ρ : Rule := ⟨Unit, Unit, fun _ _ => .pure (), fun _ _ _ _ => (none, none), fun _ _ _ _ _ => 0⟩
  let x : Picks G ρ := ⟨Classical.arbitrary _, 0, 0, [], (), 0, 0, ⟨[], []⟩⟩
  obtain ⟨counts, apart⟩ := far ρ x 0 0 0 0 (by simp [size])
  have := (apart.trans (claim 0 0 _ G ρ ∅ 2 _ 0 0 _ _ _ fits counts)).trans_lt bound
  norm_num [margin] at this
end ExactSeeds.SlotRuns.Witness
