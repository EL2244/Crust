import RobustTables.Witness.Chain.Played.Join
import RobustTables.Witness.Chain.Met
import RobustTables.Proof.Batches.Numbers
import MoulinTables.Witness.Steady

/-! # An honest batch passes, and then its run for `u` passes on own points

No party is corrupt, and the key passes its test. The script of `Played/Plan` runs in the hosts of `onMessages` and of `lately`. It does not go on to a signature. -/
noncomputable section
namespace RobustTables.Chain.Witness
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra)
open RobustTools.Witness.Batch (Fn begin)
open Firm Firm.Course Batch Played
open RobustTables.Batch.Witness.Run (Choice Host Behind Misses peekPorts peekHost hosts_eq behind_peeks behind_late chains reaches calls_host exists_misses parse_eq)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {R : Y.firm.Course} [Fintype F.R.Slot] [Fintype F.R.R₁]
  {X : Rules F ∅ C'} {c : Choice Y E} {ε : ℝ} {key : Key} {K : F.Dg → Finset Name}

/-- **At each function whose coins meet no node, the batch becomes ready and its run ends with no split.** The honest parties of the batches stand behind the ports, the premises hold, the choice
of the coordinator fits and makes any number of nonces, the set `K` holds attempts that it makes, and the key passes its test. All preparers pass on their own points with `K` and the true
`e_u`, unless the check of the run folds and a coin meets a node. If the check ring has 16 residues or more, some end is such a pass. -/
theorem run_passes_at {Q : Type} {A : Q → Type} {W : Ports E Q A} {h : Host E A} (b : Behind X W h) (T : Tied E R X ε) (fits : c.Fits X)
    (hk : KeyTest key.2) (hK : ∀ rid, ↑(K rid) ⊆ made Y c.o rid) {g : Fn E} (miss : Misses (c.prog X) g) (N late code υ ν w t k o t₀) :
    let ends := (fixed g ((played X N late W code key υ ν w t (script (R := R) X c code K k o)).serve h (begin t₀))).support
    (∀ r ∈ ends, Done C' key (Y.lot r.1.1 c.o.crew) (K r.1.1) (made Y c.o r.1.1) r.1.2) ∧
      (16 ≤ R.least → ∃ r ∈ ends, ¬ r.1.2.split ∧ Passed C' key (Y.lot r.1.1 c.o.crew) (K r.1.1) (made Y c.o r.1.1) r.1.2) :=
  ⟨script_ends b T fits hk hK miss ν w t t₀, fun wide => script_passes b T fits hk hK wide miss ν w t t₀⟩
/-- **The same over random oracles,** in the hosts of `onMessages` and of `lately`, but for a chance of `15/k` for each ring and each call of the chain of the batch. -/
theorem run_passes (T : Tied E R X ε) (fits : c.Fits X) (hk : KeyTest key.2)
    (hK : ∀ rid, ↑(K rid) ⊆ made Y c.o rid) (wide : 16 ≤ E.least) (N code υ ν w t k o) :
    let δ := ((c.prog X).last * (#c.o.crew + 1) : ℕ) * ∑ y, 15 / (residues ((F.setting ∅ C').ring y).Λ : ℝ≥0∞)
    let S := script (R := R) X c code K k o; let fails (r : F.Dg × Hall R) := ind (¬ Done C' key (Y.lot r.1 c.o.crew) (K r.1) (made Y c.o r.1) r.2)
    mean (withPeeks E X.profile (played X N false peekPorts code key υ ν w t S)) fails ≤ δ ∧
    mean (E.real X.profile (played X N true ⟨call, fun _ _ => pure none⟩ code key υ ν w t S)) fails ≤ δ := by
  have post (j n) (z : Post E) : chains (.inr (z.ask j n)) = reaches (Y := Y) (.inr (.post j n z)) := by cases z <;> rfl
  constructor
  · rw [(hosts_eq E X.profile).1, mean_bind]
    refine mean_le _ fun t₀ _ => script_chance (behind_peeks X) T fits hk hK wide (m := Sum.elim chains fun _ => false)
      ⟨fun _ => Calls.call _, fun _ _ => Calls.call _, fun _ => Calls.call _, fun _ _ => Calls.call _, fun j n z => post j n z ▸ Calls.call _, fun _ _ => Calls.call _,
        fun _ _ => Calls.call _⟩ (fun z e => ?_) ν w t t₀
    rcases z with z | z
    exacts [calls_host z e, trivial]
  · rw [(hosts_eq E X.profile).2, mean_bind]
    exact mean_le _ fun t₀ _ => script_chance (behind_late X) T fits hk hK wide (m := chains)
      ⟨fun _ => Calls.call _, fun _ _ => Calls.call _, fun _ => Calls.call _, fun _ _ => Calls.call _, fun j n z => post j n z ▸ Calls.call _, fun _ _ => Calls.call _,
        fun _ _ => trivial⟩ calls_host ν w t t₀

/-- Rules that take a request give a choice that fits, for all that an adversary names. -/
theorem Takes.choice {κ} (s : Takes κ E X) {o : Request F} (fits : o.Fits) (allowed : Allowed κ o) (named known) (marks : E.Marks) (beside : Beside Y) :
    ∃ ask write back, Choice.Fits X ⟨o, ask, write, back, named, known, marks, beside⟩ := by
  choose! ask ha using fun o h => (s.requests o).2 h
  choose write hw using s.replies
  obtain ⟨back, hb⟩ := (s.packs o).2
  exact ⟨ask, write, back, fun ν => ha _ ⟨fits, allowed⟩, (s.panels o).2.2.2, fun r m n => ⟨(hw m n).1 _ r, (hw m n).2⟩, hb⟩
set_option exponentiation.threshold 300 in
/-- **On the rows.** Among at most 25 holders, on a row that meets `ChainMet`, take a request that fits, with any counts, among `2f + κ` or more preparers. It has a coordinator under
which the batch becomes ready and its run ends with no split, on messages, but for a chance of `2^-239`. If all holders prepare, this end is a pass of all. For each such request some
function for the hashes of batches has an end that is a pass of all preparers. -/
theorem run_passes_on_rows {d κ} (m : ChainMet p d F Y R κ) (hN : p.N ≤ 25) (C' : Sets p.Party p.f) :
    ∃ (E : Extra (F.setting ∅ C')) (X : Rules F ∅ C'), Tied E R X (bits 256) ∧ ∀ o : Request F, o.Fits → 2 * p.f + κ ≤ #o.crew →
      ∀ named known marks beside, ∃ ask write back, let c : Choice Y E := ⟨o, ask, write, back, named, known, marks, beside⟩
        ∀ (key : Key) (K : F.Dg → Finset Name) N code υ ν w t k o', KeyTest key.2 → (∀ rid, ↑(K rid) ⊆ made Y o rid) →
          let P := played X N false peekPorts code key υ ν w t (script (R := R) X c code K k o')
          mean (withPeeks E X.profile P) (fun r => ind (¬ Done C' key (Y.lot r.1 o.crew) (K r.1) (made Y o r.1) r.2)) ≤ 1 / 2 ^ 239 ∧
          (o.crew = univ → mean (withPeeks E X.profile P) (fun r => ind (r.2.split ∨ ¬ Passed C' key (Y.lot r.1 o.crew) (K r.1) (made Y o r.1) r.2)) ≤ 1 / 2 ^ 239) ∧
          ∃ g : Fn E, ∀ t₀, ∃ r ∈ (fixed g (P.serve (peekHost X.profile) (begin t₀))).support,
            ¬ r.1.2.split ∧ Passed C' key (Y.lot r.1.1 o.crew) (K r.1.1) (made Y o r.1.1) r.1.2 := by
  obtain ⟨_, all⟩ := m.tied
  obtain ⟨E, X, -, s, T⟩ := all ∅ C' (empty_subset _)
  have J := T.joined
  refine ⟨E, X, T, fun o fits many named known marks beside => ?_⟩
  obtain ⟨ask, write, back, ch⟩ := s.choice fits (.inr many) named known marks beside
  refine ⟨ask, write, back, fun key K N code υ ν w t k o' hk hK => ?_⟩
  have wide : 16 ≤ E.least := s.sizes.2.2.symm ▸ by norm_num
  have le : (((o.program (X.layout o)).last * (#o.crew + 1) : ℕ) : ℝ≥0∞) * ∑ y, 15 / (residues ((F.setting ∅ C').ring y).Λ : ℝ≥0∞) ≤ 1 / 2 ^ 239 := by
    have high : (o.program (X.layout o)).height ≤ 13 := Finset.sup_le fun y _ => ((J.rules o fits).2.2.2.2.1 y).1.trans m.levels.1.le
    have deep : (o.program (X.layout o)).depth ≤ 72 := m.levels.2.2.2
    have last : (o.program (X.layout o)).last ≤ 86 := max_le (by unfold Program.closing; split_ifs <;> omega) (show F.depth + 0 ≤ 86 from deep.trans (by norm_num))
    have many : #o.crew + 1 ≤ 26 := Nat.succ_le_succ ((card_le_univ _).trans ((Fintype.card_fin _).trans_le hN))
    have each (y) : 15 / (residues ((F.setting ∅ C').ring y).Λ : ℝ≥0∞) ≤ 15 / 2 ^ 256 :=
      ENNReal.div_le_div_left (by exact_mod_cast s.sizes.2.2.ge.trans (J.fields.2 y)) _
    have two : ∑ y, 15 / (residues ((F.setting ∅ C').ring y).Λ : ℝ≥0∞) ≤ 15 / 2 ^ 256 + 15 / 2 ^ 256 + 15 / 2 ^ 256 :=
      (Batch.Numbers.sum_rings _).trans_le (add_le_add_three (each _) (each _) (each _))
    refine (mul_le_mul' (Nat.cast_le.2 (Nat.mul_le_mul last many)) two).trans ?_
    rw [← ENNReal.add_div, ← ENNReal.add_div, ← mul_div_assoc, show (2 : ℝ≥0∞) ^ 256 = 2 ^ 17 * 2 ^ 239 by rw [← pow_add], ← ENNReal.mul_div_mul_left 1 (2 ^ 239) (c := 2 ^ 17) (by simp) (by simp)]
    exact ENNReal.div_le_div_right (by norm_num) _
  have done := (run_passes T ch hk hK wide N code υ ν w t k o').1.trans le
  refine ⟨done, fun whole => le_trans (mean_ind_mono _ fun r _ no z => ?_) done, ?_⟩
  · have flat : R.blocks (Y.lot r.1 o.crew) = none := by
      rw [m.folds, (J.names.lots r.1 _ fits.2.1).1, whole, card_univ, Fintype.card_fin, m.ok.holders.1, if_neg (lt_irrefl _)]
    exact no.elim z.1 fun n => n (z.2.resolve_right fun y => y.1 flat)
  · obtain ⟨g, miss⟩ := exists_misses (E := E) ((programGood p F ∅ C' X J.frame J.rules J.fine.ok.holders.2.1.ge).1.good _ _ (parse_eq ch o.salt)).1.shape.fair
      fun y => wide.trans (J.fields.2 y)
    exact ⟨g, fun t₀ => script_passes (behind_peeks X) T ch hk hK (m.least.1.symm ▸ by norm_num) miss ν w t t₀⟩
/-- **These premises are met** among 4 holders beside 1 and among 25 beside 8, with a stock key, for each number `κ` of slots, each set of `2f + κ` or more preparers and all
counts up to 128 with a nonce, such as 36 attempts beside 128 kits. -/
theorem run_passes_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∀ κ, 1 ≤ κ → κ ≤ x.2.1 + 1 →
    ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) (R : Y.firm.Course) (_ : Fintype F.R.Slot) (_ : Fintype F.R.R₁) (key : Key) (_ : Sets p.Party p.f),
      (p.N, p.f, p.T₁, p.T₂, Y.digits) = x ∧ ChainMet p d F Y R κ ∧ p.N ≤ 25 ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧
        ∀ S : Finset p.Party, 2 * p.f + κ ≤ #S → ∀ n k c, 0 < n → n ≤ 128 → k ≤ 128 → c ≤ 128 →
          ∃ o : Request F, o.Fits ∧ o.crew = S ∧ (o.nonces, o.kits, o.coins) = (n, k, c) := fun x hx κ low top => by
  obtain ⟨p, d, F, Y, R, i, k, e, m⟩ := chain_met x hx κ low top
  obtain ⟨s, hs, hk, -⟩ := MoulinTables.Witness.stock_key
  obtain ⟨C', -⟩ := m.sets ∅ (Nat.zero_le _)
  refine ⟨p, d, F, Y, R, i, k, (0, s), C', e, m, ?_, hs, hk, fun S many n k c pos hn hk' hc => ⟨⟨⟨n, k, c, fun _ => Classical.arbitrary _⟩, S⟩,
    ⟨⟨hn.trans m.sized.most.ge, hk'.trans m.sized.most.ge, hc.trans m.sized.most.ge⟩, m.ok.holders.2.1.trans_le (show _ ≤ #S by omega), .inl pos⟩, rfl, rfl⟩⟩
  subst e
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega

end RobustTables.Chain.Witness
