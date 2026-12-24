import RobustTables.Witness.Batches.Run.Rounds
import RobustTables.Witness.Batches.Run.Chance
import RobustTables.Witness.Batches.Met
import RobustTables.Witness.Batches.Honest
import RobustTables.Proof.Batches.Program
import RobustTables.Proof.Batches.Numbers

/-! # An honest batch passes on messages

No party is corrupt, and the key passes its test. The coordinator of `Run/Plan` runs one batch in the hosts of `onMessages` and of `lately`. All preparers then lock, become ready and
take their results, unless a coin of the check meets a node. The run stops there. Its end (`Collected`) is read on stages and on names of items, not on points or takers, and no later step
(a pass, Commit, an audit, a signature or an opening) is played. -/
noncomputable section
namespace RobustTables.Batch.Witness
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra)
open RobustTools.Witness.Batch (Fn Sure host begin sure_map)
open Run
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {X : Rules F ∅ C'} {Q : Type} {A : Q → Type}
  {W : Ports E Q A} {h : Host E A} {c : Choice Y E} {ε : ℝ} {key : Key}

/-- The game runs its player on the holders `turns`. -/
theorem play_eq (N ν late) (P : KeyShown → Player Y E (Bytes × Sig)) : play X N ν late W P = aside (Inner.law ν) (do
    let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → Finset p.Party → F.Rounds))
    let (y, s) ← (P w).serve (turns X N late W key υ) {}
    (Firm.forged key s.held.desk.book y).via hashed) := by
  unfold play; congr; funext key; congr; funext w; congr; funext υ; congr; funext x s; cases x <;> rfl
/-- **At each function whose coins meet no node, all preparers take their results.** The honest parties of the batches stand behind the ports, no party is corrupt, the premises of the
claims hold, the choice of the coordinator fits, and the key passes its test. The claim holds for all hidden and known streams, and the other oracles are random. -/
theorem collects_at (b : Behind X W h) (J : Joined Y E X ε) (fits : c.Fits X) (hk : KeyTest key.2) {g : Fn E} (miss : Misses (c.prog X) g) (N late υ ν t) :
    ∀ r ∈ (fixed g ((played X N late W key υ ν (coordinator X c)).serve h (begin t))).support, Collected c r.1 :=
  sure_ends ((goes_coordinator b fits miss programGood J hk).sure (Inner.law ν))
theorem collects_behind (b : Behind X W h) (J : Joined Y E X ε) (fits : c.Fits X) (hk : KeyTest key.2) (wide : 16 ≤ E.least) {o : Q → Bool}
    (ports : Leaves.Passes W o (reaches (Y := Y))) (calls : ∀ z e, (h z e).Calls chained' (o z).toNat) (N late υ ν t) :
    mean ((E.beside (F.setting ∅ C').oracle).law (Prod.fst <$> (played X N late W key υ ν (coordinator X c)).serve h (begin t))) (fun r => ind (¬ Collected c r)) ≤
      ((c.prog X).last * (#c.o.crew + 1) : ℕ) * ∑ y, 15 / (residues ((F.setting ∅ C').ring y).Λ : ℝ≥0∞) := by
  have fair := ((programGood p F ∅ C' X J.frame J.rules J.fine.ok.holders.2.1.ge).1.good _ _ (parse_eq fits c.o.salt)).1.shape.fair
  obtain ⟨g₀, miss⟩ := exists_misses (E := E) fair fun y => wide.trans (J.fields.2 y)
  have count : ((played X N late W key υ ν (coordinator X c)).serve h (begin t)).Calls chained' ((c.prog X).last * (#c.o.crew + 1)) := by
    have inner : ((coordinator X c).serve (turns X N late W key υ) {}).Calls (Leaves.inCode o) (1 * ((c.prog X).last * (#c.o.crew + 1))) := by
      refine Calls.serve (o := reaches) ?_ calls_coordinator _
      rintro (z | x) s
      · exact (Leaves.calls_hashed ..).map
      · rw [one_mul]; exact Leaves.calls_turn X N late key ports υ x s
    have outer := Calls.serve (k := 1) (o := o) (o' := chained') (h := h) (fun z e => (one_mul (o z).toNat).symm ▸ calls z e) (Leaves.calls_aside (Inner.law ν) inner) (begin t)
    rwa [one_mul, one_mul] at outer
  rw [Env.mean_law]
  refine ((mean_map ..).trans (mean_pure ..)).le.trans (le_trans (mean_ind_mono _ fun r hr no => by_contra fun z => no ?_) (struck_le fair count.map))
  exact sure_off miss (fun g m => sure_map.2 ((goes_coordinator b fits m programGood J hk).sure (Inner.law ν))) r hr z
/-- **An honest batch passes on messages.** No party is corrupt, the premises of the claims hold with residue fields of 16 elements or more, the choice of the coordinator fits, and the key
passes its test. In the hosts of `onMessages` and of `lately`, with random oracles, some preparer fails to take its result with chance at most `15/k` for each ring and each call of the chain. -/
theorem collects (J : Joined Y E X ε) (fits : c.Fits X) (hk : KeyTest key.2) (wide : 16 ≤ E.least) (N υ ν) :
    let δ := ((c.prog X).last * (#c.o.crew + 1) : ℕ) * ∑ y, 15 / (residues ((F.setting ∅ C').ring y).Λ : ℝ≥0∞)
    mean (withPeeks E X.profile (played X N false peekPorts key υ ν (coordinator X c))) (fun r => ind (¬ Collected c r)) ≤ δ ∧
    mean (E.real X.profile (played X N true ⟨call, fun _ _ => pure none⟩ key υ ν (coordinator X c))) (fun r => ind (¬ Collected c r)) ≤ δ := by
  have post (j n) (z : Post E) : chains (.inr (z.ask j n)) = reaches (Y := Y) (.inr (.post j n z)) := by cases z <;> rfl
  constructor
  · rw [(hosts_eq E X.profile).1, mean_bind]
    refine mean_le _ fun t _ => collects_behind (behind_peeks X) J fits hk wide (o := Sum.elim chains fun _ => false)
      ⟨fun _ => Calls.call _, fun _ _ => Calls.call _, fun _ => Calls.call _, fun _ _ => Calls.call _, fun j n z => post j n z ▸ Calls.call _, fun _ _ => Calls.call _,
        fun _ _ => Calls.call _⟩ (fun z e => ?_) N _ υ ν t
    rcases z with z | z
    exacts [calls_host z e, trivial]
  · rw [(hosts_eq E X.profile).2, mean_bind]
    exact mean_le _ fun t _ => collects_behind (behind_late X) J fits hk wide (o := chains)
      ⟨fun _ => Calls.call _, fun _ _ => Calls.call _, fun _ => Calls.call _, fun _ _ => Calls.call _, fun j n z => post j n z ▸ Calls.call _, fun _ _ => Calls.call _,
        fun _ _ => trivial⟩ calls_host N _ υ ν t

/-- **An honest batch passes on the functionality.** No party is corrupt, the frame and the rules are in bounds, and the request is read back from its string under all salts. Then each
preparer gets a result with the one digest, for each function in place of the hash and all hidden and known streams. -/
theorem batch_passes (ok : F.Ok) (rules : X.Ok) (hT : 2 * p.f + 1 ≤ p.T) (o : Request F) (write known d t hash)
    (reads : ∀ ν, X.request (write { o with salt := ν }) = some { o with salt := ν }) :
    ∀ r ∈ (lawWith (MoulinCores.Run.Honest.host X.profile matching hash) (honest X o write known d) (first t)).support, ∀ j ∈ o.crew, ∃ out ∈ r.1 j, out.digest = d :=
  batch_passes_of programGood ok rules hT o write known d t reads

/-- Rules that serve give a choice that fits, for each request that fits and all that an adversary names. -/
theorem Serves.choice (s : Serves E X) {o : Request F} (fits : o.Fits) (named known) (marks : E.Marks) (beside : Beside Y) :
    ∃ ask write back, Choice.Fits X ⟨o, ask, write, back, named, known, marks, beside⟩ := by
  choose! ask ha using s.requests
  choose write hw using s.replies
  obtain ⟨back, hb⟩ := (s.packs o).2
  exact ⟨ask, write, back, fun ν => ha _ fits, (s.panels o).2.2.2, fun r m n => ⟨(hw m n).1 _ r, (hw m n).2⟩, hb⟩
set_option exponentiation.threshold 300 in
/-- **On the rows.** Among at most 25 holders, on a row that meets `Met`, each request that fits has a coordinator under which all its preparers take their results, on messages and with
leaves set late, but for a chance of `2^-239`. No party is corrupt, and the key passes its test. -/
theorem collects_on_rows {d} (m : Met p d F Y) (hN : p.N ≤ 25) (C' : Sets p.Party p.f) : ∃ (E : Extra (F.setting ∅ C')) (X : Rules F ∅ C'), Joined Y E X (bits 256) ∧
    ∀ o : Request F, o.Fits → ∀ named known marks beside, ∃ ask write back, let c : Choice Y E := ⟨o, ask, write, back, named, known, marks, beside⟩
      ∀ (key : Key) N υ ν, KeyTest key.2 →
        mean (withPeeks E X.profile (played X N false peekPorts key υ ν (coordinator X c))) (fun r => ind (¬ Collected c r)) ≤ 1 / 2 ^ 239 ∧
        mean (E.real X.profile (played X N true ⟨call, fun _ _ => pure none⟩ key υ ν (coordinator X c))) (fun r => ind (¬ Collected c r)) ≤ 1 / 2 ^ 239 := by
  obtain ⟨_, all⟩ := m.joined
  obtain ⟨E, X, -, s, J⟩ := all ∅ C' (empty_subset _)
  refine ⟨E, X, J, fun o fits named known marks beside => ?_⟩
  obtain ⟨ask, write, back, ch⟩ := s.choice fits named known marks beside
  refine ⟨ask, write, back, fun key N υ ν hk => ?_⟩
  have le : (((o.program (X.layout o)).last * (#o.crew + 1) : ℕ) : ℝ≥0∞) * ∑ y, 15 / (residues ((F.setting ∅ C').ring y).Λ : ℝ≥0∞) ≤ 1 / 2 ^ 239 := by
    have high : (o.program (X.layout o)).height ≤ 13 := Finset.sup_le fun y _ => ((J.rules o fits).2.2.2.2.1 y).1.trans m.levels.1.le
    have deep : (o.program (X.layout o)).depth ≤ 72 := m.levels.2.2.2
    have last : (o.program (X.layout o)).last ≤ 86 := max_le (by unfold Program.closing; split_ifs <;> omega) (show F.depth + 0 ≤ 86 from deep.trans (by norm_num))
    have many : #o.crew + 1 ≤ 26 := Nat.succ_le_succ ((card_le_univ _).trans ((Fintype.card_fin _).trans_le hN))
    have each (y) : 15 / (residues ((F.setting ∅ C').ring y).Λ : ℝ≥0∞) ≤ 15 / 2 ^ 256 :=
      ENNReal.div_le_div_left (by exact_mod_cast s.sizes.2.2.ge.trans (J.fields.2 y)) _
    have two : ∑ y, 15 / (residues ((F.setting ∅ C').ring y).Λ : ℝ≥0∞) ≤ 15 / 2 ^ 256 + 15 / 2 ^ 256 + 15 / 2 ^ 256 :=
      (Numbers.sum_rings _).trans_le (add_le_add_three (each _) (each _) (each _))
    refine (mul_le_mul' (Nat.cast_le.2 (Nat.mul_le_mul last many)) two).trans ?_
    rw [← ENNReal.add_div, ← ENNReal.add_div, ← mul_div_assoc, show (2 : ℝ≥0∞) ^ 256 = 2 ^ 17 * 2 ^ 239 by rw [← pow_add], ← ENNReal.mul_div_mul_left 1 (2 ^ 239) (c := 2 ^ 17) (by simp) (by simp)]
    exact ENNReal.div_le_div_right (by norm_num) _
  exact (collects J ch hk (s.sizes.2.2.symm ▸ by norm_num) N υ ν).imp (·.trans le) (·.trans le)

end RobustTables.Batch.Witness
