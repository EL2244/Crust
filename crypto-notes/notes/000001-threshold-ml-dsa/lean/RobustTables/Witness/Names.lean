import RobustTables.Witness.Names.InList

/-! # The coordinator names cheaters that answer

The other witnesses on progress have silent cheaters. Here the cheaters answer each request by honest code on the zero points that they name and on the keys and pads that they
read, and add a chosen value at one place. The code of the coordinator names them in a batch, in the account of a dispute, after (D3) and in (Z1). With no added value they sign with
the others. The key has the zero matrix and the zero secret, members draw zero noise and the hash is constant, so the chances of signing are those of the verdict. They are no rates
for keys and noise of proofs/frazil-robust.md. -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Rows
open MoulinCores (bits)
variable {p : Profile} {X : Firm p} {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {t : Twist X} {ε : ℝ} {j : p.Party} {u u' : Here {j} key t} {w : X.Walk}

/-- **A false open element fails in the account.** Take a run under fixed functions that meets no luck. Let the cheater `j` sign among honest signers and send true sketches, and
let the errors of the dispute be other than zero. Then no pair opens, the row of `j` is not zero on its true terms, and the dispute ends with the event that names `j` alone. -/
theorem dispute_row (fine : X.Fine {j} C' ε) (ht : t.sketch = 0) (s : Disputes.Starts C' g u w) (err : below w.height (∑ i ∈ w.view.list.signers,
      (terms C' u.2.2.1.desk (values key u.2.2.2) (g.secrets w.view.list) w.view w.chals i - below w.height (w.opens i))) ≠ 0) {r}
    (h : Runs {j} C' Q key g _ (dispute w).run u r u') : let d := Sound.Dispute.label w
    r = .error ⟨{j}, ∅⟩ ∧ u'.2.2.1.opened = u.2.2.1.opened ∧ ¬ True' C' key g u'.2 j (.inr (.row d (d.dl j) (Sound.Dispute.sketches {j} g d j))) :=
  have := dispute_row_of staysHeld saysDispute saysJudged fine ht s err h
  ⟨this.1, this.2.1, this.2.2.1⟩
/-- **A false sketch fails in (D3).** In such a run, let the cheater add a value other than zero to its sketches. Then a pair of `j` opens, and the dispute ends with the event that
names `j` alone. -/
theorem dispute_pair (fine : X.Fine {j} C' ε) (ht : t.sketch ≠ 0) (s : Disputes.Starts C' g u w) {r} (h : Runs {j} C' Q key g _ (dispute w).run u r u') :
    r = .error ⟨{j}, ∅⟩ ∧ ∃ i ∈ w.view.list.signers.erase j, s(j, i) ∈ u'.2.2.1.opened :=
  have := dispute_pair_of staysHeld saysDispute fine ht s h
  ⟨this.1, this.2.1⟩

/-- A larger event has a larger chance. -/
theorem chance_mono {α : Type} {law : PMF α} {P P' : α → Prop} (h : ∀ r, P r → P' r) : law.toOuterMeasure {r | P r} ≤ law.toOuterMeasure {r | P' r} :=
  law.toOuterMeasure.mono h
/-- Each of the first `T` holders is a signer of the list. -/
theorem calm_signer {H : Bytes → Out} {B : Books p} (hj : j.val < p.T) (h : SignedCalm H key B) : ∀ y ∈ B.lists, j ∈ y.1.signers := by
  obtain ⟨-, -, -, l, _, _, _, _, e, who, -⟩ := h
  rw [e]; simpa using (who j).2 hj
variable (X C' j) in
/-- The six runs beside the cheater `j`, under the constant hash `o`, zero noise, a cap of 72 attempts and lists of three positions. -/
def SixRuns (o : Out) (key : Key) (msg : Books p → Bytes) (a : ℝ) : Prop := let H : Bytes → Out := fun _ => o
  let law (t : Twist X) (n : ℕ) := (ends {j} (cheat {j} key.pub t) C' 72 H (fun _ => pure 0) key (rule X 1 msg) n).toOuterMeasure
  .ofReal 0.53 ≤ law { commit := (1, 1) } 3 {r | NamedInBatch j r.1.1 ∧ SignedBy {j} H key r.1.1} ∧
  .ofReal a ≤ law { keys := 1 } 3 {r | NamedInBatch j r.1.1 ∧ SignedBy {j} H key r.1.1} ∧ (j.val < p.T →
    law { seed := 1 } 2 {r | ¬ ∃ l e, NamedInList j r.1.1 l e none ∧ (∀ i ∈ l.signers.erase j, r.2.1.2.1.answered i l.coin ≠ none) ∧ r.2.1.2.1.opened = ∅} ≤ .ofReal (bits 61) ∧
    law { seed := 1, sketch := 1 } 2 {r | ¬ ∃ l e, NamedInList j r.1.1 l e none ∧ (∀ i ∈ l.signers.erase j, r.2.1.2.1.answered i l.coin ≠ none) ∧
      ∃ i ∈ l.signers.erase j, s(j, i) ∈ r.2.1.2.1.opened} ≤ .ofReal (bits 61) ∧
    .ofReal 0.53 ≤ law { point := far X } 2 {r | Rescued j H key r.1.1 r.2.1.2.2} ∧
    .ofReal 0.53 ≤ law {} 2 {r | SignedCalm H key r.1.1 ∧ ∀ y ∈ r.1.1.lists, j ∈ y.1.signers})
/-- The six runs on each setting that meets `Met`, under the zero key. -/
theorem sixRuns {d o msg} (h : Met p d X) (hf : p.f ≤ 8) (hr : 11 ≤ X.digits) (fine : X.Fine {j} C' (bits 256)) (hA : key.1.2 = 0) (hs : key.2 = 0) (adm : Admitted (sampleInBall o))
    {u : ℕ} (few : leftOut p.N p.T₂ j ≤ u) (hu : u ≤ 19) {a : ℝ} (le : a ≤ 0.53 - u / 36) : SixRuns X C' j o key msg a :=
  ⟨(false_commit_named (H := fun _ => o) h hf hr fine le_rfl le_rfl (by norm_num) hA hs adm (fun _ => rfl) (fun e => Nat.one_ne_zero (congrFun (congrArg Prod.snd e) 0))
      (few.trans (by omega))).2,
    le_trans (ENNReal.ofReal_le_ofReal le) (false_keys_named (H := fun _ => o) (t := { keys := 1 }) h hf hr fine le_rfl le_rfl (by norm_num) hA hs adm (fun _ => rfl) one_ne_zero few hu).2,
    fun hj => ⟨false_term_named h hf fine hj (zero_key hs) (by norm_num) le_rfl (by norm_num) adm _ rfl rfl one_ne_zero rfl,
      false_sketch_named h hf fine hj (zero_key hs) (by norm_num) le_rfl (by norm_num) adm _ rfl rfl one_ne_zero one_ne_zero,
      (false_point_named h hf hr fine hj (by norm_num) le_rfl (by norm_num) hA hs adm rfl rfl rfl rfl).2,
      le_trans (followers_sign (t := {}) h hf hr fine (by norm_num) le_rfl (by norm_num) hA hs adm rfl rfl rfl rfl).2 (chance_mono fun _ hr => ⟨hr, calm_signer hj hr⟩)⟩⟩
/-- **On both rows the coordinator names a cheater that answers.** Among 4 holders with 11 digits and among 25 with 12 digits, take the zero key, zero noise, a constant hash, lists of
three positions and one cheater. False Commits are named in the first batch and the others then sign, with a chance of at least 0.53. For false term keys in (A1) this chance is at least
0.28 among 4 holders and 0.08 among 25. Let the cheater be among the first `T` holders. A false term toward the seeds is named in a dispute with no opened pair,
and such a term beside a false sketch after
a pair has opened, but for `2^-61`. With a chance of at least 0.53 a false point of the response is named while the true signature is formed. With the same chance a cheater that follows
all steps signs with no event. -/
def NamesOnRows : Prop := ∀ x ∈ [((4, 1, 2, 3, 11), (0.28 : ℝ)), ((25, 8, 12, 17, 12), 0.08)], ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p),
  (p.N, p.f, p.T₁, p.T₂, X.digits) = x.1 ∧ Met p d X ∧ ∃ o : Out, ∀ j : p.Party, ∃ C', X.Fine {j} C' (bits 256) ∧ ∀ msg : Books p → Bytes, SixRuns X C' j o (0, 0) msg x.2
/-- The six runs hold on both rows. -/
theorem namesOnRows : NamesOnRows := by
  intro x hx
  obtain ⟨p, d, X, e, h⟩ := premises_met x.1 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl <;> simp)
  have ⟨hf, one, hr, u, hu, le, few⟩ : p.f ≤ 8 ∧ 1 ≤ p.f ∧ 11 ≤ X.digits ∧ ∃ u ≤ 19, x.2 ≤ 0.53 - (u : ℕ) / 36 ∧ ∀ j < p.N, leftOut p.N p.T₂ j ≤ u := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨a, b, -, c, d⟩ := e <;> rw [a, b, c, d]
    exacts [⟨by omega, by omega, by omega, 9, by omega, by norm_num, by decide +kernel⟩, ⟨by omega, by omega, by omega, 16, by omega, by norm_num, by decide +kernel⟩]
  exact ⟨p, d, X, e, h, MoulinTables.Witness.answer, fun j => (h.sets {j} (by simpa using one)).imp fun C' fine =>
    ⟨fine, fun msg => sixRuns h hf hr fine rfl rfl MoulinTables.Witness.answer_admitted.2 (few j j.2) hu le⟩⟩

end RobustTables.Witness.Names
