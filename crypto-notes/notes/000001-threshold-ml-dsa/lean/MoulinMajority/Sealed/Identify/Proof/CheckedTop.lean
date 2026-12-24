import MoulinMajority.Sealed.Identify.Proof.CheckedBelow
import MoulinMajority.Sealed.Identify.Proof.BatchSeats
import MoulinMajority.Sealed.Identify.Proof.SeatPlace
import MoulinMajority.Sealed.Identify.Proof.BatchForms
/-! # The chain carries an unchecked batch to the game -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Check
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch MoulinMajority.Sealed.Identify.One
open MoulinMajority.Sessions (Room)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α : Type} {D : Form G V} {w : Core.Both D} {m : ℕ} {t : Task G} {c : Party G → ℕ}

theorem checked_root {d : Transcript G} {r h x} (u : CheckedOn (Core.rooted r d) h x) : CheckedOn d h x := by
  obtain ⟨t, past⟩ := d
  have rep (n : ℕ) : Transcript.reply (Core.rooted r ⟨t, past⟩) (n + 2) = Transcript.reply ⟨t, past⟩ (n + 2) := by
    obtain rfl | ⟨L, r₀, rfl⟩ := List.eq_nil_or_concat' past <;> simp [Core.rooted, Transcript.reply]
  have tr : t.plan.trace (Core.rooted r ⟨t, past⟩) = t.plan.trace ⟨t, past⟩ := by
    rw [Plan.trace, Plan.trace, rep 1]
    obtain rfl | ⟨L, r₀, rfl⟩ := List.eq_nil_or_concat' past <;> simp [Core.rooted]
  unfold CheckedOn at u ⊢
  change (if t.slots = 0 then _ else _) at u ⊢
  split_ifs at u ⊢
  · exact ⟨u.1, tr ▸ u.2⟩
  · refine ⟨⟨u.1.1, ?_⟩, by rw [← Packed.outs_congr (rep 1) (rep 5) (rep 9)]; exact u.2⟩
    rw [← Packed.checked_congr (rep 1) (rep 9), ← Packed.spent_congr (rep 1) (rep 5)]; exact u.1.2
theorem tested_root {d : Transcript G} {r told} (u : TestedOn (Core.rooted r d) told) : TestedOn d told := by
  obtain ⟨t, past⟩ := d
  have rep (n : ℕ) : Transcript.reply (Core.rooted r ⟨t, past⟩) (n + 2) = Transcript.reply ⟨t, past⟩ (n + 2) := by
    obtain rfl | ⟨L, r₀, rfl⟩ := List.eq_nil_or_concat' past <;> simp [Core.rooted, Transcript.reply]
  have tr : t.plan.trace (Core.rooted r ⟨t, past⟩) = t.plan.trace ⟨t, past⟩ := by
    rw [Plan.trace, Plan.trace, rep 1]
    obtain rfl | ⟨L, r₀, rfl⟩ := List.eq_nil_or_concat' past <;> simp [Core.rooted]
  unfold TestedOn at u ⊢
  change _ ∧ _ ∧ (if t.slots = 0 then _ ∧ ∀ y ∈ t.plan.trace _, _ else _ = (Packed.outs t _).revealed) at u ⊢
  rwa [tr, Packed.outs_congr (rep 1) (rep 5) (rep 9), rep 1] at u
theorem unsound_of (hG : G.Ok) (seat : Seats' w t c) (hp : Helped w.S.desk t c) (help : Helps w t c) (no : ¬ Checked w.S.desk t c) : unsound w.z := by
  obtain ⟨d, h, o, root, rid, rfl, rt, la, sits, all⟩ := seat
  have ok := sits.2.1
  obtain ⟨i, hi, hd⟩ := Sure.head_honest hG ok
  have sid : d.sid = some (Core.sidOf d.task root rid) := by rw [Transcript.sid, la]; rfl
  let h' (j : Party G) : PartyState G := (early' w.S.desk c j).elim ⟨0, 0, 0⟩ (·.own)
  have same (j) (hj : j ∈ d.task.signers \ G.corrupt) : h' j = h j := by
    obtain ⟨a, ha, -, b, hb, eo, -⟩ := all j hj
    simp only [h', show early' w.S.desk c j = some b by rw [early', Option.mem_def.1 ha]; exact hb]; exact eo
  refine ⟨d, h', o, ⟨sits.1, ok, fun j hj => same j hj ▸ sits.2.2 j hj⟩, fun j hj => ?_, fun u => no ?_⟩
  · by_cases s : j ∈ d.task.signers
    · obtain ⟨⟨a, ma, pa, ta, -, oa⟩, -⟩ := sits.2.2 j (mem_sdiff.2 ⟨s, (mem_sdiff.1 hj).2⟩)
      exact ⟨a, ma, pa, by rw [ta], oa.trans (same j (mem_sdiff.2 ⟨s, (mem_sdiff.1 hj).2⟩)).symm⟩
    have hj' := mem_sdiff.2 ⟨mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, s⟩, (mem_sdiff.1 hj).2⟩
    obtain ⟨b, hb, -, -, er⟩ := hp j hj'
    obtain ⟨a₀, ha₀, r₀, -⟩ := all i hi
    have e : b.rid = rid := (er i hi a₀ ha₀).trans r₀
    obtain ⟨x, hx, a, ma, pa, sa, oa⟩ := help j hj' b hb root (e ▸ rt)
    refine ⟨a, ma, pa, by rw [sa, sid, e], ?_⟩
    simp only [h', show early' w.S.desk c j = some x by rw [early', Option.mem_def.1 hb]; exact hx]; exact oa
  · obtain ⟨a, ha, -, b, hb, -, e, -⟩ := all i hi
    have val : whole w.S.desk d.task c = secretOf d.task.signers d.task.f o := funext fun x => total_congr fun j hj => by
      obtain ⟨a, ha, -, _, -, -, -, -, e, he, eo⟩ := all j hj
      rw [Option.mem_def.1 ha, Option.bind_some, Option.mem_def.1 he, ← eo]; rfl
    rw [Checked, hd, Option.bind_some, show early' w.S.desk c i = some b by rw [early', Option.mem_def.1 ha]; exact hb, Option.elim_some, val]
    have tk : b.transcript.task = d.task := by rw [e]; rfl
    have told : toldAt w.S.desk d.task c = toldOf d := by
      rw [toldAt, toldOf, hd]
      simp only [Option.bind_some, show early' w.S.desk c i = some b by rw [early', Option.mem_def.1 ha]; exact hb]
      have := told_root i b.transcript (Core.firstReply root rid)
      rw [← e, tk] at this
      rcases u : (d.task.plan.party d.task i).after b.transcript.gots with κ | _ | _ | _
      · rw [(this κ).2 u]
      all_goals
        rcases u' : (d.task.plan.party d.task i).after d.gots with κ | _ | _ | _
        · cases u.symm.trans ((this κ).1 u')
        all_goals rfl
    exact ⟨checked_root (r := Core.firstReply root rid) (e ▸ u.1), told ▸ tested_root (r := Core.firstReply root rid) (e ▸ u.2)⟩
def offCheck' : α → Seats D → X Bool := fun _ s =>
  pure (decide (((∃ t c, Stands s.log.pub.1 s.desk t c ∧ Helped s.desk t c ∧ ¬ Checked s.desk t c) ∧ Budget s.log) ∧ Marked s.log s.desk))
abbrev HelpsHold : Prop := ∀ {G : Setup} {V : Type} {D : Form G V} {w : Core.Both D} {m t c}, G.Ok → w.Inv m → Core.Apart w.s.seen → Stands w.S.log.pub.1 w.S.desk t c →
  Helped w.S.desk t c → Budget w.S.log → Marked w.S.log w.S.desk → Helps w t c
theorem batchChecked_of (below : CheckedBelow) (helps : HelpsHold) : BatchChecked := by
  intro G V α D A n₀ M₀ S₀ M v hG room grows hv hM e
  have k : EndsOn (unchecked A) offCheck' (fun _ _ _ => ()) (fun _ z => pure (decide (unsound z))) A :=
    ⟨(marked_le (fun g => (∃ t c, Stands g.log.pub.1 (fun i => (g.state i).2) t c ∧ Helped (fun i => (g.state i).2) t c ∧ ¬ Checked (fun i => (g.state i).2) t c) ∧ Budget g.log) A).trans
        (opens_by (fin := offCheck') _ (fun g a c s e st => by
        have : s.desk = fun i => (c.state i).2 := funext fun i => (st i).2.symm
        exact pure_le (b := ((∃ t c, Stands s.log.pub.1 s.desk t c ∧ Helped s.desk t c ∧ ¬ Checked s.desk t c) ∧ Budget s.log) ∧ Marked s.log s.desk)
          fun u => by rw [this, ← e]; exact u) A),
      guarded_by _ A,
      Core.books_wide (fin := offCheck') (pick := fun _ _ _ => ()) (ver := fun _ z => pure (decide (unsound z))) (fun o f s b => PMF.pure_apply_of_ne _ _ (by simp [b]))
        (fun o a w m J ap _ => pure_le (a := ((∃ t c, Stands w.S.log.pub.1 w.S.desk t c ∧ Helped w.S.desk t c ∧ ¬ Checked w.S.desk t c) ∧ Budget w.S.log) ∧ Marked w.S.log w.S.desk)
          fun ⟨⟨⟨_, _, st, hp, no⟩, bud⟩, mark⟩ => unsound_of hG (J.seats hG ap st bud mark) hp (helps hG J ap st hp bud mark) no)
        Core.all_steps (fun _ _ h => h.mono (Nat.le_succ _)) hG room hM, Naming.names_on G _, game_on _ _ A⟩
  exact near_up (near_on (eight Core.toBooks) hG room ⟨grows.1, grows.2.1, fun n n' μ l p => (grows.2.2 n n' μ l p).1⟩
    (grows.2.2 _ _ _ le_rfl (by positivity)).2 hv hM k) le_rfl (add_le_add (below G _ _ hG) le_rfl)
theorem checkedClassical (h : BatchChecked) : BatchCheckedClassical := fun G V α D A n₀ M₀ S₀ M q hG room a hM =>
  add_of_near (h G V α D A n₀ M₀ S₀ M (.counted q) hG room (gainsGrow.1 q) ((tools.meets _ _ _ _ _).1 A q a) hM) (by unfold checkError; positivity)
theorem checkedQuantum (h : BatchChecked) : BatchCheckedQuantum := fun G V α D A n₀ M₀ S₀ M q d k hG room caps hM =>
  h G V α D A.shadow n₀ M₀ S₀ M (.quantum q d k) hG room (gainsGrow.2 q d k) ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A q d k caps) hM
theorem endsChecked_of (batch : BatchChecked) (log : LogHelped) : EndsChecked := fun G V D dec B n n₀ M₀ S₀ M v hG room reads gr hv hM => by
  intro e
  have a := batch G V _ D (B.kept dec n) n₀ M₀ S₀ M v hG room gr hv hM
  have b := log G V D dec B n M v hG reads gr hv hM
  have l : Sealed.own G M ≤ e := Nat.le_add_left ..
  have c₁ := gr.2.2 _ _ (1 / 2 ^ 384) l (by positivity)
  have c₂ := gr.2.2 _ _ (1 / 2 ^ 512) l (by positivity)
  have d₁ := gr.2.2 e e (1 / 2 ^ 384) le_rfl (by positivity)
  have d₂ := gr.2.2 e e (1 / 2 ^ 512) le_rfl (by positivity)
  rw [add_assoc]
  refine Sure.near_add a ((Sure.adv_or (B.kept dec n) _ _ _ fun y g ⟨⟨x, mx, bad⟩, bud⟩ => ?_).trans (add_le_add le_rfl (b.trans (add_le_add c₁.1 c₂.1))))
    (add_nonneg d₁.2 d₂.2) ?_ ?_
  · have μ0 : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := by positivity
    have h₁ := (gr.1 e e _ _ le_rfl μ0 le_rfl).2.2.1
    have h₂ := (gr.1 e e (1 / 2 ^ 384) _ le_rfl (by positivity) le_rfl).2.2.1
    have h₃ := (gr.2.1 e e M (1 / 2 ^ 384) le_rfl (by positivity)).2.2.1
    unfold rootTerm; linarith
  · have μ0 : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := by positivity
    have h₁ := (gr.1 e e _ _ le_rfl μ0 le_rfl).2.2.2
    have h₂ := (gr.1 e e (1 / 2 ^ 384) _ le_rfl (by positivity) le_rfl).2.2.2
    have h₃ := (gr.2.1 e e M (1 / 2 ^ 384) le_rfl (by positivity)).2.2.2
    have h₄ : (0 : ℝ) ≤ 6 * secrets G M ^ 2 / 2 ^ 513 := by positivity
    have h₅ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
    have h₆ : 0 ≤ checkError G := by unfold checkError; positivity
    unfold addedTerm; linarith [d₂.2]
  · by_cases s : x.Aided g.log.pub.1 fun i => (g.state i).2
    · refine .inl ⟨?_, bud⟩
      cases x with
      | load => exact (bad trivial).elim
      | phase t c => exact ⟨t, c, s.1, s.2, fun f => bad ⟨s.1, s.2, f⟩⟩
    · exact .inr ⟨x, mx, s⟩
theorem checkedAlone (h : EndsChecked) : EndsCheckedAlone := fun G V D dec n A n₀ M₀ S₀ m v ok room rd cap => by
  obtain ⟨u, s⟩ := One.passed (H := keptCode dec n) (n := n) direct_joined ⟨fun z => owed_kept z (small_code.1 z), fun z => owed_kept z (small_code.2 z)⟩ cap.1 cap.gains.2
  have e : (cheaters A).kept dec n = _ := funext (One.kept_eq _)
  have := h G V D dec (cheaters A) n n₀ M₀ S₀ _ _ ok room rd (cap.gains.1.under _) (e ▸ u) (e ▸ s)
  intro c
  rw [adv_kept]
  simpa only [c, rootTerm, addedTerm, Gains.under, id, one_mul] using this
end MoulinMajority.Sealed.Identify.Check
