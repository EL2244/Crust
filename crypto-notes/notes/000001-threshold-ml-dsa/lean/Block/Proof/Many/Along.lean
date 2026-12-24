import Block.Proof.Many.Top
import MoulinUnaided.Proof.First.Logs
/-! # The last of the keys

If the first `g` of `g + 1` key generations are named and never run, the game is the game with one key. -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : ℕ} {Q : Caps} {bad : ℕ → Prop} {Z : ℕ → Prop} {w : Cfg (g + 1) Q} {r : Config (scheme Q)}

/-- The move touches a session of `Z`. -/
def Touches (Z : ℕ → Prop) : Move (scheme Q) → Prop
  | .step _ _ (.inl c) => ∃ o, session c = some o ∧ Z o
  | .ideal _ (.inl (.name sid t _)) => Z sid ∨ ∃ o, t.old = some o ∧ Z o
  | .ideal _ (.inl (.coin sid)) => Z (home sid)
  | .ideal _ (.inr (.inr (.sum a))) | .ideal _ (.inr (.inr (.check a))) => Z a.1.sid
  | _ => False
structure Along (bad Z : ℕ → Prop) (w : Cfg (g + 1) Q) (r : Config (scheme Q)) : Prop where
  tied : ∃ u r', Tied bad 0 w u r'
  log : Agree w.log r.log
  near : Near (¬ Z ·) w r.state r.shared
  runs : ∀ i n, (r.state i).runs n = (w.state i).runs n
  heads : r.shared.2.heads = w.shared.2.heads
  count : w.shared.1.1.count = r.shared.1.1.count + (g, 0, 0)
  key : r.shared.1.2 = w.shared.1.2.key.getD g 0
  idle : ∀ o, Z o → w.shared.1.1.drawn o = none
  number : ∀ o, ¬ Z o → (w.shared.1.1.drawn o ≠ none ∨ ∃ c N, w.shared.1.1.named o = some (.keygen c, N)) → w.shared.1.2.number o = g
  started : ∀ i n c o, w.log.Started i n c → session c = some o → ¬ Z o
  olds : ∀ sid t N o, ¬ Z sid → w.shared.1.1.named sid = some (t, N) → t.old = some o → ¬ Z o
  coins : r.shared.1.1.coins = w.shared.1.1.coins
abbrev Goes (bad Z : ℕ → Prop) {ι : Type} (a : ι × Cfg (g + 1) Q) (b : ι × Config (scheme Q)) : Prop := a.1 = b.1 ∧ Along bad Z a.2 b.2
variable (H : Along bad Z w r)
include H
theorem Along.tidy : Tidy bad w := let ⟨_, _, T⟩ := H.tied; T.tidy
theorem Along.keeps (x) : Sim (fun a b => a = b ∧ ∃ u r', Tied bad 0 a.2 u r') ((capped _ Q).answer x w) ((capped _ Q).answer x w) :=
  let ⟨_, _, T⟩ := H.tied; (move T x).surely fun _ _ t => ⟨_, _, t.2⟩
theorem along_step {i n x} (avoid : ¬ Touches Z (.step (S := scheme Q) i n x)) (l : ¬ Astray x) :
    Sim (Goes bad Z) ((capped (many (g + 1) Q) Q).answer (.step i n x) w) ((model Q).answer (.step i n x) r) := by
  have cr : r.log.Corrupt = bad := H.log.corrupt ▸ H.tidy.corrupt
  have gu : (¬ r.log.Corrupt i ∧ (model Q).allows r.log i n x ∧ (x.isLeft → ∀ c, ¬ r.log.Started i n c)) ↔ Guard w i n x := by
    simp only [Guard, model, capped, H.log.corrupt, H.log.started]
  by_cases h : Guard w i n x
  swap
  · rw [show (capped (many (g + 1) Q) Q).answer (.step i n x) w = pure (none, w) from if_neg h,
      show (model Q).answer (.step i n x) r = pure (none, r) from if_neg (gu.not.2 h)]
    exact .ret ⟨rfl, H⟩
  obtain ⟨s, R, hs⟩ := H.tidy.choose h.2.2 l
  have out (o) (e : s = some o) : ¬ Z o := by
    obtain ⟨c, rfl | a, sc⟩ := hs o e
    exacts [fun z => avoid ⟨o, sc, z⟩, H.started _ _ _ _ a sc]
  have M : Meets (all (g + 1) Q bad) (one Q bad) s n (w.state i) (r.state i) w.shared r.shared := by
    refine ⟨fun o e => H.near.part i o (out o e), fun sid t N o e nm ot => H.near.part i o (H.olds _ _ _ _ (out _ e) nm ot), H.runs i n,
      fun o e => H.near.prep o (out o e), fun o e => H.near.board o (out o e), H.near.offer, H.near.leave, fun o t N e rd nm was => ?_⟩
    refine H.key.trans (congrArg (w.shared.1.2.key.getD · 0) (Eq.symm ?_))
    cases t with
    | keygen => exact H.number o (out o e) (.inr ⟨_, _, nm⟩)
    | reshare => exact H.number _ (H.olds _ _ _ _ (out _ e) nm rfl) (.inl (rd _ _ e nm was _ rfl))
    | batch => exact H.number _ (H.olds _ _ _ _ (out _ e) nm rfl) (.inl (rd _ _ e nm was _ rfl))
  refine (Sim.also (T := fun a b => a.1 = b.1 ∧ ((∃ u r', Tied bad 0 a.2 u r') → Along bad Z a.2 b.2)) ?_ (H.keeps _)).mono
    fun _ _ t => ⟨t.1.1, t.1.2 t.2⟩
  rw [many_step H.tidy.corrupt h l, one_step cr (gu.2 h)]
  refine .draw _ fun _ => (step_sim H.tidy R M).map fun ρ ρ' ⟨d, E, I⟩ => ⟨congrArg some E.1, fun T => ⟨T, ?_, H.near.step E.2.1 I,
    fun j k => ?_, ?_, I.left.count.trans (H.count.trans (by rw [← I.right.count])), ?_, fun o z => ?_, fun o z a => ?_, fun j k c o a sc => ?_,
    d.moved.named ▸ H.olds, I.right.coins.trans (H.coins.trans I.left.coins.symm)⟩⟩
  · refine ⟨rfl, rfl, corrupt_add.trans (H.log.corrupt.trans corrupt_add.symm), ?_, ?_⟩
    · funext j k c; simp only [next, started_add, H.log.started]
    · funext j k c; simp only [next, noted_add, H.log.noted, E.1]
  · by_cases e : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := e; rw [next_self]; simp only [update_self]; exact E.2.1.run
    · exact (runs_other E.2.1.right e).trans ((H.runs j k).trans (runs_other d.edit e).symm)
  · obtain ⟨l, a, b⟩ := I.heads; exact b.trans (H.heads ▸ a.symm)
  · have : ρ'.2.1.2 = r.shared.1.2 := I.drew.elim (·.2.1) fun ⟨_, _, _, _, _, _, _, _, _, y⟩ => y
    exact this.trans (H.key.trans (by rw [← d.key]; rfl))
  · exact (d.moved.prep o fun e => out o e z).drawn.trans (H.idle o z)
  · by_cases was : w.shared.1.1.drawn o ≠ none ∨ ∃ c N, w.shared.1.1.named o = some (.keygen c, N)
    · exact (d.number (.inr was)).trans (H.number o z was)
    have a := a.resolve_right fun b => was (.inr (d.moved.named ▸ b))
    obtain ⟨_, _, T⟩ := T
    have b := d.ours.1 (T.tidy.rooted o a)
    rcases d.drew with y | ⟨v, t, N, e, nm, dr, rd, -, y⟩
    · refine (was (.inl fun c => a ?_)).elim
      by_cases e : s = some o
      exacts [(y.2 o e).2 c, (d.moved.prep o e).drawn.trans c]
    by_cases e' : s = some o
    swap; · exact (was (.inl fun c => a ((d.moved.prep o e').drawn.trans c))).elim
    cases e.symm.trans e'
    show ρ.2.1.2.number o = g
    rw [y]; simp only [all, update_self]
    cases ot : t.old with
    | none => cases t <;> cases ot; exact (was (.inr ⟨_, _, nm⟩)).elim
    | some v => exact H.number v (H.olds _ _ _ _ z nm ot) (.inl (rd _ _ e nm dr _ ot))
  · rcases started_add.1 a with b | ⟨rfl, rfl, b⟩
    exacts [H.started _ _ _ _ b sc, out o ((R.within c (.inl b)).symm.trans sc)]
end Block.Many
