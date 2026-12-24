import Refine.GlazeLasting.Statement.SetupParty
import Refine.GlazeLasting.Proof.Setup.Request
import Refine.GlazeLasting.Proof.Setup.Sums
import Refine.MoulinUnaided.Proof.Rounds
import Refine.MoulinUnaided.Proof.ToolsCheck
import Refine.GlazeProof.Proof.Runs
/-! # Steps that refuse or draw, and the message of a round -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open _root_.Moulin (P Fp)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)

section
variable {α β γ δ : Type} {x : Result α} {f : α → Result γ} {R : γ → Except error.Abort δ → Prop}
theorem run_pure (a : β) : (pure a : Go β).run = some (.ok a) := rfl
theorem run_throw (e) : (throw e : Go β).run = some (.error e) := rfl
theorem tested_ok (a : β) (g : β → Go δ) : tested (.ok a) >>= g = g a := rfl
theorem tested_error (e) (g : β → Go δ) : (tested (.error e) >>= g).run = some (.error e) := rfl
theorem engined_ok (a : β) (g : β → Go δ) : engined (.ok a) >>= g = g a := rfl
theorem engined_error (e) (g : β → Go δ) : (engined (.error e) >>= g).run = some (.error (.Engine e)) := rfl
theorem owed_some (a : β) (g : β → Go δ) : owed (some a) >>= g = g a := rfl
theorem owed_none (g : β → Go δ) : (owed none >>= g).run = some (.error (.Engine .OutOfTurn)) := rfl
theorem need_ok {p : Prop} {e} (h : p) (g : Unit → Go δ) : tested (need p e) >>= g = g () := by rw [need, if_pos h]; rfl
theorem need_no {p : Prop} {e} (h : ¬ p) (g : Unit → Go δ) : (tested (need p e) >>= g).run = some (.error e) := by rw [need, if_neg h]; rfl
/-- A call that draws. -/
theorem Runs.drawn {s : Option β} {g : β → Go δ} {Q : α → β → Prop} (h : Runs x s Q) (h' : ∀ a, ∀ y ∈ s, Q a y → Runs (f a) (g y).run R) :
    Runs (x >>= f) (drawn s >>= g).run R := by
  have : (Setup.drawn s >>= g).run = s >>= fun y => (g y).run := by cases s <;> rfl
  exact this ▸ Glaze.Runs.bind h h'
/-- A step of the text that may refuse or draw. -/
theorem Runs.go {s : Go β} {g : β → Go δ} {Q : α → Except error.Abort β → Prop} (h : Runs x s.run Q)
    (yes : ∀ a y, Q a (.ok y) → Runs (f a) (g y).run R) (no : ∀ a e, Q a (.error e) → f a ⦃ z => R z (.error e) ⦄) : Runs (x >>= f) (s >>= g).run R := by
  have : (s >>= g).run = s.run >>= fun y => match y with | .ok y => (g y).run | .error e => some (.error e) := by
    cases e : s.run with
    | none => rw [show s = ExceptT.mk none from e]; rfl
    | some y => rw [show s = ExceptT.mk (some y) from e]; cases y <;> rfl
  exact this ▸ Glaze.Runs.bind h fun a y _ q => by cases y; exacts [no a _ q, yes a _ q]
end
theorem from_engine {T} (e) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T error.Abort.Insts.CoreConvertFromAbort (.Err e) =
    ok (.Err (.Engine e)) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, error.Abort.Insts.CoreConvertFromAbort.from]
theorem due_some {T} (a : T) : moulin_mpc.error.due (some a) = ok (.Ok a) := rfl
theorem due_none {T} : moulin_mpc.error.due (none : Option T) = ok (.Err .OutOfTurn) := rfl

variable [X : glaze_lasting.Ext] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L}
/-- A step of round k gave the message of the text, and a run that reads as the text's once its round is raised. -/
def Went (B : Box I L En σ) (q : setup.Request) (k : ℕ) (x : core.result.Result (alloc.vec.Vec U8) error.Abort × setup.Run E) :
    Except error.Abort (Bytes × Run' ε ω) → Prop
  | .ok z => (∃ y, x.1 = .Ok y ∧ text y = z.1) ∧
      (k < 9 ∨ 18 ≤ k → z.1.length = len ((z.2.ask.fields En (k + 1)).flatMap (·.sent z.2.ch.parties z.2.ch.place))) ∧ x.2.request = q ∧ x.2.round.val = k ∧
      ∀ i : Usize, i.val = k + 1 → RunIs' B { x.2 with round := i } { z.2 with round := k + 1 }
  | .error e => x.1 = .Err e
omit X in
theorem src_ne [moulin_unaided.Ext] {I : moulin_mpc.engine.Engine E} (B : Box I L En σ) {a : Ask} (sg : σ.signers = a.indices) (k : ℕ) : ∀ f ∈ a.fields En k, f.src ≠ .new := by
  have e : σ.signers.length = a.N := by simp [sg, Ask.indices]
  have box (s) : ∀ f ∈ En.fields s a.N, f.src ≠ .new := fun f hf => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
    rw [((B.shape s).2 i f (e ▸ hi)).1]; nofun
  have chk (r) : ∀ f ∈ Prep.checkFields En a.N r, f.src ≠ .new := by
    unfold Prep.checkFields
    split <;> first | exact box _ | simp [tossing', plain, echo]
  have ite {p : Prop} [Decidable p] {x y : List Field} (hx : ∀ f ∈ x, f.src ≠ .new) (hy : ∀ f ∈ y, f.src ≠ .new) : ∀ f ∈ if p then x else y, f.src ≠ .new := by
    split <;> assumption
  have cons {g : Field} {x : List Field} (hg : g.src = .signers) (hx : ∀ f ∈ x, f.src ≠ .new) : ∀ f ∈ g :: x, f.src ≠ .new :=
    List.forall_mem_cons.2 ⟨by rw [hg]; nofun, hx⟩
  have nil : ∀ f ∈ ([] : List Field), f.src ≠ .new := nofun
  exact ite (cons rfl nil) <| ite (cons rfl (box _)) <| ite (cons rfl (box _)) <| ite (box _) <| ite (cons rfl nil) <| ite (chk _) <|
    ite (cons rfl (cons rfl nil)) <| ite nil <| ite (cons rfl nil) <| ite (cons rfl (cons rfl (cons rfl nil))) <| ite (cons rfl nil) <|
    ite (cons rfl (cons rfl (cons rfl nil))) (cons rfl nil)
omit X in
theorem message_length {O : Calls} {ch : Chan} (hp : ch.party) {fs data} (h : List.Forall₂ (Sized ch) fs data) :
    (ch.message O ⟨fs, data⟩).length = len (fs.flatMap (·.sent ch.parties ch.place)) := by
  unfold Chan.message
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.zip_cons_cons, List.flatMap_cons, List.flatMap_cons, List.length_append, len_append, ← ih, ← piece_length (O := O) hp a]; rfl
/-- send changes the channel alone. -/
theorem send_spec' (w : Wide) (B : Box I L En σ) {a : Ask} (sg : σ.signers = a.indices) {c : setup.Run E} (hs : ShapeIs c.request.shape a) (lay : c.prep.layout = L)
    {ch : Chan} (hc : ChannelIs c.channel ch) (hp : ch.party) (ps : ch.parties = ⟨false, a.indices, 0⟩) (k : Usize) (d : alloc.vec.Vec (alloc.vec.Vec U8)) {data}
    (hd : owned d.val = data) (sized : List.Forall₂ (Sized ch) (a.fields En k.val) data) :
    setup.Run.send I c k d ⦃ x => ∃ y n, x = (.Ok y, { c with channel := n }) ∧ text y = ch.message calls ⟨a.fields En k.val, data⟩ ∧
      ChannelIs n ch.sent ∧ Awaits n ch.sent ⟨a.fields En k.val, data⟩ ⦄ := by
  unfold setup.Run.send moulin_mpc.prep.Prep.impl.layout moulin_mpc.channel.Round.new
  simp only [bind_tc_ok, lay]
  refine spec_bind (fields_spec w B sg hs k) fun fs hfs => ?_
  refine spec_bind (send_spec w answers hc hp (R := ⟨fs, d⟩) (r := ⟨a.fields En k.val, data⟩) ⟨ps ▸ hfs, hd, sized⟩) ?_
  rintro ⟨o, n⟩ ⟨h1, h2, h3⟩
  have mine : ch.place ∈ ch.parties.places (senders (a.fields En k.val)) := by
    have all := (hc.keys hp).1
    have ne := src_ne B sg k.val
    have (s : Side) (h : s ≠ .new) : ch.place ∈ ch.parties.places s := by rw [ps] at all ⊢; cases s <;> simp_all [Parties.places]
    generalize a.fields En k.val = l at ne
    cases l with
    | nil => exact this _ nofun
    | cons f l => rw [senders]; split; exacts [this _ (ne f (.head _)), all]
  rw [if_pos mine] at h3
  obtain ⟨y, rfl, hy⟩ := Option.map_eq_some_iff.1 h3
  simp only [Std.uncurry_apply_pair, due_some, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, spec_ok]
  exact ⟨y, n, rfl, hy, h1, h2⟩
end Refine.GlazeLasting.Setup
