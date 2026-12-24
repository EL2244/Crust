import Graupel.Resets.Keys.Proof.Staged
import Graupel.Resets.Proof.BoxShift
import Graupel.Resets.Proof.Gates
/-! # Copies after influenced keys: the gate's keys are drawn late, and commitments become a box -/
noncomputable section
namespace Graupel.Resets.After
open Graupel.Falls.Wide.Entry (WL WR readTop)
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Resets.Wide (Setting Dealt Memory setting plain sealing still_dealing serve_step good_start)
open Graupel.Resets.Wide.Entry (j Link Owner link_start still_family readL j_oracle j_serve less st_up gateRate plain_follows)
variable (S : Source) {E : Evaluator} (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool)
namespace Entry

/-- On the empty memory the relation does not read the setting. -/
theorem link_move {P P' : Setting E} {s w} (l : Link P .start s w) : Link P' .start s w :=
  have no {P : Setting E} {p h} (o : Owner P .start p h) : False := by
    rcases o with ⟨_, _, a, _⟩ | ⟨_, _, _, _, a, _⟩ <;> cases a
  ⟨good_start, l.2.1, l.2.2.cells, fun _ _ o => (no o).elim, l.2.2.fresh, fun p a _ => l.2.2.unread p a fun _ => no⟩
/-- A call before the change keeps the relation on the empty memory. -/
theorem j_early {P : Setting E} (κ : Dealt) (x) {s w} (l : Link P .start s w) :
    j.J w (beforeChange P (plain P κ) x (.start, ())) (beforeChange P (sealing P κ) x (.start, s))
      fun a b w => a.1 = b.1 ∧ a.2 = (.start, ()) ∧ b.2 = (.start, s) ∧ Link P .start s w := by
  cases x
  case ora z => exact j.map (j_oracle κ z l) fun _ _ _ e => ⟨e.1, rfl, e.2.1 ▸ rfl, e.2.2⟩
  all_goals exact j.ret ⟨rfl, rfl, rfl, l⟩
/-- The states of the two layers, before and after the change. -/
def Both (a : (gated S F n N C rel).σ) (b : (committed S F n N C rel).σ) (w : WL × WR) : Prop :=
  (∃ c κ s, a = .inl (c, κ, .start, ()) ∧ b = .inl (c, κ, .start, s) ∧ Link (setting F n N C κ) .start s w) ∨
  ∃ c h κ m s, a = .inr (c, h, κ, m, ()) ∧ b = .inr (c, h, κ, m, s) ∧ Link (setting (named F h) n N C κ) m s w
attribute [local irreducible] Tamper.Change.passes in
theorem j_host (x a b w) (r : Both S F n N C rel a b w) : j.J w ((gated S F n N C rel).host x a) ((committed S F n N C rel).host x b)
    fun a b w => a.1 = b.1 ∧ Both S F n N C rel a.2 b.2 w := by
  obtain ⟨c, κ, s, rfl, rfl, l⟩ | ⟨c, h, κ, m, s, rfl, rfl, l⟩ := id r
  · rcases x with (x | d) | y
    · refine j.map (j.map (j_early κ x l) (post := fun a b w => a.1 = b.1 ∧ a.2 = (κ, .start, ()) ∧ b.2 = (κ, .start, s) ∧
        Link (setting F n N C κ) .start s w) ?_) ?_
      · rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, rfl, rfl, u⟩; exact ⟨e, rfl, rfl, u⟩
      · rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, rfl, rfl, u⟩; exact ⟨e, .inl ⟨c, κ, s, rfl, rfl, u⟩⟩
    · cases c
      exacts [j.ret ⟨rfl, r⟩, j.ret ⟨rfl, .inr ⟨_, _, _, _, s, rfl, rfl, link_move l⟩⟩]
    · cases c
      exacts [j.draw _ fun _ _ => j.ret ⟨rfl, .inl ⟨true, _, s, rfl, rfl, link_move l⟩⟩, j.ret ⟨rfl, r⟩]
  · rcases x with (x | d) | y
    swap; · exact j.ret ⟨rfl, r⟩
    swap; · exact j.ret ⟨rfl, r⟩
    let P := setting (named F h) n N C κ
    refine j.map (j.map (j.map (leaves_post (j_serve κ x l) (serve_step _ _ x m ()))
      (post := fun a b w => a.1 = b.1 ∧ ∃ m s, a.2 = (κ, m, ()) ∧ b.2 = (κ, m, s) ∧ Link P m s w) ?_)
      (post := fun a b w => a.1 = b.1 ∧ ∃ m s, a.2 = (h, κ, m, ()) ∧ b.2 = (h, κ, m, s) ∧ Link P m s w) ?_) ?_
    · rintro ⟨_, m, _⟩ ⟨_, _, s⟩ w ⟨st, e, rfl, l⟩; exact ⟨e, m, s, rfl, rfl, l st⟩
    · rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, m, s, rfl, rfl, l⟩; exact ⟨e, m, s, rfl, rfl, l⟩
    · rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, m, s, rfl, rfl, l⟩; exact ⟨e, .inr ⟨c, h, κ, m, s, rfl, rfl, l⟩⟩
/-- Each opener that the real steps read from the table is the opener that the box draws for its handle. -/
theorem entry (B : Asker S E) :
    Shifted.late.chance ((gated S F n N C rel).run B) ≤ (Commit.real _).chance ((committed S F n N C rel).run B) := by
  have e1 := chance_joint (fun _ : Gate.Cell => unif Opener) (gated S F n N C rel) (Shifted.lateHost call) .start
    (fun b _ => b && @decide True (propDecidable _)) B
  have e2 := chance_joint (laws Falls.Wide.Entry.S.νO fun _ => unif (Commit.Value Falls.Wide.Entry.S)) (committed S F n N C rel)
    (Commit.realHost Falls.Wide.Entry.S) (fun _ => .new) (fun b _ => b) B
  rw [Shifted.late, Hop.box, e1, Commit.real, e2]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => by unfold indB; split_ifs <;> simp).trans
    (Hops.Tool.Hyb.avg_const _ 1).le)) ?_
  have first : j.J ((fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) ((gated S F n N C rel).first ())
      ((committed S F n N C rel).first ()) fun a b w => a.1 = b.1 ∧ Both S F n N C rel a.2 b.2 w := by
    let Start (a : Wide.Handed × Dealt × Memory E × Unit) (b : Wide.Handed × Dealt × Memory E × Gate.State) (w : WL × WR) : Prop :=
      ∃ κ, a = (b.1, κ, .start, ()) ∧ b.2 = (κ, .start, .start) ∧ Link (setting F n N C κ) .start .start w
    refine j.map (j.map (j.map (still_dealing (j := j) (T := fun _ w => ∀ κ, Link (setting F n N C κ) .start .start w) (fun _ _ _ _ r => r) n
      (fun z => still_family .some (readL _ (by nofun)) (readTop z) (by nofun) _) 0 _ fun _ => link_start) (post := Start) ?_)
      (post := Start) ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩; exact ⟨κ, rfl, rfl, r _⟩
    · rintro _ ⟨_, _⟩ w ⟨κ, rfl, rfl, r⟩; exact ⟨κ, rfl, rfl, r⟩
    · rintro _ ⟨_, _⟩ w ⟨κ, rfl, rfl, r⟩; exact ⟨rfl, .inl ⟨_, κ, _, rfl, rfl, r⟩⟩
  have last (o a b w) (r : Both S F n N C rel a b w) :
      j.J w ((gated S F n N C rel).last o a) ((committed S F n N C rel).last o b) fun b b' _ => b = b' := by
    obtain ⟨c, κ, s, rfl, rfl, l⟩ | ⟨_ | _, h, κ, m, s, rfl, rfl, l⟩ := r
    exacts [j.ret rfl, j.ret rfl, j.map (Judge.Still.forges less st_up _ o _ 0 w l) fun _ _ _ r => r.1 ▸ rfl]
  refine j.bind (post := fun b b' _ => b = b') first (fun a b w r => ?_) _ _ fun a b e => ?_
  · rw [← r.1]
    exact j.bind (Judge.serve (j_host S F n N C rel) (B a.1) a.2 b.2 w r.2) fun a b w r => by rw [← r.1]; exact last a.1 a.2 b.2 w r.2
  · simp only [show a.1 = b.1 from e, decide_true, Bool.and_true, le_refl]
theorem gate_costs {B : Asker S E} {q m : ℕ} (h : ∀ i, Law.Calls (isOra S) (B i) q) (h' : Sends (isOra S) B m) (a b : ℕ) :
    Whole.Costs (gateRate a b) ((gated S F n N C rel).run B ()) (11 * 0 + (a * q + (56 * a + b) * m)) :=
  vault_costs S F n N C rel _ _ (plain_follows a b (setting F n N C .some) .some).up (plain_follows a b) (fun _ => le_rfl)
    (priced_le h h' le_rfl (by dsimp only; omega))
end Entry
/-- The layer calls the gate's oracle at most q + 56 m times and sends at most m messages. -/
theorem gates_le : Gates := fun S _ F n N C rel B _ _ _ q m h h' => by
  have asks : Law.Calls Shifted.Call.isAsk ((gated S F n N C rel).run B ()) (q + 56 * m) := Law.calls_mono
    ((Entry.gate_costs S F n N C rel h h' 1 0).calls fun x => by cases x <;> simp [gateRate, Shifted.Call.isAsk]) (by omega)
  have sends : Law.Calls Shifted.Call.isSend ((gated S F n N C rel).run B ()) m := Law.calls_mono
    ((Entry.gate_costs S F n N C rel h h' 0 1).calls fun x => by cases x <;> simp [gateRate, Shifted.Call.isSend]) (by omega)
  refine (Shifted.bound _ _ _ asks sends).trans (add_le_add (Entry.entry S F n N C rel B) (le_of_eq ?_))
  push_cast; ring
end Graupel.Resets.After
