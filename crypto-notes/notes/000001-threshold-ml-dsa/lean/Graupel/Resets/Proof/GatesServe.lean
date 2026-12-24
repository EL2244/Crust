import Graupel.Resets.Proof.GatesSteps
/-! # Graupel under copies: the rules keep the relation between the table of openers and the box on commitments -/
noncomputable section
namespace Graupel.Resets.Wide.Entry
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law handle_eq leaves_elim)
open Graupel.Falls.Wide.Entry (S WL WR HR HG vL vR RR reads_of readR box_ora readTop readSeal readG law_HG Opening seed seed_update
  law_opens law_lot law_each)
open Common hiding put put_self put_ne
open Classical Finset Function Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open scoped ENNReal
variable {E : Evaluator} {P : Setting E} {m : Memory E} {s : Gate.State} {w : WL × WR} (κ : Dealt)

attribute [local irreducible] Code.alone in
theorem j_serve (x : Call E) (l : Link P m s w) :
    j.J w ((plain P κ).serve P x (m, ())) ((sealing P κ).serve P x (m, s)) (After P m) := by
  have no {α : Type} (a : α) {w} (l : Link P m s w) : j.J w (pure (a, m, ())) (pure (a, m, s)) (After P m) := j.ret ⟨rfl, rfl, fun _ => l⟩
  have spoil {α : Type} (a : α) : j.J w (pure (a, m.spoil, ())) (pure (a, m.spoil, s)) (After P m) := j.ret ⟨rfl, rfl, l.keep rfl rfl rfl⟩
  have g := l.1
  cases x
  case ora z => exact j.map (j_oracle κ z l) fun _ _ _ e => ⟨e.1, rfl, fun _ => e.2.1 ▸ e.2.2⟩
  all_goals simp only [Code.serve]
  case coin x =>
    split_ifs with c new
    · split
      exacts [no _ l, spoil _, spoil _]
    · split
      · exact no _ l
      · exact j.map (j_coin κ c ‹_› ‹_› new l) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, fun _ => e.2.1 ▸ e.2.2⟩
      · exact spoil _
    · exact no _ l
  case reveal x L =>
    split; swap; · exact no _ l
    rename_i y h e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨y, e1, h, e2, rfl, rfl⟩ := e
    by_cases c : On (· ∈ x.task.signers) L ∧ L x.party = some y.c
    swap; · rw [if_neg c, if_neg c]; exact no _ l
    rw [if_pos c, if_pos c]
    by_cases k : (m.kept (x, L)).isSome
    · rw [if_pos k, if_pos k]; exact no _ l
    rw [if_neg k, if_neg k]
    by_cases cap : ¬ m.next + x.task.extra < caps.blocks
    · rw [if_pos cap, if_pos cap]; exact spoil _
    rw [if_neg cap, if_neg cap]
    by_cases o : m.opened h
    · rw [if_pos o, if_pos o]; exact j.ret ⟨rfl, rfl, l.keep rfl rfl rfl⟩
    rw [if_neg o, if_neg o]
    refine j.bind (j_tests κ _ _ _ _ w l) fun _ _ w' ⟨_, e', r⟩ => ?_
    rw [e']
    exact j.bind (j_bare κ e1 e2 o r) fun _ _ _ u => j.ret ⟨u.1 ▸ rfl, u.1 ▸ rfl, fun st => u.2.1 ▸ u.2.2.link g rfl rfl rfl st⟩
  case toss x L o =>
    split; swap; · exact no _ l
    refine j.bind (j_tests κ _ _ _ _ w l) ?_
    rintro ⟨a, _⟩ ⟨_, s⟩ w' ⟨rfl, rfl, r⟩
    split_ifs; swap; · exact no _ r
    refine j.bind (stay id (st_coin _) r) ?_
    rintro ⟨a, _⟩ ⟨_, _⟩ w' ⟨rfl, rfl, r⟩
    refine j.bind (Judge.Still.streams less st_up _ _ 0 w' r) ?_
    rintro a _ w' ⟨rfl, r⟩
    refine j.ret ?_
    dsimp only; split_ifs <;> exact ⟨rfl, rfl, r.keep rfl rfl rfl⟩
  case fix i B a =>
    split
    any_goals exact no _ l
    rename_i u n e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, e1, block, e2, h, e3, rfl⟩ := e
    exact j.map (j_fix κ n e1 e2 e3 l) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, fun _ => e.2.1 ▸ e.2.2⟩
  case ask =>
    split_ifs; swap; · exact no _ l
    refine j.map (Judge.Still.digest less st_up _ _ 0 w l) ?_
    rintro μ _ w' ⟨rfl, r⟩
    split_ifs <;> exact ⟨rfl, rfl, r.keep rfl rfl rfl⟩
  case settle =>
    split_ifs
    exacts [j.ret ⟨rfl, rfl, l.keep rfl rfl rfl⟩, spoil _, no _ l]
  case «unseal» i W a =>
    split; swap; · exact no _ l
    rename_i u h _ e
    split_ifs with c; swap; · exact no _ l
    refine j.bind (j_fetch κ e l) ?_
    rintro ⟨r, _⟩ ⟨_, _⟩ w' ⟨k, rfl, rfl, u⟩
    have r' := u.link (m' := m.opens h r) g rfl rfl rfl (.unseal r e c.1 c.2 k)
    exact j.map (j.map (post := fun _ b w => Link P _ b w) (j_gate (.free _ i a r) r') fun _ _ _ e => e.2) fun _ _ _ e => ⟨rfl, rfl, fun _ => e⟩
  case emit i W =>
    split
    any_goals exact no _ l
    rename_i b _ e
    refine (Classical.em _).elim (fun c => ?_) fun c => by rw [if_neg c, if_neg c]; exact no _ l
    rw [if_pos c, if_pos c]
    refine j.map (mid := fun a b w => a.1 = b.1 ∧ Link P m b.2 w) ?_ fun _ _ _ u => ⟨u.1 ▸ rfl, u.1 ▸ rfl, u.2.keep rfl rfl rfl⟩
    split_ifs
    · exact j_emit κ e c.1 l
    · exact j.map (st_alone κ i W 0 w l) fun _ _ _ u => ⟨u.1 ▸ rfl, u.2⟩
  case steer z =>
    split
    any_goals exact no _ l
    rename_i u h _ _ e
    split_ifs; swap; · exact no _ l
    refine j.bind (j_tests κ _ _ _ _ w l) ?_
    rintro ⟨t, _⟩ ⟨_, _⟩ w' ⟨rfl, rfl, r⟩
    split_ifs; swap; · exact no _ r
    refine j.bind (j_fetch κ e r) ?_
    rintro ⟨v, _⟩ ⟨_, _⟩ w' ⟨k, rfl, rfl, u⟩
    have r' := u.link (m' := { m with opener := update m.opener h (some v) }) g rfl rfl rfl (.fetch v e k)
    split_ifs; swap; · exact j.ret ⟨rfl, rfl, fun _ => r'⟩
    exact j.map (Judge.Still.steer less st_up _ _ _ 0 w' r') fun _ _ _ q => ⟨q.1 ▸ rfl, q.1 ▸ rfl, fun st =>
      Shown.link ⟨q.2.2.1, q.2.2.2⟩ g rfl rfl rfl st⟩
  case tell =>
    split
    any_goals exact no _ l
    split_ifs; · exact spoil _
    exact j.map (stay id (st_telling κ _) l) fun _ _ _ u => ⟨u.1 ▸ rfl, u.1 ▸ rfl, fun st => u.2.1 ▸ u.2.2.keep rfl rfl rfl st⟩
  case close =>
    split
    any_goals exact no _ l
    refine (Classical.em _).elim (fun c => ?_) fun c => by rw [if_neg c, if_neg c]; exact no _ l
    rw [if_pos c, if_pos c]
    refine (Classical.em _).elim (fun c => by rw [if_pos c, if_pos c]; exact spoil _) fun c => ?_
    rw [if_neg c, if_neg c]
    refine j.map (stay id (st_closing κ _ _ _) l) ?_
    rintro ⟨a, _⟩ ⟨_, _⟩ w' ⟨rfl, rfl, r⟩
    refine ⟨rfl, rfl, r.keep ?_ ?_ ?_⟩ <;> dsimp only [Code.note] <;> split_ifs <;> rfl
end Graupel.Resets.Wide.Entry
