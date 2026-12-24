import Refine.OgiveGame.Proof.Holds
import Refine.OgiveGame.Proof.Bytes.Sets
import Refine.OgiveGame.Proof.Frame
import Refine.OgiveGame.Proof.Game.Sim
import Refine.OgiveGame.Proof.Game.Tame
import Ogive.Proof.Shared.EvalPairs
import Common.Tools.Ring
/-! # Couplings of single moves, and the moves with no draw -/
noncomputable section
namespace Refine.Ogive.Play.Pairs
open Classical Finset Function Common
open Common.Hop (eval fixed_eval)
open _root_.Ogive (Ora)
open _root_.Ogive.Pairs (State answer vector)
variable {slots : Bool} {Y : Setup slots} (K : Calls Y) (g : Y.Tables) (a : Rho × Mat) (x : Option Pair) (fit : Y.Fit) (drawn : Drawn g)

/-- The move y has a coupling from each related triple. -/
def Steps (y : Ora (.pairs slots) Y.Γ ⊕ Move Y) : Prop := ∀ s n σ, Rel K g a fit drawn s n σ →
  Coupled g (host K g a x) (front a) (handler a x) (Rel K g a fit drawn) y s n σ
variable {K g a x fit drawn}
theorem serve_move {α : Type} (m : Model Y) (f : m.Reply → α) (σ) :
    (f <$> move m).serve (handler a x) σ = (fun r => (f r.1, r.2)) <$> answer a x m σ := rfl
theorem steps_oracle (z) : Steps K g a x fit drawn (.inl z) := fun s n σ h =>
  .pure (r := eval g z.answer) rfl (by
    show fixed g (((·, σ) <$> z.answer).bind fun r => Prog.ret ((r.1, n), r.2)) = _
    rw [Threshold.Witness.fixed_bind', Threshold.Witness.fixed_map, fixed_eval g (Ogive.noDraw_answer z), PMF.pure_map, PMF.pure_bind]
    rfl) h

/-! ## Requests -/
/-- The moves that draw nothing. -/
def Plain : Model Y → Prop | .toss .. => False | _ => True
open _root_.Ogive Common.Hop in
theorem noDraw_plain (m : Model Y) (σ) (h : Plain m) : NoDraw (answer a x m σ) := by
  cases m with
  | deal _ => trivial
  | toss i S J => exact h.elim
  | keep _ _ => exact noDraw_elim trivial fun _ => noDraw_map _ (noDraw_map _ (noDraw_H _))
  | commit => exact noDraw_map _ (Pairs.noDraw_commit _ _ _ _ _ _)
  | «open» => exact noDraw_ite (noDraw_map _ (noDraw_map _ (Pairs.noDraw_open _ _ _ _ _ _ _ _))) trivial
  | take => exact noDraw_map _ (noDraw_takeBlock _ _ _ _ _)
  | list => exact noDraw_orElse (noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (Pairs.noDraw_list _ _ _) fun ⟨_, _, _⟩ => trivial)
  | flags => exact noDraw_elim trivial fun _ => noDraw_map _ (Pairs.noDraw_flags _ _ _ _ _ _ _ _)
  | call => exact noDraw_elim trivial fun _ => noDraw_map _ (Pairs.noDraw_call _ _ _ _ _ _)
theorem onList_ok {α : Type} {N N' : Keeper} {b} {step : Keeper → Listing → Step (Keeper × α)} {y} (h : N.onList b step = (N', .ok y)) :
    ∃ M l, step M l = .ok (N', y) := by
  unfold Keeper.onList at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h; exact ⟨_, _, ‹_›⟩
  · cases h
theorem tame_wire (i : Y.Party) : (wire i).Tame Plain :=
  ⟨fun _ _ _ => .map _ (.send trivial), fun _ _ _ _ _ _ => .send trivial, fun _ _ _ _ => .send trivial,
    fun _ _ _ => (Tame.send (x := (.flags .. : Model Y)) trivial).bind (c' := 0) (m' := 1) fun _ => (Tame.send trivial).map _⟩
theorem tame_after (t i N) (r : Request) : Tame Plain (after a t i N r : Under Y _) (2 ^ 13) 2 := by
  cases r <;> first | trivial | skip
  · refine .onPass fun N ⟨l, start, n, coin⟩ e => ?_
    obtain ⟨M, l', e⟩ := onList_ok e
    simp only [Single.bind_ok, Single.must_ok, Single.pure_ok, Prod.mk.injEq] at e
    obtain ⟨-, -, -, -, r, e, -, -, rfl⟩ := e
    exact (Tame.onReply (c := 0) (m := 1) (c' := 17 * 255 + 0) (m' := 0 + 0) (.send trivial) fun ⟨_, _⟩ =>
      (Tame.found _ _ _ _ (anyOf_spec e).2.1).bind fun _ => trivial).mono (by omega) (by omega)
  · exact .onPass fun N ⟨l, n, v⟩ _ => (Tame.onReply (c := 0) (m := 1) (c' := 0) (m' := 0) (.send trivial) fun _ => Tame.pure _).mono (by omega) (by omega)
theorem tame_send (k t i N) (r : Request) : Tame Plain (shared (wire i) k N (after a t i N) r : Under Y _) (2 ^ 13) 2 :=
  tame_shared (tame_wire i) _ _ (tame_after t i N) r
theorem noDraw_served {α : Type} {p : Under Y α} {c m} (h : Tame Plain p c m) (σ) : NoDraw (p.serve (handler a x) σ) :=
  h.noDraw (fun z _ => Hop.noDraw_map _ (Ogive.noDraw_answer z)) (fun m σ => noDraw_plain m σ) σ
theorem opened_bare (N : Keeper) (old r) : opened (bare N) old r = opened N old r := by cases r <;> simp only [opened, bare_pidIn]
theorem steps_send (same : ∀ r, Same r) (i r) : Steps K g a x fit drawn (.inr (.send i r)) := fun s n σ h => by
  have e : opened (n.keepers i) n.attempts r = opened (s.keepers i) s.attempts r := by
    rw [h.notes, opened_bare, h.ideal.2.2.2.1, h.ideal.2.2.2.2.1]
  by_cases c : i = Y.u ∨ Y.Qa < #(opened (s.keepers i) s.attempts r)
  · refine .pure (r := none) (n' := n) (c' := σ) (by simp only [host, if_pos c]; rfl) (by simp only [front, e, if_pos c]; rfl) ?_
    exact h
  · obtain ⟨k1, k2⟩ := same r slots Y K g a x fit drawn s n σ i h (fun k => c (.inl k)) (Nat.le_of_not_lt fun k => c (.inr k))
    refine .eval (by simp only [host, if_neg c]; rfl) ?_ ?_ <;> simp only [front, e, if_neg c, served_map]
    · exact Hop.noDraw_map _ (noDraw_served (tame_send ..) σ)
    · rw [Hop.eval_map, k1, h.ideal.2.2.2.2.1, ← h.ideal.2.2.2.1]
      exact ⟨rfl, k2⟩

/-! ## The key -/
theorem bare_new (t : Vec 6 Fq) (all : Fin 2 → Pair) (i : Y.Party) : keepers a t 0 i = bare (keepers a t all i) := rfl
theorem vector_update (rest y : Pair) :
    image a.2 y + image a.2 rest = vector a.2 (update (fun _ => rest) (Ogive.Pairs.hidden Y.Γ) y) := by
  unfold vector Ogive.Pairs.hidden
  rw [Fin.sum_univ_two, Common.image_add]
  split <;> simp [add_comm]
theorem holds_new {W : World Y} {i : Y.Party} {all} {N : Keeper} {W' : World Y} {k : Kept Y} (h : Holds W' i N k) (e : N.named = []) :
    Holds W i (keepers W.a W.t all i) k :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, nofun, ⟨fun pid m => by simpa [e] using h.seen.1 pid m, h.seen.2⟩, nofun, nofun, nofun⟩
theorem win_le {G s n σ} (h : Rel K g a fit drawn s n σ) (o) : (PMF.pure (∃ k ∈ s.σ.key, Wins G g (.of a (vector a.2 k)) s.log o) : PMF Prop) True ≤
    fixed g (σ.key.elim (pure false) fun k => Ogive.wins G.model (.of a (vector a.2 k)) σ.log o) true := by
  by_cases w : ∃ k ∈ s.σ.key, Wins G g (.of a (vector a.2 k)) s.log o
  swap; · rw [PMF.pure_apply_of_ne _ _ fun e => w (e.mp trivial)]; exact zero_le
  obtain ⟨k, hk, w1, w2⟩ := w
  rw [h.ideal.2.2.1] at hk
  refine (PMF.coe_le_one _ _).trans_eq (Eq.symm ?_)
  rw [show σ.key = some k from hk, Option.elim_some, Ogive.wins, Threshold.Witness.fixed_map, w1, PMF.pure_map,
    ← PMF.pure_apply_self true]
  exact congrArg (PMF.pure · true) (@decide_eq_true _ (_) ⟨trivial, h.log.new fit w2⟩)
end Refine.Ogive.Play.Pairs
