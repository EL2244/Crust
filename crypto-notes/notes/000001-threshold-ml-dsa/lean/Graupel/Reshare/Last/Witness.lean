import Graupel.Reshare.Last.Proof.Upper
import Graupel.Reshare.Last.WitnessSpec
import Graupel.Witness.Resharing.Claims
/-! # The test of the last tags: the witnesses -/
noncomputable section
namespace Graupel.Reshare.Last
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Reshare.Out.Late (noted_cases)
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} {F : Prims E L kem.CT} {g : (z : Oracles) → z.Ans}
attribute [local irreducible] rings

theorem serve_lifted (p : Prog (Move (scheme F)) Move.Reply α) (w u) :
    (fun r => (r.1, r.2.1)) <$> (lifted F p).serve (reply F) (w, u) = p.serve (model F).answer w := by
  induction p generalizing w u with
  | ret => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b w u)
  | ask x k ih =>
    refine (_root_.map_bind ..).trans ((Proof.Text.map_then ..).trans ?_)
    exact bind_congr fun r => ih r.1 r.2 _
theorem play_lifted (C) (A : Threshold.Adversary (scheme F) α) (win : Goal (scheme F) α) :
    play F C (fun y => lifted F (A y)) >>= (fun r => win r.1 r.2.1) = (model F).game C win A := by
  simp only [play, Model.game, Model.play, LawfulMonad.bind_assoc, ← serve_lifted _ _ fun _ => none, bind_map_left]
  exact bind_congr fun _ => by congr!
theorem extending : Extends := fun _ _ _ _ C A => congrArg (Env.random Oracles.dist).Pr (play_lifted C A _)
theorem reads : Reads := fun E L kem F w i d t e => by
  have all {n : ℕ} (p : Fin n → Prop) (ref : Fin n → Ref) (x : Fin n → TagIn) (t : Fin n → Key) (ek j) (ρ : Ring kem) :
      (whenever p fun k => keys (E := E) (.test (ref k) (x k) (t k))).serve (answer F ek j) ρ =
        pure (fun k => if p k then some (ρ.answer F ek j (.test (ref k) (x k) (t k))).1 else none, ρ) := by
    unfold whenever
    induction n with
    | zero => exact congrArg Prog.ret (Prod.ext (Subsingleton.elim ..) rfl)
    | succ n ih =>
      have one : (if p 0 then some <$> keys (E := E) (.test (ref 0) (x 0) (t 0)) else pure none).serve (answer F ek j) ρ =
          pure (if p 0 then some (ρ.answer F ek j (.test (ref 0) (x 0) (t 0))).1 else none, ρ) := by split_ifs <;> rfl
      rw [each, Proof.Text.serve_then, one, pure_bind, Proof.Text.serve_then, ih (fun k => p k.succ), pure_bind]
      exact congrArg Prog.ret (Prod.ext (funext fun k => by cases k using Fin.cases <;> rfl) rfl)
  simp only [reply, e, Option.elim, Due.check, Role.heard, Proof.Text.serve_map, all, map_pure]
  refine congrArg (fun b => pure (b, w)) (@if_congr _ _ _ (_) (_) _ _ _ _ ⟨fun ⟨full, ok⟩ => funext fun k => ?_, ?_⟩ rfl rfl)
  · split_ifs with p
    · obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 ((full k).2 p)
      have := ok k
      rw [if_pos p, Role.ref, if_pos ⟨p.2, .inl p.1⟩, ey] at this
      exact ey.trans (congrArg some (of_decide_eq_true (eq_true_of_ne_false (mt (congrArg some) this))).symm)
    · exact Option.not_isSome_iff_eq_none.1 (mt (full k).1 p)
  · rintro rfl
    refine ⟨fun k => by beta_reduce; split_ifs with p <;> simp [p], fun k => ?_⟩
    split_ifs with p
    · rw [Role.ref, if_pos ⟨p.2, .inl p.1⟩]
      simp only [Ring.answer, Role.tagIn, if_pos p, Option.getD_some, decide_true]
      nofun
    · nofun
theorem stores (c : Core E L) (r) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) : Leaves (fun y => ∀ t, y.1 = .inr (.stored t) →
    ∃ l o rid view s v, x = .inr (.inr (.lists l)) ∧ c.runs r = .listed o rid view s v) (c.step r x) := by
  unfold Core.step
  dsimp only
  split
  · exact nofun
  · cases c.held; exacts [nofun, Hop.leaves_map _ fun _ => nofun]
  · split_ifs; swap; exact nofun
    cases c.role _; exact nofun
    refine Proof.Text.leaves_then (P := fun y => ∃ a b, y.1 = .greeting a b) ?_ fun _ ⟨_, _, e⟩ _ u => by simp [e] at u
    unfold greet
    iterate 4 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
    exact ⟨_, _, rfl⟩
  · rename_i y e
    obtain rfl : x = .inr (.inr y) := by
      rcases x with (_ | ⟨_, _, _ | _⟩ | ⟨_, _, _, (_ | _) | _⟩ | _ | ((_ | _) | _)) | (x | _)
      case inr.inr => cases e; rfl
      case inr.inl => cases x <;> cases e
      all_goals first | cases e | (simp only [action] at e; split_ifs at e; cases e)
    refine Proof.Text.leaves_then (P := fun z => ∀ t, z.1 = .stored t → ∃ l o rid view s v, y = .lists l ∧ c.runs r = .listed o rid view s v) ?_
      fun z h t (u : Sum.inr z.1 = _) => let ⟨l, o, rid, view, s, v, a, b⟩ := h t (Sum.inr.inj u); ⟨l, o, rid, view, s, v, a ▸ rfl, b⟩
    unfold advance
    dsimp only
    split
    case h_6 => exact Graupel.Out.leaves_mono (Hop.leaves_true _) fun _ _ _ _ => ⟨_, _, _, _, _, _, rfl, ‹_›⟩
    all_goals repeat' first
      | exact Out.leaves_pure nofun | exact Hop.leaves_map _ fun _ => nofun | split_ifs
      | refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
theorem sure_leaves {P : α → Prop} {p : Prog Oracles Oracles.Ans α} (h : Leaves P p) : Sure g p P := by
  induction p with
  | ret => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ih _ (h _)
/-- Each machine that noted the key has a record. -/
def Kept (w : Config (scheme F) × Dues L) : Prop := ∀ i r k, w.1.log.Noted i r (.key k) → (w.2 i).isSome
theorem kept_step (x : Move (scheme F)) (w) (h : Kept w) : Sure g (reply F (.inl x) w) fun r => Kept r.2 := by
  refine sure_map.2 ?_
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact h
  · have grow (y j) (s : (w.2 j).isSome) : (noted F (fun i => (w.1.state i).1) w.2 (.step i r x) y j).isSome := by
      rcases noted_cases F (fun i => (w.1.state i).1) w.2 i r x y with e | ⟨_, _, _, _, _, _, _, _, -, -, -, e⟩ <;> rw [e]
      · exact s
      · by_cases b : j = i
        · subst b; rw [update_self]; rfl
        · rwa [update_of_ne b]
    rw [Model.answer]
    split_ifs
    swap; · exact fun j a k n => grow none j (h j a k n)
    refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y =>
      y.1.2 = notes (w.1.state i).1.table.pk y.1.1 ∧ ∀ t, y.1.1 = .inr (.stored t) → ∃ l o rid view s v, x = .inr (.inr (.lists l)) ∧
        Core.runs (w.1.state i).1 r = .listed o rid view s v) (by rintro (_ | e); exacts [rfl, e.elim])
      (Sure.via (g := g) (fun _ => sure_call.2 rfl) (sure_map.2 (Sure.mono (sure_leaves
        (Proof.Text.leaves_serve (stores _ r x) _ _)) fun y u => ⟨rfl, u⟩)))) ?_
    rintro ⟨⟨⟨o, n⟩, _⟩, _⟩ ⟨⟨e, said⟩, -⟩ j a k ⟨x', o', n', m, note⟩
    obtain rfl : n = notes (w.1.state i).1.table.pk o := e
    rcases List.mem_cons.1 m with e | m
    swap; · exact grow _ j (h j a k ⟨_, _, _, m, note⟩)
    cases e
    rcases o with o | o <;> cases o <;> try (simp [notes] at note; done)
    obtain ⟨l, _, _, _, _, _, rfl, now⟩ := said _ rfl
    simp [noted, now]
  · exact sure_pure.2 (by rw [if_neg fun c => c.1]; exact h)
  · exact x.elim
theorem kept_run (p : Prog (Move (scheme F)) Move.Reply α) (w) (h : Kept w) : Sure g ((lifted F p).serve (reply F) w) fun r => Kept r.2 := by
  induction p generalizing w with
  | ret => exact h
  | draw q k ih => exact fun b _ => ih b w h
  | ask x k ih => exact Sure.bind (kept_step x w h) fun r u => ih r.1 r.2 u
theorem records : Records := fun E L kem F C moment S r fits opened later many old new most => by
  refine (Control.ends E L kem F C moment S r fits opened later many old new most).trans ?_
  rw [Model.adv, ← play_lifted]
  have start (g) : Sure g (play F C fun y => lifted F (Control.moving F y.1.1 S r 0)) fun z => Kept z.2 := by
    unfold play
    exact sure_skip (p := (scheme F).setup) fun d => kept_run _ _ fun _ _ _ ⟨_, _, _, m, _⟩ => by simp at m
  generalize play F C (fun y => lifted F (Control.moving F y.1.1 S r 0)) = p at start ⊢
  have := Live.random_le Oracles.dist fun g => Live.fixed_le (g := g) (p := p)
    (f := fun z => Control.moved F S r z.1 z.2.1) (f' := fun z => pure (∀ i : Party, i.val < L.n r → (z.2.2 (r, i)).isSome))
    (f'' := fun _ => pure False) ((start g).mono fun z kept => by
      by_cases u : ∀ i : Party, i.val < L.n r → (z.2.2 (r, i)).isSome
      · rw [Live.fixed_one (p := pure _) u]; exact (PMF.coe_le_one ..).trans le_self_add
      · exact (Live.fixed_zero (p := pure _) fun ⟨⟨_, a⟩, _⟩ => u fun i v => kept _ _ _ (a i v).1).trans_le zero_le)
  rwa [chance_zero _ (p := p >>= fun _ => pure False) fun g => sure_skip fun _ => id, add_zero] at this
theorem witnesses : Witnesses := ⟨extending, reads, records⟩
end Graupel.Reshare.Last
