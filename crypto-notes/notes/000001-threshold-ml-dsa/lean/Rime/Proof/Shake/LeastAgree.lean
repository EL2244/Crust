import Rime.Proof.Game.MoveTop
import Rime.Proof.Shake.LeastCode
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Least
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Model.Moves
variable {ρ : Row} {W : World ρ.n} {σ α β γ δ : Type} (h : Fin ρ.n) {w : Encoding.Wire (setting ρ W)} (S : Coded (code w).L W.identity.VK σ)
theorem run_map {L : ℕ} (f : α → β) (p : OptionT (Code L) α) : (f <$> p).run = Option.map f <$> p.run :=
  congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)
theorem both_bind {L : ℕ} {p' : OptionT (Code L) β} {p : OptionT (Code L) α} {f : α → β} {k' : Option β → Code L δ}
    {k : Option α → Code L γ} {ε : Type} {g' : δ → ε} {g : γ → ε} (e : p' = f <$> p) (e' : ∀ o, g' <$> k' (o.map f) = g <$> k o) :
    g' <$> (p'.run >>= k') = g <$> (p.run >>= k) := by
  rw [e, run_map, bind_map_left, _root_.map_bind, _root_.map_bind, funext e']
theorem maps_of {L : ℕ} {α' β' ε ζ : Type} {p' : Code L α'} {p : Code L α} {u' : α' → ζ} {u : α → ζ} (e : u' <$> p' = u <$> p)
    (t : ζ → ε) {f' : α' → β'} {g' : β' → ε} {f : α → β} {g : β → ε} (e' : ∀ a, g' (f' a) = t (u' a)) (e'' : ∀ a, g (f a) = t (u a)) :
    g' <$> f' <$> p' = g <$> f <$> p := by
  rw [Functor.map_map, Functor.map_map, funext e', funext e'', ← Functor.map_map u' t, ← Functor.map_map u t, e]
theorem opening_mv : (opening (code (wire h w)) (carried h S) : Code (code w).L _) =
    (fun r => (r.1, mvAll h r.2)) <$> opening (code w) S := by
  refine Eq.trans ?_ (_root_.map_bind ..).symm
  refine congrArg (Prog.bind _) (funext fun seed => Eq.trans ?_ (_root_.map_bind ..).symm)
  rfl
theorem base_mv (x : Tests) (y : Model.Move ρ W) (s : Model.State ρ W) :
    (fun r => (Model.backReply h y r.1, r.2)) <$> (Model.answer x (Model.moveMove h y) (mvState h s)).via (text' h w) =
    (fun r => (r.1, mvState h r.2)) <$> (Model.answer x y s).via (text (code w)) :=
  (Hop.via_map ..).symm.trans ((congrArg (Prog.via _) (answer_up h x y s)).trans ((Hop.via_map ..).trans (congrArg _ (via_mv h w _))))
theorem answer_mv (x : Tests) (y : Move ρ W σ) (s : State ρ W σ) :
    (fun r => (backReply h y r.1, r.2)) <$> (answer x (code (wire h w)) (carried h S) (moveMove h y) (mvAll h s) : Code (code w).L _) =
    (fun r => (r.1, mvAll h r.2)) <$> answer x (code w) S y s := by
  obtain ⟨⟨seed, vk, params, runs, procs, kept, log⟩, live⟩ := s
  cases y with
  | name p =>
    exact maps_of (base_mv h (w := w) x (.name p) ⟨seed, vk, params, runs, procs, kept, log⟩)
      (fun r => (r.1, (⟨r.2, fun m => (live m).map (mvRun h)⟩ : State ρ (Model.counting W h) σ))) (fun _ => rfl) fun _ => rfl
  | request m y =>
    exact maps_of (base_mv h (w := w) x (.request m y) ⟨seed, vk, params, runs, procs, kept, log⟩)
      (fun r => (r.1, (⟨r.2, fun m => (live m).map (mvRun h)⟩ : State ρ (Model.counting W h) σ))) (fun _ => by cases y <;> rfl) fun _ => rfl
  | start j =>
    cases params with
    | none => rfl
    | some p =>
      by_cases c : j ∉ W.C
      · refine (congrArg _ (if_pos c)).trans (Eq.trans ?_ (congrArg _ (if_pos c)).symm)
        refine both_bind (round1_mv h p (seed j) j) fun o => congrArg Prog.ret (Prod.ext ?_ ?_)
        · rcases o with _ | o
          · rfl
          · exact congrArg some (back_mv h o.1)
        · simp only [mvAll, mvState, List.map_append, List.length_map, State.mk.injEq]
          refine ⟨rfl, ?_⟩
          refine Eq.trans ?_ (comp_update (Option.map (mvRun h)) live runs.length _).symm
          cases o <;> rfl
      · refine (congrArg _ (if_neg c)).trans (Eq.trans ?_ (congrArg _ (if_neg c)).symm); rfl
  | deliver m r =>
    cases params with
    | none => rfl
    | some p =>
      simp only [answer, moveMove, mvAll, mvState, Option.map_some, List.getElem?_map]
      rcases runs[m]? with _ | ⟨j, u⟩
      · rfl
      rcases live m with _ | a
      · rfl
      refine both_bind (round_mv h S x p (seed j) j a r) fun o => congrArg Prog.ret (Prod.ext ?_ ?_)
      · rcases o with _ | o
        · rfl
        · exact congrArg some (back_mv h o.1)
      · refine congrArg (State.mk _) ?_
        refine Eq.trans ?_ (comp_update (Option.map (mvRun h)) live m _).symm
        rcases o with _ | ⟨_, _ | _⟩ <;> rfl
  | recover j r =>
    cases params with
    | none => rfl
    | some p =>
      by_cases c : j ∉ W.C
      · refine (congrArg _ (if_pos c)).trans (Eq.trans ?_ (congrArg _ (if_pos c)).symm)
        refine both_bind (recover_mv h S p (seed j) j r) fun o => congrArg Prog.ret (Prod.ext ?_ ?_)
        · cases o <;> rfl
        · simp only [mvAll, mvState, List.map_append, Option.toList_map]
      · refine (congrArg _ (if_neg c)).trans (Eq.trans ?_ (congrArg _ (if_neg c)).symm); rfl
  | ack j gid =>
    by_cases c : j ∉ W.C
    · refine (congrArg _ (if_pos c)).trans (Eq.trans ?_ (congrArg _ (if_pos c)).symm)
      exact congrArg (Prog.draw _) (funext fun rnd => maps_of (u' := id) (u := id) (congrArg _ (sign_mv h S (seed j) "ack" gid rnd))
        (fun o => (o, mvAll h ⟨⟨seed, vk, params, runs, procs, kept, log⟩, live⟩)) (fun _ => rfl) fun _ => rfl)
    · refine (congrArg _ (if_neg c)).trans (Eq.trans ?_ (congrArg _ (if_neg c)).symm); rfl
section
variable (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ)
def core' (weak : Bool) (f : Output ρ W σ) (s : State ρ W σ) : Code C.L Prop :=
  s.base.description.elim (pure False) fun p => do
    (← (check C S p f.record).run).elim (pure False) fun g => do
      let l := under (G := setting ρ W) s.base.log g.gid; let msg := format f.ctx f.msg
      let a ← pointOf (fun y => text C (Ora.f y)) g.pk msg f.sig
      pure (f.ctx.length < 256 ∧ ∃ y ∈ a, if weak then ∀ j S con, (j, .bind S con msg) ∉ l else ¬ Released l y)
theorem final_core' (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W σ) (s : State ρ W σ) :
    final C S k least weak f s = (fun b => decide (b ∧ Within k least s.base)) <$> core' C S weak f s := by
  unfold final core'
  cases s.base.description with
  | none => simp
  | some p =>
    simp only [Option.elim_some, map_then]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => simp
    | some g => simp only [Option.elim_some, map_then, map_pure, and_assoc]
end
def mvOut' (f : Output ρ W σ) : Output ρ (Model.counting W h) σ := ⟨moveRec h f.record, f.ctx, f.msg, f.sig⟩
theorem core_mv (weak : Bool) (f : Output ρ W σ) (s : State ρ W σ) :
    (core' (code (wire h w)) (carried h S) weak (mvOut' h f) (mvAll h s) : Code (code w).L _) = core' (code w) S weak f s := by
  have b {l : List (Party (setting ρ W) × Note (setting ρ W))} {j : Party (setting ρ (Model.counting W h))} {S : SignerSet (setting ρ (Model.counting W h))} {c m} :
    (j, Note.bind S c m) ∈ l.map (fun y => (y.1, mvNote h y.2)) ↔ (j, Note.bind (G := setting ρ W) S c m) ∈ l := mem_mv (W := W) h (y := .bind S c m)
  have g {l : List (Party (setting ρ W) × Note (setting ρ W))} {j : Party (setting ρ (Model.counting W h))} {c m} :
    (j, Note.answer c m) ∈ l.map (fun y => (y.1, mvNote h y.2)) ↔ (j, Note.answer (G := setting ρ W) c m) ∈ l := mem_mv (W := W) h (y := .answer c m)
  obtain ⟨⟨seed, vk, params, runs, procs, kept, log⟩, live⟩ := s
  cases params with
  | none => rfl
  | some p =>
    refine (congrArg (fun u : Step (code w) _ => u.run >>= _) (check_mv h S p f.record)).trans ?_
    refine (congrArg (· >>= _) (run_map ..)).trans ((bind_map_left ..).trans (congrArg _ (funext fun o => ?_)))
    cases o with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.elim_some, mvAll, mvState, mvOut', under_log, Released, b, g]
      rfl
end Rime.Shake.Least
