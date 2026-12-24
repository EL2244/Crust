import Rime.Proof.Identity.Game.ShakePlan
import Rime.Proof.Identity.Std
open Common.Hop Rime.Identity
noncomputable section
namespace Rime.Shake.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool
open scoped ENNReal
variable {L : ℕ} {VK σ α : Type} (S : Coded L VK σ) (d : σ)
namespace Formatted
theorem law_random {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : (z : Z) → Option (V z)) :
    (lawWith (Env.random ν).answer p T).map Prod.fst = lazy ν p T := by
  induction p generalizing T with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b T))
  | ask z k ih =>
    refine (PMF.map_bind ..).trans ?_
    cases e : T z with
    | some v =>
      have a : (Env.random ν).answer z T = .pure (v, T) := by simp only [Env.random, e]
      rw [a, lazy_ask_some _ e]; exact (PMF.pure_bind ..).trans (ih v T)
    | none =>
      have a : (Env.random ν).answer z T = (ν z).map fun v => (v, update T z (some v)) := by simp only [Env.random, e]
      rw [a, lazy_ask_none _ e]; exact (PMF.bind_map ..).trans (congrArg _ (funext fun v => ih v _))
theorem pr_random {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) :
    (Env.random ν).Pr p = (lazy ν ((fun P : Prop => decide P) <$> p) (fun _ => none) true).toReal := by
  have e : (Env.random ν).law p = lazy ν p fun _ => none :=
    (PMF.pure_bind _ fun s => (lawWith (Env.random ν).answer p s).map Prod.fst).trans (law_random ν p _)
  refine congrArg ENNReal.toReal ?_
  rw [e, lazy_map, map_true, prop_true]
  exact congrArg _ (funext fun P => by by_cases h : P <;> simp [indB, h])
def out (a : Option (Rime.Signed × σ)) : Bytes × σ := a.elim ([], d) fun y => (format y.1.1 y.1.2, y.2)
def send : (c : Hash ⊕ Rime.Signed × Key) → Prog (Hash ⊕ Bytes) (Two (Ans L) fun _ => Option σ) (Signs L σ c)
  | .inl z => call (Sum.inl z)
  | .inr (y, _) => if y.1.length < 256 then call (Sum.inr (format y.1 y.2)) else pure none
theorem strip_run (X : VK → Prog (Hash ⊕ Rime.Signed × Key) (Signs L σ) (Option (Rime.Signed × σ))) (vk : VK) :
    (strip L VK d).run X vk = out d <$> (X vk).via send := by
  have (p : Prog (Hash ⊕ Rime.Signed × Key) (Signs L σ) (Option (Rime.Signed × σ))) (U) :
      Prod.fst <$> (p.serve (strip L VK d).host () >>= fun r => (strip L VK d).last r.1 r.2).serve (keeps (strip L VK d).ν) U =
        out d <$> p.via send := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih =>
      rcases x with z | ⟨y, r⟩
      · exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
      · have a : (strip L VK d).host (.inr (y, r)) () = if y.1.length < 256 then
            .ask (.inl (.inr (format y.1 y.2))) fun r => .ret (r, ()) else .ret (none, ()) := rfl
        show Prod.fst <$> (((strip L VK d).host (.inr (y, r)) ()).bind _ >>= _).serve _ U = out d <$> (send (.inr (y, r))).bind _
        rw [a, send]
        split_ifs
        · exact congrArg (Prog.ask (Sum.inr (format y.1 y.2))) (funext ih)
        · exact ih none
  exact this _ _
abbrev Kept (VK σ : Type) := Key × VK × List (Bytes × Option σ)
def oracle (xi : Key) (c : Hash ⊕ Bytes) (l : List (Bytes × Option σ)) :
    Code L (Two (Ans L) (fun _ => Option σ) c × List (Bytes × Option σ)) := (coded S).oracle xi c l
def passes (vk : VK) (m : Bytes) (s : σ) : Code L Prop := (coded S).verify vk m s
def answers (c : Hash ⊕ Rime.Signed × Key) (s : Kept VK σ) : Code L (Signs L σ c × Kept VK σ) :=
  (fun r => (r.1, s.1, s.2.1, r.2)) <$> (send c).serve (oracle S s.1) s.2.2
def last (a : Option (Rime.Signed × σ)) (s : Kept VK σ) : Code L Bool :=
  (fun P : Prop => decide (P ∧ (out d a).1 ∉ s.2.2.map Prod.fst)) <$> passes S s.2.1 (out d a).1 (out d a).2
theorem hedged_eq (X) : hedged S ((strip L VK d).run X) = (Game.on (lawU L)
    (do let xi ← sample (unif Key); let vk ← S.key xi; pure (vk, xi, vk, [])) (answers S) (last S d)).chance X := by
  have run (xi : Key) (vk : VK) (p : Prog (Hash ⊕ Rime.Signed × Key) (Signs L σ) (Option (Rime.Signed × σ))) (l) :
      ((out d <$> p.via send).serve (oracle S xi) l >>= fun r => (fun P : Prop => decide (P ∧ r.1.1 ∉ r.2.map Prod.fst)) <$>
        passes S vk r.1.1 r.1.2) = p.serve (answers S) (xi, vk, l) >>= fun r => last S d r.1 r.2 := by
    induction p generalizing l with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
    | ask c k ih =>
      show ((out d <$> (send c >>= fun r => (k r).via send)).serve _ l >>= _) =
        (answers S c (xi, vk, l) >>= fun r => (k r.1).serve (answers S) r.2) >>= _
      rw [_root_.map_bind, serve_bind', LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, answers, bind_map_left]
      exact congrArg _ (funext fun r => ih r.1 r.2)
  refine (pr_random ..).trans (Eq.trans ?_ (chance_on ..).symm)
  refine congrArg (fun p => (lazy (lawU L) p (fun _ => none) true).toReal) (congrArg (Prog.draw _) (funext fun xi => ?_))
  show (fun P : Prop => decide P) <$> ((S.key xi >>= fun vk => (pure (vk, xi) : Code L (VK × Key))) >>= fun k =>
      ((strip L VK d).run X k.1).serve (oracle S k.2) [] >>= fun r => passes S k.1 r.1.1 r.1.2 >>= fun P =>
        pure (P ∧ r.1.1 ∉ r.2.map Prod.fst)) =
    (S.key xi >>= fun vk => (pure (vk, xi, vk, []) : Code L (VK × Kept VK σ))) >>= fun y =>
      (X y.1).serve (answers S) y.2 >>= fun r => last S d r.1 r.2
  simp only [_root_.map_bind, ← run, strip_run, bind_pure_comp, Functor.map_map, bind_map_left]
  exact congrArg _ (funext fun vk => congrArg _ (funext fun r => congrArg (· <$> _) (funext fun P => decide_eq_decide.2 Iff.rfl)))
end Formatted
open Rime.Shake.Identity.Formatted
theorem formats : Plan.Formats := fun L VK σ S (d : σ) X => by
  have : ∀ z, Countable (Ans L z) := fun z => by cases z <;> infer_instance
  refine le_of_le_of_eq ?_ (hedged_eq S d X).symm
  refine on_le _ (fun _ s t => s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ ∀ e ∈ t.2.2, ∃ y ∈ s.2.2, unformat e.1 = some y)
    (fun g F F' e => ?_) (fun g c s t F F' r e => ?_) (fun g a s t r => ?_) X
  · simp only [fixed_bind, Hyb.avg_bind', fixed_pure, avg_pure]
    exact Hyb.avg_mono _ fun xi => Hyb.avg_mono _ fun vk => e _ _ _ ⟨rfl, rfl, nofun⟩
  · obtain ⟨xi, vk, l⟩ := s
    obtain ⟨_, _, l'⟩ := t
    obtain ⟨rfl, rfl, r⟩ := r
    rcases c with z | ⟨y, rnd⟩
    · exact (avg_pure ..).trans_le (le_of_le_of_eq (e _ _ _ ⟨rfl, rfl, r⟩) (avg_pure ..).symm)
    · by_cases h : y.1.length < 256
      · have u := unformat_format y.2 h
        have a : answers S (.inr (y, rnd)) (xi, vk, l') = (fun o => (o, xi, vk, (format y.1 y.2, o) :: l')) <$>
            (sample (unif Key) >>= S.sign xi y.1 y.2) := by
          rw [answers, Formatted.send, if_pos h]
          refine (congrArg _ (bind_pure (oracle S xi (.inr (format y.1 y.2)) l'))).trans ?_
          simp only [Formatted.oracle, SigScheme.oracle, coded, u, Option.elim]
          exact Functor.map_map ..
        simp only [if_neg (not_le.2 h)]
        rw [a, fixed_map, fixed_map, avg_map, avg_map]
        refine Hyb.avg_mono _ fun o => e _ _ _ ⟨rfl, rfl, fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨y, List.mem_cons_self, u⟩
        · exact (r z hz).imp fun y hy => ⟨List.mem_cons_of_mem _ hy.1, hy.2⟩
      · have a : answers S (.inr (y, rnd)) (xi, vk, l') = pure (none, xi, vk, l') := by rw [answers, Formatted.send, if_neg h]; rfl
        simp only [if_pos (not_lt.1 h)]
        rw [a]
        exact (avg_pure ..).trans_le (le_of_le_of_eq (e _ _ _ ⟨rfl, rfl, r⟩) (avg_pure ..).symm)
  · rcases a with _ | y
    · exact (show PMF.pure false true = 0 by simp).trans_le zero_le
    · simp only [Option.elim_some]
      rw [fixed_map, map_true]
      by_cases h : y.1.1.length < 256 ∧ y.1 ∉ s.2.2
      · have u := unformat_format y.1.2 h.1
        have n : format y.1.1 y.1.2 ∉ t.2.2.map Prod.fst := fun m => by
          obtain ⟨e, he, ee⟩ := List.mem_map.1 m
          obtain ⟨z, hz, ez⟩ := r.2.2 e he
          rw [ee, u] at ez
          exact h.2 ((show y.1 = z from Option.some.inj ez).symm ▸ hz)
        have a : last S d (some y) t = (fun b : Bool => decide (b = true ∧ format y.1.1 y.1.2 ∉ t.2.2.map Prod.fst)) <$>
            S.verify s.2.1 y.1.1 y.1.2 y.2 := by
          simp only [last, Formatted.out, Formatted.passes, coded, Option.elim, u, r.2.1]
          exact (Functor.map_map ..).trans (congrArg (· <$> _) (funext fun b => decide_eq_decide.2 Iff.rfl))
        rw [a, fixed_map, map_true]
        exact Hyb.avg_mono _ fun b => by cases b <;> simp [indB, n, h]
      · exact (Hyb.avg_mono _ fun b => by simp [indB, h]).trans ((avg_const _ 0).trans_le zero_le)
end Rime.Shake.Identity
