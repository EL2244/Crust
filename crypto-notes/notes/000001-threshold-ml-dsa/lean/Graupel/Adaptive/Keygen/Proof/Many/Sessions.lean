import Graupel.Adaptive.Keygen.Proof.Many.Engine
import Graupel.Adaptive.Keygen.Proof.Net.Splits
/-! # Many key generations: falls, new sessions, and what the game keeps -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo Coins)
open Graupel.Keygen.Whole (Held)
open Net (Seat Base World Tables Transports tables later advance)
open Plays (Real)
open _root_.Graupel.Adaptive.Keygen.One (signing_corrupt fallen_corrupt signing_falls)
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ}

/-! ## Falls -/
/-- What the fall of i shows of a session, and the state after it. -/
def fell (i : Party) (a : Real T N D F) : Shown D (E := E) × Real T N D F :=
  if i.val < N ∧ #(fallen T N F a.2.2.1) + 1 < T ∧ i ∉ fallen T N F a.2.2.1 then
    (some (a.2.1.inside T a.1 i, a.2.2.1.state i), a.1, a.2.1, { a.2.2.1 with log := a.2.2.1.log.add (.corrupt i) }, a.2.2.2)
  else (none, a)
theorem real_fall (i) (a : Real T N D F) : Plays.real loads c (.fall i) a = pure (fell i a) := by
  obtain ⟨ω, s, g, l⟩ := a
  have e : Plays.real loads c (.fall i) (ω, s, g, l) = if N ≤ i.val then pure (none, ω, s, g, l) else
      (fun r => (r.1.map (s.inside T ω i, ·), ω, s, r.2)) <$> signing T N F (.corrupt i) (g, l) := rfl
  rw [e, signing_corrupt, fell]
  by_cases lt : N ≤ i.val
  · rw [if_pos lt, if_neg fun q => q.1.not_ge lt]; rfl
  · rw [if_neg lt]
    by_cases q : #(fallen T N F g) + 1 < T ∧ i ∉ fallen T N F g
    · rw [if_pos q, if_pos ⟨not_le.1 lt, q⟩]; rfl
    · rw [if_neg q, if_neg fun u => q u.2]; rfl
theorem fell_round (i) (a : Real T N D F) : (fell i a).2.2.1 = a.2.1 := by unfold fell; split_ifs <;> rfl
theorem fell_fallen {L i} {a : Real T N D F} (e : fallen T N F a.2.2.1 = List.toFinset L) (q : Falls T N L i) :
    fallen T N F (fell i a).2.2.2.1 = (L ++ [i]).toFinset := by
  rw [fell, if_pos ⟨q.1, by rw [e]; exact (Nat.add_le_add_right (List.toFinset_card_le L) 1).trans_lt q.2.2,
    by rw [e]; exact mt List.mem_toFinset.1 q.2.1⟩, fallen_corrupt, e]
  ext j; simp
def replay (L : List Party) (a : Real T N D F) : List (Shown D (E := E)) × Real T N D F :=
  L.foldl (fun b i => (b.1 ++ [(fell i b.2).1], (fell i b.2).2)) ([], a)
theorem replay_more (L i) (a : Real T N D F) :
    replay (L ++ [i]) a = ((replay L a).1 ++ [(fell i (replay L a).2).1], (fell i (replay L a).2).2) := List.foldl_concat ..
def entered (x : Party → Held) (a : Real T N D F) : Real T N D F := (a.1, { a.2.1 with held := x, round := fun _ => 22 }, a.2.2)
theorem fold_pure {Q α β : Type} {R : Q → Type} (f : β → α → β) (l : List α) (b : β) :
    l.foldlM (fun b a => (pure (f b a) : Prog Q R β)) b = pure (l.foldl f b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => exact ih _
theorem map_pure' {Q α β : Type} {R : Q → Type} (f : α → β) (l : List α) : l.mapM (fun a => (pure (f a) : Prog Q R β)) = pure (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih]; rfl
theorem law_opening (L x) (t : Answers) : lawWith (ro dist) (opening T N loads D F c L x) t =
    (Real.law T N D F).map fun a => (((replay L a).1, entered x (replay L a).2), t) := by
  have e (a : Real T N D F) : L.foldlM (fun b i => (fun r => (b.1 ++ [r.1], r.2)) <$> Plays.real loads c (.fall i) b.2) ([], a) =
      pure (replay L a) := by simp only [real_fall, map_pure]; exact fold_pure ..
  simp only [Real.law, PMF.map_bind, bind, pure, PMF.pure_map]
  iterate 3 refine congrArg (PMF.bind _) (funext fun _ => ?_)
  exact congrArg (fun p => lawWith (ro dist) (p >>= fun r : List (Shown D) × Real T N D F => (r.1, ·) <$> pure (entered x r.2)) t) (e _)
/-- A call that is no fall leaves the fallen parties as they are. -/
theorem real_still {x : Call T N F} (q : ∀ i, x ≠ .fall i) {a : Real T N D F} {t : Answers} {r}
    (hr : r ∈ (lawWith (ro dist) (Plays.real loads c x a) t).support) : fallen T N F r.1.2.2.2.1 = fallen T N F a.2.2.1 := by
  obtain ⟨ω, s, g, l⟩ := a
  rcases x with x | z | ⟨i, x, O, pad⟩ | i
  · change r ∈ (lawWith _ (ite _ _ _) t).support at hr
    split_ifs at hr with o
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rcases (signing_falls hy).1 with e | ⟨i, rfl, -⟩
      exacts [e, o.elim]
    · rw [mem_lawWith_pure.1 hr]
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
  · rw [Plays.real, Plays.answer_reply] at hr
    split_ifs at hr
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
      show fallen T N F (Plays.stores g i y.1.1) = _
      unfold Plays.stores; cases y.1.1.bind Sum.getRight? <;> rfl
    · rw [mem_lawWith_pure.1 hr]
  · exact absurd rfl (q i)

/-! ## What the network keeps -/
variable (n) in
/-- Each run has its own nonce, and each tag lies on a digest that names a run of its party. -/
structure Sound (w : World N) : Prop where
  nonce : ∀ j (i : ℕ) (a : Net.Run N), (w.runs j)[i]? = some a → ∀ r ∈ a.dg.getLast?, r.nonces j = .inl i
  few : ∀ j, (w.runs j).length ≤ n
  tags : ∀ j e d, (j, e, d) ∈ w.tags → ∃ i < n, Target N j i d
theorem Sound.put {w : World N} (u : Sound n w) {j i a e} (lt : i < (w.runs j).length) (nonce : ∀ r ∈ a.dg.getLast?, r.nonces j = .inl i)
    (ne : ∀ e' ∈ e, a.dg ≠ []) (l) : let w' := World.put { w with tape := update w.tape j l } j i a e
    w.tags ⊆ w'.tags ∧ Sound n w' := by
  refine ⟨List.subset_append_right .., fun j' i' a' run => ?_, fun j' => (length_put ..).trans_le (u.few j'), fun j' e' d q => ?_⟩
  · rw [get_put] at run
    split_ifs at run with f
    · cases run; exact f.1 ▸ f.2.1 ▸ nonce
    · exact u.nonce j' i' a' run
  · rcases List.mem_append.1 q with q | q
    · obtain ⟨e₀, q', ⟨⟩⟩ := List.mem_map.1 q
      exact ⟨i, lt.trans_le (u.few _), target_of (ne _ (Option.mem_toList.1 q')) nonce⟩
    · exact u.tags j' e' d q
theorem Sound.settle {w : World N} (u : Sound n w) {j i d p} (lt : i < (w.runs j).length) (nonce : ∀ r ∈ List.getLast? d, r.nonces j = .inl i)
    (first : d = [] → ∀ a ∈ (Net.ahead (OptionT.run p)).support, ∃ v k, a = .inr (v, k) ∧ v.echo = none) :
    ∀ r ∈ (w.settle j i d p).support, w.tags ⊆ r.2.tags ∧ Sound n r.2 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (Net.settle_eq .. ▸ hr)
  have quiet (q : d = []) := first q y.1 (Net.advance_law _ (w.tape j) ▸ (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩)
  obtain ⟨(_ | k) | ⟨v, k⟩, l⟩ := y
  · exact u.put (a := ⟨d, none, none⟩) (e := none) lt nonce nofun l
  · exact u.put (a := ⟨d, none, some k⟩) (e := some .final) lt nonce (fun _ _ q => by obtain ⟨_, _, ⟨⟩, -⟩ := quiet q) l
  · exact u.put (a := ⟨d, some (v.echo, k), none⟩) (e := v.echo) lt nonce (fun _ e q => by obtain ⟨_, _, ⟨⟩, f⟩ := quiet q; rw [f] at e; cases e) l
theorem engine_sound (tr : Transports) {w : World N} (u : Sound n w) (s C y) (X : Tables N) : ∀ r ∈ (lawWith (ro (tables N))
    (Net.engine N n C (fun e d => (call (Sum.inr (e, Net.root d)) : Net.Code N _)) (fun j i w => sample (Net.begin N s j i w))
      (fun j i r x a w => sample (Net.goes N j i r x a w)) y w) X).support, w.tags ⊆ r.1.2.tags ∧ Sound n r.1.2 := fun r hr => by
  rcases y with j | ⟨j, i, x, held⟩ <;> simp only [Net.engine] at hr
  · split_ifs at hr with l
    · have fresh : Sound n (w.fresh j) := by
        refine ⟨fun j' i a run => ?_, fun j' => ?_, u.tags⟩ <;> simp only [World.fresh] at * <;> by_cases f : j' = j
        · subst f
          rw [update_self, List.getElem?_append] at run
          split_ifs at run
          · exact u.nonce _ i a run
          · cases List.mem_singleton.1 (List.mem_of_getElem? run); nofun
        · exact u.nonce j' i a (by rwa [update_of_ne f] at run)
        · subst f; simpa using l.2
        · simpa only [update_of_ne f] using u.few j'
      exact fresh.settle (d := []) (by simp [World.fresh]) nofun (fun _ => by
        rw [Moulin.Engine.run_lift_bind]; exact (tr N ∅ 0 s j).2) _ (mem_lawWith_sample.1 hr).1
    · rw [mem_lawWith_pure.1 hr]; exact ⟨List.Subset.refl _, u⟩
  rcases run : (w.runs j)[i]? with _ | a <;> rw [run] at hr
  · rw [mem_lawWith_pure.1 hr]; exact ⟨List.Subset.refl _, u⟩
  have lt := (List.getElem?_eq_some_iff.1 run).1
  rw [Option.filter_some] at hr
  split_ifs at hr
  swap
  · rw [mem_lawWith_pure.1 hr]; exact ⟨List.Subset.refl _, u⟩
  rw [Option.elim_some] at hr
  rcases wait : a.wait with _ | y <;> rw [wait] at hr
  · rw [mem_lawWith_pure.1 hr]; exact ⟨List.Subset.refl _, u⟩
  rw [Option.elim_some] at hr
  split_ifs at hr with l
  · obtain ⟨v, -, hr⟩ := mem_lawWith_seq.1 hr
    exact u.settle lt (Net.nonce_last (u.nonce j i a run) fun q => (l.1 q).1) nofun _ (mem_lawWith_sample.1 hr).1
  · rw [mem_lawWith_pure.1 hr]
    simpa only [update_eq_self] using u.put (a := ⟨a.dg, none, none⟩) (e := none) lt (u.nonce j i a run) nofun (w.tape j)

/-! ## A draw that is read once may come first -/
theorem early {Q α γ σ : Type} {R : Q → Type} (μ : PMF γ) (H : (x : Q) → σ → PMF (R x × σ)) (H' : γ → (x : Q) → σ → PMF (R x × σ))
    (Used : σ → Prop) (stays : ∀ x s, Used s → (∀ a, H' a x s = H x s) ∧ ∀ r ∈ (H x s).support, Used r.2)
    (step : ∀ x s, (∀ a, H' a x s = H x s) ∨ H x s = μ.bind (H' · x s) ∧ ∀ a, ∀ r ∈ (H' a x s).support, Used r.2)
    (p : Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) : mean (lawWith H p s) φ = mean μ fun a => mean (lawWith (H' a) p s) φ := by
  have done (a) (p : Prog Q R α) (s) (u : Used s) : mean (lawWith (H' a) p s) φ = mean (lawWith H p s) φ := by
    induction p generalizing s with
    | ret _ => rfl
    | draw l k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b s u)).trans (mean_bind ..).symm)
    | ask x k ih =>
      refine (mean_bind ..).trans (Eq.trans ?_ (mean_bind ..).symm)
      rw [(stays x s u).1]
      exact mean_congr _ fun r hr => ih r.1 r.2 ((stays x s u).2 r hr)
  induction p generalizing s with
  | ret _ => exact (mean_const ..).symm
  | draw l k ih =>
    exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b s)).trans ((mean_comm ..).trans (congrArg _ (funext fun a => (mean_bind ..).symm))))
  | ask x k ih =>
    refine (mean_bind ..).trans (Eq.trans ?_ (congrArg _ (funext fun a => (mean_bind ..).symm)))
    rcases step x s with e | ⟨e, used⟩
    · simp only [e, ih]; exact mean_comm ..
    · rw [e, mean_bind]
      exact congrArg _ (funext fun a => mean_congr _ fun r hr => (done a _ _ (used a r hr)).symm)
end Graupel.Adaptive.Keygen.Many
