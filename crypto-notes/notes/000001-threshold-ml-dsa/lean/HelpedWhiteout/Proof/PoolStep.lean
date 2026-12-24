import HelpedWhiteout.Proof.PoolMatch
import HelpedWhiteout.Proof.PoolRun
/-! # One call on true nonces against one call of the simulator over the game on nonces -/
noncomputable section
namespace HelpedWhiteout.Sessions.Pool
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type} (g : (z : Pt G) → Pt.Ans z)

theorem avg_seq (p : On G α) (f : α → On G β) (F : β → ℝ≥0∞) :
    avg (fixed g (p >>= f)) F = avg (fixed g p) fun a => avg (fixed g (f a)) F := by rw [fixed_bind, avg_bind]; rfl
theorem avg_fmap (p : On G α) (f : α → β) (F : β → ℝ≥0∞) : avg (fixed g (f <$> p)) F = avg (fixed g p) fun a => F (f a) := by
  rw [fixed_map, avg_map]; rfl
theorem avg_sample (p : PMF α) (F : α → ℝ≥0∞) : avg (fixed g (sample p : On G α)) F = avg p F := congrArg (avg · F) (PMF.bind_pure p)
theorem avg_ret (a : α) (F : α → ℝ≥0∞) : avg (fixed g (pure a : On G α)) F = F a := avg_pure ..
theorem avg_onH (y : Bytes) (F : Out → ℝ≥0∞) : avg (fixed g (onH y)) F = F (g (.inl (.inl y))) := avg_pure ..
theorem wide_row : G.row.wide 1 = Setting.gauss G := by simp [Flurry.Row.wide, Setting.row, Setting.gauss]
variable (A : Mat) (s : Pair) (π : Place) (k : Nonces.Count Place) (Y : Place → Pair)
theorem avg_early (F) : avg (fixed g ((nonces (.early π)).serve (down (Nonces.real G.row A s)) (k, Y))) F =
    avg (Setting.gauss G) fun y => F (image A y, k.more π, update Y π (Y π + y)) := by
  rw [nonces, serve_call, down, avg_sample, Nonces.real, wide_row]
  refine (avg_map ..).trans (congrArg _ (funext fun y => congrArg F ?_))
  congr!
theorem avg_last (c F) (t : k.Takes G.row π c) : avg (fixed g ((nonces (.last π c)).serve (down (Nonces.real G.row A s)) (k, Y))) F =
    avg (Setting.gauss G) fun y => F (some (Flurry.scale₂ c s + (y + Y π)), k.paid π c, update Y π 0) := by
  rw [nonces, serve_call, down, avg_sample, Nonces.real, if_pos t, wide_row]
  refine (avg_map ..).trans (congrArg _ (funext fun y => congrArg F ?_))
  congr!
theorem image_hint (c) (y y' : Pair) : image A (Flurry.scale₂ c s + (y + y')) - scale c (image A s) - image A y' = image A y := by
  rw [Common.image_add, Common.image_add, Flurry.scale₂, image_scale]; abel

variable {A s k Y}
theorem step_le (hC : #G.C ≤ G.f) (hT : G.f < G.T) {i₀ : Given G} (ht : i₀.t = image i₀.a.2 s) (x : Call G) {L : Log G} {K : Kept G}
    (good : Good L K) (m : Match i₀.a.2 L K k Y) {F : x.Reply × Log G × Kept G × (Place → Pair) → ℝ≥0∞}
    {F' : (x.Reply × Log G × Kept G) × Nonces.Count Place × (Place → Pair) → ℝ≥0∞}
    (dead : ∀ r L K Y, ¬ K.Spent → F (r, L, K, Y) = 0)
    (le : ∀ r L K k Y, Match i₀.a.2 L K k Y → F (r, L, K, Y) ≤ F' ((r, L, K), k, Y)) :
    avg (fixed g (step (ahead true i₀ s) x (L, K, Y))) F ≤
    avg (fixed g ((step (sim i₀) x (L, K)).serve (down (Nonces.real G.row i₀.a.2 s)) (k, Y))) F' := by
  have stop (r) : avg (fixed g (pure (r, L, K, Y))) F ≤ avg (fixed g ((pure (r, L, K) : Low G _).serve
      (down (Nonces.real G.row i₀.a.2 s)) (k, Y))) F' := by
    rw [serve_pure, avg_ret, avg_ret]; exact le _ _ _ _ _ m
  cases x with
  | h y =>
    simp only [step, ahead, sim, serve_map, twin_readH y K _, avg_fmap]
    exact avg_le_avg fun _ _ => le _ _ _ _ _ m
  | com x sd =>
    simp only [step, ahead, sim, serve_map, twin_readCom x sd K _, avg_fmap]
    exact avg_le_avg fun _ _ => le _ _ _ _ _ m
  | lend j β n =>
    simp only [step]; split_ifs
    swap; · exact stop _
    simp only [ahead, sim, StateT.run, serve_map, serve_seq, serve_sample, serve_pure, avg_fmap, avg_seq, avg_sample, avg_ret]
    refine le_of_le_of_eq ?_ (avg_early g _ s (β.rid, n) k Y _).symm
    refine avg_le_avg fun y _ => avg_le_avg fun δ _ => le _ _ _ _ _ ?_
    exact m.more (grows_lent (π := (β.rid, n)) (by rfl) (by rfl)) (by rfl) (by rfl) (by rfl)
  | commit i β n =>
    simp only [step]; split_ifs
    swap; · exact stop _
    simp only [ahead, sim, StateT.run, serve_map, serve_sample, avg_fmap, avg_sample]
    exact avg_le_avg fun y _ => le _ _ _ _ _ (m.same rfl rfl rfl rfl rfl)
  | bind i β rq =>
    simp only [step]
    rcases e₀ : L.token (rq.rid, rq.k, i) with _ | t
    · exact stop _
    simp only [Option.elim]; split_ifs with c
    swap; · exact stop _
    obtain ⟨u, o⟩ := unbound good.1 e₀ c.1 c.2.1 c.2.2.1
    simp only [ahead, sim, StateT.run, serve_map, serve_seq, serve_sample, avg_fmap, avg_seq, avg_sample]
    refine avg_le_avg fun sd _ => ?_
    by_cases l : ∀ j ∈ (β.S \ G.C).erase i, (j, β, rq) ∈ L.bound
    swap
    · simp only [if_neg l, serve_seq, serve_pure, avg_seq, avg_sample, avg_ret]
      refine le_of_le_of_eq ?_ (avg_early g _ s (rq.rid, rq.k) k Y _).symm
      refine avg_le_avg fun y _ => le _ _ _ _ _ ?_
      exact m.more (grows_bound (by rfl) (by rfl)) rfl rfl rfl
    have pads := Twin.row (h := Nonces.real G.row i₀.a.2 s) β.S fun j => Twin.ite (c := j ∈ G.C)
      (twin_padOf (rq.rid, rq.k, j) (rq.L j)) (.pure (K.pad (rq.rid, rq.k, j)))
    simp only [if_pos l, if_true, serve_seq, serve_pure, serve_sample, pads _, twin_lowH _ _, avg_seq, avg_fmap, avg_sample, avg_ret, avg_onH]
    refine avg_le_avg fun pad _ => (mean_comm ..).trans_le (avg_le_avg fun out _ => ?_)
    have n : K.hint rq = none := by_contra fun n => o ⟨rq, rfl, good.2 rq n⟩
    have off := (seen_last c.1 hC c.2.2.2.2 l).trans (Nat.succ_le_succ (m.early _ o).2)
    have pos : G.f < G.m := hT.trans_le (c.1.2.1.trans (c.1.1 ▸ card_le_card c.1.2.2.1))
    by_cases tk : k.Takes G.row (rq.rid, rq.k) (clip (G := G) (sampleInBall (g (.inl (.inl (take 48 out))))))
    swap
    · refine le_of_eq_of_le ((congrArg _ (funext fun y => dead _ _ _ _ fun sp => tk ?_)).trans (avg_const _ 0)) zero_le
      exact m.takes n off (by rfl) pos sp
    rw [avg_last g _ _ _ _ _ _ _ tk]
    refine avg_le_avg fun y _ => ?_
    simp only [Option.getD_some, ht, (m.early _ o).1, image_hint, reduceCtorEq, or_false]
    refine le _ _ _ _ _ (m.last n off (by rfl) (grows_bound (by rfl) (by rfl)) ⟨rq, rfl, β, ⟨i, u⟩, fun j a => ?_⟩ m.alive (by rfl))
    by_cases e : j = i
    · subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (l j (mem_erase.2 ⟨e, a⟩))
  | answer i β n sd =>
    simp only [step]
    rcases L.token (β.rid, n, i) with _ | t
    · exact stop _
    simp only [Option.elim]
    rcases t.bound with _ | rq
    · exact stop _
    dsimp only; split_ifs
    swap; · exact stop _
    have ch := twin_challenged (h := Nonces.real G.row i₀.a.2 s) (twin_readH · K) i₀.a.2 (twin_readCom · · K) β.S rq sd
    simp only [ahead, sim, StateT.run, serve_map, serve_seq, ch _, avg_fmap, avg_seq]
    refine avg_le_avg fun o _ => ?_
    rcases o with _ | ⟨ct, c⟩
    · simp only [serve_pure, avg_ret]; exact le _ _ _ _ _ (m.same rfl rfl rfl rfl rfl)
    dsimp only; split_ifs
    · simp only [serve_pure, avg_ret]; exact le _ _ _ _ _ (m.same rfl rfl rfl rfl rfl)
    · simp only [serve_seq, serve_sample, serve_pure, avg_seq, avg_fmap, avg_sample, avg_ret]
      exact avg_le_avg fun _ _ => le _ _ _ _ _ (m.same rfl rfl rfl rfl rfl)
    · simp only [serve_pure, avg_ret]; exact le _ _ _ _ _ (m.same rfl rfl rfl rfl rfl)
end HelpedWhiteout.Sessions.Pool
