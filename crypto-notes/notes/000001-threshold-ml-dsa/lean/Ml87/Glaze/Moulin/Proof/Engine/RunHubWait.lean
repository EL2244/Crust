import Ml87.Glaze.Moulin.Proof.Engine.RunHub
import Ml87.Glaze.Moulin.Proof.Engine.RunHubTag
import Ml87.Glaze.Moulin.Proof.Engine.RunSwap
-- A copy of `Moulin.Proof.Engine.RunHubWait`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {i : ℕ}
  {s : Crs G} {μ : Mode F} {φ : Payoff U α}
structure Pending (ρ : Rules G) (i : ℕ) (w : World G) (b : Run G) (e : Option Echo) : Prop where
  (sane : w.Sane ρ) (run : w.runs[i]? = some b) (leads : b.Leads) (wait : ∃ k, b.wait = some (e, k))
variable {w : World G} {b : Run G} {e : Option Echo}
theorem Pending.kept (h : Pending ρ i w b e) : b.kept = none := by
  obtain ⟨k, hk⟩ := h.wait
  cases hb : b.kept with
  | none => rfl
  | some _ => rw [h.sane.kept b (List.mem_of_getElem? h.run) (by simp [hb])] at hk; cases hk
theorem Pending.moves {x : Move F} {w'} (h : Pending ρ i w b e) (hm : Moves ρ s μ x w w') (hx : ¬ x.Touches i) :
    Pending ρ i w' b e := ⟨h.sane.moves hm, hm.other hx h.run, h.leads, h.wait⟩
theorem Pending.fourFor (h : Pending ρ i w b e) {u y} (hy : y ∈ (lawU H U (w.fourFor μ e b.dg) u).support) :
    Pending ρ i y.1.2 b e ∧ y.1.2.runs = w.runs ∧ y.1.2.tags = w.tags := by
  unfold World.fourFor at hy
  split at hy
  · have h4 := fourth_of_law hy
    exact ⟨⟨h.sane.fourth h4, h4.frame.1 ▸ h.run, h.leads, h.wait⟩, h4.frame.1, h4.frame.2.1⟩
  · cases (PMF.mem_support_pure_iff _ _).1 hy; exact ⟨h, rfl, rfl⟩
theorem Pending.touch (h : Pending ρ i w b e) (c r held off K u) : Engine.touch (α := α) H U i s μ (.reply c r held off) K w u =
    if w.Admits i b e r then (lawU H U (w.fourFor μ e b.dg) u).map fun y =>
      (y.1.2.got μ b e r held off y.1.1, some ⟨s, μ, K, y.1.2, y.1.2.heard μ b e r off, y.2⟩) else .pure (noGot, none) := by
  obtain ⟨k, hk⟩ := h.wait
  simp only [Engine.touch, h.run, Option.bind_some, hk, Option.map_some]
variable (H ρ i s μ φ) in
def resume (y : Paused U α) (x : FirstDraws G) (k : Cont G) (p : PartyProg G (Option (Kept G))) : ℝ≥0∞ :=
  mean (lawU H U (advance (μ.exact i) p) y.u) fun r =>
    let z := (y.w.swap i x k).after μ i (y.a.swap x k) r.1; earns H U ρ s μ φ (y.K z.1) z.2 r.2
theorem awaits_value (hμ : μ.Hides)
    (hφ0 : ∀ f (w : World G) u, w.Sane ρ → (∀ a ∈ w.runs[i]?, a.Leads → a.kept = none) → φ f w u = 0)
    (hφ : ∀ f (w : World G) u x k, φ f (w.swap i x k) u = φ f w u) (x : FirstDraws G) (k : Cont G) (A : Att F α) {u}
    (h : Pending ρ i w b e) : earns H U ρ s μ φ A (w.swap i x k) u =
      mean (awaits H U ρ i s μ A w u) fun r => r.2.elim 0 fun y => resume H ρ i s μ φ y x k (k r.1).run := by
  induction A generalizing w u with
  | ret f =>
    rw [earns_ret, hφ, awaits, mean_pure]
    exact hφ0 f w u h.sane fun a ha _ => by cases h.run.symm.trans ha; exact h.kept
  | coin n f ih => rw [earns_coin, awaits, mean_bind]; exact congrArg _ (funext fun c => ih c h)
  | ask y K ih =>
    rw [earns_ask, awaits]
    have hb := swap_get (x := x) (k := k) h.run
    have dead {y : Move F} (hm : Moves ρ s μ y (w.swap i x k) ((w.swap i x k).drop i (b.swap x k))) (A u) :
        earns H U ρ s μ φ A ((w.swap i x k).drop i (b.swap x k)) u = 0 :=
      earns_dead hφ0 (a := { b.swap x k with wait := none }) (h.sane.swap.moves hm)
        (by simp [World.drop, (List.getElem?_eq_some_iff.1 hb).1]) rfl h.kept A u
    split
    next hy =>
      cases y with
      | reply c r held off =>
        obtain rfl : c = i := hy
        obtain ⟨k₀, hk⟩ := h.wait
        have hw : (b.swap x k).wait = some (e, k) := by simp [Run.swap, hk]
        rw [h.touch, lawMove, answer_reply ρ s μ r held off hb hw]
        by_cases hA : w.Admits c b e r
        · rw [if_pos hA, if_pos (admits_swap.2 hA), lawU_bind, mean_bind, mean_map]
          rw [show (b.swap x k).dg = b.dg from rfl, fourFor_swap hμ, lawU_map, mean_map]
          refine mean_congr _ fun z hz => ?_
          have hl : ∀ b ∈ z.1.2.runs[c]?, b.Leads := fun b' hb' => by
            cases (h.fourFor hz).1.run.symm.trans hb'; exact h.leads
          simp only [Option.elim_some, resume]
          rw [settle_eq, lawU_map, mean_map, heard_swap hμ hl, got_swap hμ hl,
            decide_eq_true (p := ((z.1.2.heard μ b e r off).swap x k).Leads) h.leads, Bool.true_and]
        · rw [if_neg hA, if_neg (mt admits_swap.1 hA), lawU_pure, mean_pure, mean_pure]
          exact dead (.refuse (r := r) (held := held) (off := off) hb (by simp [hw])) _ _
      | audit c =>
        obtain rfl : c = i := hy
        have hk : (b.swap x k).kept = none := h.kept
        have : answer ρ s μ (.audit c) (w.swap c x k) = pure (some x, (w.swap c x k).drop c (b.swap x k)) := by
          simp only [answer, hb, Option.filter, hk, Option.isNone_none, if_true, Option.elim_some, World.drop]; rfl
        rw [lawMove, this, lawU_pure, mean_pure, touch, mean_pure]
        · exact dead (.audit hb hk) _ _
        · rintro _ _ _ _ _ ⟨⟩
      | _ => exact hy.elim
    next hy =>
      rw [lawMove, answer_swap hμ h.run h.leads y (fun h' => (hy h').elim), lawU_map, mean_map, mean_bind]
      exact mean_congr _ fun r hr => ih _ (h.moves (moves_of_law hr) hy)
structure Follows (ρ : Rules G) (i : ℕ) (s : Crs G) (μ : Mode F) (b : Run G) (got : Got G) (y : Paused U α) : Prop where
  (str : y.s = s) (mode : y.μ = μ) (there : y.w.runs[i]? = some b) (sane : ∀ z, (y.w.after μ i y.a z).2.Sane ρ)
  (rest : b.dg.2 ≠ [] → got.rest = b.rest)
  (run : ∃ r : Common G, got.body = r.body ∧ y.a = { b with dg := (b.dg.1, r :: b.dg.2), rest := got.rest, given := got.given })
theorem awaits_next (hcode : ∀ c ≠ i, ∀ D j x m k, Next (μ.code c D j x).run (.inr (m, k)) → m.echo = none)
    (A : Att F α) {u} (h : Pending ρ i w b e) {got y} (hr : (got, some y) ∈ (awaits H U ρ i s μ A w u).support) :
    Follows ρ i s μ b got y ∧ ∀ n ∈ e, n ≠ .final → got.coin = w.coin n b.dg := by
  induction A generalizing w u with
  | ret f => cases (PMF.mem_support_pure_iff _ _).1 hr
  | coin n f ih => obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih c h hc
  | ask x K ih =>
    rw [awaits] at hr
    split at hr
    next hx =>
      cases x with
      | reply c r held off =>
        rw [h.touch] at hr
        split at hr
        next hA =>
          obtain ⟨z, hz, hzr⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
          cases hzr
          obtain ⟨h1, h2, h3⟩ := h.fourFor hz
          obtain ⟨k, hk⟩ := h.wait
          refine ⟨⟨rfl, rfl, h1.run, fun y => h1.sane.replied h1.run hk (h2 ▸ hA.1) off y, fun hb => if_neg hb, r, rfl, rfl⟩, ?_⟩
          rintro n rfl -
          show z.1.2.coin n b.dg = _
          unfold World.coin World.tag; rw [h3]
        next => cases (PMF.mem_support_pure_iff _ _).1 hr
      | audit c => cases (PMF.mem_support_pure_iff _ _).1 hr
      | _ => exact hx.elim
    next hx =>
      obtain ⟨r, hm, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      have hm := moves_of_law hm
      refine (ih _ (h.moves hm hx) hr).imp_right fun h' n hn hg => (h' n hn hg).trans ?_
      have hl : (honest b.dg.1.old).head? = some b.party := h.leads
      simp only [World.coin, hl, Option.bind_some, hm.tag_kept hx hcode h.sane h.run h.leads hg]
end Moulin.Engine
