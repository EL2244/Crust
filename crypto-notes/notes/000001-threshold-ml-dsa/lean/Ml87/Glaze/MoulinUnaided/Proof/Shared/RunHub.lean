import Ml87.Glaze.Moulin.Proof.Engine.RunHubWait
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RunSwap
-- A copy of `MoulinUnaided.Proof.Shared.RunHub`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type}
structure Paused (U : Upper F) (α : Type) where
  (S : Moulin.Engine.Task G → Crs G) (μ : Mode F) (K : Seen G → Att F α) (w : World G) (a : Run G) (u : U.σ)
variable (H : Bytes → Out) (U : Upper F) (ρ : Rules G) (i : ℕ)
section
variable (S : Moulin.Engine.Task G → Crs G) (μ : Mode F)
def touch : (x : Move F) → (x.Reply → Att F α) → World G → U.σ → PMF (Got G × Option (Paused U α))
  | .reply _ r held off, K, w, u => match w.runs[i]?.bind fun a => a.wait.map fun p => (a, p.1) with
    | some (a, e) => if w.Admits i a e r then (lawU H U (w.fourFor μ e a.dg) u).map fun y =>
        (y.1.2.got μ a e r held off y.1.1, some ⟨S, μ, K, y.1.2, y.1.2.heard μ a e r off, y.2⟩) else .pure (noGot, none)
    | none => .pure (noGot, none)
  | _, _, _, _ => .pure (noGot, none)
def awaits : Att F α → World G → U.σ → PMF (Got G × Option (Paused U α))
  | .ret _, _, _ => .pure (noGot, none)
  | .coin n k, w, u => (PMF.uniformOfFintype (Fin (n + 1))).bind fun c => awaits (k c) w u
  | .ask x K, w, u => if x.Touches i then touch H U i S μ x K w u else
    (lawMove H U ρ S μ x w u).bind fun r => awaits (K r.1.1) r.1.2 r.2
abbrev Begun (U : Upper F) (α : Type) := Scene G × Party G × Option (Paused U α)
def begins : (x : Move F) → (x.Reply → Att F α) → World G → U.σ → Option (Begun U α)
  | .start j t, K, w, u => if w.runs.length = i ∧ w.Starts ρ j t ∧ (honest t.old).head? = some j then
      some (scene ρ (S t) t, j, some ⟨S, μ, K, w.push (.fresh j t noSec), .fresh j t noSec, u⟩) else none
  | _, _, _, _ => none
def before : Att F α → World G → U.σ → PMF (Option (Begun U α))
  | .ret _, _, _ => .pure none
  | .coin n k, w, u => (PMF.uniformOfFintype (Fin (n + 1))).bind fun c => before (k c) w u
  | .ask x K, w, u => (begins U ρ i S μ x K w u).elim
    ((lawMove H U ρ S μ x w u).bind fun r => before (K r.1.1) r.1.2 r.2) fun y => .pure (some y)
end
def hubAt : Network G (Option (Paused U α))
  | _, none => .pure (noGot, none)
  | m, some y => let z := y.w.after y.μ i y.a (.inr (m, noCont)); awaits H U ρ i y.S y.μ (y.K z.1) z.2 y.u
def ending (φ : Payoff U α) (kept : Kept G) : Option (Paused U α) → ℝ≥0∞
  | none => 0
  | some y => let z := y.w.after y.μ i y.a (.inl (some kept)); earns H U ρ y.S y.μ φ (y.K z.1) z.2 y.u
variable {U} in
structure Paused.Fit (y : Paused U α) (S : Moulin.Engine.Task G → Crs G) (μ : Mode F) (D : Scene G) (j : Party G) : Prop where
  (str : y.S = S) (mode : y.μ = μ) (seat : y.a.party = j) (scene : D = scene ρ (S y.a.dg.1) y.a.dg.1) (leads : y.a.Leads)
  (there : ∃ b ∈ y.w.runs[i]?, b.Leads) (kept : y.a.kept = none) (rest : y.a.dg.2 = [] → y.a.rest = none)
  (sane : ∀ z, (y.w.after μ i y.a z).2.Sane ρ)
variable {H U ρ i} {S : Moulin.Engine.Task G → Crs G} {μ : Mode F}
theorem before_support {A : Att F α} {w u y} (h : some y ∈ (before H U ρ i S μ A w u).support) :
    ∃ t : Moulin.Engine.Task G, t.Ok ∧ (honest t.old).head? = some y.2.1 ∧ y.1 = scene ρ (S t) t := by
  induction A generalizing w u with
  | ret f => cases (PMF.mem_support_pure_iff _ _).1 h
  | coin n k ih => obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ih c hc
  | ask x K ih =>
    rw [before] at h
    cases hb : begins U ρ i S μ x K w u with
    | none => rw [hb] at h; obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ih _ hr
    | some z =>
      rw [hb] at h
      cases (PMF.mem_support_pure_iff _ _).1 h
      cases x with
      | start j t =>
        rw [begins] at hb
        split at hb
        next hs => cases hb; exact ⟨t, hs.2.1.1, hs.2.2, rfl⟩
        next => cases hb
      | _ => cases hb
variable {φ : Payoff U α}
theorem earns_dead (hφ0 : ∀ f (w : World G) u, w.Sane ρ → (∀ a ∈ w.runs[i]?, a.Leads → a.kept = none) → φ f w u = 0)
    {w : World G} {a : Run G} (hs : w.Sane ρ) (ha : w.runs[i]? = some a) (hw : a.wait = none) (hk : a.kept = none)
    (A : Att F α) (u) : earns H U ρ S μ φ A w u = 0 := by
  refine le_antisymm (earns_le (I := fun w => w.Sane ρ ∧ w.runs[i]? = some a) (fun x w w' h hm => ⟨hm.sane h.1, ?_⟩)
    (fun f w u h => (hφ0 f w u h.1 fun b hb _ => ?_).le) A ⟨hs, ha⟩ u) zero_le
  · obtain ⟨b, hb, hl⟩ := hm.grows.runs i a h.2
    rw [hb, hl.done hw]
  · cases h.2.symm.trans hb; exact hk
variable {w : World G} {b : Run G} {e : Option Echo}
theorem touch_pending (h : Pending ρ i w b e) (c r held off K u) : touch (α := α) H U i S μ (.reply c r held off) K w u =
    if w.Admits i b e r then (lawU H U (w.fourFor μ e b.dg) u).map fun y =>
      (y.1.2.got μ b e r held off y.1.1, some ⟨S, μ, K, y.1.2, y.1.2.heard μ b e r off, y.2⟩) else .pure (noGot, none) := by
  obtain ⟨k, hk⟩ := h.wait
  simp only [touch, h.run, Option.bind_some, hk, Option.map_some]
variable (H ρ i S μ φ) in
def resume (y : Paused U α) (x : FirstDraws G) (k : Moulin.Engine.Cont G) (p : PartyProg G (Option (Kept G))) : ℝ≥0∞ :=
  mean (lawU H U (advance (μ.exact i) p) y.u) fun r =>
    let z := (y.w.swap i x k).after μ i (y.a.swap x k) r.1; earns H U ρ S μ φ (y.K z.1) z.2 r.2
theorem awaits_value (hμ : μ.Hides)
    (hφ0 : ∀ f (w : World G) u, w.Sane ρ → (∀ a ∈ w.runs[i]?, a.Leads → a.kept = none) → φ f w u = 0)
    (hφ : ∀ f (w : World G) u x k, φ f (w.swap i x k) u = φ f w u) (x : FirstDraws G) (k : Moulin.Engine.Cont G) (A : Att F α) {u}
    (h : Pending ρ i w b e) : earns H U ρ S μ φ A (w.swap i x k) u =
      mean (awaits H U ρ i S μ A w u) fun r => r.2.elim 0 fun y => resume H ρ i S μ φ y x k (k r.1).run := by
  induction A generalizing w u with
  | ret f =>
    rw [earns_ret, hφ, awaits, mean_pure]
    exact hφ0 f w u h.sane fun a ha _ => by cases h.run.symm.trans ha; exact h.kept
  | coin n f ih => rw [earns_coin, awaits, mean_bind]; exact congrArg _ (funext fun c => ih c h)
  | ask y K ih =>
    rw [earns_ask, awaits]
    have hb := swap_get (x := x) (k := k) h.run
    have dead {y : Move F} (hm : Moves ρ S μ y (w.swap i x k) ((w.swap i x k).drop i (b.swap x k))) (A u) :
        earns H U ρ S μ φ A ((w.swap i x k).drop i (b.swap x k)) u = 0 :=
      earns_dead hφ0 (a := { b.swap x k with wait := none }) (hm.sane h.sane.swap)
        (by simp [World.drop, (List.getElem?_eq_some_iff.1 hb).1]) rfl h.kept A u
    split
    next hy =>
      cases y with
      | reply c r held off =>
        obtain rfl : c = i := hy
        obtain ⟨k₀, hk⟩ := h.wait
        have hw : (b.swap x k).wait = some (e, k) := by simp [Run.swap, hk]
        rw [touch_pending h, lawMove, answer_reply ρ S μ r held off hb hw]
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
        have : answer ρ S μ (.audit c) (w.swap c x k) = pure (some x, (w.swap c x k).drop c (b.swap x k)) := by
          rw [answer_audit]
          simp only [Moulin.Engine.answer, hb, Option.filter, hk, Option.isNone_none, if_true, Option.elim_some, World.drop]; rfl
        rw [lawMove, this, lawU_pure, mean_pure, touch, mean_pure]
        · exact dead (.audit hb hk) _ _
        · rintro _ _ _ _ _ ⟨⟩
      | _ => exact hy.elim
    next hy =>
      rw [lawMove, answer_swap hμ h.run h.leads y (fun h' => (hy h').elim), lawU_map, mean_map, mean_bind]
      exact mean_congr _ fun r hr => ih _ (h.moves (moves_of_law hr).base hy)
structure Follows (ρ : Rules G) (i : ℕ) (S : Moulin.Engine.Task G → Crs G) (μ : Mode F) (b : Run G) (got : Got G) (y : Paused U α) : Prop where
  (str : y.S = S) (mode : y.μ = μ) (there : y.w.runs[i]? = some b) (sane : ∀ z, (y.w.after μ i y.a z).2.Sane ρ)
  (rest : b.dg.2 ≠ [] → got.rest = b.rest)
  (run : ∃ r : Common G, got.body = r.body ∧ y.a = { b with dg := (b.dg.1, r :: b.dg.2), rest := got.rest, given := got.given })
theorem awaits_next (hcode : ∀ c ≠ i, ∀ D j x m k, Next (μ.code c D j x).run (.inr (m, k)) → m.echo = none)
    (A : Att F α) {u} (h : Pending ρ i w b e) {got y} (hr : (got, some y) ∈ (awaits H U ρ i S μ A w u).support) :
    Follows ρ i S μ b got y ∧ ∀ n ∈ e, n ≠ .final → got.coin = w.coin n b.dg := by
  induction A generalizing w u with
  | ret f => cases (PMF.mem_support_pure_iff _ _).1 hr
  | coin n f ih => obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih c h hc
  | ask x K ih =>
    rw [awaits] at hr
    split at hr
    next hx =>
      cases x with
      | reply c r held off =>
        rw [touch_pending h] at hr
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
      refine (ih _ (h.moves hm.base hx) hr).imp_right fun h' n hn hg => (h' n hn hg).trans ?_
      have hl : (honest b.dg.1.old).head? = some b.party := h.leads
      simp only [World.coin, hl, Option.bind_some, hm.base.tag_kept hx hcode h.sane h.run h.leads hg]
end MoulinUnaided.Engine.Shared
