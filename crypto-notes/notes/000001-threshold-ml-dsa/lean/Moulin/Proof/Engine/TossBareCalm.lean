import Moulin.Proof.Engine.TossFix
open Common Common.Coin Shared.Circuit
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {β γ : Type} {ρ : Rules G} {s : Crs G} {w : World G}

def boxCall : Top F → Bool | .base x => decide (¬ F.outer x) | _ => false
def Calm (p : Mid F β) : Prop := p.Calls boxCall 0
theorem Calm.pure (b : β) : Calm (Pure.pure b : Mid F β) := trivial
theorem Calm.bind {p : Mid F γ} {f : γ → Mid F β} (hp : Calm p) (hf : ∀ a, Calm (f a)) : Calm (p >>= f) :=
  Calls.bind (m := 0) (m' := 0) hp fun a _ => hf a
theorem Calm.map {p : Mid F γ} (f : γ → β) (hp : Calm p) : Calm (f <$> p) := hp.bind fun _ => .pure _
theorem Calm.coin {n : ℕ} {k : Fin (n + 1) → Mid F β} (h : ∀ i, Calm (k i)) : Calm (.coin n k) := h
theorem Calm.ask {x : Top F} {k : x.Reply F → Mid F β} (hx : ∀ y, x = .base y → F.outer y) (h : ∀ r, Calm (k r)) :
    Calm (.ask x k) := by
  have hm : boxCall x = false := by
    cases x with
    | base y => simp [boxCall, hx y rfl]
    | draw => rfl
    | enter => rfl
  refine ⟨by simp [hm], fun r => ?_⟩
  simp only [hm, Bool.toNat_false, Nat.sub_zero]
  exact h r
theorem Calm.call {x : Top F} (hx : ∀ y, x = .base y → F.outer y) : Calm (Coin.call x) := Calm.ask hx fun _ => .pure _
theorem calm_advance (exact : Bool) (p : PartyProg G β) : Calm (advance (F := F) exact p) := by
  induction p with
  | ret a => exact .pure _
  | coin n k ih => exact .coin ih
  | ask x k ih =>
    cases x with
    | draw l => exact (Calm.call (by simp)).bind ih
    | send m => exact .pure _
theorem calm_settle (μ : Mode F) (c : ℕ) (a : Run G) (p : Steps G (Kept G)) : Calm (w.settle μ c a p) := by
  rw [settle_eq]; exact (calm_advance _ _).map _
theorem calm_answer (x : Move F) (h4 : ∀ e d, w.aim x = some (e, d) → e = .four → (w.fours.lookup d.near).isSome) :
    Calm (answer ρ s (real ρ s) x w) := by
  cases x with
  | base y =>
    simp only [answer]; split
    · next hy => exact (Calm.call fun y' e => by cases e; exact hy).map _
    · exact .pure _
  | look => exact .pure _
  | audit c => exact .pure _
  | start j t =>
    by_cases hs : w.Starts ρ j t
    · rw [answer_start ρ s _ hs]
      exact (calm_advance _ _).bind fun y => by rcases y with x | z; exacts [calm_settle .., .pure _]
    · rw [answer_start_not ρ s _ hs]; exact .pure _
  | reply c r held off =>
    rcases hc : w.runs[c]? with _ | a
    · rw [answer_reply_idle ρ s _ r held off (by simp [hc])]; exact .pure _
    rcases hw : a.wait with _ | ⟨e, k⟩
    · rw [answer_reply_idle ρ s _ r held off (by simp [hc, hw])]; exact .pure _
    rw [answer_reply ρ s _ r held off hc hw]
    split
    · refine Calm.bind ?_ fun y => calm_settle ..
      unfold World.fourFor
      split
      · next he =>
        subst he
        obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (h4 .four a.dg (by simp [World.aim, hc, hw]) rfl)
        simp only [World.four, hg]; exact .pure _
      · exact .pure _
    · exact .pure _
  | coin e d =>
    simp only [answer]
    split
    · split
      · next he =>
        subst he
        obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (h4 .four d rfl rfl)
        simp only [World.four, hg]; exact (Calm.pure _).map _
      · exact .pure _
    · exact .pure _
  | pass c v =>
    simp only [answer]
    cases w.runs[c]? with
    | none => exact .pure _
    | some a =>
      dsimp only; split
      · refine Calm.map _ ?_
        simp only [real]
        cases w.entry ρ s a with
        | none => exact .pure _
        | some e => exact Calm.call (by simp)
      · exact .pure _
theorem Calm.lawU {H : Bytes → Out} {U : Upper F} {base coins takes lay} (hU : IdealRules H U base coins takes lay) {p : Mid F β} (hp : Calm p)
    (u : U.σ) (c) : Engine.lawU H U p (coins u c) = (Engine.lawU H U p u).map fun r => (r.1, coins r.2 c) := by
  induction p generalizing u with
  | ret b =>
    show Engine.lawU H U (Pure.pure b) _ = PMF.map _ (Engine.lawU H U (Pure.pure b) u)
    rw [lawU_pure, lawU_pure, PMF.pure_map]
  | coin n k ih => rw [lawU_coin, lawU_coin, PMF.map_bind]; exact congrArg _ (funext fun i => ih i (hp i) u)
  | ask x k ih =>
    have e (v : U.σ) : Engine.lawU H U (.ask x k) v = (Engine.lawU H U (Coin.call x) v).bind fun r => Engine.lawU H U (k r.1) r.2 :=
      (congrArg (Engine.lawU H U · v) (call_bind x k).symm).trans (lawU_bind H U _ _ v)
    have hb : boxCall x = false := by simpa using hp.1
    have hk (r : x.Reply F) : Calm (k r) := by simpa [Calm, hb] using hp.2 r
    have hx : Engine.lawU H U (Coin.call x) (coins u c) = (Engine.lawU H U (Coin.call x) u).map fun r => (r.1, coins r.2 c) := by
      cases x with
      | base y =>
        have hy : F.outer y := by simpa [boxCall] using hb
        rw [lawU_base, lawU_base, hU.outer _ _ _ hy]
      | draw exact l => rw [lawU_draw, lawU_draw, PMF.map_comp]; rfl
      | enter v e => rw [lawU_enter, lawU_enter, hU.enter]
    rw [e, e, hx, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (hk r.1) r.2)
end Moulin.Engine
