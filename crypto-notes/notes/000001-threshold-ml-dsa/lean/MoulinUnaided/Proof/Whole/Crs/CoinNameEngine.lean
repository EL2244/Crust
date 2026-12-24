import MoulinUnaided.Proof.Whole.Crs.CoinBase
open Common MoulinUnaided.Engine.Shared MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg ofCoins Tab lazyT lazyT_map)
open Shared.Gauss.Tool.Hyb (avg_map)
open MoulinUnaided.Whole.LatticeCommit (ComKeys)
open MoulinUnaided.Whole.SeedLayer (lower Taking Narrow)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β γ : Type} {D : Finset (Fin 256)} (k : Supply D G)

abbrev Keyed' (F : Moulin.Engine.Face G) := lower F (ComKeys G) Unit
inductive Kin : Moulin.Engine.Mid (Keyed' F) β → Moulin.Engine.Mid (coordinator (Named F D)) β → Prop
  | ret (a) : Kin (.ret a) (.ret a)
  | coin (n f f') : (∀ i, Kin (f i) (f' i)) → Kin (.coin n f) (.coin n f')
  | base (y f f') : (∀ r, Kin (f r) (f' r)) → Kin (.ask (.base (y, none)) f) (.ask (.base (.inl (y, none))) f')
  | draw (b l f f') : (∀ r, Kin (f r) (f' r)) → Kin (.ask (.draw b l) f) (.ask (.draw b l) f')
  | enter (v K i e f f') : (∀ j ∈ e.t.old, K j = (k.1.ring i).1 j) → (∀ r, Kin (f r) (f' r)) →
      Kin (.ask (.enter (v, K) e) f) (.ask (.enter (v, i) e) f')
variable {k}
theorem Kin.bind {p : Moulin.Engine.Mid (Keyed' F) β} {p'} (h : Kin k p p') {f : β → Moulin.Engine.Mid (Keyed' F) γ} {f'} (hf : ∀ b, Kin k (f b) (f' b)) :
    Kin k (p >>= f) (p' >>= f') := by
  induction h with
  | ret a => exact hf a
  | coin n _ _ _ ih => exact .coin n _ _ ih
  | base y _ _ _ ih => exact .base y _ _ ih
  | draw b l _ _ _ ih => exact .draw b l _ _ ih
  | enter v K i e _ _ h _ ih => exact .enter v K i e _ _ h ih
theorem Kin.map {p : Moulin.Engine.Mid (Keyed' F) β} {p'} (h : Kin k p p') (f : β → γ) : Kin k (f <$> p) (f <$> p') := h.bind fun _ => .ret _
theorem kin_advance (b : Bool) (p : Moulin.Engine.PartyProg G β) : Kin (F := F) k (Moulin.Engine.advance b p) (Moulin.Engine.advance b p) := by
  induction p with
  | ret a => exact .ret _
  | coin n f ih => exact .coin n _ _ ih
  | ask x f ih =>
    cases x with
    | draw l => exact .draw b l _ _ ih
    | send m => exact .ret _
variable (ρ : Moulin.Engine.Rules G) (S : Moulin.Engine.Task G → Moulin.Engine.Crs G) (S' : Moulin.Engine.Task G → Moulin.Engine.Crs G) (w : Moulin.Engine.World G)
theorem kin_settle (c a p) : Kin (F := F) k (w.settle (real ρ) c a p) (w.settle (real ρ) c a p) := by
  rw [Moulin.Engine.settle_eq, Moulin.Engine.settle_eq, show w.after (real (F := Keyed' F) ρ) c a = w.after (real (F := coordinator (Named F D)) ρ) c a from
    funext fun | .inl none | .inl (some _) | .inr _ => rfl]
  exact (kin_advance _ _).map _
theorem kin_base (y : F.Q) : Kin (F := F) (β := Option (F.R y) × Moulin.Engine.World G) k
    (answer (F := Keyed' F) ρ S (real ρ) (.base (y, none)) w) (answer (F := coordinator (Named F D)) ρ S' (real ρ) (.base (.inl (y, none))) w) := by
  simp only [answer, Moulin.Engine.answer]
  by_cases h : F.outer y
  · rw [if_pos h, if_pos (by exact h)]; exact .base y _ _ fun _ => .ret _
  · rw [if_neg fun e => h e, if_neg (by exact h)]; exact .ret _
theorem kin_start (s : Moulin.Engine.Crs G) (j t) : Kin (F := F) (β := Moulin.Engine.Seen G × Moulin.Engine.World G) k (Moulin.Engine.answer ρ s (real ρ) (.start j t) w)
    (Moulin.Engine.answer ρ s (real ρ) (.start j t) w) := by
  by_cases h : w.Starts ρ j t
  · rw [Moulin.Engine.answer_start _ _ _ h, Moulin.Engine.answer_start _ _ _ h]
    exact (kin_advance _ _).bind fun | .inl x => kin_settle .. | .inr _ => .ret _
  · rw [Moulin.Engine.answer_start_not _ _ _ h, Moulin.Engine.answer_start_not _ _ _ h]; exact .ret _
theorem kin_audit (c) : Kin (F := F) (β := Option (Moulin.Engine.FirstDraws G) × Moulin.Engine.World G) k (answer ρ S (real ρ) (.audit c) w)
    (answer ρ S' (real ρ) (.audit c) w) := .ret _
theorem kin_reply (c r held off) (h : ∀ a ∈ w.runs[c]?, ∀ q, a.wait = some (some .four, q) → (w.fours.lookup a.dg.near).isSome) :
    Kin (F := F) (β := Moulin.Engine.Seen G × Moulin.Engine.World G) k (answer ρ S (real ρ) (.reply c r held off) w) (answer ρ S' (real ρ) (.reply c r held off) w) := by
  change Kin k (Moulin.Engine.answer ρ noStr _ (.reply c r held off) w) (Moulin.Engine.answer ρ noStr _ (.reply c r held off) w)
  by_cases idle : ∀ a ∈ w.runs[c]?, a.wait = none
  · rw [Moulin.Engine.answer_reply_idle _ _ _ _ _ _ idle, Moulin.Engine.answer_reply_idle _ _ _ _ _ _ idle]; exact .ret _
  simp only [not_forall] at idle
  obtain ⟨a, ha, hw⟩ := idle
  obtain ⟨⟨e, q⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
  rw [Moulin.Engine.answer_reply _ _ _ _ _ _ ha hw, Moulin.Engine.answer_reply _ _ _ _ _ _ ha hw]
  split
  swap; · exact .ret _
  refine Kin.bind ?_ fun y => kin_settle ..
  unfold Moulin.Engine.World.fourFor
  split
  · subst e
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (h a ha q hw)
    simp only [Moulin.Engine.World.four, hg]; exact .ret _
  · exact .ret _
theorem kin_gate (c v K i) (h : ∀ a ∈ w.runs[c]?, a.Leads → ∀ j ∈ a.dg.1.old, K j = (k.1.ring i).1 j) :
    Kin (F := F) (β := Option F.T × Moulin.Engine.World G) k (answer ρ S (real ρ) (.pass c (v, K)) w) (answer ρ S' (real ρ) (.pass c (v, i)) w) := by
  simp only [answer, Moulin.Engine.answer]
  rcases ha : w.runs[c]? with _ | a
  · exact .ret _
  dsimp only
  split
  swap; · exact .ret _
  next hg =>
  refine Kin.map (β := Option F.T) ?_ _
  show Kin k ((w.entry ρ noStr a).elim _ _) ((w.entry ρ noStr a).elim _ _)
  rcases e : w.entry ρ noStr a with _ | x
  · exact .ret _
  refine .enter v K i x _ _ ?_ fun _ => .ret _
  have : x.t = a.dg.1 := by
    simp only [Moulin.Engine.World.entry, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, -, _, -, rfl⟩ := e
    rfl
  exact this ▸ h a ha hg.1
variable {K : Taking F α}
theorem Kin.serve (hN : Narrow K) {p : Moulin.Engine.Mid (Keyed' F) β} {p'} (h : Kin k p p') (s : K.σ) (c : Option Moulin.Engine.Coin) :
    (ofCoins p').serve (after K k).around ((k.1, s), c) = (fun r => (r.1, (k.1, r.2), c)) <$> (ofCoins p).serve K.around s := by
  have step {δ : Type} (q : Prog K.Z K.V (δ × K.σ)) (f : δ × (Store D G × K.σ) × Option Moulin.Engine.Coin → Prog K.Z K.V (β × (Store D G × K.σ) × Option Moulin.Engine.Coin))
      (f' : δ × K.σ → Prog K.Z K.V (β × K.σ)) (e : ∀ r, f (r.1, (k.1, r.2), c) = (fun r => (r.1, (k.1, r.2), c)) <$> f' r) :
      ((fun r => (r.1, r.2, c)) <$> (fun r => (r.1, k.1, r.2)) <$> q) >>= f = (fun r => (r.1, (k.1, r.2), c)) <$> (q >>= f') := by
    rw [bind_map_left, bind_map_left, _root_.map_bind]; exact bind_congr e
  induction h generalizing s with
  | ret a => rfl
  | coin n _ _ _ ih => exact congrArg (Prog.draw _) (funext fun i => ih i s)
  | base y _ _ _ ih => exact step (K.answer (y, none) s) _ _ fun r => ih r.1 r.2
  | draw b l _ _ _ ih => exact congrArg (Prog.draw _) (funext fun i => ih i s)
  | enter v Y i e _ _ h _ ih =>
    refine (step (K.enter (v, (k.1.ring i).1) e s) _ _ fun r => ih r.1 r.2).trans ?_
    rw [← hN v Y _ e s h]; rfl
theorem kin_run (hN : Narrow K) {x : Moulin.Engine.Move (coordinator (Named F D))} {p : Moulin.Engine.Mid (Keyed' F) (x.Reply × Moulin.Engine.World G)}
    (h : Kin k p (answer ρ ((naming D G).str k.2) (real ρ) x w)) (s : K.σ × Tab K.V) (c) (g : x.Reply × Ground K k → ℝ≥0∞) :
    avg (run K ρ k x (w, ((k.1, s.1), c), s.2)) g =
      avg (Moulin.Engine.lawU 0 (Moulin.Engine.Toss.up K) p s) fun r => g (r.1.1, r.1.2, ((k.1, r.2.1), c), r.2.2) := by
  unfold run
  rw [avg_map, Moulin.Engine.Toss.lawU_upper, Moulin.Engine.Toss.lawU_upper, avg_map, avg_map]
  dsimp only
  rw [h.serve hN]
  exact (congrArg (avg · _) (lazyT_map ..)).trans (avg_map ..)
end MoulinUnaided.Whole.CrsLayer.Land
