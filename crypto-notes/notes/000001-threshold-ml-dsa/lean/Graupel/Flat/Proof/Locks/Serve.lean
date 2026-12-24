import Graupel.Flat.Proof.Plan.Lower
import Graupel.LockHides.Proof.Top
import Graupel.Proof.SignLockServe
/-! # Flat Graupel: the rules of the ideal signer case by case, and projections at a fixed table -/
noncomputable section
namespace Graupel.Flat.Signer.Locks
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps)
open scoped ENNReal

section Games
variable {I Q α Z σ τ : Type} {R : Q → Type} {V : Z → Type}
/-- A projection of states that holds on an invariant keeps the value of a run. -/
theorem val_drop {H : (x : Q) → τ → PMF (R x × τ)} {h : (x : Q) → σ → PMF (R x × σ)} {L : α → τ → ℝ≥0∞} {l : α → σ → ℝ≥0∞}
    (π : τ → σ) (J : τ → Prop)
    (step : ∀ x t, J t → (H x t).map (fun r => (r.1, π r.2)) = h x (π t) ∧ ∀ r ∈ (H x t).support, J r.2)
    (last : ∀ a t, J t → L a t = l a (π t)) (p : Prog Q R α) (t : τ) (j : J t) : val H L p t = val h l p (π t) := by
  induction p generalizing t with
  | ret a => rw [val_ret, val_ret, last a t j]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b t j)
  | ask x k ih =>
    rw [val_ask, val_ask, ← (step x t j).1, Lock.avg_push]
    exact Lock.avg_congr fun r hr => ih r.1 r.2 ((step x t j).2 r hr)
/-- Programs with one law at each fixed table have one law on drawn tables. -/
theorem lazy_same [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (e : ∀ g, fixed g p true = fixed g p' true) : lazy ν p (fun _ => none) true = lazy ν p' (fun _ => none) true := by
  have le (p p' : Prog Z V Bool) (e : ∀ g, fixed g p true = fixed g p' true) :
      lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by rw [e, one_mul, add_zero]; exact le_self_add
  exact le_antisymm (le p p' e) (le p' p fun g => (e g).symm)
/-- The same projection between games, at each fixed table. -/
theorem on_drop [∀ z, Countable (V z)] {ν : (z : Z) → PMF (V z)} {H : (x : Q) → τ → Prog Z V (R x × τ)}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {L : α → τ → Prog Z V Bool} {l : α → σ → Prog Z V Bool} {F : Prog Z V (I × τ)}
    {f : Prog Z V (I × σ)} (π : τ → σ) (J : τ → Prop)
    (first : ∀ g, (fixed g F).map (fun y => (y.1, π y.2)) = fixed g f) (start : ∀ g, ∀ y ∈ (fixed g F).support, J y.2)
    (step : ∀ g x t, J t → (fixed g (H x t)).map (fun r => (r.1, π r.2)) = fixed g (h x (π t)) ∧
      ∀ r ∈ (fixed g (H x t)).support, J r.2)
    (last : ∀ g a t, J t → fixed g (L a t) = fixed g (l a (π t))) (A : I → Prog Q R α) :
    (Game.on ν F H L).chance A = (Game.on ν f h l).chance A := by
  rw [chance_on, chance_on, lazy_same ν fun g => ?_]
  rw [Lock.fixed_play, Lock.fixed_play, ← first, Lock.avg_push]
  exact Lock.avg_congr fun y hy => val_drop π J (step g) (fun a t j => by rw [last g a t j]) _ _ (start g y hy)
theorem support_leaves {β : Type} {P : β → Prop} (g : (z : Z) → V z) {p : Prog Z V β} (l : Leaves P p) :
    ∀ y ∈ (fixed g p).support, P y := by
  induction p with
  | ret a => intro y hy; obtain rfl : y = a := by simpa [fixed] using hy
             exact l
  | draw q k ih =>
    intro y hy
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hy
    exact ih b (l b) y hb
  | ask z k ih => exact ih _ (l _)
end Games

instance : ∀ z : Base, Countable z.Ans := by rintro (_ | _) <;> infer_instance
instance : ∀ z : Inner, Countable z.Ans := by rintro ((_ | _) | _) <;> infer_instance

variable {Q' Z β γ ρ δ σ : Type} {R : Q' → Type} {V : Z → Type} (c : Code R V β γ ρ δ σ) {C : Caps} {pk : PK}
  {t : Tries β δ} (s : σ)
/-- A call fix is granted on the block b. -/
def Room (C : Caps) (t : Tries β δ) (x : Fix) (b : β) : Prop :=
  t.blocks[x.no]? = some b ∧ t.stage x.τ = .new ∧ (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries
theorem serve_ora (z) : c.serve C pk (.ora z) (t, s) = (fun r => (r.1, t, r.2)) <$> c.ora z s := rfl
theorem serve_more (x) : c.serve C pk (.more x) (t, s) = (fun
    | some r => (some r.1, { t with blocks := t.blocks ++ r.2.1 }, r.2.2) | none => (none, t, s)) <$>
      c.more x t.blocks.length s := rfl
theorem serve_fix {x b} (h : Room C t x b) : c.serve C pk (.use (.fix x)) (t, s) =
    (fun r => (some r.1, { t.put x.τ (.fixed r.2) with used := (x.no, x.k) :: t.used }, s)) <$> c.fixes x b s := by
  simp only [Code.serve, h.1, h.2.1, if_pos h.2.2]
theorem serve_full {x} (h : ¬ ∃ b, Room C t x b) : c.serve C pk (.use (.fix x)) (t, s) = pure (none, t, s) := by
  simp only [Code.serve]
  split
  · exact if_neg fun k => h ⟨_, ‹_›, ‹_›, k⟩
  · rfl
theorem serve_opens {τ d} (h : t.stage τ = .fixed d) (msg W) : c.serve C pk (.use (.opens τ msg W)) (t, s) =
    digest (c.hash s) pk msg >>= fun μ => (fun r => (some r.1, t.put τ (.opened μ r.2.1), r.2.2)) <$> c.opens d μ W s := by
  simp only [Code.serve, h]
theorem serve_unfixed {τ} (h : ¬ ∃ d, t.stage τ = .fixed d) (msg W) :
    c.serve C pk (.use (.opens τ msg W)) (t, s) = pure (none, t, s) := by
  simp only [Code.serve]
  split
  · exact (h ⟨_, ‹_›⟩).elim
  · rfl
theorem serve_tell {τ μ d} {r : Report} (h : t.stage τ = .opened μ d) (f : r.Formed) :
    c.serve C pk (.use (.tell τ r)) (t, s) =
      (fun y => (y.map (·.1), t.put τ (y.elim .over fun y => .told μ y.2), s)) <$> c.tells d r s := by
  simp only [Code.serve, h, if_pos f]
theorem serve_untold {τ} {r : Report} (h : ¬ ∃ μ d, t.stage τ = .opened μ d ∧ r.Formed) :
    c.serve C pk (.use (.tell τ r)) (t, s) = pure (none, t, s) := by
  simp only [Code.serve]
  split
  · exact if_neg fun k => h ⟨_, _, ‹_›, k⟩
  · rfl
theorem serve_close {x : Close} {μ d} (h : t.stage x.τ = .told μ d) : c.serve C pk (.use (.close x)) (t, s) =
    (fun r => (some r.1, { t.put x.τ .over with freed := if c.frees x d then μ :: t.freed else t.freed }, r.2)) <$>
      c.closes x d s := by
  simp only [Code.serve, h]
theorem serve_idle {x : Close} (h : ¬ ∃ μ d, t.stage x.τ = .told μ d) :
    c.serve C pk (.use (.close x)) (t, s) = pure (none, t, s) := by
  simp only [Code.serve]
  split
  · exact (h ⟨_, _, ‹_›⟩).elim
  · rfl

/-- The number of attempts whose stage meets P. -/
def count (P : Stage δ → Prop) (g : Name → Stage δ) : ℕ := {a | P (g a)}.ncard
variable {P : Stage δ → Prop} {g : Name → Stage δ} {a : Name} {y : Stage δ}
theorem count_add (P : Stage δ → Prop) (g : Name → Stage δ) (a y) : count P (update g a y) ≤ count P g + 1 := by
  refine (Set.ncard_le_ncard (t := insert a _) (fun k hk => ?_) (Set.toFinite _)).trans (Set.ncard_insert_le ..)
  exact or_iff_not_imp_left.2 fun e => by simpa only [Set.mem_ofPred_eq, update_of_ne e] using hk
theorem count_le (h : P y → P (g a)) : count P (update g a y) ≤ count P g := by
  refine Set.ncard_le_ncard (fun k hk => ?_) (Set.toFinite _)
  by_cases i : k = a
  · subst i; exact h (by simpa only [Set.mem_ofPred_eq, update_self] using hk)
  · simpa only [Set.mem_ofPred_eq, update_of_ne i] using hk
theorem count_ends (h : P (g a)) (h' : ¬ P y) : count P (update g a y) + 1 ≤ count P g := by
  refine Set.ncard_lt_ncard ⟨fun k hk => ?_, fun k => h' ?_⟩ (Set.toFinite _)
  · by_cases i : k = a
    · exact i ▸ h
    · simpa only [Set.mem_ofPred_eq, update_of_ne i] using hk
  · simpa only [Set.mem_ofPred_eq, update_self] using k (show a ∈ _ from h)
theorem count_start (h : ¬ P .new) : count P (fun _ => .new) = 0 := by simp [count, h]

/-! ## Code on any route to the oracles -/
section Via
open Graupel.Proof.Sign (Cover)
variable {Q : Type} {R₀ : Q → Type} (up : (z : Inner) → Prog Q' R z.Ans) (set : Cover) (k : Holder)
theorem read_via (y) : (read call set y).via up = read up set y := by
  unfold read; cases set y
  exacts [via_call up _, rfl]
theorem reading_via (z) : (reading call z set).via up = reading up z set := by
  rcases z with (y | _) | _
  exacts [read_via up set y, via_call up _, via_call up _]
theorem fresh_via (r : (x : Q) → Prog Q' R (R₀ x)) (make : Seed → PMF β) (nb n) (s : σ) :
    (fresh C make nb n s).via r = fresh C make nb n s := by unfold fresh; split <;> rfl
theorem picked_via (r : (x : Q) → Prog Q' R (R₀ x)) (hash : Bytes → Prog Q R₀ Out) (d o) :
    (picked k hash d o).via r = picked k (fun y => (hash y).via r) d o := by
  simp only [picked, firstPick, Hop.via_map, Hop.via_bind, via_each, Hop.via_pure]
theorem repicked_via (r : (x : Q) → Prog Q' R (R₀ x)) (hash : Bytes → Prog Q R₀ Out) (d) :
    (repicked k hash d).via r = repicked k (fun y => (hash y).via r) d := by
  simp only [repicked, picked_via, Hop.via_bind, via_each, Hop.via_pure]
theorem telling_via (r : (x : Q) → Prog Q' R (R₀ x)) (other : Try → Prog Q R₀ (Option (Fin P4 × Try))) (d m) :
    (telling other d m).via r = telling (fun d => (other d).via r) d m := by unfold telling; dsimp only; split <;> rfl
theorem digest_via (r : (x : Q) → Prog Q' R (R₀ x)) (hash : Bytes → Prog Q R₀ Out) (m) :
    (digest hash pk m).via r = digest (fun y => (hash y).via r) pk m := by simp only [digest, Hop.via_bind, Hop.via_pure]
theorem forges_via (r : (x : Q) → Prog Q' R (R₀ x)) (hash : Bytes → Prog Q R₀ Out) (l o) :
    (forges pk hash l o).via r = forges pk (fun y => (hash y).via r) l o := by
  cases o <;> simp only [forges, Option.elim, verify, recompute, digest, Hop.via_bind, Hop.via_pure]
/-- After tell the attempt keeps its name, and on the true key it keeps its pick. -/
theorem telling_keeps (hash : Bytes → Prog Q' R Out) (d m) : Leaves (fun o => ∀ y ∈ o, y.2.τ = d.τ ∧
    (y.2.report.Names y.2.gk → y.2.held = d.held)) (telling (repicked k hash) d m) := by
  unfold telling; dsimp only; split
  · intro y hy
    obtain ⟨h, -, rfl⟩ := Option.mem_map.1 hy
    exact ⟨rfl, fun _ => rfl⟩
  · refine leaves_bind (leaves_true _) fun h _ y hy => ?_
    obtain ⟨h, -, rfl⟩ := Option.mem_map.1 hy
    exact ⟨rfl, fun n => absurd n ‹_›⟩
end Via
end Graupel.Flat.Signer.Locks
