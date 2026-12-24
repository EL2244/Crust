import Graupel.Proof.LastMessage.QuietTool
import Graupel.Proof.TwoSignCoreFlag
import Graupel.Proof.TwoUpHeldTop
import Graupel.Proof.TwoWholeWidePlan
import Graupel.Statement.LastMessage.SignBox
import Graupel.Statement.OneMore.Tally
open Common.Hop Graupel.Proof.Hops
/-! # Graupel: the notes of the layers sift and drop as a function of calls and replies, and what the layers cost -/
noncomputable section
namespace Graupel.Proof.Sign.Low
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage
open Graupel.Proof.Games
open Graupel.OneMore (Tally tallying sift drop Over unpack)
open Common (Layer Nothing Gains)
open Common.Hop (val)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Hops.Tool.Hyb (val_bind)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q α β σ τ υ Z γ ρ δ X : Type} {R : Q → Type} {V : Z → Type}

/-! ## Layers with no oracle of their own -/
def bare (h : (x : Q) → σ → PMF (R x × σ)) : (y : Q ⊕ Empty) → σ → PMF (Two R Nothing y × σ)
  | .inl x, s => h x s
  | .inr e, _ => e.elim
variable {h : (x : Q) → σ → PMF (R x × σ)}
theorem val_aside (ν) (F : α → σ → ℝ≥0∞) (p : Prog (Q ⊕ Empty) (Two R Nothing) α) (s) :
    val h F (aside ν p) s = val (bare h) F p s := by
  unfold aside
  generalize (fun _ => none : (e : Empty) → Option (Nothing e)) = T
  induction p generalizing s with
  | ret a => exact (val_ret ..).trans (val_ret ..).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask x k ih =>
    rcases x with x | e
    · refine (val_ask ..).trans (Eq.trans ?_ (val_ask (h := bare h) ..).symm)
      exact congrArg (avg (h x s)) (funext fun r => ih r.1 r.2)
    · exact e.elim
/-- A layer that only keeps notes changes no mean, and its notes meet what holds of all runs. -/
theorem val_ghost {ok : (x : Q) → R x → Prop} {next : (x : Q) → R x → τ → τ} {emb : τ → υ}
    {H : (x : Q) → υ → Prog (Q ⊕ Empty) (Two R Nothing) (R x × υ)}
    (eq : ∀ x t s F, val (bare h) F (H x (emb t)) s = avg (h x s) fun r => F (r.1, emb (next x r.1 t)) r.2)
    (good : ∀ x s, ∀ r ∈ (h x s).support, ok x r.1) {P : α → τ → Prop} {f : α → σ → ℝ≥0∞} {f' : α × υ → σ → ℝ≥0∞}
    (last : ∀ a t s, P a t → f a s ≤ f' (a, emb t) s) (p : Prog Q R α) :
    ∀ t s, Stays ok next P p t → val h f p s ≤ val (bare h) f' (p.serve H (emb t)) s := by
  induction p with
  | ret a => exact fun t s u => (val_ret ..).trans_le ((last a t s u).trans_eq (val_ret ..).symm)
  | draw q k ih => exact fun t s u => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b t s (u b)).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    refine fun t s u => (val_ask ..).trans_le (le_of_le_of_eq ?_ ((val_bind ..).trans (eq ..)).symm)
    exact avg_le_avg fun r m => ih r.1 _ r.2 (u r.1 (good x s r m))
/-- Two properties of all runs hold together, under a third record that follows the first. -/
theorem Stays.join {ok ok₁ ok₂ : (x : Q) → R x → Prop} {note : (x : Q) → R x → τ → τ} {note₁ : (x : Q) → R x → σ → σ}
    {note₂ : (x : Q) → R x → υ → υ} {P₁ : α → σ → Prop} {P₂ : α → υ → Prop} {J : σ → τ → Prop}
    (both : ∀ x r, ok x r → ok₁ x r ∧ ok₂ x r) (step : ∀ x r m t, J m t → J (note₁ x r m) (note x r t)) (p : Prog Q R α) :
    ∀ m n t, Stays ok₁ note₁ P₁ p m → Stays ok₂ note₂ P₂ p n → J m t →
      Stays ok note (fun a t => ∃ m n, P₁ a m ∧ P₂ a n ∧ J m t) p t := by
  induction p with
  | ret a => exact fun m n t u w j => ⟨m, n, u, w, j⟩
  | draw q k ih => exact fun m n t u w j b => ih b m n t (u b) (w b) j
  | ask x k ih => exact fun m n t u w j r o => ih r _ _ _ (u r (both x r o).1) (w r (both x r o).2) (step x r m t j)

/-! ## The notes -/
variable (C : Caps) (v : Bytes → Out) (pk : PK)
/-- The notes after a call, if the hash answers by v. -/
def next : (x : Call Z γ) → x.Reply V ρ → Tally → Tally
  | .use (.moment y), some r, s => if s.count < C.tries then y.m.elim s fun m => let p := y.cells pk.A (muOf v pk m) r.1
      { s with count := s.count + 1, picks := update s.picks y.τ ((firstGood (ballsOf v fun j => v (p j))).map p) } else s
  | .use (.lock y), some _, s => { s with locked := y.τ :: s.locked }
  | _, _, s => s
variable {v} {hash : Bytes → Over V γ ρ Out}
theorem yields_after {ev : Over V γ ρ δ → X} (y : ∀ b, Yields ev (hash b) (v b)) (s : Tally) (x : Call Z γ) (r : x.Reply V ρ) :
    Yields ev (s.after C hash pk x r) (next C v pk x r s) := by
  rcases x with _ | _ | x | x <;> try exact .pure _
  · rcases r with _ | r
    · exact .pure _
    simp only [Tally.after, next]
    split_ifs
    swap; · exact .pure _
    cases x.m with
    | none => exact .pure _
    | some m =>
      exact (yields_digest y pk m).bind ((Yields.each fun j => y (x.cells pk.A (muOf v pk m) r.1 j)).bind
        ((yields_balls y _).bind (.pure _)))
  · cases r <;> exact .pure _
theorem val_tallying {h : (x : Call Z γ) → σ → PMF (x.Reply V ρ × σ)}
    (y : ∀ (δ : Type) (F : δ → σ → ℝ≥0∞) s b, Yields (val (bare h) F · s) (hash b) (v b)) (x t s F) :
    val (bare h) F (tallying C hash x (pk, t)) s = avg (h x s) fun r => F (r.1, pk, next C v pk x r.1 t) r.2 := by
  refine (val_ask (h := bare h) ..).trans (congrArg _ (funext fun r => ?_))
  exact (yields_after C pk (y _ F r.2) t x r.1 _).trans (val_ret ..)
/-- The layer's notes are the record below it. -/
theorem stays_tallying {ok : (x : Call Z γ) → x.Reply V ρ → Prop}
    (y : ∀ (δ : Type) (P : δ → Tally → Prop) t b, Yields (Stays (sideOk ok) (sideNote (next C v pk)) P · t) (hash b) (v b)) (x t) :
    Stays (sideOk ok) (sideNote (next C v pk)) (fun r n => ok x r.1 ∧ r.2 = (pk, n)) (tallying C hash x (pk, t)) t :=
  fun r o => (yields_after C pk (y _ _ _) t x r _).mpr ⟨o, rfl⟩

/-! ## Counts -/
theorem tally_profile (x : Call Z γ) (s : PK × Tally) (hx : x.isOra) : ∃ f, tallying C hash x s = (·, s) <$> f ∧
    ∀ k, Weigh (V := Nothing) Call.isOra k f (id k) := by
  rcases x with z | _ | _ <;> try cases hx
  exact ⟨call (Sum.inl (Call.ora z)), rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
def left (k : ℕ) (s : PK × Tally) : ℕ := (C.tries - s.2.count) * 34 + k
theorem tally_spends (one : ∀ b, Law.Calls (onBelow Call.isOra) (hash b) 1) (k) (x : Call Z γ) (s n) (hx : ¬ x.isOra)
    (l : left C k s ≤ n) : Law.Spends (onBelow Call.isOra) (tallying C hash x s) n fun r m => left C k r.2 ≤ m := by
  have zero : (onBelow (Z := Empty) Call.isOra (Sum.inl x)).toNat = 0 := by simp [hx]
  refine Law.spends_bind.2 (Law.spends_of_calls (k := 0) (calls_call _ zero.le) (Nat.zero_le _) fun r m lm => Law.spends_map.2 ?_)
  replace l : left C k s ≤ m := l.trans lm
  rcases x with _ | _ | x | x
  · exact l
  · exact l
  · rcases r with _ | r
    · exact l
    simp only [Tally.after]
    split_ifs with lt
    swap; · exact l
    cases x.m with
    | none => exact l
    | some b =>
      have all : Law.Calls (onBelow Call.isOra) (digest hash s.1 b >>= fun mu => each 16 (fun j => hash (x.cells s.1.A mu r.1 j)) >>=
          fun o => balls hash o >>= fun c => pure (mu, c)) 34 :=
        calls_add (n := 2) (m := 32) (SetAt.calls_digest one ..) fun _ => calls_add (n := 16 * 1) (m := 16) (calls_each fun _ => one _)
          fun _ => calls_add (n := 16 * 1) (m := 0) (calls_each fun _ => Law.calls_map.2 (one _)) fun _ => trivial
      have := Law.spends_map (f := fun y : Bytes × (Fin 16 → Challenge) => ({ s.2 with
          count := s.2.count + 1, picks := update s.2.picks x.τ ((firstGood y.2).map (x.cells s.1.A y.1 r.1)) } : Tally))
        (P := fun t m => left C k (s.1, t) ≤ m) |>.2 (Law.spends_of_calls (n := m) all (by unfold left at l; omega) fun _ i li => by
          show left C k _ ≤ i
          simp only [left] at l ⊢; omega)
      simp only [_root_.map_bind, map_pure] at this
      exact this
  · cases r <;> exact l
theorem sift_bounds (E : Engine) (B) (u : Gains) {n : ℕ} (room : 34 * C.tries + 3 ≤ n) (b : u.Bounds Call.isOra B) :
    (u.under id n).Bounds Call.isOra ((sift C E).run B) := by
  refine (tools.passes _ _ _ _ _ _ _ _ (sift C E) Call.isOra Call.isOra id (tally_profile C)).1
    ⟨(⟨0, 0, 0⟩, .start)⟩ B u n (SetAt.own_of (sift C E) _ _ (left C 2) _ (fun i => ?_)
      (fun x s k => tally_spends C (fun _ => calls_one _) 2 x s k) (fun o s => ?_) B) b
  · refine Law.spends_map.2 (Law.spends_of_calls (k := 1) (calls_one _) (by omega) fun _ m l => ?_)
    show (C.tries - 0) * 34 + 2 ≤ m
    omega
  · cases o
    · trivial
    · exact Law.calls_map.2 (Law.calls_mono (SetAt.calls_digest (fun _ => calls_one _) ..) (Nat.le_add_left ..))
theorem drop_bounds (B) (u : Gains) {n : ℕ} (room : 34 * C.tries + 3 ≤ n) (b : u.Bounds Call.isOra B) :
    (u.under id n).Bounds Call.isOra ((drop C).run B) := by
  refine (tools.passes _ _ _ _ _ _ _ _ (drop C) Call.isOra Call.isOra id (tally_profile C)).1
    ⟨(⟨0, 0, 0⟩, .start)⟩ B u n (SetAt.own_of (drop C) _ _ (left C 3) _ (fun i => ?_)
      (fun x s k => tally_spends C (fun _ => calls_one _) 3 x s k) (fun o s => ?_) B) b
  · show (C.tries - 0) * 34 + 3 ≤ n
    omega
  · cases o
    · trivial
    · exact Law.calls_map.2 (Law.calls_mono (calls_add (n := 2) (m := 1) (SetAt.calls_digest (fun _ => calls_one _) ..)
        fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ => trivial) (Nat.le_add_left ..))
end Graupel.Proof.Sign.Low
