import Graupel.Turns.Keys.Proof.FormZero.PlacedBase
/-! # Code between two games with stages, as one game with stages -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero.Wrap
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew (Only only_true)
open Graupel.Tamper (Named mb bm)
open Graupel.IdealKeygen (Drawn)
open Graupel.Proof.Text (map_twice)
variable {I J Q Q' P D D₀ T T' Z σ κ ρ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {W : P → Type} {V : Z → Type}

/-- Stages around a host that acts as another host on the images of its states. -/
theorem staged_onto {mark no} {h : (x : Q) → T → Prog Z V (R x × T)} {h' : (x : Q) → T' → Prog Z V (R x × T')} {μ : D₀ → T → PMF κ} {μ'}
    {put : κ → T → ρ × T} {put'} {mv : D → T → Bool × T} {mv'} (π : T → T') (e : ∀ x t, h' x (π t) = (fun r => (r.1, π r.2)) <$> h x t)
    (law : ∀ c t, μ' c (π t) = μ c t) (drawn : ∀ k t, put' k (π t) = ((put k t).1, π (put k t).2))
    (moved : ∀ d t, mv' d (π t) = ((mv d t).1, π (mv d t).2)) (x) (s : Staged T) : staged mark no h' μ' put' mv' x (s.1, s.2.1, π s.2.2) =
      (fun r => (r.1, r.2.1, r.2.2.1, π r.2.2.2)) <$> staged mark no h μ put mv x s := by
  rcases x with (x | d) | c <;> simp only [staged, e, law, drawn, moved, map_twice] <;> split_ifs <;> first | rfl | (symm; exact map_twice ..)
/-- No change comes before the choice. -/
def InOrder (s : Staged T) : Prop := s.1.isSome → s.2.1 = none
theorem staged_order {mark no} {h : (x : Q) → T → Prog Z V (R x × T)} {μ : D₀ → T → PMF κ} {put : κ → T → ρ × T} {mv : D → T → Bool × T}
    (x s) (u : InOrder s) : Leaves (InOrder ·.2) (staged mark no h μ put mv x s) := by
  obtain ⟨t, b, s⟩ := s
  rcases x with (x | d) | c <;> simp only [staged] <;> split_ifs with a
  exacts [leaves_map _ fun _ => u, u, fun v => by simp_all, u, leaves_map _ fun _ => nofun, u]

variable (own : (z : P) → Prog Z V (W z))
/-- The host h answers calls below, and own answers private calls. -/
def beside (h : (x : Q') → T → Prog Z V (R' x × T)) : (y : Q' ⊕ P) → T → Prog Z V (Two R' W y × T)
  | .inl x, t => h x t | .inr z, t => (·, t) <$> own z
/-- The same call, to a game with stages. -/
def lifted : (y : Q' ⊕ P) → Prog (((Q' ⊕ D) ⊕ D₀) ⊕ P) (Two (Drawn (Named R' D) D₀ ρ) W) (Two R' W y)
  | .inl x => call (Sum.inl (Sum.inl (Sum.inl x))) | .inr z => call (Sum.inr z)
variable {own} {mark' : Q' → Bool} {no'} {h : (x : Q') → T → Prog Z V (R' x × T)} {μ : D₀ → T → PMF κ} {mv : D → T → Bool × T}
theorem serve_lifted {put : κ → T → ρ × T} {p : Prog (Q' ⊕ P) (Two R' W) γ} {t : Option Unit} {b : Option Bool} {up}
    (e : ∀ y, up y = lifted y) (u : Only (fun y => ∀ x, y = .inl x → (t.isNone ∧ b.isSome) ∨ mark' x) p) (s : T) :
    (p.via up).serve (beside own (staged mark' no' h μ put mv)) (t, b, s) = (fun r => (r.1, t, b, r.2)) <$> p.serve (beside own h) s := by
  obtain rfl : up = lifted := funext e
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun c => ih c (u c) s)
  | ask y k ih =>
    rcases y with x | z
    · refine (congrArg (· >>= _) (staged_live (μ := μ) (put := put) (mv := mv) (s := (t, b, s)) (u.1 x rfl))).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
      exact bind_congr fun r => ih r.1 (u.2 _) r.2
    · refine (bm (·, t, b, s) (own z) _).trans (Eq.trans ?_ ((congrArg _ (bm (·, s) (own z) _)).trans (mb ..)).symm)
      exact bind_congr fun r => ih r (u.2 _) s
def stageOf : Option Unit → Option Bool → Stage | some _, _ => .choosing | none, none => .changing | none, some _ => .signing
/-- The states of the code and of the game below it. -/
def parted (s : Staged (σ × T)) : (Stage × σ) × Staged T := ((stageOf s.1 s.2.1, s.2.2.1), s.1, s.2.1, s.2.2.2)
theorem through_staged {put : κ → T → Halves × T} (c : Quantum.Code I R α J (Two R' W) β) {mark : Q → Bool} {no fill change up}
    (e : ∀ y, up y = lifted y) (calm : ∀ x s, mark x → Only (fun y => ∀ x, y = .inl x → mark' x) (c.host x s)) (x) (s : Staged (c.σ × T)) (u : InOrder s) :
    Law.nest (through c mark no up (fun k => call (Sum.inl (Sum.inr k))) (fun d => call (Sum.inl (Sum.inl (Sum.inr d)))) fill change).host
      (beside own (staged mark' no' h μ put mv)) x (parted s) = (fun r => (r.1, parted r.2)) <$>
      staged mark no (Law.nest c.host (beside own h)) (fun k s => μ k s.2) (fun k s => ((put k s.2).1, fill (put k s.2).1 s.1, (put k s.2).2))
        (fun d s => ((mv d s.2).1, change d s.1, (mv d s.2).2)) x s := by
  obtain ⟨t, b, w, s⟩ := s
  rcases x with (x | d) | k
  · have same : (stageOf t b = .signing ∨ mark x) ↔ (t.isNone ∧ b.isSome) ∨ mark x := by
      cases t <;> cases b <;> simp [stageOf]
    by_cases live : (t.isNone ∧ b.isSome) ∨ mark x
    · rw [staged_live (s := (t, b, w, s)) live]
      refine (congrArg (fun p => _ <$> Prog.serve _ p _) (if_pos (same.2 live))).trans ?_
      refine (congrArg _ ((Proof.Text.serve_map ..).trans (congrArg _ (serve_lifted (p := c.host x w) (t := t) (b := b) e ?_ s)))).trans
        ((map_twice ..).trans ((map_twice ..).trans (Eq.symm ?_)))
      swap; · exact (map_twice ..).trans (map_twice ..)
      exact live.elim (fun a => (only_true _).mono fun _ _ _ _ => .inl a) fun a => (calm x w a).mono fun _ v x e => .inr (v x e)
    · rw [staged_refused (s := (t, b, w, s)) live]
      exact congrArg (fun p => _ <$> Prog.serve _ p _) (if_neg (mt same.1 live))
  · cases t <;> cases b <;> simp only [Law.nest, through, parted, stageOf, reduceCtorEq, if_true, if_false] <;> rfl
  · cases t
    · cases b <;> rfl
    · cases u rfl; rfl
end Graupel.Turns.Keys.FormZero.Wrap
