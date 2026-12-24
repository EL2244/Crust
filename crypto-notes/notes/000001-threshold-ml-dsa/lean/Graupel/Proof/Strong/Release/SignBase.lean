import Graupel.Proof.Release.SignBase
import Graupel.Proof.SignLockServe
import Graupel.Proof.SignTableVia
import Graupel.Proof.Strong.Release.Plan
open Common.Hop
/-! # Graupel: runs of the ideal signer with the record of picked points -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign Graupel.Proof.Hops.Tool
open Common (Game)
open Graupel.OneMore (unpack)
open Graupel.Proof.Hops.Core (muOf highOf)
open scoped ENNReal
variable {Q Q' Z Z' I α β β' γ γ' δ ρ σ κ X : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-! ## The record -/
/-- The record reads the stage of the attempt up to Alike, the list of values μ after the call, and the pick. -/
theorem Points.next_alike (n : Points) (A : Mat) {t u : Tries β} {t' u' : Tries β'} (h : ∀ τ, Sign.Alike (t.stage τ) (t'.stage τ))
    (m : u.mus = u'.mus) (x : Sign.Call Z γ) (r : x.Reply V ρ)
    (p : ∀ y w, (⟨x, r⟩ : (x : Sign.Call Z γ) × x.Reply V ρ) = ⟨.use (.moment y), some w⟩ → ∀ c,
      pickAt c (u.stage y.τ) = pickAt c (u'.stage y.τ)) : n.next A t u x r = n.next A t' u' x r := by
  rcases x with _ | _ | x | x
  · rfl
  · rfl
  · rcases r with _ | w
    · rfl
    · simp only [Points.next, Points.used, m, p x w rfl]
  have al := h x.τ
  simp only [Points.next, Points.used]
  cases e : t.stage x.τ <;> cases e' : t'.stage x.τ <;> rw [e, e'] at al <;> first | rfl | exact al.elim | skip
  exact if_congr (by rw [released_iff, released_iff]; dsimp only; rw [← al.1, al.2.1]) rfl rfl
theorem Points.next_congr (n : Points) (A : Mat) {t u : Tries β} {t' u' : Tries β'} (h : t.stage = t'.stage) (m : u.mus = u'.mus)
    (h' : u.stage = u'.stage) (x : Sign.Call Z γ) (r : x.Reply V ρ) : n.next A t u x r = n.next A t' u' x r :=
  n.next_alike A (fun _ => h ▸ alike_refl _) m x r fun _ _ _ _ => by rw [h']
theorem Points.next_ora (n : Points) (A : Mat) (t t' : Tries β) {x : Sign.Call Z γ} (r : x.Reply V ρ) (h : x.isOra) :
    n.next A t t' x r = n := by cases x <;> first | rfl | cases h

/-! ## The last step -/
section
variable (n : Points) (v : Bytes → Out) (pk : PK)
/-- The chosen signature, if the hash answers by v. -/
def Points.chosen (o : Sign.Output) : Sign.Output := o.bind fun f =>
  ((unpack f.2.ct).find? fun e => ¬ n.Spent (muOf v pk f.1 ++ w1Encode e.1) ∧ weight e.2.h ≤ 55).map fun e => (f.1, e.2)
/-- The chosen signature is valid, at a point that is not spent. -/
def Points.Beaten (o : Sign.Output) : Prop :=
  ∃ f ∈ n.chosen v pk o, Valid v pk f ∧ ¬ n.Spent (muOf v pk f.1 ++ w1Encode (highOf v pk f.2))
variable {v} {hash : Bytes → Prog Q R Out}
theorem yields_choose {ev : Prog Q R δ → X} (h : ∀ y, Yields ev (hash y) (v y)) (o) :
    Yields ev (n.choose hash pk o) (n.chosen v pk o) := by
  cases o
  exacts [.pure _, (yields_digest h pk _).map _]
theorem yields_beaten {ev : Prog Q R δ → X} (h : ∀ y, Yields ev (hash y) (v y)) (o) :
    Yields ev (n.beaten hash pk o) (decide (n.Beaten v pk o)) := by
  refine (yields_choose n pk h o).bind ?_
  unfold Points.Beaten
  cases n.chosen v pk o with
  | none =>
    refine (congrArg (Yields ev _) (@decide_eq_false _ (propDecidable _) ?_).symm).mp (.pure _)
    rintro ⟨_, e, -⟩; cases e
  | some f =>
    refine (congrArg (Yields ev _) ((@decide_eq_decide _ _ _ (propDecidable _)).2 ?_)).mp ((yields_recompute h pk f.1 f.2).bind ((h _).map _))
    exact ⟨fun u => ⟨f, rfl, u⟩, fun ⟨_, e, u⟩ => by cases e; exact u⟩
theorem via_choose (r : (x : Q) → Prog Q' R' (R x)) (o) :
    (n.choose hash pk o).via r = n.choose (fun y => (hash y).via r) pk o := by
  cases o
  · rfl
  · simp only [Points.choose, Option.elim, Hop.via_map, digest, Hop.via_bind, Hop.via_pure]
theorem via_beaten (r : (x : Q) → Prog Q' R' (R x)) (o) :
    (n.beaten hash pk o).via r = n.beaten (fun y => (hash y).via r) pk o := by
  rw [Points.beaten, Points.beaten, Hop.via_bind, via_choose]
  refine congrArg _ (funext fun o => ?_)
  cases o
  · rfl
  · simp only [Option.elim, Hop.via_map, recompute, digest, Hop.via_bind, Hop.via_pure]
theorem via_ending (r : (x : Q) → Prog Q' R' (R x)) (c : Sign.Code R V β γ ρ σ) (s o) :
    (n.beaten (c.hash s) pk o).via r = n.beaten ((Table.routed r c).hash s) pk o := via_beaten ..
theorem beaten_call (o) : n.beaten hash pk o = (n.beaten call pk o).via hash := by
  rw [via_beaten]; simp only [Table.via_call]
variable {mark : Q → Bool} {d : ℕ}
theorem calls_choose (h : ∀ y, Law.Calls mark (hash y) d) (o) : Law.Calls mark (n.choose hash pk o) (2 * d) := by
  cases o
  exacts [trivial, Law.calls_map.2 (Boxed.calls_digest h _)]
theorem calls_beaten (h : ∀ y, Law.Calls mark (hash y) d) (o) : Law.Calls mark (n.beaten hash pk o) (6 * d) := by
  refine calls_le (n := 2 * d) (m := 4 * d) (calls_choose n pk h o) (fun o => ?_) (by omega)
  cases o
  · trivial
  exact calls_le (calls_add (Boxed.calls_digest h _) fun _ => calls_add (h _) fun _ => calls_pure (n := 0) _)
    (fun _ => Law.calls_map.2 (h _)) (by omega)
end

/-- The rules of the signer for one code, with the record. -/
def serving (c : Sign.Code R V β γ ρ σ) (C : Caps) (pk : PK) (x : Sign.Call Z γ) (s : (Tries β × σ) × Points) :
    Prog Q R (x.Reply V ρ × (Tries β × σ) × Points) := (fun r => (r.1, r.2, s.2.next pk.A s.1.1 r.2.1 x r.1)) <$> c.serve C pk x s.1
variable (C : Caps) (code : κ → Sign.Code R V β γ ρ σ) (key : κ → PK)
theorem noting_eq (x : Sign.Call Z γ) (s : (κ × Tries β × σ) × Points) : noting C code key x s =
    (fun r => (r.1, (s.1.1, r.2), s.2.next (key s.1.1).A s.1.2.1 r.2.1 x r.1)) <$> (code s.1.1).serve C (key s.1.1) x s.1.2 := Functor.map_map ..
theorem serve_noting (k : κ) (p : Prog (Sign.Call Z γ) (Sign.Call.Reply V ρ) α) (s : (Tries β × σ) × Points) :
    p.serve (noting C code key) ((k, s.1), s.2) =
      (fun r => (r.1, (k, r.2.1), r.2.2)) <$> p.serve (serving (code k) C (key k)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine (congrArg (· >>= _) (noting_eq ..)).trans ((bind_map_left (m := Prog Q R) ..).trans (Eq.trans ?_
      ((_root_.map_bind (m := Prog Q R) ..).trans (bind_map_left (m := Prog Q R) ..)).symm))
    exact congrArg _ (funext fun r => ih r.1 (r.2, _))
/-- The run of a caller against one code, with the record. -/
def running (c : Sign.Code R V β γ ρ σ) (C : Caps) (pk : PK) (last : α → (Tries β × σ) × Points → Prog Q R δ)
    (p : Prog (Sign.Call Z γ) (Sign.Call.Reply V ρ) α) (s : Tries β × σ) : Prog Q R δ :=
  p.serve (serving c C pk) (s, .start) >>= fun r => last r.1 r.2
theorem run_noting (last : α → (κ × Tries β × σ) × Points → Prog Q R δ) (k : κ) (p) (s : Tries β × σ) :
    (Prog.serve (noting C code key) p ((k, s), .start) >>= fun r => last r.1 r.2) =
      running (code k) C (key k) (fun o s => last o ((k, s.1), s.2)) p s :=
  (congrArg (· >>= _) (serve_noting C code key k p (s, .start))).trans (bind_map_left ..)
theorem chance_mean (ν : (z : Q) → PMF (R z)) (law : PMF κ) (i : κ → I) (s : Tries β × σ)
    (last : α → (κ × Tries β × σ) × Points → Prog Q R Bool) (B) :
    (Game.on ν ((fun k => (i k, (k, s), Points.start)) <$> sample law) (noting C code key) last).chance B = (avg law fun k =>
      lazy ν (running (code k) C (key k) (fun o s => last o ((k, s.1), s.2)) (B (i k)) s) (fun _ => none) true).toReal := by
  rw [chance_on]
  exact congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => congrArg (lazy ν · _ true) (run_noting ..))))
theorem fixed_serving (g : (z : Q) → R z) (c : Sign.Code R V β γ ρ σ) (pk : PK) (x) (s : (Tries β × σ) × Points) :
    fixed g (serving c C pk x s) = (fixed g (c.serve C pk x s.1)).map fun r => (r.1, r.2, s.2.next pk.A s.1.1 r.2.1 x r.1) := fixed_map ..
theorem fixed_noted (g : (z : Q) → R z) (last : α → (κ × Tries β × σ) × Points → Prog Q R Bool) (k : κ) (p)
    (s : (Tries β × σ) × Points) : fixed g (Prog.serve (noting C code key) p ((k, s.1), s.2) >>= fun r => last r.1 r.2) true =
      val (fun x s => fixed g (serving (code k) C (key k) x s)) (fun o s => fixed g (last o ((k, s.1), s.2)) true) p s :=
  (congrArg (fixed g · true) ((congrArg (· >>= _) (serve_noting ..)).trans (bind_map_left ..))).trans
    (fixed_run g _ (fun o s => last o ((k, s.1), s.2)) p s)
end Graupel.Release.Marks
