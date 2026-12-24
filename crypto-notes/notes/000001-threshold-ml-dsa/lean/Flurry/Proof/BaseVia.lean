import Flurry.Proof.BaseRun
import Common.Prog
import Common.Laws
import Common.Oracle
import Common.MLDSA
import Common.OracleGames.Proof.CountLaw
import Common.Basic
/-! # Codes carried along a map of calls, or served by a host with a state -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' Z Z' σ τ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
variable {Q'' υ φ : Type} {R'' : Q'' → Type}

/-! ## A map of acts that keeps binds carries each step -/
structure Morph (e : (α : Type) → Act σ R α → Act τ R' α) : Prop where
  need : ∀ α (o : Option α), e α (need o) = need o
  bind : ∀ α β (p : Act σ R α) (f : α → Act σ R β), e β (p >>= f) = e α p >>= fun a => e β (f a)
/-- Each part of c' is the image of the part of c. -/
structure Carried (e : (α : Type) → Act σ R α → Act τ R' α) (c : Code G σ R) (c' : Code G τ R') (m : Mem G) : Prop where
  h : ∀ x, e _ (c.callG x) = c'.callG x ∧ e _ (act fun s => (·, s) <$> c.g x s) = act fun s => (·, s) <$> c'.g x s
  f : ∀ y, e _ (liftM (c.callH y)) = liftM (c'.callH y) ∧ e _ (act fun s => (·, s) <$> c.h y s) = act fun s => (·, s) <$> c'.h y s
  offer : ∀ grp i, e _ (c.offer m grp i) = c'.offer m grp i
  «open» : ∀ o k, e _ (c.open m o k) = c'.open m o k
  keep : ∀ κ k r w sum, e _ (c.keep m κ k r w sum) = c'.keep m κ k r w sum
  enter : ∀ κ k r w sum v, e _ (c.enter m κ k r w sum v) = c'.enter m κ k r w sum v
  commit : ∀ k, e _ (c.commit m k) = c'.commit m k
  reveal : ∀ τ k a ct, e _ (c.reveal m τ k a ct) = c'.reveal m τ k a ct
  answer : ∀ τ k a ct w x β, e _ (c.answer m τ k a ct w x β) = c'.answer m τ k a ct w x β
  give : ∀ k j x, e _ (c.give m k j x) = c'.give m k j x
  take : ∀ k j x tag, e _ (c.take m k j x tag) = c'.take m k j x tag
section
variable {e : (α : Type) → Act σ R α → Act τ R' α} (he : Morph e)
include he
theorem Morph.pure (a : α) : e α (pure a) = pure a := he.need _ (some a)
theorem Morph.test (p : Prop) : e _ (test p) = test p := he.need _ _
theorem Morph.map (f : α → β) (p : Act σ R α) : e β (f <$> p) = f <$> e α p := by
  simp only [map_eq_pure_bind, he.bind, he.pure]
omit he in
theorem Morph.ite (c : Prop) [Decidable c] (p p' : Act σ R α) : e α (if c then p else p') = if c then e α p else e α p' :=
  apply_ite ..
theorem Morph.each {n : ℕ} (f : Fin n → Act σ R α) : e _ (each n f) = each n fun i => e α (f i) := by
  induction n with
  | zero => exact he.pure _
  | succ n ih => simp only [each_succ_run, he.bind, he.pure, ih]
theorem Morph.inner {c : Code G σ R} {c' : Code G τ R'} {m : Mem G} (hc : Carried e c c' m) (rho A) (x : Call G) :
    e _ (inner c rho A m x) = inner c' rho A m x := by
  have h1 x := (hc.h x).1; have f1 y := (hc.f y).1
  have h2 kid : e (Fin G.N → ZMod 512) (c.callG (.turn kid)) = c'.callG (.turn kid) := h1 (.turn kid)
  have h3 a b d S L : e (Fin G.N → ZMod 512) (c.callG (.spin a b d S L)) = c'.callG (.spin a b d S L) := h1 (.spin a b d S L)
  cases x with
  | g x => rw [inner_h, inner_h, he.bind, (hc.h x).2]; simp only [he.pure]
  | h y => rw [inner_f, inner_f, he.bind, (hc.f y).2]; simp only [he.pure]
  | finish κ sp sum =>
    simp only [Flurry.inner, he.bind, he.need]
    congr 1; funext k
    cases k.done <;>
      simp only [Option.elim, he.bind, he.pure, Code.pads, Code.turns, he.each, he.map, Morph.ite, he.test, h1, h2, hc.keep]
  | _ => simp only [Flurry.inner, he.bind, he.need, he.pure, he.test, he.each, he.map, Morph.ite, lift_muOf, Code.pads,
      Code.turns, Code.spins, Code.takes, Code.checks, h1, h2, h3, f1, hc.offer, hc.open, hc.enter, hc.commit, hc.reveal,
      hc.answer, hc.give, hc.take]
end

/-! ## via -/
section Via
variable (ρ : (x : Q) → Prog Q' R' (R x))
theorem via_bind (p : Prog Q R α) (f : α → Prog Q R β) : (p >>= f).via ρ = p.via ρ >>= fun a => (f a).via ρ := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (congrArg (ρ x).bind (funext ih)).trans (Law.bind_assoc ..).symm
theorem via_map (f : α → β) (p : Prog Q R α) : (f <$> p).via ρ = f <$> p.via ρ := via_bind ρ p _
@[simp] theorem via_pure (a : α) : (pure a : Prog Q R α).via ρ = pure a := rfl
@[simp] theorem via_sample (p : PMF α) : (sample p : Prog Q R α).via ρ = sample p := rfl
@[simp] theorem via_call (x : Q) : (call x : Prog Q R _).via ρ = ρ x := bind_pure (ρ x)
@[simp] theorem via_run (p : Act σ R α) (s : σ) : (p.via ρ).run s = (p.run s).via ρ := rfl
theorem via_serve {Q₀ : Type} {R₀ : Q₀ → Type} (h : (x : Q₀) → υ → Prog Q R (R₀ x × υ)) (p : Prog Q₀ R₀ α) (s : υ) :
    (p.serve h s).via ρ = p.serve (fun x s => (h x s).via ρ) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact (via_bind ρ (h x s) _).trans (congrArg (Prog.bind _) (funext fun r => ih r.1 r.2))
theorem morph_via : Morph (σ := σ) fun _ p => Act.via ρ p := ⟨fun _ _ => rfl, fun _ _ p f => funext fun s => by
  refine (congrArg (·.via ρ) (act_run_bind s p f)).trans ((via_bind ..).trans (Eq.symm ((act_run_bind s _ _).trans ?_)))
  congr 1; funext r; rcases r with ⟨_ | a, s'⟩ <;> rfl⟩
theorem carried_via (c : Code G σ R) (m : Mem G) : Carried (fun _ p => Act.via ρ p) c (c.via ρ) m :=
  ⟨fun _ => ⟨funext fun _ => via_map .., funext fun _ => (via_map ..).trans (congrArg _ (via_map ..))⟩,
    fun y => ⟨funext fun s => (congrArg (Prog.via ρ) (lift_run s (c.callH y))).trans ((via_map ..).trans
      ((congrArg _ (via_map ..)).trans (lift_run s ((c.via ρ).callH y)).symm)), funext fun _ => (via_map ..).trans (congrArg _ (via_map ..))⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem step_via (c : Code G σ R) (rho A) (x : Call G) (s : Mem G × σ) :
    (step (c.via ρ) rho A x).run s = ((step c rho A x).run s).via ρ := by
  rw [show s = (s.1, s.2) from rfl, step_run, step_run, via_map, ← (morph_via ρ).inner (carried_via ρ c s.1)]; rfl
theorem reading_via (c : Code G σ R) (A) (E : Forgery G → Prop → Read → Mem G → σ → α) (rho f s) :
    reading (c.via ρ) A E rho f s = (reading c A E rho f s).via ρ := by
  have k {β} (y) (u : Out → StateT σ (Prog Q R) β) (u' : Out → StateT σ (Prog Q' R') β) (s)
      (hu : ∀ o s, u' o s = (u o s).via ρ) : ((c.via ρ).callH y >>= u') s = ((c.callH y >>= u) s).via ρ := by
    show (c.via ρ).callH y s >>= _ = Prog.via ρ (c.callH y s >>= _)
    rw [via_bind, Code.callH, Code.callH, via_map]
    exact congrArg _ (funext fun r => hu r.1 r.2)
  obtain ⟨y1, y3, y2, y4, ok, x, e⟩ := reading_shape A rho f
  rw [e, e]
  iterate 7 refine k _ _ _ _ fun _ _ => ?_
  rfl
theorem guard_via (c : Code G σ R) : (guard c).via ρ = guard (c.via ρ) := by
  have e := morph_via (σ := σ) ρ
  simp only [Code.via, guard, e.bind, e.test, e.pure]
theorem game_via (c : Mat → Code G σ R) (start : PMF σ) (W) (𝒜 : Attacker G) :
    game (fun A => (c A).via ρ) start W 𝒜 = (game c start W 𝒜).via ρ := by
  simp only [game, play, via_bind, via_sample, via_serve, ← step_via, ← reading_via, via_pure]
theorem fixed_via {ρ : (x : Q) → Prog Z V (R x)} {g : (z : Z) → V z} {g' : (x : Q) → R x}
    (h : ∀ x, Common.fixed g (ρ x) = .pure (g' x)) (p : Prog Q R α) : Common.fixed g (p.via ρ) = Common.fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => rw [Prog.via, fixed_bind', h, PMF.pure_bind, ih]; rfl
theorem calls_via {o : Q → Bool} {o' : Q' → Bool} (h : ∀ x, Law.Calls o' (ρ x) (o x).toNat) {p : Prog Q R α} {n : ℕ}
    (hp : Law.Calls o p n) : Law.Calls o' (p.via ρ) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact Law.calls_mono (calls_add (h x) fun r => ih r (hp.2 r)) (by have := hp.1; omega)
end Via

/-! ## A host with a state under a code -/
section Under
variable (w : (x : Q) → υ → Prog Q' R' (R x × υ))
def Act.under (p : Act σ R α) : Act (σ × υ) R' α :=
  OptionT.mk fun s => (fun r => (r.1.1, r.1.2, r.2)) <$> (p.run s.1).serve w s.2
/-- The code with its calls served by w, whose state stands beside the code's. -/
def Code.under (c : Code G σ R) : Code G (σ × υ) R' where
  g x s := Prod.fst <$> (c.g x s.1).serve w s.2
  h y s := Prod.fst <$> (c.h y s.1).serve w s.2
  note x d s := (c.note x d s.1, s.2)
  offer m grp i := (c.offer m grp i).under w
  «open» m o k := (c.open m o k).under w
  keep m κ k r g s := (c.keep m κ k r g s).under w
  enter m κ k r g s v := (c.enter m κ k r g s v).under w
  commit m k := (c.commit m k).under w
  reveal m τ k a ct := (c.reveal m τ k a ct).under w
  answer m τ k a ct g e β := (c.answer m τ k a ct g e β).under w
  give m k j x := (c.give m k j x).under w
  take m k j x tag := (c.take m k j x tag).under w
theorem serve_bind' (p : Prog Q R α) (f : α → Prog Q R β) (u : υ) :
    (p >>= f).serve w u = p.serve w u >>= fun r => (f r.1).serve w r.2 := Law.serve_bind ..
theorem serve_map' (f : α → β) (p : Prog Q R α) (u : υ) : (f <$> p).serve w u = (fun r => (f r.1, r.2)) <$> p.serve w u :=
  serve_bind' w p _ u
@[simp] theorem under_run (p : Act σ R α) (s : σ × υ) :
    (p.under w).run s = (fun r => (r.1.1, r.1.2, r.2)) <$> (p.run s.1).serve w s.2 := rfl
theorem morph_under : Morph (σ := σ) fun _ p => Act.under w p := ⟨fun _ _ => rfl, fun _ _ p f => funext fun s => by
  refine (under_run w _ s).trans (Eq.symm ((act_run_bind s _ _).trans ?_))
  rw [act_run_bind, serve_bind', under_run, bind_map_left, _root_.map_bind]
  congr 1; funext r; rcases r with ⟨⟨_ | a, s'⟩, u⟩ <;> rfl⟩
/-- The program leaves w's state as it is. -/
def Still (p : Prog Q R α) : Prop := ∀ u, p.serve w u = (·, u) <$> Prod.fst <$> p.serve w u
variable {w} {c : Code G σ R} (hh : ∀ x s, Still w (c.g x s)) (hf : ∀ y s, Still w (c.h y s))
include hh hf
theorem carried_under (m : Mem G) : Carried (fun _ p => Act.under w p) c (c.under w) m := by
  refine ⟨fun x => ⟨funext fun s => ?_, funext fun s => ?_⟩, fun y => ⟨funext fun s => ?_, funext fun s => ?_⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · show _ <$> Prog.serve w (_ <$> c.g x s.1) s.2 = _ <$> Prod.fst <$> Prog.serve w (c.g x s.1) s.2
    rw [serve_map', hh x s.1 s.2]; simp only [Functor.map_map]
    congr 1; funext r; cases mark x r.1 <;> rfl
  · show _ <$> Prog.serve w (_ <$> _ <$> c.g x s.1) s.2 = _ <$> _ <$> Prod.fst <$> Prog.serve w (c.g x s.1) s.2
    rw [serve_map', serve_map', hh x s.1 s.2]; simp only [Functor.map_map]
  · refine (under_run w _ s).trans (Eq.symm ((lift_run s _).trans ?_))
    rw [lift_run, Code.callH, Code.callH, serve_map', serve_map', hf y s.1 s.2]; simp only [Functor.map_map, Code.under]
  · show _ <$> Prog.serve w (_ <$> _ <$> c.h y s.1) s.2 = _ <$> _ <$> Prod.fst <$> Prog.serve w (c.h y s.1) s.2
    rw [serve_map', serve_map', hf y s.1 s.2]; simp only [Functor.map_map]
theorem step_under (rho A) (x : Call G) (m : Mem G) (s : σ) (u : υ) : (step (c.under w) rho A x).run (m, s, u) =
    (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$> ((step c rho A x).run (m, s)).serve w u := by
  rw [step_run, step_run, serve_map', ← (morph_under w).inner (carried_under hh hf m), under_run]
  simp only [Functor.map_map]
omit hh hf in
theorem guard_under (c : Code G σ R) : (guard c).under w = guard (c.under w) := by
  have e := morph_under (σ := σ) w
  simp only [Code.under, guard, e.bind, e.test, e.pure]
end Under
end Flurry
