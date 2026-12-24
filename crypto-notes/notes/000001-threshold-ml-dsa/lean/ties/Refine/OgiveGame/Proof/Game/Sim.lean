import Common.Hops.Proof.Eval
import Common.Threshold.Proof.Fixed
import Common.Tools.Prog
/-! # A host, and a game behind a front, along one adversary -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common Common.Hop
variable {Q Q' Z α β γ S N σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem bind_le {p : PMF α} {f : α → PMF β} {f' : α → PMF γ} {b : β} {c : γ} (h : ∀ a ∈ p.support, f a b ≤ f' a c) :
    p.bind f b ≤ p.bind f' c := by
  simp only [PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases c : a ∈ p.support
  · exact mul_le_mul_right (h a c) _
  · rw [(PMF.apply_eq_zero_iff p a).2 c, zero_mul, zero_mul]
theorem served_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (k : α → Prog Q R β) (s : σ) :
    (p.bind k).serve h s = (p.serve h s).bind fun r => (k r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    show (h x s).bind _ = ((h x s).bind _).bind _
    exact (congrArg _ (funext fun r => ih r.1 r.2)).trans (LawfulMonad.bind_assoc (h x s) _ _).symm
theorem served_map (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (k : α → β) (s : σ) :
    (k <$> p).serve h s = (fun r => (k r.1, r.2)) <$> p.serve h s := served_bind h p _ s
theorem served_call (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s : σ) : (call x).serve h s = h x s :=
  bind_pure (h x s)
/-- A host on a larger state that moves one part alone. -/
theorem served_lift {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (e : σ → τ)
    (he : ∀ x s, h' x (e s) = (fun r => (r.1, e r.2)) <$> h x s) (p : Prog Q R α) (s : σ) :
    p.serve h' (e s) = (fun r => (r.1, e r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    show h' x (e s) >>= _ = _ <$> (h x s >>= _)
    rw [he, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

variable (g : (z : Z) → V z) (host : (y : Q) → S → PMF (R y × S)) (front : (y : Q) → N → Prog Q' R' (R y × N))
  (h : (x : Q') → σ → Prog Z V (R' x × σ)) (Rel : S → N → σ → Prop)
/-- One joint draw gives the move at the host and at the game behind the front, with one reply and related states. -/
def Coupled (y : Q) (s : S) (n : N) (c : σ) : Prop := ∃ p : PMF (R y × S × N × σ), host y s = p.map (fun a => (a.1, a.2.1)) ∧
  fixed g ((front y n).serve h c) = p.map (fun a => ((a.1, a.2.2.1), a.2.2.2)) ∧ ∀ a ∈ p.support, Rel a.2.1 a.2.2.1 a.2.2.2
variable {g host front h Rel}
theorem Coupled.pure {y s n c r s' n' c'} (e : host y s = .pure (r, s')) (e' : fixed g ((front y n).serve h c) = .pure ((r, n'), c'))
    (k : Rel s' n' c') : Coupled g host front h Rel y s n c :=
  ⟨.pure (r, s', n', c'), by rw [e, PMF.pure_map], by rw [e', PMF.pure_map], fun a ha => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha; exact k⟩
/-- A move with no draw. -/
theorem Coupled.eval {y s n c r s'} (e : host y s = .pure (r, s')) (d : NoDraw ((front y n).serve h c))
    (k : let z := eval g ((front y n).serve h c); z.1.1 = r ∧ Rel s' z.1.2 z.2) : Coupled g host front h Rel y s n c :=
  .pure e (by rw [fixed_eval g d, ← k.1]) k.2
/-- A move on one draw from w. -/
theorem Coupled.draw {y s n c} (w : PMF γ) (r : γ → R y) (s' : γ → S) (n' : γ → N) (c' : γ → σ) (e : host y s = w.map fun x => (r x, s' x))
    (e' : fixed g ((front y n).serve h c) = w.map fun x => ((r x, n' x), c' x)) (k : ∀ x ∈ w.support, Rel (s' x) (n' x) (c' x)) :
    Coupled g host front h Rel y s n c :=
  ⟨w.map fun x => (r x, s' x, n' x, c' x), by rw [e, PMF.map_comp]; rfl, by rw [e', PMF.map_comp]; rfl, fun a ha => by
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha; exact k x hx⟩
theorem simulate (step : ∀ y s n c, Rel s n c → Coupled g host front h Rel y s n c) (F : α → S → PMF β) (F' : α → σ → PMF γ) {b : β} {d : γ}
    (hF : ∀ a s n c, Rel s n c → F a s b ≤ F' a c d) (p : Prog Q R α) : ∀ s n c, Rel s n c →
    ((lawWith host p s).bind fun z => F z.1 z.2) b ≤ ((fixed g ((p.serve front n).serve h c)).bind fun z => F' z.1.1 z.2) d := by
  induction p with
  | ret a =>
    intro s n c k
    show ((PMF.pure (a, s)).bind _) b ≤ ((PMF.pure ((a, n), c)).bind _) d
    rw [PMF.pure_bind, PMF.pure_bind]
    exact hF a s n c k
  | draw l k ih =>
    intro s n c r
    show ((l.bind _).bind _) b ≤ ((l.bind _).bind _) d
    rw [PMF.bind_bind, PMF.bind_bind]
    exact bind_le fun x _ => ih x s n c r
  | ask x k ih =>
    intro s n c r
    obtain ⟨p, e1, e2, hp⟩ := step x s n c r
    rw [lawWith, Prog.serve, served_bind, Threshold.Witness.fixed_bind', PMF.bind_bind, PMF.bind_bind, e1, e2, PMF.bind_map, PMF.bind_map]
    exact bind_le fun a ha => ih _ _ _ _ (hp a ha)
/-- The whole play on one table: the first draws, the run and the verdict. -/
theorem fixed_play {I : Type} (w : PMF I) (w' : PMF γ) (start : σ) (e : I → γ → σ → τ) {h' : (x : Q') → τ → Prog Z V (R' x × τ)}
    (hh : I → γ → (x : Q') → σ → Prog Z V (R' x × σ)) (he : ∀ a x y s, h' y (e a x s) = (fun r => (r.1, e a x r.2)) <$> hh a x y s)
    (last : α → τ → Prog Z V Bool) (A : I → Prog Q R α) (fr : I → (y : Q) → N → Prog Q' R' (R y × N)) (n : I → N) :
    fixed g (play (do let a ← sample w; let x ← sample w'; pure (a, e a x start)) h' last fun a => Prod.fst <$> (A a).serve (fr a) (n a)) =
      w.bind fun a => w'.bind fun x => (fixed g (((A a).serve (fr a) (n a)).serve (hh a x) start)).bind fun z =>
        fixed g (last z.1.1 (e a x z.2)) := by
  show w.bind _ = _
  refine congrArg _ (funext fun a => ?_)
  show w'.bind _ = _
  refine congrArg _ (funext fun x => ?_)
  show fixed g (Prog.serve h' _ (e a x start) >>= _) = _
  rw [served_lift _ (he a x), served_map, Threshold.Witness.fixed_bind, Threshold.Witness.fixed_map, Threshold.Witness.fixed_map,
    PMF.bind_map, PMF.bind_map]
  rfl
end Refine.Ogive.Play
