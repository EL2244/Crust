import Common.Tools.Mean
import Rime.Turns.Proof.Late.Setup
/-! # Rime in turns: a layer over Rime's game as one run -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {form : Form} {q : Bool} {α : Type}
def begin {Q : Type} {R : Q → Type} (Tn : Signer (setting ρ W)) : Prog Q R (Dealt.Input (setting ρ W) × Dealt.State Tn) := do
  let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Fin ρ.n → Key))
  pure ((rho, A, fun i => (W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => Tn.empty, []⟩)
def finish (Tn : Signer (setting ρ W)) (c : Win) (o : Dealt.Output) (s : Dealt.State Tn) : Prog (Dealt.Ora Tn) Dealt.Ora.Ans Bool :=
  if s.lost then pure false else s.group.elim (pure false) fun g =>
    verdict Tn c (fun y => call (Dealt.Ora.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
theorem dealt_on (Tn : Signer (setting ρ W)) (c C') :
    dealtGame Tn c C' = Game.on Dealt.Ora.law (begin Tn) (Dealt.answer C') (finish Tn c) := rfl
theorem whole_on (C' : PieceSet (setting ρ W)) : wholeGame C' = Game.on Dealt.Ora.law (begin _) (Dealt.answer C') wholeLast := rfl
def DS.first (rho : Key) (A : Mat) (ks : Fin ρ.n → Key) : DS ρ W := ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩
def input (rho : Key) (A : Mat) (ks : Fin ρ.n → Key) : Dealt.Input (setting ρ W) := (rho, A, fun i => (W.identity.gen (ks i)).1)
def opening (F : Key → Mat → (Fin ρ.n → Key) → ℝ≥0∞) : ℝ≥0∞ :=
  avg (unif Key) fun rho => avg (unif Mat) fun A => avg (unif (Fin ρ.n → Key)) fun ks => F rho A ks
theorem opening_le {F F' : Key → Mat → (Fin ρ.n → Key) → ℝ≥0∞} (h : ∀ rho A ks, F rho A ks ≤ F' rho A ks) : opening F ≤ opening F' :=
  avg_le_avg fun _ _ => avg_le_avg fun _ _ => avg_le_avg fun _ _ => h _ _ _
theorem base_first (t : Lo ρ W) (ts : Si ρ W T) (rho A ks) :
    Base t ts (fun _ => ⟨⟨none, none⟩, false, none⟩) (.start (input rho A ks)) (.first rho A ks) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, by simp [DS.first], by simp [DS.first], rfl, rfl, by simp [DS.first], by simp [DS.first],
    by simp [Above.start, ids, sessionIds], fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, by simp [Above.start], by simp [Above.start],
      fun _ _ => rfl⟩, by simp [Above.start], by simp [Above.start]⟩
variable (C' : PieceSet (setting ρ W)) (t : Lo ρ W) (ts : Si ρ W T)
def semZ : (z : Side ρ W T ⊕ Low ρ W) → Sh ρ W T → PMF (Two Side.Ans Dealt.Ora.Ans z × Sh ρ W T)
  | .inl z, S => sideAt ts z S
  | .inr z, S => .pure (t z, S)
theorem law_second (p : Prog (Low ρ W) Dealt.Ora.Ans α) (S) : lawWith (semZ t ts) (second p) S = (fixed t p).map (·, S) :=
  law_still (fun _ => lawWith_call ..) p
theorem law_under (p : U ρ W T α) (d : DS ρ W) (S) : lawWith (semZ t ts) (p.serve (Hop.under Side.Ans (Dealt.answer C')) d) S =
    (lawWith (semR C' t ts) p (d, S)).map fun r => ((r.1, r.2.1), r.2.2) := by
  rw [lawWith_serve]
  congr 2; funext y u
  rcases y with x | z
  · rw [Hop.under, law_second, PMF.map_comp]; rfl
  · show PMF.map _ ((sideAt ts z u.2).bind fun r => PMF.pure ((r.1, u.1), r.2)) = _
    rw [PMF.map_bind]; exact congrArg _ (funext fun r => PMF.pure_map ..)
abbrev Rs (ρ : Row) (W : World ρ.n) (T : ℕ) := (Above ρ W T × DS ρ W) × Sh ρ W T
variable (hst : (x : Dealt.Call (Tq ρ W T form q)) → Above ρ W T → U ρ W T (x.Reply × Above ρ W T)) (lst : Dealt.Output → Above ρ W T → Dealt.Output)
  (l : Dealt.Output → DS ρ W → Prog (Low ρ W) Dealt.Ora.Ans Bool)
def hostR (x : Dealt.Call (Tq ρ W T form q)) (s : Rs ρ W T) : PMF (x.Reply × Rs ρ W T) :=
  (lawWith (semR C' t ts) (hst x s.1.1) (s.1.2, s.2)).map fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)
def finR (o : Dealt.Output) (s : Rs ρ W T) : ℝ≥0∞ := fixed t (l (lst o s.1.1) s.1.2) true
def layerOf : Down (ρ := ρ) (W := W) (T := T) form q :=
  ⟨Above ρ W T, Side ρ W T, Side.Ans, Side.law, fun x => pure (x, .start x), hst, fun o s => pure (lst o s)⟩
def playR (B : Player ρ W T form q) : Prog (Side ρ W T ⊕ Low ρ W) (Two Side.Ans Dealt.Ora.Ans) Bool :=
  play (second (begin _) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((layerOf hst lst).first y.1).serve (Hop.under Side.Ans (Dealt.answer C')) y.2) (Law.nest hst (Hop.under Side.Ans (Dealt.answer C')))
    (fun a s => ((layerOf hst lst).last a s.1).serve (Hop.under Side.Ans (Dealt.answer C')) s.2 >>= fun r => second (l r.1 r.2)) B
theorem chance_right (B : Player ρ W T form q) : (Game.on Dealt.Ora.law (begin _) (Dealt.answer C') l).chance ((layerOf hst lst).run B) =
    (lazy (laws Side.law Dealt.Ora.law) (playR C' hst lst l B) (fun _ => none) true).toReal :=
  (comp_on (layerOf hst lst) _ _ _ _ B).trans (chance_on ..)
theorem avg_right (B : Player ρ W T form q) : avg (lawWith (semZ t ts) (playR C' hst lst l B) fun _ => none) (fun r => indB r.1) =
    opening fun rho A ks => val (hostR C' t ts hst) (finR t lst l) (B (input rho A ks)) ((.start (input rho A ks), .first rho A ks), fun _ => none) := by
  have e : Common.under (semZ t ts) (Law.nest hst (Hop.under Side.Ans (Dealt.answer C'))) = hostR C' t ts hst := by
    funext x s
    rw [Common.under, Law.nest, lawWith_map, law_under, PMF.map_comp, PMF.map_comp]; rfl
  have e' : (fun a (s : Rs ρ W T) => avg (lawWith (semZ t ts) (((layerOf hst lst).last a s.1.1).serve
      (Hop.under Side.Ans (Dealt.answer C')) s.1.2 >>= fun r => second (l r.1 r.2)) s.2) fun r => indB r.1) = finR t lst l := by
    funext a s
    refine (congrArg (avg · _) (law_second t ts (l (lst a s.1.1) s.1.2) s.2)).trans ?_
    rw [avg_map, finR, ← avg_true]; rfl
  rw [playR, avg_play, e, e']
  refine (Share.avg_bind' ..).trans (congrArg _ (funext fun rho => (Share.avg_bind' ..).trans (congrArg _ (funext fun A => ?_))))
  exact (Share.avg_bind' ..).trans (congrArg _ (funext fun ks => avg_pure ..))
instance (x : Point ρ W T) : Countable x.Ans := by
  rcases x with x | _ | _
  · cases x <;> infer_instance
  all_goals infer_instance
theorem countable_ora {Tn : Signer (setting ρ W)} (h : ∀ x, Countable (Tn.A x)) (z : Dealt.Ora Tn) : Countable z.Ans := by
  rcases z with x | y | ⟨i, u⟩ | ⟨i, j, u⟩
  · exact h x
  · infer_instance
  · cases u <;> infer_instance
  · cases u <;> infer_instance
instance (z : Dealt.Ora (Tq ρ W T form q)) : Countable z.Ans := countable_ora (fun x => inferInstanceAs (Countable (Point.Ans x))) z
instance (z : Low ρ W) : Countable z.Ans := countable_ora (fun x => by cases x <;> infer_instance) z
instance (z : Side ρ W T) : Countable z.Ans := by cases z <;> infer_instance
theorem eval_pointOf {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (hash : Bytes → Prog Z V Out) (k msg y) :
    eval g (pointOf hash k msg y) = eval (fun y => eval g (hash y)) (pointOf call k msg y) := by
  have : pointOf hash k msg y = (pointOf call k msg y : P _).via hash := by
    unfold pointOf
    cases Strong.sigDecode y <;> simp [verify, recompute, digest]
  rw [this, eval_via]
/-- The challenge input of a signature that verifies. -/
def pointAt (f : Bytes → Out) (k : PK) (msg y : Bytes) : Option Bytes := eval f (pointOf call k msg y)
theorem fixed_pointOf {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (hash y)) (k msg y) :
    fixed g (pointOf hash k msg y) = .pure (pointAt (fun y => eval g (hash y)) k msg y) :=
  (fixed_eval g (Share.noDraw_pointOf h ..)).trans (congrArg _ (eval_pointOf ..))
theorem fixed_verdict {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (hash y))
    (Tn : Signer (setting ρ W)) (weak : Bool) (k lg ctx M a b) :
    fixed g (verdict Tn (if weak then .weak else .released) hash k lg ctx M a b) = .pure (decide (ctx.length < 256 ∧
      ∃ x ∈ pointAt (fun y => eval g (hash y)) k (format ctx M) a,
        if weak then ∀ i S ct, (i, .bind S ct (format ctx M)) ∉ lg else ¬ Tn.Released lg (format ctx M) x)) := by
  rw [verdict, fixed_bind, fixed_pointOf g h, PMF.pure_bind, fixed_bind, fixed_pointOf g h, PMF.pure_bind, fixed_pure]
  cases weak <;> simp
end Rime.Turns
