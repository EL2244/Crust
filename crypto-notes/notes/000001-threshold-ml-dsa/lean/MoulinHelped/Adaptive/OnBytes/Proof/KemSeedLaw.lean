import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedBox
import Common.Hops.Proof.On
import Common.Hops.Proof.Table
import Common.Hops.Proof.HiddenBase
/-! # The safe over the box and the safe over the ring, on one family of cells -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.KemSeed.OnLaw
open Classical Function Shared.Games Common Common.Hop
open Common (Layer Game Nothing)
open scoped ENNReal
variable {G : Setup} (k : Kit G) {β τ : Type}

abbrev Cells := (Fun ⊕ PairPoint) ⊕ SrcCell
abbrev Ans : Cells → Type := Two (Two Fun.Ans fun _ => Stream) fun _ => Stream
abbrev law : (z : Cells) → PMF (Ans z) := laws (laws Fun.law fun _ => unif _) fun _ => unif _
abbrev Fix := (z : Cells) → Ans z
abbrev Real := (Fun ⊕ ℕ × Bytes) ⊕ PairPoint
abbrev RealAns : Real → Type := Two (Two Fun.Ans fun _ => Stream) fun _ => Stream
instance : ∀ z, Countable (Ans z) := fun z => by rcases z with ((_ | _ | _) | _) | _ <;> infer_instance
def place : Real → Cells
  | .inl (.inl (.g w y)) => if w = label "source" then .inr (.inl y) else .inl (.inl (.g w y))
  | .inl (.inl f) => .inl (.inl f) | .inl (.inr c) => .inr (.inr c) | .inr p => .inl (.inr p)
theorem place_inj : Injective place := by
  intro a b e
  rcases a with ((a | ⟨w, y⟩ | a) | a) | a <;> rcases b with ((b | ⟨w', y'⟩ | b) | b) | b <;> simp only [place] at e <;>
    (try split_ifs at e) <;> simp_all
def back : (z : Real) → Ans (place z) → RealAns z
  | .inl (.inl (.g w y)), v => if h : w = label "source" then cast (by simp only [place, if_pos h]) v else cast (by simp only [place, if_neg h]) v
  | .inl (.inl (.hash _)), v => v | .inl (.inl (.prf ..)), v => v | .inl (.inr _), v => v | .inr _, v => v
theorem back_law (z : Real) : (law (place z)).map (back z) = laws (laws Fun.law fun _ => unif _) (fun _ => unif _) z := by
  have u (c : Cells) (e : Ans c = Stream) (h : ∀ y, c ≠ .inl (.inl (.hash y))) : (law c).map (cast e) = unif Stream := by
    rcases c with ((y | _ | _) | _) | _
    · exact absurd rfl (h y)
    all_goals exact PMF.map_id _
  rcases z with ((a | ⟨w, y⟩ | a) | a) | a
  any_goals exact PMF.map_id _
  by_cases h : w = label "source"
  · exact (congrArg (PMF.map · _) (funext fun v => dif_pos h)).trans (u _ _ fun y => by simp [place, h])
  · exact (congrArg (PMF.map · _) (funext fun v => dif_neg h)).trans (u _ _ fun y => by simp [place, h])
variable (g : Fix)
/-- The public functions as the safe over the ring reads them. -/
def funAt (f : Fun) : f.Ans := back (.inl (.inl f)) (g (place (.inl (.inl f))))
theorem funAt_source {w : Bytes} (h : w = label "source") (y : Bytes) : funAt g (.g w y) = g (.inr (.inl y)) := by
  have (c : Cells) (e : c = .inr (.inl y)) (e' : Ans c = Stream) : cast e' (g c) = g (.inr (.inl y)) := by subst e; rfl
  exact (dif_pos h).trans (this _ (if_pos h) _)
theorem funAt_other {f : Fun} (h : ∀ y, f ≠ .g (label "source") y) : funAt g f = g (.inl (.inl f)) := by
  rcases f with _ | ⟨w, y⟩ | _
  · rfl
  · have hw : ¬ w = label "source" := fun e => h y (e ▸ rfl)
    have (c : Cells) (e : c = .inl (.inl (.g w y))) (e' : Ans c = Stream) : cast e' (g c) = g (.inl (.inl (.g w y))) := by subst e; rfl
    exact (dif_neg hw).trans (this _ (if_neg hw) _)
  · rfl
def ringLaw (y : RingCall G) (r : Ring G) : PMF (y.Reply × Ring G) := fixed (fun z => g (.inl (.inr z))) (Ring.answer k false y r)
def boxLaw (host : (x : Src) → τ → Sc (x.Reply × τ)) (y : Src) (b : τ) : PMF (y.Reply × τ) := fixed (fun z => g (.inr z)) (host y b)
/-- The calls of the safe over the box, at a fixed table. -/
def overBox (host : (x : Src) → τ → Sc (x.Reply × τ)) :
    (z : (RingCall G ⊕ Fun) ⊕ Src) → Ring G × τ → PMF (Two (Two RingCall.Reply Fun.Ans) Src.Reply z × Ring G × τ)
  | .inl (.inl y), u => (ringLaw k g y u.1).map fun q => (q.1, q.2, u.2)
  | .inl (.inr f), u => .pure (g (.inl (.inl f)), u)
  | .inr y, u => (boxLaw g host y u.2).map fun q => (q.1, u.1, q.2)
/-- The calls of the safe over the ring, at a fixed table. -/
def overRing : (z : RingCall G ⊕ Fun ⊕ ℕ × Bytes) → Ring G → PMF (Two RingCall.Reply (Two Fun.Ans fun _ => Stream) z × Ring G)
  | .inl y, r => ringLaw k g y r
  | .inr (.inl f), r => .pure (funAt g f, r)
  | .inr (.inr c), r => .pure (g (.inr (.inr c)), r)

theorem fixed_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z') → V' z) (r : (z : Z) → Prog Z' V' (V z)) (v : (z : Z) → V z)
    (h : ∀ z, fixed g (r z) = .pure (v z)) (p : Prog Z V β) : fixed g (p.via r) = fixed v p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask z f ih => exact (fixed_bind g (r z) _).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem fixed_serve {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R β) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask z f ih => exact (fixed_bind g (h z s) _).trans (congrArg _ (funext fun r => ih _ _))
theorem serve_side {Q Z Z₀ Z₁ : Type} {R : Q → Type} {V : Z → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type} (h : (x : Q) → τ → Prog Z V (R x × τ))
    (p : Prog Z₁ V₁ β) (t : τ) : (p.via fun z => (.ask (.inr (.inr z)) .ret : Prog (Q ⊕ Z₀ ⊕ Z₁) (Two R (Two V₀ V₁)) (V₁ z))).serve (Hop.under _ h) t =
      (·, t) <$> p.via fun z => .ask (.inl (.inr z)) .ret := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask z f ih => exact congrArg (Prog.ask _) (funext ih)

theorem lawWith_bind' {Q σ γ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R β) (f : β → Prog Q R γ) (s : σ) :
    lawWith h (p >>= f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => rw [lawWith, PMF.pure_bind]; rfl
  | draw q f ih => exact (congrArg _ (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask z f ih => exact (congrArg _ (funext fun b => ih _ _)).trans (PMF.bind_bind ..).symm
theorem lawWith_map' {Q σ γ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R β) (f : β → γ) (s : σ) :
    lawWith h (f <$> p) s = (lawWith h p s).map fun r => (f r.1, r.2) := lawWith_bind' h p _ s
theorem lawWith_nest {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q') → τ → PMF (R' x × τ)) (i : (x : Q) → σ → Prog Q' R' (R x × σ))
    (h' : (x : Q) → σ × τ → PMF (R x × σ × τ)) (e : ∀ z r b, lawWith h (i z r) b = (h' z (r, b)).map fun q => ((q.1, q.2.1), q.2.2))
    (p : Prog Q R β) (r : σ) (b : τ) : lawWith h (p.serve i r) b = (lawWith h' p (r, b)).map fun q => ((q.1, q.2.1), q.2.2) := by
  induction p generalizing r b with
  | ret a => exact (PMF.pure_map (fun q : β × σ × τ => ((q.1, q.2.1), q.2.2)) (a, r, b)).symm
  | draw q f ih => exact (congrArg _ (funext fun a => ih a r b)).trans (PMF.map_bind ..).symm
  | ask z f ih =>
    refine (lawWith_bind' h (i z r) _ b).trans ?_
    rw [e, PMF.bind_map]
    exact (congrArg _ (funext fun q => ih _ _ _)).trans (PMF.map_bind ..).symm
def down (host : (x : Src) → τ → Sc (x.Reply × τ)) : (y : Src ⊕ Fun ⊕ PairPoint) → τ →
    Prog Cells Ans (Two Src.Reply (Two Fun.Ans fun _ => Stream) y × τ) := Hop.under (Two Fun.Ans fun _ => Stream) host
def hostU (host : (x : Src) → τ → Sc (x.Reply × τ)) (x : SecretCall G) (s : (Safe G × Ring G) × τ) : Prog Cells Ans (x.Reply × (Safe G × Ring G) × τ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun p => (p.1.1, p.1.2, p.2)) <$> (SafeS.answer k s.1.1 x).serve (inner k) s.1.2).serve (down host) s.2
theorem fixed_hostU (host : (x : Src) → τ → Sc (x.Reply × τ)) (x : SecretCall G) (s : Safe G) (r : Ring G) (b : τ) :
    fixed g (hostU k host x ((s, r), b)) = (lawWith (overBox k g host) (SafeS.answer k s x) (r, b)).map fun q => (q.1.1, (q.1.2, q.2.1), q.2.2) := by
  have one (z r b) : lawWith (fun x s => fixed g (down host x s)) (inner k z r) b = (overBox k g host z (r, b)).map fun q => ((q.1, q.2.1), q.2.2) := by
    rw [← fixed_serve]
    rcases z with (y | f) | y
    · refine (congrArg (fixed g) (serve_side host _ b)).trans ?_
      rw [fixed_map, fixed_via g _ (fun z => g (.inl (.inr z))) fun _ => rfl, overBox, PMF.map_comp]; rfl
    · rw [overBox, PMF.pure_map]; rfl
    · refine (fixed_bind g (second (host y b)) _).trans ?_
      rw [second, fixed_via g _ (fun z => g (.inr z)) fun _ => rfl, overBox, PMF.map_comp]; rfl
  rw [hostU, fixed_map, fixed_serve, lawWith_map', lawWith_nest _ _ _ one, PMF.map_comp, PMF.map_comp]; rfl
def route (z : Real) : Prog Cells Ans (RealAns z) := back z <$> call (place z)
def downRing : (y : RingCall G ⊕ Fun ⊕ ℕ × Bytes) → Ring G → Prog Real RealAns (Two RingCall.Reply (Two Fun.Ans fun _ => Stream) y × Ring G) :=
  Hop.under (Two Fun.Ans fun _ => Stream) (Ring.answer k false)
def hostR (seeded : Bool) (x : SecretCall G) (s : Safe G × Ring G) : Prog Real RealAns (x.Reply × Safe G × Ring G) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (s.1.answer k seeded x).serve (downRing k) s.2
def hostS (seeded : Bool) (x : SecretCall G) (s : Safe G × Ring G) : Prog Cells Ans (x.Reply × Safe G × Ring G) := (hostR k seeded x s).via route
theorem fixed_hostS (seeded : Bool) (x : SecretCall G) (s : Safe G) (r : Ring G) :
    fixed g (hostS k seeded x (s, r)) = (lawWith (overRing k g) (s.answer k seeded x) r).map fun q => (q.1.1, q.1.2, q.2) := by
  rw [hostS, fixed_via g route (fun z => back z (g (place z))) fun _ => rfl, hostR, fixed_map, fixed_serve]
  congr 2
  funext z r
  rcases z with y | f | c
  · exact fixed_via _ _ (fun z => g (.inl (.inr z))) (fun _ => rfl) _
  all_goals rfl
def start {Z : Type} {V : Z → Type} (f : Ring G → β) : Prog Z V ((Party G → Bytes) × β) := (fun y => (y.1, f y.2)) <$> Ring.first k
theorem chance_upper (host : (x : Src) → τ → Sc (x.Reply × τ)) (b : τ) (C : Linking.Caller G) :
    (Hop.box (fun _ : SrcCell => unif Stream) b host fun _ => True).chance ((upper k).run C) =
      (Game.on law (start k fun r => ((({} : Safe G), r), b)) (hostU k host) fun a _ => pure a).chance C := by
  refine (comp_on ..).trans ?_
  congr 2
  funext a s
  simp only [decide_true, Bool.and_true]; rfl
theorem chance_safe (seeded : Bool) (C : Linking.Caller G) : Game.chance ((safe k seeded).comp (ring k false)) C =
    (Game.on law (start k fun r => (({} : Safe G), r)) (hostS k seeded) fun a _ => pure a).chance C := by
  have e : Game.chance ((safe k seeded).comp (ring k false)) C = (Game.on (V := RealAns) (laws (laws Fun.law fun _ => unif _) fun _ => unif _)
      (start k fun r => (({} : Safe G), r)) (hostR k seeded) fun a _ => pure a).chance C := by
    refine ((chance_comp ..).trans (comp_on ..)).trans ?_
    congr 2
    funext a s
    simp only [Bool.not_false, Bool.true_or, Bool.and_true]; rfl
  exact e.trans (on_via route (fun p => tools.tables.1 _ _ _ _ _ _ law place back p place_inj back_law) ..).symm
end MoulinHelped.Adaptive.OnBytes.KemSeed.OnLaw
