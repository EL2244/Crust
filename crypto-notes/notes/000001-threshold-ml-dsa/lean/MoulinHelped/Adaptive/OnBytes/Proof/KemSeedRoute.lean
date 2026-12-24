import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedBox
import MoulinHelped.Adaptive.OnBytes.Proof.ByteApart
import Common.Hops.Proof.On
import Common.Hops.Proof.Table
import Common.Hops.Proof.HiddenBase
/-! # The safe over the ring and the safe over the box of the source, on one family of cells -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.KemSeed
open Classical Function Shared.Games Common Common.Hop
open Common (Layer Game Nothing)
open Common.Hop.Key (avg_bind')
open scoped ENNReal
variable {G : Setup} {β γ τ : Type}

/-- The cells below the safe and the ring, and those below the safe and the box. The answers have one family of types. -/
abbrev RCell := (Fun ⊕ ℕ × Bytes) ⊕ PairPoint
abbrev RAns : RCell → Type := Two (Two Fun.Ans fun _ => Stream) fun _ => Stream
abbrev UCell := (Fun ⊕ PairPoint) ⊕ SrcCell
abbrev UAns : UCell → Type := Two (Two Fun.Ans fun _ => Stream) fun _ => Stream
abbrev rLaw : (z : RCell) → PMF (RAns z) := laws (laws Fun.law fun _ => unif _) fun _ => unif _
abbrev uLaw : (z : UCell) → PMF (UAns z) := laws (laws Fun.law fun _ => unif _) fun _ => unif _
abbrev Table := (z : UCell) → UAns z
instance (z : UCell) : Countable (UAns z) := by rcases z with (f | _) | _; · cases f <;> infer_instance
                                                all_goals infer_instance
def place : RCell → UCell
  | .inl (.inl (.g w y)) => if w = label "source" then .inr (.inl y) else .inl (.inl (.g w y))
  | .inl (.inl f) => .inl (.inl f) | .inl (.inr c) => .inr (.inr c) | .inr p => .inl (.inr p)
theorem place_inj : Injective place := by
  rintro ((f | c) | p) ((f' | c') | p') e
  · cases f <;> cases f' <;> simp only [place] at e <;> (try split_ifs at e) <;> simp_all
  all_goals first | (cases f <;> simp only [place] at e <;> (try split_ifs at e) <;> simp_all) | skip
  all_goals first | (cases f' <;> simp only [place] at e <;> (try split_ifs at e) <;> simp_all) | simp_all [place]
theorem place_type (z : RCell) : UAns (place z) = RAns z := by
  rcases z with (f | c) | p
  · cases f <;> simp only [place]
    all_goals first | rfl | (split_ifs <;> rfl)
  all_goals rfl
theorem place_law (z : RCell) : HEq (uLaw (place z)) (rLaw z) := by
  rcases z with (f | c) | p
  · cases f with
    | g w y =>
      by_cases h : w = label "source"
      · rw [show place (.inl (.inl (.g w y))) = .inr (.inl y) from if_pos h]; rfl
      · rw [show place (.inl (.inl (.g w y))) = .inl (.inl (.g w y)) from if_neg h]; rfl
    | _ => rfl
  all_goals rfl
theorem map_cast {A B : Type} (h : A = B) (p : PMF A) (q : PMF B) (e : HEq p q) : p.map (cast h) = q := by
  subst h; cases e; exact PMF.map_id _
def route (z : RCell) : Prog UCell UAns (RAns z) := cast (place_type z) <$> call (place z)
theorem route_keeps (p : Prog RCell RAns Bool) : lazy uLaw (p.via route) (fun _ => none) = lazy rLaw p fun _ => none :=
  Moment.tables.1 _ _ _ _ _ _ _ place (fun z => cast (place_type z)) p place_inj fun z => map_cast _ _ _ (place_law z)

variable (k : Kit G) (g : Table)
/-- The value of a public function: G at the label of the source lies in the box. -/
def funAt : (f : Fun) → f.Ans
  | .g w y => if w = label "source" then g (.inr (.inl y)) else g (.inl (.inl (.g w y)))
  | .hash y => g (.inl (.inl (.hash y))) | .prf key w y => g (.inl (.inl (.prf key w y)))
theorem cast_table {u u' : UCell} (e : u = u') {B : Type} (h : UAns u = B) (h' : UAns u' = B) : cast h (g u) = cast h' (g u') := by subst e; rfl
theorem route_fun (f : Fun) : cast (place_type (.inl (.inl f))) (g (place (.inl (.inl f)))) = funAt g f := by
  cases f with
  | g w y =>
    simp only [funAt]
    split_ifs with h
    · exact cast_table g (if_pos h) _ rfl
    · exact cast_table g (if_neg h) _ rfl
  | _ => rfl
def ringAt (y : RingCall G) (r : Ring G) : PMF (y.Reply × Ring G) := fixed (fun p => g (.inl (.inr p))) (Ring.answer k false y r)
/-- The calls of the safe at a fixed table. -/
def realAt : (z : RingCall G ⊕ Fun ⊕ ℕ × Bytes) → Ring G → PMF (Two RingCall.Reply (Two Fun.Ans fun _ => Stream) z × Ring G)
  | .inl y, r => ringAt k g y r | .inr (.inl f), r => .pure (funAt g f, r) | .inr (.inr c), r => .pure (g (.inr (.inr c)), r)
variable (bh : (x : Src) → τ → Sc (x.Reply × τ))
def boxAt (y : Src) (t : τ) : PMF (y.Reply × τ) := fixed (fun c => g (.inr c)) (bh y t)
/-- The calls of the safe over the box at a fixed table. -/
def upAt : (z : (RingCall G ⊕ Fun) ⊕ Src) → Ring G × τ → PMF (Two (Two RingCall.Reply Fun.Ans) Src.Reply z × Ring G × τ)
  | .inl (.inl y), u => (ringAt k g y u.1).map fun a => (a.1, a.2, u.2) | .inl (.inr f), u => .pure (g (.inl (.inl f)), u)
  | .inr y, u => (boxAt g bh y u.2).map fun a => (a.1, u.1, a.2)

section
variable {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)}
theorem val_bind (fin : γ → σ → ℝ≥0∞) (p : Prog Q R β) (f : β → Prog Q R γ) (s : σ) :
    val h fin (p >>= f) s = val h (fun a s => val h fin (f a) s) p s := by
  induction p generalizing s with
  | ret a => rw [val_ret]; rfl
  | draw q j ih => rw [val_draw]; exact (val_draw ..).trans (congrArg _ (funext fun b => ih b s))
  | ask x j ih => rw [val_ask]; exact (val_ask ..).trans (congrArg _ (funext fun (r : R x × σ) => ih r.1 r.2))
theorem val_pure (fin : β → σ → ℝ≥0∞) (a : β) (s : σ) : val h fin (pure a) s = fin a s := val_ret ..
theorem val_map (fin : γ → σ → ℝ≥0∞) (p : Prog Q R β) (f : β → γ) (s : σ) : val h fin (f <$> p) s = val h (fun a => fin (f a)) p s :=
  (val_bind fin p _ s).trans (congrArg (val h · p s) (funext₂ fun _ _ => val_ret ..))
theorem val_fresh (fin : Bytes → σ → ℝ≥0∞) (n : ℕ) (s : σ) :
    val h fin (fresh n) s = avg (unif (Fin n → Fin 256)) fun c => fin (List.ofFn c) s :=
  (val_draw ..).trans (congrArg _ (funext fun _ => val_ret ..))
end
theorem fixed_second {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} (t : (z : Z₀ ⊕ Z) → Two V₀ V z) (p : Prog Z V β) :
    fixed t (second p) = fixed (fun z => t (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw q j ih => exact congrArg q.bind (funext ih)
  | ask z j ih => exact ih _
theorem fixed_ring (p : Prog PairPoint (fun _ => Stream) β) :
    fixed g ((second (V₀ := Two Fun.Ans fun _ : ℕ × Bytes => Stream) p).via route) = fixed (fun p => g (.inl (.inr p))) p := by
  induction p with
  | ret a => rfl
  | draw q j ih => exact congrArg q.bind (funext ih)
  | ask z j ih => exact ih _
theorem avg_real (p : Sf G β) (r : Ring G) (F : β × Ring G → ℝ≥0∞) :
    avg (fixed g ((p.serve (Hop.under _ (Ring.answer k false)) r).via route)) F = val (realAt k g) (fun a r => F (a, r)) p r := by
  induction p generalizing r with
  | ret a => rw [val_ret]; exact avg_pure ..
  | draw q j ih => rw [val_draw]; exact (avg_bind' ..).trans (congrArg _ (funext fun b => ih b r))
  | ask z j ih =>
    rw [val_ask]
    refine (congrArg (fun p => avg (fixed g p) F) (Hop.via_bind route _ _)).trans ?_
    rw [fixed_bind, avg_bind']
    simp only [ih]
    refine congrArg (avg · _) ?_
    rcases z with y | f | c
    · exact fixed_ring g _
    · exact congrArg (fun v => PMF.pure (v, r)) (route_fun g f)
    · rfl
theorem fixed_inner (p : Prog PairPoint (fun _ => Stream) β) (t : τ) :
    fixed g (((p.via fun z => .ask (.inr (.inr z)) .ret : Below β)).serve (Hop.under _ bh) t) = (fixed (fun p => g (.inl (.inr p))) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (fun x => (x, t)) a).symm
  | draw q j ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z j ih => exact ih _
theorem avg_up (q : Sq G β) (r : Ring G) (t : τ) (F : (β × Ring G) × τ → ℝ≥0∞) :
    avg (fixed g ((q.serve (inner k) r).serve (Hop.under _ bh) t)) F = val (upAt k g bh) (fun a u => F ((a, u.1), u.2)) q (r, t) := by
  induction q generalizing r t with
  | ret a => rw [val_ret]; exact avg_pure ..
  | draw q j ih => rw [val_draw]; exact (avg_bind' ..).trans (congrArg _ (funext fun b => ih b r t))
  | ask z j ih =>
    rw [val_ask]
    refine (congrArg (fun p => avg (fixed g p) F) (Law.serve_bind (inner k z r) _ t)).trans ?_
    refine (congrArg (avg · F) (fixed_bind ..)).trans ((avg_bind' ..).trans ?_)
    simp only [ih]
    rcases z with (y | f) | y
    · simp only [inner, upAt, fixed_inner, Key.avg_map, ringAt]
    · refine (avg_pure ..).trans ?_; simp only [upAt, avg_pure]
    · simp only [upAt, boxAt, Key.avg_map]
      refine (congrArg (avg · _) (fixed_bind ..)).trans ((avg_bind' ..).trans ?_)
      exact congrArg₂ avg (fixed_second ..) (funext fun _ => avg_pure ..)

/-- A call that neither reads a private cell nor G at the label of the source. -/
def Clear : RingCall G ⊕ Fun ⊕ ℕ × Bytes → Prop
  | .inl _ => True | .inr (.inl (.g w _)) => w ≠ label "source" | .inr (.inl _) => True | .inr (.inr _) => False
def Clean : Sf G β → Prop | .ret _ => True | .draw _ j => ∀ b, Clean (j b) | .ask x j => Clear x ∧ ∀ r, Clean (j r)
theorem val_lift {p : Sf G β} (h : Clean p) (F : β → Ring G × τ → ℝ≥0∞) (r : Ring G) (t : τ) :
    val (upAt k g bh) F (lift p) (r, t) = val (realAt k g) (fun a r => F a (r, t)) p r := by
  induction p generalizing r with
  | ret a => rw [val_ret]; exact val_ret ..
  | draw q j ih => rw [val_draw]; exact (val_draw ..).trans (congrArg _ (funext fun b => ih b (h b) r))
  | ask z j ih =>
    rw [val_ask]
    rcases z with y | f | c
    · refine (val_ask ..).trans ?_
      simp only [upAt, realAt, Key.avg_map]
      exact congrArg _ (funext fun a => ih _ (h.2 _) _)
    · refine (val_ask ..).trans ((avg_pure ..).trans (Eq.trans ?_ (avg_pure ..).symm))
      have e : funAt g f = g (.inl (.inl f)) := by
        cases f with
        | g w y => exact if_neg h.1
        | _ => rfl
      rw [e]; exact ih _ (h.2 _) _
    · exact h.1.elim

/-! ## Both sides as games on one family of cells -/
def opening {σ : Type} (f : Ring G → σ) : Prog UCell UAns ((Party G → Bytes) × σ) := (fun y => (y.1, f y.2)) <$> Ring.first k
def realHost (seeded : Bool) (x : SecretCall G) (s : Safe G × Ring G) : Prog UCell UAns (x.Reply × Safe G × Ring G) :=
  ((fun r => (r.1.1, r.1.2, r.2)) <$> (s.1.answer k seeded x).serve (Hop.under _ (Ring.answer k false)) s.2).via route
def upHost (x : SecretCall G) (s : (Safe G × Ring G) × τ) : Prog UCell UAns (x.Reply × (Safe G × Ring G) × τ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun p => (p.1.1, p.1.2, p.2)) <$> (SafeS.answer k s.1.1 x).serve (inner k) s.1.2).serve (Hop.under _ bh) s.2
theorem real_on (seeded : Bool) (C : Linking.Caller G) : Game.chance ((safe k seeded).comp (ring k false)) C =
    (Game.on uLaw (opening k fun r => (({} : Safe G), r)) (realHost k seeded) fun b _ => pure b).chance C := by
  rw [chance_comp, ring, comp_on]
  refine (on_via route route_keeps ..).symm.trans ?_
  congr 2
  funext b s; cases b <;> rfl
theorem up_on (t : τ) (C : Linking.Caller G) : (Hop.box (fun _ : SrcCell => unif Stream) t bh fun _ => True).chance ((upper k).run C) =
    (Game.on uLaw (opening k fun r => ((({} : Safe G), r), t)) (upHost k bh) fun b _ => pure b).chance C := by
  rw [Hop.box, comp_on]
  congr 2
  funext b s; cases b <;> simp only [decide_true] <;> rfl
theorem real_step (seeded : Bool) (x : SecretCall G) (s : Safe G × Ring G) (F : x.Reply × Safe G × Ring G → ℝ≥0∞) :
    avg (fixed g (realHost k seeded x s)) F = val (realAt k g) (fun a r => F (a.1, a.2, r)) (s.1.answer k seeded x) s.2 := by
  rw [realHost, Hop.via_map, fixed_map, Key.avg_map]; exact avg_real k g _ _ _
theorem up_step (x : SecretCall G) (s : (Safe G × Ring G) × τ) (F : x.Reply × (Safe G × Ring G) × τ → ℝ≥0∞) :
    avg (fixed g (upHost k bh x s)) F = val (upAt k g bh) (fun a u => F (a.1, (a.2, u.1), u.2)) (SafeS.answer k s.1.1 x) (s.1.2, s.2) := by
  rw [upHost, fixed_map, Key.avg_map]
  refine (congrArg (fun p => avg (fixed g p) _) (Law.serve_bind ((SafeS.answer k s.1.1 x).serve (inner k) s.1.2) _ s.2)).trans ?_
  refine (congrArg (avg · _) (fixed_bind ..)).trans ((avg_bind' ..).trans ?_)
  exact (congrArg _ (funext fun _ => avg_pure ..)).trans (avg_up k g bh (SafeS.answer k s.1.1 x) _ _ fun r => F (r.1.1.1, (r.1.1.2, r.1.2), r.2))
theorem avg_opening {σ : Type} (f : Ring G → σ) (F : (Party G → Bytes) × σ → ℝ≥0∞) :
    avg (fixed g (opening k f)) F = avg (unif (Party G → Dig)) fun x => F (fun h => (k.K.gen (x h)).1, f { seeds := x }) :=
  (avg_bind' ..).trans (congrArg _ (funext fun _ => avg_pure ..))
/-- From the safe over the ring to the safe over a box. -/
theorem real_le (seeded : Bool) (t₀ : τ) (Rel : Table → Safe G × Ring G → (Safe G × Ring G) × τ → Prop)
    (first : ∀ g x, Rel g ({}, { seeds := x }) (({}, { seeds := x }), t₀))
    (step : ∀ g (x : SecretCall G) s t (F : x.Reply × Safe G × Ring G → ℝ≥0∞) (F' : x.Reply × (Safe G × Ring G) × τ → ℝ≥0∞),
      Rel g s t → (∀ a s' t', Rel g s' t' → F (a, s') ≤ F' (a, t')) → val (realAt k g) (fun a r => F (a.1, a.2, r)) (s.1.answer k seeded x) s.2 ≤
        val (upAt k g bh) (fun a u => F' (a.1, (a.2, u.1), u.2)) (SafeS.answer k t.1.1 x) (t.1.2, t.2)) (C : Linking.Caller G) :
    Game.chance ((safe k seeded).comp (ring k false)) C ≤ (Hop.box (fun _ : SrcCell => unif Stream) t₀ bh fun _ => True).chance ((upper k).run C) :=
  (real_on k seeded C).trans_le <| le_trans (on_le uLaw (f := opening k fun r => (({} : Safe G), r)) (h := realHost k seeded) (l := fun b _ => pure b)
    (f' := opening k fun r => ((({} : Safe G), r), t₀)) (h' := upHost k bh) (l' := fun b _ => pure b) Rel
    (fun g F F' h => (avg_opening k g _ F).trans_le ((Key.avg_mono _ fun x => h _ _ _ (first g x)).trans (Eq.ge (avg_opening k g _ F'))))
    (fun g x s t F F' r h => (real_step k g seeded x s F).trans_le ((step g x s t F F' r h).trans (up_step k g bh x t F').ge))
    (fun _ _ _ _ _ => le_rfl) C) (up_on k bh t₀ C).ge
end MoulinHelped.Adaptive.OnBytes.KemSeed
