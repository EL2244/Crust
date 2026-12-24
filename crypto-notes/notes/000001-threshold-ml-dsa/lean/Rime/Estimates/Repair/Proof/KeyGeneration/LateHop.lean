import Common.OracleGames.Proof.Chains
import Rime.Estimates.Repair.Model.Protocol
import Rime.Estimates.Repair.Proof.KeyGeneration.LateGen
import Rime.Proof.Tools.BoxSpec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shown
open Classical Function Shared.Games Common
open scoped ENNReal
variable {I Z N H X α β σ τ Q : Type} {V : Z → Type} {Y : X → Type} {R : Q → Type}

theorem val_le {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (Rel : σ → τ → Prop) (Dead : σ → Prop) (Top : τ → Prop) (one : ∀ a s, fin a s ≤ 1)
    (dead : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (dead' : ∀ a s, Dead s → fin a s = 0)
    (top : ∀ x t, Top t → ∀ r ∈ (h' x t).support, Top r.2) (top' : ∀ a t, Top t → fin' a t = 1)
    (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      (∀ y, Dead y.2 → F y = 0) → (∀ y y', Top y'.2 → F y ≤ F' y') → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have ask : ∀ {σ : Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) x (k : R x → Prog Q R α) s,
      val h fin (.ask x k) s = avg (h x s) fun r => val h fin (k r.1) r.2 := fun h fin x k s => avg_bind ..
  have draw : ∀ {σ γ : Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) (q : PMF γ) (k : γ → Prog Q R α) s,
      val h fin (.draw q k) s = avg q fun b => val h fin (k b) s := fun h fin q k s => avg_bind ..
  have ret : ∀ {σ : Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) a s,
      val h fin (.ret a) s = fin a s := fun h fin a s => avg_pure ..
  have le : ∀ (p : Prog Q R α) s, val h fin p s ≤ 1 := fun p s => (avg_le_avg fun r _ => one _ _).trans (avg_const _ 1).le
  have zero : ∀ (p : Prog Q R α) s, Dead s → val h fin p s = 0 := by
    intro p; induction p with
    | ret a => intro s d; rw [ret, dead' a s d]
    | draw q k ih => intro s d; rw [draw]; simp only [ih _ s d, avg_const]
    | ask x k ih =>
      intro s d; rw [ask]
      exact le_zero_iff.1 ((avg_le_avg fun r hr => (ih r.1 r.2 (dead x s d r hr)).le).trans (avg_const _ 0).le)
  have full : ∀ (p : Prog Q R α) t, Top t → 1 ≤ val h' fin' p t := by
    intro p; induction p with
    | ret a => intro s d; rw [ret, top' a s d]
    | draw q k ih => intro s d; rw [draw]; exact (avg_const _ 1).ge.trans (avg_le_avg fun b _ => ih b s d)
    | ask x k ih => intro s d; rw [ask]; exact (avg_const _ 1).ge.trans (avg_le_avg fun r hr => ih r.1 r.2 (top x s d r hr))
  induction p with
  | ret a => intro s t r; rw [ret, ret]; exact last a s t r
  | draw q k ih => intro s t r; rw [draw, draw]; exact avg_le_avg fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r; rw [ask, ask]
    exact step x s t _ _ r (fun y s' t' r' => ih y s' t' r') (fun y d => zero _ _ d) fun y y' d => (le _ _).trans (full _ _ d)
theorem on_le_val (tl : Tools) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)}
    {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool} (A : I → Prog Q R α)
    (u : ∀ g, avg (fixed g f) (fun y => val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A y.1) y.2) ≤
      avg (fixed g f') fun y => val (fun x s => fixed g (h' x s)) (fun a s => fixed g (l' a s) true) (A y.1) y.2) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  have a := tl.fixes _ _ _ _ _ _ _ ν f h l A
  have b := tl.fixes _ _ _ _ _ _ _ ν f' h' l' A
  rw [a.2.1, b.2.1]
  have := a.2.2 (play f h l A) (play f' h' l' A) (pure false) 1 0 (by simp) (by simp) fun g => by
    rw [a.1, b.1, one_mul, add_zero]; exact (u g).trans le_self_add
  simpa [show lazy ν (pure false : Prog Z V Bool) (fun _ => none) = PMF.pure false from rfl] using this

abbrev Both (V : Z → Type) (Y : X → Type) : Z ⊕ Keyed.Cell N H X → Type := Two V (Keyed.Cell.Ans Y)
abbrev Spot (V : Z → Type) (N H : Type) (Y : X → Type) (z : Z) := (c : Z ⊕ Keyed.Cell N H X) × (Both V Y c → V z)
variable (loc : (z : Z) → Spot V N H Y z)
def routeAt {z : Z} : Spot V N H Y z → Prog (KCall N H X ⊕ Z) (Two (Keyed.Call.Reply Y any) V) (V z)
  | ⟨.inl z', m⟩ => .ask (.inr z') fun v => .ret (m v)
  | ⟨.inr (.base n x), m⟩ => .ask (.inl (.ask n x)) fun v => .ret (m v)
  | ⟨.inr (.own h x), m⟩ => .ask (.inl (.eval h x trivial)) fun v => .ret (m v)
  | ⟨.inr (.name h), m⟩ => .ask (.inl (.show h)) fun v => .ret (m v)
abbrev Table (V : Z → Type) (N H : Type) (Y : X → Type) := (c : Z ⊕ Keyed.Cell N H X) → Both V Y c
variable (g : Table V N H Y)
def pull (z : Z) : V z := (loc z).2 (g (loc z).1)
def earlyAt {z : Z} : Spot V N H Y z → V z
  | ⟨.inr (.own h x), m⟩ => m (g (.inr (.base (g (.inr (.name h))) x)))
  | ⟨c, m⟩ => m (g c)
def lateAt {z : Z} (t : List (H × N)) : Spot V N H Y z → V z × List (H × N)
  | ⟨.inr (.base n x), m⟩ => (match t.find? fun p => p.2 = n with
      | some p => m (g (.inr (.own p.1 x))) | none => m (g (.inr (.base n x))), t)
  | ⟨.inr (.name h), m⟩ => (m (g (.inr (.name h))), if h ∈ t.map (·.1) then t else t ++ [(h, g (.inr (.name h)))])
  | ⟨c, m⟩ => (m (g c), t)
def early (z : Z) : V z := earlyAt g (loc z)
def late (z : Z) (t : List (H × N)) : V z × List (H × N) := lateAt g t (loc z)
def Side (z : Z) : Prop := (loc z).1 matches .inl _
def isBase (z : Z) : Bool := (loc z).1 matches .inr (.base ..)
def Own (z : Z) : Prop := (loc z).1 matches .inr (.own ..)
theorem early_pull {z : Z} (h : ¬ Own loc z) : early loc g z = pull loc g z := by
  unfold early pull; unfold Own at h; generalize loc z = y at h ⊢; rcases y with ⟨_ | _ | _ | _, m⟩ <;> simp_all [earlyAt]
theorem late_pull {z : Z} (h : Side loc z ∨ Own loc z) (t : List (H × N)) : late loc g z t = (pull loc g z, t) := by
  unfold late pull; unfold Own Side at h; generalize loc z = y at h ⊢; rcases y with ⟨_ | _ | _ | _, m⟩ <;> simp_all [lateAt]
theorem side_not_own {z : Z} (h : Side loc z) : ¬ Own loc z := by
  unfold Own; unfold Side at h; generalize loc z = y at h ⊢; rcases y with ⟨_ | _ | _ | _, m⟩ <;> simp_all
theorem side_not_base {z : Z} (h : Side loc z) : isBase loc z = false := by
  unfold isBase; unfold Side at h; generalize loc z = y at h ⊢; rcases y with ⟨_ | _ | _ | _, m⟩ <;> simp_all
abbrev layer (ν : (z : Z) → PMF (V z)) (f : Prog Z V (Unit × σ)) (hm : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) :
    Layer Unit R α Unit (Keyed.Call.Reply (N := N) Y (any (H := H))) Bool :=
  ⟨σ, Z, V, ν, fun _ => f.via fun z => routeAt (loc z), fun x s => (hm x s).via fun z => routeAt (loc z),
    fun a s => (l a s).via fun z => routeAt (loc z)⟩
theorem calls_route {p : Prog Z V β} {n : ℕ} (h : Law.Calls (isBase loc) p n) :
    Law.Calls (onBelow (· matches .ask ..)) (p.via fun z => routeAt (loc z)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih =>
    have h1 := h.1; have h2 := fun v => ih v (h.2 v)
    show Law.Calls _ ((routeAt (loc z)).bind _) _
    unfold isBase at h1 h2; generalize loc z = y at h1 h2 ⊢
    rcases y with ⟨_ | _ | _ | _, m⟩ <;> exact ⟨h1, fun v => h2 _⟩
theorem weigh_route {p : Prog Z V β} (h : Law.Plain (fun z => decide (Side loc z) || isBase loc z) p 1) (k : ℕ) :
    Weigh (· matches .ask ..) k (p.via fun z => routeAt (loc z)) (max k 1) := by
  cases p with
  | ret a => trivial
  | draw p k => exact h.elim
  | ask z f =>
    have h1 := h.1
    have h2 : ∀ v, ∃ a, f v = .ret a := fun v => by
      have := h.2.2 v
      cases e : f v with
      | ret a => exact ⟨a, rfl⟩
      | draw p k => rw [e] at this; exact this.elim
      | ask z k => rw [e] at this; exact absurd this.2.1 (by simp)
    choose a ha using h2
    obtain rfl : f = fun v => .ret (a v) := funext ha
    show Weigh _ _ ((routeAt (loc z)).bind _) _
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    unfold isBase Side at h1; generalize loc z = y at h1 ⊢
    rcases y with ⟨_ | _ | _ | _, m⟩
    · exact ⟨le_max_right _ _, fun _ => trivial⟩
    · exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
    all_goals simp at h1
variable [Fintype N] [Nonempty N] (ν : (z : Z) → PMF (V z)) (νY : (x : X) → PMF (Y x))
structure Fair : Prop where
  inj : Injective fun z => (loc z).1
  law : ∀ z, (laws ν (Keyed.Cell.law (N := N) (H := H) νY) (loc z).1).map (loc z).2 = ν z
def earlyHost : (c : KCall N H X) → Unit → Prog (Keyed.Cell N H X) (Keyed.Cell.Ans Y) (Keyed.Call.Reply Y any c × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
omit [Fintype N] [Nonempty N] in
theorem served_early (p : Prog Z V β) :
    fixed g ((p.via fun z => routeAt (loc z)).serve (Hop.under V earlyHost) ()) = (fixed (early loc g) p).map (·, ()) := by
  rw [fixed_served g _ _ (fun z t => (early loc g z, t)) fun z t => by
    unfold early; rcases loc z with ⟨_ | _ | _ | _, m⟩ <;> rfl]
  have : ∀ p : Prog Z V β, Tame (fun _ => True) (fun _ => True) p := fun p => by
    induction p with
    | ret a => trivial
    | draw p k ih => exact ih
    | ask z k ih => exact ⟨trivial, ih⟩
  exact walk_tame (this p) fun _ _ => rfl
omit [Fintype N] [Nonempty N] in
theorem served_late (p : Prog Z V β) (t : List (H × N)) :
    fixed g ((p.via fun z => routeAt (loc z)).serve (Hop.under V tableHost) t) = walk (late loc g) p t :=
  fixed_served g _ _ _ (fun z t => by
    unfold late; rcases loc z with ⟨_ | ⟨n, x⟩ | _ | _, m⟩
    · rfl
    · show fixed g ((second (tableHost (.ask n x) t)).bind _) = _
      simp only [tableHost, lateAt]; cases t.find? fun p => p.2 = n <;> rfl
    · rfl
    · rfl) p t
omit [Fintype N] [Nonempty N] in
theorem pulled (p : Prog Z V β) : fixed g (p.via fun z => (loc z).2 <$> call (loc z).1) = fixed (pull loc g) p :=
  fixed_via g _ _ (fun _ => rfl) p
omit [Fintype N] [Nonempty N] in
theorem comp_layer {τ : Type} (νK : (c : Keyed.Cell N H X) → PMF (c.Ans Y)) (f : Prog Z V (Unit × σ)) (hm : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V Bool) (t₀ : τ) (k : (c : KCall N H X) → τ → Prog _ (Keyed.Cell.Ans Y) (Keyed.Call.Reply Y any c × τ))
    (B : Unit → Prog Q R α) : (Hop.box νK t₀ k fun _ => True).chance ((layer loc ν f hm l).run B) =
    (Game.on (σ := σ × τ) (V := Both V Y) (laws ν νK)
      ((fun r : (Unit × σ) × τ => (r.1.1, r.1.2, r.2)) <$> (f.via fun z => routeAt (loc z)).serve (Hop.under V k) t₀)
      (fun x s => (fun r : (R x × σ) × τ => (r.1.1, r.1.2, r.2)) <$> ((hm x s.1).via fun z => routeAt (loc z)).serve (Hop.under V k) s.2)
      fun a s => Prod.fst <$> ((l a s.1).via fun z => routeAt (loc z)).serve (Hop.under V k) s.2).chance B := by
  rw [Hop.box, comp_on]; congr 2; funext a s; congr 1; funext r; simp [second]; rfl
variable {loc ν νY} {f : Prog Z V (Unit × σ)} {ha hb hm : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
theorem placed (tl : Tools) (fair : Fair loc ν νY) (h : (x : Q) → σ → Prog Z V (R x × σ)) (B : Unit → Prog Q R α) :
    (Game.on ν f h l).chance B = (Game.on (laws ν (Keyed.Cell.law (N := N) (H := H) νY)) (V := Both V Y)
      (f.via fun z => (loc z).2 <$> call (loc z).1) (fun x s => (h x s).via fun z => (loc z).2 <$> call (loc z).1)
      fun a s => (l a s).via fun z => (loc z).2 <$> call (loc z).1).chance B :=
  (on_via _ (fun p => tl.tables.1 _ _ _ _ _ _ _ _ (fun z => (loc z).2) p fair.inj fair.law) f h l B).symm
variable [∀ z, Countable (V z)] [∀ x, Countable (Y x)]
instance countable_both (c : Z ⊕ Keyed.Cell N H X) : Countable (Both V Y c) := by
  rcases c with _ | _ | _ | _ <;> infer_instance
theorem le_early (tl : Tools) (fair : Fair loc ν νY) (Inv : σ → Prop) (hf : Tame (Side loc) (fun y => Inv y.2) f)
    (hl : ∀ a s, Tame (Side loc) (fun _ => True) (l a s))
    (hE : ∀ g x s, Inv s → fixed (pull loc g) (ha x s) = fixed (early loc g) (hm x s) ∧
      ∀ r ∈ (fixed (pull loc g) (ha x s)).support, Inv r.2) (B : Unit → Prog Q R α) :
    (Game.on ν f ha l).chance B ≤ (Keyed.early any νY).chance ((layer loc ν f hm l).run B) := by
  rw [placed tl fair, show Keyed.early (N := N) (H := H) any νY = Hop.box (V := Keyed.Cell.Ans Y) (Keyed.Cell.law νY) ()
    earlyHost (fun _ => True) from by unfold Keyed.early; congr 1; funext c s; cases c <;> rfl, comp_layer]
  have side : ∀ g {β : Type} {P : β → Prop} {p : Prog Z V β}, Tame (Side loc) P p →
      fixed (pull loc g) p = fixed (early loc g) p :=
    fun g _ _ _ h => tame_fixed h fun z hz => (early_pull loc g (side_not_own loc hz)).symm
  refine on_le _ (fun _ s t => s = t.1 ∧ Inv s) (fun g F F' u => ?_) (fun g x s t F F' r u => ?_) (fun g a s t r => ?_) B
  · rw [fixed_map, served_early, pulled, ← side g hf, avg_map, avg_map]
    exact avg_le_avg fun y hy => u _ _ _ ⟨rfl, tame_support hf _ y hy⟩
  · obtain ⟨t, ⟨⟩⟩ := t; obtain ⟨rfl, r⟩ := r
    rw [fixed_map, served_early, pulled, ← (hE g x s r).1, avg_map, avg_map]
    exact avg_le_avg fun y hy => u _ _ _ ⟨rfl, (hE g x s r).2 y hy⟩
  · obtain ⟨t, ⟨⟩⟩ := t; obtain ⟨rfl, r⟩ := r
    rw [fixed_map, served_early, pulled, side g (hl a s), PMF.map_comp]
    exact (congrFun (congrArg _ (PMF.map_id _)) _).ge
theorem tabled_le (tl : Tools) (fair : Fair loc ν νY) (Rel : Table V N H Y → σ → List (H × N) → σ → Prop) (Dead Top : σ → Prop)
    (hf : ∀ g, Tame (Side loc) (fun y => Rel g y.2 [] y.2) f) (hl : ∀ a s, Tame (Side loc) (fun _ => True) (l a s))
    (same : ∀ g s t s', Rel g s t s' → s = s')
    (dead : ∀ g x s t, Dead s → ∀ r ∈ (walk (late loc g) (hm x s) t).support, Dead r.1.2) (dead' : ∀ a s, Dead s → l a s = pure false)
    (top : ∀ g x s, Top s → ∀ r ∈ (fixed g (hb x s)).support, Top r.2) (top' : ∀ a s, Top s → l a s = pure true)
    (hL : ∀ g x s t (F : (R x × σ) × List (H × N) → ℝ≥0∞) (F' : R x × σ → ℝ≥0∞), Rel g s t s →
      (∀ r s' t', Rel g s' t' s' → F ((r, s'), t') ≤ F' (r, s')) → (∀ y, Dead y.1.2 → F y = 0) → (∀ y y', Top y'.2 → F y ≤ F' y') →
      avg (walk (late loc g) (hm x s) t) F ≤ avg (fixed (pull loc g) (hb x s)) F') (B : Unit → Prog Q R α) :
    (tabled νY).chance ((layer loc ν f hm l).run B) ≤ (Game.on ν f hb l).chance B := by
  rw [placed tl fair hb, tabled, comp_layer]
  have side : ∀ g {β : Type} {P : β → Prop} {p : Prog Z V β} t, Tame (Side loc) P p →
      walk (late loc g) p t = (fixed (pull loc g) p).map (·, t) :=
    fun g _ _ _ t h => walk_tame h fun z hz => late_pull loc g (.inl hz) t
  have fin : ∀ g a s t, fixed g (Prod.fst <$> ((l a s).via fun z => routeAt (loc z)).serve (Hop.under V tableHost) t) =
      fixed (pull loc g) (l a s) := fun g a s t => by
    rw [fixed_map, served_late, side g t (hl a s), PMF.map_comp]; exact PMF.map_id _
  refine on_le_val tl _ B fun g => ?_
  rw [fixed_map, served_late, side g _ (hf g), pulled, avg_map, avg_map]
  refine avg_le_avg fun y hy => ?_
  simp only [Function.comp_def]
  refine val_le (fun (s : σ × List (H × N)) s' => Rel g s.1 s.2 s') (fun s => Dead s.1) Top (fun _ _ => PMF.coe_le_one _ _)
    (fun x s d r hr => ?_) (fun a s d => ?_) (fun x s d r hr => ?_) (fun a s d => ?_) (fun a s s' r => ?_)
    (fun x s s' F F' r u u' u'' => ?_) _ _ _ (tame_support (hf g) _ y hy)
  · rw [fixed_map, served_late, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr; exact dead g x _ _ d y hy
  · exact (congrFun (congrArg _ (fin g a s.1 s.2)) _).trans (by rw [dead' a _ d]; simp [fixed_pure])
  · rw [pulled] at hr; exact top _ x s d r hr
  · rw [pulled, top' a s d]; simp [fixed_pure]
  · obtain rfl := same _ _ _ _ r; rw [pulled]; exact (congrFun (congrArg _ (fin g a s.1 s.2)) _).le
  · obtain rfl := same _ _ _ _ r
    rw [fixed_map, served_late, pulled, avg_map]
    exact hL g x s.1 s.2 _ F' r (fun r s' t' h => u r (s', t') s' h) (fun y d => u' _ d) fun y y' d => u'' _ _ d
omit [∀ z, Countable (V z)] in
theorem near (tl : Tools) [Fintype H] [Nonempty σ] (o : Q → Bool) (w M n : ℕ) (hn : w * (M + 2) ≤ n)
    (hf : Tame (Side loc) (fun _ => True) f) (hl : ∀ a s, Tame (Side loc) (fun _ => True) (l a s))
    (prof : ∀ x s, o x → ∃ p, hm x s = (·, s) <$> p ∧ Law.Plain (fun z => decide (Side loc z) || isBase loc z) p 1)
    (mine : ∀ x s, ¬ o x → Law.Calls (isBase loc) (hm x s) w) (B : Unit → Prog Q R α) (v : Gains) (hv : v.Bounds o B)
    (hB : Sends o B M) : let μ : ℝ := Fintype.card H / Fintype.card N
    Near ((Keyed.early any νY).chance ((layer loc ν f hm l).run B)) ((tabled νY).chance ((layer loc ν f hm l).run B))
      (v.hideX 1 n μ) (v.hideE 1 n μ + Fintype.card H ^ 2 / (2 * Fintype.card N)) := by
  intro μ
  have side : ∀ {β : Type} {p : Prog Z V β}, Tame (Side loc) (fun _ => True) p → Law.Calls (isBase loc) p w :=
    fun h => tame_calls (tame_mono h (fun z hz => side_not_base loc hz) fun _ h => h) w
  have P : (layer loc ν f hm l).Profile o (· matches .ask ..) (max · 1) := fun x s hx => by
    obtain ⟨p, e, hp⟩ := prof x s hx
    exact ⟨_, by show (hm x s).via _ = _; rw [e, Hop.via_map], weigh_route loc hp⟩
  have O := tl.owns _ _ _ _ _ _ _ _ (layer loc ν f hm l) o (onBelow (· matches .ask ..)) B M hB
  have S : (layer loc ν f hm l).Steps o (onBelow (· matches .ask ..)) (fun _ => True) w :=
    ⟨fun _ => spends_of (calls_route loc (side hf)) (leaves_true _), fun x s hx _ => spends_of (calls_route loc (mine x s hx)) (leaves_true _),
      fun a s _ => calls_route loc (side (hl a s))⟩
  have b := (tl.passes _ _ _ _ _ _ _ _ _ o _ _ P).1 ‹_› B v n (O.2.2 _ _ hn (O.1 _ _ S)) hv
  have k := tl.keyed N H X Y any νY (Fintype.card H) ((layer loc ν f hm l).run B) (v.under (max · 1) n)
    (fun x => Finset.card_le_univ _) (by convert b using 2 with c; cases c <;> rfl)
  simp only [Gains.under, max_self, zero_add, one_mul] at k
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith [late_le νY ((layer loc ν f hm l).run B)]) le_rfl k
end Rime.Estimates.Repair.Still.Keygen.Shown
