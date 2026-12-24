import Rime.Estimates.Repair.Proof.KeyGeneration.LateHop
import Rime.Estimates.Repair.Proof.KeyGeneration.LateManyGen
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shown.M
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {I Z N P H X α β σ τ Q : Type} {V : Z → Type} {Y : X → Type} {R : Q → Type} (places : X → List P) (pos : H → P)

abbrev Both (V : Z → Type) (Y : X → Type) : Z ⊕ Many.Cell N H X → Type := Two V (Many.Cell.Ans Y)
abbrev Spot (V : Z → Type) (N H : Type) (Y : X → Type) (z : Z) := (c : Z ⊕ Many.Cell N H X) × (Both V Y c → V z)
abbrev Evals (x : X) (ns : List (N ⊕ H)) : Prop := Many.Fits places pos x ns ∧ ns.any Sum.isRight = true
variable (loc : (z : Z) → Spot V N H Y z)
def routeAt {z : Z} : Spot V N H Y z → Prog (Many.Call N places pos ⊕ Z) (Two (Many.Call.Reply Y places pos) V) (V z)
  | ⟨.inl z', m⟩ => .ask (.inr z') fun v => .ret (m v)
  | ⟨.inr (.point x ns), m⟩ => if h : Evals places pos x ns then .ask (.inl (.eval x ns h.1)) fun v => .ret (m v)
      else .ask (.inl (.ask x (ns.filterMap Sum.getLeft?))) fun v => .ret (m v)
  | ⟨.inr (.name h), m⟩ => .ask (.inl (.reveal h)) fun v => .ret (m v)
abbrev Table (V : Z → Type) (N H : Type) (Y : X → Type) := (c : Z ⊕ Many.Cell N H X) → Both V Y c
variable (g : Table V N H Y)
def pull (z : Z) : V z := (loc z).2 (g (loc z).1)
def names (ns : List (N ⊕ H)) : List N := ns.map (Sum.elim id fun h => g (.inr (.name h)))
def earlyAt {z : Z} : Spot V N H Y z → V z
  | ⟨.inr (.point x ns), m⟩ => if Evals places pos x ns then m (g (.inr (.point x ((names g ns).map .inl))))
      else m (g (.inr (.point x ((ns.filterMap Sum.getLeft?).map .inl))))
  | ⟨c, m⟩ => m (g c)
def lateAt {z : Z} (t : List (H × N)) : Spot V N H Y z → V z × List (H × N)
  | ⟨.inr (.point x ns), m⟩ => if Evals places pos x ns then (m (g (.inr (.point x ns))), t)
      else (m (g (.inr (.point x (Many.marked places pos t x (ns.filterMap Sum.getLeft?))))), t)
  | ⟨.inr (.name h), m⟩ => (m (g (.inr (.name h))), if h ∈ t.map (·.1) then t else t ++ [(h, g (.inr (.name h)))])
  | ⟨c, m⟩ => (m (g c), t)
def early (z : Z) : V z := earlyAt places pos g (loc z)
def late (z : Z) (t : List (H × N)) : V z × List (H × N) := lateAt places pos g t (loc z)
def Side (z : Z) : Prop := (loc z).1 matches .inl _
def Eval (z : Z) : Prop := ∃ x ns, (loc z).1 = .inr (.point x ns) ∧ Evals places pos x ns
def Bare (z : Z) : Prop := ∃ x ns, (loc z).1 = .inr (.point x ns) ∧ ns.all Sum.isLeft = true
def Named (z : Z) : Prop := (loc z).1 matches .inr (.name _)
def isBase (z : Z) : Bool := match (loc z).1 with | .inr (.point x ns) => !decide (Evals places pos x ns) | _ => false
theorem filterMap_bare {ns : List (N ⊕ H)} (h : ns.all Sum.isLeft = true) : (ns.filterMap Sum.getLeft?).map .inl = ns := by
  induction ns with
  | nil => rfl
  | cons a ns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases a with a | a
    · simp [ih h.2]
    · simp at h
theorem bare_not {x : X} {ns : List (N ⊕ H)} (h : ns.all Sum.isLeft = true) : ¬ Evals places pos x ns := fun e => by
  obtain ⟨a, ha, hr⟩ := List.any_eq_true.1 e.2
  have := List.all_eq_true.1 h a ha
  rcases a with a | a <;> simp_all
theorem early_pull {z : Z} (h : Side loc z ∨ Bare loc z ∨ Named loc z) : early places pos loc g z = pull loc g z := by
  unfold early pull; unfold Side Bare Named at h; generalize loc z = y at h ⊢
  rcases y with ⟨_ | ⟨x, ns⟩ | _, m⟩
  · rfl
  · obtain h | ⟨x', ns', e, hb⟩ | h := h
    · simp at h
    · obtain ⟨rfl, rfl⟩ : x = x' ∧ ns = ns' := by simpa using e
      simp only [earlyAt, if_neg (bare_not places pos hb)]; rw [filterMap_bare hb]
    · simp at h
  · rfl
theorem late_pull {z : Z} (h : Side loc z ∨ Eval places pos loc z) (t : List (H × N)) : late places pos loc g z t = (pull loc g z, t) := by
  unfold late pull; unfold Side Eval at h; generalize loc z = y at h ⊢
  rcases y with ⟨_ | ⟨x, ns⟩ | _, m⟩
  · rfl
  · obtain h | ⟨x', ns', e, he⟩ := h
    · simp at h
    · obtain ⟨rfl, rfl⟩ : x = x' ∧ ns = ns' := by simpa using e
      simp only [lateAt, if_pos he]
  · obtain h | ⟨x', ns', e, he⟩ := h
    · simp at h
    · simp at e
theorem side_not_base {z : Z} (h : Side loc z) : isBase places pos loc z = false := by
  unfold isBase; unfold Side at h; generalize loc z = y at h ⊢; rcases y with ⟨_ | _ | _, m⟩ <;> simp_all
abbrev layer (ν : (z : Z) → PMF (V z)) (f : Prog Z V (Unit × σ)) (hm : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) :
    Layer Unit R α Unit (Many.Call.Reply (N := N) Y places pos) Bool :=
  ⟨σ, Z, V, ν, fun _ => f.via fun z => routeAt places pos (loc z), fun x s => (hm x s).via fun z => routeAt places pos (loc z),
    fun a s => (l a s).via fun z => routeAt places pos (loc z)⟩
theorem calls_route {p : Prog Z V β} {n : ℕ} (h : Law.Calls (isBase places pos loc) p n) :
    Law.Calls (onBelow (· matches .ask ..)) (p.via fun z => routeAt places pos (loc z)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih =>
    have h1 := h.1; have h2 := fun v => ih v (h.2 v)
    show Law.Calls _ ((routeAt places pos (loc z)).bind _) _
    unfold isBase at h1 h2; generalize loc z = y at h1 h2 ⊢
    rcases y with ⟨_ | ⟨x, ns⟩ | _, m⟩
    · exact ⟨h1, fun v => h2 _⟩
    · by_cases he : Evals places pos x ns
      · have e : (!decide (Evals places pos x ns)) = false := by simp [he]
        simp only [e] at h1 h2
        simp only [routeAt, dif_pos he]; exact ⟨h1, fun v => h2 _⟩
      · have e : (!decide (Evals places pos x ns)) = true := by simp [he]
        simp only [e] at h1 h2
        simp only [routeAt, dif_neg he]; exact ⟨h1, fun v => h2 _⟩
    · exact ⟨h1, fun v => h2 _⟩
theorem weigh_route {p : Prog Z V β} (h : Law.Plain (fun z => decide (Side loc z) || isBase places pos loc z) p 1) (k : ℕ) :
    Weigh (· matches .ask ..) k (p.via fun z => routeAt places pos (loc z)) (max k 1) := by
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
    show Weigh _ _ ((routeAt places pos (loc z)).bind _) _
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    unfold isBase Side at h1; generalize loc z = y at h1 ⊢
    rcases y with ⟨_ | ⟨x, ns⟩ | _, m⟩
    · exact ⟨le_max_right _ _, fun _ => trivial⟩
    · by_cases he : Evals places pos x ns
      · simp [he] at h1
      · simp only [routeAt, dif_neg he]; exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
    · simp at h1
variable [Fintype N] [Nonempty N] (ν : (z : Z) → PMF (V z)) (νY : (x : X) → PMF (Y x))
structure Fair : Prop where
  inj : Injective fun z => (loc z).1
  law : ∀ z, (laws ν (Many.Cell.law (N := N) (H := H) νY) (loc z).1).map (loc z).2 = ν z
def earlyHost : (c : Many.Call N places pos) → Unit → Prog (Many.Cell N H X) (Many.Cell.Ans Y) (Many.Call.Reply Y places pos c × Unit)
  | .ask x ns, s => .ask (.point x (ns.map .inl)) fun y => .ret (y, s)
  | .eval x ns _, s => (ns.mapM (Sum.elim pure fun h => call (Many.Cell.name h)) : Prog _ (Many.Cell.Ans Y) (List N)) >>= fun l =>
      .ask (.point x (l.map .inl)) fun y => .ret (y, s)
  | .reveal h, s => .ask (.name h) fun n => .ret (n, s)
omit [Fintype N] [Nonempty N] in
theorem fixed_names (ns : List (N ⊕ H)) : fixed (fun c => g (.inr c))
    (ns.mapM (Sum.elim pure fun h => call (Many.Cell.name h)) : Prog (Many.Cell N H X) (Many.Cell.Ans Y) (List N)) =
    PMF.pure (names g ns) := by
  induction ns with
  | nil => rfl
  | cons a ns ih =>
    rw [List.mapM_cons, fixed_bind]
    rcases a with a | a
    · show (PMF.pure a).bind _ = _
      rw [PMF.pure_bind, fixed_bind, ih, PMF.pure_bind]; rfl
    · show (PMF.pure (g (.inr (.name a)))).bind _ = _
      rw [PMF.pure_bind, fixed_bind, ih, PMF.pure_bind]; rfl
omit [Fintype N] [Nonempty N] in
theorem served_early (p : Prog Z V β) :
    fixed g ((p.via fun z => routeAt places pos (loc z)).serve (Hop.under V (earlyHost places pos)) ()) =
      (fixed (early places pos loc g) p).map (·, ()) := by
  rw [fixed_served g _ _ (fun z t => (early places pos loc g z, t)) fun z t => by
    unfold early; rcases loc z with ⟨_ | ⟨x, ns⟩ | _, m⟩
    · rfl
    · by_cases he : Evals places pos x ns
      · simp only [routeAt, earlyAt, dif_pos he, if_pos he]
        have e1 : fixed g (second (Z₀ := Z) (V₀ := V) (earlyHost places pos (.eval x ns he.1) t)) =
            PMF.pure (g (.inr (.point x ((names g ns).map .inl))), t) := by
          show fixed g ((earlyHost places pos (.eval x ns he.1) t).via fun c => call (Sum.inr c)) = _
          rw [fixed_via g _ (fun c => g (.inr c)) (fun _ => rfl)]
          simp only [earlyHost]
          rw [fixed_bind, fixed_names, PMF.pure_bind]; rfl
        show fixed g (second (earlyHost places pos (.eval x ns he.1) t) >>= fun r => _) = _
        rw [fixed_bind, e1, PMF.pure_bind]; rfl
      · simp only [routeAt, earlyAt, dif_neg he, if_neg he]; rfl
    · rfl]
  have : ∀ p : Prog Z V β, Tame (fun _ => True) (fun _ => True) p := fun p => by
    induction p with
    | ret a => trivial
    | draw p k ih => exact ih
    | ask z k ih => exact ⟨trivial, ih⟩
  exact walk_tame (this p) fun _ _ => rfl
omit [Fintype N] [Nonempty N] in
theorem served_late (p : Prog Z V β) (t : List (H × N)) :
    fixed g ((p.via fun z => routeAt places pos (loc z)).serve (Hop.under V (tableHost places pos)) t) =
      walk (late places pos loc g) p t :=
  fixed_served g _ _ _ (fun z t => by
    unfold late; rcases loc z with ⟨_ | ⟨x, ns⟩ | _, m⟩
    · rfl
    · by_cases he : Evals places pos x ns
      · simp only [routeAt, lateAt, dif_pos he, if_pos he]; rfl
      · simp only [routeAt, lateAt, dif_neg he, if_neg he]; rfl
    · rfl) p t
omit [Fintype N] [Nonempty N] in
theorem pulled (p : Prog Z V β) : fixed g (p.via fun z => (loc z).2 <$> call (loc z).1) = fixed (pull loc g) p :=
  fixed_via g _ _ (fun _ => rfl) p
omit [Fintype N] [Nonempty N] in
theorem comp_layer {τ : Type} (νK : (c : Many.Cell N H X) → PMF (c.Ans Y)) (f : Prog Z V (Unit × σ)) (hm : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V Bool) (t₀ : τ) (k : (c : Many.Call N places pos) → τ → Prog _ (Many.Cell.Ans Y) (Many.Call.Reply Y places pos c × τ))
    (B : Unit → Prog Q R α) : (Hop.box νK t₀ k fun _ => True).chance ((layer places pos loc ν f hm l).run B) =
    (Game.on (σ := σ × τ) (V := Both V Y) (laws ν νK)
      ((fun r : (Unit × σ) × τ => (r.1.1, r.1.2, r.2)) <$> (f.via fun z => routeAt places pos (loc z)).serve (Hop.under V k) t₀)
      (fun x s => (fun r : (R x × σ) × τ => (r.1.1, r.1.2, r.2)) <$> ((hm x s.1).via fun z => routeAt places pos (loc z)).serve (Hop.under V k) s.2)
      fun a s => Prod.fst <$> ((l a s.1).via fun z => routeAt places pos (loc z)).serve (Hop.under V k) s.2).chance B := by
  rw [Hop.box, comp_on]; congr 2; funext a s; congr 1; funext r; simp [second]; rfl
variable {loc ν νY} {f : Prog Z V (Unit × σ)} {ha hb hm : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
theorem placed (tl : Tools) (fair : Fair loc ν νY) (h : (x : Q) → σ → Prog Z V (R x × σ)) (B : Unit → Prog Q R α) :
    (Game.on ν f h l).chance B = (Game.on (laws ν (Many.Cell.law (N := N) (H := H) νY)) (V := Both V Y)
      (f.via fun z => (loc z).2 <$> call (loc z).1) (fun x s => (h x s).via fun z => (loc z).2 <$> call (loc z).1)
      fun a s => (l a s).via fun z => (loc z).2 <$> call (loc z).1).chance B :=
  (on_via _ (fun p => tl.tables.1 _ _ _ _ _ _ _ _ (fun z => (loc z).2) p fair.inj fair.law) f h l B).symm
variable [∀ z, Countable (V z)] [∀ x, Countable (Y x)]
instance countable_both (c : Z ⊕ Many.Cell N H X) : Countable (Both V Y c) := by
  rcases c with _ | _ | _ <;> infer_instance
theorem le_early (tl : Tools) (fair : Fair loc ν νY) (Inv : σ → Prop) (hf : Tame (Side loc) (fun y => Inv y.2) f)
    (hl : ∀ a s, Tame (Side loc) (fun _ => True) (l a s))
    (hE : ∀ g x s, Inv s → fixed (pull loc g) (ha x s) = fixed (early places pos loc g) (hm x s) ∧
      ∀ r ∈ (fixed (pull loc g) (ha x s)).support, Inv r.2) (B : Unit → Prog Q R α) :
    (Game.on ν f ha l).chance B ≤ (Many.early places pos νY).chance ((layer places pos loc ν f hm l).run B) := by
  rw [placed tl fair, show Many.early (N := N) places pos νY = Hop.box (V := Many.Cell.Ans Y) (Many.Cell.law νY) ()
    (earlyHost places pos) (fun _ => True) from by unfold Many.early; congr 1; try (funext c s; cases c <;> rfl), comp_layer]
  have side : ∀ g {β : Type} {P : β → Prop} {p : Prog Z V β}, Tame (Side loc) P p →
      fixed (pull loc g) p = fixed (early places pos loc g) p :=
    fun g _ _ _ h => tame_fixed h fun z hz => (early_pull places pos loc g (.inl hz)).symm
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
    (dead : ∀ g x s t, Dead s → ∀ r ∈ (walk (late places pos loc g) (hm x s) t).support, Dead r.1.2) (dead' : ∀ a s, Dead s → l a s = pure false)
    (top : ∀ g x s, Top s → ∀ r ∈ (fixed g (hb x s)).support, Top r.2) (top' : ∀ a s, Top s → l a s = pure true)
    (hL : ∀ g x s t (F : (R x × σ) × List (H × N) → ℝ≥0∞) (F' : R x × σ → ℝ≥0∞), Rel g s t s →
      (∀ r s' t', Rel g s' t' s' → F ((r, s'), t') ≤ F' (r, s')) → (∀ y, Dead y.1.2 → F y = 0) → (∀ y y', Top y'.2 → F y ≤ F' y') →
      avg (walk (late places pos loc g) (hm x s) t) F ≤ avg (fixed (pull loc g) (hb x s)) F') (B : Unit → Prog Q R α) :
    (tabled places pos νY).chance ((layer places pos loc ν f hm l).run B) ≤ (Game.on ν f hb l).chance B := by
  rw [placed tl fair hb, tabled, comp_layer]
  have side : ∀ g {β : Type} {P : β → Prop} {p : Prog Z V β} t, Tame (Side loc) P p →
      walk (late places pos loc g) p t = (fixed (pull loc g) p).map (·, t) :=
    fun g _ _ _ t h => walk_tame h fun z hz => late_pull places pos loc g (.inl hz) t
  have fin : ∀ g a s t, fixed g (Prod.fst <$> ((l a s).via fun z => routeAt places pos (loc z)).serve (Hop.under V (tableHost places pos)) t) =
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
theorem near (tl : Tools) (pl : Places) [Fintype H] [Nonempty σ] (o : Q → Bool) (w M n b : ℕ) (hn : w * (M + 2) ≤ n)
    (hb : ∀ x, ((places x).map fun p => (Finset.univ.filter (pos · = p)).card).sum ≤ b)
    (hf : Tame (Side loc) (fun _ => True) f) (hl : ∀ a s, Tame (Side loc) (fun _ => True) (l a s))
    (prof : ∀ x s, o x → ∃ p, hm x s = (·, s) <$> p ∧ Law.Plain (fun z => decide (Side loc z) || isBase places pos loc z) p 1)
    (mine : ∀ x s, ¬ o x → Law.Calls (isBase places pos loc) (hm x s) w) (B : Unit → Prog Q R α) (v : Gains) (hv : v.Bounds o B)
    (hB : Sends o B M) : let μ : ℝ := b / Fintype.card N
    Near ((Many.early places pos νY).chance ((layer places pos loc ν f hm l).run B)) ((tabled places pos νY).chance ((layer places pos loc ν f hm l).run B))
      (v.hideX 1 n μ) (v.hideE 1 n μ + Fintype.card H ^ 2 / (2 * Fintype.card N)) := by
  intro μ
  have side : ∀ {β : Type} {p : Prog Z V β}, Tame (Side loc) (fun _ => True) p → Law.Calls (isBase places pos loc) p w :=
    fun h => tame_calls (tame_mono h (fun z hz => side_not_base places pos loc hz) fun _ h => h) w
  have Pf : (layer places pos loc ν f hm l).Profile o (· matches .ask ..) (max · 1) := fun x s hx => by
    obtain ⟨p, e, hp⟩ := prof x s hx
    exact ⟨_, by show (hm x s).via _ = _; rw [e, Hop.via_map], weigh_route places pos loc hp⟩
  have O := tl.owns _ _ _ _ _ _ _ _ (layer places pos loc ν f hm l) o (onBelow (· matches .ask ..)) B M hB
  have S : (layer places pos loc ν f hm l).Steps o (onBelow (· matches .ask ..)) (fun _ => True) w :=
    ⟨fun _ => spends_of (calls_route places pos loc (side hf)) (leaves_true _),
      fun x s hx _ => spends_of (calls_route places pos loc (mine x s hx)) (leaves_true _),
      fun a s _ => calls_route places pos loc (side (hl a s))⟩
  have b' := (tl.passes _ _ _ _ _ _ _ _ _ o _ _ Pf).1 ‹_› B v n (O.2.2 _ _ hn (O.1 _ _ S)) hv
  have k := pl N P H X Y places pos νY b ((layer places pos loc ν f hm l).run B) (v.under (max · 1) n) hb
    (by first | exact b' | (convert b' using 2 with c; cases c <;> rfl) | convert b' using 2)
  simp only [Gains.under, max_self, zero_add, one_mul] at k
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith [late_le places pos νY ((layer places pos loc ν f hm l).run B)]) le_rfl k
end Rime.Estimates.Repair.Still.Keygen.Shown.M
