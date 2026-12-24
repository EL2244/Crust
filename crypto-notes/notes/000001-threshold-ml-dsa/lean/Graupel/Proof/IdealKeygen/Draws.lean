import Graupel.Proof.Tamper.Phases
import Graupel.Proof.Tamper.SignTools
open Common.Hop
/-! # Games on oracles whose change draws a value

These are the tools of Tamper.SignTools and Tamper.Phases for a change d that draws b from μ d s and sets the state to
put d b s. -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Function Common
open Common (Game Layer Nothing)
open Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Sign.Labels (Tied Both on_tied fixed_second fixed_sample)
open Graupel.Proof.Sign.Boxed (down bare_on on_drop)
open Graupel.Proof.Hops.Keygen (leaves_fmap)
open Graupel.Tamper (Named late passing lastL lastL_via fixed_lost play_abs mm mb bm Only run_passing run_late host_live host_refused any)
open Graupel.Tamper.Phase (phases via_phases serve_live)
open scoped ENNReal
variable {I Q α I' Q' α' D D' Z Z' σ τ β β' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Draws that are written in another way -/
theorem alike_run (L : Layer I R α I' R' α') {A A' : I → Prog Q R α} (h : ∀ i, Alike (A i) (A' i)) (i) :
    Alike (L.run A i) (L.run A' i) :=
  ((Alike.bind_right _ fun y : I × L.σ => ((h y.1).serve_left ..).bind_left _).serve_left ..).fmap _
theorem chance_alike (Γ : Game I R α) {A A' : I → Prog Q R α} (h : ∀ i, Alike (A i) (A' i)) : Γ.chance A = Γ.chance A' :=
  congrArg (fun p : PMF Bool => (p true).toReal) ((alike_run Γ h ()).fixed_eq _)
/-- The layer L, whose change draws a value and always passes. -/
abbrev sampled (L : Layer I R α I' R' α') (o : Q → Bool) (no : (x : Q) → R x) (lost : α') (μ : D → L.σ → PMF β)
    (put : D → β → L.σ → L.σ) := late L o no lost fun d s => (fun b => (true, put d b s)) <$> sample (μ d s)
theorem alike_late (L : Layer I R α I' R' α') (o no lost) (μ : D → L.σ → PMF β) (φ : D → L.σ → β → β') (put : β' → L.σ → L.σ) (A i) :
    Alike ((late L o no lost fun d s => (fun b => (true, put b s)) <$> sample ((μ d s).map (φ d s))).run A i)
      ((sampled L o no lost μ fun d b s => put (φ d s b) s).run A i) := by
  refine ((Alike.bind_right _ fun y => (Alike.serve_host _ (fun x s => ?_) _).bind_left _).serve_left ..).fmap _
  rcases x with x | d
  · exact .refl _
  · obtain ⟨_ | b, s⟩ := s
    exacts [(Alike.map (μ d s) (φ d s) (k' := fun b => .ret ((), some true, put b s)) fun _ _ => .ret _).symm, .refl _]
theorem chance_map (Γ : Game I R α) (o no) (μ : D → Γ.σ → PMF β) (φ : D → Γ.σ → β → β') (put : β' → Γ.σ → Γ.σ) (A) :
    Game.chance (late Γ o no false fun d s => (fun b => (true, put b s)) <$> sample ((μ d s).map (φ d s))) A =
      Game.chance (sampled Γ o no false μ fun d b s => put (φ d s b) s) A :=
  congrArg (fun p : PMF Bool => (p true).toReal) ((alike_late Γ o no false μ φ put A ()).fixed_eq _)

/-! ## The game on oracles -/
def hostD (h : (x : Q) → σ → Prog Z V (R x × σ)) (o : Q → Bool) (no : (x : Q) → R x) (μ : D → σ → PMF β) (put : D → β → σ → σ) :
    (x : Q ⊕ D) → Option Bool × σ → Prog Z V (Named R D x × Option Bool × σ)
  | .inl x, s => if s.1.isSome ∨ o x then (fun r => (r.1, s.1, r.2)) <$> h x s.2 else pure (no x, s)
  | .inr d, s => if s.1.isSome then pure ((), s) else (fun b => ((), some true, put d b s.2)) <$> sample (μ d s.2)
def drawOn (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool)
    (o : Q → Bool) (no : (x : Q) → R x) (μ : D → σ → PMF β) (put : D → β → σ → σ) : Game I (Named R D) α :=
  .on ν ((fun y => (y.1, none, y.2)) <$> f) (hostD h o no μ put) (lastL l)
variable {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
  {l : α → σ → Prog Z V Bool} {o : Q → Bool} {no : (x : Q) → R x} {μ : D → σ → PMF β} {put : D → β → σ → σ}
  {A : I → Prog (Q ⊕ D) (Named R D) α}
theorem hostD_via (r : (z : Z) → Prog Z' V' (V z)) (x s) :
    (hostD h o no μ put x s).via r = hostD (fun x s => (h x s).via r) o no μ put x s := by
  rcases x with x | d <;> simp only [hostD] <;> split_ifs <;> first | rfl | exact Common.via_map ..
theorem host_late (L : Layer I R α I' R' α') (lost) (μ : D → L.σ → PMF β) (put) :
    (sampled L o no lost μ put).host = hostD L.host o no μ put := by
  funext x s; cases x <;> rfl
theorem drawOn_via (r : (z : Z) → Prog Z' V' (V z))
    (keep : ∀ p : Prog Z V Bool, lazy ν' (p.via r) (fun _ => none) = lazy ν p fun _ => none) :
    (drawOn ν' (f.via r) (fun x s => (h x s).via r) (fun a s => (l a s).via r) o no μ put).chance A =
      (drawOn ν f h l o no μ put).chance A := by
  rw [drawOn, drawOn, ← on_via r keep, Common.via_map]
  simp only [hostD_via, lastL_via]
theorem chance_late (Γ : Game I R α) (μ : D → Γ.σ → PMF β) (put) : Game.chance (sampled Γ o no false μ put) A =
    (drawOn Γ.ν (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) (fun a s => raise (Γ.last a s)) o no μ put).chance A := by
  rw [drawOn, chance_eq, chance_on, Game.play, host_late]
  congr 4
  · exact raise_map ..
  · funext x s; exact hostD_via ..
  · funext a s; exact lastL_via (l := Γ.last) ..
theorem late_on : Game.chance (sampled (Game.on ν f h l) o no false μ put) A = (drawOn ν f h l o no μ put).chance A := by
  refine (chance_late (Game.on ν f h l) μ put).trans ?_
  simp only [Game.on, raise_lower]

/-! ## A layer over a game -/
section
variable (L : Layer I R α I' R' α') {f₁ : Prog Z V (I' × τ)} {h₁ : (x : Q') → τ → Prog Z V (R' x × τ)} {l₁ : α' → τ → Prog Z V Bool}
/-- The layer over the game, as one game that takes the change. -/
abbrev joint (ν : (z : Z) → PMF (V z)) (f₁ : Prog Z V (I' × τ)) (h₁ : (x : Q') → τ → Prog Z V (R' x × τ))
    (l₁ : α' → τ → Prog Z V Bool) (o : Q → Bool) (no : (x : Q) → R x) (μ : D → L.σ × τ → PMF β)
    (put : D → β → L.σ × τ → L.σ × τ) : Game I (Named R D) α :=
  drawOn (laws L.ν ν) (second f₁ >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first y.1).serve (under L.V h₁) y.2)
    (Law.nest L.host (under L.V h₁)) (fun a s => (L.last a s.1).serve (under L.V h₁) s.2 >>= fun r => second (l₁ r.1 r.2)) o no μ put
theorem late_comp (μ : D → L.σ × τ → PMF β) (put) :
    Game.chance (sampled (L.comp (Game.on ν f₁ h₁ l₁)) o no false μ put) A = (joint L ν f₁ h₁ l₁ o no μ put).chance A := by
  have e : (fun y t => raise ((Game.on ν f₁ h₁ l₁).inner L.V y t)) = under L.V h₁ := by
    funext y t; rcases y with x | z
    · exact raise_right _
    · rfl
  have e' {γ : Type} (p : Prog (Q' ⊕ L.Z) (Two R' L.V) γ) (t : τ) :
      raise (p.serve ((Game.on ν f₁ h₁ l₁).inner L.V) t) = p.serve (under L.V h₁) t :=
    (raise_serve ..).trans (congrArg (p.serve · t) e)
  refine (chance_late (L.comp (Game.on ν f₁ h₁ l₁)) μ put).trans ?_
  congr 2
  · exact (raise_bind ..).trans (congrArg₂ _ (raise_right f₁) (funext fun y => (raise_map ..).trans (congrArg _ (e' ..))))
  · funext x s; exact (raise_map ..).trans (congrArg _ (e' ..))
  · funext a s; exact (raise_bind ..).trans (congrArg₂ _ (e' ..) (funext fun r => raise_right _))
/-- The layer passes the change on, and the game draws. -/
theorem pass_late {o' : Q' → Bool} {no' lost c} (pr : L.Profile o o' c) (first : ∀ i, Only o' (L.first i))
    (μ : D → τ → PMF β) (put : D → β → τ → τ) :
    Game.chance (sampled (Game.on ν f₁ h₁ l₁) o' no' false μ put) ((passing L o no lost id fun _ s => pure s).run A) =
      (joint L ν f₁ h₁ l₁ o no (fun d s => μ d s.2) fun d b s => (s.1, put d b s.2)).chance A :=
  (congrArg (fun p : Unit → Closed Bool => odds (p ())) (run_passing L (Game.on ν f₁ h₁ l₁) o o' no no' lost false pr first id
    (fun _ s => pure s) (fun d s => (fun b => (true, put d b s)) <$> sample (μ d s)) A)).trans
      (late_comp L (fun d s => μ d s.2) fun d b s => (s.1, put d b s.2))
end
/-- The game is a box that returns its caller's verdict. -/
theorem box_late (L : Layer I R α I' R' Bool) {f₁ : Prog Z V (I' × τ)} {h₁ : (x : Q') → τ → Prog Z V (R' x × τ)}
    (μ : D → L.σ → PMF β) (put) : (Game.on ν f₁ h₁ fun b _ => pure b).chance ((sampled L o no false μ put).run A) =
      (joint L ν f₁ h₁ (fun b _ => pure b) o no (fun d s => μ d s.1) fun d b s => (put d b s.1, s.2)).chance A :=
  (congrArg (fun p : Unit → Closed Bool => odds (p ())) (run_late L (Game.on ν f₁ h₁ fun b _ => pure b) o no false false
    (fun b _ => b) (fun _ _ => rfl) (fun _ => rfl) (fun d s => (fun b => (true, put d b s)) <$> sample (μ d s)) A)).trans
      (late_comp L (fun d s => μ d s.1) fun d b s => (put d b s.1, s.2))
/-- The same for a layer with no oracle of its own. -/
theorem bare_late (e : (z : Empty) → PMF (Nothing z)) (first : I' → Prog (Q' ⊕ Empty) (Two R' Nothing) (I × σ))
    (host : (x : Q) → σ → Prog (Q' ⊕ Empty) (Two R' Nothing) (R x × σ)) (last : α → σ → Prog (Q' ⊕ Empty) (Two R' Nothing) Bool)
    (f₁ : Prog Z V (I' × τ)) (h₁ : (x : Q') → τ → Prog Z V (R' x × τ)) : (Game.on ν f₁ h₁ fun b _ => pure b).chance
      ((sampled ⟨σ, Empty, Nothing, e, first, host, last⟩ o no false μ put).run A) =
    (drawOn ν (f₁ >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (first y.1).serve (down h₁) y.2)
      (fun x s => (fun r => (r.1.1, r.1.2, r.2)) <$> (host x s.1).serve (down h₁) s.2)
      (fun a s => (last a s.1).serve (down h₁) s.2 >>= fun r => pure r.1) o no (fun d s => μ d s.1)
      fun d b s => (put d b s.1, s.2)).chance A := by
  have same : sampled ⟨σ, Empty, Nothing, e, first, host, last⟩ o no false μ put = ⟨Option Bool × σ, Empty,
      Nothing, e, fun i => (fun y => (y.1, none, y.2)) <$> first i, hostD host o no μ put, lastL last⟩ :=
    congrArg (Layer.mk _ _ _ _ _ · _) (host_late ⟨σ, Empty, Nothing, e, first, host, last⟩ false μ put)
  rw [same, bare_on]
  rw [drawOn, chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p _ true).toReal) (play_abs (fun s : Option Bool × σ × τ => ((s.1, s.2.1), s.2.2))
    ?_ (fun x s => ?_) (fun a s => ?_) A)
  · refine Eq.trans (bind_congr fun y => ?_) ((mm ..).trans (mb ..)).symm
    refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ?_)); exact mm ..
  · obtain ⟨b, s, t⟩ := s
    rcases x with x | d
    · simp only [hostD]
      split_ifs
      · refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ((mm ..).trans ?_))); exact mm ..
      · rfl
    · cases b <;> rfl
  · obtain ⟨_ | b, s, t⟩ := s
    · rfl
    · refine (congrArg (· >>= _) (Common.serve_map ..)).trans ((bm ..).trans (Eq.symm ?_)); exact mb ..

/-! ## Simulations that the change keeps -/
theorem late_tied [∀ z, Countable (V' z)] (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (inj : Injective e)
    (law : ∀ z, (ν' (e z)).map (m z) = ν z) {f' : Prog Z' V' (I × τ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)}
    {l' : α → τ → Prog Z' V' Bool} {μ' : D → τ → PMF β} {put' : D → β → τ → τ} (Rel : σ → τ → Prop)
    (first : ∀ g, Tied (Both Rel) (fixed (fun z => m z (g (e z))) f) (fixed g f'))
    (step : ∀ g x s t, Rel s t → Tied (Both Rel) (fixed (fun z => m z (g (e z))) (h x s)) (fixed g (h' x t)))
    (last : ∀ g a s t, Rel s t → fixed (fun z => m z (g (e z))) (l a s) = fixed g (l' a t))
    (moved : ∀ d s t, Rel s t → μ d s = μ' d t ∧ ∀ b, Rel (put d b s) (put' d b t)) :
    (drawOn ν f h l o no μ put).chance A = (drawOn ν' f' h' l' o no μ' put').chance A := by
  refine on_tied Moment.tables e m inj law (fun s t => s.1 = t.1 ∧ Rel s.2 t.2) (fun g => ?_) ?_ ?_ A
  · rw [fixed_map, fixed_map]; exact (first g).map fun _ _ u => ⟨u.1, rfl, u.2⟩
  · rintro g x ⟨b, s⟩ ⟨_, t⟩ ⟨rfl, u⟩
    rcases x with x | d <;> simp only [hostD] <;> split_ifs
    · rw [fixed_map, fixed_map]; exact (step g x s t u).map fun _ _ w => ⟨w.1, rfl, w.2⟩
    · exact .pure ⟨rfl, rfl, u⟩
    · exact .pure ⟨rfl, rfl, u⟩
    · rw [fixed_map, fixed_map, fixed_sample, fixed_sample, (moved d s t u).1]
      exact .maps fun b => ⟨rfl, rfl, (moved d s t u).2 b⟩
  · rintro g a ⟨_ | b, s⟩ ⟨_, t⟩ ⟨rfl, u⟩
    · rfl
    · exact (fixed_map ..).trans ((congrArg _ (last g a s t u)).trans (fixed_map ..).symm)
/-- The same, against a layer over a game. -/
theorem joint_tied {Z₁ σ₁ : Type} {V₁ : Z₁ → Type} (L : Layer I R α I' R' α') [∀ z, Countable (Two L.V V₁ z)]
    {ν₁ : (z : Z₁) → PMF (V₁ z)} (e : Z → L.Z ⊕ Z₁) (m : (z : Z) → Two L.V V₁ (e z) → V z) (inj : Injective e)
    (law : ∀ z, (laws L.ν ν₁ (e z)).map (m z) = ν z) {f₁ : Prog Z₁ V₁ (I' × σ₁)} {h₁ : (x : Q') → σ₁ → Prog Z₁ V₁ (R' x × σ₁)}
    {l₁ : α' → σ₁ → Prog Z₁ V₁ Bool} {μ' : D → L.σ × σ₁ → PMF β} {put' : D → β → L.σ × σ₁ → L.σ × σ₁} (Rel : σ → L.σ → σ₁ → Prop)
    (first : ∀ g, Tied (fun a b => a.1 = b.1.1 ∧ Rel a.2 b.1.2 b.2) (fixed (fun z => m z (g (e z))) f)
      ((fixed (fun z => g (.inr z)) f₁).bind fun y => lawWith (fun y t => fixed g (under L.V h₁ y t)) (L.first y.1) y.2))
    (step : ∀ g x s s₀ s₁, Rel s s₀ s₁ → Tied (fun a b => a.1 = b.1.1 ∧ Rel a.2 b.1.2 b.2) (fixed (fun z => m z (g (e z))) (h x s))
      (lawWith (fun y t => fixed g (under L.V h₁ y t)) (L.host x s₀) s₁))
    (last : ∀ g a s s₀ s₁, Rel s s₀ s₁ → fixed (fun z => m z (g (e z))) (l a s) =
      (lawWith (fun y t => fixed g (under L.V h₁ y t)) (L.last a s₀) s₁).bind fun r => fixed (fun z => g (.inr z)) (l₁ r.1 r.2))
    (moved : ∀ d s s₀ s₁, Rel s s₀ s₁ → μ d s = μ' d (s₀, s₁) ∧
      ∀ b, Rel (put d b s) (put' d b (s₀, s₁)).1 (put' d b (s₀, s₁)).2) :
    (drawOn ν f h l o no μ put).chance A = (joint L ν₁ f₁ h₁ l₁ o no μ' put').chance A := by
  refine late_tied e m inj law (fun s (t : L.σ × σ₁) => Rel s t.1 t.2) (fun g => ?_) (fun g x s t r => ?_) (fun g a s t r => ?_)
    fun d s t => moved d s t.1 t.2
  · simp only [fixed_bind, fixed_map, fixed_second, Lock.fixed_serve, ← PMF.map_bind]
    simpa only [PMF.map_id] using (first g).map (f := id) fun _ _ u => u
  · simp only [Law.nest, fixed_map, Lock.fixed_serve]
    simpa only [PMF.map_id] using (step g x s _ _ r).map (f := id) fun _ _ u => u
  · simp only [fixed_bind, fixed_second, Lock.fixed_serve]; exact last g a s _ _ r
theorem late_live [∀ z, Countable (V z)] {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)}
    {l' : α → τ → Prog Z V Bool} {μ' : D → τ → PMF β} {put' : D → β → τ → τ} (proj : τ → σ) (live : σ → Prop)
    (first : ∀ g, fixed g f = (fixed g f').map fun y => (y.1, proj y.2))
    (step : ∀ g x t, live (proj t) → fixed g (h x (proj t)) = (fixed g (h' x t)).map fun r => (r.1, proj r.2))
    (last : ∀ g a t, fixed g (l a (proj t)) = fixed g (l' a t))
    (stay : ∀ g x s, ¬ live s → ∀ r ∈ (fixed g (h x s)).support, ¬ live r.2)
    (stay' : ∀ g x t, ¬ live (proj t) → ∀ r ∈ (fixed g (h' x t)).support, ¬ live (proj r.2))
    (lost : ∀ g a s, ¬ live s → fixed g (l a s) true = 0) (law : ∀ d t, μ d (proj t) = μ' d t)
    (moved : ∀ d b t, put d b (proj t) = proj (put' d b t)) (still : ∀ d b s, ¬ live s → ¬ live (put d b s)) :
    (drawOn ν f h l o no μ put).chance A = (drawOn ν f' h' l' o no μ' put').chance A := by
  have keeps {σ : Type} {h : (x : Q) → σ → Prog Z V (R x × σ)} {μ : D → σ → PMF β} {put : D → β → σ → σ} {P : σ → Prop} (g)
      (u : ∀ x s, P s → ∀ r ∈ (fixed g (h x s)).support, P r.2) (w : ∀ d b s, P s → P (put d b s)) (x s) (p : P s.2) :
      ∀ r ∈ (fixed g (hostD h o no μ put x s)).support, P r.2.2 := by
    intro r hr
    rcases x with x | d <;> simp only [hostD] at hr <;> split_ifs at hr
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map .. ▸ hr :); exact u x _ p y hy
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact p
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact p
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map .. ▸ hr :); exact w d y _ p
  refine Sign.SetAt.on_live ν (fun t => (t.1, proj t.2)) (fun s => live s.2) (fun g => ?_) (fun g x t u => ?_) (fun g a t => ?_)
    (fun g => keeps (P := (¬ live ·)) g (stay g) still)
    (fun g => keeps (P := fun t => ¬ live (proj t)) g (stay' g) fun d b t u => moved d b t ▸ still d b _ u) (fun g a s u => ?_) A
  · rw [fixed_map, fixed_map, first, PMF.map_comp, PMF.map_comp]; rfl
  · rcases x with x | d <;> simp only [hostD] <;> split_ifs
    · rw [fixed_map, fixed_map, step g x _ u, PMF.map_comp, PMF.map_comp]; rfl
    · rw [fixed_pure, fixed_pure, PMF.pure_map]
    · rw [fixed_pure, fixed_pure, PMF.pure_map]
    · rw [fixed_map, fixed_map, fixed_sample, fixed_sample, law, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun b => congrArg (fun u => ((), some true, u)) (moved ..))
  · obtain ⟨_ | b, t⟩ := t
    exacts [rfl, (fixed_map ..).trans ((congrArg _ (last g a t)).trans (fixed_map ..).symm)]
  · obtain ⟨_ | _ | _, s⟩ := s
    · exact PMF.pure_apply_of_ne _ _ nofun
    · exact fixed_lost ..
    · exact (congrArg (fixed g · true) (id_map _)).trans (lost g a s u)
theorem late_drop {H : (x : Q) → τ → Prog Z V (R x × τ)} {L : α → τ → Prog Z V Bool} {F : Prog Z V (I × τ)} {μ' : D → τ → PMF β}
    {put' : D → β → τ → τ} (π : τ → σ) (J : τ → Prop) (first : Alike ((fun y => (y.1, π y.2)) <$> F) f)
    (start : Leaves (fun y => J y.2) F)
    (step : ∀ x t, J t → (fun r => (r.1, π r.2)) <$> H x t = h x (π t) ∧ Leaves (fun r => J r.2) (H x t))
    (last : ∀ a t, J t → L a t = l a (π t))
    (moved : ∀ d t, J t → μ' d t = μ d (π t) ∧ ∀ b, π (put' d b t) = put d b (π t) ∧ J (put' d b t)) :
    (drawOn ν F H L o no μ' put').chance A = (drawOn ν f h l o no μ put).chance A := by
  refine on_drop (fun t => (t.1, π t.2)) (fun t => J t.2) ?_ (leaves_fmap start) (fun x t j => ?_) (fun a t j => ?_) A
  · rw [mm, show _ = (fun y => (y.1, none, y.2)) <$> (fun y => (y.1, π y.2)) <$> F from (mm ..).symm]
    exact Alike.bind_left first _
  · rcases x with x | d <;> simp only [hostD] <;> split_ifs
    · exact ⟨by rw [← (step x _ j).1, mm, mm], leaves_fmap (step x _ j).2⟩
    · exact ⟨rfl, j⟩
    · exact ⟨rfl, j⟩
    · refine ⟨?_, fun b => ((moved d _ j).2 b).2⟩
      rw [← (moved d _ j).1]
      exact congrArg (Prog.draw _) (funext fun b => congrArg (fun u => Prog.ret ((), some true, u)) ((moved d _ j).2 b).1)
  · obtain ⟨_ | b, t⟩ := t
    exacts [rfl, congrArg (_ <$> ·) (last a t j)]

/-! ## The run as two phases -/
theorem serve_early (L : Layer I R α I' R' α') (lost : α') (μ : D → L.σ → PMF β) (put) {ora : (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)}
    {s : L.σ} (h : ∀ x, o x → L.host x s = (·, s) <$> ora x) (rest : ∀ x, ¬ o x → ora x = pure (no x)) (p) :
    (Prog.serve (sampled L o no lost μ put).host p (none, s) >>= fun r => (sampled L o no lost μ put).last r.1 r.2) =
      phases ora (fun d q => sample (μ d s) >>= fun b => q.serve L.host (put d b s) >>= fun r => L.last r.1 r.2) lost p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask y f ih =>
    rcases y with x | d
    · refine (Law.bind_assoc ..).trans ?_
      by_cases hx : o x
      · refine (congrArg (· >>= _) ((host_live L o no lost _ x (none, s) (.inr hx)).trans ((congrArg _ (h x hx)).trans
          (mm ..)))).trans ((bm ..).trans (bind_congr ih))
      · refine (congrArg (· >>= _) (host_refused L o no lost _ x (none, s) (by simpa using hx))).trans ((ih _).trans ?_)
        exact (congrArg (· >>= fun r => phases ora _ lost (f r)) (rest x hx)).symm
    · refine congrArg (Prog.draw _) (funext fun b => ?_)
      refine (congrArg (· >>= _) (serve_live L o no lost _ (f ()) true (put d b s))).trans ((bm ..).trans (bind_congr fun r => ?_))
      exact id_map' _
theorem chance_phases [∀ x, Nonempty (R x)] (ν : (z : Z) → PMF (V z)) (law : Prog Z V β') (i : β' → I) (s : β' → σ)
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (o : Q → Bool) (μ : D → σ → PMF β) (put)
    (ora : (x : Q) → Prog Z V (R x)) (same : ∀ b x, o x → h x (s b) = (·, s b) <$> ora x) (rest : ∀ x, ¬ o x → ora x = pure (any x))
    (A) : Game.chance (sampled (Game.on ν ((fun b => (i b, s b)) <$> law) h l) o any false μ put) A =
      (lazy ν (law >>= fun c => phases ora (fun d q => sample (μ d (s c)) >>= fun b => q.serve h (put d b (s c)) >>=
        fun r => l r.1 r.2) false (A (i c))) (fun _ => none) true).toReal := by
  rw [Game.chance, odds, Layer.run]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ((fixed_aside ..).trans (congrArg (lazy ν · _) ?_))
  refine (congrArg raise ((bm ..).trans ((congrArg (· >>= _) (Common.via_map ..)).trans ((bm ..).trans (bind_congr fun b =>
    serve_early (Game.on ν ((fun b => (i b, s b)) <$> law) h l) false μ put (ora := fun x => lower (ora x))
      (fun x hx => (congrArg lower (same b x hx)).trans (Common.via_map ..)) (fun x hx => congrArg lower (rest x hx)) _))))).trans ?_
  refine (raise_bind ..).trans (congrArg₂ _ (raise_lower _) (funext fun b => (via_phases ..).trans ?_))
  congr 1
  · exact funext fun x => raise_lower _
  · funext d q
    refine (raise_bind ..).trans (congrArg (Prog.draw _) (funext fun c => ?_))
    refine (raise_bind ..).trans (congrArg₂ _ ((raise_serve ..).trans (congrArg (Prog.serve · q _) ?_)) (funext fun r => raise_lower _))
    exact funext fun x => funext fun t => raise_lower _
end Graupel.IdealKeygen
