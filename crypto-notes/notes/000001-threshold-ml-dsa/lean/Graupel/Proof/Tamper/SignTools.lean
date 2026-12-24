import Graupel.Proof.SignLabelReal
import Graupel.Proof.SignLockTool
import Graupel.Proof.SignSetStop
import Graupel.Proof.Tamper.Late
open Common.Hop
/-! # Games on oracles that take a change by a map of states -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common
open Common (Game Layer Nothing)
open Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Sign.Labels (Tied Both on_tied fixed_second)
open Graupel.Proof.Sign.Boxed (down bare_on on_drop)
open Graupel.Proof.Hops.Keygen (leaves_fmap)
open scoped ENNReal
variable {I Q α I' Q' α' D D' Z Z' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-- The answers of h, with the change as a map of states. -/
def hostL (h : (x : Q) → σ → Prog Z V (R x × σ)) (o : Q → Bool) (no : (x : Q) → R x) (mv : D → σ → σ) :
    (x : Q ⊕ D) → Option Bool × σ → Prog Z V (Named R D x × Option Bool × σ)
  | .inl x, s => if s.1.isSome ∨ o x then (fun r => (r.1, s.1, r.2)) <$> h x s.2 else pure (no x, s)
  | .inr d, s => if s.1.isSome then pure ((), s) else pure ((), some true, mv d s.2)
def lastL (l : α → σ → Prog Z V Bool) (a : α) (s : Option Bool × σ) : Prog Z V Bool :=
  s.1.elim (pure false) fun b => (if b then · else false) <$> l a s.2
def lateOn (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool)
    (o : Q → Bool) (no : (x : Q) → R x) (mv : D → σ → σ) : Game I (Named R D) α :=
  .on ν ((fun y => (y.1, none, y.2)) <$> f) (hostL h o no mv) (lastL l)
variable {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
  {l : α → σ → Prog Z V Bool} {o : Q → Bool} {no : (x : Q) → R x} {mv : D → σ → σ} {A : I → Prog (Q ⊕ D) (Named R D) α}
theorem hostL_via (r : (z : Z) → Prog Z' V' (V z)) (x s) :
    (hostL h o no mv x s).via r = hostL (fun x s => (h x s).via r) o no mv x s := by
  rcases x with x | d <;> simp only [hostL] <;> split_ifs <;> first | rfl | exact Common.via_map ..
theorem lastL_via (r : (z : Z) → Prog Z' V' (V z)) (a s) : (lastL l a s).via r = lastL (fun a s => (l a s).via r) a s := by
  obtain ⟨_ | b, s⟩ := s
  exacts [rfl, Common.via_map ..]
theorem host_late (L : Layer I R α I' R' α') (lost) (mv : D → L.σ → L.σ) :
    (late L o no lost fun d s => pure (true, mv d s)).host = hostL L.host o no mv := by
  funext x s; cases x <;> rfl
theorem lateOn_via (r : (z : Z) → Prog Z' V' (V z))
    (keep : ∀ p : Prog Z V Bool, lazy ν' (p.via r) (fun _ => none) = lazy ν p fun _ => none) :
    (lateOn ν' (f.via r) (fun x s => (h x s).via r) (fun a s => (l a s).via r) o no mv).chance A =
      (lateOn ν f h l o no mv).chance A := by
  rw [lateOn, lateOn, ← on_via r keep, Common.via_map]
  simp only [hostL_via, lastL_via]
theorem chance_late (Γ : Game I R α) (mv : D → Γ.σ → Γ.σ) : Game.chance (late Γ o no false fun d s => pure (true, mv d s)) A =
    (lateOn Γ.ν (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) (fun a s => raise (Γ.last a s)) o no mv).chance A := by
  rw [lateOn, chance_eq, chance_on, Game.play, host_late]
  congr 4
  · exact raise_map ..
  · funext x s; exact hostL_via ..
  · funext a s; exact lastL_via (l := Γ.last) ..
theorem late_on : Game.chance (late (Game.on ν f h l) o no false fun d s => pure (true, mv d s)) A =
    (lateOn ν f h l o no mv).chance A := by
  refine (chance_late (Game.on ν f h l) mv).trans ?_
  simp only [Game.on, raise_lower]
theorem fixed_lost (g : (z : Z) → V z) (a) (s : σ) : fixed g (lastL l a (some false, s)) true = 0 := by
  refine (congrArg (· true) (fixed_map g (fun _ => false) (l a s))).trans ((map_true ..).trans ?_)
  simp [indB, Hyb.avg_const]

/-! ## A layer over a game -/
section
variable (L : Layer I R α I' R' α') {f₁ : Prog Z V (I' × τ)} {h₁ : (x : Q') → τ → Prog Z V (R' x × τ)} {l₁ : α' → τ → Prog Z V Bool}
/-- The layer over the game, as one game that takes the change. -/
abbrev joint (ν : (z : Z) → PMF (V z)) (f₁ : Prog Z V (I' × τ)) (h₁ : (x : Q') → τ → Prog Z V (R' x × τ))
    (l₁ : α' → τ → Prog Z V Bool) (o : Q → Bool) (no : (x : Q) → R x) (mv : D → L.σ × τ → L.σ × τ) : Game I (Named R D) α :=
  lateOn (laws L.ν ν) (second f₁ >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first y.1).serve (under L.V h₁) y.2)
    (Law.nest L.host (under L.V h₁)) (fun a s => (L.last a s.1).serve (under L.V h₁) s.2 >>= fun r => second (l₁ r.1 r.2)) o no mv
theorem late_comp (mv : D → L.σ × τ → L.σ × τ) :
    Game.chance (late (L.comp (Game.on ν f₁ h₁ l₁)) o no false fun d s => pure (true, mv d s)) A =
      (joint L ν f₁ h₁ l₁ o no mv).chance A := by
  have e : (fun y t => raise ((Game.on ν f₁ h₁ l₁).inner L.V y t)) = under L.V h₁ := by
    funext y t; rcases y with x | z
    · exact raise_right _
    · rfl
  have e' {γ : Type} (p : Prog (Q' ⊕ L.Z) (Two R' L.V) γ) (t : τ) :
      raise (p.serve ((Game.on ν f₁ h₁ l₁).inner L.V) t) = p.serve (under L.V h₁) t :=
    (raise_serve ..).trans (congrArg (p.serve · t) e)
  refine (chance_late (L.comp (Game.on ν f₁ h₁ l₁)) mv).trans ?_
  congr 2
  · exact (raise_bind ..).trans (congrArg₂ _ (raise_right f₁) (funext fun y => (raise_map ..).trans (congrArg _ (e' ..))))
  · funext x s; exact (raise_map ..).trans (congrArg _ (e' ..))
  · funext a s; exact (raise_bind ..).trans (congrArg₂ _ (e' ..) (funext fun r => raise_right _))
/-- The game takes the change too. -/
theorem pass_late {o' : Q' → Bool} {no' lost c} (pr : L.Profile o o' c) (first : ∀ i, Only o' (L.first i)) (dn : D → D')
    (mv : D → L.σ → L.σ) (mv' : D' → τ → τ) :
    Game.chance (late (Game.on ν f₁ h₁ l₁) o' no' false fun d s => pure (true, mv' d s))
      ((passing L o no lost dn fun d s => pure (mv d s)).run A) =
      (joint L ν f₁ h₁ l₁ o no fun d s => (mv d s.1, mv' (dn d) s.2)).chance A :=
  (congrArg (fun p : Unit → Closed Bool => odds (p ())) (run_passing L (Game.on ν f₁ h₁ l₁) o o' no no' lost false pr first dn
    (fun d s => pure (mv d s)) (fun d s => pure (true, mv' d s)) A)).trans (late_comp L fun d s => (mv d s.1, mv' (dn d) s.2))
end
/-- The game is a box that returns its caller's verdict. -/
theorem box_late (L : Layer I R α I' R' Bool) {f₁ : Prog Z V (I' × τ)} {h₁ : (x : Q') → τ → Prog Z V (R' x × τ)}
    (mv : D → L.σ → L.σ) : (Game.on ν f₁ h₁ fun b _ => pure b).chance ((late L o no false fun d s => pure (true, mv d s)).run A) =
      (joint L ν f₁ h₁ (fun b _ => pure b) o no fun d s => (mv d s.1, s.2)).chance A :=
  (congrArg (fun p : Unit → Closed Bool => odds (p ())) (run_late L (Game.on ν f₁ h₁ fun b _ => pure b) o no false false
    (fun b _ => b) (fun _ _ => rfl) (fun _ => rfl) (fun d s => pure (true, mv d s)) A)).trans (late_comp L fun d s => (mv d s.1, s.2))
/-- The same for a layer with no oracle of its own. -/
theorem bare_late (e : (z : Empty) → PMF (Nothing z)) (first : I' → Prog (Q' ⊕ Empty) (Two R' Nothing) (I × σ))
    (host : (x : Q) → σ → Prog (Q' ⊕ Empty) (Two R' Nothing) (R x × σ)) (last : α → σ → Prog (Q' ⊕ Empty) (Two R' Nothing) Bool)
    (f₁ : Prog Z V (I' × τ)) (h₁ : (x : Q') → τ → Prog Z V (R' x × τ)) : (Game.on ν f₁ h₁ fun b _ => pure b).chance
      ((late ⟨σ, Empty, Nothing, e, first, host, last⟩ o no false fun d s => pure (true, mv d s)).run A) =
    (lateOn ν (f₁ >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (first y.1).serve (down h₁) y.2)
      (fun x s => (fun r => (r.1.1, r.1.2, r.2)) <$> (host x s.1).serve (down h₁) s.2)
      (fun a s => (last a s.1).serve (down h₁) s.2 >>= fun r => pure r.1) o no fun d s => (mv d s.1, s.2)).chance A := by
  have same : late ⟨σ, Empty, Nothing, e, first, host, last⟩ o no false (fun d s => pure (true, mv d s)) = ⟨Option Bool × σ, Empty,
      Nothing, e, fun i => (fun y => (y.1, none, y.2)) <$> first i, hostL host o no mv, lastL last⟩ :=
    congrArg (Layer.mk _ _ _ _ _ · _) (host_late ⟨σ, Empty, Nothing, e, first, host, last⟩ false mv)
  rw [same, bare_on]
  rw [lateOn, chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p _ true).toReal) (play_abs (fun s : Option Bool × σ × τ => ((s.1, s.2.1), s.2.2))
    ?_ (fun x s => ?_) (fun a s => ?_) A)
  · refine Eq.trans (bind_congr fun y => ?_) ((mm ..).trans (mb ..)).symm
    refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ?_)); exact mm ..
  · obtain ⟨b, s, t⟩ := s
    rcases x with x | d
    · simp only [hostL]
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
    {l' : α → τ → Prog Z' V' Bool} {mv' : D → τ → τ} (Rel : σ → τ → Prop)
    (first : ∀ g, Tied (Both Rel) (fixed (fun z => m z (g (e z))) f) (fixed g f'))
    (step : ∀ g x s t, Rel s t → Tied (Both Rel) (fixed (fun z => m z (g (e z))) (h x s)) (fixed g (h' x t)))
    (last : ∀ g a s t, Rel s t → fixed (fun z => m z (g (e z))) (l a s) = fixed g (l' a t))
    (moved : ∀ d s t, Rel s t → Rel (mv d s) (mv' d t)) :
    (lateOn ν f h l o no mv).chance A = (lateOn ν' f' h' l' o no mv').chance A := by
  refine on_tied Moment.tables e m inj law (fun s t => s.1 = t.1 ∧ Rel s.2 t.2) (fun g => ?_) ?_ ?_ A
  · rw [fixed_map, fixed_map]; exact (first g).map fun _ _ u => ⟨u.1, rfl, u.2⟩
  · rintro g x ⟨b, s⟩ ⟨_, t⟩ ⟨rfl, u⟩
    rcases x with x | d <;> simp only [hostL] <;> split_ifs
    · rw [fixed_map, fixed_map]; exact (step g x s t u).map fun _ _ w => ⟨w.1, rfl, w.2⟩
    exacts [.pure ⟨rfl, rfl, u⟩, .pure ⟨rfl, rfl, u⟩, .pure ⟨rfl, rfl, moved d s t u⟩]
  · rintro g a ⟨_ | b, s⟩ ⟨_, t⟩ ⟨rfl, u⟩
    · rfl
    · exact (fixed_map ..).trans ((congrArg _ (last g a s t u)).trans (fixed_map ..).symm)
/-- The same, against a layer over a game. -/
theorem joint_tied {Z₁ σ₁ : Type} {V₁ : Z₁ → Type} (L : Layer I R α I' R' α') [∀ z, Countable (Two L.V V₁ z)]
    {ν₁ : (z : Z₁) → PMF (V₁ z)} (e : Z → L.Z ⊕ Z₁) (m : (z : Z) → Two L.V V₁ (e z) → V z) (inj : Injective e)
    (law : ∀ z, (laws L.ν ν₁ (e z)).map (m z) = ν z) {f₁ : Prog Z₁ V₁ (I' × σ₁)} {h₁ : (x : Q') → σ₁ → Prog Z₁ V₁ (R' x × σ₁)}
    {l₁ : α' → σ₁ → Prog Z₁ V₁ Bool} {mv' : D → L.σ × σ₁ → L.σ × σ₁} (Rel : σ → L.σ → σ₁ → Prop)
    (first : ∀ g, Tied (fun a b => a.1 = b.1.1 ∧ Rel a.2 b.1.2 b.2) (fixed (fun z => m z (g (e z))) f)
      ((fixed (fun z => g (.inr z)) f₁).bind fun y => lawWith (fun y t => fixed g (under L.V h₁ y t)) (L.first y.1) y.2))
    (step : ∀ g x s s₀ s₁, Rel s s₀ s₁ → Tied (fun a b => a.1 = b.1.1 ∧ Rel a.2 b.1.2 b.2) (fixed (fun z => m z (g (e z))) (h x s))
      (lawWith (fun y t => fixed g (under L.V h₁ y t)) (L.host x s₀) s₁))
    (last : ∀ g a s s₀ s₁, Rel s s₀ s₁ → fixed (fun z => m z (g (e z))) (l a s) =
      (lawWith (fun y t => fixed g (under L.V h₁ y t)) (L.last a s₀) s₁).bind fun r => fixed (fun z => g (.inr z)) (l₁ r.1 r.2))
    (moved : ∀ d s s₀ s₁, Rel s s₀ s₁ → Rel (mv d s) (mv' d (s₀, s₁)).1 (mv' d (s₀, s₁)).2) :
    (lateOn ν f h l o no mv).chance A = (joint L ν₁ f₁ h₁ l₁ o no mv').chance A := by
  refine late_tied e m inj law (fun s (t : L.σ × σ₁) => Rel s t.1 t.2) (fun g => ?_) (fun g x s t r => ?_) (fun g a s t r => ?_)
    fun d s t => moved d s t.1 t.2
  · simp only [fixed_bind, fixed_map, fixed_second, Lock.fixed_serve, ← PMF.map_bind]
    simpa only [PMF.map_id] using (first g).map (f := id) fun _ _ u => u
  · simp only [Law.nest, fixed_map, Lock.fixed_serve]
    simpa only [PMF.map_id] using (step g x s _ _ r).map (f := id) fun _ _ u => u
  · simp only [fixed_bind, fixed_second, Lock.fixed_serve]; exact last g a s _ _ r
theorem late_live [∀ z, Countable (V z)] {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)}
    {l' : α → τ → Prog Z V Bool} {mv' : D → τ → τ} (proj : τ → σ) (live : σ → Prop)
    (first : ∀ g, fixed g f = (fixed g f').map fun y => (y.1, proj y.2))
    (step : ∀ g x t, live (proj t) → fixed g (h x (proj t)) = (fixed g (h' x t)).map fun r => (r.1, proj r.2))
    (last : ∀ g a t, fixed g (l a (proj t)) = fixed g (l' a t))
    (stay : ∀ g x s, ¬ live s → ∀ r ∈ (fixed g (h x s)).support, ¬ live r.2)
    (stay' : ∀ g x t, ¬ live (proj t) → ∀ r ∈ (fixed g (h' x t)).support, ¬ live (proj r.2))
    (lost : ∀ g a s, ¬ live s → fixed g (l a s) true = 0) (moved : ∀ d t, mv d (proj t) = proj (mv' d t))
    (still : ∀ d s, ¬ live s → ¬ live (mv d s)) :
    (lateOn ν f h l o no mv).chance A = (lateOn ν f' h' l' o no mv').chance A := by
  have keeps {σ : Type} {h : (x : Q) → σ → Prog Z V (R x × σ)} {mv : D → σ → σ} {P : σ → Prop} (g)
      (u : ∀ x s, P s → ∀ r ∈ (fixed g (h x s)).support, P r.2) (w : ∀ d s, P s → P (mv d s)) (x s) (p : P s.2) :
      ∀ r ∈ (fixed g (hostL h o no mv x s)).support, P r.2.2 := by
    intro r hr
    rcases x with x | d <;> simp only [hostL] at hr <;> split_ifs at hr
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map .. ▸ hr :); exact u x _ p y hy
    all_goals obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exacts [p, p, w d _ p]
  refine Sign.SetAt.on_live ν (fun t => (t.1, proj t.2)) (fun s => live s.2) (fun g => ?_) (fun g x t u => ?_) (fun g a t => ?_)
    (fun g => keeps (P := (¬ live ·)) g (stay g) still)
    (fun g => keeps (P := fun t => ¬ live (proj t)) g (stay' g) fun d t u => moved d t ▸ still d _ u) (fun g a s u => ?_) A
  · rw [fixed_map, fixed_map, first, PMF.map_comp, PMF.map_comp]; rfl
  · rcases x with x | d <;> simp only [hostL] <;> split_ifs
    · rw [fixed_map, fixed_map, step g x _ u, PMF.map_comp, PMF.map_comp]; rfl
    all_goals rw [fixed_pure, fixed_pure, PMF.pure_map]
    rw [moved]
  · obtain ⟨_ | b, t⟩ := t
    exacts [rfl, (fixed_map ..).trans ((congrArg _ (last g a t)).trans (fixed_map ..).symm)]
  · obtain ⟨_ | _ | _, s⟩ := s
    · exact PMF.pure_apply_of_ne _ _ nofun
    · exact fixed_lost ..
    · exact (congrArg (fixed g · true) (id_map _)).trans (lost g a s u)
theorem late_drop {H : (x : Q) → τ → Prog Z V (R x × τ)} {L : α → τ → Prog Z V Bool} {F : Prog Z V (I × τ)} {mv' : D → τ → τ}
    (π : τ → σ) (J : τ → Prop) (first : Alike ((fun y => (y.1, π y.2)) <$> F) f) (start : Leaves (fun y => J y.2) F)
    (step : ∀ x t, J t → (fun r => (r.1, π r.2)) <$> H x t = h x (π t) ∧ Leaves (fun r => J r.2) (H x t))
    (last : ∀ a t, J t → L a t = l a (π t)) (moved : ∀ d t, J t → π (mv' d t) = mv d (π t) ∧ J (mv' d t)) :
    (lateOn ν F H L o no mv').chance A = (lateOn ν f h l o no mv).chance A := by
  refine on_drop (fun t => (t.1, π t.2)) (fun t => J t.2) ?_ (leaves_fmap start) (fun x t j => ?_) (fun a t j => ?_) A
  · rw [mm, show _ = (fun y => (y.1, none, y.2)) <$> (fun y => (y.1, π y.2)) <$> F from (mm ..).symm]
    exact Alike.bind_left first _
  · rcases x with x | d <;> simp only [hostL] <;> split_ifs
    · exact ⟨by rw [← (step x _ j).1, mm, mm], leaves_fmap (step x _ j).2⟩
    exacts [⟨rfl, j⟩, ⟨rfl, j⟩, ⟨congrArg (fun u => Prog.ret ((), some true, u)) (moved d _ j).1, (moved d _ j).2⟩]
  · obtain ⟨_ | b, t⟩ := t
    exacts [rfl, congrArg (_ <$> ·) (last a t j)]

/-- At a fixed table, the run is the value of the rest after the change. -/
theorem fixed_late (g : (z : Z) → V z) {a : (x : Q) → R x} {s : σ} (ora : ∀ x, o x → fixed g (h x s) = .pure (a x, s))
    (rest : ∀ x, ¬ o x → a x = no x) (p : Prog (Q ⊕ D) (Named R D) α) :
    fixed g (p.serve (hostL h o no mv) (none, s) >>= fun r => lastL l r.1 r.2) true =
      upto a (fun d q => fixed g (q.serve h (mv d s) >>= fun r => l r.1 r.2) true) p := by
  let M := Up.Fix.on (I := Empty ⊕ Unit) g (pure (.inr (), s)) h l
  rw [fixed_run]
  refine Eq.trans (congrArg₂ (val · · p (none, s)) (funext₂ fun x s => ?_) (funext₂ fun a s => ?_))
    ((val_early M o no (fun d s => .pure (true, mv d s)) ora rest p).trans
      (congrArg (upto a · p) (funext₂ fun d q => (avg_pure ..).trans (fixed_run ..).symm)))
  · rcases x with x | d <;> simp only [hostL] <;> split_ifs <;> first | rfl | exact fixed_map .. | (rw [PMF.pure_map]; rfl)
  · obtain ⟨_ | _ | _, s⟩ := s
    · exact PMF.pure_apply_of_ne _ _ nofun
    · exact fixed_lost ..
    · exact congrArg (fixed g · true) (id_map _)
end Graupel.Tamper
