import Quantum.Proof.BuiltTableOver
import Quantum.Proof.BuiltTableOwn
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Own oracles of a reduction: renamed, added below, dropped, kept as a table or drawn whole -/
noncomputable section
namespace Quantum
open Classical Common Function
variable {I Q G Z Z₁ α β σ : Type} {C : Type*} {R : Q → Type} {RG : G → Type} {V : Z → Type} {V₁ : Z₁ → Type}
  {K K' : Keeps R RG} {o : Q → Bool} {a : G → Bool} {k k' n : ℕ} {P : C → Prop} {view : C → I → Prog Q R α}
  {F : C → Prog G RG β}

theorem plain_call {m : G → Bool} {y : G} (h : m y) : Law.Plain m (call y : Prog G RG _) 1 := ⟨h, one_pos, fun _ => trivial⟩
theorem calls_call {m : G → Bool} (y : G) : Law.Calls m (call y : Prog G RG _) (m y).toNat := ⟨le_rfl, fun _ => trivial⟩
theorem aside_congr (ν : (z : Z) → PMF (V z)) {p p' : Prog (G ⊕ Z) (Two RG V) α} (u : Same p p') :
    Same (aside ν p) (aside ν p') := fun _ H s => by rw [aside, aside, lawWith_map, lawWith_map, lawWith_serve, lawWith_serve, u]
/-- Own oracles may be renamed one to one by maps that keep their laws, new points may stay unused, and data may change
by a map d under which the routines agree. -/
theorem Built.rename (b : Built K o a k n P view F) (e : K.Z → K'.Z) (m : (z : K.Z) → K'.V (e z) → K.V z) (d : K.T → K'.T)
    (he : Injective e) (hm : ∀ z, (K'.ν (e z)).map (m z) = K.ν z) (hd : ∀ t, K.fits t → K'.fits (d t))
    (hans : ∀ t x, o x → K'.ans (d t) x = thru (toNew e m) (K.ans t x)) : Built K' o a k n P view F :=
  b.through d (toNew e m) hd hans (fun | .inl _, h => plain_call h | .inr _, _ => ⟨rfl, one_pos, fun _ => trivial⟩)
    (fun | .inl _ => calls_call _ | .inr _ => ⟨le_rfl, fun _ => trivial⟩)
    fun _ p h _ H s => (h _ H s).trans ((aside_new K.ν he hm p).lawWith_eq H s).symm
/-- K, with the oracles Z₁ below the reduction as own oracles. -/
abbrev Keeps.joint (K : Keeps R (Two RG V₁)) (ν₁ : (z : Z₁) → PMF (V₁ z)) : Keeps R RG :=
  ⟨Z₁ ⊕ K.Z, Two V₁ K.V, both ν₁ K.ν, K.T, K.fits, fun t x => thru toJoint (K.ans t x)⟩
/-- Oracles that are drawn aside below a reduction become its own. -/
theorem Built.asideBelow {K : Keeps R (Two RG V₁)} {F₁ : C → Prog (G ⊕ Z₁) (Two RG V₁) β} (ν₁ : (z : Z₁) → PMF (V₁ z))
    (b : Built K o (Sum.elim a fun _ => true) k n P view F₁) (hF : ∀ c, Same (F c) (aside ν₁ (F₁ c))) :
    Built (K.joint ν₁) o a k n P view F :=
  b.through (K' := K.joint ν₁) id toJoint (fun _ h => h) (fun _ _ _ => rfl)
    (fun | .inl (.inl _), h => plain_call h | .inl (.inr _), _ => plain_call rfl | .inr _, _ => plain_call rfl)
    (fun | .inl (.inl _) => calls_call _ | .inl (.inr _) => calls_call _ | .inr _ => calls_call _)
    fun c p h _ H s => (hF c _ H s).trans ((aside_congr ν₁ h _ H s).trans ((aside_joint ν₁ K.ν p).lawWith_eq H s))
/-- K with more own oracles on the left, which the routine ans may call. -/
abbrev Keeps.more (K : Keeps R RG) (ν₁ : (z : Z₁) → PMF (V₁ z))
    (ans : K.T → (x : Q) → Prog (G ⊕ (Z₁ ⊕ K.Z)) (Two RG (Two V₁ K.V)) (R x)) : Keeps R RG :=
  ⟨Z₁ ⊕ K.Z, Two V₁ K.V, both ν₁ K.ν, K.T, K.fits, ans⟩
/-- Reads calls of own oracles as calls of the right family. -/
def toRight : (c : G ⊕ Z) → Prog (G ⊕ (Z₁ ⊕ Z)) (Two RG (Two V₁ V)) (Two RG V c)
  | .inl y => call (R := Two RG (Two V₁ V)) (.inl y)
  | .inr z => call (R := Two RG (Two V₁ V)) (.inr (.inr z))
/-- Answers calls of the left family from g. -/
def fixLeft (g : (z : Z₁) → V₁ z) : (c : G ⊕ (Z₁ ⊕ Z)) → Prog (G ⊕ Z) (Two RG V) (Two RG (Two V₁ V) c)
  | .inl y => call (R := Two RG V) (.inl y)
  | .inr (.inl z) => .ret (g z)
  | .inr (.inr z) => call (R := Two RG V) (.inr z)
theorem plain_toRight {p : Prog (G ⊕ Z) (Two RG V) α}
    (h : Law.Plain (Sum.elim a fun _ => true) (thru (toRight (V₁ := V₁)) p) k) : Law.Plain (Sum.elim a fun _ => true) p k := by
  induction p generalizing k with
  | ret y => trivial
  | draw p f ih => exact h.elim
  | ask c f ih => cases c <;> exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem serve_toRight (ν₁ : (z : Z₁) → PMF (V₁ z)) (p : Prog (G ⊕ Z) (Two RG V) α) (u) :
    (thru toRight p).serve (fun c u => (toInner c).serve (keeps ν₁) u) u = (·, u) <$> p := by
  induction p with
  | ret y => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext ih)
  | ask c f ih => cases c <;> exact congrArg (Prog.ask _) (funext ih)
/-- Own oracles that no routine reads may leave Keeps. The classical code keeps them as a table in its state. -/
theorem Built.unused {ν₁ : (z : Z₁) → PMF (V₁ z)} {ans} (b : Built (K.more ν₁ ans) o a k n P view F)
    (hans : ∀ t x, o x → ans t x = thru toRight (K.ans t x)) : Built K o a k n P view F := by
  refine b.over (K' := K) id (fun c u => (toInner c).serve (keeps ν₁) u) (fun _ => none) (fun _ h => h)
    (fun t x hx pl => ?_) (fun c u => ?_) fun c p h _ H s => ?_
  · have e : (K.more ν₁ ans).ans t x = thru toRight (K.ans t x) := hans t x hx
    rw [e] at pl ⊢
    exact ⟨serve_toRight ν₁ _, plain_toRight pl⟩
  · rcases c with y | z | z
    · exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [toInner, call, Prog.serve, keeps]
      cases u z with
      | some v => trivial
      | none => exact fun _ _ => trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
  · rw [h, ← serve_thru toInner (keeps ν₁) p]; exact ((aside_inner ν₁ K.ν p).lawWith_eq H s).symm
/-- A reduction whose code keeps K's oracles as a table in the state of the host h. -/
theorem Built.of_table (w : Wrap K I α β) (ok : w.Ok o a k) (hn : ∀ c, P c → w.Counted o a (view c) n)
    {h : (c : G ⊕ K.Z) → σ → Prog G RG (Two RG K.V c × σ)} (rel : σ → (z : K.Z) → Option (K.V z)) {s₀ : σ}
    (H : ∀ c s, Alike ((fun r => (r.1, rel r.2)) <$> h c s) ((call c).serve (keeps K.ν) (rel s))) (hs : rel s₀ = fun _ => none)
    (hF : ∀ c, Same (F c) (Prod.fst <$>
      (w.first >>= fun y => (view c y.1).serve w.host y.2 >>= fun r => w.last r.1 r.2).serve h s₀)) :
    Built K o a k n P view F := ⟨w, ok, fun c => ⟨fun _ g s => (hF c _ g s).trans (by
      rw [(alike_aside K.ν call rel H _ hs).lawWith_eq g s, thru_call]; rfl), hn c⟩⟩

/-! ## Tables drawn whole -/
/-- Reads the listed points by the calls tr. -/
def readOn {B : Type} {RB : B → Type} (tr : (z : Z₁) → Prog B RB (V₁ z)) : List Z₁ → ((z : Z₁) → V₁ z) → Prog B RB ((z : Z₁) → V₁ z)
  | [], g => .ret g
  | z :: l, g => (tr z).bind fun v => readOn tr l (update g z v)
theorem thru_readOn {B B' : Type} {RB : B → Type} {RB' : B' → Type} {tr : (z : Z₁) → Prog B RB (V₁ z)}
    {fix : (c : B) → Prog B' RB' (RB c)} {g : (z : Z₁) → V₁ z} (h : ∀ z, thru fix (tr z) = .ret (g z)) (l : List Z₁)
    (g₀ : (z : Z₁) → V₁ z) (hl : ∀ z, z ∈ l ∨ g₀ z = g z) : thru fix (readOn tr l g₀) = .ret g := by
  induction l generalizing g₀ with
  | nil => exact congrArg Prog.ret (funext fun z => (hl z).resolve_left List.not_mem_nil)
  | cons z l ih =>
    rw [readOn, thru_bind, h]
    refine ih _ fun y => ?_
    by_cases e : y = z
    · subst e; exact .inr (update_self ..)
    · rw [update_of_ne e]; simpa [e] using hl y
theorem calls_readOn {B : Type} {RB : B → Type} {tr : (z : Z₁) → Prog B RB (V₁ z)} {m : B → Bool}
    (h : ∀ z, Law.Calls m (tr z) 1) (l : List Z₁) (g₀) : Law.Calls m (readOn tr l g₀) l.length := by
  induction l generalizing g₀ with
  | nil => trivial
  | cons z l ih => exact Law.calls_mono (calls_bind_add (h z) fun _ => ih _) (by simp [Nat.add_comm])
theorem fixSide_toInner (g : (z : Z₁) → V₁ z) (p : Prog (G ⊕ (Z₁ ⊕ Z)) (Two RG (Two V₁ V)) α) :
    fixSide g (thru toInner p) = thru (fixLeft g) p := by
  induction p with
  | ret y => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext ih)
  | ask c f ih =>
    rcases c with y | z | z
    exacts [congrArg (Prog.ask _) (funext ih), ih _, congrArg (Prog.ask _) (funext ih)]
variable [Fintype Z₁] {i : DecidableEq Z₁} [∀ z, Fintype (V₁ z)] [∀ z, Nonempty (V₁ z)]
/-- A reduction draws uniform tables whole, and is then Built with the routine read at their value. So it is Built with the
tables as own oracles. Its code reads the tables whole, at one classical call a point. -/
theorem Built.whole {ans} {F' : ((z : Z₁) → V₁ z) → C → Prog G RG β}
    (hpl : ∀ t x, o x → Law.Plain (Sum.elim a fun _ => true) (ans t x) k')
    (b : ∀ g, Built { K with ans := fun t x => thru (fixLeft g) (ans t x) } o a k n P view (F' g))
    (hF : ∀ c, Same (F c) (.draw (unif ((z : Z₁) → V₁ z)) fun g => F' g c)) :
    Built (K.more (fun z => unif (V₁ z)) ans) o a k' (n + Fintype.card Z₁) P view F := by
  refine Built.drawn (K' := K.more (fun z => unif (V₁ z)) ans) (fix := fixLeft) (lift := toRight)
    (read := readOn (fun z => call (R := Two RG (Two V₁ K.V)) (.inr (.inl z))) Finset.univ.toList (Classical.arbitrary _))
    (fun g c => by cases c <;> rfl) (fun g => thru_readOn (fun _ => rfl) _ _ fun z => .inl (by simp)) (fun p _ H s => ?_)
    (fun | .inl _ => calls_call _ | .inr _ => calls_call _)
    (by rw [← Finset.card_univ, ← Finset.length_toList]; exact calls_readOn (fun _ => calls_call _) _ _) hpl b hF
  refine .trans ?_ ((aside_congr K.ν (same_whole (i := i) (thru toInner p)) _ H s).trans
    ((aside_inner (fun z => unif (V₁ z)) K.ν p).lawWith_eq H s))
  simp only [fixSide_toInner]; rfl
/-- The form whose code reads the tables where it needs them, so that no call is added. -/
theorem Built.of_fixed {T fits ans} (w : Wrap ⟨Z₁, V₁, fun z => unif (V₁ z), T, fits, ans⟩ I α β) (ok : w.Ok o a k)
    (hn : ∀ c, P c → w.Counted o a (view c) n) (hF : ∀ c, Same (F c) (.draw (unif ((z : Z₁) → V₁ z)) fun g =>
      fixSide g (w.first >>= fun y => (view c y.1).serve w.host y.2 >>= fun r => w.last r.1 r.2))) :
    Built ⟨Z₁, V₁, fun z => unif (V₁ z), T, fits, ans⟩ o a k n P view F :=
  ⟨w, ok, fun c => ⟨fun _ g s => (hF c _ g s).trans (same_whole (i := i) _ _ g s), hn c⟩⟩
end Quantum
