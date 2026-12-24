import Common.OracleGames.Proof.AlikeLaw
import Common.OracleGames.Statement.Rules
import Common.OracleGames.Proof.CountLaw
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Alike programs meet the same rules -/
noncomputable section
namespace Common
open Classical Function
variable {Q G I X α : Type} {R : Q → Type} {RG : G → Type}

namespace Alike
theorem aside {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z))
    {p p' : Prog (Z ⊕ Z') (Two V V') α} (h : Alike p p') : Alike (Common.aside ν' p) (Common.aside ν' p') :=
  fmap (serve_left h _ _) _
theorem run (W : Relay R RG) {p p' : Prog Q R α} (h : Alike p p') : Alike (W.run p) (W.run p') :=
  aside W.ν (fmap (serve_left h _ _) _)
theorem fits {W : Relay R RG} {o : Q → Bool} {a c : G → Bool} {p p' : Prog Q R α} (h : Alike p p') {k n : ℕ} :
    W.Fits o a c p k n ↔ W.Fits o a c p' k n :=
  and_congr_right fun _ => calls_iff (run (W.marked o) h) n
theorem framed {A A' : I → Prog Q R α} (h : ∀ i, Alike (A i) (A' i)) : Alike (Common.framed A) (Common.framed A') :=
  .ask _ fun i => bind_left (serve_left (h i) _ _) _
theorem playerLaw (o : Q → Bool) {p p' : Prog Q R α} (h : Alike p p') :
    Alike (Hide.playerLaw o p) (Hide.playerLaw o p') := by
  induction h with
  | ret a => exact .ret a
  | @ask x k k' _ ih =>
    unfold Hide.playerLaw
    cases o x
    · exact .ask _ ih
    · exact .ask _ ih
  | map q f _ ih => exact .map q f ih
  | sure b k => exact .sure b _
  | split q f k => exact .split q f _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
end Alike

namespace Hide
variable {Y : X → Type}
theorem Alike.chance_eq {Z : Type} {V : Z → Type} (C : Host R Y V) {D D' : Player R Y α} (h : Alike D D') (b : Bool)
    (out : α → C.σ → Prog Z V Bool) : chance C b D out = chance C b D' out :=
  congrArg (fun m : PMF Bool => (m true).toReal) (Alike.lazy_eq (Alike.bind_right _ fun s =>
    Alike.bind_left (Alike.serve_left h _ s) _) _ _)
theorem Resists.alike {D D' : Player R Y α} (h : Alike D D') {μ x e : ℝ} (r : Resists D μ x e) :
    Resists D' μ x e := fun Z V C out ok hid => by
  rw [← Alike.chance_eq C h, ← Alike.chance_eq C h]; exact r Z V C out ok hid
theorem ResistsBy.alike {o : Q → Bool} {p p' : Prog Q R α} (h : Alike p p') {k n : ℕ} {μ x e : ℝ}
    (r : ResistsBy o p k n μ x e) : ResistsBy o p' k n μ x e := fun Q' X R' Y W fit =>
  (r Q' X R' Y W ((Alike.fits h).2 fit)).alike (Alike.run W h)
end Hide
variable {o : Q → Bool}
theorem Reprogram.Resists.alike {p p' : Prog Q R Bool} (h : Alike p p') {k n m : ℕ} {P e : ℝ} (r : Reprogram.Resists o p k n m P e) :
    Reprogram.Resists o p' k n m P e := fun X S Y _ _ W fit sets mass => by
  have a := Alike.run W h
  have e1 : gap (W.run p) = gap (W.run p') := by unfold gap chance; rw [Alike.law_eq a, Alike.law_eq a]
  rw [← e1]
  exact r X S Y W ((Alike.fits h).2 fit) ((Alike.calls_iff a m).2 sets) ((Alike.masses_eq a _).trans_le mass)
theorem Search.Resists.alike {p p' : Prog Q R α} (h : Alike p p') {k n : ℕ} {ε e : ℝ} (r : Search.Resists o p k n ε e) :
    Search.Resists o p' k n ε e := fun W X Z Y V Γ ε' H ok mean fit => by
  have c : Search.chance Γ (fun w => (fun _ => ()) <$> (H w).run p) = Search.chance Γ (fun w => (fun _ => ()) <$> (H w).run p') := by
    unfold Search.chance
    exact congrArg (fun m : PMF Bool => m true) (Alike.lazy_eq (Alike.bind_right _ fun w =>
      Alike.bind_left (Alike.serve_left (Alike.fmap (Alike.run (H w) h) _) _ _) _) _ _)
  rw [← c]; exact r W X Z Y V Γ ε' H ok mean fun w => (Alike.fits h).2 (fit w)
theorem Collide.Resists.alike {p p' : Prog Q R α} (h : Alike p p') {k n : ℕ} {γ e : ℝ} (r : Collide.Resists o p k n γ e) :
    Collide.Resists o p' k n γ e := fun W X T Y ω μ f H spread fit => by
  have c : Collide.chance ω μ f (fun w => (fun _ => ()) <$> (H w).run p) = Collide.chance ω μ f (fun w => (fun _ => ()) <$> (H w).run p') := by
    unfold Collide.chance
    exact congrArg (fun m : PMF Bool => (m true).toReal) (Alike.lazy_eq (Alike.bind_right _ fun w =>
      Alike.bind_left (Alike.serve_left (Alike.fmap (Alike.run (H w) h) _) _ _) _) _ _)
  rw [← c]; exact r W X T Y ω μ f H spread fun w => (Alike.fits h).2 (fit w)
theorem SmallRange.Resists.alike {p p' : Prog Q R Bool} (h : Alike p p') {k n M : ℕ} {x e : ℝ} (r : SmallRange.Resists o p k n M x e) :
    SmallRange.Resists o p' k n M x e := fun X P Y Z _ _ _ _ s W hM fit => by
  have a := Alike.run W h
  have c (b : Bool) : SmallRange.chance s b (W.run p) = SmallRange.chance s b (W.run p') := by
    cases b <;> unfold SmallRange.chance <;>
      exact congrArg (fun m : PMF Bool => (m true).toReal) (Alike.lazy_eq (Alike.fmap (Alike.serve_left a _ _) _) _ _)
  rw [← c true, ← c false]; exact r X P Y Z s W hM ((Alike.fits h).2 fit)
/-- A uniform coin before further steps is alike a draw of the uniform law before them. -/
theorem alike_unif_bind (β : Type) [Fintype β] [Nonempty β] (f : β → Coin.Prog Q R α) :
    Alike (ofCoins ((Coin.unif β).bind f)) (.draw (unif β) fun b => ofCoins (f b)) := by
  rw [ofCoins_bind]; exact (alike_unif β).bind_left _
/-- A control: programs with other laws are not alike. -/
def NotAlike : Prop := ¬ Alike (.ret true : Prog Empty (fun _ => Unit) Bool) (.ret false)
theorem notAlike : NotAlike := fun h => by
  have := congrArg (· (true, ())) (h.lawWith_eq (σ := Unit) (fun x => x.elim) ())
  simp [lawWith] at this
end Common
