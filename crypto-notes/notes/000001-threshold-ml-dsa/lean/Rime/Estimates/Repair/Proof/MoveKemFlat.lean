import Rime.Estimates.Proof.KeyGeneration.NameTool
import Rime.Estimates.Repair.Proof.MoveKemSpec
import Rime.Estimates.Repair.Proof.MoveWrapBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α : Type}
abbrev LZ (G : Setting) := Lab G ⊕ Lab G × Gift G
abbrev Z5 (T : Signer G) := Z3 T ⊕ LZ G
abbrev V5 (T : Signer G) : Z5 T → Type := Two (V3 T) (Lasting.Ans (L := Lab G) (D := Gift G))
def law5 : (z : Z5 T) → PMF (V5 T z) := laws law3 Lasting.law
def emb (z : Z3 T) : Prog (Z5 T) (V5 T) (V3 T z) := call (Sum.inl z)
abbrev Bk (G : Setting) := Lasting.Book G.W.kem (Lab G) (Gift G)
variable [M : Caps]
abbrev lastingG (G : Setting) (real : Bool) := lasting G.W.kem (Lab G) (Gift G) M.keys M.perKey real
def lastHost (real : Bool) (x : Last G) (b : Bk G × Unit) : Prog (LZ G) Lasting.Ans (Lasting.Reply x × Bk G × Unit) :=
  raise ((lastingG G real).host x b)
abbrev U5 (real : Bool) (T : Signer G) (c : Win) := Hop.under (toLasting T c).V (lastHost (G := G) real)
def flatL (real : Bool) (T : Signer G) (c : Win) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (laws (toLasting T c).ν Lasting.law) (second (raise ((lastingG G real).first ())) >>= fun y =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((toLasting T c).first y.1).serve (U5 real T c) y.2)
    (Law.nest (toLasting T c).host (U5 real T c))
    fun a s => ((toLasting T c).last a s.1).serve (U5 real T c) s.2 >>= fun r => second (raise ((lastingG G real).last r.1 r.2))
theorem lasting_on (real : Bool) : lastingG G real = Game.on Lasting.law (raise ((lastingG G real).first ()))
    (fun x s => raise ((lastingG G real).host x s)) fun r s => raise ((lastingG G real).last r s) := by
  unfold lastingG lasting Game.on
  congr 1
  funext
  exact (lower_raise _).symm
theorem flatL_chance (real : Bool) (T : Signer G) (c : Win) (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (flatL real T c).chance A = (lastingG G real).chance ((toLasting T c).run A) := by
  have e := comp_on (toLasting T c) Lasting.law (raise ((lastingG G real).first ()))
    (fun x s => raise ((lastingG G real).host x s)) (fun r s => raise ((lastingG G real).last r s)) A
  rw [← lasting_on] at e
  exact e.symm

section
variable {I Q Q' Q'' Z Z' σ β γ α' I' α'' I'' τ υ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {V' : Z' → Type}
omit M in
theorem serve_fmap (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : β → γ) (p : Prog Q R β) (s : σ) :
    (f <$> p).serve h s = (fun r : β × σ => (f r.1, r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show (h x s) >>= (fun r => (f <$> k r.1).serve h r.2) = _ <$> ((h x s) >>= fun r => (k r.1).serve h r.2)
    rw [_root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
omit M in
theorem right_via (p : Prog Z V β) : (right (p.via fun z => call (Sum.inr z)) : Prog (Q' ⊕ Z' ⊕ Z) (Two R' (Two V' V)) β) =
    p.via fun z => call (Sum.inr (Sum.inr z)) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
omit M in
theorem pass_lower (p : Prog Z V β) : pass (G := G) (lower p) = p.via fun z => call (Sum.inr z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
omit M in
theorem nest_comp {Q₂ : Type} {R₂ : Q₂ → Type} (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'')
    (U : (y : Q'' ⊕ L.Z ⊕ L'.Z) → υ → Prog Q₂ R₂ (Two R'' (Two L.V L'.V) y × υ)) (x : Q) (s : L.σ) (t : L'.σ) (b : υ) :
    Law.nest (L.comp L').host U x ((s, t), b) =
      (fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)) <$> (L.host x s).serve (Law.nest (L'.inner L.V) U) (t, b) := by
  show (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s).serve (L'.inner L.V) t).serve U b = _
  rw [serve_fmap, Functor.map_map, Law.serve_serve, Functor.map_map]
end
variable (real : Bool) (c : Win)
def downL : (y : (Last G ⊕ Still.Call T) ⊕ Spot G) → Still.State T × (Bk G × Unit) →
    Prog (Z5 T) (V5 T) (Two (Two Lasting.Reply Still.Call.Reply) Spot.Ans y × Still.State T × (Bk G × Unit)) :=
  Law.nest ((openedL T c).inner (lastMoves T).V) (U5 real T c)
theorem hostL_eq (x : Call T) (s : Over G) (t : Still.State T) (b : Bk G × Unit) :
    Law.nest (toLasting T c).host (U5 real T c) x ((s, t), b) = (fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)) <$>
      (if s.lost then (·, s) <$> up (refused x) else lastAct x s : Top T _).serve (downL real c) (t, b) :=
  nest_comp (lastMoves T) (openedL T c) (U5 real T c) x s t b
omit M in
theorem openedL_host (y : Still.Call T) (t : Still.State T) :
    (openedL T c).host (.inr y) t = (openHost y t).via fun z => call (Sum.inr z) := by
  cases y <;> first | rfl | exact pass_lower _
theorem downL_still (y : Still.Call T) (t : Still.State T) (b : Bk G × Unit) :
    downL real c (.inl (.inr y)) (t, b) = (fun r => (r.1, r.2, b)) <$> (openHost y t).via fun z => emb (Sum.inr z) := by
  show (fun r => (r.1.1, r.1.2, r.2)) <$> (right ((openedL T c).host (.inr y) t)).serve (U5 real T c) b = _
  erw [openedL_host, right_via, Keygen.serve_via,
    Keygen.serve_still (e := fun z => emb (Sum.inr z)) fun z => rfl, Functor.map_map]
  rfl
theorem downL_last (lc : Last G) (t : Still.State T) (b : Bk G × Unit) :
    downL real c (.inl (.inl lc)) (t, b) = (fun r => (r.1, t, r.2)) <$> second (lastHost real lc b) := by
  show (fun r => (r.1.1, r.1.2, r.2)) <$> (second (lastHost real lc b) >>= fun r => pure ((r.1, t), r.2)) = _
  rw [_root_.map_bind]; rfl
theorem downL_side (z : Spot G) (t : Still.State T) (b : Bk G × Unit) :
    downL real c (.inr z) (t, b) = (fun v => (v, t, b)) <$> emb (Sum.inl z) := rfl
end Rime.Estimates.Repair.Moves.Kem
