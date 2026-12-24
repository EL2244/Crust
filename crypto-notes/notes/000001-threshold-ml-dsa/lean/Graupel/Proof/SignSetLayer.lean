import Graupel.LockHides.Proof.Layer
import Graupel.Proof.SignSetCell
import Graupel.Proof.Signer.WCSetBase
open Common.Hop Graupel.Proof.Signer
noncomputable section
namespace Graupel.Proof.Sign.SetAt
open Classical Function Graupel.Proof.Games Common
open Common (Layer)
open Common.Hop.Redraw (write)
open Graupel.Lock (with_bind with_map with_pure with_sample with_call)
variable {Q α δ σ : Type} {R : Q → Type} (C : Caps) (E : Engine)
attribute [local irreducible] least offsetPoint firstGood

abbrev Boxed := Redraw.Call Bytes Pair
abbrev Below := Boxed ⊕ Inner
abbrev Below.Ans : Below → Type := Two (Redraw.Call.Reply Out) Inner.Ans
def asking : (z : Inner) → Prog Below Below.Ans z.Ans
  | .inl (.h y) => call (Sum.inl (Redraw.Call.ask y))
  | z => call (Sum.inr z)
def drawn (p : PMF (List Bytes × Pair)) : Prog Below Below.Ans Pair :=
  (fun z : Option (List Bytes × Pair) => z.elim 0 Prod.snd) <$> call (Sum.inl (Redraw.Call.set p))
def after (up : (z : Inner) → Prog Q R z.Ans) (k : Holder) (x : Open) (mu : Bytes) (b : E.Block) (s : σ) (y : Pair) :
    Prog Q R (Vec 6 Fq × Option Held × σ) := do
  let o ← each 16 fun j => up (.inl (.h (x.cells k.pk.A mu (image k.pk.A y) j)))
  let a ← arm E (fun y => up (.inl (.h y))) b x.k k.s k.γ o
  (image k.pk.A y, ·, s) <$> keep (fun y => up (.inl (.h y))) k.s y o a
def setting (k : Holder) : Code Below.Ans Inner.Ans E.Block (Fin 8) Unit Unit where
  ora _ := asking
  hash _ y := asking (.inl (.h y))
  more := fresh C E
  split x b := image k.pk.A <$> drawn ((dither E x b).map ([], ·))
  opens x mu b s := drawn (listed E x b k.pk.A mu) >>= after E asking k x mu b s
  closes := locked C asking k.D
def kept (v : Bytes → Out) (k : Holder) (x : Open) (mu : Bytes) (b : E.Block) (y : Pair) : Option Held :=
  let o j := v (x.cells k.pk.A mu (image k.pk.A y) j); keepOf v k.s y o (armOf E v b x.k k.s k.γ o)
theorem yields_after {X : Type} {ev : Prog Q R δ → X} {up : (z : Inner) → Prog Q R z.Ans} {v : Bytes → Out}
    (h : ∀ y, Yields ev (up (.inl (.h y))) (v y)) (k x mu b) (s : σ) (y) :
    Yields ev (after E up k x mu b s y) (image k.pk.A y, kept E v k x mu b y, s) :=
  (Yields.each fun j => h (x.cells k.pk.A mu (image k.pk.A y) j)).bind ((yields_arm h E b x.k k.s k.γ _).bind ((yields_keep h k.s y _ _).map _))

abbrev Both := Inner ⊕ Bytes
abbrev Both.Ans : Both → Type := Two Inner.Ans fun _ => Out
abbrev Table := (z : Both) → z.Ans
def place : Inner → Both | .inl (.h y) => .inr y | z => .inl z
def back : (z : Inner) → (place z).Ans → z.Ans | .inl (.h _) => id | .inl (.hide ..) => id | .inr _ => id
def merged (g : Table) (z : Inner) : z.Ans := back z (g (place z))
def look (G : (z : Inner) → z.Ans) (T : Cover) : (z : Inner) → z.Ans | .inl (.h y) => seen G T y | z => G z
variable (g : Table) (new : Bool)
def low : (y : Below) → ℕ × Cover → PMF (y.Ans × ℕ × Cover)
  | .inr z, t => .pure (g (.inl z), t)
  | .inl (.ask y), t => .pure (seen (merged g) t.2 y, t)
  | .inl (.set p), t => if t.1 < C.tries ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal eCell then
      p.bind fun z => (unif (Fin z.1.length → Out)).map fun y => (some z, t.1 + 1, if new then write t.2 z.1 y else t.2)
    else .pure (none, t)
abbrev down (t : ℕ × Cover) (p : Prog Below Below.Ans α) : PMF (α × ℕ × Cover) := lawWith (low C g new) p t
theorem yields_ask (t z) : Yields (down (α := δ) C g new t) (asking z) (look (merged g) t.2 z) := fun k => by
  rcases z with (y | _) | _ <;> exact PMF.pure_bind ..
theorem yields_hash (t y) : Yields (down (α := δ) C g new t) (asking (.inl (.h y))) (seen (merged g) t.2 y) :=
  yields_ask C g new t _
theorem down_of {t} {p : Prog Below Below.Ans α} {a} (h : Yields (down (α := α) C g new t) p a) :
    down C g new t p = .pure (a, t) := (congrArg _ (bind_pure p).symm).trans (h pure)
theorem down_drawn {p : PMF (List Bytes × Pair)} (room : ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal eCell) {n : ℕ}
    (h : n < C.tries) (T : Cover) : down C g new (n, T) (drawn p) = p.bind fun z =>
      (unif (Fin z.1.length → Out)).map fun y => (z.2, n + 1, if new then write T z.1 y else T) := by
  refine (with_map ..).trans ((congrArg _ ((with_call ..).trans (if_pos ⟨h, room⟩))).trans ?_)
  simp only [PMF.map_bind, PMF.map_comp]; rfl
theorem down_split (p : PMF Pair) {n : ℕ} (h : n < C.tries) (T : Cover) :
    down C g new (n, T) (drawn (p.map ([], ·))) = p.map (·, n + 1, T) := by
  rw [down_drawn C g new (fun x => room_nil p x _) h, PMF.bind_map]
  refine congrArg p.bind (funext fun y => ?_)
  simp only [comp, write, ite_self]; exact PMF.map_const ..
theorem unif_put (T : Cover) (c : Fin 16 → Bytes) (F : Cover → α) :
    (unif (Fin ((List.finRange 16).map c).length → Out)).map (fun v => F (write T ((List.finRange 16).map c) v)) =
      values.map fun o => F (T.put c o) := by
  have e := congrArg (PMF.map F) (W.Chain.SetAt.unif_write T c)
  rw [PMF.map_comp, PMF.map_comp] at e
  rw [values, ← Lock.unif_each]; exact e
theorem down_listed {A : Mat} (G : Smooth A) (x b mu) {n : ℕ} (h : n < C.tries) (T : Cover) :
    down C g new (n, T) (drawn (listed E x b A mu)) = (dither E x b).bind fun y => values.map fun o =>
      (y, n + 1, if new then T.put (x.cells A mu (image A y)) o else T) := by
  rw [down_drawn C g new (room E x b G mu) h, listed, PMF.bind_map]
  exact congrArg _ (funext fun y => unif_put T _ fun T' => (y, n + 1, if new then T' else T))
theorem down_locked (D x h t) :
    down C g new t (locked C asking D x h) = (fixed (merged g) (locked C call D x h)).map (·, t) := by
  refine (congrArg (PMF.bind _) (funext fun sd => ?_)).trans (PMF.map_bind ..).symm
  let z (j : Fin 5) : Inner := .inr ⟨(x.τ, h.1), lockTag j x.l'⟩
  refine (Yields.each (α := LockMatrix) (fun j => yields_ask C g new t (z j)) _).trans (Eq.trans ?_
    (congrArg (PMF.map _) (Yields.each (α := LockMatrix) (fun j => Yields.call (merged g) (z j)) _)).symm)
  refine (congrArg (PMF.bind _) (funext fun y => ?_)).trans (PMF.map_bind ..).symm
  exact (PMF.pure_bind ..).trans (PMF.pure_map (·, t) (y, raised h.2.2 + merged g (.inl (.hide x.τ x.j sd)))).symm
theorem down_fresh (nb n t) : down C g new t (fresh C E nb n ()) =
    if n + nb < C.blocks then (each (nb + 1) fun _ => E.dist).map fun b => (some ((), List.ofFn b, ()), t) else .pure (none, t) := by
  unfold fresh; split_ifs <;> rfl
end Graupel.Proof.Sign.SetAt
