import MoulinUnaided.Proof.Whole.Channels.DrawTop
import MoulinUnaided.Proof.Whole.Channels.LateMark
import MoulinUnaided.Proof.Whole.Channels.LateSpec
open Common.Hop MoulinUnaided
noncomputable section
namespace Moulin.Proof.Mark
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Moulin.Proof.Late MoulinUnaided.Whole.Draws
open Moulin.Engine (Top Move World answer real)
open Common (Layer Game Nothing)
open Common.Hop (raise)
open Common.Hop (via_bind via_map via_serve)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β γ ι σ Z Z' Q Q' Q'' : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} {R' : Q' → Type}
  {R'' : Q'' → Type}

abbrev Left (V : Z → Type) := Prog (Empty ⊕ Z) (Two Nothing V)
theorem via_via (r : (x : Q) → Prog Q' R' (R x)) (r' : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R β) :
    (p.via r).via r' = p.via fun x => (r x).via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (Hop.via_bind ..).trans (congrArg (Prog.bind _) (funext ih))
theorem via_call (r : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x).via r = r x := bind_pure (r x)
theorem via_self (p : Prog Q R β) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem serve_still (g : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R β) (u : σ) :
    p.serve (fun x u => (·, u) <$> g x) u = (·, u) <$> p.via g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show ((·, u) <$> g x) >>= (fun r => (k r.1).serve _ r.2) = (·, u) <$> (g x >>= fun r => (k r).via g)
    simp only [bind_map_left, _root_.map_bind, ih]
theorem map_bind' {δ : Type} (f : γ → δ) (p : Prog Q R β) (g : β → Prog Q R γ) :
    (p >>= fun b => f <$> g b) = f <$> (p >>= g) := (_root_.map_bind f p g).symm
theorem marks_via {e : (x : Q) → Left V (R x)} {e' : (x : Q) → Keyed ι Unit V (R x)} (h : ∀ x, Marks (e x) (e' x))
    (p : Prog Q R β) : Marks (p.via e) (p.via e') := by
  induction p with
  | ret a => exact .ret a
  | draw q k ih => exact .fresh q ih
  | ask x k ih => exact (h x).bind ih
theorem marks_call (z : Z) : Marks (call (Sum.inr z) : Left V (V z)) (call (Sum.inr z) : Keyed ι Unit V (V z)) :=
  .ask z fun _ => .ret _

def Tw (eL : (x : Q) → Left V (R x)) (eK : (x : Q') → Keyed ι Unit V (R' x)) (p : Prog Q R β) (p' : Prog Q' R' β) : Prop :=
  Marks (p.via eL) (p'.via eK)
section
variable {eL : (x : Q) → Left V (R x)} {eK : (x : Q') → Keyed ι Unit V (R' x)}
theorem Tw.bind {p : Prog Q R β} {p' : Prog Q' R' β} (h : Tw eL eK p p') {f : β → Prog Q R γ} {f'}
    (hf : ∀ b, Tw eL eK (f b) (f' b)) : Tw eL eK (p >>= f) (p' >>= f') := by
  unfold Tw; rw [Hop.via_bind, Hop.via_bind]; exact Marks.bind h hf
theorem Tw.map {p : Prog Q R β} {p' : Prog Q' R' β} (h : Tw eL eK p p') (f : β → γ) : Tw eL eK (f <$> p) (f <$> p') :=
  h.bind fun _ => .ret _
theorem Tw.serve {Y : Type} {U : Y → Type} {h : (y : Y) → σ → Prog Q R (U y × σ)} {h' : (y : Y) → σ → Prog Q' R' (U y × σ)}
    (hh : ∀ y s, Tw eL eK (h y s) (h' y s)) (p : Prog Y U β) (s : σ) : Tw eL eK (p.serve h s) (p.serve h' s) := by
  unfold Tw; rw [Hop.via_serve, Hop.via_serve]; exact Marks.serve hh p s
theorem Tw.via {Y Y' : Type} {U : Y → Type} {U' : Y' → Type} {r : (y : Y) → Prog Q R (U y)} {r' : (y : Y') → Prog Q' R' (U' y)}
    {p : Prog Y U β} {p' : Prog Y' U' β} (h : Tw (fun y => (r y).via eL) (fun y => (r' y).via eK) p p') :
    Tw eL eK (p.via r) (p'.via r') := by unfold Tw; rw [via_via, via_via]; exact h
end

section
variable {eL : (z : Z) → Left V' (V z)} {eK : (z : Draw ι Unit ⊕ Z) → Keyed ι Unit V' (Two (fun _ => ℕ) V z)}
  (hd : ∀ d, eK (.inl d) = call (Sum.inl d)) (ho : ∀ z, Marks (eL z) (eK (.inr z)))
include ho in
theorem plain_marks (p : Prog Z V β) : Marks (p.via eL) ((plain p).via eK) := by
  rw [plain, via_via]; exact marks_via (fun z => via_call eK (.inr z) ▸ ho z) p
include hd
theorem under_marks (c : Option ι) (p : PMF β) {f : β → Left V' γ} {f'} (h : ∀ b, Marks (f b) (f' b)) :
    Marks (.draw p f) ((under (V := V) c p).via eK >>= f') := by
  cases c with
  | none => exact .fresh p h
  | some c =>
    show Marks _ ((eK (.inl _) >>= fun n => .ret (Whole.Draws.value p n)) >>= f')
    rw [hd]; exact .keyed p c () h
theorem apart_marks (p : PMF β) : ∀ n (c : Fin n → Option ι) {f : (Fin n → β) → Left V' γ} {f'}, (∀ b, Marks (f b) (f' b)) →
    Marks (.draw (each n fun _ => p) f) ((apart (V := V) n c p).via eK >>= f')
  | 0, _, _, _, h => .fresh _ h
  | n + 1, c, f, f', h => by
    refine .cut p (fun _ => each n fun _ => p) (fun a b => (Fin.cons a b : Fin (n + 1) → β)) ?_
    rw [apart, Hop.via_bind, LawfulMonad.bind_assoc]
    refine under_marks hd _ p fun a => ?_
    rw [Hop.via_bind, LawfulMonad.bind_assoc]
    exact apart_marks p n _ fun b => h _
theorem coined_marks (c : Option ι) {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → σ → Keyed ι Unit V (R x × σ)}
    (hh : ∀ x s, Marks ((h x s).via eL) ((h' x s).via eK)) (p : Coin.Prog Q R β) (s : σ) :
    Marks (((ofCoins p).serve h s).via eL) ((coined c h' p s).via eK) := by
  induction p generalizing s with
  | ret a => exact .ret _
  | coin n k ih => rw [coined, Hop.via_bind]; exact under_marks hd c _ fun i => ih i s
  | ask x k ih =>
    rw [coined, Hop.via_bind]
    exact Hop.via_bind eL (h x s) _ ▸ (hh x s).bind fun r => ih r.1 r.2
end
section
variable {eL : (z : Ora) → Left V' z.Ans} {eK : (z : Draw ι Unit ⊕ Ora) → Keyed ι Unit V' (Two (fun _ => ℕ) Ora.Ans z)}
  (hd : ∀ d, eK (.inl d) = call (Sum.inl d)) (ho : ∀ z, Marks (eL z) (eK (.inr z)))
include hd ho
theorem enter_marks (c : Party G → Option ι) (rid e s) : Marks ((Join.enter rid e s).via eL) ((enter c rid e s).via eK) := by
  unfold enter
  split
  · rename_i P home no K e'
    unfold Join.enter
    split_ifs
    · simp only [e', Hop.via_bind]
      refine (plain_marks ho _).bind fun A => .fresh _ fun π => ?_
      exact apart_marks hd _ _ _ fun _ => .ret _
    · exact .ret _
  · exact plain_marks ho _
end

variable (k : Kit G)
theorem fresh_marks (p : Left V β) : Marks p (plain (raise p) : Keyed ι Unit V β) := by
  induction p with
  | ret a => exact .ret a
  | draw q k ih => exact .fresh q ih
  | ask x k ih =>
    cases x with
    | inl e => exact e.elim
    | inr z => exact .ask z ih
end Moulin.Proof.Mark
