import Graupel.LockHides.Proof.Layer
import Graupel.Proof.SignLabelTie
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign.Labels
open Classical Function Common
open Graupel.Lock (fixed_serve)
variable {X Y S Q Q' α : Type} {R : Q → Type}

structure Plan (X S : Type) (P : X → Prop) (ε : ℝ) where
  (w n : ℕ) (p : PMF S) (pts : S → Fin n → X) (few : n ≤ w + 1) (inj : ∀ s, Injective (pts s)) (inside : ∀ s i, P (pts s i))
  rare : ∀ x, p.map (fun s => ∃ i, pts s i = x) True ≤ .ofReal ε
inductive Act (Y S : Type) (P : X → Prop) (ε : ℝ)
  | ask (x : X) | side (x : X) (h : ¬ P x) | put (x : X) (y : Y) (h : ¬ P x) | count | set (a : Plan X S P ε)
variable {P : X → Prop} {ε : ℝ}
abbrev Act.Reply : Act Y S P ε → Type
  | ask _ => Y | side .. => Y | put .. => Unit | count => ℕ | set a => Option (S × (Fin a.n → Y))
def Act.isAsk : Act Y S P ε → Bool | ask _ => true | _ => false
abbrev Sheet (X Y : Type) := ℕ × (X → Option Y)
def peek (U : X → Option Y) (other : X → Prog Q R Y) (x : X) : Prog Q R Y := (U x).elim (other x) pure
def look (G : X → Y) (U : X → Option Y) (x : X) : Y := (U x).getD (G x)
def paint {n : ℕ} (U : X → Option Y) (pts : Fin n → X) (y : Fin n → Y) (x : X) : Option Y :=
  if h : ∃ i, pts i = x then some (y h.choose) else U x
theorem paint_at {n : ℕ} (U : X → Option Y) {pts : Fin n → X} (inj : Injective pts) (y : Fin n → Y) (i : Fin n) :
    paint U pts y (pts i) = some (y i) := by
  have h : ∃ j, pts j = pts i := ⟨i, rfl⟩
  rw [paint, dif_pos h, inj h.choose_spec]
theorem paint_off {n : ℕ} (U : X → Option Y) {pts : Fin n → X} (y : Fin n → Y) {x : X} (h : ∀ i, pts i ≠ x) :
    paint U pts y x = U x := dif_neg fun ⟨i, e⟩ => h i e
theorem paint_one (U : X → Option Y) (x : X) (y : Fin 1 → Y) : paint U (fun _ => x) y = update U x (some (y 0)) := by
  funext z
  by_cases e : z = x
  · subst e; rw [update_self]; exact paint_at U (pts := fun _ => z) (fun _ _ _ => Subsingleton.elim _ _) y 0
  · rw [update_of_ne e, paint_off U y fun _ u => e u.symm]
theorem write_paint (U : X → Option Y) (l : List X) (nd : l.Nodup) (y : Fin l.length → Y) :
    Redraw.write U l y = paint U l.get y := by
  induction l generalizing U with
  | nil => exact funext fun x => (paint_off U y fun i => i.elim0).symm
  | cons a l ih =>
    have ⟨out, nd'⟩ := List.nodup_cons.1 nd
    funext x
    rw [Redraw.write, ih _ nd']
    by_cases h : ∃ i, l.get i = x
    · obtain ⟨i, rfl⟩ := h
      exact (paint_at _ (List.nodup_iff_injective_get.1 nd') _ i).trans
        (paint_at U (List.nodup_iff_injective_get.1 nd) y i.succ).symm
    · rw [paint_off _ _ fun i e => h ⟨i, e⟩]
      by_cases e : x = a
      · subst e; rw [update_self]; exact (paint_at U (List.nodup_iff_injective_get.1 nd) y 0).symm
      · rw [update_of_ne e, paint_off U y (Fin.cases (fun u => e u.symm) fun i u => h ⟨i, u⟩)]
theorem fixed_peek {g : (x : Q) → R x} {other : X → Prog Q R Y} {G : X → Y} {x : X} (h : fixed g (other x) = .pure (G x))
    (U : X → Option Y) : fixed g (peek U other x) = .pure (look G U x) := by
  unfold peek look; cases U x; exacts [h, rfl]

variable [Fintype Y] [Nonempty Y] (m : ℕ) (new : Bool)
def wide : (a : Act Y S P ε) → Sheet X Y → Prog X (fun _ => Y) (a.Reply × Sheet X Y)
  | .ask x, s | .side x _, s => (·, s) <$> peek s.2 call x
  | .put x y _, s => pure ((), s.1, update s.2 x (some y))
  | .count, s => pure (s.1, s)
  | .set a, s => if s.1 + a.w < m then sample a.p >>= fun z =>
        if new then (fun y => (some (z, y), s.1 + a.w + 1, paint s.2 (a.pts z) y)) <$> sample (unif _)
        else (fun y => (some (z, y), s.1 + a.w + 1, s.2)) <$> each a.n fun i => peek s.2 call (a.pts z i)
      else pure (none, s)
def lawOf (G : X → Y) : (a : Act Y S P ε) → Sheet X Y → PMF (a.Reply × Sheet X Y)
  | .ask x, s | .side x _, s => .pure (look G s.2 x, s)
  | .put x y _, s => .pure ((), s.1, update s.2 x (some y))
  | .count, s => .pure (s.1, s)
  | .set a, s => if s.1 + a.w < m then a.p.bind fun z => (unif (Fin a.n → Y)).map fun y =>
        if new then (some (z, y), s.1 + a.w + 1, paint s.2 (a.pts z) y)
        else (some (z, fun i => look G s.2 (a.pts z i)), s.1 + a.w + 1, s.2)
      else .pure (none, s)
theorem fixed_wide (G : X → Y) (a : Act Y S P ε) (s : Sheet X Y) : fixed G (wide m new a s) = lawOf m new G a s := by
  have one (x : X) : fixed G (peek s.2 call x) = .pure (look G s.2 x) := fixed_peek rfl _
  cases a with
  | ask x => rw [wide, fixed_map, one, PMF.pure_map, lawOf]
  | side x => rw [wide, fixed_map, one, PMF.pure_map, lawOf]
  | put => rfl
  | count => rfl
  | set a =>
    rw [wide, lawOf]
    split_ifs with h e
    · simp only [fixed_bind, fixed_sample, fixed_map]
    · simp only [fixed_bind, fixed_sample, fixed_map, fixed_each, one, Lock.each_pmf_pure, PMF.pure_map]
      exact congrArg _ (funext fun z => (PMF.map_const ..).symm)
    · rfl
def staged (code : (x : Q) → Prog (Act Y S P ε) Act.Reply (R x)) : Game Unit R Bool :=
  .on (fun _ : X => unif Y) (pure ((), 0, fun _ => none)) (fun x => (code x).serve (wide m new)) fun b _ => pure b
theorem fixed_staged (G : X → Y) (p : Prog (Act Y S P ε) Act.Reply α) (s : Sheet X Y) :
    fixed G (p.serve (wide m new) s) = lawWith (lawOf m new G) p s := by
  rw [fixed_serve]; simp only [fixed_wide]

abbrev Low (X Y S : Type) := Prog (Redraw.Call X S ⊕ X) (Two (Redraw.Call.Reply Y) fun _ => Y)
def askLow (x : X) : Low X Y S Y := call (Sum.inl (Redraw.Call.ask x))
def askSide (x : X) : Low X Y S Y := call (Sum.inr x)
def Plan.listed (a : Plan X S P ε) : PMF (List X × S) := a.p.map fun z => (List.ofFn (a.pts z), z)
def relay : (a : Act Y S P ε) → Sheet X Y → Low X Y S (a.Reply × Sheet X Y)
  | .ask x, s => (·, s) <$> if P x then askLow x else peek s.2 askSide x
  | .side x _, s => (·, s) <$> peek s.2 askSide x
  | .put x y _, s => pure ((), s.1, update s.2 x (some y))
  | .count, s => pure (s.1, s)
  | .set a, s => if s.1 + a.w < m then .ask (.inl (.set a.listed)) fun
        | some z => (fun y => (some (z.2, y), s.1 + a.w + 1, s.2)) <$> each a.n fun i => askLow (a.pts z.2 i)
        | none => pure (none, s)
      else pure (none, s)
def above (code : (x : Q) → Prog (Act Y S P ε) Act.Reply (R x)) :
    Layer Unit R Bool Unit (Redraw.Call.Reply (X := X) (S := S) Y) Bool :=
  ⟨Sheet X Y, X, fun _ => Y, fun _ => unif Y, fun _ => pure ((), 0, fun _ => none), fun x => (code x).serve (relay m),
    fun b _ => pure b⟩
end Graupel.Proof.Sign.Labels
