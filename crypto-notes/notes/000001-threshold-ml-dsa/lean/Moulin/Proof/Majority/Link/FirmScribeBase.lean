import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.EndLeaves
import MoulinUnaided.Proof.Majority.Field
open Common Common.Hop
noncomputable section
namespace Moulin.Proof.Real.Firm.Scribe
open Classical Shared.Games Common MoulinUnaided.Box
open Common (Layer Nothing Game)
open Common.Hop (play)
open scoped ENNReal
variable {I I' Q Q' Z α α' β σ τ N : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

def Sure (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Sure P (k b)
  | .ask _ k => ∀ b, Sure P (k b)
namespace Sure
variable {P : α → Prop} {P' : β → Prop}
theorem pure {a : α} (h : P a) : Sure P (Pure.pure a : Prog Q R α) := h
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Sure P p) (hf : ∀ a, P a → Sure P' (f a)) : Sure P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact fun b => ih b (h b)
theorem of {p : Prog Q R α} (h : Yields P p) : Sure P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem all {p : Prog Q R α} (h : ∀ a, P a) : Sure P p := of (.all h)
theorem any {p : Prog Q R α} {f : α → Prog Q R β} (hf : ∀ a, Sure P' (f a)) : Sure P' (p >>= f) :=
  (all fun _ => trivial).bind fun a _ => hf a
theorem map {p : Prog Q R α} {f : α → β} (h : Sure (fun a => P' (f a)) p) : Sure P' (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ y => y
theorem mono {P₂ : α → Prop} {p : Prog Q R α} (h : Sure P p) (m : ∀ a, P a → P₂ a) : Sure P₂ p := by
  rw [← bind_pure p]; exact h.bind m
theorem and {P₂ : α → Prop} {p : Prog Q R α} (h : Sure P p) (h' : Sure P₂ p) : Sure (fun a => P a ∧ P₂ a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b m => ih b (h b m) (h' b m)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem sample {p : PMF α} (h : ∀ a ∈ p.support, P a) : Sure P (Common.sample p : Prog Q R α) := h
theorem fixed {p : Prog Q R α} (h : Sure P p) (g : (x : Q) → R x) : ∀ a ∈ (Common.fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; rw [(PMF.mem_support_pure_iff ..).1 hb]; exact h
  | draw q k ih => intro b hb; obtain ⟨c, m, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c (h c m) b hc
  | ask x k ih => exact ih _ (h _)
end Sure
def Only (q : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only q (k b)
  | .ask x k => q x ∧ ∀ b, Only q (k b)
namespace Only
variable {q : Q → Prop}
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Only q p) (hf : ∀ a, Only q (f a)) : Only q (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem map {p : Prog Q R α} {f : α → β} (h : Only q p) : Only q (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => trivial
theorem call {x : Q} (h : q x) : Only q (Common.call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem sample {p : PMF α} : Only q (Common.sample p : Prog Q R _) := fun _ => trivial
theorem keeps {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {J : σ → Prop} (hh : ∀ x s, q x → J s → Sure (fun r => J r.2) (h x s))
    {P : α → Prop} {p : Prog Q R α} (hp : Only q p) (hy : Yields P p) : ∀ s, J s → Sure (fun r => P r.1 ∧ J r.2) (p.serve h s) := by
  induction p with
  | ret a => exact fun _ j => ⟨hy, j⟩
  | draw μ k ih => exact fun s j b _ => ih b (hp b) (hy b) s j
  | ask x k ih => exact fun s j => (hh x s hp.1 j).bind fun r j' => ih r.1 (hp.2 _) (hy _) r.2 j'
theorem serve {q' : Q' → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, q x → Only q' (h x s))
    {p : Prog Q R α} (hp : Only q p) : ∀ s, Only q' (p.serve h s) := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw μ k ih => exact fun s b => ih b (hp b) s
  | ask x k ih => exact fun s => (hh x s hp.1).bind fun r => ih r.1 (hp.2 _) r.2
end Only

theorem serve_map (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := Law.serve_bind p _ s
theorem serve_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := Law.serve_bind p f s
theorem serve_call (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s : σ) : (call x).serve h s = h x s := bind_pure (h x s)
theorem serve_onto {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} {π : τ → σ}
    (e : ∀ x z, h x (π z) = (fun r => (r.1, π r.2)) <$> h' x z) (p : Prog Q R α) (z : τ) :
    p.serve h (π z) = (fun r => (r.1, π r.2)) <$> p.serve h' z := by
  induction p generalizing z with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b z)
  | ask x k ih =>
    show h x (π z) >>= _ = _ <$> (h' x z >>= _)
    rw [e, bind_map_left, _root_.map_bind]
    exact bind_congr fun r => ih r.1 r.2
theorem play_onto {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {π : τ → σ}
    (e : ∀ x z, h x (π z) = (fun r => (r.1, π r.2)) <$> h' x z) (f : Prog Z V (I × τ)) (l : α → σ → Prog Z V β) (A) :
    play ((fun y => (y.1, π y.2)) <$> f) h l A = play f h' (fun a z => l a (π z)) A := by
  simp only [play, bind_map_left, serve_onto e]
def bare (h : (x : Q) → σ → Prog Z V (R x × σ)) : (x : Q ⊕ Empty) → σ → Prog Z V (Two R Nothing x × σ)
  | .inl x, s => h x s | .inr e, _ => e.elim
theorem serve_aside (h : (x : Q) → σ → Prog Z V (R x × σ)) (ν) (p : Prog (Q ⊕ Empty) (Two R Nothing) α) (s : σ) (T) :
    (Prod.fst <$> p.serve (keeps ν) T).serve h s = p.serve (bare h) s := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with x | e
    · exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
    · exact e.elim
theorem play_layer (ν) (first : I' → Prog (Q' ⊕ Empty) (Two R' Nothing) (I × σ))
    (host : (x : Q) → σ → Prog (Q' ⊕ Empty) (Two R' Nothing) (R x × σ)) (f : Prog Z V (I' × τ))
    (h : (x : Q') → τ → Prog Z V (R' x × τ)) (l : α → τ → Prog Z V β) (A : I → Prog Q R α) :
    play f h l (Layer.run (R' := R') ⟨σ, Empty, Nothing, ν, first, host, fun b _ => pure b⟩ A) =
      play (f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (first y.1).serve (bare h) y.2) (Law.nest host (bare h))
        (fun a z => l a z.2) A := by
  simp only [play, Layer.run, aside, serve_aside]
  simp only [serve_bind, LawfulMonad.bind_assoc, bind_map_left, Law.serve_serve]
  rfl
theorem serve_via (h : (x : Q') → σ → Prog Z V (R' x × σ)) (t : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (s : σ) :
    (p.via t).serve h s = p.serve (fun x s => (t x).serve h s) s := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact (serve_bind h (t x) _ s).trans (bind_congr fun r => ih r.1 r.2)

variable (lk : Q) (note : (x : Q) → R lk → R x → N → N)
def writes (x : Q) (n : N) : Prog Q R (R x × N) := call lk >>= fun v => (fun r => (r, note x v r n)) <$> call x
def scribed (n : N) (A : I → Prog Q R α) (i : I) : Prog Q R (α × N) := (A i).serve (writes lk note) n
variable {lk note} {h : (x : Q) → σ → Prog Z V (R x × σ)} {see : σ → R lk} (hl : ∀ s, h lk s = pure (see s, s))
def both (h : (x : Q) → σ → Prog Z V (R x × σ)) (see : σ → R lk) (note : (x : Q) → R lk → R x → N → N) (x : Q) (z : σ × N) :
    Prog Z V (R x × σ × N) := (fun r => (r.1, r.2, note x (see z.1) r.1 z.2)) <$> h x z.1
include hl in
theorem serve_scribe (p : Prog Q R α) (n : N) (s : σ) : (p.serve (writes lk note) n).serve h s =
    (fun r => ((r.1, r.2.2), r.2.1)) <$> p.serve (both h see note) (s, n) := by
  induction p generalizing s n with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b n s)
  | ask x k ih =>
    show (writes lk note x n >>= _).serve h s = _ <$> (both h see note x (s, n) >>= _)
    simp only [writes, both, serve_bind, serve_call, hl, pure_bind, serve_map, bind_map_left, _root_.map_bind, ih]
theorem serve_keeps {J : σ × N → Prop} (hJ : ∀ x z, J z → Sure (fun r => J r.2) (both h see note x z)) (p : Prog Q R α) :
    ∀ z, J z → Sure (fun r => J r.2) (p.serve (both h see note) z) := by
  induction p with
  | ret a => exact fun _ j => j
  | draw μ k ih => exact fun s j b _ => ih b s j
  | ask x k ih => exact fun s j => (hJ x s j).bind fun r j' => ih r.1 r.2 j'
theorem on_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {f' : Prog Z V (I' × τ)} {h h' l l' A A'}
    (e : ∀ g, fixed g (play (R := R) (α := α) f h l A) true ≤ fixed g (play (R := R') (α := α') f' h' l' A') true) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A' := by
  have := lazy_le ν _ (play f' h' l' A') (pure false) 1 0 fun g => (e g).trans (by simp)
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (this.trans (le_of_eq ?_))
  rw [show lazy ν (pure false : Prog Z V Bool) (fun _ => none) = PMF.pure false from rfl]
  simp
include hl in
theorem compare {J : σ × N → Prop} (hJ : ∀ x z, J z → Sure (fun r => J r.2) (both h see note x z)) (n : N)
    {f : Prog Z V (I × σ)} (hf : Sure (fun y => J (y.2, n)) f) (l : α → σ → Prog Z V Bool) (l' : α × N → σ → Prog Z V Bool)
    (A : I → Prog Q R α) (g) : let x := fixed g (play f h l' (scribed lk note n A)) true; let y := fixed g (play f h l A) true
    ((∀ a z, J z → fixed g (l' (a, z.2) z.1) true ≤ fixed g (l a z.1) true) → x ≤ y) ∧
    ((∀ a z, J z → fixed g (l a z.1) true ≤ fixed g (l' (a, z.2) z.1) true) → y ≤ x) := by
  have e (p : Prog Q R α) (s : σ) := serve_onto (h := h) (h' := both h see note) (π := Prod.fst)
    (fun x z => by rw [both, Functor.map_map]; exact (id_map _).symm) p (s, n)
  simp only [play, scribed, serve_scribe hl]
  simp only [e, bind_map_left, MoulinUnaided.Box.fixed_bind, bind_true]
  exact ⟨fun m => mean_mono _ fun y hy => mean_mono _ fun r hr => m _ _ ((serve_keeps hJ _ _ (hf.fixed g y hy)).fixed g r hr),
    fun m => mean_mono _ fun y hy => mean_mono _ fun r hr => m _ _ ((serve_keeps hJ _ _ (hf.fixed g y hy)).fixed g r hr)⟩
end Moulin.Proof.Real.Firm.Scribe
