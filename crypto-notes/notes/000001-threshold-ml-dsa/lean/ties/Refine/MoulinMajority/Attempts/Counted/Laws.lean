import Common.Hops.Proof.ToolsHold
import Cost.Statement.Machine
import Quantum.Statement.Shadow
open Common.Hop
/-! # Laws of relays that draw nothing, and sizes of codes -/
noncomputable section
namespace Refine.Relays
open Classical Common Cost
open Cost.Data (code)
variable {α β σ I Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Layers with no private oracle -/
theorem aside_below (ν) (q : Prog Q R α) : aside (Z' := Empty) (V' := Nothing) ν (q.via fun y => call (R := Two R Nothing) (Sum.inl y)) = q := by
  have e (T) : (q.via fun y => call (R := Two R Nothing) (Sum.inl y)).serve (keeps ν) T = (·, T) <$> q := by
    induction q with
    | ret => rfl
    | draw l f ih => exact congrArg _ (funext ih)
    | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
  rw [aside, e]
  exact (Law.bind_assoc ..).trans (bind_pure q)
theorem run_below (ν) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) :
    aside (Z' := Empty) (V' := Nothing) ν ((p.serve (fun x s => (g x s).via fun y => call (R := Two R' Nothing) (Sum.inl y)) s).bind fun r => .ret r.1) =
      Prod.fst <$> p.serve g s := by
  rw [← Hop.via_serve, ← aside_below ν (Prod.fst <$> p.serve g s), Hop.via_map]; rfl
theorem serve_unit (g : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) :
    Prod.fst <$> p.serve (fun x (s : Unit) => (·, s) <$> g x) () = p.via g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask y k ih =>
    show Prod.fst <$> Prog.bind ((·, ()) <$> g y) _ = (g y).bind _
    rw [Law.map_bind, Law.map_eq, Law.bind_assoc]
    exact congrArg _ (funext fun v => ih v)
/-- The layer that answers each call by g. -/
def through (I α : Type) (g : (x : Q) → Prog Q' R' (R x)) : Layer I R α I R' α :=
  ⟨Unit, Empty, Nothing, (·.elim), fun i => pure (i, ()), fun z s => (·, s) <$> (g z).via fun y => call (Sum.inl y), fun a _ => pure a⟩
theorem through_run (g : (x : Q) → Prog Q' R' (R x)) (A : I → Prog Q R α) : (through I α g).run A = fun i => (A i).via g := by
  funext i
  rw [← serve_unit, ← run_below (·.elim)]
  refine congrArg (fun h => aside _ (((A i).serve h ()).bind fun r => .ret r.1)) (funext fun z => funext fun s => ?_)
  exact (Hop.via_map ..).symm

/-! ## Calls that are never made -/
theorem never_bind {c : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} (h : p.Calls c 0) (h' : ∀ a, (f a).Calls c 0) : (p.bind f).Calls c 0 := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => by simpa using ih r (by simpa using h.2 r)⟩
theorem never_serve {c : Q → Bool} {c' : Q' → Bool} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (hg : ∀ x s, c x = false → (g x s).Calls c' 0)
    {p : Prog Q R α} (h : p.Calls c 0) (s) : (p.serve g s).Calls c' 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact never_bind (hg x s (by simpa using h.1)) fun r => ih r.1 (by simpa using h.2 r.1) r.2
theorem none_serve {c : Q → Bool} {c' : Q' → Bool} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (hg : ∀ x s, c x = false → Law.Calls c' (g x s) 0)
    {p : Prog Q R α} (h : Law.Calls c p 0) (s) : Law.Calls c' (p.serve g s) 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih => exact calls_add (n := 0) (m := 0) (hg x s (by simpa using h.1)) fun r => ih r.1 (by simpa using h.2 r.1) r.2
theorem via_same {c : Q → Bool} {g : (x : Q) → Prog Q R (R x)} (hg : ∀ x, c x = false → g x = call x) {p : Prog Q R α} (h : p.Calls c 0) :
    p.via g = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x k ih =>
    show (g x).bind _ = _
    rw [hg x (by simpa using h.1)]
    exact congrArg (Prog.ask x) (funext fun r => ih r (by simpa using h.2 r))
theorem via_twice {Q'' : Type} {R'' : Q'' → Type} (g : (x : Q) → Prog Q' R' (R x)) (g' : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) :
    (p.via g).via g' = p.via fun x => (g x).via g' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind g' (g x) _).trans (congrArg _ (funext ih))
theorem leaves_under {P : α → Prop} (g : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R α} (h : Leaves P p) (s) :
    Leaves (fun r => P r.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (h r.1) r.2
theorem leaves_through {P : α → Prop} (g : (x : Q) → Prog Q' R' (R x)) {p : Prog Q R α} (h : Leaves P p) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r (h r)
theorem spends_leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : Law.Spends (fun _ => false) p 0 fun a _ => P a := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨le_rfl, fun r => ih r (h r)⟩

theorem ask_free {c : Q → Bool} {x : Q} {f : R x → Prog Q R α} (hx : (c x).toNat ≤ 0) (h : ∀ r, Law.Calls c (f r) 0) : Law.Calls c (Prog.ask x f) 0 :=
  ⟨hx, fun r => by simpa using h r⟩
theorem some_leaf {P P' : α → Prop} [∀ x, Nonempty (R x)] {p : Prog Q R α} (h : Law.Spends (fun _ => false) p 0 fun a _ => P a) (h' : Leaves P' p) :
    ∃ a, P a ∧ P' a := by
  induction p with
  | ret a => exact ⟨a, h, h'⟩
  | draw q k ih => obtain ⟨b, hb⟩ := q.support_nonempty; exact ih b (h b hb) (h' b)
  | ask x k ih => obtain ⟨r⟩ := (inferInstance : Nonempty (R x)); exact ih r (h.2 r) (h' r)

/-! ## A quantum attacker under a relay -/
section
open Quantum
variable {S : Regs} {o : Q → Bool} {o' : Q' → Bool} {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
theorem shadow_after (p : Prog Q R β) (k : β → Tree S Q R α) (ψ) : (after p k).shadow ψ = p.bind fun b => (k b).shadow ψ := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
theorem each_kept {s : σ} : ∀ {n : ℕ} {f : Fin n → Prog Q R β}, (∀ i, (f i).serve g s = (·, s) <$> (Prod.fst <$> (f i).serve g s)) →
    (each n f).serve g s = (·, s) <$> each n fun i => Prod.fst <$> (f i).serve g s
  | 0, _, _ => rfl
  | n + 1, f, h => by
    show ((f 0).bind fun a => (each n fun i => f i.succ).bind fun v => .ret (Fin.cons a v : Fin (n + 1) → β)).serve g s =
      ((Prod.fst <$> (f 0).serve g s).bind fun a => (each n fun i => Prod.fst <$> (f i.succ).serve g s).bind fun v => .ret (Fin.cons a v : Fin (n + 1) → β)).bind fun v => .ret (v, s)
    rw [Law.serve_bind, Law.bind_assoc]
    refine (congrArg (Prog.bind · _) (h 0)).trans ((Law.map_bind ..).trans (congrArg _ (funext fun a => ?_)))
    rw [Law.serve_bind, each_kept fun i => h i.succ, Law.map_bind, Law.bind_assoc]
    rfl
theorem plain_kept (hg : ∀ x s, o x → ∃ p, g x s = (·, s) <$> p ∧ Law.Plain o' p 1) {f : Prog Q R β} (h : Law.Plain o f 1) (s) :
    f.serve g s = (·, s) <$> (Prod.fst <$> f.serve g s) ∧ Law.Plain o' (Prod.fst <$> f.serve g s) 1 := by
  rcases f with a | ⟨_, _⟩ | ⟨x, k⟩
  · exact ⟨rfl, trivial⟩
  · exact h.elim
  obtain ⟨p, e, hp⟩ := hg x s h.1
  have ends (r) : ∃ a, k r = .ret a := by
    have := h.2.2 r
    rcases e : k r with a | ⟨_, _⟩ | ⟨y, j⟩ <;> rw [e] at this
    · exact ⟨a, rfl⟩
    · exact this.elim
    · exact absurd this.2.1 (by decide)
  choose a ha using ends
  obtain rfl : k = fun r => .ret (a r) := funext ha
  have e' : (Prog.ask x fun r => .ret (a r)).serve g s = p.bind fun r => .ret (a r, s) := by
    show (g x s).bind _ = _
    rw [e, Law.map_bind]; rfl
  rw [e']
  rcases p with b | ⟨_, _⟩ | ⟨y, j⟩
  · exact ⟨rfl, trivial⟩
  · exact hp.elim
  have ends (r) : ∃ a, j r = .ret a := by
    have := hp.2.2 r
    rcases e : j r with a | ⟨_, _⟩ | ⟨y, j⟩ <;> rw [e] at this
    · exact ⟨a, rfl⟩
    · exact this.elim
    · exact absurd this.2.1 (by decide)
  choose b hb using ends
  obtain rfl : j = fun r => .ret (b r) := funext hb
  exact ⟨rfl, hp.1, Nat.one_pos, fun _ => trivial⟩
theorem layer_kept {s : σ} {f : S.X → Prog Q R S.V} (h : ∀ x, (f x).serve g s = (·, s) <$> (Prod.fst <$> (f x).serve g s)) :
    (every f).serve g s = (·, s) <$> every fun x => Prod.fst <$> (f x).serve g s := by
  rw [every, every, Law.map_eq, Law.serve_bind, each_kept fun _ => h _, Law.map_bind, Law.map_eq, Law.map_bind]
  rfl
theorem caps_mono {ok} {t : Tree S Q R α} {q d n m : ℕ} (h : t.Caps o ok q d n) (l : n ≤ m) : t.Caps o ok q d m := by
  induction t generalizing q d n m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i) l⟩
  | layer s f k ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 l⟩
theorem caps_after {ok} {p : Prog Q R β} {k : β → Tree S Q R α} {q d c n : ℕ} (h : Law.Calls o p c) (h' : ∀ b, (k b).Caps o ok q d n) :
    (after p k).Caps o ok q d (c + n) := by
  induction p generalizing c with
  | ret a => exact caps_mono (h' a) (by omega)
  | draw l f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1.trans (by omega), fun r => caps_mono (ih r (h.2 r)) (by have := h.1; omega)⟩
theorem caps_serve (hg : ∀ x s, o x → ∃ p, g x s = (·, s) <$> p ∧ Law.Plain o' p 1) (w : ∀ x s, Law.Calls o' (g x s) (if o x then 1 else 2))
    {t : Tree S Q R α} {q d n m : ℕ} (h : t.Caps o (Law.Plain o · 1) q d n) (hm : Law.Calls (!o ·) t.skel m) (s) :
    (t.serve g (fun a _ => .ret a) s).Caps o' (Law.Plain o' · 1) q d (n + 2 * m) := by
  induction t generalizing q d n m s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) (hm b hb) s
  | ask x k ih =>
    refine caps_mono (caps_after (w x s) fun r => ih r.1 (h.2 r.1) (hm.2 r.1) r.2) ?_
    have a := h.1; have b := hm.1
    cases e : o x <;> simp [e] at a b ⊢ <;> omega
  | act j op k ih => exact ⟨h.1, fun i => ih i (h.2 i) (hm i (PMF.mem_support_uniformOfFintype i)) s⟩
  | layer l f k ih => exact ⟨fun x => (plain_kept hg (h.1 x) s).2, h.2.1, h.2.2.1, ih h.2.2.2 hm s⟩
end

/-! ## Sizes -/
theorem size_bytes (y : Bytes) : (code y).size ≤ 8 * y.length + 2 := by
  have e : Nat.ofDigits 256 (y.map Fin.val ++ [1]) < 2 ^ (8 * y.length + 1) := by
    induction y with
    | nil => decide
    | cons a y ih =>
      have := a.isLt
      rw [List.map_cons, List.cons_append, Nat.ofDigits_cons, List.length_cons, show 8 * (y.length + 1) + 1 = 8 * y.length + 1 + 8 by ring, pow_add]
      omega
  exact Nat.succ_le_succ (Nat.size_le.2 e)
theorem size_nat {n b : ℕ} (h : n < 2 ^ b) : (code n).size ≤ b + 1 := Nat.succ_le_succ (Nat.size_le.2 h)
theorem fits_two {B L t n : ℕ} {y : Bytes} (b : 8 * L + 256 ≤ B) (ht : t < 2 ^ 4) (hn : n < 2 ^ 128) (hy : y.length ≤ L) : (code (t, n, y)).size ≤ B := by
  have := size_nat ht; have := size_nat hn; have := size_bytes y
  show (code t).size + ((code n).size + (code y).size + 1) + 1 ≤ B
  omega
end Refine.Relays
