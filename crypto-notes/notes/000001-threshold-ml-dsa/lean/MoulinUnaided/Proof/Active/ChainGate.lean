import MoulinUnaided.Statement.Crossed
import MoulinUnaided.Proof.KeyChain.Top
/-! # Programs behind the gate of sides, beside two hosts -/
noncomputable section
namespace MoulinUnaided.Crossed
open Classical Function Common Common.Channels Suite Many
open Exchanges (leaves_first)
open KeyChain (Plan Context Inner InnerAns Below)

section
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem le_draw {p : Prog Q R Prop} (d : PMF β) {q : β → Prog Q R Prop} (h : ∀ b, p.Le (q b)) : p.Le (.draw d q) := fun σ H s => by
  simp only [lawWith, PMF.toOuterMeasure_bind_apply]
  refine le_of_eq_of_le ?_ (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h b σ H s) _)
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem le_sure {q : Prog Q R Prop} (l : Leaves id q) (p : Prog Q R Prop) : p.Le q := by
  refine (le_true p).trans ?_
  induction q with
  | ret a => exact .ret fun _ => l
  | draw d k ih => exact le_draw d fun b => ih b (l b)
  | ask x k ih => exact Prog.Le.ret_bind (p := call x) fun r => ih r (l r)
/-- Until the first run is lost or the second is won, the second host follows the first. -/
theorem until_end {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} {Rel : σ → τ → Prop}
    {Lost : σ → Prop} {Won φ : τ → Prop} (lost : ∀ x s, Lost s → Leaves (Lost ·.2) (h x s)) (won : ∀ x t, Won t → Leaves (Won ·.2) (h' x t))
    (step : ∀ x s t, Rel s t → Leaves (Lost ·.2) (h x s) ∨ Half (fun r r' => Won r'.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x t))
    (fin : ∀ s t, Rel s t → ¬ Lost s → φ t) (D : Prog Q R Prop) {s t} (g : Rel s t) :
    ((D.serve h s).bind fun r => .ret (r.1 ∧ ¬ Lost r.2)).Le ((D.serve h' t).bind fun r => .ret (r.1 ∧ φ r.2 ∨ Won r.2)) := by
  induction D generalizing s t with
  | ret => exact .ret fun a => .inl ⟨a.1, fin _ _ g a.2⟩
  | draw d k ih => exact .draw d fun b => ih b g
  | ask y k ih =>
    simp only [Prog.serve, Prog.bind_assoc]
    rcases step y s t g with l | c
    · rw [← Prog.bind_assoc]
      exact (Prog.Never.bind ((l.bind fun r l => Leaves.serve h lost (k r.1) _ l).mono fun _ l => .ret fun a => a.2 l)).le _
    · refine c _ _ fun r r' e => e.elim (fun w => le_sure ((Leaves.serve h' won _ _ w).bind fun _ w => by exact Or.inr w) _) fun ⟨e, g'⟩ => e ▸ ih _ g'
end

variable {O K₀ K X Y Z α τ τ' : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} (party : Fin σ.U → π.Id) [Inhabited Y]
abbrev Outer (π : Plan) (κ : Capsule K₀) (σ : Slots) (O Z : Type) := (O ⊕ Asks π κ σ Z) ⊕ Bool × π.H
abbrev OuterAns (π : Plan) (κ : Capsule K₀) (σ : Slots) (RO : O → Type) (Z K Y : Type) : Outer π κ σ O Z → Type :=
  Two (Two RO (Asks.Ans π κ σ Z K)) fun _ => Y
abbrev Holds (π : Plan) (κ : Capsule K₀) (σ : Slots) := Side π → Option (Held κ σ)
def through (h : Below κ σ RO Z K (Use π κ σ) Y τ) (y : Outer π κ σ O Z) (u : (Holds π κ σ × Prop) × τ) :
    Prog O RO (OuterAns π κ σ RO Z K Y y × (Holds π κ σ × Prop) × τ) := (fun r => (r.1.1, r.1.2, r.2)) <$> (gate party y u.1).serve h u.2
theorem gated_serve (D : Reader π κ σ O RO Z K Y) (h : Below κ σ RO Z K (Use π κ σ) Y τ) (s : τ) : Prod.fst <$> (gated party D).serve h s =
    (D.serve (through party h) ((fun _ => none, False), s)).bind fun r => .ret (r.1 ∧ ¬ r.2.1.2) := by
  rw [gated, serve_map, serve_serve_pair]
  simp only [Functor.map_map]; rfl
variable {party}
theorem gate_cases (T : Holds π κ σ × Prop) (b : Bool) (x : π.H) :
    gate (RO := RO) (Z := Z) (K := K) (Y := Y) party (.inr (b, x)) T = pure (default, T.1, True) ∨
    ∃ k p, π.root x = some k ∧ T.1 (k.1, b) = some p ∧ gate (RO := RO) (Z := Z) (K := K) (Y := Y) party (.inr (b, x)) T =
      .ask (.inr ((k.1, b), p, k.2, x)) fun y => .ret (y, T) := by
  rcases e : π.root x with _ | k
  · exact .inl (by simp only [gate, e, Option.bind_none])
  rcases e' : T.1 (k.1, b) with _ | p
  · exact .inl (by simp only [gate, e, e', Option.bind_some, Option.map_none])
  · exact .inr ⟨k, p, rfl, e', by simp only [gate, e, e', Option.bind_some, Option.map_some]⟩
theorem stays {h : Below κ σ RO Z K (Use π κ σ) Y τ} (y) (u) (l : u.1.2) : Leaves (·.2.1.2) (through party h y u) := by
  refine .map _ (leaves_first (P := fun r : _ × Holds π κ σ × Prop => r.2.2) ?_ _ _)
  rcases y with (_ | _ | ⟨_, _, _, _⟩) | ⟨b, x⟩
  exacts [fun _ => l, fun _ => l, by simp only [gate]; split_ifs; exacts [fun _ => l, l], by
    rcases gate_cases (RO := RO) (Z := Z) (K := K) (Y := Y) (party := party) u.1 b x with e | ⟨_, _, -, -, e⟩ <;> rw [e]
    exacts [trivial, fun _ => l]]
omit [Inhabited Y] in
theorem ask_through {β γ : Type} {h : Below κ σ RO Z K (Use π κ σ) Y τ} (z) (f : InnerAns κ σ RO Z K (Use π κ σ) Y z → β × γ) (s) :
    (fun r => (r.1.1, r.1.2, r.2)) <$> (Prog.ask z fun y => .ret (f y)).serve h s = (fun r => ((f r.1).1, (f r.1).2, r.2)) <$> h z s := by
  simp only [Prog.serve, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
variable (party) in
/-- The side holds the ciphertext of its slot, and its hosts are those of the pair. -/
def Fits (ct : Fin σ.n → κ.CT) (s : Side π) (p : Held κ σ) : Prop :=
  p.from s.2 = ct p.slot ∧ party p.host = s.owner ∧ party (σ.host p.slot) = s.peer.owner
omit [Inhabited Y] in
theorem Free.fits {T : Holds π κ σ} {s a u} (f : Free party T s a u) (ct : Fin σ.n → κ.CT) (c : κ.CT) : Fits party ct s (held s a u (ct a) c) :=
  ⟨by rcases s with ⟨_, _ | _⟩ <;> rfl, f.2.1, f.2.2.1⟩
omit [Inhabited Y] in
theorem held_get {T : Holds π κ σ} {s t q p} (e : update T s (some q) t = some p) : t = s ∧ p = q ∨ t ≠ s ∧ T t = some p := by
  by_cases c : t = s
  · subst c; exact .inl ⟨rfl, by simpa using e.symm⟩
  · exact .inr ⟨c, (update_of_ne c ..).symm.trans e⟩
/-- The host shows the ciphertexts `ct`. -/
def Shows (ct : Fin σ.n → κ.CT) (h : Below κ σ RO Z K (Use π κ σ) Y τ) : Prop := ∀ a s, h (.inl (.inr (.send a))) s = pure (ct a, s)
theorem through_start {ct} {h : Below κ σ RO Z K (Use π κ σ) Y τ} (sh : Shows ct h) (s a u c v) :
    through party h (.inl (.inr (.inr (s, a, u, c)))) v =
      .ret ((), if Free party v.1.1 s a u then (update v.1.1 s (held s a u (ct a) c), v.1.2) else v.1, v.2) := by
  simp only [through, gate]; split_ifs
  · rw [ask_through, sh a]; rfl
  · rfl
theorem gated_le {ct} {h : Below κ σ RO Z K (Use π κ σ) Y τ} {h' : Below κ σ RO Z K (Use π κ σ) Y τ'} {Rel : τ → τ' → Prop}
    (sh : Shows ct h) (sh' : Shows ct h')
    (side : ∀ y s s', Rel s s' → Half (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h (.inl y) s) (h' (.inl y) s'))
    (use : ∀ k p d x s s', Fits party ct k p → Rel s s' →
      Half (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h (.inr (k, p, d, x)) s) (h' (.inr (k, p, d, x)) s'))
    (D : Reader π κ σ O RO Z K Y) {s s'} (g : Rel s s') :
    (Prod.fst <$> (gated party D).serve h s).Le (Prod.fst <$> (gated party D).serve h' s') := by
  rw [gated_serve, gated_serve]
  refine (until_end (h' := through party h') (Lost := fun u : (Holds π κ σ × Prop) × τ => u.1.2) (Won := fun _ => False)
    (Rel := fun u (v : (Holds π κ σ × Prop) × τ') => u.1 = v.1 ∧ (∀ k p, u.1.1 k = some p → Fits party ct k p) ∧ Rel u.2 v.2)
    (φ := fun v => ¬ v.1.2) stays (fun _ _ => False.elim) ?_ (fun u v g l => g.1 ▸ l) D (s := ((fun _ => none, False), s)) (t := ((fun _ => none, False), s'))
    ⟨rfl, fun _ _ e => (nomatch e), g⟩).trans
    (Prog.Le.bind fun _ => .ret fun a => a.resolve_right id)
  rintro y ⟨T, s⟩ ⟨_, s'⟩ ⟨rfl, A, g⟩
  rcases y with (y | y | ⟨k, a, u, c⟩) | ⟨b, x⟩
  · simp only [through, gate, ask_through]; exact .inr ((side (.inl y) _ _ g).map fun _ _ e => .inr ⟨e.1, rfl, A, e.2⟩)
  · simp only [through, gate, ask_through]; exact .inr ((side (.inr y) _ _ g).map fun _ _ e => .inr ⟨e.1, rfl, A, e.2⟩)
  · rw [through_start sh, through_start sh']
    refine .inr (.ret (.inr ⟨rfl, rfl, fun t p e => ?_, g⟩))
    dsimp only at e; split_ifs at e with f
    · rcases held_get e with ⟨rfl, rfl⟩ | ⟨-, e⟩; exacts [f.fits ct c, A _ _ e]
    · exact A _ _ e
  · unfold through
    rcases gate_cases (RO := RO) (Z := Z) (K := K) (Y := Y) (party := party) T b x with e | ⟨k, p, -, e', e⟩ <;> rw [e]
    · exact .inl trivial
    · simp only [ask_through]; exact .inr ((use _ _ _ x _ _ (A _ _ e') g).map fun _ _ e => .inr ⟨e.1, rfl, A, e.2⟩)
end MoulinUnaided.Crossed
