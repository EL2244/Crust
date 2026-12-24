import MoulinUnaided.Statement.KeyChain
import MoulinUnaided.Proof.WireKeys.Started
/-! # Programs behind the gate, beside two hosts -/
noncomputable section
namespace MoulinUnaided.KeyChain
open Classical Function Common Common.Channels Suite Many
open Exchanges (leaves_first)
variable {O K₀ K X Y Z α τ τ' : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} (party : Fin σ.U → π.Id) [Inhabited Y]

abbrev Outer (π : Plan) (κ : Capsule K₀) (σ : Slots) (O Z X : Type) := (O ⊕ Asks π κ σ Z) ⊕ π.H × X
abbrev OuterAns (π : Plan) (κ : Capsule K₀) (σ : Slots) (RO : O → Type) (Z K X Y : Type) : Outer π κ σ O Z X → Type :=
  Two (Two RO (Asks.Ans π κ σ Z K)) fun _ => Y
abbrev Inner (κ : Capsule K₀) (σ : Slots) (O Z Q : Type) := (O ⊕ Public κ σ Z) ⊕ Q
abbrev InnerAns (κ : Capsule K₀) (σ : Slots) (RO : O → Type) (Z K Q Y : Type) : Inner κ σ O Z Q → Type :=
  Two (Two RO (Public.Ans κ σ K)) fun _ => Y
abbrev Below (κ : Capsule K₀) (σ : Slots) (RO : O → Type) (Z K Q Y τ : Type) :=
  (y : Inner κ σ O Z Q) → τ → Prog O RO (InnerAns κ σ RO Z K Q Y y × τ)
def through (h : Below κ σ RO Z K (Use π σ X) Y τ) (y : Outer π κ σ O Z X) (u : Kept π σ X × τ) :
    Prog O RO (OuterAns π κ σ RO Z K X Y y × Kept π σ X × τ) := (fun r => (r.1.1, r.1.2, r.2)) <$> (gate party y u.1).serve h u.2
def Kept.init : Kept π σ X := ⟨fun _ => none, fun _ => none, False⟩
theorem gated_serve (D : Reader π κ σ O RO Z K X Y) (h : Below κ σ RO Z K (Use π σ X) Y τ) (s : τ) : Prod.fst <$> (gated party D).serve h s =
    (D.serve (through party h) (.init, s)).bind fun r => .ret (r.1 ∧ ¬ r.2.1.lost) := by
  rw [gated, serve_map, serve_serve_pair]
  simp only [Functor.map_map]; rfl
variable {party}
/-- The key that a root names on its slots. -/
abbrev keyAt (k : π.S × Bool) (p : Fin σ.n × Fin σ.n) : Key π σ := (p.1, if k.2 then some (π.label k.1) else none)
theorem gate_cases (T : Kept π σ X) (h : π.H) (x : X) :
    gate (RO := RO) (κ := κ) (Z := Z) (K := K) (Y := Y) party (.inr (h, x)) T = pure (default, { T with lost := True }) ∨
    ∃ k p, π.root h = some k ∧ T.slots k.1 = some p ∧ (∀ h' ∈ T.read (keyAt k p, x), h' = h) ∧
      gate (RO := RO) (κ := κ) (Z := Z) (K := K) (Y := Y) party (.inr (h, x)) T =
        .ask (.inr ((k.1, p), k.2, x)) fun y => .ret (y, { T with read := update T.read (keyAt k p, x) h }) := by
  rcases e : π.root h with _ | k
  · exact .inl (by simp only [gate, e, Option.bind_none])
  rcases e' : T.slots k.1 with _ | p
  · exact .inl (by simp only [gate, e, e', Option.bind_some, Option.map_none])
  by_cases c : ∀ h' ∈ T.read (keyAt k p, x), h' = h
  · exact .inr ⟨k, p, rfl, e', c, by simp only [gate, e, e', Option.bind_some, Option.map_some, if_pos c]⟩
  · exact .inl (by simp only [gate, e, e', Option.bind_some, Option.map_some, if_neg c])
theorem stays {h : Below κ σ RO Z K (Use π σ X) Y τ} (D : Reader π κ σ O RO Z K X Y) {u} (l : u.1.lost) :
    Leaves (·.2.1.lost) (D.serve (through party h) u) := by
  refine Leaves.serve (B := fun u : Kept π σ X × τ => u.1.lost) _ (fun y u l => ?_) D u l
  refine .map _ (leaves_first (P := fun r : _ × Kept π σ X => r.2.lost) ?_ _ _)
  rcases y with (_ | _ | ⟨_, _, _⟩) | ⟨k, x⟩
  exacts [fun _ => l, fun _ => l, by show Kept.lost (ite ..); split_ifs <;> exact l, by
    rcases gate_cases (RO := RO) (κ := κ) (Z := Z) (K := K) (Y := Y) (party := party) u.1 k x with e | ⟨_, _, -, -, -, e⟩ <;> rw [e]
    exacts [trivial, fun _ => l]]
/-- Until a key is missing, a second host follows the first. -/
theorem until_lost {h : Below κ σ RO Z K (Use π σ X) Y τ} {h' : (y : Outer π κ σ O Z X) → τ' → Prog O RO (OuterAns π κ σ RO Z K X Y y × τ')}
    {Rel : Kept π σ X × τ → τ' → Prop} {φ : τ' → Prop} (step : ∀ y u v, Rel u v → Leaves (·.2.1.lost) (through party h y u) ∨
      Half (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (through party h y u) (h' y v)) (fin : ∀ u v, Rel u v → ¬ u.1.lost → φ v)
    (D : Reader π κ σ O RO Z K X Y) {u v} (g : Rel u v) :
    ((D.serve (through party h) u).bind fun r => .ret (r.1 ∧ ¬ r.2.1.lost)).Le ((D.serve h' v).bind fun r => .ret (r.1 ∧ φ r.2)) := by
  induction D generalizing u v with
  | ret => exact .ret fun a => ⟨a.1, fin _ _ g a.2⟩
  | draw d k ih => exact .draw d fun b => ih b g
  | ask y k ih =>
    simp only [Prog.serve, Prog.bind_assoc]
    rcases step y u v g with l | s
    · rw [← Prog.bind_assoc]
      exact (Prog.Never.bind ((l.bind fun r l => stays (k r.1) l).mono fun _ l => .ret fun a => a.2 l)).le _
    · exact s _ _ fun r r' ⟨e, g'⟩ => e ▸ ih _ g'
/-- Two sessions have the same origin and slots, or other slots. -/
def Apart (T : π.S → Option (Fin σ.n × Fin σ.n)) : Prop :=
  ∀ s s' p p', T s = some p → T s' = some p' → π.origin s = π.origin s' ∧ p = p' ∨ p.1 ≠ p'.1 ∧ p.2 ≠ p'.2
omit [Inhabited Y] in
theorem Apart.update {T : π.S → Option (Fin σ.n × Fin σ.n)} (A : Apart T) {s a b} (f : Free party T s a b) : Apart (update T s (some (a, b))) := by
  have get {t p} (e : Function.update T s (some (a, b)) t = some p) : t = s ∧ p = (a, b) ∨ T t = some p := by
    by_cases c : t = s
    · subst c; exact .inl ⟨rfl, by simpa using e.symm⟩
    · exact .inr ((update_of_ne c ..).symm.trans e)
  intro t t' p p' e e'
  rcases get e with ⟨rfl, rfl⟩ | e₁ <;> rcases get e' with ⟨e₂, rfl⟩ | e₂
  exacts [.inl ⟨e₂ ▸ rfl, rfl⟩, (f.2.2.2 _ _ e₂).imp (fun q => ⟨q.1.symm, q.2.symm⟩) fun q => ⟨q.1, q.2.2.2⟩,
    (f.2.2.2 _ _ e₁).imp (fun q => ⟨e₂ ▸ q.1, q.2⟩) fun q => ⟨q.1.symm, q.2.2.2.symm⟩, A _ _ _ _ e₁ e₂]
omit [Inhabited Y] in
theorem ask_through {β : Type} {h : Below κ σ RO Z K (Use π σ X) Y τ} (z) (f : InnerAns κ σ RO Z K (Use π σ X) Y z → β × Kept π σ X) (s) :
    (fun r => (r.1.1, r.1.2, r.2)) <$> (Prog.ask z fun y => .ret (f y)).serve h s = (fun r => ((f r.1).1, (f r.1).2, r.2)) <$> h z s := by
  simp only [Prog.serve, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
theorem gated_le {h : Below κ σ RO Z K (Use π σ X) Y τ} {h' : Below κ σ RO Z K (Use π σ X) Y τ'}
    {Rel : (π.S → Option (Fin σ.n × Fin σ.n)) → τ → τ' → Prop}
    (side : ∀ T y s s', Rel T s s' → Half (fun r r' => r.1 = r'.1 ∧ Rel T r.2 r'.2) (h (.inl y) s) (h' (.inl y) s'))
    (use : ∀ T k p d x s s', Apart T → T k = some p → Rel T s s' →
      Half (fun r r' => r.1 = r'.1 ∧ Rel T r.2 r'.2) (h (.inr ((k, p), d, x)) s) (h' (.inr ((k, p), d, x)) s'))
    (more : ∀ T k a b s s', Free party T k a b → Rel T s s' → Rel (update T k (some (a, b))) s s') (D : Reader π κ σ O RO Z K X Y) {s s'}
    (g : Rel (fun _ => none) s s') : (Prod.fst <$> (gated party D).serve h s).Le (Prod.fst <$> (gated party D).serve h' s') := by
  rw [gated_serve, gated_serve]
  refine until_lost (h' := through party h') (Rel := fun u (v : Kept π σ X × τ') => u.1 = v.1 ∧ Apart u.1.slots ∧ Rel u.1.slots u.2 v.2)
    (φ := fun v => ¬ v.1.lost) ?_ (fun u v g l => g.1 ▸ l) D ⟨rfl, fun _ _ _ _ e => (nomatch e), g⟩
  rintro y ⟨T, s⟩ ⟨_, s'⟩ ⟨rfl, A, g⟩
  rcases y with (y | y | ⟨k, a, b⟩) | ⟨k, x⟩
  · simp only [through, gate, ask_through]; exact .inr ((side _ (.inl y) _ _ g).map fun _ _ e => ⟨e.1, rfl, A, e.2⟩)
  · simp only [through, gate, ask_through]; exact .inr ((side _ (.inr y) _ _ g).map fun _ _ e => ⟨e.1, rfl, A, e.2⟩)
  · refine .inr (.ret ⟨rfl, rfl, ?_⟩)
    dsimp only; split_ifs with f
    exacts [⟨A.update f, more _ _ _ _ _ _ f g⟩, ⟨A, g⟩]
  · unfold through
    rcases gate_cases (RO := RO) (κ := κ) (Z := Z) (K := K) (Y := Y) (party := party) T k x with e | ⟨k', p, -, e', -, e⟩ <;> rw [e]
    · exact .inl trivial
    · simp only [ask_through]; exact .inr ((use _ _ _ _ x _ _ A e' g).map fun _ _ e => ⟨e.1, rfl, A, e.2⟩)

/-! ## The public side beside a host for the streams -/
variable [AddCommGroup K] [Fintype K] (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) {Q : Type}
def full (u : Q → τ → Prog O RO (Y × τ)) : Below κ σ RO Z K Q Y (Origins κ σ (Context π κ σ Z) K × τ)
  | .inl (.inl y), z => .ask y fun r => .ret (r, z)
  | .inl (.inr y), z => (fun r => (r.1, r.2, z.2)) <$> publicSide F₀ w y z.1
  | .inr y, z => (fun r => (r.1, z.1, r.2)) <$> u y z.2
omit [Inhabited Y] in
theorem public_serve {Q Q' σ' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ' → Prog Q' R' (R x × σ')) (y U s) :
    (publicSide (R := R) F₀ w y U).serve h s = (·, s) <$> publicSide (R := R') F₀ w y U := by
  rcases y with _ | _ | ⟨j, c, x⟩
  any_goals rfl
  simp only [publicSide, byOrigin]
  cases Channels.slotOf (fun s => (w.2 s).1) j c none; exacts [rfl, lookup_serve ..]
omit [Inhabited Y] in
theorem sided_serve {k : (y : O ⊕ Q) → τ → Prog O RO (Two RO (fun _ => Y) y × τ)} (u : Q → τ → Prog O RO (Y × τ))
    (hk : ∀ y t, k (.inl y) t = .ask y fun r => .ret (r, t)) (hu : ∀ y t, k (.inr y) t = u y t)
    (p : Prog (Inner κ σ O Z Q) (InnerAns κ σ RO Z K Q Y) α) (t : τ) : Prod.fst <$> (sided F₀ p).serve k t =
      sample drawAll >>= fun w => Prod.fst <$> p.serve (full F₀ w u) (fun _ => none, t) := by
  obtain rfl : (fun y => k (.inr y)) = u := funext₂ hu
  rw [sided, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun w => ?_)
  rw [serve_map, serve_serve_pair]
  simp only [Functor.map_map]
  refine congrArg (_ <$> p.serve · _) (funext₂ fun y z => ?_)
  rcases y with (y | y) | y
  · simp only [siding, Prog.serve, hk]; rfl
  · rw [siding, public_serve, Functor.map_map]; rfl
  · exact (congrArg _ (serve_map k (call (R := Two RO fun _ => Y) (.inr y)) (·, z.1) z.2)).trans (by rw [serve_call, Functor.map_map]; rfl)
omit [Inhabited Y] in
theorem full_side {u : Q → τ → Prog O RO (Y × τ)} {Q' : Type} {u' : Q' → τ' → Prog O RO (Y × τ')} {R : τ → τ' → Prop} (y) {z z'} (g : z.1 = z'.1 ∧ R z.2 z'.2) :
    Many.Half (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ R r.2.2 r'.2.2) (full F₀ w u (.inl y) z) (full F₀ w u' (.inl y) z') := by
  rcases y with y | y
  · exact .ask y fun _ => .ret ⟨rfl, g⟩
  · simp only [full, g.1]; exact (Many.Half.refl _).map fun _ _ e => e ▸ ⟨rfl, rfl, g.2⟩
end MoulinUnaided.KeyChain
