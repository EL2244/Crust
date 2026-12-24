import Graupel.Keygen.Quantum.Proof.Leans
import Graupel.Keygen.Program.Proof.Quantum.Tools
import Common.Hops.Main
import Quantum.Lift.Main
/-! # Programs that act as quantum adversaries -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Common _root_.Quantum
variable {I Q α I' Q' α' I'' Q'' α'' Z β σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {o c : Q → Bool}
  {o' : Q' → Bool} {o'' : Q'' → Bool} {q d h h' M n : ℕ} {A A' : I → Prog Q R α}

theorem Acts.of_caps {𝒜 : Attacker I Q R α} (u : 𝒜.Caps o 1 q d h) : Acts o q d h 𝒜.shadow := ⟨𝒜, u, fun _ _ _ _ => rfl⟩
theorem Acts.same (u : Acts o q d h A) (e : ∀ i, Same (A' i) (A i)) : Acts o q d h A' :=
  let ⟨𝒜, a, b⟩ := u; ⟨𝒜, a, fun i σ g s => (e i σ g s).trans (b i σ g s)⟩
theorem Acts.mono (u : Acts o q d h A) (l : h ≤ h') : Acts o q d h' A :=
  let ⟨𝒜, a, b⟩ := u; ⟨𝒜, ⟨a.1, fun i => (a.2 i).mono (fun _ => id) le_rfl le_rfl l⟩, b⟩
/-- The input may be fixed or renamed. -/
theorem Acts.input (u : Acts o q d h A) (f : I' → I) : Acts o q d h fun j => A (f j) :=
  let ⟨𝒜, a, b⟩ := u; ⟨⟨𝒜.S, 𝒜.start, fun j => 𝒜.tree (f j)⟩, ⟨a.1, fun j => a.2 (f j)⟩, fun j => b (f j)⟩
/-- A classical program with h marked calls. -/
theorem Acts.of_calls (u : ∀ i, Law.Calls o (A i) h) : Acts o 0 0 h A :=
  let ⟨_, e, a⟩ := Program.Quantum.covered A u; e ▸ .of_caps a
theorem calls_shadow {S : Regs} {t : Tree S Q R α} (u : t.Caps o (Law.Plain o · 1) q d h) (ψ) :
    Law.Calls o (t.shadow ψ) (h + d * Fintype.card S.X) := by
  induction t generalizing q d h ψ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb) ψ
  | ask x k ih =>
    have := u.1
    exact ⟨by omega, fun r => Law.calls_mono (ih r (u.2 r) ψ) (by omega)⟩
  | act m op k ih => exact fun i _ => ih i (u.2 i) _
  | layer l f k ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' u.2.2.1
    exact Hop.calls_le (Law.calls_map.2 (Hop.calls_each fun _ => (u.1 _).calls)) (fun _ => ih u.2.2.2 _)
      (by rw [Nat.add_sub_cancel, Nat.add_mul]; omega)
theorem Acts.finite [∀ x, Nonempty (R x)] (u : Acts o q d h A) : ∃ n, ∀ i, Law.Calls o (A i) n :=
  let ⟨_, a, b⟩ := u; ⟨_, fun i => same_calls (fun τ g s => (b i τ g s).symm) (calls_shadow (a.2 i) _)⟩
theorem Acts.gains (u : Acts o q d h A) : ∃ B : I → Prog Q R α, (∀ i, Same (A i) (B i)) ∧ (Gains.quantum q d h).Bounds o B :=
  let ⟨𝒜, a, b⟩ := u; ⟨_, b, (Hop.meets _ _ _ _ o).2 𝒜 q d h a⟩
/-- A layer whose routines lean keeps q and d. The classical count grows by the marked calls below that its own steps make: w₁ in the
first step, w for each call that c marks, and w₃ in the last step. -/
theorem Acts.run [∀ x, Nonempty (R x)] [Nonempty α'] (u : Acts o q d h A) (L : Layer I R α I' R' α') {k w₁ w w₃ : ℕ} {B : L.σ → Prop}
    (marked : ∀ x s, o x → ∃ f, Leans o' f k ∧ L.host x s = (·, s) <$> f) (few : ∀ i, Law.Calls c (A i) M)
    (first : ∀ j, Law.Spends (onBelow o') (L.first j) w₁ fun y _ => B y.2)
    (host : ∀ x s, ¬ o x → B s → Law.Spends (onBelow o') (L.host x s) (w * (c x).toNat) fun r _ => B r.2)
    (last : ∀ a s, B s → Law.Calls (onBelow o') (L.last a s) w₃) : Acts o' q d (h + w₁ + w * M + w₃) (L.run A) := by
  obtain ⟨𝒜, a, b⟩ := u
  refine ((acts_run (n := w₁ + (w * M + w₃)) a marked fun j => Hop.Pass.spends_up (first j) (Nat.le_add_right ..) fun y _ _ hy l =>
    Hop.Pass.mine_mono (mine_of host last (same_calls (b y.1) (few y.1)) hy) (by omega)).same (same_run L b)).mono (by omega)

/-! ## Code with no private oracle -/
/-- A program below, as code of a layer. -/
abbrev up (p : Prog Q R β) : Prog (Q ⊕ Z) (Two R V) β := p.via fun y => .ask (.inl y) .ret
theorem keeps_up (ν : (z : Z) → PMF (V z)) (p : Prog Q R β) (T) : (up p).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem aside_up (ν : (z : Z) → PMF (V z)) (p : Prog Q R β) : aside ν (up p) = p := by
  rw [aside, keeps_up, Functor.map_map]; exact id_map p
theorem spends_lift {a : Q ⊕ Z → Bool} (e : ∀ x, a (.inl x) = c x) {p : Prog Q R β} {P : β → ℕ → Prop} (u : Law.Spends c p n P) :
    Law.Spends a (up (V := V) p) n P := by
  induction p generalizing n with
  | ret b => exact u
  | draw l k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨e x ▸ u.1, fun r => e x ▸ ih r (u.2 r)⟩
theorem calls_lift {a : Q ⊕ Z → Bool} (e : ∀ x, a (.inl x) = c x) {p : Prog Q R β} (u : Law.Calls c p n) : Law.Calls a (up (V := V) p) n :=
  Law.calls_iff.2 (spends_lift e (Law.calls_iff.1 u))
/-- The code as a layer. -/
abbrev layerOf (K : _root_.Quantum.Code I R α I' R' α') : Layer I R α I' R' α' := coded K
theorem run_layerOf (K : _root_.Quantum.Code I R α I' R' α') (A : I → Prog Q R α) : (layerOf K).run A = K.run A := funext fun j => by
  refine .trans (congrArg (aside _) ?_) (aside_up (V := Nothing) (fun _ => .pure ()) (K.run A j))
  simp only [_root_.Quantum.Code.run, up, via_bind, via_serve]
  rfl
theorem marked_layerOf {K : _root_.Quantum.Code I R α I' R' α'} (u : Law.Pointwise o o' 1 K.host) (x s) (hx : o x) :
    ∃ f, Leans o' f 0 ∧ (layerOf K).host x s = (·, s) <$> f :=
  let ⟨f, a, e⟩ := u x s hx; ⟨up f, leans_up a, (congrArg up e).trans (via_map ..)⟩
/-- The same for code with no private oracle. -/
theorem Acts.code [∀ x, Nonempty (R x)] [Nonempty α'] (u : Acts o q d h A) (K : _root_.Quantum.Code I R α I' R' α') {w₁ w w₃ : ℕ} {B : K.σ → Prop}
    (marked : Law.Pointwise o o' 1 K.host) (few : ∀ i, Law.Calls c (A i) M)
    (first : ∀ j, Law.Spends o' (K.first j) w₁ fun y _ => B y.2)
    (host : ∀ x s, ¬ o x → B s → Law.Spends o' (K.host x s) (w * (c x).toNat) fun r _ => B r.2)
    (last : ∀ a s, B s → Law.Calls o' (K.last a s) w₃) : Acts o' q d (h + w₁ + w * M + w₃) (K.run A) :=
  run_layerOf K A ▸ u.run (layerOf K) (B := B) (marked_layerOf marked) few (fun j => spends_lift (fun _ => rfl) (first j))
    (fun x s hx hs => spends_lift (fun _ => rfl) (host x s hx hs)) fun a s hs => calls_lift (fun _ => rfl) (last a s hs)
/-- A host with a parameter and a first state, which the input fixes. -/
def serving (g : I → (x : Q) → σ → Prog Q' R' (R x × σ)) (s : I → σ) : _root_.Quantum.Code I R α I R' α :=
  ⟨I × σ, fun i => pure (i, i, s i), fun x v => (fun r => (r.1, v.1, r.2)) <$> g v.1 x v.2, fun a _ => pure a⟩
theorem run_serving (g : I → (x : Q) → σ → Prog Q' R' (R x × σ)) (s : I → σ) (A : I → Prog Q R α) :
    (serving g s).run A = fun i => Prod.fst <$> (A i).serve (g i) (s i) :=
  funext fun i => (Lifting.carried g i (A i) (s i) fun a _ => pure a).symm
theorem pointwise_serving {g : I → (x : Q) → σ → Prog Q' R' (R x × σ)} {s : I → σ} (u : ∀ i, Law.Pointwise o o' 1 (g i)) :
    Law.Pointwise o o' 1 (serving (α := α) g s).host := fun x v hx =>
  let ⟨f, a, e⟩ := u v.1 x v.2 hx; ⟨f, a, (congrArg _ e).trans (Functor.map_map ..)⟩
/-- A host that passes marked calls on or answers them by a value, and that makes no marked call for another call. -/
theorem Acts.serve [∀ x, Nonempty (R x)] [Nonempty α] (u : Acts o q d h A) {g : I → (x : Q) → σ → Prog Q' R' (R x × σ)} (s : I → σ)
    (marked : ∀ i, Law.Pointwise o o' 1 (g i)) (quiet : ∀ i x s, ¬ o x → Law.Calls o' (g i x s) 0) :
    Acts o' q d h fun i => Prod.fst <$> (A i).serve (g i) (s i) :=
  run_serving g s A ▸ u.code (c := fun _ => false) (M := 0) (w₁ := 0) (w := 0) (w₃ := 0) (serving g s) (B := fun _ => True)
    (pointwise_serving marked) (fun _ => calls_none _) (fun _ => trivial)
    (fun x v hx _ => Law.calls_iff.1 (Law.calls_map.2 (quiet v.1 x v.2 hx))) fun _ _ _ => trivial
/-- Private tables that marked calls read. -/
theorem Acts.aside' [∀ x, Nonempty (R x)] [∀ z, Nonempty (V z)] [Nonempty α] {A : I → Prog (Q ⊕ Z) (Two R V) α} {a : Z → Bool}
    (u : Acts (Sum.elim o a) q d h A) (ν : (z : Z) → PMF (V z)) : Acts o q d h fun i => Common.aside ν (A i) :=
  let ⟨_, c, e⟩ := u
  (Absorb.acts ν (c := Sum.elim o a) (fun _ => rfl) ⟨c.1, fun i => (c.2 i).mono (fun _ => leans_side) le_rfl le_rfl le_rfl⟩).same fun i =>
    show Prog.Same _ _ from (Prog.Same.serve (e i) _ _).map _
/-- Private tables that no marked call reads. -/
theorem Acts.aside [∀ x, Nonempty (R x)] [∀ z, Nonempty (V z)] [Nonempty α] {A : I → Prog (Q ⊕ Z) (Two R V) α} (u : Acts (onBelow o) q d h A)
    (ν : (z : Z) → PMF (V z)) : Acts o q d h fun i => aside ν (A i) := u.aside' ν
/-- A draw before the run. -/
theorem Acts.draw {γ : Type} (μ : I' → PMF γ) {A : I' × γ → Prog Q R α} (u : Acts o q d h A) :
    Acts o q d h fun j => sample (μ j) >>= fun w => A (j, w) :=
  let ⟨𝒜, a, b⟩ := u
  ⟨⟨𝒜.S, 𝒜.start, fun j => .draw (μ j) fun w => 𝒜.tree (j, w)⟩, ⟨a.1, fun j w _ => a.2 (j, w)⟩, fun j =>
    show Prog.Same _ _ from .right _ fun w => b (j, w)⟩

/-! ## Layers that pass calls -/
theorem Spends.and {a : Q → Bool} {p : Prog Q R β} {m} {P P' : β → Prop} (u : Law.Spends c p n fun b _ => P b)
    (v : Law.Spends a p m fun b _ => P' b) : Law.Spends c p n fun b _ => P b ∧ P' b := by
  induction p generalizing n m with
  | ret b => exact ⟨u, v⟩
  | draw l k ih => exact fun b hb => ih b (u b hb) (v b hb)
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r) (v.2 r)⟩
theorem Spends.less {a : Q → Bool} (e : ∀ x, a x → c x) {p : Prog Q R β} {m} {P : β → Prop} (u : Law.Spends c p n fun b _ => P b) (l : n ≤ m) :
    Law.Spends a p m fun b _ => P b := by
  induction p generalizing n m with
  | ret b => exact u
  | draw j k ih => exact fun b hb => ih b (u b hb) l
  | ask x k ih =>
    have : (a x).toNat ≤ (c x).toNat := by have := e x; revert this; cases a x <;> cases c x <;> simp
    have := u.1
    exact ⟨by omega, fun r => ih r (u.2 r) (by omega)⟩
variable {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {k w m k' w' m' : ℕ}
theorem steps_and {a a' B B'} (u : L.Steps o a B w) (v : L.Steps o a' B' m) : L.Steps o a (fun s => B s ∧ B' s) w :=
  ⟨fun j => Spends.and (u.first j) (v.first j), fun x s hx hs => Spends.and (u.host x s hx hs.1) (v.host x s hx hs.2),
    fun y s hs => u.last y s hs.1⟩
theorem steps_less {a a' B} (e : ∀ x, a' x → a x) (u : L.Steps o a B w) (l : w ≤ w') : L.Steps o a' B w' :=
  ⟨fun j => Spends.less e (u.first j) l, fun x s hx hs => Spends.less e (u.host x s hx hs) l,
    fun y s hs => Law.calls_iff.2 (Spends.less e (Law.calls_iff.1 (u.last y s hs)) l)⟩
theorem Passes.profile (u : Passes L o o' k w m) : L.Profile o o' (k + ·) := fun x s hx =>
  let ⟨f, a, e⟩ := u.marked x s hx; ⟨f, e, a.weigh⟩
theorem sends_right {Z₀ : Type} {V₀ : Z₀ → Type} {p : Prog (Q ⊕ Z) (Two R V) β} {P : β → ℕ → Prop} (u : Law.Spends (onBelow c) p n P) :
    Law.Spends (onBelow c) (right (V₀ := V₀) p) n P := by
  induction p generalizing n with
  | ret b => exact u
  | draw l g ih => exact fun b hb => ih b (u b hb)
  | ask y g ih => rcases y with x | z <;> exact ⟨u.1, fun r => ih r (u.2 r)⟩
/-- A program with b other calls, served by the layer below. -/
theorem sends_inner {B'} (v : Passes L' o' o'' k' w' m') (st : L'.Steps o' (onBelow (!o'' ·)) B' m') {p : Prog (Q' ⊕ Z) (Two R' V) β}
    {P : β → Prop} {b N e : ℕ} {s : L'.σ} (u : Law.Spends (onBelow (!o' ·)) p b fun y _ => P y) (hs : B' s) (l : b * m' + e ≤ N) :
    Law.Spends (onBelow (!o'' ·)) (p.serve (L'.inner V) s) N fun r j => P r.1 ∧ B' r.2 ∧ e ≤ j := by
  induction p generalizing b N s with
  | ret y => exact ⟨u, hs, by omega⟩
  | draw j g ih => exact fun y hy => ih y (u y hy) hs l
  | ask y g ih =>
    refine Law.spends_bind.2 ?_
    rcases y with x | z
    · refine sends_right ?_
      have u1 := u.1; have u2 := u.2
      cases hx : o' x
      · simp only [Sum.elim_inl, hx, Bool.not_false, Bool.toNat_true] at u1 u2
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' u1
        rw [Nat.add_mul] at l
        exact Hop.Pass.spends_up (st.host x s (by simp [hx]) hs) (by omega) fun r j j' hr lm => ih r.1 (u2 r.1) hr
          (by rw [Nat.add_sub_cancel]; omega)
      · simp only [Sum.elim_inl, hx, Bool.not_true, Bool.toNat_false, Nat.sub_zero] at u2
        obtain ⟨f, a, eq⟩ := v.marked x s hx
        rw [eq, Law.spends_map]
        exact Law.spends_of_calls (a.silent (fun y hy => by simp [hy]) fun _ => rfl) (Nat.zero_le _) fun r j lm =>
          ih r (u2 r) hs (by omega)
    · exact ⟨Nat.zero_le _, fun r => ih r (u.2 r) hs l⟩
theorem leans_inner (v : Passes L' o' o'' k' w' m') {f : Prog (Q' ⊕ Z) (Two R' V) β} (u : Leans o' f k) (s : L'.σ) :
    ∃ f', Leans o'' f' (k + k') ∧ f.serve (L'.inner V) s = (·, s) <$> f' := by
  induction f generalizing k with
  | ret b => exact ⟨.ret b, trivial, rfl⟩
  | draw => exact u.elim
  | ask y g ih =>
    rcases y with x | z
    · obtain ⟨f', a, eq⟩ := v.marked x s u.1
      choose b hb using u.2
      have map {γ δ : Type} (j : γ → δ) (p : Prog (Q'' ⊕ L'.Z) (Two R'' L'.V) γ) : right (V₀ := V) (j <$> p) = j <$> right p := by
        induction p with
        | ret => rfl
        | draw l _ ih => exact congrArg (Prog.draw l) (funext ih)
        | ask y _ ih => rcases y with y | y <;> exact congrArg (Prog.ask _) (funext ih)
      refine ⟨b <$> right f', (a.right.map b).mono (Nat.le_add_left ..), ?_⟩
      rw [show g = fun r => .ret (b r) from funext hb, Prog.serve, Layer.inner, eq, map, Functor.map_map]
      exact Law.map_bind ..
    · choose f' a eq using fun y => ih y (u.2 y)
      have := u.1
      exact ⟨.ask (.inr (.inl z)) f', ⟨by omega, fun y => (a y).mono (by omega)⟩, congrArg (Prog.ask _) (funext eq)⟩
theorem Passes.comp (u : Passes L o o' k w m) (v : Passes L' o' o'' k' w' m') :
    Passes (L.comp L') o o'' (k + k') (w * (k' + 1) + (m + 1) * w') ((m + 1) * m') := by
  obtain ⟨B, a⟩ := u.calls; obtain ⟨B₂, b⟩ := u.sends; obtain ⟨B', a'⟩ := v.calls; obtain ⟨B₂', b'⟩ := v.sends
  refine ⟨fun x s hx => ?_, ⟨fun s => (B s.1 ∧ B₂ s.1) ∧ B' s.2, ?_⟩, fun s => B₂ s.1 ∧ B₂' s.2, fun i => ?_, fun x s hx hs => ?_, fun y s hs => Law.calls_bind.2 ?_⟩
  · obtain ⟨f, e₁, e₂⟩ := u.marked x s.1 hx
    obtain ⟨f', e₃, e₄⟩ := leans_inner v e₁ s.2
    refine ⟨f', e₃, ?_⟩
    show (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve (L'.inner L.V) s.2 = _
    rw [e₂, Common.serve_map, e₄, Functor.map_map, Functor.map_map]; rfl
  · have := Hop.stepsCompose _ _ _ _ _ _ _ _ _ _ _ _ L L' o o' o'' _ _ B' w m w' v.profile (steps_and a b)
      (⟨fun j => ((steps_and b a).first j).imp fun _ _ e => e.symm, fun x s hx hs => ((steps_and b a).host x s hx hs.symm).imp
        fun _ _ e => e.symm, fun y s hs => b.last y s hs.2⟩) a'
    rwa [max_eq_right (Nat.le_add_left ..)] at this
  · exact Law.spends_bind.2 (sends_right (Hop.Pass.spends_up (b'.first i) (by rw [Nat.add_mul]; omega) fun y _ j hy l =>
      Law.spends_map.2 ((sends_inner (e := 0) v b' (b.first y.1) hy (by rw [Nat.add_mul] at l; omega)).imp fun r _ e => ⟨e.1, e.2.1⟩)))
  · exact Law.spends_map.2 ((sends_inner (e := 0) v b' (b.host x s.1 hx hs.1) hs.2 (by rw [Nat.add_mul]; omega)).imp
      fun r _ e => ⟨e.1, e.2.1⟩)
  · exact (sends_inner (e := m') v b' (Law.calls_iff.1 (b.last y s.1 hs.1)) hs.2 (by rw [Nat.add_mul]; omega)).imp fun r _ e =>
      Law.calls_iff.2 (sends_right (Law.calls_iff.1 (Law.calls_mono (b'.last r.1 r.2 e.2.1) e.2.2)))
theorem Passes.acts [∀ x, Nonempty (R x)] [Nonempty α'] (u : Passes L o o' k w m) (a : Acts o q d h A) (s : Sends o A M) :
    Acts o' q d (h + w * (M + 2)) (L.run A) := by
  obtain ⟨B, b⟩ := u.calls
  have b' := steps_less (a' := onBelow o') (by rintro (_ | _) e; exacts [e, rfl]) b le_rfl
  exact (a.run L u.marked s b'.first (fun x t hx ht => by simpa [hx] using b'.host x t hx ht) b'.last).mono (by rw [Nat.mul_add]; omega)
theorem Passes.sent (u : Passes L o o' k w m) (s : Sends o A M) : Sends o' (L.run A) (m * (M + 2)) :=
  let ⟨_, b⟩ := u.sends; (Hop.passes _ _ _ _ _ _ _ _ L o o' _ u.profile).2.1 A _ ((Hop.owns _ _ _ _ _ _ _ _ L o _ A M s).1 _ _ b)
theorem Passes.runs (u : Passes L o o' k w m) {𝒜 : Attacker I Q R α} (a : Program.Quantum.Counts 𝒜 o q d h M) :
    Runs L o' 𝒜 k q d (w * (M + 2) + (k + 1) * h) :=
  let ⟨_, b⟩ := u.calls
  (Lifting.through_within L 𝒜 (pointwise_of u.marked) a.1 (fun _ v => v) (fun _ s v => leans_served u.marked s v)
    ((Hop.owns _ _ _ _ _ _ _ _ L o _ _ M a.2).1 _ _ b)).symm
theorem lifts : Lifts := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u =>
  ⟨fun _ _ _ _ _ a => u.runs a, fun _ _ _ _ _ a s => ⟨u.acts a s, u.sent s⟩, fun _ _ _ _ _ _ _ _ _ v => u.comp v⟩
end Graupel.Keygen.Quantum
