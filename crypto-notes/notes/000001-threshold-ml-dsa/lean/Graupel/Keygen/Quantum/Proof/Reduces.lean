import Graupel.Keygen.Quantum.Proof.Acts
/-! # Reductions that pass calls: closure under the usual wrappers -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Common _root_.Quantum
variable {I Q α I' Q' α' I'' Q'' α'' Z σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool} {k w m k' w' m' : ℕ} {F : (I → Prog Q R α) → I' → Prog Q' R' α'}

/-- The reduction F is the run of some layer that passes calls. -/
def Reduces (F : (I → Prog Q R α) → I' → Prog Q' R' α') (o : Q → Bool) (o' : Q' → Bool) (k w m : ℕ) : Prop :=
  ∃ L : Layer I R α I' R' α', (∀ A, L.run A = F A) ∧ Passes L o o' k w m
theorem Passes.mono {L : Layer I R α I' R' α'} (u : Passes L o o' k w m) (a : k ≤ k') (b : w ≤ w') (c : m ≤ m') : Passes L o o' k' w' m' :=
  ⟨fun x s hx => let ⟨f, e, e'⟩ := u.marked x s hx; ⟨f, e.mono a, e'⟩, let ⟨B, e⟩ := u.calls; ⟨B, steps_less (fun _ => id) e b⟩,
    let ⟨B, e⟩ := u.sends; ⟨B, steps_less (fun _ => id) e c⟩⟩
theorem Passes.reduces {L : Layer I R α I' R' α'} (u : Passes L o o' k w m) : Reduces L.run o o' k w m := ⟨L, fun _ => rfl, u⟩
theorem Reduces.mono (u : Reduces F o o' k w m) (a : k ≤ k') (b : w ≤ w') (c : m ≤ m') : Reduces F o o' k' w' m' :=
  let ⟨L, e, p⟩ := u; ⟨L, e, p.mono a b c⟩
theorem Reduces.congr {F' : (I → Prog Q R α) → I' → Prog Q' R' α'} (u : Reduces F o o' k w m) (e : ∀ A, F A = F' A) : Reduces F' o o' k w m :=
  funext e ▸ u
theorem Reduces.comp {F' : (I' → Prog Q' R' α') → I'' → Prog Q'' R'' α''} (u : Reduces F o o' k w m) (v : Reduces F' o' o'' k' w' m') :
    Reduces (fun A => F' (F A)) o o'' (k + k') (w * (k' + 1) + (m + 1) * w') ((m + 1) * m') :=
  let ⟨L, e, p⟩ := u; let ⟨L', e', p'⟩ := v
  ⟨L.comp L', fun A => (Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ L L' A).trans ((e' _).trans (congrArg F' (e A))), p.comp p'⟩
/-- Code with no private oracle. -/
theorem Reduces.code (K : _root_.Quantum.Code I R α I' R' α') {B B' : K.σ → Prop} (marked : Law.Pointwise o o' 1 K.host)
    (first : ∀ j, Law.Spends o' (K.first j) w fun y _ => B y.2) (host : ∀ x s, ¬ o x → B s → Law.Spends o' (K.host x s) w fun r _ => B r.2)
    (last : ∀ a s, B s → Law.Calls o' (K.last a s) w)
    (first' : ∀ j, Law.Spends (!o' ·) (K.first j) m fun y _ => B' y.2)
    (host' : ∀ x s, ¬ o x → B' s → Law.Spends (!o' ·) (K.host x s) m fun r _ => B' r.2)
    (last' : ∀ a s, B' s → Law.Calls (!o' ·) (K.last a s) m) : Reduces K.run o o' 0 w m :=
  ⟨layerOf K, run_layerOf K, marked_layerOf marked,
    ⟨B, fun j => spends_lift (fun _ => rfl) (first j), fun x s hx hs => spends_lift (fun _ => rfl) (host x s hx hs),
      fun a s hs => calls_lift (fun _ => rfl) (last a s hs)⟩,
    B', fun j => spends_lift (fun _ => rfl) (first' j), fun x s hx hs => spends_lift (fun _ => rfl) (host' x s hx hs),
      fun a s hs => calls_lift (fun _ => rfl) (last' a s hs)⟩
/-- A host from a first state that the input fixes. -/
theorem Reduces.serve {g : I → (x : Q) → σ → Prog Q' R' (R x × σ)} (s : I → σ) (marked : ∀ i, Law.Pointwise o o' 1 (g i))
    (host : ∀ i x s, ¬ o x → Law.Calls o' (g i x s) w) (host' : ∀ i x s, ¬ o x → Law.Calls (!o' ·) (g i x s) m) :
    Reduces (fun (A : I → Prog Q R α) i => Prod.fst <$> (A i).serve (g i) (s i)) o o' 0 w m :=
  (Reduces.code (serving g s) (B := fun _ => True) (B' := fun _ => True) (pointwise_serving marked) (fun _ => trivial)
    (fun x v hx _ => Law.calls_iff.1 (Law.calls_map.2 (host v.1 x v.2 hx))) (fun _ _ _ => trivial) (fun _ => trivial)
    (fun x v hx _ => Law.calls_iff.1 (Law.calls_map.2 (host' v.1 x v.2 hx))) fun _ _ _ => trivial).congr (run_serving g s)
theorem Reduces.via {g : (x : Q) → Prog Q' R' (R x)} (marked : ∀ x, o x → Law.Plain o' (g x) 1)
    (host : ∀ x, ¬ o x → Law.Calls o' (g x) w) (host' : ∀ x, ¬ o x → Law.Calls (!o' ·) (g x) m) :
    Reduces (fun (A : I → Prog Q R α) i => (A i).via g) o o' 0 w m :=
  (Reduces.serve (g := fun _ x (s : Unit) => (·, s) <$> g x) (fun _ => ()) (fun _ x _ hx => ⟨g x, marked x hx, rfl⟩)
    (fun _ x _ hx => Law.calls_map.2 (host x hx)) fun _ x _ hx => Law.calls_map.2 (host' x hx)).congr fun A => funext fun i => by
      rw [serve_still, Functor.map_map]; exact id_map _
/-- Code that passes every call on. -/
theorem Reduces.around (pre : I' → Prog Q R (I × σ)) (post : α → σ → Prog Q R α') (first : ∀ j, Law.Calls o (pre j) w)
    (last : ∀ a s, Law.Calls o (post a s) w) (first' : ∀ j, Law.Calls (!o ·) (pre j) (m + 1))
    (last' : ∀ a s, Law.Calls (!o ·) (post a s) (m + 1)) :
    Reduces (fun (A : I → Prog Q R α) j => pre j >>= fun y => A y.1 >>= (post · y.2)) o o 0 w (m + 1) :=
  (Reduces.code ⟨σ, pre, fun x s => (·, s) <$> call x, post⟩ (B := fun _ => True) (B' := fun _ => True)
    (fun x _ hx => ⟨call x, ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩) (fun j => Law.calls_iff.1 (first j))
    (fun _ _ hx _ => ⟨by simp [hx], fun _ => trivial⟩) (fun a s _ => last a s) (fun j => Law.calls_iff.1 (first' j))
    (fun _ _ _ _ => ⟨(Bool.toNat_le _).trans (Nat.le_add_left ..), fun _ => trivial⟩) fun a s _ => last' a s).congr fun A =>
      funext fun j => congrArg (pre j).bind (funext fun y => by
        rw [Lifting.serve_pass]; exact Law.map_bind (·, y.2) (A y.1) fun r => post r.1 r.2)
/-- Private tables that only other calls read. Such a call makes one private call. -/
theorem Reduces.aside (ν : (z : Z) → PMF (V z)) :
    Reduces (fun (A : I → Prog (Q ⊕ Z) (Two R V) α) i => aside ν (A i)) (onBelow o) o 0 1 1 := by
  refine ⟨⟨Unit, Z, V, ν, fun i => pure (i, ()), fun x s => (·, s) <$> call x, fun a _ => pure a⟩, fun A => funext fun i => ?_, ?_,
    ⟨fun _ => True, fun _ => trivial, fun _ _ _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩,
    fun _ => True, fun _ => trivial, fun _ _ _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  · refine congrArg (Common.aside ν) ?_
    show (A i).serve (fun x s => (·, s) <$> call x) () >>= _ = _
    rw [Lifting.serve_pass]; exact (Law.map_bind ..).trans (bind_ret _)
  · rintro (x | z) s hx
    exacts [⟨call (Sum.inl x), ⟨hx, fun r => ⟨r, rfl⟩⟩, rfl⟩, by cases hx]
/-- Private tables that marked calls read too. -/
theorem Reduces.aside' {a : Z → Bool} (ν : (z : Z) → PMF (V z)) :
    Reduces (fun (A : I → Prog (Q ⊕ Z) (Two R V) α) i => Common.aside ν (A i)) (Sum.elim o a) o 1 1 1 := by
  refine ⟨⟨Unit, Z, V, ν, fun i => pure (i, ()), fun x s => (·, s) <$> call x, fun a _ => pure a⟩, fun A => funext fun i => ?_,
    fun x s hx => ⟨call x, leans_side ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩,
    ⟨fun _ => True, fun _ => trivial, fun _ _ _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩,
    fun _ => True, fun _ => trivial, fun _ _ _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  refine congrArg (Common.aside ν) ?_
  show (A i).serve (fun x s => (·, s) <$> call x) () >>= _ = _
  rw [Lifting.serve_pass]; exact (Law.map_bind ..).trans (bind_ret _)
theorem Reduces.map (f : α → α') : Reduces (fun (A : I → Prog Q R α) i => f <$> A i) o o 0 0 1 :=
  Reduces.around (m := 0) (fun i => pure (i, ())) (fun a _ => pure (f a)) (fun _ => trivial) (fun _ _ => trivial) (fun _ => trivial)
    fun _ _ => trivial
theorem Reduces.input (f : I' → I) : Reduces (fun (A : I → Prog Q R α) j => A (f j)) o o 0 0 1 :=
  (Reduces.around (m := 0) (fun j => pure (f j, ())) (fun a _ => pure a) (fun _ => trivial) (fun _ _ => trivial) (fun _ => trivial)
    fun _ _ => trivial).congr fun _ => funext fun _ => bind_ret _
/-- A draw before the run. -/
theorem Reduces.draw {γ : Type} (μ : I' → PMF γ) :
    Reduces (fun (A : I' × γ → Prog Q R α) j => sample (μ j) >>= fun y => A (j, y)) o o 0 0 1 :=
  (Reduces.around (m := 0) (fun j => (fun y => ((j, y), ())) <$> sample (μ j)) (fun a _ => pure a) (fun _ _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ => trivial) fun _ _ => trivial).congr fun _ => funext fun _ => congrArg (Prog.draw _) (funext fun _ => bind_ret _)
/-- What a reduction that passes calls leaves of the counts. -/
theorem Reduces.acts [∀ x, Nonempty (R x)] [Nonempty α'] (u : Reduces F o o' k w m) {A q d h M} (a : Acts o q d h A) (s : Sends o A M) :
    Acts o' q d (h + w * (M + 2)) (F A) := let ⟨_, e, p⟩ := u; e A ▸ p.acts a s
theorem Reduces.sent (u : Reduces F o o' k w m) {A M} (s : Sends o A M) : Sends o' (F A) (m * (M + 2)) := let ⟨_, e, p⟩ := u; e A ▸ p.sent s
theorem Reduces.same (u : Reduces F o o' k w m) {A A'} (e : ∀ i, Same (A i) (A' i)) (j) : Same (F A j) (F A' j) :=
  let ⟨L, e', _⟩ := u; e' A ▸ e' A' ▸ same_run L e j
end Graupel.Keygen.Quantum
