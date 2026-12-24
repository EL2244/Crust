import Graupel.Keygen.Quantum.Proof.Reduces
import Common.Tools.Prog
/-! # Named layers: the builders pass calls -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Common _root_.Quantum
variable {I Q α I' Q' α' I'' Q'' α'' Z σ γ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool} {k w m k' w' m' : ℕ} {F F' : (I → Prog Q R α) → I' → Prog Q' R' α'}
  {L : Layer I R α I' R' α'}

theorem Passes.is (u : Passes L o o' k w m) : Is L L.run o o' k w m := ⟨fun _ => rfl, u⟩
theorem Is.passes (u : Is L F o o' k w m) : Passes L o o' k w m := u.2
theorem Is.reduces (u : Is L F o o' k w m) : Reduces F o o' k w m := ⟨L, u⟩
theorem Is.mono (u : Is L F o o' k w m) (a : k ≤ k') (b : w ≤ w') (c : m ≤ m') : Is L F o o' k' w' m' := ⟨u.1, u.2.mono a b c⟩
theorem Is.congr (u : Is L F o o' k w m) (e : ∀ A j, F A j = F' A j) : Is L F' o o' k w m := ⟨fun A => (u.1 A).trans (funext (e A)), u.2⟩
theorem Is.comp {L' : Layer I' R' α' I'' R'' α''} {G : (I' → Prog Q' R' α') → I'' → Prog Q'' R'' α''} (u : Is L F o o' k w m)
    (v : Is L' G o' o'' k' w' m') : Is (L.comp L') (fun A => G (F A)) o o'' (k + k') (w * (k' + 1) + (m + 1) * w') ((m + 1) * m') :=
  ⟨fun A => (Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ L L' A).trans ((v.1 _).trans (congrArg G (u.1 A))), u.2.comp v.2⟩
theorem Is.coded (K : _root_.Quantum.Code I R α I' R' α') {B B' : K.σ → Prop} (marked : Law.Pointwise o o' 1 K.host)
    (first : ∀ j, Law.Spends o' (K.first j) w fun y _ => B y.2) (host : ∀ x s, ¬ o x → B s → Law.Spends o' (K.host x s) w fun r _ => B r.2)
    (last : ∀ a s, B s → Law.Calls o' (K.last a s) w)
    (first' : ∀ j, Law.Spends (!o' ·) (K.first j) m fun y _ => B' y.2)
    (host' : ∀ x s, ¬ o x → B' s → Law.Spends (!o' ·) (K.host x s) m fun r _ => B' r.2)
    (last' : ∀ a s, B' s → Law.Calls (!o' ·) (K.last a s) m) : Is (coded K) K.run o o' 0 w m :=
  ⟨run_layerOf K, marked_layerOf marked,
    ⟨B, fun j => spends_lift (fun _ => rfl) (first j), fun x s hx hs => spends_lift (fun _ => rfl) (host x s hx hs),
      fun a s hs => calls_lift (fun _ => rfl) (last a s hs)⟩,
    B', fun j => spends_lift (fun _ => rfl) (first' j), fun x s hx hs => spends_lift (fun _ => rfl) (host' x s hx hs),
      fun a s hs => calls_lift (fun _ => rfl) (last' a s hs)⟩
theorem Is.hosted {pre : I' → Prog Q' R' γ} (quiet : ∀ c j, Law.Calls c (pre j) 0) {inp : γ → I} {g : γ → (x : Q) → σ → Prog Q' R' (R x × σ)}
    {s : σ} {f : α × σ → α'} (marked : ∀ y, Law.Pointwise o o' 1 (g y)) (host : ∀ y x s, ¬ o x → Law.Calls o' (g y x s) w)
    (host' : ∀ y x s, ¬ o x → Law.Calls (!o' ·) (g y x s) m) :
    Is (hosted pre inp g s f) (fun (A : I → Prog Q R α) j => pre j >>= fun y => f <$> (A (inp y)).serve (g y) s) o o' 0 w m := by
  refine (Is.coded (α := α) ⟨γ × σ, fun j => (fun y => (inp y, y, s)) <$> pre j, fun x u => (fun r => (r.1, u.1, r.2)) <$> g u.1 x u.2,
    fun a u => pure (f (a, u.2))⟩ (B := fun _ => True) (B' := fun _ => True)
    (fun x u hx => let ⟨p, a, e⟩ := marked u.1 x u.2 hx; ⟨p, a, by simp only [e, Functor.map_map]⟩)
    (fun j => Law.calls_iff.1 (Law.calls_map.2 (Law.calls_mono (quiet _ j) (Nat.zero_le _))))
    (fun x u hx _ => Law.calls_iff.1 (Law.calls_map.2 (host _ x _ hx)))
    (fun _ _ _ => trivial) (fun j => Law.calls_iff.1 (Law.calls_map.2 (Law.calls_mono (quiet _ j) (Nat.zero_le _))))
    (fun x u hx _ => Law.calls_iff.1 (Law.calls_map.2 (host' _ x _ hx))) fun _ _ _ => trivial).congr fun A j => ?_
  exact (Law.map_bind ..).trans (congrArg (pre j).bind (funext fun y => (Lifting.carried g y (A (inp y)) s fun a u => pure (f (a, u.2))).symm))
theorem Is.behind {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ} {f : α × σ → α'} (marked : Law.Pointwise o o' 1 g)
    (host : ∀ x s, ¬ o x → Law.Calls o' (g x s) w) (host' : ∀ x s, ¬ o x → Law.Calls (!o' ·) (g x s) m) :
    Is (behind g s f) (fun (A : I → Prog Q R α) i => f <$> (A i).serve g s) o o' 0 w m :=
  Is.hosted (pre := pure) (fun _ _ => trivial) (fun _ => marked) (fun _ => host) fun _ => host'
theorem Is.relayed {pre : I' → Prog Q' R' γ} (quiet : ∀ c j, Law.Calls c (pre j) 0) {inp : γ → I} {g : γ → (x : Q) → Prog Q' R' (R x)}
    (marked : ∀ y x, o x → Law.Plain o' (g y x) 1) (host : ∀ y x, ¬ o x → Law.Calls o' (g y x) w)
    (host' : ∀ y x, ¬ o x → Law.Calls (!o' ·) (g y x) m) :
    Is (relayed pre inp g) (fun (A : I → Prog Q R α) j => pre j >>= fun y => (A (inp y)).via (g y)) o o' 0 w m := by
  refine (Is.hosted quiet (fun y x _ hx => ⟨_, marked y x hx, rfl⟩) (fun y x _ hx => Law.calls_map.2 (host y x hx))
    fun y x _ hx => Law.calls_map.2 (host' y x hx)).congr fun A j => congrArg (pre j).bind (funext fun y => ?_)
  rw [serve_still, Functor.map_map]; exact id_map _
theorem Is.renamed {g : (x : Q) → Prog Q' R' (R x)} (marked : ∀ x, o x → Law.Plain o' (g x) 1)
    (host : ∀ x, ¬ o x → Law.Calls o' (g x) w) (host' : ∀ x, ¬ o x → Law.Calls (!o' ·) (g x) m) :
    Is (renamed g) (fun (A : I → Prog Q R α) i => (A i).via g) o o' 0 w m :=
  Is.relayed (pre := pure) (fun _ _ => trivial) (fun _ => marked) (fun _ => host) fun _ => host'
theorem Is.holding (ν : (z : Z) → PMF (V z)) :
    Is (holding ν) (fun (A : I → Prog (Q ⊕ Z) (Two R V) α) i => aside ν (A i)) (onBelow o) o 0 1 1 := by
  refine ⟨fun A => funext fun i => congrArg (Common.aside ν) ?_, ?_,
    ⟨fun _ => True, fun _ => trivial, fun _ _ _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩,
    fun _ => True, fun _ => trivial, fun _ _ _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  · show (A i).serve (fun x s => (·, s) <$> call x) () >>= _ = _
    rw [Lifting.serve_pass]; exact (Law.map_bind ..).trans (bind_ret _)
  · rintro (x | z) s hx
    exacts [⟨call (Sum.inl x), ⟨hx, fun r => ⟨r, rfl⟩⟩, rfl⟩, by cases hx]
end Graupel.Keygen.Quantum
