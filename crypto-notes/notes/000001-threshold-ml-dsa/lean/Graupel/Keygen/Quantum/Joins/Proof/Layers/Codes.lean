import Graupel.Keygen.Quantum.Joins.Statement.Claim
import Graupel.Keygen.Quantum.Proof.Claim.Engine
import Graupel.Keygen.Quantum.Proof.Game.Played
import Graupel.Keygen.Quantum.Proof.Ideal.Behind
/-! # Layers whose counts rest on a premise -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Common Common.Hop _root_.Quantum
open Program.Quantum (Plays ByBorn byBorn)
open Graupel.Proof.Solver (oracles messages own_oracles own_messages)
variable {I Q α I' Q' α' I'' Q'' α'' Z β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {p : Prop}
  {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool} {k w l m k' w' m' : ℕ} {f f' : (I → Prog Q R α) → I' → Prog Q' R' α'}
  {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {g : (I' → Prog Q' R' α') → I'' → Prog Q'' R'' α''}

theorem leans_inner (v : ∀ x s, o' x → ∃ y, Leans o'' y k' ∧ L'.host x s = (·, s) <$> y) {y : Prog (Q' ⊕ Z) (Two R' V) β} (u : Leans o' y k)
    (s : L'.σ) : ∃ y', Leans o'' y' (k + k') ∧ y.serve (L'.inner V) s = (·, s) <$> y' := by
  induction y generalizing k with
  | ret b => exact ⟨.ret b, trivial, rfl⟩
  | draw => exact u.elim
  | ask y g ih =>
    rcases y with x | z
    · obtain ⟨f', a, eq⟩ := v x s u.1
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
/-- The form of Codes on own calls. -/
def Pays (p : Prop) (L : Layer I R α I' R' α') (f : (I → Prog Q R α) → I' → Prog Q' R' α') (o : Q → Bool) (o' : Q' → Bool) (k w l m : ℕ) : Prop :=
  (∀ A, L.run A = f A) ∧ (∀ x s, o x → ∃ y, Leans o' y k ∧ L.host x s = (·, s) <$> y) ∧
  (p → ∀ A M, Sends o A M → L.Own o (oracles o') A (w * (M + 2) + l) ∧ L.Own o (messages o') A (m * (M + 2)))
theorem own_mono {c A n n'} (u : L.Own o c A n) (e : n ≤ n') : L.Own o c A n' := fun i => Pass.spends_up (u i) e fun _ _ _ h a => Pass.mine_mono h (by omega)
theorem profile_of (u : ∀ x s, o x → ∃ y, Leans o' y k ∧ L.host x s = (·, s) <$> y) : L.Profile o o' (k + ·) := fun x s hx =>
  let ⟨y, a, e⟩ := u x s hx; ⟨y, e, a.weigh⟩
theorem Pays.codes (u : Pays p L f o o' k w l m) : Codes p L f o o' k w l m :=
  ⟨u.1, u.2.1, fun a 𝒜 _ _ _ _ c => ⟨(Lifting.through_within L 𝒜 (pointwise_of u.2.1) c.1 (fun _ v => v) (fun _ s v => leans_served u.2.1 s v)
    (u.2.2 a _ _ c.2).1).symm, (Hop.passes _ _ _ _ _ _ _ _ L o o' _ (profile_of u.2.1)).2.1 _ _ (u.2.2 a _ _ c.2).2⟩⟩
theorem marked_comp (u : ∀ x s, o x → ∃ y, Leans o' y k ∧ L.host x s = (·, s) <$> y)
    (v : ∀ x s, o' x → ∃ y, Leans o'' y k' ∧ L'.host x s = (·, s) <$> y) (x s) (hx : o x) :
    ∃ y, Leans o'' y (k + k') ∧ (L.comp L').host x s = (·, s) <$> y := by
  obtain ⟨y, e₁, e₂⟩ := u x s.1 hx
  obtain ⟨y', e₃, e₄⟩ := leans_inner v e₁ s.2
  refine ⟨y', e₃, ?_⟩
  show (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve (L'.inner L.V) s.2 = _
  rw [e₂, Common.serve_map, e₄, Functor.map_map, Functor.map_map]; rfl
theorem Pays.then (u : Pays p L f o o' k w l m) (v : Is L' g o' o'' 0 w' m') :
    Pays p (L.comp L') (fun A => g (f A)) o o'' k (w + (m + 1) * w') l ((m + 1) * m') := by
  obtain ⟨_, a⟩ := v.2.calls; obtain ⟨_, b⟩ := v.2.sends
  refine ⟨fun A => (Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ L L' A).trans ((v.1 _).trans (congrArg g (u.1 A))), marked_comp u.2.1 v.2.marked,
    fun h A M s => ⟨own_mono (own_oracles v.2.profile le_rfl a (u.2.2 h A M s).1 (u.2.2 h A M s).2) ?_,
      own_mono (own_messages v.2.profile b (u.2.2 h A M s).2) ?_⟩⟩ <;> nlinarith [Nat.zero_le (w' * M), Nat.zero_le (m' * M)]
theorem Pays.mono (u : Pays p L f o o' k w l m) (b : w ≤ w') (c : m ≤ m') : Pays p L f o o' k w' l m' :=
  ⟨u.1, u.2.1, fun h A M s => ⟨own_mono (u.2.2 h A M s).1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ b) _),
    own_mono (u.2.2 h A M s).2 (Nat.mul_le_mul_right _ c)⟩⟩
theorem Pays.congr (u : Pays p L f o o' k w l m) (e : ∀ A j, f A j = f' A j) : Pays p L f' o o' k w l m :=
  ⟨fun A => (u.1 A).trans (funext (e A)), u.2⟩
/-- A game with nothing below may follow a layer that passes calls. The profile at one gives the count of private calls. -/
theorem Pays.behind {ι : Type} {S : Layer I' R' α' ι Nothing β} {o''} (u : Is L f o o' k w m) (pr : L.Profile o o' (max · 2))
    (ne : (I → Prog Q R α) → Nonempty α') (v : Pays p S S.run o' o'' 1 w' l 0) (st : S.Steps o' (messages o'') (fun _ => True) 0) :
    Pays p (L.comp S) (fun A => S.run (f A)) o o'' 2 (2 * w + (m + 1) * w') l 0 := by
  obtain ⟨_, a⟩ := u.2.calls; obtain ⟨_, b⟩ := u.2.sends
  have c := Hop.Pass.profile_comp pr (profile_of v.2.1)
  refine ⟨fun A => (Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ L S A).trans (congrArg S.run (u.1 A)),
    fun x s hx => let ⟨y, e, a⟩ := c x s hx; ⟨y, leans_of_weigh (a 1), e⟩, fun h A M s => ?_⟩
  have := ne A
  have a' := (Hop.owns _ _ _ _ _ _ _ _ L o _ A M s).1 _ _ a
  have b' := (Hop.owns _ _ _ _ _ _ _ _ L o _ A M s).1 _ _ b
  exact ⟨own_mono (own_behind (K := 2) (profile_of v.2.1) one_le_two le_rfl a' b' fun B s' => (v.2.2 h B _ s').1)
    (by nlinarith [Nat.zero_le (w' * M)]), own_mono (own_messages (profile_of v.2.1) st b') (by simp)⟩
/-- Steps of w calls that raise a credit by k at most, and a last step that spends it. -/
theorem own_paced {c : Q' ⊕ L.Z → Bool} {B : L.σ → Prop} {ψ : L.σ → ℕ} (first : ∀ i, Law.Spends c (L.first i) w fun y _ => B y.2 ∧ ψ y.2 ≤ k)
    (host : ∀ x s, ¬ o x → B s → Law.Spends c (L.host x s) w fun y _ => B y.2 ∧ ψ y.2 ≤ ψ s + k)
    (last : ∀ a s, B s → Law.Calls c (L.last a s) (l + ψ s)) {A M} (s : Sends o A M) : L.Own o c A ((w + k) * (M + 2) + l) := by
  have mine (p : Prog Q R α) : ∀ t j n, Law.Calls (!o ·) p j → B t → (w + k) * j + ψ t + l ≤ n → L.Mine o c p t n := by
    induction p with
    | ret a => exact fun t j n _ b e => Law.calls_mono (last a t b) (by omega)
    | draw q g ih => exact fun t j n u b e y hy => ih y t j n (u y hy) b e
    | ask x g ih =>
      intro t j n u b e
      show (if o x then _ else _)
      split_ifs with hx
      · exact fun r => ih r t _ n (u.2 r) b (le_trans (by gcongr; exact Nat.sub_le ..) e)
      · have u1 : 1 ≤ j := by simpa [hx] using u.1
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' u1
        rw [Nat.mul_succ] at e
        exact Pass.spends_up (host x t hx b) (by omega) fun y _ m' hy e' => ih _ _ j _ (by simpa [hx] using u.2 y.1) hy.1 (by omega)
  exact fun i => Pass.spends_up (first i) (by rw [Nat.mul_add]; omega) fun y _ m' hy e => mine _ _ M _ (s _) hy.1 (by rw [Nat.mul_add] at e; omega)
/-- A layer that answers each marked call by one call is a game by Born's rule, beside its private oracles. -/
theorem Pays.born {q d h : ℕ} {L : Layer I R α Unit V Prop} {f} (c : Pays p L f o (fun _ => true) 0 w l m) (ν : (z : Z) → PMF (V z))
    {𝒜 : _root_.Quantum.Attacker I Q R α} (u : 𝒜.Caps o 1 q d h) :
    ByBorn (laws ν L.ν) ((𝒜.through L).tree ()) 𝒜.start ((Env.random ν).Pr (L.run 𝒜.shadow ())) := by
  have pw : Law.Pointwise o (fun _ => true) 1 L.host := by
    have := pointwise_of c.2.1
    rwa [show (Sum.elim (fun _ => true) fun _ => true : Z ⊕ L.Z → Bool) = fun _ => true from funext fun | .inl _ | .inr _ => rfl] at this
  rw [Layer.run, Links.Join.random_aside ν L.ν (laws ν L.ν) (fun _ => rfl) fun _ => rfl]
  exact byBorn _ u.1 (Plays.after (pre := L.first ()) (Prog.Calls.none _ 0).law fun y =>
    Plays.loose (p := 𝒜.shadow y.1) ⟨.refl _, u.2 _⟩ pw L.last y.2)
end Graupel.Keygen.Quantum.Joins
