import Graupel.Moves.Witness.LimitSpec
import Graupel.Moves.Witness.LimitTools
import Graupel.Witness.Resharing.Run
/-! # The terms on the lattice problems are 0, and rules along rounds with no fall -/
noncomputable section
namespace Graupel.Reshare.Moves.Control.Paths
open Classical Finset Function Common Common.Threshold
open Graupel.Adaptive.Control (Long Bad top)
open Graupel.Adaptive.After (leaves_through leaves_via')
open Graupel.Adaptive.After.Control (bad_none no_lower no_key no_dealt no_ideal)
open Graupel.Reshare.AfterKeygen (title)
open Graupel.Reshare.Control (Said)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α σ : Type}

/-! ## From the layer front to the limit -/
attribute [local irreducible] Leaves Adaptive.After.Dealt.table Adaptive.After.Ideal.table in
theorem reads : Sources fun S D table => ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (A : Adversary F S),
    (∀ i, Leaves Bad ((front F S).run A i)) → Reads F A D table := by
  have all {S : Source} (D : Adaptive.After.Drift S) (table : Bool → Adaptive.After.Caller S → ℝ)
      (zero : ∀ rel B, (∀ i, Leaves Bad (B i)) → table rel B = 0) (E L kem) (F : Prims E L (Kem.CT kem)) (A : Adversary F S)
      (h : ∀ i, Leaves Bad ((front F S).run A i)) : Reads F A D table := fun rel ε δ γ q M n => by
    have b (i) : Leaves Bad (central F A i) := leaves_through (fun _ h => h) bad_none (leaves_through (fun _ h => h) bad_none h) i
    unfold limit least
    dsimp only
    generalize central F A = B at b ⊢
    rw [zero rel B b, (no_lower D b rel).1, (no_lower D b rel).2, no_key D b rel, add_zero, add_zero, mul_zero]
  exact ⟨all _ _ fun rel _ => no_dealt rel, all _ _ fun rel _ => no_ideal rel⟩
section
variable {Q β : Type} {R : Q → Type}
theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_skip {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
  (top p).bind fun a _ => h a
theorem leaves_staged {I I' Q' α' C D Z τ : Type} {R' : Q' → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
    {host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {last} {lost : α'} {first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)} {early choose}
    {move : D → _} {P : α → Prop} {P' : α' → Prop} (h : ∀ a s, P a → Leaves P' (last a s)) (u : P' lost) {A} (v : ∀ i, Leaves P (A i)) (i) :
    Leaves P' ((Adaptive.After.staged (C := C) ν host last lost first early choose move).run A i) := by
  refine Key.leaves_run _ v ?_ i
  rintro f (_ | ⟨_ | _, _⟩) w; exacts [u, u, h f _ w]
end
theorem bad_ite (f : Bytes × Sig) (c : Prop) [Decidable c] (l : c → Long f.2) : Bad (if c then some f else none) := by
  split_ifs with h
  exacts [by rintro _ ⟨rfl⟩; exact l h, bad_none]
attribute [local irreducible] Leaves in
theorem long_bad {A : Adversary F S} (h : ∀ y, Leaves (fun f => Long f.2) (A y)) (i) : Leaves Bad ((front F S).run A i) := by
  unfold front
  exact leaves_staged (fun f g l => leaves_pure (bad_ite f _ fun _ => l)) bad_none h i

/-! ## Rounds with no fall -/
theorem walk_round {u : Rule (Move.Reply (S := scheme F)) σ} {ek q run x} {I : List Number → σ → Prop} {G : Number → Said kem.CT → Prop}
    (none' : ∀ k, G k none) (h : ∀ k l s, I (k :: l) s → Walk u (say F (q.seat k) run (x k)) s fun y => I l y.2 ∧ G k y.1)
    (l : List Number) {s} (i : I l s) :
    Walk u (round F ek q run x l fun _ => none) s fun y => I [] y.2 ∧ (y.1.2 = fun _ => none) ∧ ∀ k, G k (y.1.1 k) := by
  induction l generalizing s with
  | nil => exact ⟨i, rfl, none'⟩
  | cons k l ih =>
    refine Walk.bind (P := fun y => I l y.2 ∧ (y.1.2 = fun _ => none) ∧ G k y.1.1) (Walk.map ((h k l s i).mono fun y v => ⟨v.1, rfl, v.2⟩)) ?_
    rintro ⟨⟨y, _⟩, s⟩ ⟨a, rfl, b⟩
    refine Walk.map ((ih a).mono fun r ⟨a, c, d⟩ => ⟨a, c, fun j => ?_⟩)
    by_cases e : j = k
    · subst e; simpa using b
    · simpa [e] using d j
/-- A round whose steps each keep I at the cost w. -/
theorem walk_plain {u : Rule (Move.Reply (S := scheme F)) σ} {ek q run x} {I : ℕ → σ → Prop} {w n : ℕ} {P : Number → Prop} [DecidablePred P]
    {G : Said kem.CT → Prop} (none' : G none) (less : ∀ n m s, m ≤ n → I n s → I m s)
    (h : ∀ k n s, P k → I (n + w) s → Walk u (say F (q.seat k) run (x k)) s fun y => I n y.2 ∧ G y.1) {s} (i : I (n + 256 * w) s) :
    Walk u (round F ek q run x (univ.filter P).toList fun _ => none) s fun y => I n y.2 ∧ (y.1.2 = fun _ => none) ∧ ∀ k, G (y.1.1 k) :=
  (walk_round (I := fun l s => (∀ k ∈ l, P k) ∧ I (n + l.length * w) s) (G := fun _ => G) (fun _ => none')
    (fun k l s a => (h k _ s (a.1 k (.head _)) (by simpa [add_mul, add_assoc] using a.2)).mono fun _ v => ⟨⟨fun j m => a.1 j (.tail _ m), v.1⟩, v.2⟩) _
    ⟨by simp, less _ _ _ (by have := card_le_univ (univ.filter P); simp only [length_toList, Fintype.card_fin] at this ⊢; gcongr) i⟩).mono
    fun _ v => ⟨by simpa using v.1.2, v.2⟩
theorem walk_takes {u : Rule (Move.Reply (S := scheme F)) σ} {I : List (Seat L) → σ → Prop}
    (h : ∀ i l s, I (i :: l) s → Walk u (fall F i) s fun y => I l y.2) (l z) {s} (i : I l s) : Walk u (takes F l z) s fun y => I [] y.2 := by
  induction l generalizing s z with
  | nil => exact i
  | cons j l ih => exact (h j l s i).bind fun y v => ih _ v
theorem walk_signs {u : Rule (Move.Reply (S := scheme F)) σ} {I : σ → Prop} (h : ∀ z s, I s → Walk u (call (.oracle (.inl z))) s fun y => I y.2)
    (y msg x) {s} (i : I s) : Walk u (signWith F y msg x) s fun y => I y.2 :=
  (h _ _ i).bind fun _ i => (h _ _ i).bind fun _ i => (h _ _ i).bind fun _ i => (h _ _ i).bind fun _ i => i

/-! ## The copy of the log -/
/-- A program keeps its rule while it copies the log. -/
theorem Walk.wary {u : Rule (Move.Reply (S := scheme F)) σ} {y} {p : Player F (Bytes × Sig)} {s} {P : σ → Prop} (h : Walk u p s fun r => P r.2) :
    Walk u (wary F y p) s fun r => P r.2 := by
  refine Walk.map ((Walk.serve' (Sim := fun a _ b => b = a) ?_ h rfl).mono fun _ ⟨_, a, e⟩ => e ▸ a)
  rintro _ _ _ _ rfl c
  exact ⟨c, fun _ s' r => ⟨s', r, rfl⟩⟩
attribute [local irreducible] Leaves in
theorem fronting_log (f x g) : Leaves (fun r => r.2.log = noted g.log x r.1) (fronting F f x g) := by
  rcases x with z | ⟨i, run, x⟩ | i | _
  · exact Leaves.map _ (.of_forall (fun _ => rfl) _)
  · unfold fronting; dsimp only; split_ifs
    exacts [leaves_skip fun _ => leaves_skip fun _ => leaves_pure rfl, leaves_pure rfl]
  · unfold fronting; dsimp only; split_ifs
    · exact leaves_pure rfl
    all_goals exact leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ => leaves_pure rfl
  · exact leaves_pure rfl
attribute [local irreducible] Leaves Walk Bad in
theorem wary_bad {c d} {p : Given L kem → Player F (Bytes × Sig)} (i) : Leaves Bad ((front F S).run (around F S ∅ c d fun y => wary F y (p y)) i) := by
  have lift {β : Type} {P : β → Prop} {q : Lower E L kem β} (l : Leaves P q) : Walk ((free (Wide.Asked E L S)).beside Side.Ans)
      (q.via Adaptive.After.widen) () fun y => P y.1 := leaves_walk (by rintro (_ | _) <;> trivial) (leaves_via' _ l)
  have copy (y) : Walk ⟨fun _ _ => True, fun x w r w' => w' = noted w x r⟩ (wary F y (p y)) ⟨y, []⟩ fun r => Fit r.2 → Long r.1.2 := by
    refine Walk.map ((Walk.serve' (u := free _) (s := ()) (P := fun _ => True) (Sim := fun _ a b => b = a) (fun x _ _ _ e _ =>
      Walk.map (walk_call trivial fun _ _ r => ⟨(), trivial, e ▸ r⟩)) (leaves_walk (fun _ => trivial) (top _)) rfl).mono fun z ⟨_, _, e⟩ fit => ?_)
    dsimp only at e fit ⊢
    rw [if_pos (e ▸ fit)]
    exact Adaptive.After.Control.void_long
  unfold front
  refine walk_leaves (u := free _) (fun _ _ => trivial) (walk_around (J := fun y g _ => g.log = ⟨y, []⟩)
    (lift (P := fun y : Given L kem × Holding F => y.2.log = ⟨y.1, []⟩) (leaves_skip fun _ => leaves_skip fun _ =>
      leaves_skip fun _ => leaves_skip fun _ => leaves_pure rfl)) (fun _ _ _ _ m => (notMem_empty _ m).elim) fun y g _ j => ?_)
  refine Walk.map (walk_call trivial fun b _ _ => Walk.bind (lift (top _)) fun v _ => walk_bind.2 (walk_call trivial fun _ _ _ => walk_pure ?_))
  refine (Walk.serve' (Sim := fun w (g : Holding F) _ => g.log = w) (fun x w g _ e _ => (lift (fronting_log id x g)).mono fun y a => ⟨_, e ▸ a, rfl⟩)
    (copy _) (by dsimp only; rw [j])).mono fun y ⟨w, a, e⟩ => ⟨bad_none, ?_⟩
  subst e
  split_ifs with u
  exacts [walk_pure (by unfold Bad; rintro _ ⟨rfl⟩; exact a u.2), walk_pure bad_none]
attribute [local irreducible] Leaves Reads front around in
theorem mute : Mute := ⟨fun _ _ _ _ => ⟨fun _ h => reads.1 _ _ _ _ _ (long_bad (by unfold Long; exact h)), fun _ _ _ _ _ => reads.1 _ _ _ _ _ wary_bad⟩,
  fun _ _ _ _ => ⟨fun _ h => reads.2 _ _ _ _ _ (long_bad (by unfold Long; exact h)), fun _ _ _ _ _ => reads.2 _ _ _ _ _ wary_bad⟩⟩
theorem raider_calm (c d P₀ r P msg) : raider F S c d (calm P₀ r) P msg = around F S ∅ c d fun y => wary F y
    (moving F y 0 (F.hash (title d.handle y.1)) ⟨P₀, r, fun _ => ∅⟩ (fun _ => none) >>= fun v => takes F (P.toList.map (r, ·)) v.2 >>= fun z =>
      signWith F y msg (∑ i ∈ P, lagrange P i • (z (r, i)).elim 0 (shareOf ·.1))) := by
  refine congrArg (around F S ∅ c d) (funext fun y => congrArg (wary F y) ?_)
  exact (LawfulMonad.bind_assoc ..).trans (LawfulMonad.bind_assoc ..)
end Graupel.Reshare.Moves.Control.Paths
