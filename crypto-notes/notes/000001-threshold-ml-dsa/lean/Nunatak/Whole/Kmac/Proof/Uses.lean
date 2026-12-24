import Nunatak.Whole.Proof.Tools
import Common.Channels.Statement.Prf
/-! # The handles that a program calls

A rule of weakest preconditions for the set of handles that a program has called, and its passage through hosts that call no
other handle than the one asked. -/
noncomputable section
namespace Nunatak.Whole.Kmac
open Classical Function Common Common.Channels
variable {Q Q' H α β σ : Type} {R : Q → Type} {R' : Q' → Type} {hd : Q → Option H} {hd' : Q' → Option H}

/-- On each path, the result and the handles in `s` with those that the program calls meet `P`. -/
def Uses (hd : Q → Option H) : Prog Q R α → Set H → (α → Set H → Prop) → Prop
  | .ret a, s, P => P a s
  | .draw _ k, s, P => ∀ b, Uses hd (k b) s P
  | .ask x k, s, P => ∀ r, Uses hd (k r) (s ∪ {h | hd x = some h}) P
theorem Uses.mono {p : Prog Q R α} {s : Set H} {P P' : α → Set H → Prop} (h : Uses hd p s P) (i : ∀ a t, P a t → P' a t) :
    Uses hd p s P' := by
  induction p generalizing s with
  | ret a => exact i _ _ h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem Uses.bind {p : Prog Q R α} {f : α → Prog Q R β} {s : Set H} {P : α → Set H → Prop} {P' : β → Set H → Prop}
    (h : Uses hd p s P) (hf : ∀ a t, P a t → Uses hd (f a) t P') : Uses hd (p >>= f) s P' := by
  induction p generalizing s with
  | ret a => exact hf _ _ h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem Uses.map {p : Prog Q R α} (f : α → β) {s : Set H} {P : β → Set H → Prop} (h : Uses hd p s fun a => P (f a)) :
    Uses hd (f <$> p) s P := by
  rw [← bind_pure_comp]; exact h.bind fun _ _ r => r
theorem Uses.leaves {p : Prog Q R α} {s : Set H} {P : α → Set H → Prop} {P' : α → Prop} (h : Uses hd p s P) (h' : Leaves P' p) :
    Uses hd p s fun a t => P a t ∧ P' a := by
  induction p generalizing s with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
/-- An invariant of a host's state and the handles, with a budget of marked calls, holds at the end of a served run. -/
theorem Uses.serve {o : Q → Bool} {Inv : ℕ → σ → Set H → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x u s m, (o x).toNat ≤ m → Inv m u s → Uses hd' (h x u) s fun r => Inv (m - (o x).toNat) r.2)
    {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) {u : σ} {s : Set H} (hs : Inv m u s) :
    Uses hd' (p.serve h u) s fun r t => ∃ m', Inv m' r.2 t := by
  induction p generalizing u s m with
  | ret a => exact ⟨m, hs⟩
  | draw l k ih => exact fun b => ih b (hp b) hs
  | ask x k ih => exact (hh x u s m hp.1 hs).bind fun r _ hr => ih r.1 (hp.2 r.1) hr

/-- The program calls handles in `U` alone. -/
def Only (hd : Q → Option H) (U : Set H) (p : Prog Q R α) : Prop := ∀ s, Uses hd p s fun _ t => t ⊆ s ∪ U
namespace Only
variable {U : Set H}
theorem pure (a : α) : Only hd U (Pure.pure a : Prog Q R α) := fun _ => Set.subset_union_left
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Only hd U p) (hf : ∀ a, Only hd U (f a)) : Only hd U (p >>= f) := fun s =>
  (h s).bind fun a t ht => (hf a t).mono fun _ _ e => e.trans (Set.union_subset ht Set.subset_union_right)
theorem map {p : Prog Q R α} (h : Only hd U p) (f : α → β) : Only hd U (f <$> p) := fun s => Uses.map f (h s)
theorem mono {V : Set H} {p : Prog Q R α} (h : Only hd U p) (l : U ⊆ V) : Only hd V p := fun s =>
  (h s).mono fun _ _ e => e.trans (Set.union_subset_union_right _ l)
theorem sample (l : PMF α) : Only hd U (Common.sample l : Prog Q R α) := fun _ _ => Set.subset_union_left
theorem call (x : Q) (h : ∀ y, hd x = some y → y ∈ U) : Only hd U (Common.call x : Prog Q R (R x)) := fun _ _ =>
  Set.union_subset_union_right _ h
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x u, Only hd' U (h x u)) (p : Prog Q R α) (u : σ) :
    Only hd' U (p.serve h u) := by
  induction p generalizing u with
  | ret a => exact pure _
  | draw l k ih => exact fun s b => ih b u s
  | ask x k ih => exact (hh x u).bind fun r => ih r.1 r.2
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, Only hd U (f i)) : Only hd U (Common.each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (hf 0).bind fun _ => (ih fun i => hf i.succ).bind fun _ => pure _
end Only

/-- The set has at most `n` handles. -/
def Few (n : ℕ) (s : Set H) : Prop := ∃ T : Finset H, T.card ≤ n ∧ s ⊆ T
theorem Few.mono {n m : ℕ} {s t : Set H} (h : Few n t) (l : s ⊆ t) (l' : n ≤ m := by rfl) : Few m s :=
  let ⟨T, a, b⟩ := h; ⟨T, a.trans l', l.trans b⟩
/-- On each path, the handles in `s` with those that the program calls are at most `n`. -/
def Spans (hd : Q → Option H) (n : ℕ) (p : Prog Q R α) (s : Set H) : Prop := Uses hd p s fun _ => Few n
namespace Spans
variable {n : ℕ} {p : Prog Q R α} {s t : Set H}
theorem map (h : Spans hd n p s) (f : α → β) : Spans hd n (f <$> p) s := Uses.map f h
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x u, Only hd' {y | hd x = some y} (h x u)) (hp : Spans hd n p s)
    (l : t ⊆ s) (u : σ) : Spans hd' n (p.serve h u) t := by
  induction p generalizing s t u with
  | ret a => exact Few.mono hp l
  | draw l' k ih => exact fun b => ih b (hp b) l u
  | ask x k ih => exact (hh x u t).bind fun r _ e => ih r.1 (hp r.1) (e.trans (Set.union_subset_union_left _ l)) r.2
theorem via {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, Only hd' {y | hd x = some y} (h x)) (hp : Spans hd n p s) (l : t ⊆ s) :
    Spans hd' n (p.via h) t := by
  induction p generalizing s t with
  | ret a => exact Few.mono hp l
  | draw l' k ih => exact fun b => ih b (hp b) l
  | ask x k ih => exact (hh x t).bind fun r _ e => ih r (hp r) (e.trans (Set.union_subset_union_left _ l))
theorem few [∀ x, Nonempty (R x)] (h : Spans hd n p s) : Few n s := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact ih _ (h l.support_nonempty.some)
  | ask x k ih => exact (ih _ (h (Classical.arbitrary _))).mono Set.subset_union_left
end Spans

variable {O X Y Z : Type} {RO : O → Type} {RZ : Z → Type}
/-- The handle of a call of a solver against a PRF under many keys. -/
def handle : O ⊕ H × X → Option H | .inl _ => none | .inr y => some y.1
theorem Spans.aside (ν : (z : Z) → PMF (RZ z)) {hd : O → Option H} {n : ℕ} {p : Prog (O ⊕ Z) (Two RO RZ) α} {s : Set H}
    (h : Spans (Sum.elim hd fun _ => none) n p s) : Spans hd n (aside ν p) s := by
  refine Spans.map (h.serve (fun x T => ?_) le_rfl _) _
  rcases x with x | x
  · exact (Only.call x fun _ e => e).map _
  · simp only [keeps]; split
    exacts [.pure _, (Only.sample _).map _]
theorem Spans.handles [Nonempty Y] {n : ℕ} {D : Prog (Empty ⊕ H × X) (Two (fun _ => Unit) fun _ => Y) Prop} {s : Set H}
    (h : Spans handle n D s) {S : Finset H} (l : ↑S ⊆ s) : Handles n D S := by
  haveI : ∀ x : Empty ⊕ H × X, Nonempty (Two (fun _ => Unit) (fun _ => Y) x) := fun x => by cases x <;> infer_instance
  induction D generalizing s S with
  | ret a => trivial
  | draw l' k ih => exact fun b => ih b (h b) l
  | ask x k ih =>
    rcases x with e | y
    · exact e.elim
    have l' : ↑(insert y.1 S) ⊆ s ∪ {h | handle (O := Empty) (.inr y) = some h} := by
      rw [Finset.coe_insert]
      exact Set.insert_subset (.inr rfl) (l.trans Set.subset_union_left)
    obtain ⟨T, a, b⟩ := Spans.few (h (Classical.arbitrary Y))
    exact ⟨(Finset.card_le_card (Finset.coe_subset.1 (l'.trans b))).trans a, fun r => ih r (h r) l'⟩
end Nunatak.Whole.Kmac
