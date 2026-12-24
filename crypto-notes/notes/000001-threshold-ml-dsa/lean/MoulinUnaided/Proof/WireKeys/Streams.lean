import Common.Channels.Proof.Open
import Common.Channels.Statement.Prf
import Common.Threshold.Proof.Simulate
/-! # A step on real messages reads few streams -/
noncomputable section
namespace MoulinUnaided.WireKeys
open Classical Finset Function Common Common.Channels Common.Threshold Suite
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem calls_then {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : p.Calls o a) (l : Leaves P p)
    (hf : ∀ x, P x → (f x).Calls o b) : (p >>= f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x l).mono (Nat.le_add_left ..)
  | draw d k ih => exact fun c => ih c (hp c) (l c)
  | ask x k ih => exact ⟨hp.1.trans (Nat.le_add_right ..), fun r => (ih r (hp.2 r) (l r)).mono (by have := hp.1; omega)⟩
theorem calls_serve {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k m : ℕ}
    (hh : ∀ x s, I s → (h x s).Calls o' (k * (o x).toNat) ∧ Leaves (fun r => I r.2) (h x s)) {p : Prog Q R α} (hp : p.Calls o m)
    {s : σ} (hs : I s) : (p.serve h s).Calls o' (k * m) := by
  induction p generalizing m s with
  | ret => trivial
  | draw d f ih => exact fun c => ih c (hp c) hs
  | ask x f ih =>
    refine (calls_then (hh x s hs).1 (hh x s hs).2 fun r hr => ih r.1 (hp.2 r.1) hr).mono (le_of_eq ?_)
    rw [← mul_add, Nat.add_sub_cancel' hp.1]
theorem calls_mapM {f : α → Prog Q R β} {k : ℕ} (hf : ∀ x, (f x).Calls o k) (l : List α) : (l.mapM f).Calls o (l.length * k) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (hf x).bind_le (fun _ => ih.bind fun _ => .pure _ 0) (by simp [add_mul, add_comm])
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret => exact l
  | draw d k ih => exact fun c => ih c (l c)
  | ask x k ih => exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => ih r (l r)
theorem leaves_serve {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret => exact l
  | draw d k ih => exact fun c => ih c (l c) s
  | ask x k ih => exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => ih r.1 (l r.1) r.2
theorem handles_of_calls {O H X Y : Type} {RO : O → Type} {D : Prog (O ⊕ H × X) (Two RO fun _ => Y) Prop} {k n : ℕ} {s : Finset H}
    (h : D.Calls Sum.isRight k) (le : #s + k ≤ n) : Handles n D s := by
  induction D generalizing k s with
  | ret => trivial
  | draw d f ih => exact fun c => ih c (h c) le
  | ask x f ih =>
    cases x with
    | inl => exact fun r => ih r (h.2 r) le
    | inr y =>
      have a : 1 ≤ k := h.1
      have b := card_insert_le y.1 s
      exact ⟨by omega, fun r => ih r (h.2 r) (by show _ + (k - 1) ≤ n; omega)⟩
end
variable {Id : Type} [LinearOrder Id] {ρ : Rounds Id} {Γ : Suite ρ} {i n : _} {l : Γ.Local}
def isStream : Γ.Prim → Bool | .stream .. => true | _ => false
def Fits (a : ρ.At) : Prop := #(a.2 ∪ ρ.watchers a.1) ≤ ρ.N
def Small (l : Γ.Local) : Prop := ∀ a x, l.own a = some x → Fits a
theorem calls_peers {β : Type} (T : Finset Id) (h : #T ≤ ρ.N) (x : Id → Γ.Input) (g : Id → Γ.Stream → β) :
    (((T.erase i).sort (· ≤ ·)).mapM fun j => g j <$> stream j (x j)).Calls isStream ρ.N :=
  (calls_mapM (k := 1) (fun j => Prog.Calls.map (p := stream j (x j)) ⟨le_rfl, fun _ => trivial⟩) _).mono (by
    rw [length_sort, mul_one]; exact card_erase_le.trans h)
theorem fits {i a} (h : ρ.Member i a) : Fits a := by unfold Fits; convert h.2
theorem Fits.left {a : ρ.At} (h : Fits a) : #a.2 ≤ ρ.N := (card_le_card subset_union_left).trans h
theorem Fits.right {a : ρ.At} (h : Fits a) : #(ρ.watchers a.1) ≤ ρ.N := (card_le_card subset_union_right).trans h
theorem calls_hear (s : Small l) (e : Γ.Proof) : (hear i l e).Calls isStream ρ.N ∧
    Leaves (fun r => Small r.2 ∧ (r.1 → ∀ a, e.passes = some a → Fits a)) (hear i l e) := by
  have no : ((pure (False, l) : Γ.Code (Prop × Γ.Local)).Calls isStream ρ.N ∧
      Leaves (fun r => Small r.2 ∧ (r.1 → ∀ a, e.passes = some a → Fits a)) (pure (False, l) : Γ.Code (Prop × Γ.Local))) := ⟨trivial, s, nofun⟩
  have all {β : Type} (p : Γ.Code β) : Leaves (fun _ => True) p := Leaves.of_forall (fun _ => trivial) p
  cases e with
  | none => exact no
  | commitments a L tags =>
    simp only [hear]; split
    · rename_i h; split_ifs
      · exact no
      · exact ⟨((calls_peers _ (s _ _ h).left _ _).map).bind fun _ => .pure _ 0, (all _).bind fun _ _ => ⟨s, fun _ => nofun⟩⟩
    · exact no
  | openings a r tags =>
    simp only [hear]; split
    · rename_i h
      have f : Fits a := by unfold Local.basis at h; split_ifs at h with c; exact not_lt.1 c
      split_ifs
      · exact no
      · refine ⟨((calls_peers _ f.left _ _).map).bind (b := 0) fun _ => Prog.Calls.bind_le (calls_mapM (k := 0) (fun _ => ?_) _) (fun _ => .pure _ 0) le_rfl,
          (all _).bind fun _ _ => (all _).bind fun _ _ => ⟨s, fun _ _ e => by cases e; exact f⟩⟩
        exact Prog.Calls.map ⟨le_rfl, fun _ => trivial⟩
    · exact no
  | passed a tags past =>
    simp only [hear]; split_ifs with c
    · exact no
    · have f : Fits a := not_lt.1 fun h => c (.inr (.inr (.inl h)))
      exact ⟨((calls_peers _ f.left _ _).map).map, Leaves.map _ (Leaves.of_forall (fun _ => ⟨s, fun _ _ e => by cases e; exact f⟩) _)⟩
theorem own_after {V D : Type} (e : Γ.Proof) (x : Act ρ V D) : (l.after i n e x).own = l.own := by
  cases x <;> simp only [Local.after] <;> repeat' first | rfl | split
theorem calls_emit (s : Small l) (e : Γ.Proof) (x) (f : ∀ a, x = .passes a → Fits a) :
    (emit i n e l x).Calls isStream (2 * ρ.N) ∧ Leaves (fun r => Small r.2) (emit i n e l x) := by
  have after {V D : Type} (x : Act ρ V D) : Small (l.after i n e x) := fun a y h => s a y (own_after e x ▸ h)
  have all {β : Type} (p : Γ.Code β) : Leaves (fun _ => True) p := Leaves.of_forall (fun _ => trivial) p
  cases x with
  | send a x =>
    simp only [emit]; split_ifs with c
    · exact ⟨((calls_peers _ (fits c.1).left _ _).map.map).mono (by omega), Leaves.map _ (Leaves.of_forall (fun _ => after (.send a x : Act ρ ρ.V ρ.D)) _)⟩
    · exact ⟨trivial, s⟩
  | commit a x =>
    simp only [emit]; split_ifs with c
    · refine ⟨((calls_peers _ (fits c.1).left _ _).map).bind_le (b := ρ.N) (fun _ _ => ⟨Nat.zero_le _, fun _ =>
        (calls_peers _ (fits c.1).left _ _).bind fun _ => .pure _ 0⟩) (by omega),
        (all _).bind fun _ _ => (all _).bind fun _ _ => (all _).bind fun _ _ => (all _).bind fun _ _ a' y h => ?_⟩
      by_cases e : a' = a
      exacts [e ▸ fits c.1, s a' y ((@update_of_ne _ _ (_) _ _ e _ _).symm.trans h)]
    · exact ⟨trivial, s⟩
  | release a =>
    simp only [emit]; split
    · rename_i h; exact ⟨((calls_peers _ (s _ _ h).left _ _).map).mono (by omega), Leaves.map _ (Leaves.of_forall (fun _ => after _) _)⟩
    · exact ⟨trivial, s⟩
  | passes a =>
    simp only [emit]; split_ifs
    · exact ⟨((calls_peers _ (f a rfl).right _ _).map).mono (by omega), Leaves.map _ (Leaves.of_forall (fun _ => after _) _)⟩
    · exact ⟨trivial, after _⟩
  | follow m => exact ⟨trivial, after (.follow m : Act ρ ρ.V ρ.D)⟩
theorem calls_emitAll (e : Γ.Proof) (xs) (f : ∀ a, .passes a ∈ xs → Fits a) (s : Small l) :
    (emitAll (emit i n e) xs l).Calls isStream (xs.length * (2 * ρ.N)) ∧ Leaves (fun r => Small r.2) (emitAll (emit i n e) xs l) := by
  induction xs generalizing l with
  | nil => exact ⟨trivial, s⟩
  | cons x xs ih =>
    have a := calls_emit (i := i) (n := n) s e x fun a h => f a (h ▸ List.mem_cons_self)
    have b {l} := ih (l := l) fun a h => f a (List.mem_cons_of_mem _ h)
    exact ⟨(calls_then a.1 a.2 fun r h => (b h).1.bind fun _ => .pure _ 0).mono (by simp [add_mul, add_comm]),
      a.2.bind fun r h => (b h).2.bind fun _ h => h⟩
end MoulinUnaided.WireKeys
