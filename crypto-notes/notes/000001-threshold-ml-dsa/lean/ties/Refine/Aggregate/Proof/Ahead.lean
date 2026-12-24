import Common.Tools.Same
import Refine.Aggregate.Statement.Game
noncomputable section
namespace Refine.Aggregate
open Classical Common _root_.Aggregate Aggregate.Form

def fill {C V : Type} (T : C → Option V) (G : C → V) : C → V := fun c => (T c).getD (G c)

section
variable {Q C V α β γ : Type} {A : Q → Type} [Fintype C] [Fintype V] [Nonempty V]

omit [Fintype C] [Fintype V] [Nonempty V] in
theorem fill_update {T : C → Option V} {c : C} (h : T c = none) (G : C → V) (v : V) :
    fill (Function.update T c (some v)) G = fill T (Function.update G c v) := funext fun c' => by
  by_cases e : c' = c
  · subst e; simp [fill, h]
  · simp [fill, Function.update_of_ne e]

theorem redraw (c : C) (f : (C → V) → Prog Q A γ) :
    (sample (unif V) >>= fun v => sample (unif (C → V)) >>= fun G => f (Function.update G c v)).Same
      (sample (unif (C → V)) >>= f) := by
  let e : V × (C → V) → V × (C → V) := fun z => (z.2 c, Function.update z.2 c z.1)
  have he : Function.Involutive e := fun z => by simp [e]
  refine (Prog.Same.sample_pair _ _ fun v G => f (Function.update G c v)).trans ?_
  rw [← unif_prod]
  refine (Prog.Same.sample_unif_equiv (he.toPerm e) fun z => f z.2).trans ?_
  rw [unif_prod]
  exact (Prog.Same.sample_pair _ _ fun _ G => f G).symm.trans (Prog.Same.sample_const _ _)

theorem fresh_fill {T : C → Option V} {c : C} (h : T c = none) (f : V → (C → V) → Prog Q A γ) :
    (sample (unif V) >>= fun v => sample (unif (C → V)) >>= fun G => f v (fill (Function.update T c (some v)) G)).Same
      (sample (unif (C → V)) >>= fun G => f (fill T G c) (fill T G)) := by
  refine Prog.Same.trans (.of_eq ?_) (redraw c fun G => f (fill T G c) (fill T G))
  congr 1; funext v; congr 1; funext G
  rw [fill_update h]
  congr 1
  simp [fill, h]

theorem ahead_then (p : Prog (Q ⊕ C) (Two A fun _ => V) α) (k : α → (C → V) → Prog Q A γ) (T : C → Option V) :
    (p.serve (keeps fun _ => unif V) T >>= fun r => sample (unif (C → V)) >>= fun G => k r.1 (fill r.2 G)).Same
      (sample (unif (C → V)) >>= fun G => p.via (withHash (fill T G)) >>= fun a => k a (fill T G)) := by
  induction p generalizing T with
  | ret a => exact .refl _
  | draw l n ih =>
    exact (Prog.Same.right (sample l) fun b => ih b T).trans
      (Prog.Same.sample_swap l _ fun b G => (n b).via (withHash (fill T G)) >>= fun a => k a (fill T G))
  | ask x n ih =>
    cases x with
    | inl q =>
      exact (Prog.Same.call_right q fun r => ih r T).trans (Prog.Same.sample_comm (unif (C → V)) (call q)
        fun G r => (n r).via (withHash (fill T G)) >>= fun a => k a (fill T G)).symm
    | inr c =>
      cases h : T c with
      | some v =>
        have e (G : C → V) : fill T G c = v := by simp [fill, h]
        refine Prog.Same.trans (.of_eq ?_) ((ih v T).trans (.of_eq ?_))
        · simp only [Prog.serve, keeps, h]; rfl
        · congr 1; funext G; rw [← e G]; rfl
      | none =>
        refine Prog.Same.trans (.of_eq ?_) ((Prog.Same.right (sample (unif V))
          fun v => ih v (Function.update T c (some v))).trans
            (fresh_fill h fun v G => (n v).via (withHash G) >>= fun a => k a G))
        simp only [Prog.serve, keeps, h]; rfl

theorem ahead_last (q : Prog C (fun _ => V) β) (k : β → Prog Q A γ) (T : C → Option V) :
    (q.serve (fun c log => keeps (fun _ => unif V) (.inr c) log) T >>= fun r => k r.1).Same
      (sample (unif (C → V)) >>= fun G => q.via (fun c => pure (fill T G c)) >>= k) := by
  induction q generalizing T with
  | ret a => exact (Prog.Same.sample_const _ _).symm
  | draw l n ih =>
    exact (Prog.Same.right (sample l) fun b => ih b T).trans
      (Prog.Same.sample_swap l _ fun b G => (n b).via (fun c => pure (fill T G c)) >>= k)
  | ask c n ih =>
    cases h : T c with
    | some v =>
      have e (G : C → V) : fill T G c = v := by simp [fill, h]
      refine Prog.Same.trans (.of_eq ?_) ((ih v T).trans (.of_eq ?_))
      · simp only [Prog.serve, keeps, h]; rfl
      · congr 1; funext G; rw [← e G]; rfl
    | none =>
      refine Prog.Same.trans (.of_eq ?_) ((Prog.Same.right (sample (unif V))
        fun v => ih v (Function.update T c (some v))).trans
          (fresh_fill h fun v G => (n v).via (fun c => pure (G c)) >>= k))
      simp only [Prog.serve, keeps, h]; rfl
end

theorem ahead {Q C V α β : Type} {A : Q → Type} [Fintype C] [Fintype V] [Nonempty V]
    (p : Prog (Q ⊕ C) (Two A fun _ => V) α) (fin : α → Prog C (fun _ => V) β) :
    (do let (a, log) ← p.serve (keeps fun _ => unif V) fun _ => none
        let (b, _) ← (fin a).serve (fun c log => keeps (fun _ => unif V) (.inr c) log) log
        pure (a, b) : Prog Q A (α × β)).Same
    (do let G ← sample (unif (C → V))
        let a ← p.via (withHash G)
        let b ← (fin a).via fun c => pure (G c)
        pure (a, b)) :=
  (Prog.Same.right _ fun r : α × (C → Option V) => ahead_last (fin r.1) (fun b => pure (r.1, b)) r.2).trans
    (ahead_then p (fun a G => (fin a).via (fun c => pure (G c)) >>= fun b => pure (a, b)) fun _ => none)

theorem below_verdict {Q C V σ : Type} {A : Q → Type} (G : C → V) (q : Prog C (fun _ => V) Prop)
    (k : (x : Q) → σ → Closed (A x × σ)) (s : σ) (P : Prop) (Φ : Prop → σ → Prop)
    (h : P → Leaves id (q.via fun c => (pure (G c) : Closed _))) (hΦ : ∀ ok : Prop, ok → P → Φ ok s) :
    (pure P : Closed Prop).Below
      ((q.via fun c => (pure (G c) : Prog Q A V)).serve k s >>= fun r => pure (Φ r.1 r.2)) := by
  induction q with
  | ret a => exact Prog.Below.pure fun hp => hΦ a (h hp) hp
  | draw l n ih =>
    exact (Prog.Below.of_same (Prog.Same.sample_const l _).symm).trans
      (Prog.Below.right (sample l) fun b => ih b fun hp => h hp b)
  | ask c n ih => exact ih (G c) h

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}

theorem played_below [Fintype F.proof.In] {Y : Type} (read : Y → F.Sub × F.proof.Pf)
    (B : (Fin U → Γ.PK) → D.Table → F.Salt → Prog (F.Call U ⊕ F.proof.In) (Two Call.Answer fun _ => F.proof.Out) Y)
    (win : (F.proof.In → F.proof.Out) → (Fin U → Γ.PK) → D.Table → F.Salt → Y → F.View U → Prop)
    (Φ : (Fin U → Γ.PK) → F.Sub → Prop → F.View U → Prop)
    (h : ∀ G pk T s₀ y v, win G pk T s₀ y v → F.admitted T v.lists (read y).1 ∧
      Leaves id ((F.proof.verify (F.stmt T s₀ (read y).1) (read y).2).via fun c => (pure (G c) : Closed _)) ∧
      ∀ ok : Prop, ok → Φ pk (read y).1 (ok ∧ F.admitted T v.lists (read y).1) v) :
    chance (do
      let G ← sample (unif (F.proof.In → F.proof.Out))
      let keys ← each U fun _ => Γ.keygen
      let T ← sample (unif D.Table)
      let s₀ ← sample (unif F.Salt)
      let (y, v) ← ((B (pub keys) T s₀).via (withHash G)).serve (host (fun u => (keys u).2)
        (fun u m => inside (Γ.sign (keys u).2 m)) fun _ => sample (unif F.Salt)) ⟨[], [], []⟩
      pure (win G (pub keys) T s₀ y v)) ≤
    chance (do
      let keys ← each U fun _ => Γ.keygen
      let r ← play (Adversary.machine (F := F) fun pk T s₀ => read <$> B pk T s₀) keys (← sample (unif D.Table))
        (← sample (unif F.Salt))
      pure (Φ (pub keys) r.sub r.accepted r.view)) := by
  refine Prog.Below.pr ?_ _
  let honest (keys : Fin U → Γ.PK × Γ.SK) : (c : F.Call U) → F.View U → Closed (c.Answer × F.View U) :=
    host (fun u => (keys u).2) (fun u m => inside (Γ.sign (keys u).2 m)) fun _ => sample (unif F.Salt)
  let Ψ (pk : Fin U → Γ.PK) (T : D.Table) (o : F.Sub) (ok : Prop) (v : F.View U) : Prop :=
    Φ pk o (ok ∧ F.admitted T v.lists o) v
  refine (Prog.Below.of_same (Prog.Same.sample_comm _ _ _)).trans (Prog.Below.right _ fun keys => ?_)
  refine (Prog.Below.of_same (Prog.Same.sample_comm _ _ _)).trans (Prog.Below.right _ fun T => ?_)
  refine (Prog.Below.of_same (Prog.Same.sample_comm _ _ _)).trans (Prog.Below.right _ fun s₀ => ?_)
  have same := ((ahead (B (pub keys) T s₀) fun y => F.proof.verify (F.stmt T s₀ (read y).1) (read y).2).serve
    (honest keys) ⟨[], [], []⟩).left fun r => (pure (Ψ (pub keys) T (read r.1.1).1 r.1.2 r.2) : Closed Prop)
  refine Prog.Below.trans ?_ ((Prog.Below.of_same same.symm).trans (.of_same (.of_eq ?_)))
  · simp only [serve_seq, serve_sample, bind_assoc, bind_map_left, serve_pure, pure_bind]
    refine Prog.Below.right _ fun G => Prog.Below.right _ fun r => ?_
    exact below_verdict G _ _ _ _ (Ψ (pub keys) T (read r.1).1) (fun hp => (h _ _ _ _ _ _ hp).2.1)
      fun ok hok hp => (h _ _ _ _ _ _ hp).2.2 ok hok
  · simp only [play, Adversary.machine, serve_seq, serve_map, bind_assoc, bind_map_left, serve_pure, pure_bind]
    rfl

def ending (Φ : (Fin U → Γ.PK) → F.Sub → Prop → F.View U → Prop) (M : F.Machine U) : Closed Prop := do
  let keys ← each U fun _ => Γ.keygen
  let r ← play M keys (← sample (unif D.Table)) (← sample (unif F.Salt))
  pure (Φ (pub keys) r.sub r.accepted r.view)
def forging (pk : Fin U → Γ.PK) (o : F.Sub) (ok : Prop) (v : F.View U) : Prop :=
  ∃ u e, ok ∧ e ∈ F.asserts o ∧ e.1 = pk u ∧ u ∉ v.corrupt ∧ (u, e.2) ∉ v.signed

theorem ending_forging (M : F.Machine U) : chance (ending forging M) = advantage M := rfl

theorem ending_draw {α : Type} (Φ) (l : PMF α) (B : α → F.Adversary U) :
    chance (ending Φ (Adversary.machine fun pk T s => sample l >>= fun a => B a pk T s)) =
      chance (sample l >>= fun a => ending Φ (B a).machine) := by
  refine Prog.Same.pr (.symm ?_) _
  refine (Prog.Same.sample_comm _ _ _).trans (.right _ fun keys => ?_)
  refine (Prog.Same.sample_comm _ _ _).trans (.right _ fun T => ?_)
  refine (Prog.Same.sample_comm _ _ _).trans (.right _ fun s₀ => .of_eq ?_)
  simp only [play, Adversary.machine, serve_seq, serve_sample, bind_assoc, bind_map_left]

end Refine.Aggregate
