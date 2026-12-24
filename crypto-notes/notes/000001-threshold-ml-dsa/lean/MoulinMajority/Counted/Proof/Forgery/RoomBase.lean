import MoulinMajority.Counted.Proof.Programs.LawMaskBase
import MoulinMajority.Counted.Proof.Programs.TopJoin
open Common Cost
noncomputable section
namespace MoulinMajority.Counted.Forgery.Room
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common MoulinMajority.Counted.Programs
open MoulinMajority.Counted.Programs.Mask (leaves_bind leaves_any leaves_via)
open Common (Layer)
open scoped ENNReal
variable {ι I Q α β γ σ I' Q' α' Z Z₀ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type}

def Pays (w : Q → ℕ) : Prog Q R α → ℕ → (α → Prop) → Prop
  | .ret a, _, P => P a
  | .draw _ k, n, P => ∀ b, Pays w (k b) n P
  | .ask x k, n, P => w x ≤ n ∧ ∀ r, Pays w (k r) (n - w x) P
abbrev Any : α → Prop := fun _ => True
variable {w : Q → ℕ} {w' : Q' → ℕ} {p : Prog Q R α} {n m N : ℕ} {P P' : α → Prop} {T : β → Prop}
theorem Pays.mono (h : Pays w p n P) (l : n ≤ N) (u : ∀ a, P a → P' a := by exact fun _ => id) : Pays w p N P' := by
  induction p generalizing n N with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem Pays.bind {f : α → Prog Q R β} (h : Pays w p n P) (u : ∀ a, P a → Pays w (f a) m T) (l : n + m ≤ N := by omega) :
    Pays w (p.bind f) N T := by
  induction p generalizing n N with
  | ret a => exact (u a h).mono (by omega)
  | draw q k ih => exact fun b => ih b (h b) l
  | ask x k ih => exact ⟨by have := h.1; omega, fun r => ih r (h.2 r) (by have := h.1; omega)⟩
theorem Pays.map {f : α → β} (h : Pays w p n fun a => T (f a)) : Pays w (f <$> p) n T := h.bind (m := 0) (fun _ g => g) le_rfl
theorem Pays.two {q : Prog Q R β} (f : α → β → γ) (h : Pays w p n Any) (h' : Pays w q m Any) : Pays w (f <$> p <*> q) (n + m) Any :=
  Pays.bind (p := f <$> p) (f := fun g => g <$> q) (P := Any) (Pays.map (T := Any) h) (fun _ _ => Pays.map (T := Any) h') le_rfl
theorem pays_mapM {f : ι → Prog Q R α} {c : ι → ℕ} (h : ∀ i, Pays w (f i) (c i) Any) (L : List ι) : Pays w (L.mapM f) (L.map c).sum Any := by
  induction L with
  | nil => trivial
  | cons i L ih => rw [List.mapM_cons]; exact (h i).bind (fun _ _ => ih.bind (m := 0) (fun _ _ => trivial) le_rfl) (by simp)
theorem Pays.via {g : (x : Q) → Prog Q' R' (R x)} (h : Pays w p n P) (u : ∀ x, Pays w' (g x) (w x) Any) : Pays w' (p.via g) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (u x).bind (fun r _ => ih r (h.2 r)) (by have := h.1; omega)
theorem Pays.serve {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Pays w p n P) (u : ∀ x s, Pays w' (g x s) (w x) Any) (s : σ) :
    Pays w' (p.serve g s) n fun r => P r.1 := by
  induction p generalizing n s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact (u x s).bind (fun r _ => ih r.1 (h.2 r.1) r.2) (by have := h.1; omega)
theorem Pays.right {p : Prog (Q ⊕ Z) (Two R V) α} (h : Pays (Sum.elim w fun _ => 0) p n P) :
    Pays (Sum.elim w fun _ => 0) (Common.right (V₀ := V₀) p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem leaves_mono (h : Leaves P p) (u : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_map {f : α → β} (h : Leaves (fun a => T (f a)) p) : Leaves T (f <$> p) := leaves_bind h fun _ g => g
theorem leaves_all {f : α → β} (h : ∀ a, T (f a)) : Leaves T (f <$> p) := leaves_bind (leaves_any p) fun a _ => h a
theorem leaves_right {p : Prog (Q ⊕ Z) (Two R V) α} (h : Leaves P p) : Leaves P (right (V₀ := V₀) p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x <;> exact fun r => ih r (h r)
theorem Pays.grows {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {μ : σ → ℕ} (h : Pays w p n P)
    (u : ∀ x s, Leaves (fun r => μ r.2 ≤ μ s + w x) (g x s)) (s : σ) : Leaves (fun r => P r.1 ∧ μ r.2 ≤ μ s + n) (p.serve g s) := by
  induction p generalizing n s with
  | ret a => exact ⟨h, Nat.le_add_right ..⟩
  | draw q k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact leaves_bind (u x s) fun r l => leaves_mono (ih r.1 (h.2 r.1) r.2) fun _ e => ⟨e.1, by have := h.1; omega⟩

variable {I'' Q'' α'' : Type} {R'' : Q'' → Type} {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''}
theorem pays_comp {w'' : Q'' → ℕ} {x s} {P : R x × L.σ → Prop} (h : Pays (Sum.elim w' fun _ => 0) (L.host x s.1) n P)
    (u : ∀ y t, Pays (Sum.elim w'' fun _ => 0) (L'.host y t) (w' y) Any) :
    Pays (Sum.elim w'' fun _ => 0) ((L.comp L').host x s) n fun r => P (r.1, r.2.1) :=
  Pays.map (h.serve (g := L'.inner L.V) (fun | .inl y, t => (u y t).right | .inr _, _ => ⟨le_rfl, fun _ => trivial⟩) s.2)
theorem grows_comp {μ : L'.σ → ℕ} {x s} {P : R x × L.σ → Prop} (h : Pays (Sum.elim w' fun _ => 0) (L.host x s.1) n P)
    (u : ∀ y t, Leaves (fun r => μ r.2 ≤ μ t + w' y) (L'.host y t)) :
    Leaves (fun r => P (r.1, r.2.1) ∧ μ r.2.2 ≤ μ s.2 + n) ((L.comp L').host x s) :=
  leaves_map (h.grows (g := L'.inner L.V) (fun | .inl y, t => leaves_right (u y t) | .inr _, _ => fun _ => le_rfl) s.2)
theorem grows_limited {μ : L.σ → ℕ} {o N d} (u : ∀ x s, Leaves (fun r => μ r.2 ≤ μ s + w x) (L.host x s)) (x s) :
    Leaves (fun r => μ r.2.2 ≤ μ s.2 + w x) ((limited' L o N d).host x s) := by
  dsimp only [limited']; split_ifs
  exacts [leaves_map (u x s.2), leaves_map (u x s.2), Nat.le_add_right ..]
theorem sim_leaves {δ : ℝ≥0∞} {J : Port Q R} {P : β → γ → ℕ → Prop} {p : Prog Q R β} {m : _root_.Cost.Run γ} (h : Sim δ J P p m) {T : β → Prop} :
    Leaves T p → Sim δ J (fun a y g => P a y g ∧ T a) p m := by
  induction h with
  | ret h => exact fun l => .ret ⟨h, l⟩
  | ask hc _ ih => exact fun l => .ask hc fun r w hr => ih r w hr (l r)
  | draw C b hC _ ih => exact fun l => .draw C b hC fun z hz => ih z hz (l _)
  | alike h h' _ ih => exact fun l => .alike h h' (ih (h.2.leaves l))
theorem keeps {G : Setup} {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α'} {E δ b M J S rα rI' rα' f start out next}
    (C : Upper E δ b M L J S rα rI' rα' f start out next) {A : L.σ → Prop} (h : ∀ i v, rI' i v → Leaves (fun r => A r.2) (L.first i))
    (h' : ∀ x s, ¬ ByteMove.isOra x → A s → Leaves (fun r => A r.2) (L.host x s)) :
    Upper E δ b M L J (fun k s t => S k s t ∧ A s) rα rI' rα' f start out next where
  first i v hi := (sim_leaves (C.first i v hi) (h i v hi)).mono fun _ _ _ ⟨⟨a, k, c, d⟩, e⟩ => ⟨a, k, ⟨c, e⟩, d⟩
  ans x v s t k hx hc hS := C.ans x v s t k hx hc hS.1
  host x v s t k hx hc hS := (sim_leaves (C.host x v s t k hx hc hS.1) (h' x s hx hS.2)).mono fun _ _ _ ⟨⟨a, k, c, d⟩, e⟩ => ⟨a, k, ⟨c, e⟩, d⟩
  last a v s t k hv hS := C.last a v s t k hv hS.1
end MoulinMajority.Counted.Forgery.Room
