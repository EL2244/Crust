import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Rime.Proof.OpenSessions.Game
import Shared.Games.Base.MeanRime
open Common Common.Hop
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q α β ι : Type} {R : Q → Type} (m : Sim ℓ W R) (K : Kept ℓ W)

theorem run_pure (a : α) : (pure a : M ℓ W R α) K = pure (a, K) := rfl
theorem run_bind (p : M ℓ W R α) (f : α → M ℓ W R β) : (p >>= f) K = p K >>= fun r => f r.1 r.2 := rfl
theorem run_map (f : α → β) (p : M ℓ W R α) : (f <$> p) K = (fun r => (f r.1, r.2)) <$> p K := rfl
theorem run_run (p : M ℓ W R α) : p.run K = p K := rfl
theorem run_up (p : Prog Q R α) : (up p : M ℓ W R α) K = (·, K) <$> p := rfl
theorem run_ask (x : Pt ℓ W) : ask m x K = (·, K) <$> m.h x K := rfl
theorem run_look (x : Pt ℓ W) : look m x K = (fun v => (v, (mark x v).elim K (K.note (.inl x)))) <$> m.h x K := rfl
theorem run_number (n : ℕ) : (number n : M ℓ W R ℕ) K = pure (K.next, { K with next := K.next + n }) := rfl
theorem run_ite (c : Prop) [Decidable c] (p p' : M ℓ W R α) : (if c then p else p') K = if c then p K else p' K := by
  split <;> rfl
theorem run_muOf (f : Bytes → Prog Q R Out) (k : PK) (msg : Bytes) : (muOf f k msg : M ℓ W R Dig) K =
    f k.encode >>= fun t => f (take 64 t ++ msg) >>= fun o => pure (B.take 64 o, K.note (.inr (take 64 t ++ msg)) (B.take 64 o)) := rfl
theorem each_succ {n : ℕ} (f : Fin (n + 1) → M ℓ W R α) : each (M := M ℓ W R) (n + 1) f =
    f 0 >>= fun a => each (M := M ℓ W R) n (fun i => f i.succ) >>= fun v => pure (Fin.cons a v) := rfl
theorem each_up {n : ℕ} (f : Fin n → Prog Q R α) : each (M := M ℓ W R) n (fun i => up (f i)) = up (each n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext K; rw [each_succ, ih]
    simp only [run_bind, run_up, run_pure, each, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]
theorem take_bytes (o : Out) : (B.take 64 o).bytes = take 64 o := by
  refine List.ext_getElem (by rw [B.bytes, take, List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i h1 h2 => ?_
  have : i < 64 := by rwa [B.bytes, List.length_ofFn] at h1
  simp only [B.bytes, take, B.take, B.slice, List.getElem_take, List.getElem_ofFn]
  rw [dif_pos (by omega)]; congr 1; ext; simp

theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem leaves_and {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun v => ih v (h v) (h' v)
theorem leaves_fmap {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  leaves_bind h fun _ h => h
def Post (P : Kept ℓ W → Prop) (p : M ℓ W R α) (P' : α → Kept ℓ W → Prop) : Prop := ∀ K, P K → Leaves (fun r => P' r.1 r.2) (p K)
variable {P : Kept ℓ W → Prop} {P' : α → Kept ℓ W → Prop} {P'' : β → Kept ℓ W → Prop}
theorem Post.pure {a : α} (h : ∀ K, P K → P' a K) : Post P (Pure.pure a : M ℓ W R α) P' := h
theorem Post.bind {p : M ℓ W R α} {f : α → M ℓ W R β} (h : Post P p P') (h' : ∀ a, Post (P' a) (f a) P'') : Post P (p >>= f) P'' :=
  fun K k => leaves_bind (h K k) fun r hr => h' r.1 r.2 hr
theorem Post.mono {p : M ℓ W R α} {P₀ : Kept ℓ W → Prop} {P₁ : α → Kept ℓ W → Prop} (h : Post P p P') (i : ∀ K, P₀ K → P K)
    (i' : ∀ a K, P' a K → P₁ a K) : Post P₀ p P₁ := fun K k => leaves_mono (h K (i K k)) fun r => i' r.1 r.2
theorem Post.map {p : M ℓ W R α} {f : α → β} (h : Post P p fun a => P'' (f a)) : Post P (f <$> p) P'' :=
  fun K k => leaves_fmap (h K k)
theorem Post.ite {c : Prop} [Decidable c] {p p' : M ℓ W R α} (h : c → Post P p P') (h' : ¬ c → Post P p' P') :
    Post P (if c then p else p') P' := by split <;> [exact h ‹_›; exact h' ‹_›]
theorem Post.up (p : Prog Q R α) : Post P (Sess.up p) fun _ => P := fun _ k => leaves_map p fun _ => k
theorem Post.ask (x : Pt ℓ W) : Post P (Sess.ask m x) fun _ => P := fun _ k => leaves_map _ fun _ => k
theorem Post.look (x : Pt ℓ W) (h : ∀ K y d, P K → P (K.note y d)) : Post P (Sess.look m x) fun _ => P :=
  fun K k => leaves_map _ fun v => by cases mark x v <;> [exact k; exact h _ _ _ k]
theorem Post.muOf (f : Bytes → Prog Q R Out) (k : PK) (msg : Bytes) (h : ∀ K y d, P K → P (K.note y d)) :
    Post P (Sess.muOf f k msg) fun _ => P :=
  fun _ hk => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => h _ _ _ hk
theorem Post.each {n : ℕ} {f : Fin n → M ℓ W R α} (h : ∀ i, Post P (f i) fun _ => P) : Post P (Common.each (M := M ℓ W R) n f) fun _ => P := by
  induction n with
  | zero => exact fun _ k => k
  | succ n ih => rw [each_succ]; exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => Post.pure fun _ k => k
theorem Post.mapM {l : List ι} {f : ι → M ℓ W R α} (h : ∀ i ∈ l, Post P (f i) fun _ => P) : Post P (l.mapM f) fun _ => P := by
  induction l with
  | nil => exact fun _ k => k
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun _ => (ih fun i hi => h i (by simp [hi])).bind fun _ => Post.pure fun _ k => k
end Rime.Sess
