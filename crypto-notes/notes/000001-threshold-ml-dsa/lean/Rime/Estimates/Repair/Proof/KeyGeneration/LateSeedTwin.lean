import Rime.Estimates.Repair.Proof.KeyGeneration.LateSeedEarly
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} (C' : PieceSet G) (ld : Party G)

section
variable {g g' : (z : Ora T ⊕ Cell G) → Below T z}
theorem twin_map' {p q : Act T α} {f : α → β} (h : Twin g g' p q) : Twin g g' (f <$> p) (f <$> q) :=
  twin_bind (f := fun a => pure (f a)) (f' := fun a => pure (f a)) h fun _ => rfl
theorem twin_up {p q : Low T α} (h : fixed g p = fixed g' q) : Twin g g' (up p) (up q) := by
  unfold Twin; show fixed g (p >>= fun a => pure (some a)) = fixed g' (q >>= fun a => pure (some a))
  rw [fixed_bind, fixed_bind, h]; rfl
theorem fixed_via_eq {Q : Type} {R : Q → Type} {r r' : (x : Q) → Low T (R x)} (h : ∀ x, fixed g (r x) = fixed g' (r' x))
    (p : Prog Q R α) : fixed g (p.via r) = fixed g' (p.via r') := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show fixed g (r x >>= fun v => (k v).via r) = fixed g' (r' x >>= fun v => (k v).via r')
    rw [fixed_bind, fixed_bind, h]; congr 1; funext v; exact ih v
theorem twin_mapM {γ : Type} {f f' : γ → Act T α} (h : ∀ c, Twin g g' (f c) (f' c)) (l : List γ) :
    Twin g g' (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.mapM_cons, List.mapM_cons]; exact twin_bind (h c) fun _ => twin_bind ih fun _ => rfl
end
theorem calm_leadOf {ok : Ora T ⊕ Cell G → Prop} (s : Box' T) (C : PieceSet G) : Calm ok (fun _ => True) (leadOf s C) :=
  calm_seq (calm_true (calm_got _)) fun _ => calm_true (calm_starOf s _)
variable (g : M.Table (Below T) Key (Hd C') (Stem.Ans (G := G))) (s : Box' T)

theorem twin_keyOf (hs : Made s) (a j : Party G) : Twin (p7 C' g) (e8 C' g) (keyOf C' 7 s a j) (keyOf C' 8 s a j) := by
  unfold keyOf; exact twin_got fun _ _ => twin_got fun _ _ => twin_hidAt C' g s hs _ _ _
theorem twin_ownF (hs : Made s) (a : Party G) (u : Use) : Twin (p7 C' g) (e8 C' g) (ownF C' 7 s a u) (ownF C' 8 s a u) := by
  simp only [ownF, Nat.reduceLeDiff, ↓reduceIte]; exact twin_map' (twin_keyOf C' g s hs a a)
theorem twin_bothF (hs : Made s) (a j : Party G) (u : Use) : Twin (p7 C' g) (e8 C' g) (bothF C' 7 s a j u) (bothF C' 8 s a j u) := by
  simp only [bothF, Nat.reduceLeDiff, ↓reduceIte]; exact twin_must fun _ => twin_map' (twin_keyOf C' g s hs a j)
theorem fixed_serves (hs : Made s) (i : Party G) (k : Party G → Key) (x : Ask G T.P) :
    fixed (p7 C' g) (serves C' 7 s i k x) = fixed (e8 C' g) (serves C' 8 s i k x) := by
  cases x with
  | h x => exact congrArg PMF.pure (side_eq C' g (z := .inl (.s x)) rfl)
  | f y => exact congrArg PMF.pure (side_eq C' g (z := .inl (.f y)) rfl)
  | own u => simp only [serves]; rw [fixed_map, fixed_map]; exact congrArg _ (twin_ownF C' g s hs i u)
  | pair j u =>
    simp only [serves]; split
    · rw [fixed_map, fixed_map]; exact congrArg _ (twin_bothF C' g s hs _ _ u)
    · rfl

theorem twin_hid (hs : Made s) (x : Op T) (hx : HidOp x) :
    Twin (p7 C' g) (e8 C' g) (act C' ld 7 s x) (act C' ld 8 s x) := by
  have u : ∀ z, M.Side (locSeed C') z → p7 C' g z = e8 C' g z :=
    fun z h => (M.early_pull Stem.places (hpos C') (locSeed C') g (.inl h)).symm
  cases x with
  | dealt m j rest =>
    simp only [act]
    exact twin_got fun pid _ => twin_got fun y _ => twin_must fun _ => twin_map' (twin_hidAt C' g s hs _ _ _)
  | ident C =>
    simp only [act]
    exact twin_must fun _ => twin_pass (ok := fun _ => False) (calm_leadOf s C) (fun _ h => h.elim) fun m _ =>
      twin_got fun y _ => twin_bind (twin_hidAt C' g s hs _ _ _) fun r => rfl
  | tries =>
    simp only [act, Nat.reduceLeDiff, ↓reduceIte]
    exact twin_must fun _ => twin_pass (ok := fun _ => False) (calm_starOf s ld) (fun _ h => h.elim) fun m _ =>
      twin_got fun y _ => twin_bind (twin_hidAt C' g s hs _ _ _) fun r =>
        twin_pass (calm_triesOf (ok := M.Side (locSeed C')) (fun z h _ => side_calm C' h) C' ..) u fun _ _ => rfl
  | name gid vs =>
    simp only [act, settled]
    refine twin_got fun img _ => twin_got fun ⟨_, rho, sid, A⟩ _ => twin_must fun _ => twin_must fun _ =>
      twin_bind (twin_mapM (fun i => ?_) _) fun ok => twin_must fun _ => rfl
    split
    · exact twin_got fun a _ => twin_pass (ok := fun _ => False) (calm_discard (calm_true (calm_starOf s i))) (fun _ h => h.elim)
        fun _ _ => twin_bind (twin_up (fixed_via_eq (fixed_serves C' g s hs i _) _)) fun b => rfl
    · rfl
  | request i l free x =>
    simp only [act, settled]
    exact twin_got fun gr _ => twin_got fun ⟨E, k⟩ _ => twin_must fun _ => twin_must fun _ =>
      twin_bind (twin_up (fixed_via_eq (fixed_serves C' g s hs i k) _)) fun o => rfl
  | _ => cases hx
end Rime.Estimates.Repair.Still.Keygen.Shown
