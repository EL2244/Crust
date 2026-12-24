import MoulinUnaided.Proof.Whole.Committees.VaultKemDecaps
open _root_.Common Common.Coin Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Cipher
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {N : Hosts G} {ι κ α β : Type}

theorem mean_update [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] [Fintype (ι → β)] (i : ι) (g : (ι → β) → ℝ≥0∞) :
    (mean (Common.unif β) fun a => mean (Common.unif (ι → β)) fun v => g (update v i a)) = mean (Common.unif (ι → β)) g := by
  rw [mean_comm]
  convert (mean_flat_update i g).symm
theorem mean_updates [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype (ι → α)] [Fintype (κ → β)] (i : ι) (k : κ) (g : (ι → α) → (κ → β) → (κ → β) → ℝ≥0∞) :
    (mean (Common.unif α) fun a => mean (Common.unif β) fun b => mean (Common.unif β) fun c => mean (Common.unif (ι → α)) fun w =>
      mean (Common.unif (κ → β)) fun m => mean (Common.unif (κ → β)) fun u => g (update w i a) (update m k b) (update u k c)) =
    mean (Common.unif (ι → α)) fun w => mean (Common.unif (κ → β)) fun m => mean (Common.unif (κ → β)) fun u => g w m u := by
  rw [← mean_update i]
  refine congrArg _ (funext fun a => ?_)
  have e (b : β) : (mean (Common.unif β) fun c => mean (Common.unif (ι → α)) fun w => mean (Common.unif (κ → β)) fun m =>
      mean (Common.unif (κ → β)) fun u => g (update w i a) (update m k b) (update u k c)) = mean (Common.unif (ι → α)) fun w =>
      mean (Common.unif (κ → β)) fun m => mean (Common.unif (κ → β)) fun u => g (update w i a) (update m k b) u := by
    rw [mean_comm]
    refine congrArg _ (funext fun w => ?_)
    rw [mean_comm]
    exact congrArg _ (funext fun m => mean_update k (g (update w i a) (update m k b)))
  simp only [e]
  rw [mean_comm]
  exact congrArg _ (funext fun w => mean_update k fun m => mean (Common.unif (κ → β)) fun u => g (update w i a) m u)
variable (K : Kem) (f : Public N → Prf G T) (H : Bytes → Out) (D : Caller N T)
theorem onStore_off (g : Prf G T) {tab : Slot N → Bytes} {h h' : (y : Ora N T) → Unit → M (y.Reply × Unit)}
    (hd : ∀ a c, (¬ ∃ s : Slot N, s.1 = a ∧ tab s = c) → h (.dec a c) () = h' (.dec a c) ())
    (ht : ∀ t x, h (.table t x) () = h' (.table t x) ()) (hn : ∀ k x, h (.named k x) () = h' (.named k x) ())
    (p : Over (Svc.Reply (N := N) (T := T)) Bool) :
    (onStore g 1 tab p).under Coin.call h () = (onStore g 1 tab p).under Coin.call h' () := by
  refine onStore_congr g _ Coin.call (fun y v s => vault_congr g _ (by omega) (by omega) (fun a c x s => ?_)
    (fun _ _ _ => ht ..) (fun _ _ _ => hn ..) y v s) _ _
  unfold opened
  split
  · rw [serve_call, serve_call]; exact ht ..
  · next hx => rw [serve_map, serve_map, serve_call, serve_call, hd a c fun e => hx ⟨le_rfl, e⟩]
theorem under_setup {X : Type} {V : X → Type} (h : (x : X) → Unit → M (V x × Unit)) :
    Over.under (setup (N := N) K : Over V _) Coin.call h () = setup K := rfl
theorem place_inj {s s' : Slot N} (h : place s = place s') : s = s' := (Fintype.equivFin _).injective (Fin.ext h)
theorem kemOn_eq (s : Slot N) (real : Bool) (w₀ : Wide) (b₀ u₀ : Block) :
    (kemOn K f D s (K.gen w₀).1 ((K.enc (K.gen w₀).1 b₀).1, if real then (K.enc (K.gen w₀).1 b₀).2 else u₀)).under Coin.call
      (fun y _ => pure (if y = (K.enc (K.gen w₀).1 b₀).1 then none else some (K.dec (K.gen w₀).2 y), ())) () =
    Coin.unif (Host N → Wide) >>= fun w => Coin.unif (Slot N → Block) >>= fun m => Coin.unif (Slot N → Block) >>= fun u =>
      mixedAt K f D 1 (place s + if real then 0 else 1) (update w s.1 w₀) (update m s b₀) (update u s u₀) := by
  unfold kemOn
  rw [under_bind, under_setup]
  unfold setup
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine congrArg _ (funext fun w => congrArg _ (funext fun m => ?_))
  rw [under_bind, under_unif]
  refine congrArg _ (funext fun u => ?_)
  rw [under_under]
  unfold mixedAt
  have e1 : (fun a => ((K.gen ∘ update w s.1 w₀) a).1) =
      update (fun a => ((K.gen ∘ w) a).1) s.1 (K.gen w₀).1 := by
    funext a
    by_cases h : a = s.1
    · subst h; simp
    · simp [h]
  dsimp only
  rw [e1]
  generalize hpk : update (fun a => ((K.gen ∘ w) a).1) s.1 (K.gen w₀).1 = pk
  have e0 : pk s.1 = (K.gen w₀).1 := by rw [← hpk, update_self]
  have e2 : (fun s' => (table K pk (update m s b₀) s').1) = fun s' => (if s' = s then ((K.enc (K.gen w₀).1 b₀).1,
      if real then (K.enc (K.gen w₀).1 b₀).2 else u₀) else
      ((table K pk m s').1, if place s' < place s then u s' else (table K pk m s').2)).1 := by
    funext s'
    by_cases h : s' = s
    · subst h; simp [table, e0]
    · simp [table, h]
  rw [e2]
  refine onStore_off (f pk) (fun a c hc => ?_) (fun t x => ?_) (fun _ _ => ?_) _
  rotate_right
  · rfl
  · by_cases h : a = s.1
    · subst h
      have hc' : c ≠ (K.enc (K.gen w₀).1 b₀).1 := fun e => hc ⟨s, rfl, by simp [e]⟩
      simp only [if_true, under_def, serve_map, serve_call, if_neg hc', comp_apply, update_self]
      rfl
    · simp only [if_neg h, comp_apply, update_of_ne h]
      rfl
  · refine congrArg (fun b : Block => (pure (f pk b x, ()) : M _)) ?_
    by_cases h : t = s
    · subst h; cases real <;> simp [table, e0]
    · have : place t ≠ place s := fun e => h (place_inj e)
      have e : (place t < place s + if real then 0 else 1) ↔ place t < place s := by split_ifs <;> omega
      simp [table, h, e]
theorem cca_kemOn (s : Slot N) :
    K.ccaM H (kemOn K f D s) = |mixed K f H D 1 (place s) - mixed K f H D 1 (place s + 1)| := by
  have e (real : Bool) : PrM H (Coin.unif Wide >>= fun w₀ => Coin.unif Block >>= fun b₀ => Coin.unif Block >>= fun u₀ =>
      (kemOn K f D s (K.gen w₀).1 ((K.enc (K.gen w₀).1 b₀).1, if real then (K.enc (K.gen w₀).1 b₀).2 else u₀)).under Coin.call
        (fun y _ => pure (if y = (K.enc (K.gen w₀).1 b₀).1 then none else some (K.dec (K.gen w₀).2 y), ())) ()) =
      mixed K f H D 1 (place s + if real then 0 else 1) := by
    have b {γ : Type} [Fintype γ] [Nonempty γ] (k : γ → M Bool) :
        distM H (Coin.unif γ >>= k) true = mean (Common.unif γ) fun a => distM H (k a) true := by
      rw [lawM_bind, PMF.bind_apply, lawM_unif]; rfl
    simp only [kemOn_eq, mixed_eq, PrM, b]
    exact congrArg _ (mean_updates s.1 s fun w m u =>
      distM H (mixedAt K f D 1 (place s + if real then 0 else 1) w m u) true)
  exact congrArg₂ (fun x y : ℝ => |x - y|) (e true) (e false)
theorem _root_.MoulinUnaided.Whole.Pairwise.OnHosts.hopKem : HopKem := by
  intro G T N K f H D
  have e : ∑ s : Slot N, (mixed K f H D 1 (place s) - mixed K f H D 1 (place s + 1)) =
      mixed K f H D 1 0 - mixed K f H D 1 (Fintype.card (Slot N)) := by
    rw [← Finset.sum_range_sub' (mixed K f H D 1), ← Fin.sum_univ_eq_sum_range fun i => mixed K f H D 1 i - mixed K f H D 1 (i + 1)]
    exact Fintype.sum_equiv (Fintype.equivFin _) _ _ fun _ => rfl
  have h : ∑ s : Slot N, (mixed K f H D 1 (place s) - mixed K f H D 1 (place s + 1)) ≤ ∑ s, K.ccaM H (kemOn K f D s) :=
    Finset.sum_le_sum fun s _ => (le_abs_self _).trans_eq (cca_kemOn K f H D s).symm
  linarith
end MoulinUnaided.Whole.Pairwise.OnHosts.Cipher
