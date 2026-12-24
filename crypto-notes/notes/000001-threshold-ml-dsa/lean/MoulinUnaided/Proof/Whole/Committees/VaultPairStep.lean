import MoulinUnaided.Proof.Whole.Committees.VaultPairBase
import MoulinUnaided.Proof.Whole.Committees.VaultPairRel
open _root_.Common Common.Coin Shared.Circuit Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Pair
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {N : Hosts G} {β σ : Type} {H : Bytes → Out} {K : Kem} {f : Prf G T} {sk : Host N → Bytes}
  {tab : Slot N → Bytes} {v v' : Vault N T} {F F' : Table N T} {κ : Known G T → Option Block}

theorem mean_serve_bind {γ : Type} (h : (y : Ora N T) → σ → M (y.Reply × σ)) (p : Asking N T β) (k : β → Asking N T γ) (s : σ) (g) :
    mean (distM H ((p >>= k).serve h s)) g = mean (distM H (p.serve h s)) fun r => mean (distM H ((k r.1).serve h r.2)) g := by
  rw [serve_bind, lawM_bind, mean_bind]
theorem mean_serve_map {γ : Type} (h : (y : Ora N T) → σ → M (y.Reply × σ)) (p : Asking N T β) (k : β → γ) (s : σ) (g) :
    mean (distM H ((k <$> p).serve h s)) g = mean (distM H (p.serve h s)) fun r => g (k r.1, r.2) := by
  rw [serve_map, lawM_map, mean_map]
theorem mean_serve_pure (h : (y : Ora N T) → σ → M (y.Reply × σ)) (b : β) (s : σ) (g) :
    mean (distM H ((pure b : Asking N T β).serve h s)) g = g (b, s) := mean_pure _ _
theorem serve_call (h : (y : Ora N T) → σ → M (y.Reply × σ)) (y : Ora N T) (s : σ) :
    (Coin.call y : Asking N T _).serve h s = h y s := by
  unfold Coin.call; rw [serve_ask]; simp only [serve_ret]; exact bind_pure _
theorem mean_serve_call (h : (y : Ora N T) → σ → M (y.Reply × σ)) (y : Ora N T) (s : σ) (g) :
    mean (distM H ((Coin.call y : Asking N T _).serve h s)) g = mean (distM H (h y s)) g := by
  rw [serve_call]
theorem mean_table (s : Slot N) (x : Input G T) (g) :
    mean (distM H ((Coin.call (Ora.table s x) : Asking N T _).serve (random K sk) F)) g = (F (.table s x)).elim
      (mean (Common.unif x.Val) fun w => g (w, update F (.table s x) (some w))) fun w => g (w, F) := by
  rw [mean_serve_call]
  refine (mean_lazily H (Ora.table s x) F g).trans ?_
  congr!
theorem mean_opened {level : ℕ} (hl : 1 ≤ level) (a : Host N) (c : Bytes) (x : Input G T) (g) :
    mean (distM H ((opened f level tab a c x).serve (random K sk) F)) g = (pick tab a c).elim (g (f (K.dec (sk a) c) x, F))
      fun s => (F (.table s x)).elim (mean (Common.unif x.Val) fun w => g (w, update F (.table s x) (some w))) fun w => g (w, F) := by
  rw [opened_eq f tab hl]
  cases pick tab a c with
  | none =>
    refine (mean_serve_map ..).trans ((mean_serve_call ..).trans ?_)
    exact mean_pure _ _
  | some s => exact mean_table s x g
theorem mean_opened' (a : Host N) (c : Bytes) (x : Input G T) (g) :
    mean (distM H ((opened f 2 tab a c x).serve (drawing K f sk) (F, κ))) g =
      mean (distM H ((opened f 2 tab a c x).serve (random K sk) F)) fun r => g (r.1, r.2, κ) := by
  rw [opened_eq f tab one_le_two]
  cases pick tab a c with
  | none =>
    simp only [Option.elim]
    rw [mean_serve_map, mean_serve_call, mean_serve_map, mean_serve_call]
    show mean (distM H ((fun r => (r.1, r.2, κ)) <$> random K sk (.dec a c) F)) _ = _
    rw [lawM_map, mean_map]
  | some s =>
    refine (mean_serve_call ..).trans (Eq.trans ?_ (mean_serve_call ..).symm)
    exact (congrArg (mean · g) (lawM_map H _ _)).trans (mean_map ..)
theorem Rel.opened (h : Rel K f sk tab v F v' F' κ) (a : Host N) (c : Bytes) {x : Input G T}
    (hx : ∀ a b L c, x = .pair a b L c → a ∈ G.C) {g g'}
    (hg : ∀ w F F', Rel K f sk tab v F v' F' κ → g (w, F) ≤ g' (w, F', κ)) :
    mean (distM H ((OnHosts.opened f 1 tab a c x).serve (random K sk) F)) g ≤
      mean (distM H ((OnHosts.opened f 2 tab a c x).serve (drawing K f sk) (F', κ))) g' := by
  rw [mean_opened', mean_opened le_rfl, mean_opened one_le_two]
  cases pick tab a c with
  | none => exact hg _ _ _ h
  | some s =>
    simp only [Option.elim_some]
    rw [h.agree s x hx]
    cases F' (.table s x) with
    | none => exact mean_mono _ fun w _ => hg _ _ _ (h.both s hx w)
    | some w => exact hg _ _ _ h
theorem Rel.value (h : Rel K f sk tab v F v' F' κ) (i : ℕ) (x : Input G T) (g) :
    mean (distM H ((v.value f i x).serve (random K sk) F)) g = g (f (valueOf κ (v'.key i)) x, F) := by
  unfold Vault.value; rw [h.key]; exact mean_pure _ _
theorem Rel.value' (h : Rel K f sk tab v F v' F' κ) (i : ℕ) (x : Input G T) (g) :
    mean (distM H ((v'.value f i x).serve (drawing K f sk) (F', κ))) g = g (f (valueOf κ (v'.key i)) x, F', κ) := by
  unfold Vault.value
  cases e : v'.key i with
  | inl k => exact mean_pure _ _
  | inr n =>
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h.has e)
    refine (mean_serve_call ..).trans ((mean_drawing_named ..).trans ?_)
    simp only [valueOf, Sum.elim_inr, hk, Option.elim_some, Option.getD_some]
theorem Rel.pair (h : Rel K f sk tab v F v' F' κ) (hA : Apart tab) (u : Use N) (b : Host N) (L : T.L) (ct : Bytes)
    (hr : v'.host u.receiver = some u.slot.1) (hb : v'.host u.sender = some b)
    {g : (ℕ × Vault N T) × Table N T → ℝ≥0∞} {g' : ℕ × Vault N T → (Known G T → Option Block) → ℝ≥0∞}
    (hg : ∀ r v F v' κ, Rel K f sk tab v F v' F' κ → g ((r, v), F) ≤ g' (r, v') κ)
    (ht : ∀ y κ n, κ n = none → g' y κ = mean (Common.unif Block) fun u => g' y (update κ n (some u))) :
    mean (distM H ((vault f 1 tab (.pair u L ct) v).serve (random K sk) F)) g ≤
      g' (v'.add false (.inr (nameAt tab u L ct))) κ := by
  have fin {F κ k} (h : Rel K f sk tab v F v' F' κ) (hk : κ (nameAt tab u L ct) = some k) :
      g (v.add false (.inl k), F) ≤ g' (v'.add false (.inr (nameAt tab u L ct))) κ := by
    have := hg v.keys.length _ _ _ _ (h.name hk)
    rw [h.length] at this
    simpa only [Vault.add, h.length] using this
  have hb1 : v.host u.sender = some b := h.host ▸ hb
  have hr1 : v.host u.receiver = some u.slot.1 := h.host ▸ hr
  simp only [vault, hb1, hr1, ne_eq, not_true_eq_false, ↓reduceIte, show ¬ 2 ≤ 1 by omega]
  rw [mean_serve_bind, mean_table]
  simp only [mean_serve_bind, mean_opened le_rfl, mean_serve_pure]
  cases hκ : κ (nameAt tab u L ct) with
  | some k =>
    obtain ⟨x₁, w, h1, h2, rfl⟩ := h.settled u b L ct k hr hb hκ
    unfold peer at h2
    rw [h1, Option.elim_some]
    cases hp : pick tab b ct with
    | none => rw [hp] at h2; cases h2; exact fin h hκ
    | some s' => rw [hp] at h2; simp only [Option.elim_some] at h2 ⊢; rw [h2]; exact fin h hκ
  | none =>
    have hne : u.sender ≠ u.receiver := u.honest.2.2
    have ne (s') : (Ora.table s' (.pair u.receiver u.sender L (ctx u.sender u.receiver (tab u.slot) ct)) : Ora N T) ≠
        .table u.slot (.pair u.sender u.receiver L (ctx u.sender u.receiver (tab u.slot) ct)) := fun e => by
      simp only [Ora.table.injEq, Input.pair.injEq] at e; exact hne e.2.2.1
    set c := ctx u.sender u.receiver (tab u.slot) ct
    have ho : F (.table u.slot (.pair u.sender u.receiver L c)) = none :=
      h.fresh u.slot u.sender u.receiver L c u.honest.1 (by rw [nameOf_comm]; exact hκ)
    rw [ho, ht _ κ _ hκ]
    cases hp : pick tab b ct with
    | none =>
      rw [← mean_flat_add (f (K.dec (sk b) ct) (.pair u.receiver u.sender L c))
        fun x => g' _ (update κ _ (some x))]
      refine mean_mono _ fun x _ => fin (h.make hA hr hb hκ
        (fun s' x h1 _ => update_of_ne (fun e => by cases e; exact h1 rfl) _ _) ⟨x, _, update_self .., ?_, rfl⟩) (update_self ..)
      unfold peer; rw [hp]; rfl
    | some s' =>
      have hp' : F (.table s' (.pair u.receiver u.sender L c)) = none := h.fresh s' _ _ L c u.honest.2.1 hκ
      simp only [Option.elim, update_of_ne (ne s'), hp']
      rw [mean_comm]
      refine mean_le _ fun w _ => ?_
      rw [← mean_flat_add w fun x => g' _ (update κ _ (some x))]
      refine mean_mono _ fun x _ => fin (h.make hA hr hb hκ (fun s'' y h1 h2 =>
        (update_of_ne (fun e => by cases e; exact h2 rfl) _ _).trans (update_of_ne (fun e => by cases e; exact h1 rfl) _ _))
        ⟨x, w, (update_of_ne (ne s').symm _ _).trans (update_self ..), ?_, rfl⟩) (update_self ..)
      unfold peer; rw [hp]
      exact Function.update_self (β := fun y : Ora N T => Option y.Reply) _ _ _
end MoulinUnaided.Whole.Pairwise.OnHosts.Pair
