import MoulinMajority.Adaptive.Counted.Witness.AlikeBase
import MoulinMajority.Adaptive.Counted.Witness.Late
/-! # The steps after the commit point read trimmed replies alike -/
noncomputable section
namespace MoulinMajority.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Front
variable {G : Setup} {α β : Type} {t : Task G} {S : α → α → Prop} {S' : β → β → Prop}

theorem onward {p p' : PostCommit G α} {g g' : α → PostCommit G β} (h : Front.Alike t id S p p') (hg : ∀ a a', S a a' → Front.Alike t id S' (g a) (g' a')) :
    Front.Alike t id S' (p >>= g) (p' >>= g') := h.bind hg
theorem alike_ask (x : Ask) : Front.Alike t id Eq (ask x : PostCommit G _) (ask x) := ⟨_, rfl, fun _ => rfl⟩
theorem alike_same (m : Outgoing G OutputShares) :
    Front.Alike t id (fun y y' => y' = (trimmed t y.1, heads t y.2)) (exchange m : PostCommit G _) (exchange m) := alike_exchange fun _ => rfl
theorem alike_storing (s : Finset (Party G)) (key) {x x' : OutputShares → Vals} (h : ∀ o, x' o = x o) : Front.Alike t id Eq (storing s key x) (storing s key x') := by
  obtain rfl := funext h
  exact onward (alike_ask _) fun _ _ _ => onward (alike_same _) fun _ _ _ => alike_ask _
theorem cut_below (N : ℕ) {n : ℕ × ℕ} {x y : Vals} (h₁ : n.1 ≤ N) (h₂ : n.2 ≤ N) (h : ∀ k < N, x k = y k) : MoulinMajority.cut n x = MoulinMajority.cut n y :=
  funext fun k => Prod.ext (ite_congr rfl (fun _ => by rw [h k (by omega)]) fun _ => rfl) (ite_congr rfl (fun _ => by rw [h k (by omega)]) fun _ => rfl)
theorem wide_congr {x y : Vals} (h : ∀ k < 32, x k = y k) : ResharingField.wide x = ResharingField.wide y := by
  unfold ResharingField.wide
  congr 2 <;> funext c <;> rw [h c (by omega)]
theorem fitSum_congr {n : ℕ × ℕ} (h₁ : n.1 ≤ 2 ^ 20) (h₂ : n.2 ≤ 2 ^ 20) (r) {x y : Vals} (h : ∀ k < 2 ^ 21, x k = y k) :
    ResharingField.fitSum n r x = ResharingField.fitSum n r y := by
  unfold ResharingField.fitSum
  rw [wide_congr (x := skip n x) (y := skip n y) fun k hk => by simp only [skip]; rw [h _ (by omega), h _ (by omega)]]
  congr 3 <;> exact sum_congr rfl fun k hk => by rw [h k (by have := mem_range.1 hk; omega)]
variable (hG : G.Fit) (ht : t.Ok) (i : Party G)
include hG ht
theorem alike_openChecked (x : OutputShares → Vals) (y : Step) : Front.Alike t id (fun v v' => v' = head v) (openChecked t i x y) (openChecked t i x y) :=
  onward (alike_listing i _ _ (fun _ => rfl) y) fun _ _ e => e ▸ onward (alike_parties hG ht _) fun _ _ h => h 0 (Nat.zero_le _)
theorem alike_openBatched {n : ℕ × ℕ} (h₁ : n.1 ≤ 2 ^ 20) (h₂ : n.2 ≤ 2 ^ 20) (x more : OutputShares → Vals) (y : Step) :
    Front.Alike t id (fun v v' => v'.1 = v.1 ∧ ∀ k < 2 ^ 21, v'.2 k = v.2 k) (openBatched t i n x more y) (openBatched t i n x more y) := by
  have a := ceilDiv_le n.1 t.f
  have b := ceilDiv_le n.2 t.f
  refine onward (alike_same _) ?_
  rintro ⟨r, l⟩ _ rfl
  refine onward (alike_parties hG ht _) fun c c' e => onward (alike_listing i _ _ fun o => funext fun k => ?_) fun _ _ u => u ▸
    onward (alike_parties hG ht _) fun d d' v => ⟨cut_below (2 ^ 21) (by omega) (by omega) fun k hk => ?_, fun k hk => ?_⟩
  · rw [e 0 (Nat.zero_le _)]
    exact Prod.ext (ite_congr rfl (fun _ => by rw [head_at _ (by dsimp only at *; omega)]) fun _ => rfl)
      (ite_congr rfl (fun _ => by rw [head_at _ (by dsimp only at *; omega)]) fun _ => rfl)
  · rw [v _ (Nat.le_of_lt_succ (Nat.mod_lt _ t.f.succ_pos)), head_at _ ((Nat.div_le_self _ _).trans_lt (by omega))]
  · simp only [skip, v 0 (Nat.zero_le _)]
    rw [head_at _ (by omega), head_at _ (by omega)]
theorem alike_keygenFinish (sid no of) : Front.Alike t id Eq (keygenFinish t i sid no of) (keygenFinish t i sid no of) := by
  refine onward (alike_same _) ?_
  rintro ⟨r, l⟩ _ rfl
  have s (k : ℕ) (h : k < 2 ^ 21) : (trimmed t r).sum k = r.sum k := head_at _ (by omega)
  refine onward (alike_openChecked hG ht i _ _) ?_
  rintro v _ rfl
  dsimp only
  rw [show (fun l : Fin 12 => (head v l).1) = fun l : Fin 12 => (v l).1 from funext fun l => by rw [head_at _ (by omega)]]
  refine onward (alike_ask _) fun A _ e => e ▸ onward (alike_ask _) fun g _ e => e ▸ onward (alike_openBatched hG ht i (by norm_num) (by norm_num) _ _ _) ?_
  rintro ⟨T, y⟩ ⟨_, y'⟩ ⟨rfl, e⟩
  dsimp only at e ⊢
  refine onward (alike_require fun h => by rwa [e 0 (by norm_num), e 1 (by norm_num)]) fun _ _ _ => onward (alike_require fun h l => ?_) fun _ _ _ =>
    alike_storing _ _ fun o => cut_below (2 ^ 21) (by norm_num) (by norm_num) fun k hk => by rw [s k hk]
  have u : rowsOn g (trimmed t r).sum = rowsOn g r.sum := cut_below 21 le_rfl le_rfl fun k hk =>
    congrArg₂ _ (sum_congr rfl fun j _ => congrArg _ (s _ (by omega))) (s _ (by omega))
  rw [u, e _ (by omega), e _ (by omega), s _ (by omega),
    show (fun k : Fin (5 * 256) => ((trimmed t r).sum k).1.valMinAbs) = fun k : Fin (5 * 256) => (r.sum k).1.valMinAbs from funext fun k => by rw [s _ (by omega)]]
  exact h l
theorem alike_openMaskedKey (key word) {told : ℕ → Option (ℕ → Moulin.Fp)} (h : ∀ τ, 32 ≤ τ → told τ = none) :
    Front.Alike t id Eq (openMaskedKey t i key word told) (openMaskedKey t i key (head word) told) := by
  refine onward (alike_openBatched hG ht i (by norm_num) (by norm_num) _ _ _) ?_
  rintro ⟨d, y⟩ ⟨_, y'⟩ ⟨rfl, -⟩
  refine onward (alike_ask _) fun A _ e => e ▸ congrArg (ReadyBatch.mk _ _ _) (funext fun τ => ?_)
  by_cases u : τ < 32
  · congr 1; funext x k; rw [head_at _ (by omega)]
  · rw [h τ (not_lt.1 u)]; rfl
theorem alike_signing (p) {ts : List ℕ} (m) (h : ts.length ≤ 32) : Front.Alike t id Eq (Adaptive.signing t i p ts m) (Adaptive.signing t i p ts m) := by
  have le (q : ℕ → Bool) := (List.length_filter_le q ts).trans h
  refine onward (alike_ask _) fun mu _ e => e ▸ onward (alike_same _) fun _ _ _ => onward (alike_openBatched hG ht i (by norm_num) (by dsimp only; omega) _ _ _) ?_
  rintro ⟨w, y⟩ ⟨_, y'⟩ ⟨rfl, -⟩
  refine onward (alike_ask _) fun pick _ e => e ▸ onward (alike_require id) fun _ _ _ => onward (alike_openChecked hG ht i _ _) ?_
  rintro v _ rfl
  dsimp only
  generalize hl : ts.filter _ = live
  have n : live.length ≤ 32 := hl ▸ le _
  have u (τ) : ((live.idxOf? τ).map fun n => (head v n).1) = (live.idxOf? τ).map fun n => (v n).1 :=
    Option.map_congr fun k e => by rw [head_at _ ((List.idxOf?_eq_some_iff.1 e).1.trans_le (n.trans (by norm_num)))]
  simp only [u]
  refine onward (alike_openChecked hG ht i _ _) ?_
  rintro a _ rfl
  rw [show (live.filter fun τ => (head a (live.idxOf τ)).1 = 1) = live.filter fun τ => (a (live.idxOf τ)).1 = 1 from List.filter_congr fun τ _ => by
    rw [head_at _ (List.idxOf_le_length.trans_lt (by omega))]]
  exact onward (alike_require id) fun _ _ _ => ⟨⟨rfl, fun _ => rfl⟩, fun _ _ => trivial⟩
theorem alike_resharing (key) {ρ} (no) (hρ : t.receivers = G.members ρ) : Front.Alike t id Eq (resharing t i key ρ no) (resharing t i key ρ no) := by
  refine onward (alike_same _) ?_
  rintro ⟨d, _⟩ _ rfl
  have s (k : ℕ) (h : k < 2 ^ 21) : (trimmed t d).sum k = d.sum k := head_at _ (by omega)
  refine onward (alike_listing i _ _ fun _ => rfl) fun _ _ e => e ▸ onward (alike_parties hG ht _) fun c c' e => ?_
  dsimp only
  rw [e 0 (Nat.zero_le _), wide_congr fun k hk => head_at (c 0) (by omega)]
  refine onward (alike_listing i _ _ fun _ => rfl) fun l _ e => e ▸ onward (alike_require id) fun _ _ hi => onward (alike_parties hG ht _) fun x x' u =>
    onward (alike_fitted_heads hG hρ.le ?_ (fun _ m => mem_participants.2 (.inr m)) _) fun y y' v => onward (alike_require fun h => ?_) fun _ _ _ =>
    alike_storing _ _ fun o => cut_below (2 ^ 21) (by norm_num) (by norm_num) fun k hk => by rw [Pi.add_apply, Pi.add_apply, s k hk]
  · have := f_lt_threshold hG (ρ := ρ) ⟨i, hρ ▸ hi⟩
    rw [hρ]; omega
  · rw [u 0 (Nat.zero_le _), v 0 (Nat.zero_le _), wide_congr (y := x 0 - y 0) fun k hk => by
      rw [Pi.sub_apply, Pi.sub_apply, head_at _ (by omega), head_at _ (by omega)], h, fitSum_congr (by norm_num) (by norm_num) _ s]
end MoulinMajority.Adaptive.Counted.Witness
