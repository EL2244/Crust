import MoulinHelped.Adaptive.Counted.Witness.AlikeBase
import MoulinHelped.Adaptive.Counted.Witness.Late
/-! # The steps after the commit point read trimmed replies alike -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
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
theorem element_near {x y : Vals} (k : ℕ) (h : ∀ n < 16 * k + 16, x n = y n) : element x k = element y k := by
  simp only [element, wide, skip]
  congr 2 <;> funext c <;> rw [h _ (by omega)]
theorem mac_near {x y : Vals} (k : ℕ) (h : ∀ n < 8 * k + 8, x n = y n) : MacField.element x k = MacField.element y k := by
  simp only [MacField.element, MacField.wide, skip]
  congr 2 <;> funext c <;> rw [h _ (by omega)]
theorem wide_head (x : Vals) : wide (head x) = wide x := by
  simp only [wide]
  congr 2 <;> funext c <;> rw [head_at _ (by omega)]
theorem skip_near {n : ℕ × ℕ} (x : Vals) {k : ℕ} (h₁ : n.1 + k < 2 ^ 22) (h₂ : n.2 + k < 2 ^ 22) : skip n (head x) k = skip n x k := by
  simp only [skip, head_at _ h₁, head_at _ h₂]
theorem tagged_head (r : Vals) : keyTagged (head r) = keyTagged r := funext fun o => by
  have e : MoulinMajority.cut (0, 1280) (ofQ fun k => ((head r k).1.valMinAbs : Fq) + (head r k).2) = MoulinMajority.cut (0, 1280) (ofQ fun k => (r k).1.valMinAbs + (r k).2) :=
    cut_below 1280 (Nat.zero_le _) le_rfl fun k hk => by simp only [ofQ, head_at r (show k < 2 ^ 22 by omega)]
  simp only [keyTagged, e]
  refine cut_below 5912 le_rfl (by norm_num) fun k hk => ?_
  simp only [Pi.add_apply, cat, skip_near (n := (1301, 1301)) r (show 1301 + (k - 2960) < _ by omega) (show 1301 + (k - 2960) < _ by omega),
    skip_near (n := (1301, 1301)) r (show 1301 + (k - 1312) < _ by omega) (show 1301 + (k - 1312) < _ by omega)]
theorem alike_summed (l n x y own holds) : Front.Alike t id (fun v v' => v' = head v) (summed l n x y own holds) (summed l n x y own holds) :=
  (alike_same _).map fun _ _ e => by rw [e]; rfl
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
theorem alike_tagTest (of n x) {s s' : Vals} (h : ∀ k < 32, s' k = s k) (more) :
    Front.Alike t id Eq (tagTest t i of n x s more) (tagTest t i of n x s' more) := by
  obtain ⟨ρ, a, b, c⟩ : ∃ ρ, t.testers ⊆ G.members ρ ∧ t.degree true + 1 ≤ #t.testers ∧ ∀ j ∈ t.testers, j ∈ participants t := by
    have := parties_many hG ht
    have own (e : t.receivers = ∅) (d : t.degree true = t.f) : ∃ ρ, t.testers ⊆ G.members ρ ∧ t.degree true + 1 ≤ #t.testers ∧ ∀ j ∈ t.testers, j ∈ participants t := by
      rw [Task.testers, if_pos e, d]; exact ⟨_, ht.1, this, fun j m => mem_participants.2 (.inl m)⟩
    rcases t with _ | _ | ⟨S, key, ρ⟩
    · exact own rfl rfl
    · exact own rfl rfl
    · have u : (G.members ρ).Nonempty := ht.2.2.2.2.2
      have e : (Task.reshare S key ρ).testers = G.members ρ := if_neg u.ne_empty
      exact ⟨ρ, e.le, by have := f_lt_threshold hG u; rw [e]; show G.f ρ + 1 ≤ _; omega, fun j m => mem_participants.2 (.inr (e.le m))⟩
  have one (k y) : Front.Alike t id (fun v v' => v' = head v)
      (listing i t.testers t.testers y (.tag k of x s) >>= fun l => fitted t.testers (t.degree true) l >>= fun c => pure (c 0) : PostCommit G Vals)
      (listing i t.testers t.testers y (.tag k of x s') >>= fun l => fitted t.testers (t.degree true) l >>= fun c => pure (c 0)) :=
    onward (S := fun l l' => l' = heads t l) ⟨⟨⟨rfl, congrArg (Step.tag k of 0) (cut_below (n := (16, 32)) 32 (by norm_num) le_rfl h)⟩, fun _ => rfl⟩,
      fun _ _ => rfl⟩ fun _ _ e => e ▸ onward (alike_fitted_heads hG a b c _) fun _ _ h => h 0 (Nat.zero_le _)
  unfold tagTest
  simp only [element_near 0 fun k hk => h k (by omega), element_near 1 h]
  refine onward (one _ _) ?_
  rintro r _ rfl
  simp only [wide_head]
  refine onward (one _ _) ?_
  rintro l _ rfl
  simp only [element_near (x := head l) (y := l) 0 fun k hk => head_at l (by omega), element_near (x := head l) (y := l) 1 fun k hk => head_at l (by omega)]
  refine onward (one _ _) ?_
  rintro y _ rfl
  simp only [wide_head]
  refine onward (one _ _) ?_
  rintro z _ rfl
  rw [wide_head]
  unfold require; split_ifs <;> trivial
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
  refine onward (alike_require fun h => by rwa [e 0 (by norm_num), e 1 (by norm_num)]) fun _ _ _ => onward (alike_require fun h l => ?_) fun _ _ _ => ?_
  swap
  · rw [show (trimmed t r).sum = head r.sum from rfl, tagged_head]
    exact onward (alike_tagTest hG ht i _ _ _ (fun k hk => skip_near _ (by omega) (by omega)) _) fun _ _ _ => alike_storing _ _ fun _ => rfl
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
  exact onward (alike_require id) fun _ _ _ => ⟨⟨⟨rfl, rfl⟩, fun _ => rfl⟩, fun _ _ => trivial⟩
theorem alike_fastSigning (p) {ts : List ℕ} (m) (h : ts.length ≤ 32) : Front.Alike t id Eq (fastSigning t i p ts m) (fastSigning t i p ts m) := by
  have few : #t.signers ≤ 128 := by
    refine le_trans (card_le_card ?_) ((card_le_card ht.1).trans (@Packed.card_on_le (Bad.of (G := G) ∅) G hG _))
    cases t <;> first | exact empty_subset _ | exact filter_subset ..
  refine onward (alike_ask _) fun mu _ e => e ▸ onward (alike_summed ..) ?_
  rintro w _ rfl
  have a (v : ℕ → Vec 6 Fq) : (fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (head w (1536 * n + k)).2 + v τ k) =
      fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (w (1536 * n + k)).2 + v τ k := funext fun τ => Option.map_congr fun n e => by
    have := (List.idxOf?_eq_some_iff.1 e).1
    congr 1; funext k; rw [head_at _ (by omega)]
  have b (τ x) : inner x (skip (0, 1536 * ts.idxOf τ) (head w)) = inner x (skip (0, 1536 * ts.idxOf τ) w) := by
    have := List.idxOf_le_length (a := τ) (l := ts)
    unfold inner
    rw [sum_congr rfl fun e he => by
      rw [mac_near e fun k hk => skip_near w (by have := mem_range.1 he; dsimp only; omega) (by have := mem_range.1 he; dsimp only; omega)]]
  simp only [b]
  rw [a]
  refine onward (alike_ask _) fun pick _ e => e ▸ onward (alike_require id) fun _ _ _ => onward (alike_summed ..) ?_
  rintro x _ rfl
  generalize hl : ts.filter _ = live
  have n : live.length ≤ 32 := hl ▸ (List.length_filter_le _ ts).trans h
  have u (τ) : ((live.idxOf? τ).map fun n => (head x n).1) = (live.idxOf? τ).map fun n => (x n).1 :=
    Option.map_congr fun k e => by rw [head_at _ ((List.idxOf?_eq_some_iff.1 e).1.trans_le (n.trans (by norm_num)))]
  have v (τ y) : MacField.element (head y) (live.idxOf τ) = MacField.element y (live.idxOf τ) :=
    mac_near _ fun k hk => head_at _ (by have := List.idxOf_le_length (a := τ) (l := live); omega)
  simp only [u, v]
  refine onward (alike_summed ..) ?_
  rintro y _ rfl
  have c (k) (z : Fq) (q : Prop) : (k < 8 * #t.signers * live.length ∧ q → (head y k).2 + z = 0) ↔ (k < 8 * #t.signers * live.length ∧ q → (y k).2 + z = 0) :=
    imp_congr_right fun e => by rw [head_at _ (e.1.trans_le ((Nat.mul_le_mul (Nat.mul_le_mul_left 8 few) n).trans (by norm_num)))]
  simp only [v, c]
  exact onward (alike_summed ..) fun _ _ _ => trivial
theorem alike_resharing (key ρ no) : Front.Alike t id Eq (resharing t i key ρ no) (resharing t i key ρ no) := by
  refine onward (alike_same _) ?_
  rintro ⟨d, _⟩ _ rfl
  have e (o : OutputShares) : MoulinMajority.cut (5912, 2608) (o .keyMask + (trimmed t d).sum) = MoulinMajority.cut (5912, 2608) (o .keyMask + d.sum) :=
    cut_below 5912 le_rfl (by norm_num) fun k hk => congrArg (_ + ·) (head_at d.sum (by omega))
  simp only [e]
  exact onward (alike_require id) fun _ _ _ => onward (alike_tagTest hG ht i _ _ _ (fun k hk => skip_near _ (by omega) (by omega)) _) fun _ _ _ =>
    alike_storing _ _ fun _ => rfl
end MoulinHelped.Adaptive.Counted.Witness
