import Refine.GlazeEngine.Statement.Honest
import Refine.MoulinUnaided.Proof.HonestSign
import Glaze.Game.Proof.Engine.Values
import Glaze.Game.Proof.Engine.Valued
import Glaze.Game.Proof.Engine.Place
/-! # The program on the sums of honest shares -/
noncomputable section
namespace Refine.GlazeEngine.Truly
open Classical _root_.Moulin Finset
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire (Steps Abort)
open _root_.Glaze.Game (Score)
open _root_.Glaze.Game.OnEngine hiding Fits Exact
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh
open _root_.Moulin.Engine (Setup Var Heard Results)

/-! ## The rounds -/
/-- The holders S and the coordinator go through the same rounds on the sums of the shares, and the holders end with values that meet End. -/
inductive Joint {β : Type} (S : List ℕ) (End : (ℕ → β) → Prop) : (ℕ → Steps β) → Steps β → Prop
  | done {s : ℕ → Steps β} {b z} : (∀ j ∈ S, s j = .done (.ok (b j))) → End b → Joint S End s (.done (.ok z))
  | round {s : ℕ → Steps β} {x : ℕ → List Fp} {next : ℕ → List Fp → Steps β} {y : List Fp} {on : List Fp → Steps β} :
      (∀ j ∈ S, s j = .round (x j) (next j) ∧ (x j).length = y.length) → y.length ≤ 2 ^ 28 →
      Joint S End (next · (Wire.Run.total S x y.length)) (on (Wire.Run.total S x y.length)) → Joint S End s (.round y on)
theorem Joint.mono {β S} {E E' : (ℕ → β) → Prop} (h : ∀ b, E b → E' b) {s y} (j : Joint S E s y) : Joint S E' s y := by
  induction j with
  | done a b => exact .done a (h _ b)
  | round a b _ ih => exact .round a b ih
variable {r : Request} {G : Setup} {β ω : Type} {read : List (Form × Fp) → ω}
theorem joint_rounds {cells} (h : ℕ → Holder) (S why) (keep : ℕ → Results → β) (kc) : ∀ ls : List (List (Fresh × ℕ)), (∀ l ∈ ls, l.length ≤ 2 ^ 28) →
    ∀ t seen (h₀ : Heard G), Joint S (fun b => ∃ o seen' last, (r.rounds cells ls t).Ran h₀ seen' (some o) last ∧
        (∀ y ∈ seen', y.2 = (S.map fun j => (h j).share y.1).sum) ∧ ∀ j ∈ S, (b j).1 = keep j o)
      (fun j => Runs.walk read (h j) why (keep j) (r.rounds (G := G) cells ls t) seen) (Runs.walk read .coordinator why kc (r.rounds (G := G) cells ls t) seen)
  | [], _, t, seen, h₀ => .done (b := fun j => (keep j _, read seen.flatten)) (fun _ _ => rfl) ⟨_, [], h₀, ⟨rfl, rfl, rfl⟩, nofun, fun _ _ => rfl⟩
  | l :: ls, few, t, seen, h₀ => by
    let v := l.map (r.opened cells t)
    let y := Wire.Run.total S (fun j => v.map (h j).share) (v.map Holder.coordinator.share).length
    have len : y.length = v.length := by simp [y, Wire.Run.total]
    refine .round (x := fun j => v.map (h j).share) (fun j _ => ⟨rfl, by simp [v]⟩) (by simpa [v] using few l (by simp))
      ((joint_rounds h S why keep kc ls (fun l hl => few l (by simp [hl])) _ (seen ++ [v.zip y]) ⟨h₀.g, h₀.y, y⟩).mono ?_)
    rintro b ⟨o, seen', last, ran, sums, kept⟩
    refine ⟨o, v.zip y ++ seen', last, ⟨0, 0, y, seen', len.ge, rfl, ran⟩, fun z hz => (List.mem_append.1 hz).elim (fun hz => ?_) (sums z), kept⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have lt : i < v.length := by simpa [len] using hi
    simp only [List.getElem_zip, y, Wire.Run.total, List.getElem_ofFn]
    exact congrArg _ (List.map_congr_left fun j _ => by rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map])
theorem sum_list {α} [AddCommMonoid α] (m) (f : ℕ → α) : ∑ j ∈ range m, f j = ((List.range m).map f).sum := Multiset.sum_coe _
variable (r) in
/-- The forms of the outputs. -/
def outs (o : List Fp) (t : Fresh × ℕ → Fp) : List Form :=
  (List.range (23 * r.A)).map fun i => (r.wires (cells r o) t (i / 23)).output r.n r.far (i % 23)
theorem share_party (σ least) (f : Form) : (Holder.party σ least).share f = ev σ f - if least then 0 else f.2 := by
  rw [ev_apply, Holder.share]; split_ifs <;> ring
def shareOf (h : Holder) : Form →ₗ[Fp] Fp where
  toFun := h.share
  map_add' f g := by
    cases h with
    | coordinator => exact (add_zero _).symm
    | party => rw [share_party, share_party, share_party, map_add, show (f + g).2 = f.2 + g.2 from rfl]; split_ifs <;> ring
  map_smul' c f := by
    cases h with
    | coordinator => exact (smul_zero _).symm
    | party => rw [share_party, share_party, map_smul, show (c • f).2 = c * f.2 from rfl, RingHom.id_apply, smul_eq_mul, smul_eq_mul]; split_ifs <;> ring
variable (r) in
/-- The sum of the shares of m holders. -/
def sumOf (m : ℕ) (mine : ℕ → Mine) : Form →ₗ[Fp] Fp := ∑ j ∈ range m, shareOf (holder r (mine j))
theorem sumOf_apply (m mine f) : sumOf r m mine f = ∑ j ∈ range m, (holder r (mine j)).share f := LinearMap.sum_apply ..
variable (r) in
def Rooted (o : List Fp) : Prop := ∀ k < r.A, ∀ s ∈ signs r.n, r.rt (cells r o) k s ≠ 0
variable (r) in
/-- The holders keep the coins in their shares of the outputs, on opened values t that are the sums of their shares. -/
def Told (m : ℕ) (mine : ℕ → Mine) (o : List Fp) (kept : ℕ → Kept) : Prop := Rooted r o ∧ ∃ t,
  (∀ j < m, kept j = coinAt ((outs r o t).map (holder r (mine j)).share)) ∧
    ∀ k < r.A, ∀ s a, Masks r.n s a → t (a, k) = sumOf r m mine (r.opened (cells r o) t (a, k))
theorem few (h : Fits r) : r.A ≤ 2 ^ 20 := by
  have := h.2.2.1
  rw [cts, Request.span_all, Request.groups] at this
  simp only [Kind.units] at this; omega
theorem joint (h : Fits r) (m mine o) : (¬ Rooted r o ∧ run r G read none o = .done (.error .OpenedValue)) ∨
    Joint (List.range m) (fun b => Told r m mine o fun j => (b j).1) (fun j => run r G read (mine j) o) (run r G read none o) := by
  by_cases c : Rooted r o
  · have e : r.program (G := G) (cells r o) = r.rounds (cells r o) ((List.range (max (r.n - 1) 6)).map r.round) 0 := if_pos c
    refine .inr ?_
    simp only [run, e]
    refine (joint_rounds (fun j => holder r (mine j)) _ _ (fun j out => coinAt (out.held.map (holder r (mine j)).share)) _ _ ?_ _ _ ⟨0, 0, []⟩).mono ?_
    · simp only [List.forall_mem_map, Request.round, List.length_product, List.length_range]
      intro s _
      have : (opens r.n s).length ≤ 13 := by
        rw [length_opens]; rcases s with _ | _ | _ | _ | _ | s <;> split_ifs <;> simp
      exact (Nat.mul_le_mul this (few h)).trans (by norm_num)
    rintro b ⟨out, seen, last, ran, sums, kept⟩
    obtain ⟨-, t, rfl, told⟩ := running masking reading r G _ _ last seen out h.2.1 (e ▸ ran)
    exact ⟨c, t, fun j hj => kept j (List.mem_range.2 hj), (told (sumOf r m mine)).1 fun y hy => by rw [sums y hy, sumOf_apply, sum_list]⟩
  · refine .inl ⟨c, ?_⟩
    have e : r.program (G := G) (cells r o) = .done none := if_neg c
    simp only [run, e]; rfl

/-! ## Places -/
variable (h : Fits r) {k : ℕ} (hk : k < r.A) {x y : Fresh}
include h hk
theorem spot_val (hx : x.Used r.n) : (r.spot k x).1.val = (r.place k x).1 := Nat.mod_eq_of_lt ((Request.place_lt h.2.1 hk hx).trans_le h.2.2.1)
theorem inside_x (hx : x.Used r.n) : Inside r (.inl (r.spot k x)) := (spot_val h hk hx).trans_lt (Request.place_lt h.2.1 hk hx)
theorem product_val (hp : Paired r.n x y) : (r.product k x y).1.val = r.pairs.idxOf ((r.place k x).1, (r.place k y).1) :=
  Nat.mod_eq_of_lt ((List.idxOf_lt_length_of_mem (Request.place_pair h.2.1 hk hp).1).trans_le h.2.2.2)
theorem inside_xx (hp : Paired r.n x y) : Inside r (.inr (r.product k x y)) :=
  (product_val h hk hp).trans_lt (List.idxOf_lt_length_of_mem (Request.place_pair h.2.1 hk hp).1)
theorem exact_xx (hp : Paired r.n x y) (τ) : (r.layout True G).exact τ (.inr (r.product k x y)) = τ (r.spot k x) * τ (r.spot k y) := by
  obtain ⟨m, s⟩ := Request.place_pair h.2.1 hk hp
  have g : (r.layout True G).pairs.getD (r.product k x y).1 0 = ((r.spot k x).1, (r.spot k y).1) := by
    simp only [Request.layout, if_true]
    rw [product_val h hk hp, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem m), List.getElem_idxOf]
    rfl
  show τ (((r.layout True G).pairs.getD (r.product k x y).1 0).1, (r.spot k x).2) * τ (((r.layout True G).pairs.getD (r.product k x y).1 0).2, (r.spot k x).2) = _
  rw [g]
  exact congrArg (fun c => τ (r.spot k x) * τ ((r.spot k y).1, c)) (congrArg (Fin.ofNat _) s)
omit h hk in
theorem mem_shown {z} : z ∈ shownSlots r ↔ ∃ k < r.A, ∃ s ∈ signs r.n, z = r.square k s := by
  rw [shownSlots, List.mem_filter, decide_eq_true_eq]
  exact and_iff_right (List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩)
/-- Only squares are opened. -/
theorem hidden (hp : Paired r.n x y) (ne : x ≠ y) : Sum.inr (r.product k x y) ∉ (shownSlots r).map (Sum.inr : _ → Var) := fun m => by
  obtain ⟨z, hz, e⟩ := List.mem_map.1 m
  obtain ⟨k', hk', s, hs, rfl⟩ := mem_shown.1 hz
  have e := congrArg (·.1.val) (Sum.inr.inj e)
  have a := Request.place_pair h.2.1 hk hp
  dsimp only [Request.square] at e
  rw [product_val h hk' (paired_self hs), product_val h hk hp,
    List.idxOf_inj (Request.place_pair h.2.1 hk' (paired_self hs)).1] at e
  exact ne (Request.place_inj h.2.1 hk hk hp.1 hp.2.1 (Prod.ext ((Prod.mk.inj e).1.symm.trans (Prod.mk.inj e).2) a.2)).2
omit hk

/-! ## True values -/
omit h in
theorem sign_low {a c : Fp} (hr : Glaze.Game.OnEngine.root c ≠ 0) (e : c = a * a) :
    a ≠ 0 ∧ (Glaze.Game.OnEngine.root c)⁻¹ * a = if 2 * a.val < Moulin.P then 1 else -1 := by
  have sq := root_sq hr
  have low : 2 * (Glaze.Game.OnEngine.root c).val < Moulin.P := by
    unfold Glaze.Game.OnEngine.root Glaze.Game.anyOf at hr ⊢
    split_ifs at hr ⊢ with q
    exacts [q.choose_spec.2, absurd rfl hr]
  generalize Glaze.Game.OnEngine.root c = x at *
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show a ^ 2 = x ^ 2 by rw [sq, e, pow_two]) with rfl | rfl
  · exact ⟨hr, by rw [if_pos low, inv_mul_cancel₀ hr]⟩
  · refine ⟨neg_ne_zero.2 hr, ?_⟩
    rw [if_neg (by rw [ZMod.neg_val, if_neg hr]; omega), mul_neg, inv_mul_cancel₀ hr]
omit h in
theorem coinAt_eq (y : List Fp) (k) : coinAt y k = let g (v : ℕ) := toScore (y.getD (23 * k + v) 0)
    (g 0, fun j : Fin 4 => g (1 + j), fun l : Fin 3 => g (5 + l), fun l : Fin 3 => g (8 + l), fun (j : Fin 4) (l : Fin 3) => g (11 + 3 * j + l)) := by
  simp only [coinAt, val_eq_toScore]
omit h in
theorem coinAt_sum (l : List Form) (m mine k) : ∑ j ∈ range m, coinAt (l.map (holder r (mine j)).share) k = coinAt (l.map (sumOf r m mine)) k := by
  have get (i) : ∑ j ∈ range m, toScore ((l.map (holder r (mine j)).share).getD i 0) = toScore ((l.map (sumOf r m mine)).getD i 0) := by
    have one (f : Form →ₗ[Fp] Fp) : (l.map f).getD i 0 = f (l.getD i 0) := by rw [← List.getD_map (f := f), map_zero]
    rw [← map_sum, one, sumOf_apply]
    exact congrArg _ (sum_congr rfl fun j _ => one (shareOf _))
  simp only [coinAt_eq, ← get]
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun l => ?_) (Prod.ext (funext fun l => ?_) (funext₂ fun j l => ?_)))) <;>
    simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
omit h in
/-- The coin of an attempt on true values with these bits. -/
theorem coin_true {n far w e} (X : Glaze.Game.OnEngine.Exact n far w e) (hn : 3 ≤ n) (b : Sign → Bool)
    (hb : ∀ s ∈ signs n, e (w.sign s) = if b s then 1 else -1) :
    coinAt ((List.range 23).map fun v => e (w.output n far v)) 0 =
      let K := ((List.range n).takeWhile fun i => b (.bit i)).length; let J := ∑ i ∈ range 7 with b (.index i), 2 ^ i
      let E : Score := (if K < n then (K : Score) * (3 * 2 ^ 37) else (far.val : Score)) + (Glaze.combIntegers.getD J 0 : ℤ)
      let μ (j : Fin 4) := toScore (e (w.x (mask (1 + j)))); let Δ (l : Fin 3) := toScore (e (w.x (key false l)))
      (E, μ, Δ, E • Δ, fun j => μ j • Δ) := by
  extract_lets K J E μ Δ
  have eK := X.chain hn (l := (List.range n).map fun i => b (bit i)) (by simp) (fun i h => by simpa using hb (bit i) (by simpa using h)) (n - 2) (by omega)
  have eJ : J = ∑ i : Fin 7, if b (index i) then 2 ^ i.val else 0 := by rw [Fin.sum_univ_eq_sum_range fun i => if b (index i) then 2 ^ i else 0, ← sum_filter]
  have tJ := X.tree.trans (full_coef _ J (eJ ▸ indexOf_val (fun i => b (index i)) ▸ (indexOf _).2) fun i hi => by
    rw [eJ, testBit_indexOf (fun i => b (index i)) ⟨i, hi⟩]; exact hb _ (by simpa using hi))
  have eE : toScore (e (w.E n far)) = E := by
    have : (3 * 2 ^ 37 : Fp) ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ two_ne)
    rw [Wires.E, map_add, map_smul, eK, tJ, Nat.sub_self, List.drop_zero, lead_eq, List.length_map, List.length_range, List.takeWhile_map, List.length_map,
      smul_eq_mul, map_add, map_natCast]
    refine congrArg₂ (· + ·) ?_ (Int.cast_natCast _).symm
    show toScore (_ * if K < n then (K : Fp) else _) = _
    split_ifs
    · simp only [map_mul, map_natCast, map_pow, map_ofNat]; ring
    · rw [add_sub_cancel, mul_div_cancel₀ _ this, val_eq_toScore]
  have get (v : ℕ) (h : v < 23) : ((List.range 23).map fun v => e (w.output n far v)).getD (23 * 0 + v) 0 = e (w.output n far v) := by
    simp [List.getD_eq_getElem?_getD, h]
  rw [coinAt_eq]
  refine Prod.ext ((congrArg _ (get 0 (by omega))).trans eE) (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun l => ?_)
    (Prod.ext (funext fun l => ?_) (funext₂ fun j l => ?_)))) <;> dsimp only <;> rw [get _ (by omega)]
  · fin_cases j <;> rfl
  · fin_cases l <;> rfl
  · rw [X.tag l.2, map_mul, eE]; rfl
  · rw [X.tags j.2 l.2, map_mul]; rfl
/-- On true products the kept shares sum to the true coins. -/
theorem told_true {m mine o kept τ} (hm : 0 < m) (least : ∀ j < m, (mine j).map (·.2.2) = some (decide (j = 0))) (T : Told r m mine o kept)
    (X : Exact r G m (fun j => (mine j, o)) τ) (hk : k < r.A) :
    (∀ s ∈ signs r.n, τ (r.spot k (source s)) ≠ 0) ∧ ∑ j ∈ range m, kept j k = trueCoin r τ k := by
  obtain ⟨roots, t, keep, told⟩ := T
  obtain ⟨⟨o', same, opened⟩, sums⟩ := X
  obtain rfl : o = o' := same 0 hm
  let w := r.wires (cells r o) t k
  let e := ev ((r.layout True G).exact τ)
  let V := LinearMap.eqLocus (sumOf r m mine) e
  have one : (1 : Form) ∈ V := by
    show sumOf r m mine 1 = e 1
    have each j (hj : j < m) : (holder r (mine j)).share 1 = if j = 0 then 1 else 0 := by
      obtain ⟨⟨a, b, c⟩, e, q⟩ := Option.map_eq_some_iff.1 (least j hj)
      rw [e, holder, share_party, ev_const, show c = _ from q, show (1 : Form).2 = 1 from rfl]
      by_cases z : j = 0 <;> simp [z]
    rw [ev_const, sumOf_apply, sum_congr rfl fun j hj => each j (mem_range.1 hj), sum_ite_eq', if_pos (mem_range.2 hm)]
  have vx y (hy : y.Used r.n) : w.x y ∈ V := (sumOf_apply ..).trans ((sums _ (inside_x h hk hy) (by simp)).trans (ev_one ..).symm)
  have vxx y y' (hp : Paired r.n y y') (ne : y ≠ y') : w.xx y y' ∈ V :=
    (sumOf_apply ..).trans ((sums _ (inside_xx h hk hp) (hidden h hk hp ne)).trans (ev_one ..).symm)
  have carried s a (ha : Masks r.n s a) : w.carried r.n r.far a ∈ V :=
    (reading r.n r.far w s a h.2.1 ha).1 V one (fun y hy => vx y hy.1) fun y y' hp ne _ _ => vxx y y' hp ne
  have out v (hv : v < 23) : w.output r.n r.far v ∈ V := by
    unfold Wires.output
    split_ifs
    · exact carried (max (r.n - 2) 5) (mask 0) (by simp)
    · exact vx _ ‹_›
    · exact vx _ (show v - 5 < 3 by omega)
    all_goals
      exact add_mem (add_mem (vxx _ _ (paired_key (by omega) (by omega)) nofun) (V.smul_mem _ (vx _ (show (v - 8) / 3 < 5 by omega))))
        (V.smul_mem _ (vx _ (show (v - 8) % 3 < 3 by omega)))
  have X : Glaze.Game.OnEngine.Exact r.n r.far w e := ⟨ev_const _, fun y y' hp => by rw [ev_xx, ev_x, ev_x, exact_xx h hk hp],
    fun s a ha => (told k hk s a ha).trans (V.sub_mem (carried s a ha) (vx a ha.used))⟩
  have sign s (hs : s ∈ signs r.n) := sign_low (roots k hk s hs)
    ((opened _ (mem_shown.2 ⟨k, hk, s, hs, rfl⟩)).trans (exact_xx h hk (paired_self hs) τ))
  refine ⟨fun s hs => (sign s hs).1, ?_⟩
  rw [sum_congr rfl fun j hj => congrFun (keep j (mem_range.1 hj)) k, coinAt_sum, outs, List.map_map]
  refine (coinAt_outputs (fun k v => sumOf r m mine ((r.wires (cells r o) t k).output r.n r.far v)) hk).trans ?_
  rw [List.map_congr_left fun v hv => out v (List.mem_range.1 hv), coin_true X h.2.1 (fun s => 2 * (τ (r.spot k (source s))).val < Moulin.P)
    fun s hs => by rw [ev_sign, (sign s hs).2]; simp only [decide_eq_true_eq]]
  simp only [trueCoin, val_eq_toScore, w, e, ev_x]
end Refine.GlazeEngine.Truly
