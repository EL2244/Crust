import Glaze.Lasting.Names.Statement.Worlds

/-! # The two worlds: one dealer of each place adds `g`, and its points and covers move to fit -/

noncomputable section

namespace Glaze.Lasting.Names

open Finset Polynomial
open scoped Classical

theorem chance_equiv {α : Type} [Fintype α] (e : α ≃ α) (E : α → Prop) : chance (fun a => E (e a)) = chance E := by
  unfold chance
  rw [card_equiv e (t := univ.filter E) (by simp)]

theorem chance_congr {α : Type} [Fintype α] {E E' : α → Prop} (h : ∀ a, E a ↔ E' a) : chance E = chance E' := by
  rw [show E = E' from funext fun a => propext (h a)]

variable {Ω F Place : Type} [Field F] {N T : ℕ} {L : Layout F Place N} {K : Finset (Fin N)}

theorem nodes_injOn (hx : Function.Injective L.x) (h0 : ∀ k, L.x k ≠ 0) (A : Finset (Fin N)) :
    Set.InjOn (fun k : Option (Fin N) => k.elim 0 L.x) A.insertNone := by
  rintro (_ | a) - (_ | b) - h
  · rfl
  · exact absurd h.symm (h0 b)
  · exact absurd h (h0 a)
  · exact congrArg some (hx h)

theorem card_nodes (A : Finset (Fin N)) : A.insertNone.card = A.card + 1 := card_insertNone A

theorem poly_degree (h : L.Fits T K) (d : Fin N) (w : F) (s : Fin N → F) : (L.poly d w s).degree < T := by
  have := Lagrange.degree_interpolate_lt (r := fun k : Option (Fin N) => k.elim (-w) s) (nodes_injOn h.1 h.2.1 (L.after d))
  rwa [card_nodes, (h.2.2.2 d).2] at this

theorem poly_zero (h : L.Fits T K) (d : Fin N) (w : F) (s : Fin N → F) : (L.poly d w s).eval 0 = -w :=
  Lagrange.eval_interpolate_at_node (i := none) _ (nodes_injOn h.1 h.2.1 (L.after d)) none_mem_insertNone

/-- A polynomial of degree below `T` with zeros at 0 and at `T - 1` parties is 0. -/
theorem eq_zero_of_zeros (h : L.Fits T K) {g : F[X]} (hg : g.degree < T) (g0 : g.eval 0 = 0) (A : Finset (Fin N))
    (hA : T ≤ A.card + 1) (hz : ∀ k ∈ A, g.eval (L.x k) = 0) : g = 0 := by
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero A.insertNone (nodes_injOn h.1 h.2.1 A) ?_ ?_
  · rw [card_nodes]; exact hg.trans_le (by exact_mod_cast hA)
  · rintro (_ | k) hk
    · exact g0
    · exact hz k (some_mem_insertNone.1 hk)

theorem poly_point (h : L.Fits T K) {d k : Fin N} (hk : k ∈ L.after d) (w : F) (s : Fin N → F) :
    (L.poly d w s).eval (L.x k) = s k :=
  Lagrange.eval_interpolate_at_node (i := some k) _ (nodes_injOn h.1 h.2.1 (L.after d)) (some_mem_insertNone.2 hk)

/-- `o` plus all values at the point of a party. -/
def Layout.share (L : Layout F Place N) (o : Place → F) (w : Place → Fin N → F) (s : Streams F Place N) (p : Place)
    (k : Fin N) : F :=
  o p + ∑ d ∈ L.dealers p, (L.poly d (w p d) (s p d)).eval (L.x k)

/-- The share that a party forms is the share on the streams of the dealers, moved by their slips toward it. -/
theorem formed_eq (h : L.Fits T K) (o : Place → F) (w : Place → Fin N → F) (s slip : Streams F Place N) (p : Place)
    (k : Fin N) : L.formed o w (s + slip) s p k = L.share o w (s + slip) p k +
      ∑ d ∈ L.dealers p, if k = d then 0 else if k ∈ L.after d then -slip p d k else slip p d k := by
  unfold Layout.formed Layout.share
  rw [add_assoc, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun d hd => ?_)
  by_cases e : k = d
  · simp [e]
  · by_cases e' : k ∈ L.after d
    · simp [e, e', poly_point h e']
    · simp only [if_neg e, if_neg e', Layout.sent, if_pos (And.intro hd (And.intro e e')), Option.getD_some, Pi.add_apply]
      ring

theorem view_zero (h : L.Fits T K) (K' : Finset (Fin N)) (o : Ω → Place → F) (w : Ω → Place → Fin N → F)
    (move : Place → Fin N → F) (a : Ω × Streams F Place N) :
    L.view K' o w 0 move a = ⟨a.1, L.sent (w a.1) a.2, fun p k => L.share (o a.1) (w a.1) a.2 p k + move p k,
      fun p d k => if d ∈ K' ∨ k ∈ K' then some (a.2 p d k) else none⟩ := by
  unfold Layout.view
  simp only [formed_eq h]
  simp

/-- How the streams of a dealer move when it adds `g`. -/
def Layout.lift (L : Layout F Place N) (d : Fin N) (g : F[X]) (k : Fin N) : F :=
  if k ∈ L.after d then g.eval (L.x k) else -g.eval (L.x k)

theorem poly_lift (h : L.Fits T K) {g : F[X]} (hg : g.degree < T) (g0 : g.eval 0 = 0) (d : Fin N) (w : F) (s : Fin N → F) :
    L.poly d w (s + L.lift d g) = L.poly d w s + g := by
  have inj := nodes_injOn h.1 h.2.1 (L.after d)
  symm
  refine Lagrange.eq_interpolate_of_eval_eq _ inj ?_ ?_
  · rw [card_nodes, (h.2.2.2 d).2]
    exact (degree_add_le _ _).trans_lt (max_lt (poly_degree h d w s) hg)
  · rintro (_ | k) hk
    · simp [poly_zero h, g0]
    · have e : (L.poly d w s).eval (L.x k) = s k := Lagrange.eval_interpolate_at_node (i := some k) _ inj hk
      simp [e, Layout.lift, some_mem_insertNone.1 hk]

/-- The move of all streams: one dealer of each place adds `g`. -/
def Layout.lifts (L : Layout F Place N) (h : L.Fits T K) (g : Place → F[X]) : Streams F Place N :=
  fun p d => if d = (h.2.2.1 p).choose then L.lift d (g p) else 0

theorem sent_lifts (h : L.Fits T K) {g : Place → F[X]} (hg : ∀ p, (g p).degree < T) (g0 : ∀ p, (g p).eval 0 = 0)
    (w : Place → Fin N → F) (s : Streams F Place N) : L.sent w (s + L.lifts h g) = L.sent w s := by
  funext p d k
  unfold Layout.sent
  split_ifs with c
  · by_cases e : d = (h.2.2.1 p).choose
    · have : (s + L.lifts h g) p d = s p d + L.lift d (g p) := by simp [Layout.lifts, if_pos e]
      rw [this, poly_lift h (hg p) (g0 p)]
      simp only [Layout.lift, if_neg c.2.2, eval_add, Pi.add_apply]
      congr 1
      ring
    · have : (s + L.lifts h g) p d = s p d := by simp [Layout.lifts, if_neg e]
      rw [this]
  · rfl

theorem share_lifts (h : L.Fits T K) {g : Place → F[X]} (hg : ∀ p, (g p).degree < T) (g0 : ∀ p, (g p).eval 0 = 0)
    (o : Place → F) (w : Place → Fin N → F) (s : Streams F Place N) (p : Place) (k : Fin N) :
    L.share o w (s + L.lifts h g) p k = L.share o w s p k + (g p).eval (L.x k) := by
  unfold Layout.share
  have : ∀ d ∈ L.dealers p, (L.poly d (w p d) ((s + L.lifts h g) p d)).eval (L.x k) =
      (L.poly d (w p d) (s p d)).eval (L.x k) + if d = (h.2.2.1 p).choose then (g p).eval (L.x k) else 0 := by
    intro d _
    by_cases e : d = (h.2.2.1 p).choose
    · have : (s + L.lifts h g) p d = s p d + L.lift d (g p) := by simp [Layout.lifts, if_pos e]
      rw [this, poly_lift h (hg p) (g0 p), if_pos e, eval_add]
    · have : (s + L.lifts h g) p d = s p d := by simp [Layout.lifts, if_neg e]
      rw [this, if_neg e, add_zero]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq', if_pos (h.2.2.1 p).choose_spec.1, add_assoc]

/-- A move of the shares by `g` can be taken out of each event, if `g` has zeros at the helpers. -/
theorem chance_lifts [Fintype Ω] [Fintype F] [Fintype Place] (h : L.Fits T K) {g : Place → F[X]}
    (hg : ∀ p, (g p).degree < T) (g0 : ∀ p, (g p).eval 0 = 0) (gK : ∀ p, ∀ k ∈ K, (g p).eval (L.x k) = 0)
    (o : Ω → Place → F) (w : Ω → Place → Fin N → F) (move : Place → Fin N → F) (E : View Ω F Place N → Prop) :
    chance (fun a => E (L.view K o w 0 move a)) =
      chance (fun a => E (L.view K o w 0 (fun p k => (g p).eval (L.x k) + move p k) a)) := by
  rw [← chance_equiv ((Equiv.refl Ω).prodCongr (Equiv.addRight (L.lifts h g)))]
  refine chance_congr fun a => iff_of_eq (congrArg E ?_)
  have held : ∀ p d k, d ∈ K ∨ k ∈ K → L.lifts h g p d k = 0 := by
    intro p d k c
    unfold Layout.lifts
    split_ifs with e
    · rcases c with c | c
      · exact absurd (e ▸ c) (h.2.2.1 p).choose_spec.2
      · simp [Layout.lift, gK p k c]
    · rfl
  simp only [view_zero h, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, id, Prod.map_snd, Equiv.coe_addRight,
    sent_lifts h hg g0, share_lifts h hg g0, add_assoc, View.mk.injEq, true_and]
  funext p d k
  split_ifs with c
  · simp [held p d k c]
  · rfl

theorem zero_at_helpers {S : Finset (Fin N)} {i j : Fin N} {ζ : Place → F} {g : Place → F[X]} (hK : K ⊆ S \ {i, j})
    (hg : L.Shift T S i j ζ g) (p : Place) (k : Fin N) (hk : k ∈ K) : (g p).eval (L.x k) = 0 := by
  have : k ∈ S ∧ k ≠ i ∧ k ≠ j := by simpa using hK hk
  exact (hg p).2.2.2 k this.1 this.2.1 this.2.2

theorem shift_exists (h : L.Fits T K) {S : Finset (Fin N)} (hS : S.card = T) {i j : Fin N} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (ζ : Place → F) : ∃ g, L.Shift T S i j ζ g := by
  have inj := nodes_injOn h.1 h.2.1 (S.erase j)
  refine ⟨fun p => Lagrange.interpolate (S.erase j).insertNone (fun k => k.elim 0 L.x)
    fun k => if k = some i then ζ p else 0, fun p => ⟨?_, ?_, ?_, fun k hk hki hkj => ?_⟩⟩
  · have := Lagrange.degree_interpolate_lt (r := fun k => if k = some i then ζ p else 0) inj
    rwa [card_nodes, card_erase_add_one hj, hS] at this
  · simpa using Lagrange.eval_interpolate_at_node (i := some i) (fun k => if k = some i then ζ p else 0) inj
      (some_mem_insertNone.2 (mem_erase.2 ⟨hij, hi⟩))
  · simpa using Lagrange.eval_interpolate_at_node (i := none) (fun k => if k = some i then ζ p else 0) inj
      none_mem_insertNone
  · simpa [hki] using Lagrange.eval_interpolate_at_node (i := some k) (fun k => if k = some i then ζ p else 0) inj
      (some_mem_insertNone.2 (mem_erase.2 ⟨hkj, hk⟩))

theorem worldsClaim : WorldsClaim := by
  intro Ω F Place _ _ _ _ N T L o w S K i j ζ h hS hi hj hij hK M
  have hN : T ≤ N := by simpa [hS] using card_le_univ S
  refine ⟨?_, by simp [M, hij, hi], shift_exists h hS hi hj hij ζ, fun g hg => ⟨fun p hp k hk => ?_, fun E => ?_⟩⟩
  · rw [card_insert_of_notMem (by simpa using hj), card_compl, hS, Fintype.card_fin]
  · simp only [Layout.moveB, if_pos hk, ne_eq, neg_eq_zero]
    intro hz
    have hk' : k ∉ (S.erase i).erase j := by
      rcases mem_insert.1 hk with rfl | hk
      · simp
      · simp [mem_compl.1 hk]
    have := eq_zero_of_zeros h (hg p).1 (hg p).2.2.1 (insert k ((S.erase i).erase j)) (by
      rw [card_insert_of_notMem hk', card_erase_add_one (mem_erase.2 ⟨hij.symm, hj⟩), card_erase_add_one hi, hS])
      (fun a ha => by
        rcases mem_insert.1 ha with rfl | ha
        · exact hz
        · exact (hg p).2.2.2 a (mem_erase.1 (mem_erase.1 ha).2).2 (mem_erase.1 (mem_erase.1 ha).2).1 (mem_erase.1 ha).1)
    exact hp (by rw [← (hg p).2.1, this, eval_zero])
  · rw [chance_lifts h (fun p => (hg p).1) (fun p => (hg p).2.2.1) (zero_at_helpers hK hg)]
    congr 1
    funext a
    congr 2
    funext p k
    by_cases hk : k ∈ M
    · have : k ≠ i := by rintro rfl; exact absurd hk (by simp [M, hij, hi])
      simp [Layout.moveB, moveA, hk, this]
    · have hk' : k ≠ j ∧ k ∈ S := by simpa [M] using hk
      by_cases e : k = i
      · simp [Layout.moveB, moveA, e ▸ hk, e, (hg p).2.1]
      · simp [Layout.moveB, moveA, hk, e, (hg p).2.2.2 k hk'.2 e hk'.1]

theorem pairClaim : PairClaim := by
  intro Ω F Place _ _ _ _ N T L o w S K i j ζ g h _ _ _ hij hK hg E hE
  rw [chance_lifts h (fun p => (hg p).1) (fun p => (hg p).2.2.1) (zero_at_helpers hK hg)]
  have key : ∀ p, ∀ k ∈ S, (g p).eval (L.x k) + L.moveB {j} g p k = moveA i ζ p k := by
    intro p k hk
    by_cases e : k = j
    · simp [Layout.moveB, moveA, e, hij.symm]
    · by_cases e' : k = i
      · simp [Layout.moveB, moveA, e', hij, (hg p).2.1]
      · simp [Layout.moveB, moveA, e, e', (hg p).2.2.2 k hk e' e]
  refine chance_congr fun a => ⟨hE _ _ fun p k hk => ?_, hE _ _ fun p k hk => ?_⟩ <;>
    simp only [Layout.view, key p k hk]

theorem dealerClaim : DealerClaim := by
  intro Ω F Place _ _ _ _ N T L o w K c i ζ h hc cK iK deals E
  rw [← chance_equiv ((Equiv.refl Ω).prodCongr (Equiv.addRight (L.slipC c i ζ))) fun a => E (L.view K o w 0 _ a)]
  refine chance_congr fun a => iff_of_eq (congrArg E ?_)
  rw [view_zero h]
  simp only [Layout.view, formed_eq h, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, id, Prod.map_snd,
    Equiv.coe_addRight, View.mk.injEq, true_and, Pi.zero_apply, add_zero]
  refine ⟨funext fun p => funext fun k => congrArg _ ?_, funext fun p => funext fun d => funext fun k => ?_⟩
  · by_cases e : k = i
    · subst e
      by_cases z : ζ p = 0
      · simp [Layout.slipC, moveA, z]
      · rw [sum_eq_single_of_mem c (deals p z) fun d _ hd => by simp [Layout.slipC, hd]]
        by_cases e' : k ∈ L.after c <;> simp [Layout.slipC, moveA, e', hc.symm]
    · simp [Layout.slipC, moveA, e]
  · split_ifs with e
    · have : ¬(d = c ∧ k = i) := by rintro ⟨rfl, rfl⟩; tauto
      simp [Layout.slipC, this]
    · rfl

/-- The dealt shares lie on one polynomial of degree below `T` with the dealt value at 0. -/
theorem share_poly (h : L.Fits T K) (o : Place → F) (w : Place → Fin N → F) (s : Streams F Place N) (p : Place) :
    ∃ f : F[X], f.degree < T ∧ f.eval 0 = o p - ∑ d ∈ L.dealers p, w p d ∧ ∀ k, L.share o w s p k = f.eval (L.x k) := by
  have hT : 0 < T := by
    obtain ⟨d, -⟩ := h.2.2.1 p
    have := (h.2.2.2 d).2
    omega
  refine ⟨C (o p) + ∑ d ∈ L.dealers p, L.poly d (w p d) (s p d), ?_, ?_, fun k => ?_⟩
  · refine (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt (by exact_mod_cast hT)) ?_)
    exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun d _ => poly_degree h _ _ _)
  · simp [eval_finsetSum, poly_zero h, sub_eq_add_neg]
  · simp [Layout.share, eval_finsetSum]

theorem sum_weight (h : L.Fits T K) {S : Finset (Fin N)} (hS : T ≤ S.card) {f : F[X]} (hf : f.degree < T) :
    ∑ k ∈ S, L.weight S k * f.eval (L.x k) = f.eval 0 := by
  have e := Lagrange.eq_interpolate (s := S) (v := L.x) h.1.injOn (hf.trans_le (by exact_mod_cast hS))
  conv_rhs => rw [e]
  simp [Lagrange.interpolate_apply, eval_finsetSum, Layout.weight, mul_comm]

theorem weight_ne_zero (h : L.Fits T K) {S : Finset (Fin N)} {i : Fin N} : L.weight S i ≠ 0 := by
  simp only [Layout.weight, Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  refine prod_ne_zero_iff.2 fun k hk => mul_ne_zero (inv_ne_zero (sub_ne_zero.2 fun e => ?_)) ?_
  · exact (mem_erase.1 hk).1 (h.1 e).symm
  · simpa using h.2.1 k

theorem movedClaim : MovedClaim := by
  intro Ω F Place _ N T L o w S K i ζ a p h hS used
  refine ⟨fun k => by simp only [used, view_zero h, Layout.share], ?_, fun _ => weight_ne_zero h⟩
  obtain ⟨f, hf, f0, hs⟩ := share_poly h (o a.1) (w a.1) a.2 p
  simp only [used, view_zero h, hs, mul_add, sum_add_distrib, sum_weight h hS hf, f0, moveA, mul_ite, mul_zero, sum_ite_eq']

theorem ofNat_injOn {N : ℕ} [NeZero N] (c : ℕ) : Set.InjOn (fun a => Fin.ofNat N (c + a)) (Set.Iio N) := by
  intro a ha b hb e
  have : (c + a) % N = (c + b) % N := congrArg Fin.val e
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' c this) ha hb

theorem layoutClaim : LayoutClaim := by
  intro Q N T _ _ Place number K h1 hT hQ
  have dealers : ∀ p, ((cyclic Q N T number).dealers p).card = T := fun p => by
    simp only [cyclic]
    rw [card_image_of_injOn ((ofNat_injOn _).mono fun a ha => by simp at ha ⊢; omega), card_range]
  refine ⟨⟨fun a b e => ?_, fun k e => ?_, fun p => exists_mem_notMem_of_card_lt_card (by rw [dealers p]; exact h1),
    fun d => ⟨fun hd => ?_, ?_⟩⟩, dealers⟩
  · have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext (by omega)
  · have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 e)
    omega
  · obtain ⟨a, ha, e⟩ := mem_image.1 hd
    rw [mem_Ico] at ha
    have e' : Fin.ofNat N (d.val + a) = Fin.ofNat N (d.val + 0) := by rw [e]; simp
    have := ofNat_injOn (N := N) d.val (show a < N by omega) (show 0 < N by omega) e'
    omega
  · simp only [cyclic]
    rw [card_image_of_injOn ((ofNat_injOn _).mono fun a ha => by simp at ha ⊢; omega), Nat.card_Ico]
    omega

end Glaze.Lasting.Names

end
