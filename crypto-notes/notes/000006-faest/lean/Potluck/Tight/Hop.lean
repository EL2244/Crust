import Potluck.Tight.Sandwich
import Potluck.Tight.Inspect
/-! Test 1 bounds the distance between Games 1 and 2. -/
namespace Faest.Tight
open Prog hiding pure bind
open Quantum
open Single (openingOf lastOf)
variable {C : Ctx} {d : Nat} {α : Type}

namespace Hop
open Basic Sim

/-- Under any handler that forwards `Hlbl`, `H₄` and `H₀`, a draft from the real tree is a real presignature. -/
theorem draft_real (hP : Ctx.ParamsOK C.P) (H : Fn C.P.M) {σ : Type} (h : Handler C.O C.O σ)
    (hh : ∀ (q : Query) s f, q.tag ≠ .H21 → (h q s).ev H f = f (H q, s)) (k pk r ivpre ans s) (f : Single.Token C → σ → Rat) :
    ((treeDraft C k pk (lblV H pk) (openingOf C ans) (C.outOfTree (openingOf C ans) ivpre r (ivV H ivpre (lblV H pk))
      (C.uhV H (ivV H ivpre (lblV H pk))))).simulate h s).ev H (fun x => f (x.1, ans) x.2) =
    ((C.preSign k pk r ivpre).simulate h s).ev H fun x => f (tokenOf C x.1 ans) x.2 := by
  have e0 : ∀ t i n s f, t ≠ .H21 → ((C.hash t i n).simulate h s).ev H f = (C.hash t i n).ev H fun a => f (a, s) := fun t i n s f e => by
    rw [Ctx.hash, simulate_bind, ev_bind, simulate_ask, hh _ _ _ e]; rfl
  have e1 : ∀ s f, ((C.label pk).simulate h s).ev H f = f (lblV H pk, s) := fun s f => e0 _ _ _ _ _ (by decide)
  have e2 : ∀ lbl s f, ((C.hash .H4 (C.zH4 ivpre lbl) 128).simulate h s).ev H f = f (ivV H ivpre lbl, s) := fun _ s f => e0 _ _ _ _ _ (by decide)
  have e3 : ∀ iv s f, ((C.uhash iv).simulate h s).ev H f = f (C.uhV H iv, s) := fun iv s f => by
    refine Eq.trans (b := (C.uhash iv).ev H fun a => f (a, s)) ?_ (by simp only [Ctx.sev_uhash])
    unfold Ctx.uhash; split
    · rfl
    · exact e0 _ _ _ _ _ (by decide)
  simp only [treeDraft, Ctx.preSign, bind_eq, pure_eq, simulate_bind, simulate_pure, ev_bind, ev_pure, e1, e2, e3, tokenOf,
    show ∀ δ iv uh, (C.outOfTree δ ivpre r iv uh).ivpre = ivpre from fun _ _ _ => rfl]
  generalize ivV H ivpre (lblV H pk) = iv
  generalize C.uhV H iv = uh
  generalize openingOf C ans = δ
  have hn : (C.outOfTree δ ivpre r iv uh).nodes.take (C.revealed δ).length = (C.revealed δ).map fun α => (C.fullKeys iv r).getD α 0 :=
    List.take_of_length_le (by simp [Ctx.outOfTree])
  have h1 : C.openedComs δ (C.outOfTree δ ivpre r iv uh).coms (C.leaves uh iv (C.openedKeys iv δ (C.outOfTree δ ivpre r iv uh).nodes)) =
      (C.leaves uh iv (C.fullKeys iv r)).map (·.map (·.2)) :=
    Ctx.openedComs_honest uh iv hP r δ hn fun i hi => Ctx.vector_ofFn_getD _ _ hi
  have h2 : ((C.streams iv (C.leaves uh iv (C.openedKeys iv δ (C.outOfTree δ ivpre r iv uh).nodes))).zipIdx.map fun x =>
      x.1.set (C.idx δ x.2) ((C.outOfTree δ ivpre r iv uh).hid.getD x.2 0)) = C.streams iv (C.leaves uh iv (C.fullKeys iv r)) :=
    Ctx.streams_set_honest uh iv hP r δ hn fun i hi => Ctx.vector_ofFn_getD _ _ hi
  rw [h1, h2]
  rfl

theorem chosen_real (hP : Ctx.ParamsOK C.P) (H : Fn C.P.M) (k pk ch1 ans f) : (chosenR k pk ch1 ans id id).ev H f =
    (early C ch1 (C.freshPresig k pk)).ev H fun x => f ⟨fixed C (tokenOf C x.1 ans), x.2, some x.1.a⟩ := by
  simp only [chosenR, early, Ctx.freshPresig, bind_eq, simulate_bind, simulate_bits, ev_bind, ev_pure, ev_bits, ev_label, ev_treeReal, id]
  rw [avg_comm]
  exact avg_congr fun r => avg_congr fun ivpre =>
    draft_real hP H _ (fun q s f e => by simp only [ite_eq_right e]; rfl) k pk r ivpre ans [] fun t tb => f ⟨fixed C t, tb, some t.1.a⟩

theorem card_choose (hP : Ctx.ParamsOK C.P) (H : Fn C.P.M) (w l k pk f) :
    ((card C w l false k pk).lift C.treeReal).ev H f = (earlyPresig C k pk).ev H fun x => (choose C w l x).ev H f := by
  rw [card_lift]; unfold choose
  generalize 2 ^ 32 = n
  simp only [earlyPresig, ev_bind]
  refine ev_congr' fun ch1 => ?_
  rw [ev_comm H H (early C ch1 _)]
  refine ev_congr' fun coin => ?_
  split
  · simp only [Bool.false_eq_true, ite_false, ev_bind, ev_pure, chosen_real hP]; exact ev_comm ..
  · simp only [ev_bind, ev_pure]

theorem draws_map {β : Type} {H : Fn C.P.M} {P : Prog C.O α} {Q : Prog C.O β} {g : α → Prog C.O β}
    (h : ∀ f, Q.ev H f = P.ev H fun x => (g x).ev H f) (n f) : draws H Q n f = draws H P n fun xs => (mapList g xs).ev H f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [draws, h, ih, mapList, ev_bind, ev_pure]
    simp only [← ev_vec_draws]
    exact ev_congr' fun _ => ev_comm ..

theorem all_vec {P : α → Prop} {p : Prog C.O α} (h : All P p) (n) : All (fun v => ∀ x ∈ v.toList, P x) (vec p n) := by
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    refine ih.bind fun v hv => h.bind fun a ha x hx => ?_
    rw [Vector.toList_push, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (hv x) (· ▸ ha)

theorem choose_ok (w l) {x : C.Presig × Cache C.P.M} (h : ∀ e ∈ x.2, e.1.tag = .H21) : All Card.OK (choose C w l x) := by
  unfold choose
  generalize 2 ^ 32 = n
  refine skip fun _ => ?_
  split
  · exact skip fun _ => ⟨h, .inr ⟨_, rfl⟩⟩
  · exact ⟨h, .inl ⟨rfl, _, _, rfl⟩⟩

theorem late_levels {P : Nat → Bool → Nat → Prop} (h : ∀ w k, Late (P · w k)) (K) : Late fun n => ∀ w, ∀ k ∈ List.range K, P n w k :=
  late_mono (exists_bound (β := Bool × Fin K) fun x => h x.1 x.2) fun _ e w k hk => e (w, ⟨k, List.mem_range.1 hk⟩)

theorem rate_pos (k : Nat) : (0 : Rat) < 1 / 2 ^ k := one_div_pos (Rat.pow_pos (by decide))

theorem cost_nonneg (K k) : 0 ≤ cost K k := by
  have := rate_pos k
  unfold cost; generalize (1 : Rat) / 2 ^ k = x at *; split <;> grind

theorem cost_sum (K : Nat) : lsum (List.range (K + 1)) (cost K) ≤ (K : Rat) / 2 + 5 / 4 := by
  have h : ∀ n ≤ K, lsum (List.range n) (cost K) = (n : Rat) / 2 + 1 / 4 - 1 / 2 ^ n / 4 := fun n hn => by
    induction n with
    | zero => simp; grind
    | succ n ih =>
      have e : (1 : Rat) / 2 ^ (n + 1) = 1 / 2 ^ n / 2 := by
        simp only [Rat.pow_succ, Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]; exact Rat.mul_comm ..
      rw [List.range_succ, lsum_append, ih (by omega), lsum_cons, lsum_nil, cost, ite_eq_right (by omega), e, Rat.natCast_add]
      clear ih e; generalize (1 : Rat) / 2 ^ n = x; grind
  rw [List.range_succ, lsum_append, h K (Nat.le_refl _), lsum_cons, lsum_nil, cost, ite_eq_left rfl]
  have := rate_pos K
  clear h; generalize (1 : Rat) / 2 ^ K = x at *; grind

/-- The bound of the inspection lemma, with the hit probabilities `h`. -/
def loss (K : Nat) (h : Bool → Nat → Rat) : Rat :=
  2 * ((K : Rat) + 5 / 2) * lsum [false, true] fun w => lsum (List.range (K + 1)) fun k => cost K k * h w k

theorem loss_mono {K h h'} (e : ∀ w, ∀ k ∈ List.range (K + 1), h w k ≤ h' w k) : loss K h ≤ loss K h' :=
  Rat.mul_le_mul_of_nonneg_left (lsum_mono fun w _ => lsum_mono fun k hk => Rat.mul_le_mul_of_nonneg_left (e w k hk) (cost_nonneg ..))
    (by clear e; have := Rat.natCast_nonneg (a := K); grind)

theorem loss_const (K : Nat) {r : Rat} (hr : 0 ≤ r) : loss K (fun _ _ => 625 / 288 * r) ≤ 625 / 144 * ((K : Rat) + 5 / 2) ^ 2 * r := by
  have := Rat.mul_le_mul_of_nonneg_left (cost_sum K)
    (Rat.mul_nonneg (a := (K : Rat) + 5 / 2) (by have := Rat.natCast_nonneg (a := K); grind) hr)
  simp only [loss, lsum_mul_right, lsum_cons, lsum_nil]
  generalize lsum _ (cost K) = x at *
  generalize (K : Rat) = y at *
  grind

theorem fixed_hop (strong) {A : C.QPreForger} {pk} (hA : (A.run pk).Unitary) {xs : List (C.Presig × Cache C.P.M)}
    (hx : ∀ x ∈ xs, ∀ e ∈ x.2, e.1.tag = .H21) {K : Nat} (hK : xs.length ≤ 2 ^ K) (H0) :
    val23 C H0 (playEarly C false strong A pk xs) ≤ 2 * val23 C H0 (playEarly C true strong A pk xs) +
      loss K fun w k => 625 / 288 * (mapList (choose C w k) xs).ev H0 fun cs => val23 C H0 (runOn C false A pk cs) := by
  obtain ⟨n, h⟩ := (inspect_le strong A pk hx hK H0).and (late_levels (fun w k =>
    Late.all ((all_mapList fun x e => choose_ok w k (hx x e)).mono fun cs hc => sandwich hA hc.2 false H0)) (K + 1))
  obtain ⟨a, b⟩ := h n (Nat.le_refl _)
  refine Rat.le_trans a (Rat.add_le_add_left.2 (loss_mono fun w k hk => ?_))
  rw [← ev_mul_left]
  have flip : ∀ {x y : Rat}, 288 / 625 * x ≤ y → x ≤ 625 / 288 * y := by clear h a b hx hK hk; grind
  exact ev_mono_on (b w k hk) fun cs e => flip e.1

end Hop
open Basic Hop

theorem early_hop (G : Good C) (strong) {A : Family C d} (hA : ∀ k pk, (A k pk).Unitary) {qp K : Nat} (hK : qp ≤ 2 ^ K) {r : Rat}
    (hr : ∀ w, ∀ l ≤ K, real C A qp w l false false ≤ r) :
    probQROM (gameEarly C false strong A qp) ≤ 2 * probQROM (gameEarly C true strong A qp) + 625 / 144 * ((K : Rat) + 5 / 2) ^ 2 * r := by
  have game := fun w => split_draws (P := fun kp => earlyPresig C kp.1 kp.2)
    (fun kp => seq (atMost_bits _ _) fun _ => early_avoids _ (fresh_avoids _ _)) qp fun kp => playEarly C w strong (A.at kp.1) kp.2
  obtain ⟨n, h⟩ := (game false).and ((game true).and (late_levels (fun w k => real_eq A qp w k false false) (K + 1)))
  obtain ⟨g0, g1, e⟩ := h n (Nat.le_refl _)
  obtain ⟨L, -, c⟩ := exists_covers n
  have up := loss_mono (K := K) fun w k hk => Rat.mul_le_mul_of_nonneg_left (c := 625 / 288)
    (Rat.le_trans (Std.le_of_eq (e w k hk L c).symm) (hr w k (Nat.le_of_lt_succ (List.mem_range.1 hk)))) (by decide +kernel)
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (Rat.le_trans up (loss_const K (Rat.le_trans (probQROM_nonneg _) (hr false 0 (Nat.zero_le _))))))
  rw [gameEarly, gameEarly, g0 L c, g1 L c]
  simp only [fun H w l k pk => draws_map (card_choose G.ok.params H w l k pk)]
  simp only [loss, E0, ← Es_mul_left, ← Es_lsum, ← Es_add]
  refine Es_mono fun H => ?_
  simp only [← ev_vec_draws, ← ev_mul_left H C.keyGen, ← ev_mul_left H (vec _ qp), ← ev_lsum, ← ev_add]
  exact ev_mono _ _ fun kp => ev_mono_on (Hop.all_vec (skip fun _ => early_first _ _) qp) fun v hv =>
    fixed_hop strong (A := A.at kp.1) (hA _ _) hv (by simpa using hK) H

end Faest.Tight
