import MoulinCores.Witness.Engine.Beside.Plan

/-! # One point at which all tests pass, for any corrupt set -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Wire.Witness Circuits Frame Frame.Order Wired Honest
open Honest.Point hiding tot_hand part_hand
open MoulinCores.Honest
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- A true run, in which the inputs of all parties stand. -/
def Full {G : Setting} [G.Chosen] (P : G.Program) (h : G.Hand) (w : G.H → G.Priv) (e : G.Replies) : Prop := P.TrueRun h w e ∧ ∀ j, P.Stands h w e j
/-- The values of a batch with the hidden stream `a`, known streams zero, no carried wire and the key in the store. -/
def handOf (key : Key) (a : F.Sources × F.Values) : (F.setting C C').Hand :=
  ⟨pick (G := F.setting C C') a fun _ => (default, 0), fun _ _ => none, 0, fun
    | .short n, i => if n.val = 16 then F.short.alg (key.2.1 i.2) else 0 | .low, _ | .high, _ => 0⟩
section
variable {β : Type} [AddCommMonoid β] (key : Key) (a : F.Sources × F.Values) (g : F.Sources × F.Values → β) (hg : g (default, 0) = 0)
include hg in
theorem tot_hand : tot (handOf (C := C) (C' := C') key a).t g = g a :=
  (sum_eq_single C' (fun _ _ h => (congrArg g (if_neg h)).trans hg) (by simp)).trans (congrArg g (if_pos rfl))
include hg in
theorem part_hand (j : p.Party) (hj : j ∈ C'.1 → g a = 0) : part (handOf (C := C) (C' := C') key a).t j g = g a := by
  by_cases e : j ∈ C'.1
  · rw [hj e]
    exact sum_eq_zero fun U hU => (congrArg g (if_neg fun h : U = C' => (mem_filter.1 hU).2 (h ▸ e))).trans hg
  · exact (sum_eq_single C' (fun _ _ h => (congrArg g (if_neg h)).trans hg) fun h => (h (mem_filter.2 ⟨mem_univ _, e⟩)).elim).trans
      (congrArg g (if_pos rfl))
end
section
variable {o : F.Order} {L : F.Layout C C'} {h : (F.setting C C').Hand} {x : p.Party → F.Index → Vec 6 Fq} {e : F.Values} (T : Full (o.program' L) h x e)
  {a : F.Index}
include T
theorem input_full {c : F.Column} (hx : o.New c.1 (F.home c.2.1)) (i) :
    inputBit o h.t e c i = spell (larger (part h.t (o.dealer c) (·.1.xi c))) i := by
  rw [inputBit, T.2 _ _ _ (role_input hx), truth_inputAt h x e hx, add_sub_cancel]
theorem make_full (ok : F.core.make.Layered) {g} (hx : o.New a (F.home g)) :
    makeBits o h.t e a g = F.core.make.wires () fun y => spell (larger (part h.t (o.dealer (a, g, y.1)) (·.1.xi (a, g, y.1)))) y.2 := by
  refine (wires_of ok () _ fun y => ?_).trans (congrArg _ (funext fun y => input_full T (c := (a, g, y.1)) hx y.2))
  refine (kept_of ((T.1.2.1 _ (.inl ⟨_, _, role_make hx⟩)).trans (truth_make h x e hx))).trans (Quad.value_congr (ok y).2.2 () fun
    | .inl v, _ => congrArg (_ + ·) (before_uses (x := .input (a, g, v.1) v.2) hx (by have := (ok y).1; show 1 < 1 + _; omega) e)
    | .inr y', h' => keptAt_prior (y := .make a g y) (y' := .make a g y') hx (Nat.add_lt_add_left h' _))
end

variable (X : F.Rules C C') (c : p.Crew) (H : Bytes → Out) in
/-- All terms sum to zero, and the values of true runs pass all tests. The point `v s o` stands for the value of the output `o` in the batch that makes it. -/
def IsPoint (key : Key) (msg : Bytes) (a₀ : F.Index) (a : Program → F.Sources × F.Values) (y : p.Party → Pair) (V : Vault p) : Prop :=
    let lead : High := fun _ => (Honest.flat p * 2 ^ (p.r - p.r₂) / 2 ^ (p.r - 4) : ℕ)
    MoulinCores.Honest.Pass H key msg V ∧ (V.tries (2, 0)).plan.nonce = (1, 0) ∧
    modq (V.tries (2, 0)).noise.1 = ∑ j ∈ p.signers c, modq (y j).1 ∧ (∀ k, (a k).2 = 0) ∧
    ∀ (g : Program → F.Dg) (salt : Program → p.Party → F.Dg) (w : p.Party → F.Index → Vec 6 Fq), (∀ j ∈ p.signers c, w j a₀ = image key.1.2 (y j)) →
      let P (k : Program) := (order c k (g k) (salt k)).program' (X.layout (order c k (g k) (salt k)))
      let h (k : Program) := handOf (C := C) (C' := C') key (a k)
      (∀ (e : p.Party → F.Values) e', ∑ j ∈ p.signers c, (P .attempts).privately j ((P .attempts).own j (h .attempts) (w j)) (e j) () (.terms a₀) +
        (P .attempts).summed (h .attempts) e' (.terms a₀) = 0) ∧
      ∀ (e : Program → F.Values) (w' : Program → p.Party → F.Index → Vec 6 Fq), (∀ k, Full (P k) (h k) (w' k) (e k)) →
        e .attempts (.terms a₀) = (fun _ => (Honest.flat p : Fq)) →
        let v (k : Program) (s : Frame.Sort') (o : F.Made s) : (F.kind s).P :=
          (((P k).out s o).map fun u => (P k).wire u.wire none (h k) (e k)).getD 0
        let o := values key ({ lead := update 0 (2, 0) lead } : Desk F.rings) V (2, 0) (0, 0)
        (∀ x, o.top x = F.embE (v .attempts .bit (.inr (.inl (a₀, x))))) ∧ (∀ i, o.point i = F.embQ (v .attempts .residue (true, a₀, i))) ∧
        (∀ i, o.product i = F.embP (v .nonces .wide (a₀, some i))) ∧ o.mask = F.embP (v .kits .wide (a₀, none)) ∧
        ∀ i, o.cells i = F.embE (v .kits .bit (.inr (.inr (a₀, i))))

/-- Some hidden streams and noises form such a point. -/
theorem goodPoint (X : F.Rules C C') (c : p.Crew) (k : ℕ) (H : Bytes → Out) (key : Key) (msg : Bytes) (a₀ : F.Index) (J : Joined X k) (h0 : a₀.val = 0)
    (s1 : size key.2.1 ≤ 4) (s2 : size key.2.2 ≤ 4) (hk : KeyTest key.2.1) (hw : ∀ i, ∃ x, p.Inside i x)
    (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) : ∃ a y V, IsPoint X c H key msg a₀ a y V := by
  have ok := J.frame
  choose x hx using hw
  have fit := fit_sampleInBall _ hc
  generalize hcd : sampleInBall (H (commitment H key.pub.pk msg 0)) = ch at hc fit
  let n : Nonce := ⟨⟨0, (fun i => (cross 0 key.2.1 i : Short)) - ∑ U, (0 : Pieces (Fin 256 → Short)) U - 0⟩, 0, 0⟩
  obtain ⟨E, hE, hb⟩ := coin_passes (verdict coinTail) J.profile.scale fit (shifts _ ch s1 hk fit) n rfl rfl 0
  obtain ⟨cb, -, hcb⟩ := (PMF.mem_support_map_iff _ _ _).1 (ok.circuits.2.2.2.2.1.symm ▸ hE)
  obtain ⟨nb, -, hnb⟩ := (PMF.mem_support_map_iff _ _ _).1 (ok.circuits.2.1.2.symm ▸ (entry_support (x := 0)).2 (by simp))
  let J₀ := Honest.flat p * 2 ^ (p.r - p.r₂)
  let pt : Vec 6 Fq := x + 16 * scale ch (modq key.2.2)
  obtain ⟨ξ, ξ0, ξE⟩ := exists_dealt (C' := C') ok c 0 a₀ (pt - 16 * p.moved fun _ => J₀)
  choose h₀ hid using exists_hidden (C' := C') ok c
  let j₀ := F.holder c 0 (h₀ 0)
  let arc (i : Place) := F.e.arc p.r p.r₂ (fun d => larger (ξ (F.e.seat i).1 d)) (F.e.seat i).2 J₀
  let u (l : Fin F.core.holders) (i : Place) (b : Fin 4) : Bit := if l = h₀ i then bitAt (-arc i).val b else 0
  have usum (i) : ∑ l, number (u l i) = (-arc i).val := by
    rw [sum_eq_single (h₀ i) (fun l _ h => by simp [u, h, Circuits.number]) (by simp)]
    simp only [u, if_true]; exact number_bitAt (ZMod.val_lt _)
  let y' := centred fun i => 16⁻¹ * ((pt - 16 * p.moved fun _ => J₀) i - (-arc i).val)
  let a : Program → F.Sources × F.Values
    | .attempts => ({ (default : F.Sources) with xi := fun c => ξ c.2.1 c.2.2, dither := fun _ => u }, 0)
    | .nonces => ({ (default : F.Sources) with bits := fun _ _ b => nb (some b), sign := fun _ _ => (nb none).val }, 0)
    | .kits => ({ (default : F.Sources) with coin := fun _ => cb }, 0)
  let V : Vault p := { nonces := fun _ => n, kits := fun _ => ⟨0, 0, E⟩, tries := fun _ => { plan := ⟨∅, (1, 0), ⟨0, 0⟩, 0⟩, point := pt } }
  have ec : chal H key msg V = ch := hcd
  refine ⟨a, fun j => if j = j₀ then (0, y') else 0, V, ⟨ec ▸ hc, fun i => ?_, ?_, ?_⟩, rfl, ?_, fun k => by cases k <;> rfl,
    fun g salt w hw => ?_⟩
  · rw [ec, show V.low key (2, 0) ch = x from add_sub_cancel_right _ _]; exact hx i
  · rw [ec]; exact hb
  · rw [sigOf, ec, ← hcd]; exact zero_signs s1 s2 H msg
  · exact modq_zero.trans (sum_eq_zero fun j _ => by dsimp only; split_ifs <;> exact modq_zero).symm
  intro P h
  dsimp only at hw
  have has (k) : (order c k (g k) (salt k)).Has k a₀ := ⟨rfl, h0.trans_lt Nat.one_pos⟩
  have new (b) : (order c .attempts (g .attempts) (salt .attempts)).New a₀ b := ⟨has _, rfl⟩
  have pξ (gr d) : part (h .attempts).t (F.dealer c 0 a₀ gr d) (·.1.xi (a₀, gr, d)) = ξ gr d := part_hand key _ _ rfl _ (ξ0 gr d)
  have pu (l i b) : part (h .attempts).t (F.holder c i l) (·.1.dither a₀ l i b) = u l i b :=
    part_hand key _ _ rfl _ fun m => if_neg fun e : l = h₀ i => hid i (e ▸ m)
  have core (i) : coreValue (order c .attempts (g .attempts) (salt .attempts)) (h .attempts).t (h .attempts).car a₀ i = (pt - 16 * p.moved fun _ => J₀) i :=
    (if_pos (new _)).trans ((sum_congr rfl fun d _ => congrArg _ (pξ _ d)).trans (ξE i))
  refine ⟨fun e e' => ?_, fun e w' T he => ?_⟩
  · simp only [P, privately_terms (has _), ownTerm_own, summed_terms _ _ (has _), core, sum_add_distrib]
    have e₁ : ∑ j ∈ p.signers c, w j a₀ = modq y' := by
      rw [sum_eq_single j₀ (fun j hj ne => by rw [hw j hj, if_neg ne, image_zero]) fun z => (z ((ok.roles c).2.2.2 0 (h₀ 0))).elim,
        hw _ ((ok.roles c).2.2.2 0 (h₀ 0)), if_pos rfl, Common.image, modq_zero, app_zero, zero_add]
    funext i
    have e₂ : ∑ j ∈ p.signers c, ∑ l with F.holder c i l = j, number (fun b => part (h .attempts).t j (·.1.dither a₀ l i b)) = (-arc i).val := by
      rw [← usum, ← sum_fiberwise_of_maps_to (s := univ) (g := F.holder c i) fun l _ => (ok.roles c).2.2.2 i l]
      exact sum_congr rfl fun j _ => sum_congr rfl fun l hl => congrArg Circuits.number (funext fun b => (mem_filter.1 hl).2 ▸ pu l i b)
    rw [Pi.add_apply, Pi.add_apply, e₁, Finset.sum_apply, ← sum_mul, ← Nat.cast_sum]
    erw [e₂]
    rw [modq_centred, Pi.zero_apply]; ring
  intro v o
  have lt : Honest.flat p < 2 ^ p.r₂ := Nat.mod_lt _ (by positivity)
  have rep (i) : reply a₀ (e .attempts) i = Honest.flat p := by
    obtain ⟨-, b, b', -⟩ := ok.engine.1.sizes
    rw [reply, he]
    exact ZMod.val_cast_of_lt (lt.trans_le ((Nat.pow_le_pow_right two_pos (b.trans b')).trans (by norm_num)))
  refine ⟨fun z => ?_, fun i => ?_, fun i => ?_, ?_, fun i => ?_⟩
  · obtain ⟨i, b⟩ := z
    have top := ok.circuits.1.top (fun d => larger (ξ (F.e.seat i).1 d)) (F.e.seat i).2 (Honest.flat p) (u · i) lt
    rw [usum, ZMod.natCast_zmod_val, Nat.cast_add] at top
    have inputs : (fun v => carryBits (order c .attempts (g .attempts) (salt .attempts)) (h .attempts).t (e .attempts) (h .attempts).car a₀ i (.inl v)) =
        Sum.elim (F.core.keptBits (fun d => spell (larger (ξ (F.e.seat i).1 d))) (F.e.seat i).2) fun y => u y.1 i y.2 := funext fun
      | .inr y => pu y.1 i y.2
      | .inl m => (if_pos (new _)).trans (congrArg ((F.core.keep _ m).value ()) ((make_full (T .attempts)
          ok.circuits.1.layered.1 (new _)).trans (congrArg _ (funext fun y => congrArg (fun z => spell (larger z) y.2) (pξ _ y.1)))))
    have val : v .attempts .bit (.inr (.inl (a₀, i, b))) = upE F (F.core.topBits (Honest.flat p)
        (F.core.keptBits (fun d => spell (larger (ξ (F.e.seat i).1 d))) (F.e.seat i).2) (u · i) b) := by
      refine (congrArg (fun t => (Option.map _ t).getD 0) (if_pos (has _))).trans ((wire_top _ _ _ (fun c => ((T .attempts).1.1.1 .bit c).1) a₀ i b).trans ?_)
      rw [carry_eq (T .attempts).1 ok.circuits.1.layered.1 ok.circuits.1.layered.2 ok.engine.2.2 (has _), inputs, rep]; rfl
    rw [val, emb_up, ← top_bits _ _ (top.trans (neg_add_cancel _)) b]
    simp only [o, values, Rings.digitsOf, update_self]; rfl
  · refine congrArg F.embQ (Eq.symm ((congrArg (fun t => (Option.map _ t).getD 0) (if_pos (has _))).trans ((wire_point _ _ _ a₀ i).trans ?_)))
    rw [core, show sumOfCells a₀ (e .attempts) = fun _ => J₀ from funext fun i => congrArg (· * _) (rep i), Pi.sub_apply, Pi.mul_apply,
      Pi.ofNat_apply, sub_add_cancel]
  · refine congrArg F.embP (Eq.symm ((congrArg (fun t => (Option.map _ t).getD 0) (if_pos (has _))).trans ((wire_product _ _ _ a₀ i).trans ?_)))
    have gb (j) : (fun v => gateBits (h .nonces).t (e .nonces) a₀ j (.inl v)) = nb := funext fun
      | none => (congrArg (parity (n := 16)) (tot_hand key (a .nonces) (·.1.sign a₀ j) rfl)).trans (parity_val (nb none))
      | some b => tot_hand key (a .nonces) (·.1.bits a₀ j b) rfl
    have zero : nonceValue (h .nonces).t (e .nonces) a₀ = 0 := funext fun j =>
      (nonce_eq (T .nonces).1 ok.circuits.2.1.1 (has _) j).trans ((congrArg Int.cast ((congrArg _ (gb j)).trans hnb)).trans Int.cast_zero)
    have up0 : up 0 = 0 := by decide +kernel
    rw [cover_eq (T .nonces).1 ok.circuits.2.1.1 (has _), zero, tot_hand key _ _ (congrArg Nat.cast up0), tot_hand key _ _ rfl]
    show (up 0 : Fp) + up (twisted 0 _ i - 0) = n.product i
    have c0 : cross 0 key.2.1 = 0 := sum_eq_zero fun _ _ => funext fun _ => by simp [Negacyclic.mul, Negacyclic.elt]
    simp [twisted, Nonce.product, n, c0, up0]
  · refine congrArg F.embP (Eq.symm ((congrArg (fun t => (Option.map _ t).getD 0) (if_pos (has _))).trans ((wire_drawWide _ _ _ _).trans ?_)))
    exact (tot_hand key _ _ rfl).trans (by simp [V, Kit.mask]; rfl)
  · have beta (b) : parity (tot (h .kits).t (·.1.beta a₀ b)) = 0 := (congrArg parity (tot_hand key _ _ rfl)).trans (by rw [parity_eq]; exact map_zero _)
    have d0 : down 0 = 0 := by simp [down]
    have diff : e .kits (.difference a₀) = (0 : ZMod (2 ^ 41)) := by
      rw [difference_eq (T .kits).1 (has _), tot_hand key _ _ (congrArg Nat.cast d0)]
      simp only [beta, Circuits.number, ZMod.val_zero, mul_zero, sum_const_zero, Nat.cast_zero, sub_zero]
      exact congrArg Nat.cast d0
    have val : v .kits .bit (.inr (.inr (a₀, i))) = upE F (if i.val = E % 2 ^ 41 / 2 ^ 35 then 1 else 0) := by
      refine (congrArg (fun t => (Option.map _ t).getD 0) (if_pos (has _))).trans ((wire_cell _ _ _ a₀ i).trans ?_)
      rw [add_eq (T .kits).1 ok.circuits.2.2.1 ok.circuits.2.2.2.1 (has _), ok.circuits.2.2.2.2.2, diff,
        show (fun b => tot (h .kits).t (·.1.coin a₀ b)) = cb from funext fun _ => tot_hand key _ _ rfl, hcb]
      simp only [beta, Circuits.number, ZMod.val_zero, mul_zero, sum_const_zero, zero_add]
    rw [val, apply_ite (upE F), apply_ite F.embE, map_one, map_one, map_zero, map_zero]
    simp only [o, values, V, Kit.cell, Pi.zero_apply, d0, sum_const_zero, zero_add]

end MoulinCores.Run.Mixed
