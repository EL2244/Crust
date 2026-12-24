import Aggregate.Flat.Proof.Digest.Spare
import Aggregate.Inner.Proof.BoolHalf.CircWit
import Aggregate.Registered.Proof.Join
import Aggregate.Registered.Witness.Live
import Aggregate.Registered.Witness.Rounds
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop.Fields Aggregate.Iop.Inner.BoolProof

/-! # The registered form: an honest table passes the whole check -/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Complete Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Flat
open Aggregate.Flat3 (Plan nine five tree_after)
open Aggregate.Iop.Fields (K)
open Aggregate.Circuit.Compact (W)

theorem through_doomed {R R' S : Type} {f : ℕ → R → R'} (hf : ∀ i, 3 ≤ i → (f i).Surjective) {p : Plan} {κ} {Q : S → Prop}
    {q : Iop R' S} : ∀ {r c o} {ws : ℕ → ℕ → R}, p.Keeps q r c o → 3 ≤ c → Doomed κ Q ((through f q).tree ws) →
      Doomed κ Q (q.tree fun i x => f i (ws i x)) := by
  induction q with
  | done => exact fun _ _ => id
  | send _ _ ih => exact fun k c h m => ih m (k m) c (h m)
  | commit i _ _ ih =>
    intro r c o ws k c3 h m
    obtain rfl : i = c := k.1
    choose w hw using fun x => hf i c3 (m.1 x)
    convert ih m.2 (k.2.2.2 m.2) (by omega) (h (w, m.2)) using 2
    funext j x
    by_cases e : j = i
    · subst e; simp [hw]
    · simp [Function.update_of_ne e]
  | chal _ _ _ ih => exact fun k c h => doomed_chal_of_bad _ h fun x hc => ih x (k x) c (not_not.1 hc)
  | read _ _ _ _ ih => exact fun k c h => ih _ (k.2.2.2.2 _) c h

theorem far_each : Each.eachCirc.tl = 8 ∧ (Each.eachCirc.units.all fun u => u.t0 + u.rc.length ≤ 256 &&
    (List.finRange 25).all fun l => Live.far (u.input l)) = true := by decide +kernel
attribute [local irreducible] Each.eachCirc in
theorem rows_each : circuit.genRows = Each.eachCirc.genRows := rfl
theorem spare_each {z : ℕ → W} (hz : Spare z) : (Each.remap Each.eachCirc (fun _ _ => 0) fun _ => 0).check z :=
  Live.spare_far far_each.1 far_each.2 (by rw [← rows_each]; exact Live.far_rows) hz

variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] {c : Coins E} {y : Sys} {P : Pub}

omit [Fintype E] [CharP E 2] in
theorem row_onto (i : ℕ) (hi : 3 ≤ i) (hd : 0 < c.d) : (c.row i).Surjective := fun r =>
  ⟨fun j => c.limbs.symm (r (j / c.d)) ⟨j % c.d, Nat.mod_lt _ hd⟩, funext fun j => by
    rw [Coins.row, if_neg (by omega)]
    refine (congrArg _ (funext fun k => ?_)).trans (c.limbs.apply_symm_apply (r j))
    simp only [Nat.mul_add_div hd, Nat.div_eq_of_lt k.2, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2, add_zero, Fin.eta]⟩

/-- The word that names an element. -/
def toWord (w : K) : Word := (BitVec.ofNat 64 (wordNat β w)).toFin
theorem word_toWord (w : K) : Fields.word (toWord w) = w :=
  (algebraMap K E4).injective (word_word w)

attribute [local irreducible] Pub.second Pub.first Rows.trees back Pub.True in
theorem whole_live (h : c.Ok) (hy : y ∈ c.classes) (hP : Fits y P) (hd : 0 < c.d) (h3 : 3 < Fintype.card E) (g1 : c.g₂ ≤ 26)
    (g2 : y.gr ≤ 26) (g3 : y.top - c.less ≤ 26) (g4 : ∀ g ∈ y.pow, g ≤ 26) {w} {L : Keys} {a : Tab K}
    {ws : ℕ → ℕ → ℕ → Word} (hw : Witness c P L w (y.slot a)) (spare : ∀ j, P.s ≤ j → Spare (y.slot a j))
    (on : On y.t₁.group (range (y.cols P.slots)) a) (ne : a ≠ 0) (tL : L.Tree P.n fun x j => ws 0 x j)
    (com : Commits cm y.t₁.group (range (y.cols P.slots)) a fun r j => Fields.word (ws 1 r j)) :
    ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) (fun _ => True) ((listing c y P w).tree ws) := by
  obtain ⟨ok, en, er, et, eq⟩ := hP
  have hs : P.slots ≤ 2 ^ y.n := en ▸ ok.2.2.1
  obtain ⟨n, r, top, tq, s, rd, posn, shown⟩ := P
  obtain rfl : n = y.n := en
  obtain rfl : r = y.r := er
  obtain rfl : top = y.top := et
  obtain rfl : tq = y.tq := eq
  set P : Pub := ⟨y.n, y.r, y.top, y.tq, s, rd, posn, shown⟩
  obtain ⟨-, y1, y2, y3, -⟩ := h.2 y hy
  have RL := roundsLive nine five P L (y.slot a) nine_ok five_ok rfl rfl nine_pow five_pow nine_onto five_onto ok
  have sz : y.r + (P.e - 4) - 2 = y.n ∧ y.r + (P.e - 4) + 4 = y.n + 6 := by
    have := ok.1
    simp only [P, Pub.e, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this ⊢
    omega
  rw [whole_eq, tree_after]
  show ¬ Doomed _ _ (draw (Fin (y.n + 13) → E) fun p₁ => Prot.bind (.send E _) _)
  refine BoolProof.nd_all slim0 slim1 fun p₁ => nd_send (∑ i ∈ range (2 ^ 13), eqv 13 (drop y.n (point p₁)) i *
    ∑ j ∈ range (2 ^ y.n), eqv y.n (point p₁) j * algebraMap K E (Fields.word (y.slot a j i).toNat)) ?_
  generalize hv : (∑ i ∈ range (2 ^ 13), _ : E) = v₁
  refine nd_bind (R := fun x => x.1 = p₁ ∧ x.2.1 = v₁ ∧ P.True nine five L (y.slot a) x.2.2) (fun x hx => ?_)
    (nd_bind (fun o ho e => doomed_ret.1 e ⟨rfl, rfl, ho⟩) (RL.1 _ (fun g hg => by
      unfold Coins.nonce at hg; split at hg <;> cases hg; exact g1) hw.1 fun j hj u => ?_))
  swap
  · have z (π : ℕ) (hπ : 100 ≤ π) : Decode.plane (Decode.blk (y.slot a j)) π u = 0 := by
      rw [Decode.plane, Decode.blk, spare j hj _ (by omega)]; simp [Circuit.Compact.bit]
    have b (π k : ℕ) (hπ : 100 ≤ π) : Decode.bits (Decode.blk (y.slot a j)) π k u = 0 :=
      sum_eq_zero fun e _ => by rw [z _ (by omega), mul_zero]
    exact ⟨fun k _ => by rw [Decode.yv, z, z, z, z, b, b] <;> omega, b _ _ (by omega)⟩
  obtain ⟨p', v', o⟩ := x
  obtain ⟨rfl, rfl, ho⟩ : p' = p₁ ∧ v' = v₁ ∧ _ := hx
  obtain ⟨cc, hcc⟩ := RL.2 o
  have k2 : y.t₂.kappa = 3 + (y.n + 6 - y.second.n) := by show y.n + 9 - y.second.n = _; omega
  have p0 : 0 < 2 ^ y.second.n := by positivity
  let b : Tab K := fun col k => if col < 2 ^ y.t₂.kappa ∧ k < 2 ^ y.second.n then
    Fields.word (cc (k + 2 ^ y.second.n * (col / 8)) (col % 8)).toNat else 0
  have eb (x) (hx : x ∈ range (2 ^ (y.n + 6))) (i) (hi : i ∈ range 8) : y.entry b x i = cc x i := by
    have hi := mem_range.1 hi
    have : x / 2 ^ y.second.n < 2 ^ (y.n + 6 - y.second.n) :=
      Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' y3]; exact mem_range.1 hx)
    rw [Sys.entry]
    simp only [b]
    rw [if_pos ⟨by rw [k2, pow_add]; omega, Nat.mod_lt _ p0⟩, show (i + 8 * (x / 2 ^ y.second.n)) / 8 = x / 2 ^ y.second.n by omega,
      show (i + 8 * (x / 2 ^ y.second.n)) % 8 = i by omega, Nat.mod_add_div]
    exact ofNat_wordNat _
  have held (k : OnEntries E) (e : k.Holds (y.r + (P.e - 4) + 4) cc) : k.Holds (y.n + 6) (y.entry b) := by
    rw [sz.2] at e
    exact (sum_congr rfl fun x hx => sum_congr rfl fun i hi => by rw [eb x hx i hi]).trans e
  let m (r j : ℕ) : Word := toWord (enc y.second.n (b j) (cm r))
  refine nd_send (m, ()) ?_
  have w1 : Function.update ws 2 m 1 = ws 1 := Function.update_of_ne (by norm_num) _ _
  have w0 : Function.update ws 2 m 0 = ws 0 := Function.update_of_ne (by norm_num) _ _
  simp only [tree_after, Iop.tree, w0]
  show ¬ Doomed _ _ (draw (Fin (y.n + 6 + 3) → E) fun p₂ => Prot.bind (.send E _) _)
  refine BoolProof.nd_all slim0 slim1 fun p₂ => nd_send (∑ x ∈ range (2 ^ (y.n + 6)), ∑ i ∈ range 8, eqv (y.n + 6) (point p₂) x *
    eqv 3 (drop (y.n + 6) (point p₂)) i * algebraMap K E (Fields.word (y.entry b x i).toNat)) ?_
  generalize hv' : (∑ x ∈ range (2 ^ (y.n + 6)), _ : E) = v₂
  show ¬ Doomed _ _ (Prot.bind (ground _ _ _) _)
  rw [ground_bind]
  simp only [ret_bind, bind_bind]
  rw [← ground_bind]
  refine nd_bind (fun u hu => nd_bind (fun l hl => ?_) (trees_live E _ (y.slot a) cc _ (rows_ok nine_ok five_ok ok u) g3
    (by omega) hu.2)) (hcc y.gr (fun x j => (ws 0 x j).val) g2 tL ho)
  rw [back, tree_after]
  refine nd_bind (R := fun o => o.Holds β y.t₁.group a) (fun o' ho' hD => ?_) (booleanLive E c.Y y.n s y.lo w l.1 _ _
    (y.slot a) _ h.1 ((Nat.le_add_right _ _).trans hs) (fun _ _ e => if_neg e.not_gt) (sz.1 ▸ hl.1) hv (fun j _ => ?_)
    fun zo q => (y.holds_iff y1 y2 a zo q _).2 rfl)
  · refine openLive E c h h3 y hy g4 P.slots hs a b _ (fun r j => Fields.word (m r j)) o' _ _ _ _ _ on ne
      (fun col k e => if_neg fun g => e.elim (· (mem_range.2 g.1)) (·.not_gt g.2)) com (fun r _ j _ => word_toWord _)
      (fun x t => ?_) (fun x t => ?_) ho' hv' (held _ hl.2.1) (held _ hl.2.2)
      (through_doomed (fun i hi => row_onto i hi hd) (Coins.keeps_opening (P := trees c y P) h hy
        ⟨rfl, fun j d e => by simp [trees, e], fun j a e => by
          simp only [trees, show ¬ 3 + j < 2 by omega, show 3 + j ≠ 2 by omega, if_false, List.getD_eq_getElem?_getD,
            Nat.add_sub_cancel_left]
          rw [e]; rfl⟩ _ _ _ _ _ _) le_rfl hD)
    · rw [w1]; rfl
    · rw [Function.update_self]; rfl
  · by_cases hj : j < s
    · exact hw.2 j hj
    · rw [show (bool8 c.Y s w).inSlot j = Each.remap Each.eachCirc (fun _ _ => 0) fun _ => 0 by
        simp [Bool8.inSlot, bool8, hj]]
      exact spare_each (spare j (not_lt.1 hj))

end Aggregate.Registered
