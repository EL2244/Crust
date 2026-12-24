import LargeTables.Proof.Wire.Honest.Messages
import LargeTables.Witness.Controls.SignerFalse

/-! # Controls on messages: the wrap, the blinds, the MACs and the streams over bodies

Each claim drops one part of a message or of the test of a keeper, and shows what a coordinator reads from the messages of the honest signers. The oracles are
fixed functions, the points are those of the values in a vault (Fits, which an honest stock meets), and the points of C⁺ are zero. None is played in a whole
game. Each claim also says what the true rule gives instead. -/
noncomputable section
namespace LargeTables.Witness.Controls.OnWire
open Common Common.KeyOnly SeedEngine Finset Function Classical LargeTables.Wire LargeTables.Wire.Calm
open MoulinTables (Name)
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {g : Tables R} {C C' : Finset p.Party} {key : Key} {n : ℕ} {V : Vault p} {b : Name → Fin p.T → R.K}
  {m : p.Party → Mine R} {l : Listing p} (h : Fits C C' key n V b m l) (A : Mat)
include h

/-- The sum toward the key of a wrap, on any reported coin. -/
theorem wrap_sum (chals : List Chal) {v : View p} (hv : v.list = l) {κ : p.Toss} (ht : v.toss = some κ) {k : p.Party} (hk : k ∈ l.signers \ C) :
    (∑ j ∈ l.signers \ C, (msgOf g C (m j) j chals A 0 (.number v)).1 : Terms R) k =
      ranked (b (position v 0).attempt) l.signers k * (R.enc (V.coins l.coin) - R.enc κ) + keyAt g .wrap v 0 k := by
  subst hv
  have e (j) : ((msgOf g C (m j) j chals A 0 (.number v)).1 : Terms R) k = R.ptsK.weight R.slotK v.list.signers j *
      ((m j).attempt (Wire.position v 0).attempt).blindOf v.list.signers k * ((m j).coin v.list.coin - R.enc κ) +
      (Pi.single j (keyAt g .wrap v 0 j) : Terms R) k +
      ∑ i ∈ (v.list.signers \ C).erase j, signed j i ((g (.pads (.number v)) : Sym2 p.Party → Terms R) s(j, i) k) := by
    simp only [msgOf, bodiesOf, add_zero, Label.gather, if_pos (mem_sdiff.1 hk).1, Mine.term, Calm.keysOf, ht, Option.map_some, Option.getD_some, Pi.add_apply,
      Finset.sum_apply, signed_apply]
  have z : ∑ j ∈ v.list.signers \ C, R.ptsK.weight R.slotK v.list.signers j *
      ((m j).attempt (Wire.position v 0).attempt).blindOf v.list.signers k * ((m j).coin v.list.coin - R.enc κ) = _ :=
    h.blinded (h.item rfl (List.length_pos_iff.2 h.len.1)).1 k ((h.fills _).sub_const (R.enc κ)) fun j c => by rw [h.shared.coin _ h.coin j c]
  rw [Finset.sum_apply, sum_congr rfl fun j _ => e j, sum_add_distrib, sum_add_distrib,
    Proof.Pad.sum_signed _ fun s => (g (.pads (.number v)) : Sym2 p.Party → Terms R) s k, add_zero, sum_single hk, z]
/-- The number that the points of the signers in O give. -/
def readBy (m : p.Party → Mine R) (chals : List Chal) (v : View p) (O : Finset p.Party) (i : Fin 16) : Long :=
  (R.long.tr (R.long.extend O (fun k => (m k).numbers chals v i) (R.long.slots.a R.base))).val
theorem read_true (chals : List Chal) {v : View p} (hv : v.list = l) {O : Finset p.Party} (hO : O ⊆ l.signers \ C) (card : #O = p.f + 1) {i : Fin 16}
    (hi : i.val < l.positions.length) : readBy m chals v O i = trueNumber key V chals v i := by
  obtain ⟨y, a, c⟩ := h.shared.masked _ (h.item hv hi).1 _ (h.item hv hi).2 (chals.getD i 0)
  subst hv
  have e : R.long.extend O (fun k => (m k).numbers chals v i) (R.long.slots.a R.base) =
      ∑ k ∈ O, R.long.pts.weight (R.long.slots.a R.base) O k * R.long.fill {R.base} C' (fun _ => y) 0 k :=
    sum_congr rfl fun k hk => congrArg _ (by rw [← c k (mem_sdiff.1 (hO hk)).2]; exact if_pos hi)
  rw [readBy, e, (Sums.fill_one_shares R.base y 0).interpolate (Set.subset_univ _) (by rw [card, h.card]; omega), a]; rfl

/-- **With no wrap, a false coin shows the number.** The points under the wraps of any f + 1 honest signers give T'(c) + ρ, whatever coin was reported to them. So two
classes with two coins show T'(c) - T'(c') on one nonce. Under the true rule the sum toward the key of a wrap is this key on a false coin only if the blind is
zero, so the blind is needed too. The two sets may overlap here, and at 67 of 100 they must, while honest code answers one coin for a list. The move with
the points of corrupt signers, which needs no overlap, is not stated. -/
theorem wrap_needed {v v' : View p} (hv : v.list = l) (hv' : v'.list = l) (chals chals' : List Chal) {O O' : Finset p.Party} (hO : O ⊆ l.signers \ C)
    (hO' : O' ⊆ l.signers \ C) (card : #O = p.f + 1 ∧ #O' = p.f + 1) {κ : p.Toss} (ht : v.toss = some κ) (false : κ ≠ V.coins l.coin) :
    let x := V.nonces (position v 0).attempt
    (∀ j, (((msgOf g C (m j) j chals A 0 (.number v)).2 : Numbers R × Terms R) - g (.hash (.wrap v j (keyAt g .wrap v 0 j)))).1 = (m j).numbers chals v) ∧
    readBy m chals v O 0 - readBy m chals' v' O' 0 = statistic key.2 x (chals.getD 0 0) - statistic key.2 x (chals'.getD 0 0) ∧
    ∀ k ∈ l.signers \ C, (∑ j ∈ l.signers \ C, (msgOf g C (m j) j chals A 0 (.number v)).1 : Terms R) k = keyAt g .wrap v 0 k ↔
      ranked (b (position v 0).attempt) l.signers k = 0 := by
  have pos : (0 : Fin 16).val < l.positions.length := List.length_pos_iff.2 h.len.1
  refine ⟨fun j => by rw [number_shut], ?_, fun k hk => ?_⟩
  · rw [read_true h chals hv hO card.1 pos, read_true h chals' hv' hO' card.2 pos]
    simp only [trueNumber, position, hv, hv', Fin.val_zero]; ring
  · rw [wrap_sum h A chals hv ht hk, add_eq_right, mul_eq_zero, sub_eq_zero, R.enc.apply_eq_iff_eq, or_iff_left false.symm]

/-- The response of position i opens, from the messages with the streams s taken off. -/
def Opens (g : Tables R) (C : Finset p.Party) (key : Key) (V : Vault p) (m : p.Party → Mine R) (A : Mat) (chals : List Chal) (v : View p) (i : Fin 16)
    (s : p.Party → (Terms R × Terms R) × Vec 5 Fq) : Prop := let S := v.list.signers
  let u (j : p.Party) : (Fin 16 → Terms R × Terms R) × (Fin 16 → Vec 5 Fq) := msgOf g C (m j) j chals A 0 (.release v)
  ∑ j ∈ S \ C, weighted (R := R) S j ((u j).2 i - (s j).2 - lockAt g v i j (∑ t ∈ S \ C, (((u t).1 i).1 j - (s t).1.1 j))) =
    V.masks (position v i).attempt + modq (scale (chals.getD i 0) key.2.1)
theorem opens (chals : List Chal) {v : View p} (hv : v.list = l) {i : Fin 16} (hi : i.val < l.positions.length) (rel : Released v i) (one : bitOf V R v i = 1) :
    Opens g C key V m A chals v i (cover' g v i) := by
  have e := h.release_shut (g := g) A chals hv hi rel (keyAt g .lock v i)
  simp only [sub_self] at e
  rw [sum_eq_zero (s := l.signers \ C) (f := fun j => weighted (R := R) l.signers j 0) fun j _ => by funext t; simp [weighted], add_zero] at e
  subst hv
  refine Eq.trans (sum_congr rfl fun j hj => ?_) e
  have := (h.release_sum (g := g) A chals rfl hi rel hj).1
  rw [one, sub_self, mul_zero, zero_add] at this
  exact congrArg (fun k => weighted (R := R) _ j (_ - lockAt g v i j k)) this

/-- **With no stream over the bodies, a position after a pass opens.** In a chain, each position of a request whose bit is 1 shows its response once the streams
are off, whatever the earlier verdicts are. Under the true rule the stream of position 1 reads the key next of position 0, and after a pass there the sum toward
this key is the key only if the blind is zero. -/
theorem stream_needed (chals : List Chal) {v : View p} (hv : v.list = l) (ch : p.chain) (two : 2 ≤ l.positions.length) (counts : v.counts = [2])
    (first : bitOf V R v 0 = 1) (second : bitOf V R v 1 = 1) : Opens g C key V m A chals v 1 (cover' g v 1) ∧
    (∀ j, cover' g v 1 j = g (.hash (.body v 1 j (keyAt g .wrap (numbered v) 0 j, [keyAt g .next v 0 j])))) ∧ ∀ k ∈ l.signers \ C,
      ∑ j ∈ l.signers \ C, ((((msgOf g C (m j) j chals A 0 (.release v)).1 : Fin 16 → Terms R × Terms R) 0).2 k - (cover' g v 0 j).1.2 k) = keyAt g .next v 0 k ↔
        ranked (b (position v 0).attempt) l.signers k = 0 := by
  have rel (i : ℕ) (hi : i < 2) : Released v i := by simp [Wire.Released, View.sent, counts, hi]
  have home0 : home v 0 = v := by
    have : #{k ∈ range v.counts.length | (v.counts.take (k + 1)).sum ≤ 0} = 0 := by simp [counts]
    rw [home, this, show v.counts.take (0 + 1) = v.counts by simp [counts]]
  refine ⟨opens h A chals hv (show 1 < _ by omega) (rel 1 (by norm_num)) second, fun j => ?_, fun k hk => ?_⟩
  · simp only [cover', ch, if_true, bodyAt, Fin.val_one, List.range_one, List.map_singleton]; rw [home0]
  · have := (h.release_sum (g := g) A chals hv (i := 0) (by simp; omega) (rel 0 (by norm_num)) hk).2 ch
    simp only [Fin.val_zero] at this
    rw [this, first, mul_one, add_eq_right]

/-! ## The test of a keeper -/
/-- The test with no sum of MACs. -/
def Bare (π : Proof R) (v : View p) (k : p.Party) (y : Numbers R) : Prop := π.senders ⊆ v.list.signers.erase k ∧ #π.senders = p.f ∧
  ∀ i : Fin 16, i.val < v.list.positions.length → ((R.long.tr (π.at k y (R.long.slots.a R.base) i)).val : Long) = v.numbers.getD i 0
omit h in
theorem bent (hR : R.Ok) (v : View p) {k s : p.Party} {U : Finset p.Party} (hU : U ⊆ v.list.signers.erase k) (card : #U = p.f) (hs : s ∈ U) (y : Numbers R) :
    ∃ points, Bare ⟨U, points, 0⟩ v k y := by
  have ne : s ≠ k := ne_of_mem_erase (hU hs)
  have kU : k ∉ U := fun e => ne_of_mem_erase (hU e) rfl
  let a := R.long.slots.a R.base
  obtain ⟨w, hw⟩ := (Points.isUnit_weight (R.long.slots.slot R.base) (insert k U) s).exists_right_inv
  let d (i : Fin 16) : R.long.A := (v.numbers.getD i 0).val
  refine ⟨Pi.single s fun i => w * (d i • R.long.lane R.first - R.long.pts.weight a (insert k U) k * y i), hU, card, fun i _ => ?_⟩
  have e : Proof.at ⟨U, Pi.single s fun i => w * (d i • R.long.lane R.first - R.long.pts.weight a (insert k U) k * y i), 0⟩ k y a i = d i • R.long.lane R.first := by
    simp only [Proof.at, Ring.extend]
    rw [sum_insert kU, update_self, sum_eq_single_of_mem s hs fun t ht nt => by
      rw [update_of_ne (ne_of_mem_erase (hU ht)), Pi.single_eq_of_ne nt, Pi.zero_apply, mul_zero], update_of_ne ne, Pi.single_eq_same, ← mul_assoc, hw]
    ring
  rw [e, map_smul, ← mul_one (R.long.lane R.first), Sums.tr_lane, Sums.out_one, Pi.one_apply, smul_eq_mul, mul_one, ZMod.val_natCast, hR.sizes.2,
    Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val]
omit h in
theorem some_pass (κ : Kit) : ∃ D : Long, κ.Passes (index D) := by
  obtain ⟨D, e⟩ := False.exists_index κ.cell
  exact ⟨D, by simp only [Kit.Passes]; omega⟩

/-- **With no MACs in the test of a keeper, false points pass and a refused response opens.** Let f ≥ 1, with one attempt a list. For each report of a number, each
keeper has a list of points of f other signers that passes the rest of its test. For each kit some number has the bit 1, and on a release at such a number the
response opens, whatever the true verdict is. Under the true rule a list that passes at a false number is false at some honest signer, so its sum needs a MAC on
points that this signer did not send. -/
theorem macs_needed (hf : 1 ≤ p.f) (ch : p.chain = false) (chals : List Chal) {k : p.Party} (hk : k ∈ l.signers \ C) :
    (∀ v : View p, v.list = l → ∃ π : Proof R, Bare π v k ((m k).numbers chals v)) ∧
    (∃ D : Long, ∀ v : View p, v.list = l → v.numbers = [D] → v.counts = [1] → Opens g C key V m A chals v 0 0) ∧
    ∀ (v : View p) (π : Proof R), v.list = l → Bare π v k ((m k).numbers chals v) → v.numbers.getD 0 0 ≠ trueNumber key V chals v 0 →
      ∃ j ∈ (l.signers \ C).erase k, π.at k ((m k).numbers chals v) (R.long.pts.x j) ≠ (m j).numbers chals v := by
  have pos : (0 : Fin 16).val < l.positions.length := List.length_pos_iff.2 h.len.1
  have two := h.two
  refine ⟨fun v hv => ?_, ?_, fun v π hv hb ne => ?_⟩
  · obtain ⟨U, hU, card⟩ := exists_subset_card_eq (s := v.list.signers.erase k) (n := p.f) (by rw [hv, card_erase_of_mem (mem_sdiff.1 hk).1]; omega)
    obtain ⟨s, hs⟩ := card_pos.1 (show 0 < #U by omega)
    exact let ⟨y, hy⟩ := bent h.rings v hU card hs _; ⟨_, hy⟩
  · obtain ⟨D, hD⟩ := some_pass (V.kits (l.positions.getD 0 ⟨0, 0, 0⟩).kit)
    refine ⟨D, fun v hv hn hc => ?_⟩
    have := opens (g := g) h A chals hv pos (by simp [Wire.Released, View.sent, hc]) (by simp only [bitOf, position, hv, hn]; exact if_pos hD)
    rwa [show cover' g v 0 = 0 from funext fun j => by simp [cover', ch]] at this
  · by_contra all
    push Not at all
    obtain ⟨y, a, c⟩ := h.shared.masked _ (h.item hv pos).1 _ (h.item hv pos).2 (chals.getD 0 0)
    subst hv
    let Y (j : p.Party) : Numbers R := if j ∈ C then 0 else (m j).numbers chals v
    have Yk : Y k = (m k).numbers chals v := if_neg (mem_sdiff.1 hk).2
    have e := Sums.at_base (π := π) (y := Y) (i := 0) (v := y) h.card (h.card ▸ card_le_card h.sub) two hk hb.1 hb.2.1
      (fun j hj => by rw [Yk, all j hj]; exact (if_neg (mem_sdiff.1 (mem_of_mem_erase hj)).2).symm) (by
        convert Sums.fill_one_shares (B := C') R.base y 0 using 2 with j
        by_cases hj : j ∈ C
        · simp only [Y, if_pos hj]; rw [Sums.fill_mem _ _ (h.sub hj)]; rfl
        · simp only [Y, if_neg hj]; rw [← c j hj]; exact if_pos pos)
    exact ne ((hb.2.2 0 pos).symm.trans (by rw [← Yk, e, a]; rfl))
omit h in
/-- **A keeper with no other signer tests no MAC.** At T = 1 the test reads no oracle, and passes on a right guess of the number, also on a false coin whose wrap
stays shut. So the messages need T ≥ 2. -/
theorem alone_passes (hf : p.f = 0) {v : View p} {k : p.Party} (hS : v.list.signers = {k}) (y : Numbers R) :
    holdsOf g C ⟨∅, 0, 0⟩ v k y ↔ ∀ i : Fin 16, i.val < v.list.positions.length → ((R.long.tr (y i)).val : Long) = v.numbers.getD i 0 := by
  have e (z) : Proof.at (R := R) ⟨∅, 0, 0⟩ k y z = y := funext fun i => by simp [Proof.at, Ring.extend, Points.weight]
  have z (t : p.Party) : t ∉ (v.list.signers \ C).erase k := fun ht => ne_of_mem_erase ht (by simpa [hS] using (mem_sdiff.1 (mem_of_mem_erase ht)).1)
  simp [holdsOf, e, z, hf]

end LargeTables.Witness.Controls.OnWire
