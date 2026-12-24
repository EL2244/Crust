import LargeTables.Proof.Wire.Honest.Tools

/-! # Honest runs on messages: what the sums of the messages show -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open MoulinTables (Name Item Sums Plus)
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : Tables R} {C C' : Finset p.Party} {key : Key}

theorem det_look (z : Table R) : Det (oracles H g) (look z : With R Bytes (fun _ => Out) _) (g z) := rfl
theorem det_macs (v : View p) (j : p.Party) (y : Numbers R) : Det (oracles H g) (macs C v j y : With R Bytes (fun _ => Out) _) (macsOf g C v j y) :=
  .each fun _ => .ite _ (det_look _) (.pure _)
theorem det_keyed (j : p.Party) (l : Label p) : Det (oracles H g) (keyed j l : With R Bytes (fun _ => Out) _) (keysOf g j l) := by
  cases l with
  | commit | list => exact .pure _
  | number v => exact (det_look _).map _
  | release v => exact .each fun i => (det_look _).bind ((det_look _).bind (.pure _))
theorem det_shut (m : Mine R) (j : p.Party) (chals : List Chal) (l : Label p) :
    Det (oracles H g) (m.shut C j chals l : With R Bytes (fun _ => Out) _) (shutOf g C m j chals l) := by
  cases l with
  | commit | list => exact .pure _
  | number v => exact (det_macs ..).bind ((det_look _).bind ((det_look _).bind (.pure _)))
  | release v => exact .each fun i => .ite _ ((det_look _).bind ((det_look _).bind (.pure _))) (.pure _)
theorem det_chain (v : View p) (i : ℕ) (j : p.Party) : Det (oracles H g) (chain v i j : With R Bytes (fun _ => Out) _)
    (keyAt g .wrap (numbered v) 0 j, (List.range i).map fun n => keyAt g .next (home v n) n j) :=
  (det_look _).bind ((Det.mapM (a := fun n => keyAt g .next (home v n) n j) (fun n => det_look (.key .next (home v n) n j)) _).bind rfl)
theorem det_bodies (j : p.Party) (l : Label p) : Det (oracles H g) (bodies j l : With R Bytes (fun _ => Out) _) (bodiesOf g j l) := by
  cases l with
  | commit | list | number => exact .pure _
  | release v =>
    exact (Det.each (a := fun i : Fin 16 => if p.chain ∧ Released v i then bodyAt g v i j else 0) fun i =>
      .ite _ ((det_chain v i j).bind (det_look _)) (.pure _)).map _
theorem send_fixed (m : Mine R) (j : p.Party) (chals : List Chal) (A : Mat) (y : Pair) (l : Label p) :
    fixed (oracles H g) (m.send C j chals A y l : With R Bytes (fun _ => Out) _) = PMF.pure ⟨l, msgOf g C m j chals A y l⟩ :=
  (det_look _).bind ((det_keyed j l).bind ((det_shut m j chals l).bind ((det_bodies j l).bind (.pure _))))
/-- The test of a keeper as a function of the tables. -/
def holdsOf (g : Tables R) (C : Finset p.Party) (π : Proof R) (v : View p) (j : p.Party) (y : Numbers R) : Prop := let S := v.list.signers
  π.senders ⊆ S.erase j ∧ #π.senders = p.f ∧
    π.sum = ∑ l, (if l ∈ (S \ C).erase j then g (.mac (numbered v) l j (π.at j y (R.long.pts.x l))) else 0 : R.K) ∧
    ∀ i : Fin 16, i.val < v.list.positions.length → ((R.long.tr (π.at j y (R.long.slots.a R.base) i)).val : Long) = v.numbers.getD i 0
theorem holds_fixed (π : Proof R) (v : View p) (j : p.Party) (y : Numbers R) :
    fixed (oracles H g) (π.holds C v j y : With R Bytes (fun _ => Out) _) = PMF.pure (holdsOf g C π v j y) :=
  Det.bind (Det.each (a := fun l => if l ∈ (v.list.signers \ C).erase j then g (.mac (numbered v) l j (π.at j y (R.long.pts.x l))) else (0 : R.K))
    fun l => .ite _ (det_look (.mac (numbered v) l j (π.at j y (R.long.pts.x l)))) (.pure _)) rfl

theorem signed_apply {ι A : Type} [AddCommGroup A] (j i : p.Party) (x : ι → A) (k : ι) : signed j i x k = signed j i (x k) := by
  unfold signed; split_ifs <;> rfl
theorem signed_fst {A B : Type} [AddCommGroup A] [AddCommGroup B] (j i : p.Party) (x : A × B) : (signed j i x).1 = signed j i x.1 := by
  unfold signed; split_ifs <;> rfl
theorem signed_snd {A B : Type} [AddCommGroup A] [AddCommGroup B] (j i : p.Party) (x : A × B) : (signed j i x).2 = signed j i x.2 := by
  unfold signed; split_ifs <;> rfl
theorem sum_single {S : Finset p.Party} {k : p.Party} (hk : k ∈ S) (x : p.Party → R.K) : ∑ j ∈ S, (Pi.single j (x j) : Terms R) k = x k := by
  rw [sum_eq_single_of_mem k hk fun j _ ne => Pi.single_eq_of_ne ne.symm _, Pi.single_eq_same]

variable (C C' key) in
/-- The rings, the sets, the points, and a list on the stock. -/
structure Fits (n : ℕ) (V : Vault p) (b : Name → Fin p.T → R.K) (m : p.Party → Mine R) (l : Listing p) : Prop where
  (rings : R.Ok) (sub : C ⊆ C') (card : #C' = p.f) (shared : Shared C C' key n V b m) (signers : #l.signers = p.T)
  (coin : l.coin < 2) (len : l.positions ≠ [] ∧ l.positions.length ≤ 16) (items : ∀ x ∈ l.positions, x.attempt < n ∧ x.kit < 2 * n)
variable {n : ℕ} {V : Vault p} {b : Name → Fin p.T → R.K} {m : p.Party → Mine R} {l : Listing p} (h : Fits C C' key n V b m l) (A : Mat) (chals : List Chal)
include h
theorem Fits.two : 2 * p.f < #l.signers := h.signers ▸ h.rings.majority
theorem Fits.fills (x : R.K) : R.ptsK.Shares R.slotK Set.univ p.f (R.ptsK.fill R.slotK C' x 0) x := h.card ▸ Points.shares_fill h.rings.slotK _ C' x 0
theorem Fits.off (x : R.K) {j : p.Party} (hj : j ∈ C) : R.ptsK.fill R.slotK C' x 0 j = 0 := Points.fill_mem h.rings.slotK x 0 (h.sub hj)
theorem Fits.item {v : View p} (hv : v.list = l) {i : ℕ} (hi : i < l.positions.length) : (position v i).attempt < n ∧ (position v i).kit < 2 * n := by
  subst hv; rw [Wire.position, List.getD_eq_getElem _ _ hi]; exact h.items _ (List.getElem_mem hi)
/-- A blind times a wire of degree f. -/
theorem Fits.blinded {a : Name} (ha : a < n) (k : p.Party) {y : p.Party → R.K} {x : R.K} (hy : R.ptsK.Shares R.slotK Set.univ p.f y x) {y' : p.Party → R.K}
    (e : ∀ j ∉ C, y' j = y j) : ∑ j ∈ l.signers \ C, R.ptsK.weight R.slotK l.signers j * ((m j).attempt a).blindOf l.signers k * y' j =
      ranked (b a) l.signers k * x := by
  have s := (Points.Shares.sum (univ.filter fun i : Fin p.T => i.val = #{l' ∈ l.signers | l' < k}) fun i _ => h.fills (b a i)).mul_two hy
  rw [ranked, ← sum_off (C := C) s h.two fun j hj => by simp [h.off _ hj]]
  refine sum_congr rfl fun j hj => ?_
  have c := (mem_sdiff.1 hj).2
  rw [e j c, mul_assoc, AttemptPoints.blindOf, sum_congr rfl fun i _ => h.shared.blind a ha j c i]
theorem Fits.list_sum : ∑ j ∈ l.signers \ C, (msgOf g C (m j) j [] A 0 (.list l)).1 = R.enc (V.coins l.coin) := by
  have e (j) (hj : j ∈ l.signers \ C) : (msgOf g C (m j) j [] A 0 (.list l)).1 = R.ptsK.weight R.slotK l.signers j * R.ptsK.fill R.slotK C' (R.enc (V.coins l.coin)) 0 j +
      ∑ i ∈ (l.signers \ C).erase j, signed j i ((g (.pads (.list l)) : Sym2 p.Party → R.K) s(j, i)) := by
    rw [← h.shared.coin _ h.coin j (mem_sdiff.1 hj).2]
    exact (add_zero _).trans (congrArg (· + _) (add_zero _))
  rw [sum_congr rfl e, sum_add_distrib, Proof.Pad.sum_signed, add_zero, sum_off (h.fills _) (by have := h.two; omega) fun j hj => h.off _ hj]
theorem Fits.number_sum {v : View p} (hv : v.list = l) (ht : v.toss = some (V.coins l.coin)) {k : p.Party} (hk : k ∈ l.signers \ C) :
    (∑ j ∈ l.signers \ C, (msgOf g C (m j) j chals A 0 (.number v)).1 : Terms R) k = keyAt g .wrap v 0 k := by
  subst hv
  have e (j) : ((msgOf g C (m j) j chals A 0 (.number v)).1 : Terms R) k = R.ptsK.weight R.slotK v.list.signers j *
      ((m j).attempt (Wire.position v 0).attempt).blindOf v.list.signers k * ((m j).coin v.list.coin - R.enc (V.coins v.list.coin)) +
      (Pi.single j (keyAt g .wrap v 0 j) : Terms R) k +
      ∑ i ∈ (v.list.signers \ C).erase j, signed j i ((g (.pads (.number v)) : Sym2 p.Party → Terms R) s(j, i) k) := by
    simp only [msgOf, bodiesOf, add_zero, Label.gather, if_pos (mem_sdiff.1 hk).1, Mine.term, keysOf, ht, Option.map_some, Option.getD_some, Pi.add_apply,
      Finset.sum_apply, signed_apply]
  rw [Finset.sum_apply, sum_congr rfl fun j _ => e j, sum_add_distrib, sum_add_distrib,
    Proof.Pad.sum_signed _ fun s => (g (.pads (.number v)) : Sym2 p.Party → Terms R) s k, add_zero, sum_single hk,
    h.blinded (h.item rfl (List.length_pos_iff.2 h.len.1)).1 k ((h.fills _).sub_const (R.enc (V.coins v.list.coin)))
      fun j c => by rw [h.shared.coin _ h.coin j c], sub_self, mul_zero, zero_add]
omit h in
theorem number_shut (v : View p) (j : p.Party) : ((msgOf g C (m j) j chals A 0 (.number v)).2 : Numbers R × Terms R) - g (.hash (.wrap v j (keyAt g .wrap v 0 j))) =
    ((m j).numbers chals v, macsOf g C v j ((m j).numbers chals v)) :=
  (congrArg (· - _) (add_zero _)).trans (add_sub_cancel_right _ _)
variable (g C m) in
/-- What lies under the wraps. -/
def wrapped (chals : List Chal) (v : View p) (j : p.Party) : Numbers R × Terms R :=
  if j ∈ v.list.signers \ C then ((m j).numbers chals v, macsOf g C v j ((m j).numbers chals v)) else 0
variable (key V) in
/-- The true number of a position. -/
def trueNumber (chals : List Chal) (v : View p) (i : ℕ) : Long :=
  statistic key.2 (V.nonces (position v i).attempt) (chals.getD i 0) + (V.kits (position v i).kit).mask
theorem Fits.keeperCount : #(keepers l.signers) = p.f + 1 := card_keepers (by have := h.two; omega)
theorem Fits.under {v : View p} (hv : v.list = l) {i : Fin 16} (hi : i.val < l.positions.length) : ∃ y, ((R.long.tr y).val : Long) = trueNumber key V chals v i ∧
    ∀ k ∈ l.signers, (wrapped g C m chals v k).1 i = R.long.fill {R.base} C' (fun _ => y) 0 k := by
  obtain ⟨y, a, c⟩ := h.shared.masked _ (h.item hv hi).1 _ (h.item hv hi).2 (chals.getD i 0)
  subst hv
  refine ⟨y, a, fun k hk => ?_⟩
  by_cases e : k ∈ C
  · rw [wrapped, if_neg fun x => (mem_sdiff.1 x).2 e, Sums.fill_mem _ _ (h.sub e)]; rfl
  · rw [wrapped, if_pos (mem_sdiff.2 ⟨hk, e⟩), ← c k e]; exact if_pos hi
theorem Fits.extends {v : View p} (hv : v.list = l) {i : Fin 16} {y : R.long.P}
    (c : ∀ k ∈ l.signers, (wrapped g C m chals v k).1 i = R.long.fill {R.base} C' (fun _ => y) 0 k) (z : R.long.P) :
    R.long.extend (keepers l.signers) (fun k => (wrapped g C m chals v k).1 i) z =
      ∑ k ∈ keepers l.signers, R.long.pts.weight z (keepers l.signers) k * R.long.fill {R.base} C' (fun _ => y) 0 k :=
  sum_congr rfl fun k hk => congrArg _ (c k (filter_subset _ _ hk))
theorem Fits.read_number {v : View p} (hv : v.list = l) {i : Fin 16} (hi : i.val < l.positions.length) :
    ((R.long.tr (R.long.extend (keepers l.signers) (fun k => (wrapped g C m chals v k).1 i) (R.long.slots.a R.base))).val : Long) =
      trueNumber key V chals v i := by
  obtain ⟨y, a, c⟩ := h.under (g := g) chals hv hi
  rw [h.extends chals hv c, (Sums.fill_one_shares R.base y 0).interpolate (Set.subset_univ _) (by rw [h.keeperCount, h.card]; omega), a]
theorem Fits.computed {v : View p} (hv : v.list = l) {k : p.Party} (hk : k ∈ l.signers) (i : Fin 16) :
    R.long.extend (keepers l.signers) (fun k => (wrapped g C m chals v k).1 i) (R.long.pts.x k) = (wrapped g C m chals v k).1 i := by
  by_cases hi : i.val < l.positions.length
  · obtain ⟨y, -, c⟩ := h.under (g := g) chals hv hi
    rw [h.extends chals hv c, (Sums.fill_one_shares R.base y 0).interpolate_point (Set.subset_univ _) (by rw [h.keeperCount, h.card]; omega) trivial, c k hk]
  · have z (k) : (wrapped g C m chals v k).1 i = 0 := by
      rw [wrapped]; split_ifs
      exacts [if_neg (hv ▸ hi), rfl]
    simp [z, Ring.extend]
theorem Fits.holds {v : View p} (hv : v.list = l) (hn : ∀ i < l.positions.length, v.numbers.getD i 0 = trueNumber key V chals v i) {j : p.Party}
    (hj : j ∈ keepers l.signers) (hc : j ∉ C) :
    holdsOf g C ⟨(keepers l.signers).erase j, fun k => (wrapped g C m chals (numbered v) k).1, ∑ k ∈ Cᶜ.erase j, (wrapped g C m chals (numbered v) k).2 j⟩ v j
      ((m j).numbers chals v) := by
  subst hv
  have hS : j ∈ v.list.signers := filter_subset _ _ hj
  have own : (wrapped g C m chals (numbered v) j).1 = (m j).numbers chals v := congrArg Prod.fst (if_pos (mem_sdiff.2 ⟨hS, hc⟩))
  have ev (s z) : Proof.at (R := R) ⟨(keepers v.list.signers).erase j, fun k => (wrapped g C m chals (numbered v) k).1, s⟩ j ((m j).numbers chals v) z =
      fun i => R.long.extend (keepers v.list.signers) (fun k => (wrapped g C m chals (numbered v) k).1 i) z := by
    funext i
    rw [Proof.at, insert_erase hj, ← own, update_eq_self]
  refine ⟨erase_subset_erase _ (filter_subset _ _), by rw [card_erase_of_mem hj, h.keeperCount]; rfl, ?_, fun i hi => ?_⟩
  · dsimp only
    rw [sum_ite_mem, univ_inter, ← sum_subset (erase_subset_erase j (show v.list.signers \ C ⊆ Cᶜ from fun k hk => mem_compl.2 (mem_sdiff.1 hk).2)) fun k a c => by
      exact congrFun (congrArg Prod.snd (if_neg fun x => c (mem_erase.2 ⟨(mem_erase.1 a).1, x⟩))) j]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨ne, hk⟩ := mem_erase.1 hk
    rw [ev, funext (h.computed (v := numbered v) chals rfl (mem_sdiff.1 hk).1), wrapped, if_pos (show k ∈ (numbered v).list.signers \ C from hk)]
    exact if_pos (mem_erase.2 ⟨ne.symm, mem_sdiff.2 ⟨hj, hc⟩⟩)
  · rw [ev, hn i hi]; exact h.read_number (v := numbered v) chals rfl hi
variable (g) in
/-- The stream over a body, or zero. -/
def cover' (v : View p) (i : Fin 16) (j : p.Party) : (Terms R × Terms R) × Vec 5 Fq := if p.chain then bodyAt g v i j else 0
variable (V) in
/-- The verdict bit at the reported number. -/
def bitOf (R : Rings p) (v : View p) (i : ℕ) : R.K := if (V.kits (position v i).kit).Passes (index (v.numbers.getD i 0)) then 1 else 0
theorem Fits.release_sum {v : View p} (hv : v.list = l) {i : Fin 16} (hi : i.val < l.positions.length) (rel : Released v i) {k : p.Party} (hk : k ∈ l.signers \ C) :
    let u (j : p.Party) : Fin 16 → Terms R × Terms R := (msgOf g C (m j) j chals A 0 (.release v)).1
    let w := ranked (b (position v i).attempt) l.signers k
    ∑ j ∈ l.signers \ C, ((u j i).1 k - (cover' g v i j).1.1 k) = w * (1 - bitOf V R v i) + keyAt g .lock v i k ∧
      (p.chain → ∑ j ∈ l.signers \ C, ((u j i).2 k - (cover' g v i j).1.2 k) = w * bitOf V R v i + keyAt g .next v i k) := by
  subst hv
  intro u w
  have hS := (mem_sdiff.1 hk).1
  let β (j : p.Party) := ((m j).kit (position v i).kit).bit (cellOf v i)
  let t (j : p.Party) := R.ptsK.weight R.slotK v.list.signers j * ((m j).attempt (position v i).attempt).blindOf v.list.signers k
  let π : Sym2 p.Party → Fin 16 → Terms R × Terms R := g (.pads (.release v))
  have bit (j) (c : j ∉ C) : β j = R.ptsK.fill R.slotK C' (bitOf V R v i) 0 j := by
    rw [show β j = _ from h.shared.bit _ (h.item rfl hi).2 j c _, bitOf, cellOf]; simp only [passes_cell]
  have b : (fun j => if p.chain ∧ Released v i then bodyAt g v i j else 0) = cover' g v i := funext fun j => by simp only [cover', rel, and_true]
  refine ⟨?_, fun ch => ?_⟩
  · have e (j) : (u j i).1 k - (cover' g v i j).1.1 k = t j * (1 - β j) + (Pi.single j (keyAt g .lock v i j) : Terms R) k +
        ∑ x ∈ (v.list.signers \ C).erase j, signed j x ((π s(j, x) i).1 k) := by
      rw [sub_eq_iff_eq_add, ← b]
      simp only [u, msgOf, bodiesOf, Label.gather, Prod.fst_add, Pi.add_apply, if_pos (And.intro rel hS), Mine.term, keysOf, Finset.sum_apply, Prod.fst_sum,
        signed_apply, signed_fst]
      rfl
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_add_distrib, Proof.Pad.sum_signed _ fun s => (π s i).1 k, add_zero, sum_single hk,
      h.blinded (h.item rfl hi).1 k ((Points.Shares.const _ _ _ _ 1).sub (h.fills _)) fun j c => by rw [bit j c]]
  · have e (j) : (u j i).2 k - (cover' g v i j).1.2 k = t j * β j + (Pi.single j (keyAt g .next v i j) : Terms R) k +
        ∑ x ∈ (v.list.signers \ C).erase j, signed j x ((π s(j, x) i).2 k) := by
      rw [sub_eq_iff_eq_add, ← b]
      simp only [u, msgOf, bodiesOf, Label.gather, Prod.fst_add, Prod.snd_add, Pi.add_apply, if_pos (And.intro rel (And.intro hS ch)), Mine.term, keysOf,
        Finset.sum_apply, Prod.snd_sum, signed_apply, signed_snd]
      rfl
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_add_distrib, Proof.Pad.sum_signed _ fun s => (π s i).2 k, add_zero, sum_single hk,
      h.blinded (h.item rfl hi).1 k (h.fills _) bit]
omit h in
theorem weighted_add (O : Finset p.Party) (j : p.Party) (x y : Vec 5 Fq) : weighted (R := R) O j (x + y) = weighted (R := R) O j x + weighted (R := R) O j y := by
  funext i; simp only [weighted, Pi.add_apply, mul_add, sum_add_distrib]
theorem Fits.values (z : Vec 5 Fq) : ∑ j ∈ l.signers \ C, weighted (R := R) l.signers j (bundled (R := R) C' z 0 j) = z := by
  conv_rhs => rw [← Sums.sum_weighted h.rings h.card (O := l.signers) (h.signers ▸ h.rings.above p.T (by simp)) z 0]
  refine sum_subset sdiff_subset fun j hj c => ?_
  rw [Sums.weighted_mem _ _ _ (h.sub (by_contra fun x => c (mem_sdiff.2 ⟨hj, x⟩)))]
  funext i; simp [weighted]
theorem Fits.release_shut {v : View p} (hv : v.list = l) {i : Fin 16} (hi : i.val < l.positions.length) (rel : Released v i) (k : p.Party → R.K) :
    ∑ j ∈ l.signers \ C, weighted (R := R) l.signers j
        (((msgOf g C (m j) j chals A 0 (.release v)).2 : Fin 16 → Vec 5 Fq) i - (cover' g v i j).2 - lockAt g v i j (k j)) =
      V.masks (position v i).attempt + modq (scale (chals.getD i 0) key.2.1) +
        ∑ j ∈ l.signers \ C, weighted (R := R) l.signers j (lockAt g v i j (keyAt g .lock v i j) - lockAt g v i j (k j)) := by
  rw [← h.values (V.masks _ + _), ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← weighted_add, ← h.shared.response _ (h.item hv hi).1 _ j (mem_sdiff.1 hj).2]
  refine congrArg _ ?_
  simp only [msgOf, bodiesOf, shutOf, Prod.snd_add, Pi.add_apply, cover', rel, and_true, if_true]
  abel
/-- Locks that open to a large value under the key 1. -/
theorem Fits.wide : ∑ j ∈ l.signers \ C, weighted (R := R) l.signers j (0 - -bundled (R := R) C' (fun _ => 2 ^ 21) 0 j) = fun _ => 2 ^ 21 := by
  simp only [zero_sub, neg_neg]; exact h.values _
theorem Fits.ranked_one {k : p.Party} (hk : k ∈ l.signers) : ranked (1 : Fin p.T → R.K) l.signers k = 1 := by
  have := rank_lt hk
  rw [ranked, sum_eq_single_of_mem ⟨_, h.signers ▸ this⟩ (by simp) fun i hi ne => (ne (Fin.ext (mem_filter.1 hi).2)).elim]; rfl

end LargeTables.Wire.Calm
