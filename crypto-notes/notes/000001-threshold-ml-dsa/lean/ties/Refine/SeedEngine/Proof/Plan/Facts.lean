import Refine.SeedEngine.Statement.Sizes
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Small
/-! # Facts on plain plans, and bounds on their sizes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Common (Bytes)
variable {P : Plan}

theorem cap_eq : cap = 4294967296 := by norm_num [cap]
theorem umax (W : Words64) : Usize.max = 18446744073709551615 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]; norm_num

/-! ## Sets as lists -/
theorem mem_listed {U j : ℕ} : j ∈ listed U ↔ j < 32 ∧ U.testBit j := by simp [listed]
theorem listed_sorted (U : ℕ) : (listed U).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem listed_nodup (U : ℕ) : (listed U).Nodup := List.nodup_range.filter _
theorem listed_toFinset (U : ℕ) : (listed U).toFinset = members U := by ext j; simp [mem_listed, mem_members]
theorem listed_length (U : ℕ) : (listed U).length = (members U).card := by
  rw [← listed_toFinset, List.toFinset_card_of_nodup (listed_nodup U)]
theorem listed_le (U : ℕ) : (listed U).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
theorem members_le (U : ℕ) : (members U).card ≤ 32 := listed_length U ▸ listed_le U
/-- A set without one member. -/
theorem members_without {U V j : ℕ} (hj : j < 32) (h : V = U &&& (2 ^ 32 - 1 - 2 ^ j)) : members V = (members U).erase j := by
  ext i
  simp only [mem_members, Finset.mem_erase, h, Nat.testBit_and]
  have e : 2 ^ 32 - 1 - 2 ^ j = 2 ^ 32 - (2 ^ j + 1) := by omega
  have : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hj
  rw [e, Nat.testBit_two_pow_sub_succ this, Nat.testBit_two_pow]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, @eq_comm _ j i]
  tauto

/-! ## Fields -/
theorem node_eq {w : ℕ} (h : w < P.nodes.val.length) : P.nodes.val[w] = node P w := (getElem!_pos P.nodes.val w h).symm
theorem step_eq {p : ℕ} (h : p < P.steps.val.length) : P.steps.val[p] = step P p := (getElem!_pos P.steps.val p h).symm
theorem shown_eq {p : ℕ} (h : p < P.publics.val.length) : P.publics.val[p] = shown P p := (getElem!_pos P.publics.val p h).symm
theorem line_eq {i : ℕ} (h : i < P.lines.val.length) : P.lines.val[i] = line P i := (getElem!_pos P.lines.val i h).symm
theorem region_eq {r : ℕ} (h : r < P.regions.val.length) : P.regions.val[r] = region P r := (getElem!_pos P.regions.val r h).symm
theorem places_eq {r : ℕ} (h : r - 1 < P.rounds.val.length) : nats (P.rounds.val[r - 1]).val = places P r := by
  rw [places, getElem!_pos P.rounds.val _ h]
theorem sides_eq {t : ℕ} (h : t < P.ties.val.length) : nats (P.ties.val[t]).val = sides P t := by rw [sides, getElem!_pos P.ties.val _ h]

theorem verdictIn_lt {r c : ℕ} (h : verdictIn P r = some c) : c < P.checks.val.length := by
  simpa using (List.mem_filter.1 (List.mem_of_getLast? h)).1

/-- What the sizes of a place need. -/
structure Sized (s : Step) : Prop where
  ring : RingOk s.ring
  pos : 0 < s.count.val
  count : s.count.val < cap
  cut : ∀ k, s.kind = .Cut k → 0 < k.group.val ∧ k.kept.val ≤ k.bits.val ∧ k.bits.val ≤ 13
instance {r : Ring} : Coe (PlainRing r) (RingOk r) := ⟨.inl⟩
/-- The twelve kinds of rings. -/
theorem _root_.Refine.SeedEngine.Batch.RingOk.cases {r : Ring} (h : RingOk r) : r = .Bit ∨ r = .Residue ∨ r = .K ∨ r = .F ∨
    (∃ n, r = .Z n ∧ 1 ≤ n.val ∧ n.val ≤ 41) ∨ (∃ n, r = .L n ∧ 1 ≤ n.val ∧ n.val ≤ 41) ∨ r = .P ∨ r = .Six ∨ r = .Large ∨ r = .Large6 ∨
      r = .Short ∨ r = .P26 := by
  rcases h with (c | c | c | c) | (⟨n, c | c, d⟩ | c | c | c | c) | c | c <;> simp [*]
theorem okZ {n : Usize} (h1 : 1 ≤ n.val) (h2 : n.val ≤ 41) : RingOk (.Z n) := .inr (.inl (.inl ⟨n, .inl rfl, h1, h2⟩))
theorem okL {n : Usize} (h1 : 1 ≤ n.val) (h2 : n.val ≤ 41) : RingOk (.L n) := .inr (.inl (.inl ⟨n, .inr rfl, h1, h2⟩))
theorem okP : RingOk .P := .inr (.inl (.inr (.inl rfl)))
theorem okSix : RingOk .Six := .inr (.inl (.inr (.inr (.inl rfl))))
theorem okLarge : RingOk .Large := .inr (.inl (.inr (.inr (.inr (.inl rfl)))))
theorem okLarge6 : RingOk .Large6 := .inr (.inl (.inr (.inr (.inr (.inr rfl)))))
theorem okS : RingOk .Short := .inr (.inr (.inl rfl))
theorem okP26 : RingOk .P26 := .inr (.inr (.inr rfl))
theorem _root_.Refine.SeedEngine.Batch.WideRing.ok {r : Ring} (h : WideRing r) : RingOk r := .inr (.inl h)
theorem _root_.Refine.SeedEngine.Batch.ShortRing.ok {r : Ring} (h : ShortRing r) : RingOk r := .inr (.inr h)
theorem okBit : RingOk .Bit := .inl (.inl rfl)
theorem okQ : RingOk .Residue := .inl (.inr (.inl rfl))
theorem okK : RingOk .K := .inl (.inr (.inr (.inl rfl)))
theorem okF : RingOk .F := .inl (.inr (.inr (.inr rfl)))
theorem _root_.Refine.SeedEngine.Batch.RingOk.bits {n : Usize} (h : RingOk (.Z n) ∨ RingOk (.L n)) : 1 ≤ n.val ∧ n.val ≤ 41 := by
  rcases h with h | h <;> simpa using h.cases
theorem _root_.Refine.SeedEngine.Batch.CheckRing.ok {r : Ring} (h : CheckRing r) : RingOk r := by
  rcases h with rfl | rfl | ⟨n, rfl, a, b⟩ | rfl | rfl | rfl
  exacts [okK, okF, okL a b, okSix, okP26, okLarge6]
theorem _root_.Refine.SeedEngine.Batch.LaneRing.ok {r : Ring} (h : LaneRing r) : RingOk r := by
  rcases h with rfl | rfl | rfl
  exacts [okBit, okQ, okS]
/-- Only lists of residues hold lane numbers. -/
theorem not_picks {u : Shown} (h : u.ring ≠ .Residue) : ¬ IsPicks u := fun c => h c.2
theorem zRing_val {n : ℕ} (h : n < 2 ^ 32) {k : Usize} : Ring.Z k = zRing n ↔ k.val = n := by
  have : n < 2 ^ UScalarTy.Usize.numBits := h.trans_le (Nat.pow_le_pow_right (by norm_num) (by
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]))
  rw [zRing, Ring.Z.injEq, UScalar.eq_equiv]
  show _ = (BitVec.ofNat _ n).toNat ↔ _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
theorem zRing_self (k : Usize) (h : k.val < 2 ^ 32) : zRing k.val = .Z k := ((zRing_val h).2 rfl).symm
theorem plainBytes_le {ring : Ring} (h : PlainRing ring) (c : ℕ) : ringBytes ring c ≤ 32 * c := by
  rcases h with rfl | rfl | rfl | rfl <;> simp only [ringBytes] <;> omega
theorem ringBytes_le {ring : Ring} (h : RingOk ring) (c : ℕ) : ringBytes ring c ≤ 1312 * c := by
  rcases h.cases with rfl | rfl | rfl | rfl | ⟨n, rfl, -, h⟩ | ⟨n, rfl, -, h⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [ringBytes] <;> try omega
  · have := Nat.mul_le_mul_left c h; omega
  · exact Nat.mul_le_mul_right _ (by omega)
theorem eachBytes_le {rings : List Ring} (h : ∀ x ∈ rings, RingOk x) : eachBytes rings ≤ 1312 * rings.length := by
  rw [eachBytes, mul_comm, ← List.length_map (f := (ringBytes · 1))]
  refine List.sum_le_card_nsmul _ _ fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  simpa using ringBytes_le (h a ha) 1
theorem eachBytes_take {rings : List Ring} {i : ℕ} (hi : i < rings.length) :
    eachBytes (rings.take (i + 1)) = eachBytes (rings.take i) + ringBytes rings[i] 1 := by
  rw [List.take_succ_eq_append_getElem hi, eachBytes, List.map_append, List.sum_append]; simp [eachBytes]
theorem eachBytes_mono (rings : List Ring) (i : ℕ) : eachBytes (rings.take i) ≤ eachBytes rings :=
  ((List.take_sublist i rings).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem Sized.size_le {s : Step} (h : Sized s) : size s ≤ 1312 * s.count.val := by
  have := h.pos
  unfold size
  split
  · rename_i k e
    obtain ⟨a, b, c⟩ := h.cut k e
    have := Nat.div_le_self s.count.val k.group.val
    have := Nat.mul_le_mul_left s.count.val c
    omega
  · exact ringBytes_le h.ring _
theorem Sized.sent_le {s : Step} (h : Sized s) : sent s ≤ 1312 * s.count.val := by
  have := h.size_le
  unfold sent; split <;> omega
theorem Sized.replied_le {s : Step} (h : Sized s) (v : ℕ) : replied s v ≤ 1312 * s.count.val := by
  have := h.size_le
  have := h.sent_le
  have := h.pos
  unfold replied
  split
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · rename_i k e
    obtain ⟨a, b, c⟩ := h.cut k e
    have := Nat.div_le_self s.count.val k.group.val
    have := Nat.mul_le_mul_left s.count.val (b.trans c)
    have := Nat.mul_le_mul_right ((s.count.val / k.group.val + 7) / 8) ((Finset.card_erase_le (a := v)).trans (members_le s.senders.val))
    omega
  · omega
theorem sentBy_append (r j : ℕ) (l : List ℕ) (p : ℕ) :
    sentBy P r j (l ++ [p]) = sentBy P r j l + if Sends (step P p) j then sent (step P p) else 0 := by
  simp [sentBy, Nat.add_assoc]
theorem sentBy_mono (r j : ℕ) {l l' : List ℕ} (h : l.Sublist l') : sentBy P r j l ≤ sentBy P r j l' := by
  exact Nat.add_le_add_left ((h.map _).sum_le_sum fun _ _ => Nat.zero_le _) _
theorem lanesIn_append (ring : Ring) (s : ℕ) (l : List ℕ) (p : ℕ) : lanesIn P ring s (l ++ [p]) = lanesIn P ring s l +
    if (step P p).ring = ring ∧ (step P p).packed.map (·.val) = some s then (step P p).count.val else 0 := by
  simp only [lanesIn, packedIn, List.filter_append, List.map_append, List.sum_append, List.filter_singleton]
  split <;> rename_i c
  · rw [decide_eq_true c]; simp
  · rw [decide_eq_false c]; simp
theorem lanesIn_mono (ring : Ring) (s : ℕ) {l l' : List ℕ} (h : l.Sublist l') : lanesIn P ring s l ≤ lanesIn P ring s l' := by
  exact ((h.filter _).map _).sum_le_sum fun _ _ => Nat.zero_le _

end Refine.SeedEngine.Batch.Proof
namespace Refine.SeedEngine.Batch.Framed
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} (h : Framed P) {r : ℕ}
include h
theorem degree : Degree (deg P) := (degree_of h.terms).1
theorem deg_bounds : 2 ≤ deg P ∧ deg P ≤ 8 := ⟨h.degree.bounds.1, h.degree.bounds.2.1⟩
theorem n_le : P.terms.n.val ≤ 31 := h.terms.2.2.1
theorem slots_bounds : 1 ≤ P.terms.slots.val ∧ P.terms.slots.val ≤ 16 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h.terms; omega
theorem target_lt {j : ℕ} (hj : j ∈ allTargets P) : j < P.terms.n.val := by
  by_contra c
  have := Nat.testBit_lt_two_pow (h.parties.1.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))
  rw [(mem_listed.1 hj).2] at this
  cases this
theorem targets_le : (allTargets P).length ≤ 31 := by
  have := Finset.card_le_card (members_subset h.parties.1)
  have := h.n_le
  rw [allTargets, listed_length]
  simp only [Finset.card_range] at *
  omega
theorem preparers_lt : preparers P < 2 ^ P.terms.n.val := by
  exact Nat.left_le_or.trans_lt h.parties.1
theorem preparers_card : 3 ≤ (members (preparers P)).card := by
  have := h.parties.2.2.1; have := h.terms.1; omega
theorem sized {p : ℕ} (hp : p < P.steps.val.length) : Sized (step P p) := by
  obtain ⟨a, b, c, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, d⟩ := h.steps p hp
  refine ⟨a.imp_right (.imp (·.1) (·.1)), b, c, fun k e => ?_⟩
  rw [e] at d
  exact ⟨d.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1⟩
/-- A sender prepares, so it is a target. -/
theorem sender_prepares {p j : ℕ} (hp : p < P.steps.val.length) (hj : Sends (step P p) j) : (preparers P).testBit j := by
  obtain ⟨-, -, -, -, -, -, a, -⟩ := h.steps p hp
  rw [Sends, ← a, Nat.testBit_and, Bool.and_eq_true] at hj
  exact hj.2
end Refine.SeedEngine.Batch.Framed
namespace Refine.SeedEngine.Batch.Regular
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} (h : Regular P) {r : ℕ}
include h
theorem rings_whole {x : Ring} (hx : x ∈ checkRings P) : CheckRing x := by
  obtain ⟨-, n, a, b, c⟩ := h.rings
  have := c.subset hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  exact this.imp_right (.imp_right (.imp_left fun e => ⟨n, e, a, b⟩))
theorem rings_le : (checkRings P).length ≤ 6 := let ⟨_, _, _, _, c⟩ := h.rings; c.length_le
theorem each_le : eachBytes (checkRings P) ≤ 7872 := (eachBytes_le fun _ hx => (h.rings_whole hx).ok).trans (by have := h.rings_le; omega)
/-- A batch has no check of a run, and a run has no check of a batch. -/
theorem in_batch (hb : P.run = false) : P.checks.val = [] ∧ P.folds.val ≠ [] := by simpa [hb] using h.batch
theorem in_run (hb : P.run = true) : P.folds.val = [] ∧ P.link = none ∧ P.parties.outsiders.val = 0 ∧ P.checks.val.length < cap := by
  simpa [hb] using h.batch
theorem verdictIn_batch (hb : P.run = false) (r : ℕ) : verdictIn P r = none := by simp [verdictIn, (h.in_batch hb).1]
theorem ringsIn_batch (hb : P.run = false) (r : ℕ) : ringsIn P r = [] := by simp [ringsIn, h.verdictIn_batch hb]
theorem tail_batch (hb : P.run = false) (r : ℕ) : tailBytes P r = 0 := by simp [tailBytes, eachBytes, h.ringsIn_batch hb]
theorem sentIn_batch (hb : P.run = false) (r j : ℕ) : sentIn P r j = sentBy P r j (places P r) := by simp [sentIn, h.tail_batch hb]
theorem allFolds_batch (hb : P.run = false) : allFolds P = P.folds.val := by simp [allFolds, (h.in_batch hb).1]
theorem ringsIn_sub (r : ℕ) : (ringsIn P r).Sublist [.K, .F, .P26] := by
  unfold ringsIn
  cases e : verdictIn P r with
  | none => exact List.nil_sublist _
  | some c =>
    have hc : c < P.checks.val.length := verdictIn_lt e
    exact h.rings.1 _ (by rw [checkOf, getElem!_pos P.checks.val c hc]; exact List.getElem_mem hc)
theorem ringsIn_check {x : Ring} (hx : x ∈ ringsIn P r) : CheckRing x := by
  have := (h.ringsIn_sub r).subset hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl <;> simp [CheckRing]
theorem ringsIn_le (r : ℕ) : (ringsIn P r).length ≤ 3 := (h.ringsIn_sub r).length_le
theorem tail_le (r : ℕ) : tailBytes P r ≤ 97 := (((h.ringsIn_sub r).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans (by decide)
/-- The ring of each check is a check ring. -/
theorem folds_whole {f : Folds} (hf : f ∈ allFolds P) : CheckRing f.ring := by
  rcases List.mem_append.1 hf with c | c
  · exact h.rings_whole (List.mem_map_of_mem c)
  · obtain ⟨k, hk, c⟩ := List.mem_flatMap.1 c
    have := (h.rings.1 k hk).subset (List.mem_map_of_mem c)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e <;> simp [CheckRing, e]
end Refine.SeedEngine.Batch.Regular
namespace Refine.SeedEngine.Batch.Framed
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} (h : Framed P) {r : ℕ}
include h
theorem mem_places (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) {p : ℕ} : p ∈ places P r ↔ p < P.steps.val.length ∧ (step P p).round.val = r := by
  rw [h.rounds r h1 h2]; simp
theorem places_sorted (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) : (places P r).Pairwise (· < ·) := by
  rw [h.rounds r h1 h2]; exact List.pairwise_lt_range.filter _
theorem places_le (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) : (places P r).length ≤ P.steps.val.length := by
  rw [h.rounds r h1 h2]; exact (List.length_filter_le ..).trans (by simp)
theorem counts_lt (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) {l : List ℕ} (hl : l.Sublist (places P r)) :
    (l.map fun p => (step P p).count.val).sum < cap := by
  have s : l.Sublist (List.range P.steps.val.length) := hl.trans (h.rounds r h1 h2 ▸ List.filter_sublist)
  refine ((s.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans_lt (Eq.trans_lt (congrArg List.sum ?_) h.lengths.2.2.2.2.2.2)
  refine List.ext_getElem (by simp) fun i a b => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [step_eq]
theorem lanesIn_lt (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) (ring : Ring) (s : ℕ) {l : List ℕ} (hl : l.Sublist (places P r)) :
    lanesIn P ring s l < cap := by
  exact h.counts_lt h1 h2 (List.filter_sublist.trans hl)
theorem most_lt (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) (ring : Ring) :
    ((Finset.range P.terms.slots.val).sup fun s => lanesIn P ring s (places P r)) < cap :=
  (Finset.sup_lt_iff (by rw [cap_eq]; decide)).2 fun s _ => h.lanesIn_lt h1 h2 ring s (.refl _)
omit h in
theorem bits_le : deg P * bundle P r .Bit ≤ ((Finset.range P.terms.slots.val).sup fun s => lanesIn P .Bit s (places P r)) + 8 * deg P - 1 := by
  simp only [bundle, if_true]
  rw [← Nat.mul_assoc, Nat.mul_comm (deg P) 8]
  exact Nat.mul_div_le ..
theorem bundle_lt (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) (ring : Ring) : bundle P r ring < cap := by
  have a := h.most_lt h1 h2 ring
  by_cases e : ring = .Bit
  · subst e
    have b := bits_le (P := P) (r := r)
    have := h.deg_bounds
    have := Nat.mul_le_mul_right (bundle P r .Bit) this.1
    rw [cap_eq] at *
    omega
  · simpa only [bundle, if_neg e] using a
/-- The points of a bundle of bits hold all lanes of a slot. -/
theorem lanes_le_bits {s : ℕ} (hs : s < P.terms.slots.val) : lanesIn P .Bit s (places P r) ≤ deg P * bundle P r .Bit := by
  have a : lanesIn P .Bit s (places P r) ≤ (Finset.range P.terms.slots.val).sup fun s => lanesIn P .Bit s (places P r) :=
    Finset.le_sup (f := fun s => lanesIn P .Bit s (places P r)) (Finset.mem_range.2 hs)
  have := h.deg_bounds
  simp only [bundle, if_true]
  rw [← Nat.mul_assoc, Nat.mul_comm (deg P) 8]
  generalize ((Finset.range P.terms.slots.val).sup fun s => lanesIn P .Bit s (places P r)) = x at *
  have := Nat.lt_mul_div_succ (x + 8 * deg P - 1) (show 0 < 8 * deg P by omega)
  rw [Nat.mul_succ] at this
  omega
omit h in
theorem lanes_le {ring : Ring} (hr : ring ≠ .Bit) {s : ℕ} (hs : s < P.terms.slots.val) : lanesIn P ring s (places P r) ≤ bundle P r ring := by
  simp only [bundle, if_neg hr]
  exact Finset.le_sup (f := fun s => lanesIn P ring s (places P r)) (Finset.mem_range.2 hs)
omit h in
theorem eight_dvd : 8 ∣ bundle P r .Bit := by
  simp only [bundle, if_true]; exact Nat.dvd_mul_right ..
theorem packed {p : ℕ} (hp : p < P.steps.val.length) {k : Usize} (e : (step P p).packed = some k) :
    k = (step P p).slot ∧ k.val < P.terms.slots.val ∧ 1 < P.terms.slots.val ∧
      ((step P p).ring = .Bit ∨ (step P p).ring = .Residue ∨ (∃ n, (step P p).ring = .Z n) ∨ (step P p).ring = .Short) := by
  obtain ⟨-, -, -, -, -, -, -, a, -, -, -, -, -, -, -, -, b, -⟩ := h.steps p hp
  obtain ⟨c, d, -, -, f, -⟩ := b k e
  exact ⟨c, c ▸ a, d, f⟩
theorem bundle_none {ring : Ring} (hn : ∀ p ∈ places P r, (step P p).ring = ring → (step P p).packed = none) : bundle P r ring = 0 := by
  have : ((Finset.range P.terms.slots.val).sup fun s => lanesIn P ring s (places P r)) = 0 := by
    refine (Finset.sup_eq_bot_iff _ _).2 fun s _ => ?_
    rw [lanesIn, packedIn, List.filter_eq_nil_iff.2 fun p hp => by
      simp only [decide_eq_true_eq, not_and]; intro e; simp [hn p hp e]]
    rfl
  have := h.deg_bounds
  simp only [bundle, *]
  split
  · rw [Nat.div_eq_of_lt (by omega)]
  · rfl
theorem bundle_other (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) {ring : Ring} (hb : ring ≠ .Bit) (hq : ring ≠ .Residue)
    (hz : RingOk ring → ∀ n, ring ≠ .Z n := by simp) (hs : ring ≠ .Short := by simp) : bundle P r ring = 0 := by
  refine h.bundle_none fun p hp e => Option.eq_none_iff_forall_ne_some.2 fun k c => ?_
  have := (h.packed ((h.mem_places h1 h2).1 hp).1 c).2.2.2
  have := hz (e ▸ (h.sized ((h.mem_places h1 h2).1 hp).1).ring)
  rw [e] at *
  tauto
/-- One slot has no bundle. -/
theorem bundle_one (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) (hs : P.terms.slots.val = 1) (ring : Ring) : bundle P r ring = 0 := by
  refine h.bundle_none fun p hp _ => Option.eq_none_iff_forall_ne_some.2 fun k c => ?_
  have := (h.packed ((h.mem_places h1 h2).1 hp).1 c).2.2.1
  omega
theorem ringBundled_lt (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) {l} (hl : l.Sublist (ringBundles P r)) : ringBundled P l < 2 ^ 41 := by
  have hd := h.deg_bounds
  have len : l.length ≤ 42 := hl.length_le.trans (by rw [ringBundles, List.length_map]; exact (List.length_filter_le ..).trans (by simp))
  refine (List.sum_le_card_nsmul _ (41 * 2 ^ 30) fun x hx => ?_).trans_lt (by rw [List.length_map, smul_eq_mul]; omega)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 (hl.subset hb)
  have n41 : n ≤ 41 := by have := (List.mem_filter.1 hn).1; simp at this; omega
  have lt := h.bundle_lt h1 h2 (zRing n)
  have := Nat.mul_div_le (bundle P r (zRing n) + deg P - 1) (deg P)
  have := Nat.mul_le_mul this n41
  rw [cap_eq] at lt
  dsimp only
  omega
theorem bundledFirst_lt (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) : bundledFirst P r < 2 ^ 36 := by
  have := bits_le (P := P) (r := r)
  have := h.most_lt h1 h2 .Bit
  have := h.bundle_lt h1 h2 .Residue
  have := h.bundle_lt h1 h2 .Short
  have := h.deg_bounds
  simp only [bundledFirst, ringBytes, cap_eq] at *
  omega
theorem bundled_lt (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) : bundled P r < 2 ^ 42 := by
  have := h.bundledFirst_lt h1 h2
  have := h.ringBundled_lt h1 h2 (.refl _)
  unfold bundled; omega
theorem sum_le (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) {l : List ℕ} (hl : l.Sublist (places P r)) {f : ℕ → ℕ} {c : ℕ}
    (hf : ∀ p < P.steps.val.length, f p ≤ c * (step P p).count.val) : (l.map f).sum ≤ c * (cap - 1) := by
  have := h.counts_lt h1 h2 hl
  refine (List.sum_le_sum fun p hp => hf p ((h.mem_places h1 h2).1 (hl.subset hp)).1).trans ?_
  rw [List.sum_map_mul_left]
  exact Nat.mul_le_mul_left _ (by omega)
theorem sentBy_lt (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) (j : ℕ) {l : List ℕ} (hl : l.Sublist (places P r)) : sentBy P r j l < 2 ^ 44 := by
  have := h.bundled_lt h1 h2
  have := h.sum_le h1 h2 hl (c := 1312) (f := fun p => if Sends (step P p) j then sent (step P p) else 0) fun p hp => by
    have := (h.sized hp).sent_le; split <;> omega
  rw [cap_eq] at this
  unfold sentBy
  split <;> omega
end Refine.SeedEngine.Batch.Framed
namespace Refine.SeedEngine.Batch.Regular
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} (h : Regular P) {r : ℕ}
include h
theorem sentIn_lt (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) (j : ℕ) : sentIn P r j < 2 ^ 45 := by
  have := h.sentBy_lt h1 h2 j (.refl _)
  have := Nat.mul_le_mul (show (members (preparers P)).card - 1 ≤ 32 from (Nat.sub_le ..).trans (members_le _)) (h.tail_le r)
  unfold sentIn
  split <;> omega
end Refine.SeedEngine.Batch.Regular
namespace Refine.SeedEngine.Batch.Framed
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} (h : Framed P) {r : ℕ}
include h
theorem replies_lt (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) (v : ℕ) {l : List ℕ} (hl : l.Sublist (places P r)) :
    (l.map fun p => replied (step P p) v).sum < 2 ^ 44 := by
  have := h.sum_le h1 h2 hl fun p hp => (h.sized hp).replied_le v
  rw [cap_eq] at this
  omega
theorem repliedTo_lt (h1 : 1 ≤ r) (h2 : r ≤ Batch.rounds P) (v : ℕ) : repliedTo P r v < 2 ^ 44 := h.replies_lt h1 h2 v (.refl _)
end Refine.SeedEngine.Batch.Framed
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
instance {P : Plan} : Coe (Plain P) (Regular P) := ⟨Plain.toRegular⟩
instance {P : Plan} : Coe (Regular P) (Framed P) := ⟨Regular.toFramed⟩
theorem Plain.seen {P : Plan} (h : Plain P) {p : ℕ} (hp : p < P.steps.val.length) : (step P p).unseen.val = 0 :=
  h.whole.2.1 _ (step_eq hp ▸ List.getElem_mem hp)
end Refine.SeedEngine.Batch
