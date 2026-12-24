import Shamir.EndToEnd.MenuSched
import Shamir.EndToEnd.KeyGenListing
import Shamir.EndToEnd.Presign
import Shamir.Protocol.Packed
import Rep3.EndToEnd.StreamLengths
import Shamir.EndToEnd.Ids
import Shamir.Scheme.Main
/-! Our listings are packed and use little of the line. -/
namespace Faest.Shamir.E2E.Menus
open Rep3 hiding Batch Presigner keyGenListing keyGenFrom dealListing PresignListingValid
open Rep3.Three (packedSize)
open List (range)
attribute [local irreducible] slices

abbrev plan (ps : List Product) : Three.Plan := (Three.single ps).plan
local notation "used" => roomFrom plan []

def bitsOf (l : Items) : Nat := (l.map (·.2.size)).sum
theorem bitsOf_append (a b : Items) : bitsOf (a ++ b) = bitsOf a + bitsOf b := by simp [bitsOf]

theorem needs_length (q) (p : Three.Plan) : ((range (2 * p.folds.length + 3)).flatMap (needs q p)).length = p.elements := by
  have h (k : Nat) : ((range (2 * k + 1)).flatMap (needs q p)).length = ((range (k + 1)).map p.tossed).sum +
      ((range k).map fun s => (p.slots s).length).sum + if p.folds.length < k then 2 * p.length else 0 := by
    induction k with
    | zero => simp [needs]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 from rfl, List.range_succ, List.range_succ (n := 2 * k + 1), List.range_succ (n := k + 1),
        List.range_succ (n := k)]
      rw [List.range_succ (n := k)] at ih
      simp only [List.flatMap_append, List.length_append, ih, List.flatMap_cons, List.flatMap_nil, List.append_nil, needs,
        show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1 + 1) % 2 = 0 by omega, show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ite_true, Nat.one_ne_zero, ite_false, List.length_map, List.length_range, apply_ite List.length, List.length_nil]
      split <;> split <;> split <;> omega
  exact (h (p.folds.length + 1)).trans (by rw [ite_eq_left (Nat.lt_succ_self _)]; rfl)

theorem room_check (before) : room plan before .check ≤ packedSize (unchecked before) / 128 + 528512 := by
  have : 128 * (plan (unchecked before)).elements ≤ _ := Three.single_elements (unchecked before)
  simp only [room, checkNeeds, needs_length]; omega

/-- The number of layers at the end. -/
def trail (before : List Instr) : Nat := (before.reverse.takeWhile (· matches .layer _)).length
theorem stride_eq (a) : stride a = match trail a with | 1 => 4 | 2 => 2 | 3 => 1 | _ => 128 := rfl
theorem trail_layer (a ps) : trail (a ++ [.layer ps]) = trail a + 1 := by simp [trail]
theorem trail_other (a) {i : Instr} (h : ¬ i matches .layer _) : trail (a ++ [i]) = 0 := by cases i <;> simp [trail] at h ⊢

theorem fresh_snoc (inputs a) (i : Instr) : freshWires inputs (a ++ [i]) = match i with
    | .coin j => freshWires inputs a ++ [(.wire (.coin j), .F2)]
    | .mask m F => freshWires inputs a ++ [(.wire (.mask m), F)]
    | .layer ps => freshWires inputs a ++ results ps
    | _ => [] := by
  rw [freshWires, List.foldl_append]; cases i <;> rfl
theorem unchecked_snoc (a) (i : Instr) : unchecked (a ++ [i]) = match i with | .check => [] | _ => unchecked a ++ i.products := by
  rw [unchecked, List.foldl_append]; cases i <;> rfl

def Fits (inputs : Party → Nat) (before : List Instr) (L : Listing) (x : Nat) : Prop :=
  ∀ branch, L.Branch branch → (Packed plan inputs before branch ∧ roomFrom plan before branch ≤ x) ∧
    Three.Spend.Admitted (unchecked before) branch

theorem Fits.mono {inputs before L x y} (h : Fits inputs before L x) (l : x ≤ y) : Fits inputs before L y :=
  fun b k => ⟨⟨(h b k).1.1, Nat.le_trans (h b k).1.2 l⟩, (h b k).2⟩

theorem Fits.step {inputs before i next x} (h : Packed plan inputs before [i]) (k : ∀ v, Fits inputs (before ++ [i]) (next v) x)
    (ok : i = .check → (Three.single (unchecked before)).blocks ≤ 2 ^ 20 := by exact nofun) :
    Fits inputs before (.step i next) (room plan before i + x) := fun _ b => by
  have e : unchecked (before ++ [i]) = Three.Spend.pend (unchecked before) i := by rw [unchecked_snoc]; cases i <;> rfl
  cases b with | step v _ b =>
  exact ⟨⟨⟨h.1, h.2.1, h.2.2.1, (k v _ b).1.1⟩, Nat.add_le_add_left (k v _ b).1.2 _⟩, ok, e ▸ (k v _ b).2⟩

/-- At most m bits are not certified, u are the unchecked products, and c layers have just been done. -/
structure Ready (inputs : Party → Nat) (before : List Instr) (m : Nat) (u : List Product := []) (c : Nat := 0) : Prop where
  fresh : bitsOf (freshWires inputs before) ≤ m
  checked : unchecked before = u
  aligned : 128 ∣ used before
  trail : trail before = c

/-- After at most m fresh bits, L is packed and takes at most x bits of the line. -/
def Fit (L : Listing) (m x : Nat) : Prop := ∀ inputs before, Ready inputs before m → Fits inputs before L x

namespace Fit
variable {L : Listing} {m x : Nat}

theorem mono {m' x'} (h : Fit L m x) (l : m' ≤ m) (k : x ≤ x') : Fit L m' x' :=
  fun i b r => (h i b ⟨Nat.le_trans r.1 l, r.2, r.3, r.4⟩).mono k
theorem more {x'} (h : Fit L m x) (k : x ≤ x') : Fit L m x' := h.mono (Nat.le_refl _) k

theorem done : Fit .done m x := fun _ _ _ _ k => by cases k; exact ⟨⟨trivial, Nat.zero_le _⟩, trivial⟩

theorem coins {inputs} : ∀ {js : List Nat} {before m}, bitsOf (freshWires inputs before) ≤ m → unchecked before = [] →
    128 ∣ used before + js.length → (js = [] → trail before = 0) → m + js.length ≤ 2 ^ 39 → Fit L (m + js.length) x →
    Fits inputs before (.draw js L) (js.length + x)
  | [], _, _, a, b, c, d, _, h => (h _ _ ⟨a, b, c, d rfl⟩).mono (Nat.le_add_left ..)
  | j :: js, before, m, a, b, c, _, l, h => by
    rw [List.length_cons] at c l h ⊢
    refine (Fits.step (i := .coin j) ⟨nofun, .inl rfl, Nat.le_trans (Nat.add_le_add_right a 1) (by omega), trivial⟩ fun _ =>
      coins (js := js) (m := m + 1) ?_ ?_ ?_ (fun _ => trail_other _ nofun) (by omega) (h.mono (by omega) (Nat.le_refl _))).mono (by simp only [room]; omega)
    · rw [fresh_snoc, bitsOf_append]; exact Nat.add_le_add_right a 1
    · rw [unchecked_snoc, b]; rfl
    · rw [Pack.used_snoc]; simp only [room]; omega

theorem draw {js : List Nat} {k} (e : k = 128) (l : m + 128 * js.length ≤ 2 ^ 39) (h : Fit L (m + 128 * js.length) x) :
    Fit (.drawElements k js L) m (128 * js.length + x) := fun _ _ r => by
  subst e
  have e : (js.flatMap fun j => tab 128 (128 * j + ·)).length = 128 * js.length := by
    simp [List.length_flatMap, tab, Three.Plans.sum_const, Nat.mul_comm]
  have := r.aligned
  exact e ▸ coins r.1 r.2 (by omega) (fun _ => r.4) (by omega) (e ▸ h)

theorem opening {i : Instr} {next} (o : i.isOpening = true) (l : m + 4224 ≤ 2 ^ 39) (h : ∀ v, Fit (next v) 0 x) : Fit (.step i next) m (4224 + x) :=
  fun _ before r => by
    have s : stride before = 128 := by rw [stride_eq, r.4]; rfl
    have := r.aligned
    cases i <;> first | cases o | skip
    all_goals
      refine Fits.step ⟨nofun, .inr ⟨this, .inr s⟩, Nat.le_trans (Nat.add_le_add_right r.1 _) l, trivial⟩ fun v => h v _ _
        ⟨by rw [fresh_snoc]; exact Nat.le_refl _, by rw [unchecked_snoc, r.2]; rfl, ?_, trail_other _ nofun⟩
      rw [Pack.used_snoc]; simp only [room]; omega

theorem reveal {y next} (l : m + 4224 ≤ 2 ^ 39) (h : ∀ v, Fit (next v) 0 x) : Fit (.reveal y next) m (4224 + x) := opening rfl l h
theorem revealEach {size k y next} (l : m + 4224 ≤ 2 ^ 39) (h : ∀ v, Fit (next v) 0 x) : Fit (.revealEach size k y next) m (4224 + x) :=
  reveal l fun _ => h _
theorem revealTo {i y} (l : m + 4224 ≤ 2 ^ 39) (h : Fit L 0 x) : Fit (.revealTo i y L) m (4224 + x) := opening rfl l fun _ => h

theorem check {inputs before u c} (r : Ready inputs before m u c) (hc : c = 0 ∨ c = 4) (l : m + packedSize u / 128 + 528512 ≤ 2 ^ 39)
    (few : u.length ≤ 2 ^ 28) (h : Fit L 0 x) :
    Fits inputs before (.step .check fun _ => L) (packedSize u / 128 + 528512 + x) := by
  have s : stride before = 128 := by rw [stride_eq, r.4]; rcases hc with rfl | rfl <;> rfl
  have a := r.aligned
  have b := r.2 ▸ room_check before
  have := r.1
  refine (Fits.step (i := .check) ⟨nofun, .inr ⟨a, .inr s⟩, by unfold bitsOf at this; omega, trivial⟩ (fun _ => h _ _
    ⟨by rw [fresh_snoc]; exact Nat.le_refl _, unchecked_snoc .., ?_, trail_other _ nofun⟩) fun _ => ?_).mono (by omega)
  · rw [Pack.used_snoc]; simp only [room]; omega
  · exact r.2 ▸ Three.Spend.few_blocks few

theorem layer {inputs before u c} {F : Subfield} {ps : List Product} (r : Ready inputs before m u c) (s : stride before = F.size)
    (plain : ∀ p ∈ ps, p.masked = false) (l : m + packedSize (ps.filter (·.field = F)) + 127 ≤ 2 ^ 39)
    (h : ∀ before, Ready inputs before (m + packedSize (ps.filter (·.field = F))) (u ++ ps.filter (·.field = F)) (c + 1) → Fits inputs before L x) :
    Fits inputs before (.step (.layer (ps.filter (·.field = F))) fun _ => L) (packedSize (ps.filter (·.field = F)) + 127 + x) := by
  have all : ∀ p ∈ ps.filter (·.field = F), p.masked = false ∧ p.field = F := fun p k => by
    rw [List.mem_filter, decide_eq_true_eq] at k; exact ⟨plain p k.1, k.2⟩
  generalize ps.filter (·.field = F) = qs at *
  have size : packedSize qs = F.size * qs.length := by
    rw [packedSize, List.map_congr_left fun p k => congrArg Subfield.size (all p k).2, Three.Plans.sum_const, Nat.mul_comm]
  have res : bitsOf (results qs) = packedSize qs := by
    rw [results, ordinary, List.filter_eq_self.2 fun p k => by simp [(all p k).1], bitsOf, List.map_map]; rfl
  have a := r.aligned
  have := r.1
  have e : room plan before (.layer qs) = (packedSize qs + 127) / 128 * 128 := by rw [size, ← s]; rfl
  refine (Fits.step (i := .layer qs) ⟨fun p k => ⟨(all p k).1, by rw [(all p k).2, s]; exact Nat.le_refl _⟩, .inr ⟨a, .inl rfl⟩, by unfold bitsOf at this; omega, trivial⟩
    fun _ => h _ ⟨?_, by rw [unchecked_snoc, r.2]; rfl, ?_, by rw [trail_layer, r.4]⟩).mono (by omega)
  · rw [fresh_snoc, bitsOf_append]; omega
  · rw [Pack.used_snoc]; omega

theorem packed_perm {a b : List Product} (h : a.Perm b) : packedSize a = packedSize b := (h.map _).sum_nat

theorem part {ps : List Product} (plain : ∀ p ∈ ps, p.masked = false) (n : ps.length ≤ 2 ^ 28) (l : m + 2 ^ 37 + 2 ^ 31 ≤ 2 ^ 39) (h : Fit L 0 x) :
    Fit (.seq (fields ps) L) m (packedSize ps + packedSize ps / 128 + 530000 + x) := fun _ _ r => by
  have e := packed_perm (products_fields ps)
  have := Three.Spend.packed_le ps
  have len := (products_fields ps).length_eq
  simp only [fields, products, List.map, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Instr.products, List.append_nil,
    Three.Spend.packed_append, List.length_append] at e len
  refine (layer (F := .big) r (by rw [stride_eq, r.4]; rfl) plain (by omega) fun _ r => layer (F := .F16) r (by rw [stride_eq, r.4]; rfl) plain (by omega)
    fun _ r => layer (F := .F4) r (by rw [stride_eq, r.4]; rfl) plain (by omega) fun _ r => layer (F := .F2) r (by rw [stride_eq, r.4]; rfl) plain (by omega)
    fun _ r => check r (.inr rfl) ?_ ?_ h).mono ?_
  all_goals simp only [List.nil_append, Three.Spend.packed_append, List.length_append]; omega

theorem parts (l : m + 2 ^ 37 + 2 ^ 31 ≤ 2 ^ 39) (h : Fit L m x) : ∀ {all : List (List Product)}, (∀ ps ∈ all, (∀ p ∈ ps, p.masked = false) ∧ ps.length ≤ 2 ^ 28) →
    Fit (.seq (all.flatMap fields) L) m (packedSize all.flatten + packedSize all.flatten / 128 + 530000 * all.length + x)
  | [], _ => h.more (Nat.le_add_left ..)
  | ps :: all, k => by
    rw [List.flatMap_cons, Listing.seq, List.foldr_append]
    have ⟨a, b⟩ := List.forall_mem_cons.1 k
    refine (part a.1 a.2 l ((parts l h b).mono (Nat.zero_le _) (Nat.le_refl _))).more ?_
    simp only [List.flatten_cons, Three.Spend.packed_append, List.length_cons]; omega

theorem compute {α} {stage k R} {b : Build α} {next} (few : Few b k) (plain : Plain b R) (l : m + 2 ^ 37 + 2 ^ 31 ≤ 2 ^ 39)
    (h : ∀ a, Fit (next a) 0 x) : Fit (.compute byField stage b next) m (k + k / 64 + 530000 * (R + 1) + x) := by
  have p g k := (plain stage 0 g k).1
  have rounds := plain.before.rounds stage 0
  have bits := Nat.le_trans (Nat.le_trans (Three.Reads.byRound_packed _) (Nat.le.intro ((Nat.add_comm ..).trans (Three.Reads.bits_eq _)))) (few stage 0)
  have unmasked : ∀ q ∈ products (byRound (b.run stage 0).2), q.masked = false := by
    simp only [byRound, products, List.flatMap_append, List.flatMap_map, Instr.products, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map]
    exact ⟨nofun, fun _ _ _ _ g k => p g (List.mem_filter.1 k).1⟩
  have len : (byRound (b.run stage 0).2).length ≤ R := by obtain ⟨f, e⟩ := byRound_plain p; rw [e]; simpa using rounds
  rw [Listing.compute, byField_plain p, Listing.seq, List.foldr_append]
  generalize byRound (b.run stage 0).2 = body at *
  have e : split body = (body.flatMap fun i => slices i.products).flatMap fields := List.flatMap_assoc.symm
  have f : (body.flatMap fun i => slices i.products).flatten = products body := by
    clear e len unmasked bits
    induction body with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons, List.flatten_append, ih, slices_flatten, Sched.products_cons]
  have n : (body.flatMap fun i => slices i.products).length ≤ (products body).length / 2 ^ 28 + body.length := by
    clear e f len unmasked bits
    induction body with
    | nil => exact Nat.zero_le _
    | cons i l ih =>
      have := slices_length i.products
      rw [List.flatMap_cons, Sched.products_cons, List.length_append, List.length_append, List.length_cons]; omega
  have := (Three.Plans.large_le (products body)).1
  have z : packedSize [] = 0 := rfl
  rw [e]
  refine (parts l (x := 528512 + x) (fun _ _ r => (check r (.inl rfl) (by rw [z]; omega) (Nat.zero_le _) (h _)).mono (by rw [z]; omega)) fun ps k =>
    ⟨fun q j => unmasked q (f ▸ List.mem_flatten.2 ⟨ps, k, j⟩), ?_⟩).more (by rw [f]; omega)
  obtain ⟨i, -, k⟩ := List.mem_flatMap.1 k
  exact slices_le k

end Fit
open Fit

theorem keyGen {s : ParamSet} {T sk n t f r} (hl : s.params.lam = 128) (ht : t ≤ 32) :
    ∀ c j, Fit (keyGenFrom s T sk n t f r byField (.replicate 10 .direct) j c) 0 (2 ^ 25 + 2 ^ 21 * c) := by
  have lam : (faest s T sk).P.lam = 128 := hl
  intro c
  induction c with
  | zero => exact fun _ => done
  | succ c ih =>
    refine fun j => (draw lam (by simp) (compute Few.mulBits (Plain.mulBits (R := 1) (by decide)) (by simp) fun _ =>
      Fit.reveal (x := 2 ^ 25 + 2 ^ 21 * c) (by decide) fun _ => ?_)).more (by rw [List.length_singleton]; omega)
    split
    · exact ih _
    · have b : (List.range' 2 (3 * (t - 1))).length ≤ 93 := by rw [List.length_range']; omega
      refine (draw lam (by decide) (Fit.reveal (by decide) fun _ => compute (Few.owfDirect hl) (Plain.owfCircuit (R := 40) (by decide)) (by decide)
        fun _ => Fit.reveal (by decide) fun _ => draw lam (by decide) (compute Few.mulField (Plain.mulField (R := 1) (by decide)) (by decide)
        fun _ => draw lam (by dsimp only; omega) (revealTo (by dsimp only; omega) (done (x := 0)))))).more ?_
      simp only [List.length_singleton]; omega

theorem timesKeys {G} {P : Presigner G} {v} (S : P.batch.signers.length ≤ 63) :
    Few (P.timesKeys v) (128 * 7 * 63 * P.batch.size) ∧ Plain (P.timesKeys v) 1 :=
  ⟨(Few.each (fun _ => (Few.each (fun _ => ((Few.each fun _ => Few.mulField) _).map) _).mono (Nat.mul_le_mul_left _ S)) _).mono (by simp),
    Gates.each (fun _ => Gates.each (fun _ => (Gates.each (fun _ => Plain.mulField (by decide)) _).map) _) _⟩

theorem twice (u k : Nat) : 5 * u * (k + 2) = 5 * (u * k) + 10 * u := by grind

theorem few_candidates {a b : Nat} (x : a < 64) (y : 2 ^ 25 ≤ b) : 2 ^ 25 + 2 ^ 21 * (a + 1) ≤ 5 * b * (0 + 2) :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ x) _) (by omega)

/-- What is used of the four sets. -/
theorem sets (s : ParamSet) (hl : s.params.lam = 128) : Static.Sketch.width s.params ≤ 2 * s.params.L - 2 ∧ 2 ^ 25 ≤ unit s ∧
    65 * (Few.forestBits s + 23000000) ≤ 64 * 4 * unit s ∧ 128 * 63 * 8 * (2 * s.params.L + 210) ≤ 11 * unit s ∧
    530000 * (4 * forestDepth s + 40) ≤ 10 * unit s := by
  revert hl; cases s <;> decide +kernel

section
variable {s : ParamSet} {T : Tables s.params} {sk : Bool} {n t f : Nat} {r : Bool} (hl : s.params.lam = 128) (hn : n ≤ 63) (ht : t ≤ 32)
  (P : Presigner ⟨faest s T sk, n, t, f, r⟩)
include hl

theorem circuit (ivpre) (S : P.batch.signers.length ≤ 63) (hp : P.plan ivpre = .replicate (forestDepth s) .direct) (hm : P.maskedH5 = false) :
    Few (P.circuit ivpre) (4000 + Few.forestBits s * P.batch.size + 22940000 * P.batch.size) ∧ Plain (P.circuit ivpre) (4 * forestDepth s + 30) := by
  have m : P.common.maskedH5 = false := hm
  have rounds : ((List.replicate (forestDepth s) Stretch.direct).map Stretch.rounds).sum = 4 * forestDepth s := by
    simp [Stretch.rounds, Nat.mul_comm]
  unfold Presigner.circuit
  rw [hp, rounds, hm]
  refine ⟨(Few.bind (m := 128 * 7 * 63 * P.batch.size) (by split; exact (timesKeys S).1; exact Few.pure) fun _ => (Few.forestDirect hl).bind fun _ =>
    (Few.each (fun _ => Few.session' hl P.common) _).bind fun _ => (Few.mulField.bind fun _ => Few.mulField).map).mono ?_,
    Gates.bind (by split; exact (timesKeys S).2.mono (by omega); exact Gates.pure) fun _ => (Plain.forestCircuit (by omega)).bind fun _ =>
      (Gates.each (fun _ => Plain.session P.common m (by omega)) _).bind fun _ =>
        ((Plain.mulField (by simp only [h5Rounds]; simp; omega)).bind fun _ => Plain.mulField (by simp only [h5Rounds]; simp; omega)).map⟩
  rw [List.length_range, m, Nat.mul_comm P.batch.size]; simp; omega

include hn ht

theorem sizes (hp : P.batch.proper = true) : 1 ≤ P.batch.size ∧ P.batch.signers.length ≤ 63 ∧
    16 * (128 * P.otherCoins.length) ≤ 11 * (unit s * P.batch.size) + 2048 ∧
    8 * (presignProgram P.H P.pk P.batch).inputs 0 ≤ 11 * (unit s * P.batch.size) + 2 ^ 18 := by
  have lam : (faest s T sk).P.lam = 128 := hl
  simp only [Batch.proper, decide_eq_true_eq] at hp
  obtain ⟨one, -, nd, -, -⟩ := hp
  have S : P.batch.signers.length ≤ 63 := Nat.le_trans (by simpa using length_le_card nd) hn
  obtain ⟨a, -, -, u, -⟩ := sets s hl
  have w : P.batch.width ≤ 2 * s.params.L + 200 := by
    have : P.batch.treeWidth ≤ 2 * s.params.L - 2 := by unfold Batch.treeWidth; split; exact a; exact Nat.le_refl _
    unfold Batch.width; omega
  have c1 : P.otherCoins.length ≤ P.batch.coinAt P.batch.size := by
    have := List.length_filter_le (fun n => let c := (n - 1) % (9 + (t - 1) * P.batch.width)
      decide (c = 0 ∨ (2 ≤ c ∧ c < 9 ∧ P.batch.early) ∨ (9 ≤ c ∧ !P.batch.normal))) (range (P.batch.coinAt P.batch.size))
    rwa [List.length_range] at this
  have c2 : 2 * (9 + (t - 1) * P.batch.width) ≤ 63 * (2 * s.params.L + 210) := by
    have := Nat.mul_le_mul (show t - 1 ≤ 31 by omega) w
    omega
  replace c2 := Nat.mul_le_mul_right P.batch.size c2
  have c3 : P.batch.coinAt P.batch.size = 1 + (9 + (t - 1) * P.batch.width) * P.batch.size := rfl
  have i1 : P.batch.inputAt P.batch.size ≤ 3 + (2 * s.params.L + 210) * P.batch.size := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have i2 := Nat.mul_le_mul S i1
  have e : (presignProgram P.H P.pk P.batch).inputs 0 = 128 * (P.batch.signers.length * P.batch.inputAt P.batch.size) := by rw [← lam]; rfl
  have v := Nat.mul_le_mul_right P.batch.size u
  rw [Nat.mul_assoc, Nat.mul_assoc] at c2
  rw [Nat.mul_assoc, Nat.mul_assoc 11] at v
  refine ⟨one, S, by omega, by omega⟩

theorem presign (hs : P.sched = byField) (hp : P.batch.proper = true) (hb : P.batch.size ≤ 1024)
    (hd : ∀ ivpre, P.plan ivpre = .replicate (forestDepth s) .direct) (hm : P.maskedH5 = false) :
    Fit P.listing ((presignProgram P.H P.pk P.batch).inputs 0) (5 * unit s * (P.batch.size + 2)) := by
  have lam : (faest s T sk).P.lam = 128 := hl
  obtain ⟨-, S, c, i⟩ := sizes hl hn ht P hp
  obtain ⟨-, u1, u2, -, u3⟩ := sets s hl
  have u4 : unit s ≤ 2 ^ 28 := by unfold unit; split <;> decide
  have u5 := Nat.mul_le_mul u4 hb
  have u6 := Nat.mul_le_mul_right P.batch.size u1
  have u7 : 65 * (Few.forestBits s * P.batch.size) + 65 * 23000000 * P.batch.size ≤ 256 * (unit s * P.batch.size) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.mul_add]; exact Nat.mul_le_mul_right _ u2
  have u8 : 5 * unit s * (P.batch.size + 2) = 5 * (unit s * P.batch.size) + 10 * unit s := twice ..
  clear u2
  have c3 : P.ivCoins.length = P.batch.size := by simp [Presigner.ivCoins, tab]
  rw [Presigner.listing, hs, u8]
  refine (draw lam (by omega) (revealEach (by omega) fun ivpre => draw lam (by omega) (compute (circuit hl P ivpre S (hd _) hm).1
    (circuit hl P ivpre S (hd _) hm).2 (by omega) fun _ => Fit.reveal (x := 1100000 + 57400 * P.batch.size) (by decide) fun _ => ?_))).more ?_
  · split
    · exact done
    refine (revealEach (by decide) fun _ => revealEach (x := 1080000 + 57400 * P.batch.size) (by decide) fun _ => ?_).more (by omega)
    unfold Presigner.tickets
    split
    · exact (revealEach (by decide) fun _ => revealEach (by decide) fun _ => done (x := 0)).more (by omega)
    · rw [hs]
      exact (compute (timesKeys S).1 (timesKeys S).2 (by decide) fun _ => revealEach (by decide) fun _ => done (x := 0)).more (by omega)
  · omega
end

theorem fits {n B T : Nat} {L : Listing} (G : Committee n) (laws : G.scheme.Laws) (h6 : G.ν ≤ 6) (h3 : 2 * G.ν ≤ 3 * (G.scheme.d + 1)) {P : Program}
    (king via parts) (valid : L.Valid P) (first : ∃ j next, L = .step (.coin j) next) (fit : Fit L (P.inputs 0) T)
    (z : P.inputs 1 = 0 ∧ P.inputs 2 = 0) (hB : 12 * P.inputs 0 + 3 * T + 9216 ≤ 2 * B) :
    Choice.Valid ⟨L, packedSettings plan G king via parts P.inputs T⟩ G P B ∧ ∀ b, L.Branch b → Three.Spend.Admitted [] b := by
  have len : (inputBits P.inputs).length = P.inputs 0 := by simp [inputBits, List.finRange_succ, z.1, z.2]
  have : ∀ l : List (Party × Nat), bitsOf (l.map fun (a, b) => (.wire (.input a b), .F2)) = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [bitsOf, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; rw [ih]; exact Nat.add_comm ..
  have all := fit P.inputs [] ⟨Nat.le_of_eq ((this _).trans len), rfl, Nat.dvd_zero _, rfl⟩
  refine ⟨packedSettingsValid n G L P plan king via parts T B laws valid Three.single_valid first
    (fun b k => (all b k).1) (fun _ => by clear this; omega) ?_, fun b k => (all b k).2⟩
  have a : G.batchesFor T ≤ T / 128 / G.scheme.batch + 1 := by unfold Committee.batchesFor; split; exact Nat.zero_le _; exact Nat.le_refl _
  have b : G.scheme.batch * (T / 128 / G.scheme.batch) ≤ T / 128 := Nat.mul_div_le ..
  generalize T / 128 / G.scheme.batch = q at a b
  have c : G.ν * (2 * G.ν) * q ≤ G.ν * (3 * (G.scheme.d + 1)) * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
  have d : G.ν * (128 * G.ν * G.batchesFor T) ≤ G.ν * (128 * G.ν * (q + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
  have e := Nat.mul_le_mul h6 h6
  have f := Nat.mul_le_mul_right (P.inputs 0) h6
  have g : G.ν * (128 * G.ν * (q + 1)) = 64 * (G.ν * (2 * G.ν) * q) + 128 * (G.ν * G.ν) := by grind
  have h : G.ν * (3 * (G.scheme.d + 1)) * q = 3 * (G.scheme.batch * q) := by simp only [Scheme.batch, Committee.ν]; grind
  rw [len, Nat.mul_add]; omega

theorem draw_first {L : Listing} {j js k} (e : k = 128) : ∃ c next, Listing.drawElements k (j :: js) L = .step (.coin c) next := by
  subst e; exact ⟨_, _, rfl⟩

end Menus
open Menus

theorem menuExists : MenuExists := by
  intro D s T sk n t f r e lam shake hn ht hr hB scheme seeded via parts laws h6 h3
  have depth (k : Nat) : ((List.replicate k Rep3.Stretch.direct).map Rep3.Stretch.depth).sum = k := by simp [Rep3.Stretch.depth]
  let L := ourMenu D e scheme seeded via parts
  suffices all : ∀ job pk ident, job.Proper → L.allows job → (L.choice job pk ident).Valid (D.committee L job) (D.program job pk) (D.length job) ∧
      ∀ b, (L.choice job pk ident).listing.Branch b → Rep3.Three.Spend.Admitted [] b from
    ⟨⟨laws, fun job pk ident a b => (all job pk ident a b).1⟩,
      fun job pk ident before after a b k => Rep3.Three.Spend.Admitted.at before [] after ((all job pk ident a b).2 _ k)⟩
  intro job pk _ a b
  have hB := hB job
  have u := (sets s lam).2.1
  obtain ⟨G, _, H⟩ := D
  dsimp only at e hr
  subst e
  cases job with
  | keyGen =>
    simp only [streamBits, Job.sessions] at hB
    exact fits ⟨scheme, seeded, _, _⟩ laws h6 h3 _ via parts (keyGenListingValid s T sk n t f r _ _ _ lam sound (depth _)) (draw_first lam)
      ((keyGen lam ht _ _).more (few_candidates hr u)) ⟨rfl, rfl⟩ (by
        simp only [Job.sessions, Scenario.program, keyGenProgram]; simp at hB; omega)
  | presign x nonce =>
    have b : x.size ≤ 1024 := of_decide_eq_true b
    obtain ⟨one, -, -, i⟩ := sizes lam hn ht ⟨H, pk, x, fun _ => [], false, byField⟩ a
    simp only [streamBits, Job.sessions, b, ite_true] at hB
    refine fits ⟨scheme, seeded, _, _⟩ laws h6 h3 _ via parts
      (presignListingValid s T sk n t f r lam ⟨_, pk, x, _, _, _⟩ shake a (fun _ => depth _) sound) ?_
      (presign lam hn ht ⟨_, pk, x, _, _, _⟩ rfl a b (fun _ => rfl) rfl) ⟨rfl, rfl⟩ ?_
    · obtain ⟨k, e⟩ : ∃ k, x.size = k + 1 := ⟨x.size - 1, by dsimp only at one; omega⟩
      simp only [ourListing, Presigner.listing, Presigner.ivCoins, tab, e, List.range_succ_eq_map, List.map_cons]
      exact draw_first lam
    · simp only [Job.sessions, Scenario.program, Nat.mul_add, Nat.mul_assoc] at i hB ⊢
      omega

theorem deploymentExists : DeploymentExists := fun D s T sk n t f e lam shake h1 h2 h3 hc hr hB seeded via parts => by
  have n' : D.G.n = n := by rw [e]
  have t' : D.G.t = t := by rw [e]
  have six : D.G.n.log2 + 1 ≤ 6 := by
    have := (Nat.log2_lt (n := D.G.n) (k := 6) (by omega)).2 (by omega)
    omega
  refine ⟨⟨⟨s, T, sk, by show D.G.C = _; rw [e], lam⟩, by show D.G.records = _; rw [e], ?_, ?_, ?_, ?_, Committee.ids_nodup _⟩,
    menuExists D s T sk n t f false e lam shake h3 (by omega) hr (fun job => by rw [hB]; exact Nat.le_refl _) _ seeded via parts
      (shamirLaws _ (by omega) (by omega)) six ?_⟩
  · show D.G.n < _; omega
  · show D.corrupt.length < D.G.t; omega
  · show D.G.t ≤ (D.G.n - 1) / 2 + 1; omega
  · show 2 * ((D.G.n - 1) / 2) < D.G.n; omega
  · exact (by decide : ∀ n, n ≤ 63 → 3 ≤ n → 2 * (n.log2 + 1) ≤ 3 * ((n - 1) / 2 + 1)) D.G.n (by omega) (by omega)

end Faest.Shamir.E2E
