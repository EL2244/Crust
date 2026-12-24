import Shamir.Protocol.Basic
import Rep3.Protocol.Strings
/-! Sums of bits are additive, and consecutive bits are a special case. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (bitAt)
open List (finRange range)
variable {n ν : Nat} {α ι : Type}

theorem getD_sums (m : Nat) (f : Nat → Bool) {b} (h : b < m) : ((range m).map f).getD b false = f b := by
  simp [List.getD, h]

theorem gather_congr (F : Subfield) {sums : Sums α} {x y : α → Bool} (h : ∀ b, b < F.size → ∀ a ∈ sums b, x a = y a) :
    gather F sums x = gather F sums y := by
  refine congrArg F.decode (List.map_congr_left fun b hb => ?_)
  have := h b (List.mem_range.1 hb)
  generalize sums b = l at this
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, this a List.mem_cons_self, ih fun c hc => this c (List.mem_cons_of_mem _ hc)]

theorem gather_xor (F : Subfield) (sums : Sums α) (x y : α → Bool) :
    gather F sums (fun a => x a ^^ y a) = gather F sums x + gather F sums y :=
  F.decode_xor fun b hb => by
    rw [getD_sums _ _ hb, getD_sums _ _ hb, getD_sums _ _ hb]
    induction sums b with
    | nil => rfl
    | cons a l ih => 
      simp only [List.foldr_cons, ih]
      generalize l.foldr (x · ^^ ·) false = u, l.foldr (y · ^^ ·) false = v
      cases x a <;> cases y a <;> cases u <;> cases v <;> rfl

@[simp] theorem proj_gather (F : Subfield) (sums : Sums α) (x) : F.proj (gather F sums x) = gather F sums x := F.proj_decode _

theorem gather_single (F : Subfield) {sums : Sums α} {f : Nat → α} (h : ∀ b, sums b = [f b]) (x : α → Bool) :
    gather F sums x = F.decode ((range F.size).map fun b => x (f b)) := by
  simp [gather, h]

theorem gather_nil (F : Subfield) {sums : Sums α} (h : ∀ b, b < F.size → sums b = []) (x : α → Bool) : gather F sums x = 0 :=
  Three.decode_zeros _ fun i => by
    rw [Three.bitAt_range]
    by_cases l : i < F.size <;> simp [l, h]

/-! ## Dealt bits -/

theorem pick_add (F o r) (x y : Nat → Nat → Nat → K) : pick F o r (fun s b a => x s b a + y s b a) = pick F o r x + pick F o r y := by
  unfold pick
  rw [← gather_xor]
  exact gather_congr F fun _ _ _ _ => BitVec.getLsbD_xor
theorem pick_zero (F o r) : pick F o r (fun _ _ _ => 0) = 0 := by
  have := pick_add F o r (fun _ _ _ => 0) fun _ _ _ => 0
  simp only [K.add_zero] at this; grind
theorem pick_total (F o r) (l : List ι) (x : ι → Nat → Nat → Nat → K) :
    total l (fun i => pick F o r (x i)) = pick F o r fun s b a => total l (x · s b a) := by
  induction l with
  | nil => exact (pick_zero ..).symm
  | cons a l ih => simp only [total_cons, ih]; exact (pick_add ..).symm
theorem pick_times (F o r c) (x : Nat → Nat → Nat → K) : times c (pick F o r x) = pick F o r fun s b a => times c (x s b a) := by
  cases c
  · exact (pick_zero ..).symm
  · rfl
theorem pick_eval (F o r) (c : Table n ν) (x : Nat → Nat → Nat → Sharing n ν) :
    c.eval (fun i p => pick F o r (x · · · i p)) = pick F o r fun s b a => c.eval (x s b a) := by
  simp only [Table.eval, sum, pick_times, pick_total]
theorem pick_congr (F : Subfield) {o : Sums Origin} {r} {x y : Nat → Nat → Nat → K}
    (h : ∀ b, b < F.size → ∀ g ∈ o b, x (r - g.back) g.batch g.output = y (r - g.back) g.batch g.output) : pick F o r x = pick F o r y :=
  gather_congr F fun b hb g hg => by rw [h b hb g hg]
theorem pick_valid {S : Scheme n} (F o r) {x : Nat → Nat → Nat → Sharing n S.ν} (h : ∀ s b a, S.valid (x s b a) = true) :
    S.valid (fun i p => pick F o r (x · · · i p)) = true := by
  simp only [Scheme.valid, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro c hc
  rw [pick_eval]; simp only [h _ _ _ c hc]; exact pick_zero ..

/-! ## Layouts and pieces -/

theorem Layout.element_xor (L : Layout) {x y : Bits} (h : x.length = y.length) (j) :
    L.element (Three.xorBits x y) j = L.element x j + L.element y j := by
  unfold Layout.element
  rw [← gather_xor]
  exact gather_congr _ fun _ _ a _ => Three.bitAt_xor h a

theorem Layout.element_zeros (L : Layout) {x : Bits} (h : ∀ i, bitAt x i = false) (j) : L.element x j = 0 := by
  have a := gather_xor .big (L.sums j) (fun _ => false) fun _ => false
  have b : L.element x j = gather .big (L.sums j) fun _ => false := gather_congr _ fun _ _ i _ => h i
  simp only [Bool.xor_self] at a
  grind

theorem Layout.element_plain (size : Nat) (x : Bits) (j) : (Layout.plain size).element x j = Three.element x j := by
  rw [Three.element_eq_decode]
  refine (gather_single _ (f := (128 * j + ·)) (fun _ => rfl) _).trans (Subfield.decode_congr _ fun i hi => ?_)
  rw [getD_sums _ _ hi]; exact (Three.bitAt_drop ..).symm

theorem Layout.plain_keeps {size m : Nat} (h : m ≤ size) : (Layout.plain size).Keeps m := fun x y hx hy e =>
  Three.element_ext (hx.trans hy.symm) fun j hj => by
    have := List.map_inj_left.1 e j (List.mem_range.2 (show j < (size + 127) / 128 by omega))
    rwa [element_plain, element_plain] at this

theorem Kings.part_add (king : Kings n) (p j) : Additive (king.part p j) := fun x y => by
  unfold Kings.part
  rw [← gather_xor]
  exact gather_congr _ fun _ _ a _ => p.field.getD_encode_add x y a
@[simp] theorem Kings.proj_part (king : Kings n) (p j w) : p.field.proj (king.part p j w) = king.part p j w := proj_gather ..
theorem Kings.part_of_not_has {king : Kings n} {p j} (h : king.has p j = false) (w) : king.part p j w = 0 :=
  gather_nil _ (fun b hb => by simpa using List.any_eq_false.1 h b (List.mem_range.2 hb)) _

theorem Kings.each_pieces (king : Name → Nat → Fin n) (p : Product) (w) : (sum fun j => (Kings.each king).part p j w) = p.field.proj w := by
  have key (l : List (Fin n)) (nd : l.Nodup) : total l (fun j => (Kings.each king).part p j w) =
      p.field.decode ((range p.field.size).map fun b => decide (king p.name b ∈ l) && (p.field.encode w).getD b false) := by
    induction l with
    | nil => exact (Three.decode_zeros _ fun i => by simp).symm
    | cons j l ih =>
      rw [List.nodup_cons] at nd
      rw [total_cons, ih nd.2]
      refine (p.field.decode_xor fun b hb => ?_).symm
      rw [getD_sums _ _ hb, getD_sums _ _ hb, getD_sums _ _ hb]
      by_cases e : j = king p.name b
      · subst e; simp [Kings.each, nd.1]
      · simp [Kings.each, e, Ne.symm e]
  refine (key _ (List.nodup_finRange n)).trans (Subfield.decode_congr _ fun b hb => ?_)
  rw [getD_sums _ _ hb]; simp

theorem toKings_masked {ps : List Product} {p} (h : p ∈ Three.maskedOf ps) (via) : toKings ps via p.name = false := by
  have : (named (Three.maskedOf ps) p.name).isSome := List.find?_isSome.2 ⟨p, h, by simp⟩
  simp [toKings, this]

theorem valid_sum {S : Scheme n} {m} {x : Fin m → Sharing n S.ν} (h : ∀ j, S.valid (x j) = true) : S.valid (fun i p => sum (x · i p)) = true := by
  unfold sum
  induction finRange m with
  | nil => exact Scheme.valid_zero
  | cons a l ih => exact Scheme.valid_add (h a) ih
theorem value_sum {m} (x : Fin m → Sharing n ν) : value (fun i p => sum (x · i p)) = sum fun j => value (x j) := by
  unfold sum
  induction finRange m with
  | nil => exact value_zero
  | cons a l ih => simp only [total_cons, value_add, ih]

/-! ## Consecutive bits that do not overlap are independent -/

def Apart (a m b k : Nat) : Prop := a + m ≤ b ∨ b + k ≤ a

theorem reads_field {G : Committee n} {op : Op n} {s F F' t k p} (h : G.Reads op s F t k p) (h' : G.Reads op s F' t k p) : F = F' := by
  have key {s s' F F' t t' k k' p p'} (h : G.Reads op s F t k p) (h' : G.Reads op s' F' t' k' p') (e : s = s') (e1 : t = t') (e2 : k = k') :
      F = F' := by
    cases h <;> cases h' <;> first | rfl | (cases e; done) | omega | skip
    all_goals subst_vars
    all_goals first | (simp_all [Op.batches]; done) | grind
  exact key h h' rfl rfl rfl

open Classical in
theorem apart_of_places {G : Committee n} {path : List (Op n)} (place : Nat → StreamId n → Nat → Nat → Nat → Nat)
    (is : ∀ r s F t k p, G.Reads (opAt path r) s F t k p → (opAt path r).supply.place s t k p = consecutive (place r s t k p))
    (apart : ∀ r r' s F F' t t' k k' p p', G.Reads (opAt path r) s F t k p → G.Reads (opAt path r') s F' t' k' p' →
      (r, t, k, p) ≠ (r', t', k', p') → Apart (place r s t k p) F.size (place r' s t' k' p') F'.size)
    (v : Nat → StreamId n → Nat → Nat → Nat → K) : ∃ τ : Streams n, ∀ r s F t k p, G.Reads (opAt path r) s F t k p →
      gather F ((opAt path r).supply.place s t k p) (τ s) = F.proj (v r s t k p) := by
  refine ⟨fun s m => decide (∃ r F t k p b, G.Reads (opAt path r) s F t k p ∧ b < F.size ∧ m = place r s t k p + b ∧
    (F.encode (v r s t k p)).getD b false = true), fun r s F t k p h => ?_⟩
  rw [is _ _ _ _ _ _ h]
  refine (gather_single _ (f := (place r s t k p + ·)) (fun _ => rfl) _).trans (F.decode_congr fun b hb => ?_)
  rw [getD_sums _ _ hb, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  refine ⟨fun ⟨r', F', t', k', p', b', h', hb', e, x⟩ => ?_, fun x => ⟨r, F, t, k, p, b, h, hb, rfl, x⟩⟩
  by_cases q : (r, t, k, p) = (r', t', k', p')
  · cases q
    cases reads_field h h'
    obtain rfl : b = b' := by omega
    exact x
  · have := apart _ _ _ _ _ _ _ _ _ _ _ h h' q
    unfold Apart at this
    omega

open Classical in
theorem exists_bits (P : Nat → Prop) : ∃ x : K, ∀ m, x.val.getLsbD m = true ↔ m < 128 ∧ P m :=
  ⟨⟨bvOfFn 128 fun m => decide (P m)⟩, fun m => by simp only [getLsbD_bvOfFn, Bool.and_eq_true, decide_eq_true_eq]⟩

theorem once_of_origins {path : List (Op n)} (origin : Nat → Nat → Origin)
    (is : ∀ r t e, (opAt path r).draws[t]? = some e → (opAt path r).supply.origin t = (origin r t).onwards ∧ (origin r t).bit + e.2.size ≤ 128)
    (once : ∀ r r' t t' e e', (opAt path r).draws[t]? = some e → (opAt path r').draws[t']? = some e' → (r, t) ≠ (r', t') →
      (r - (origin r t).back, (origin r t).batch, (origin r t).output) = (r' - (origin r' t').back, (origin r' t').batch, (origin r' t').output) →
      Apart (origin r t).bit e.2.size (origin r' t').bit e'.2.size)
    (v : Nat → Nat → K) : ∃ x, ∀ r t e, (opAt path r).draws[t]? = some e → pick e.2 ((opAt path r).supply.origin t) r x = e.2.proj (v r t) := by
  obtain ⟨x, key⟩ : ∃ x : Nat → Nat → Nat → K, ∀ s c a m, (x s c a).val.getLsbD m = true ↔ m < 128 ∧ ∃ r t e b,
      (opAt path r).draws[t]? = some e ∧ b < e.2.size ∧ (r - (origin r t).back, (origin r t).batch, (origin r t).output) = (s, c, a) ∧
      m = (origin r t).bit + b ∧ (e.2.encode (v r t)).getD b false = true :=
    ⟨fun _ _ _ => (exists_bits _).choose, fun _ _ _ => (exists_bits _).choose_spec⟩
  refine ⟨x, fun r t e h => ?_⟩
  obtain ⟨o, l⟩ := is _ _ _ h
  rw [o, pick]
  rw [gather_single _ (sums := (origin r t).onwards) (f := fun b => { origin r t with bit := (origin r t).bit + b }) fun _ => rfl,
    ← Subfield.decode_encode]
  refine e.2.decode_congr fun b hb => ?_
  rw [getD_sums _ _ hb, Bool.eq_iff_iff]
  refine (key ..).trans ⟨fun ⟨_, r', t', e', b', h', hb', q', z, x⟩ => ?_, fun x => ⟨show _ + b < 128 by omega, r, t, e, b, h, hb, rfl, rfl, x⟩⟩
  replace z : (origin r t).bit + b = (origin r' t').bit + b' := z
  by_cases q : (r, t) = (r', t')
  · cases q
    obtain rfl : e = e' := Option.some.inj (h.symm.trans h')
    obtain rfl : b = b' := by omega
    exact x
  · have := once _ _ _ _ _ _ h h' q q'.symm
    unfold Apart at this
    omega

end Faest.Shamir
