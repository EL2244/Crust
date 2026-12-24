import Aggregate.Kernel.Proof.BytesClaim
import Aggregate.Kernel.Proof.RowsTwin
import Aggregate.Outer.Statement.BaseField
import Aggregate.Outer.Statement.Rounds

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie

theorem and_rec {a b : Bool} : @Bool.rec (fun _ => Bool) false b a = true ↔ a = true ∧ b = true := by
  cases a <;> simp
theorem pick_some {α : Type} {c : Bool} {x : Option α} {y : α} (h : @Bool.rec (fun _ => Option α) none x c = some y) :
    c = true ∧ x = some y := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩
theorem pick_succ {c : Bool} {x y : ℕ} (h : @Bool.rec (fun _ => ℕ) 0 x c = y + 1) : c = true ∧ x = y + 1 := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

def vs (x : UInt8) (t : List ℕ) : List ℕ :=
  if 128 ≤ x.toNat then (match t with | y :: r => (x.toNat - 128 + 128 * y) :: r | [] => []) else x.toNat :: t

theorem byte_nat (n : ℕ) : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
  simp [UInt8.toNat_ofNat']

theorem backK_eq (k : ℕ) : ∀ n cur acc, backK k n cur acc = (lowBytes k n).foldr vs (cur :: acc) := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro n cur acc
    show @Bool.rec (fun _ => List ℕ) (backK k (n / 256) (n % 256) (cur :: acc))
      (backK k (n / 256) (n % 256 - 128 + 128 * cur) acc) (Nat.ble 128 (n % 256)) = _
    rw [lowBytes, List.foldr_append, List.foldr_cons, List.foldr_nil, vs, byte_nat, ih, ih]
    by_cases h : 128 ≤ n % 256
    · rw [Nat.ble_eq_true_of_le h, if_pos h]
    · rw [show Nat.ble 128 (n % 256) = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h, if_neg h]

def vstep (s : ℕ × ℕ × Array ℕ) (x : UInt8) : ℕ × ℕ × Array ℕ :=
  if x.toNat < 128 then (0, 0, s.2.2.push (s.1 + x.toNat * 2 ^ s.2.1))
  else (s.1 + (x.toNat - 128) * 2 ^ s.2.1, s.2.1 + 7, s.2.2)

def Reads (b : List UInt8) (l : List ℕ) : Prop := ∀ a, b.foldl vstep (0, 0, a) = (0, 0, a ++ l.toArray)

theorem Reads.nil : Reads [] [] := fun a => by simp
theorem Reads.append {b c l m} (h : Reads b l) (k : Reads c m) : Reads (b ++ c) (l ++ m) := fun a => by
  rw [List.foldl_append, h, k]; simp
theorem Reads.varints {b l} (h : Reads b l) : Tie.varints b = some l := by
  have : b.foldl vstep (0, 0, #[]) = _ := h #[]
  unfold Tie.varints
  unfold vstep at this
  simp only [this]; simp

theorem fold_end (b : UInt8) (hb : b.toNat < 128) (l : List UInt8) : ∃ y r, l.foldr vs [b.toNat] = y :: r ∧
    ∀ s k a, (l ++ [b]).foldl vstep (s, k, a) = (0, 0, a ++ ((s + y * 2 ^ k) :: r).toArray) := by
  induction l with
  | nil => exact ⟨_, _, rfl, fun s k a => by simp [vstep, hb]⟩
  | cons x l ih =>
    obtain ⟨y, r, e, h⟩ := ih
    rw [List.foldr_cons, e, vs]
    by_cases c : 128 ≤ x.toNat
    · refine ⟨_, _, if_pos c, fun s k a => ?_⟩
      rw [List.cons_append, List.foldl_cons, vstep, if_neg (by omega), h]
      rw [show s + (x.toNat - 128) * 2 ^ k + y * 2 ^ (k + 7) = s + (x.toNat - 128 + 128 * y) * 2 ^ k by ring]
    · refine ⟨_, _, if_neg c, fun s k a => ?_⟩
      rw [List.cons_append, List.foldl_cons, vstep, if_pos (by omega), h]
      simp

theorem numsK_reads {c : Chunk} {l} (h : numsK c = some l) : Reads (lowBytes c.1 c.2) l := by
  obtain ⟨k, n⟩ := c
  cases k with
  | zero => cases h
  | succ k =>
    have h' : @Bool.rec (fun _ => Option (List ℕ)) (some (backK k (n / 256) (n % 256) [])) none
      (Nat.ble 128 (n % 256)) = some l := h
    cases hb : Nat.ble 128 (n % 256) <;> rw [hb] at h'
    · have lt : (UInt8.ofNat (n % 256)).toNat < 128 := by
        rw [byte_nat]; rw [← Bool.not_eq_true, Nat.ble_eq] at hb; omega
      obtain ⟨y, r, e, f⟩ := fold_end _ lt (lowBytes k (n / 256))
      rw [byte_nat, ← backK_eq] at e
      obtain rfl : y :: r = l := e.symm.trans (Option.some.inj h')
      intro a
      simpa [lowBytes] using f 0 0 a
    · cases h'

variable {α : Type}

inductive Chain (ψ : St → α → St → Prop) : St → List α → St → Prop
  | nil {s} : Chain ψ s [] s
  | cons {s t u x xs} : ψ s x t → Chain ψ t xs u → Chain ψ s (x :: xs) u

variable {ψ : St → α → St → Prop} {f : Step} {enc : α → List ℕ}

theorem Chain.append {s t u xs ys} (h : Chain ψ s xs t) (k : Chain ψ t ys u) : Chain ψ s (xs ++ ys) u := by
  induction h with
  | nil => exact k
  | cons p _ ih => exact .cons p (ih k)

theorem Chain.index {P : ℕ → α → Prop} (hψ : ∀ s x t, ψ s x t → t.1 = s.1 + 1 ∧ P s.1 x) {s t xs}
    (h : Chain ψ s xs t) : t.1 = s.1 + xs.length ∧ ∀ k x, xs[k]? = some x → P (s.1 + k) x := by
  induction h with
  | nil => simp
  | cons p _ ih =>
    obtain ⟨e, q⟩ := hψ _ _ _ p
    refine ⟨by rw [ih.1, e, List.length_cons]; omega, fun k x hk => ?_⟩
    cases k with
    | zero => obtain rfl := Option.some.inj hk; exact q
    | succ k => have := ih.2 k x hk; rwa [e, Nat.add_assoc, Nat.add_comm 1] at this

def Sound (f : Step) (enc : α → List ℕ) (ψ : St → α → St → Prop) : Prop :=
  ∀ a b l s l', f a b l = some (s, l') → ∃ x, l = enc x ++ l' ∧ ψ (a, b) x s

theorem items_sound (hf : Sound f enc ψ) (k : ℕ) : ∀ a b l s, itemsK f k a b l = some s →
    ∃ xs, l = xs.flatMap enc ∧ Chain ψ (a, b) xs s := by
  induction k with
  | zero => intro _ _ _ _ h; cases h
  | succ k ih =>
    intro a b l s h
    cases l with
    | nil => cases h; exact ⟨[], rfl, .nil⟩
    | cons x r =>
      have h' : @Option.rec _ (fun _ => Option St) none (fun z => itemsK f k z.1.1 z.1.2 z.2) (f a b (x :: r)) = some s := h
      cases e : f a b (x :: r) with
      | none => rw [e] at h'; cases h'
      | some z =>
        rw [e] at h'
        obtain ⟨y, e1, p⟩ := hf a b _ z.1 z.2 e
        obtain ⟨ys, e2, q⟩ := ih _ _ _ _ h'
        exact ⟨y :: ys, by rw [e1, List.flatMap_cons, ← e2], .cons p q⟩

theorem runK_sound (hf : Sound f enc ψ) (a' b' : ℕ) (cs : List Chunk) : ∀ a b, runK f a' b' cs a b = true →
    ∃ xs, Reads (bytesOf cs) (xs.flatMap enc) ∧ Chain ψ (a, b) xs (a', b') := by
  induction cs with
  | nil =>
    intro a b h
    obtain ⟨h1, h2⟩ := and_rec.1 h
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
    exact ⟨[], .nil, .nil⟩
  | cons c cs ih =>
    intro a b h
    have h' : @Option.rec _ (fun _ => Bool) false (fun l => @Option.rec _ (fun _ => Bool) false
      (fun s => runK f a' b' cs s.1 s.2) (itemsK f (c.1 + 1) a b l)) (numsK c) = true := h
    cases e : numsK c with
    | none => rw [e] at h'; cases h'
    | some l =>
      rw [e] at h'
      cases e' : itemsK f (c.1 + 1) a b l with
      | none => simp only [e'] at h'; cases h'
      | some s =>
        simp only [e'] at h'
        obtain ⟨xs, rfl, p⟩ := items_sound hf _ _ _ _ _ e'
        obtain ⟨ys, r, q⟩ := ih _ _ h'
        exact ⟨xs ++ ys, by rw [List.flatMap_append]; exact (numsK_reads e).append r, p.append q⟩

theorem run_of {cs a b a' b'} (h : runK f a' b' cs a b = true) : Run f cs (a, b) (a', b') := .one h

theorem Run.sound (hf : Sound f enc ψ) {cs s t} (h : Run f cs s t) :
    ∃ xs, Reads (bytesOf cs) (xs.flatMap enc) ∧ Chain ψ s xs t := by
  induction h with
  | one h => exact runK_sound hf _ _ _ _ _ h
  | append _ _ i j =>
    obtain ⟨xs, r, p⟩ := i
    obtain ⟨ys, r', q⟩ := j
    exact ⟨xs ++ ys, by rw [List.flatMap_append, bytesOf, List.flatMap_append]; exact r.append r', p.append q⟩

theorem many_enc {rd : Rd α} (h : ∀ x r, rd (enc x ++ r) = some (x, r)) (xs : List α) : ∀ a r,
    many rd xs.length a (xs.flatMap enc ++ r) = some (a ++ xs.toArray, r) := by
  induction xs with
  | nil => intro a r; simp [many]
  | cons x xs ih =>
    intro a r
    rw [List.length_cons, List.flatMap_cons, List.append_assoc, many, h]
    simp only [ih]; simp

theorem key_inj {a b : Full} (h : a.key = b.key) : a = b := by
  have pairs : ∀ x y : List (ℕ × ℕ), (x.flatMap fun e => [e.1, e.2]) = (y.flatMap fun e => [e.1, e.2]) → x = y := by
    intro x
    induction x with
    | nil => intro y; cases y <;> simp
    | cons e x ih =>
      intro y
      cases y with
      | nil => simp
      | cons d y =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq]
        exact fun h => ⟨Prod.ext h.1 h.2.1, ih y h.2.2⟩
  cases a; cases b
  simp only [Full.key, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h⟩ := h
  rw [pairs _ _ h]

theorem sort_of_perm {β : Type} (le : β → β → Bool) (tr : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (tot : ∀ a b, (le a b || le b a) = true) {a b : List β} (h : a.Perm b)
    (anti : ∀ x ∈ a, ∀ y ∈ b, le x y = true → le y x = true → x = y) : a.mergeSort le = b.mergeSort le :=
  List.Perm.eq_of_pairwise (fun x y hx hy => anti x (List.mem_mergeSort.1 hx) y (List.mem_mergeSort.1 hy))
    (List.pairwise_mergeSort tr tot a) (List.pairwise_mergeSort tr tot b)
    ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm))

theorem sorted_of_perm {a b : List Full} (h : a.Perm b) : sorted a = sorted b := by
  unfold sorted
  refine congrArg (List.map Prod.snd) (sort_of_perm _ (fun a b c x y => ?_) (fun a b => ?_) (h.map _) fun x hx y hy p q => ?_)
  · exact decide_eq_true (List.le_trans (of_decide_eq_true x) (of_decide_eq_true y))
  · rcases List.le_total a.1 b.1 with h | h
    · rw [decide_eq_true h]; rfl
    · rw [decide_eq_true h, Bool.or_true]
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy
    rw [key_inj (List.le_antisymm (of_decide_eq_true p) (of_decide_eq_true q))]

def fullTm (D : Dat) (t : Tm) : Full := ⟨t.r0, t.sr, t.c0, t.sc, t.len, valAt D t.coef, 5, entsOf D (tplAt D t.tpl)⟩
noncomputable def Side.full (s : Side) (p : ℕ) : Full := fullTm s.D (s.tm p)

variable (s : Side)

theorem eqTm_eq {a b : Tm} (h : eqTm a b = true) : a = b := by
  simp only [eqTm, and_rec, Nat.beq_eq] at h
  cases a; cases b; simp_all

theorem markK_append (a b : List Tm) : ∀ q m, markK s (a ++ b) q m = markK s b (markK s a q m).1 (markK s a q m).2 := by
  induction a with
  | nil => intros; rfl
  | cons t a ih => intro q m; exact ih _ _

theorem marksK_eq (t : TT) : ∀ q m, marksK s t q m = markK s t.all q m := by
  induction t with
  | e => intros; rfl
  | n w x y i j =>
    intro q m
    rw [TT.all, markK_append, markK_append, ← i, ← j, ← termsK_eq]
    rfl

theorem markK_spec (l : List Tm) : ∀ q m, (markK s l q m).1 = q + l.length ∧ ∃ ps : List ℕ, ps.length = l.length ∧
    (∀ j, (markK s l q m).2.testBit j = (m.testBit j || decide (j ∈ ps))) ∧ (s.n ∉ ps → l = ps.map s.tm) := by
  induction l with
  | nil => intro q m; exact ⟨rfl, [], rfl, fun j => by simp; rfl, fun _ => rfl⟩
  | cons t l ih =>
    intro q m
    let p := @Bool.rec (fun _ => ℕ) s.n (tabK s.back q) (eqTm t (s.tm (tabK s.back q)))
    obtain ⟨e, ps, h1, h2, h3⟩ := ih (q + 1) (m ||| 1 <<< p)
    refine ⟨e.trans (by rw [List.length_cons]; omega), p :: ps, by simp [h1], fun j => (h2 j).trans ?_, fun h => ?_⟩
    · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_assoc]
      simp [eq_comm]
    · rw [List.mem_cons, not_or] at h
      rw [List.map_cons, ← h3 h.2]
      cases c : eqTm t (s.tm (tabK s.back q))
      · exact absurd (by simp only [p, c]) h.1
      · simp only [p, c]; rw [← eqTm_eq c]

theorem Side.perm (h : s.ok = true) : ((List.range s.n).map s.full).Perm s.D.full := by
  have h' : @Bool.rec (fun _ => Bool) false (Nat.beq ((marksK s s.D.terms 0 0).2 + 1) (2 ^ s.n))
    (Nat.beq (marksK s s.D.terms 0 0).1 s.n) = true := h
  rw [and_rec, Nat.beq_eq, Nat.beq_eq, marksK_eq] at h'
  obtain ⟨e, ps, h1, h2, h3⟩ := markK_spec s s.D.terms.all 0 0
  have mem : ∀ j, j ∈ ps ↔ j < s.n := fun j => by
    have := h2 j
    rw [show (markK s s.D.terms.all 0 0).2 = 2 ^ s.n - 1 by omega, Nat.testBit_two_pow_sub_one] at this
    exact Iff.symm (by simpa using this)
  have pm : (List.range s.n).Perm ps := (List.subperm_of_subset List.nodup_range fun j hj =>
    (mem j).2 (List.mem_range.1 hj)).perm_of_length_le (by rw [List.length_range]; omega)
  rw [Dat.full, h3 (by rw [mem]; omega), List.map_map]
  exact pm.map _

end Aggregate.Iop.Fidelity.Kernel
