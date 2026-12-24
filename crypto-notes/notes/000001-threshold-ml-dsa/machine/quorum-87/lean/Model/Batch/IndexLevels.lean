import Model.Batch.Index
import Model.Lighter.Rows87p
/-! The program of a coin: noise and masks of one kit, as relations with integer coefficients on the results of earlier rounds. -/
namespace MM.Index
open Lighter (row87p)

/-- Result number idx of round rnd. The results of round 4 are the bits. -/
structure Ref where
  rnd : Nat
  idx : Nat
  deriving DecidableEq
/-- A linear form with its constant, and a product of two forms. -/
abbrev CF := List (Int × Ref) × Int
abbrev Prd := CF × CF
namespace CF
def cst (c : Int) : CF := ([], c)
def ref (n x : Nat) : CF := ([(1, ⟨n, x⟩)], 0)
def add (a b : CF) : CF := (a.1 ++ b.1, a.2 + b.2)
def smul (w : Int) (a : CF) : CF := (a.1.map fun t => (w * t.1, t.2), w * a.2)
def sum (l : List Nat) (f : Nat → CF) : CF := l.foldr (fun x a => add (f x) a) (cst 0)
end CF
open CF
def bit (i : Nat) : CF := ref 4 i
def per : Nat → Nat
  | 4 => 356 | 5 => 159 | 6 => 187 | 7 => 830 | 8 => 66 | 9 => 30 | 10 => 14 | _ => 0

/-- Monomials, by the set X of their bits: of two bits with their product, and of two groups with the products from place j of round n on. -/
def mon2 (b0 b1 π : CF) (X : Nat) : CF := if X = 0 then cst 1 else if X = 1 then b0 else if X = 2 then b1 else π
def joined (lo hi : Nat → CF) (h w n j X : Nat) : CF :=
  if X / h = 0 then lo (X % h) else if X % h = 0 then hi (X / h) else ref n (j + w * (X % h - 1) + (X / h - 1))
/-- The products of a join: the nonempty sets below h in the outer loop, the w nonempty sets of the upper group in the inner one. -/
def joinP (lo hi : Nat → CF) (h w : Nat) : List Prd :=
  (List.range (h - 1)).flatMap fun x => (List.range w).map fun y => (lo (x + 1), hi (y + 1))
/-- The pair d of the bits from o on, with its product at place j + d of round 5. -/
def pair (o j d : Nat) : Nat → CF := mon2 (bit (o + 2 * d)) (bit (o + 2 * d + 1)) (ref 5 (j + d))
def pairP (o n : Nat) : List Prd := (List.range n).map fun d => (bit (o + 2 * d + 1), bit (o + 2 * d))
def nib (o j d e : Nat) : Nat → CF := joined (pair o j d) (pair o j (d + 1)) 4 3 6 e
def nibP (o j d : Nat) : List Prd := joinP (pair o j d) (pair o j (d + 1)) 4 3
/-- U: the bucket (bits 42 to 49) and digit k (6 bits). -/
def mU : Nat → CF := joined (nib 42 0 0 0) (nib 42 0 2 9) 16 15 7 64
def mD (k : Nat) : Nat → CF := joined (nib (6 * k) (4 + 3 * k) 0 (18 + 9 * k)) (pair (6 * k) (4 + 3 * k) 2) 16 3 7 (289 + 45 * k)
/-- Side s: the word for A from oA s on, its bucket (bits 46 to 49), and digit k (3 bits; bits above 45 are read as 0). -/
def oA (s : Nat) : Nat := 50 + 153 * s
def oR (s : Nat) : Nat := oA s + 119
def mA (s : Nat) : Nat → CF := nib (oA s + 46) (25 + 67 * s) 0 (81 + 53 * s)
def aBit (s t : Nat) : CF := if t < 46 then bit (oA s + t) else cst 0
def mE (s k X : Nat) : CF :=
  if X = 0 then cst 1 else if X = 1 then aBit s (3 * k) else if X = 2 then aBit s (3 * k + 1) else if X = 4 then aBit s (3 * k + 2)
  else if X = 3 then ref 5 (27 + 67 * s + 3 * k) else if X = 5 then ref 5 (28 + 67 * s + 3 * k)
  else if X = 6 then ref 5 (29 + 67 * s + 3 * k) else ref 6 (90 + 53 * s + k)
/-- The top seven bits of the mask r: bit 27 with the pair 14, and the pairs 15 and 16. -/
def rPair (s d : Nat) : Nat → CF := pair (oR s) (75 + 67 * s) d
def one27 (s X : Nat) : CF := if X = 0 then cst 1 else bit (oR s + 27)
def mLow (s : Nat) : Nat → CF := joined (one27 s) (rPair s 14) 2 3 6 (122 + 53 * s)
def mHigh (s : Nat) : Nat → CF := nib (oR s) (75 + 67 * s) 15 (125 + 53 * s)
def mR (s : Nat) : Nat → CF := joined (mLow s) (mHigh s) 8 15 7 (612 + 113 * s)

def pop (n B : Nat) : Nat := ((List.range n).filter B.testBit).length
/-- The indicator of the value j of n bits with the monomials m. -/
def oh (n : Nat) (m : Nat → CF) (j : Nat) : CF :=
  sum ((List.range (2 ^ n)).filter fun B => B &&& j = j) fun B => smul (if (pop n B + pop n j) % 2 = 0 then 1 else -1) (m B)
/-- The cut points of l above the bucket β of width 2^sh, and the place of the cut point in it (0 if none). -/
def base (l : List Nat) (sh β : Nat) : Nat := (l.filter fun x => β < x / 2 ^ sh).length
def cut (l : List Nat) (sh β : Nat) : Nat := ((l.filter fun x => x / 2 ^ sh = β).map (· % 2 ^ sh)).sum
/-- Side 1 reads the complement of U. -/
def flip (s n x : Nat) : Nat := if s = 0 then x else n - 1 - x
/-- The indicator that digit k of the cut point is v. -/
def wU (s k v : Nat) : CF := sum ((List.range 256).filter fun β => cut row87p.F 42 (flip s 256 β) / 64 ^ k % 64 = v) (oh 8 mU)
def wA (s k v : Nat) : CF := sum ((List.range 16).filter fun β => cut row87p.A 46 β / 8 ^ k % 8 = v) (oh 4 (mA s))
/-- lt (e = 0) and eq (e = 1) of one digit with n values, from the indicators w of the bound and d of the digit. -/
def cmpP (n : Nat) (w d : Nat → CF) (e : Nat) : List Prd :=
  (List.range n).map fun v => (w v, if e = 0 then sum (List.range v) d else d v)

/-- One step of Less on segments (lt, eq), the top digit first, with the products from place t of round n on. -/
def pairUp (n : Nat) : Nat → List Prd → List Prd × List Prd
  | _, [] => ([], [])
  | _, [s] => ([], [s])
  | t, [s, s'] => ([(s.2, s'.1)], [(add (ref n t) s.1, cst 0)])
  | t, s :: s' :: rest =>
    let r := pairUp n (t + 2) rest
    ((s.2, s'.1) :: (s.2, s'.2) :: r.1, (add (ref n t) s.1, ref n (t + 1)) :: r.2)
/-- A function g of a digit of two bits. -/
def dig (g : Nat → Int) (m : Nat → CF) : CF :=
  add (cst (g 0)) (add (smul (g 1 - g 0) (m 1)) (add (smul (g 2 - g 0) (m 2)) (smul (g 0 - g 1 - g 2 + g 3) (m 3))))
def segsR (s : Nat) : List Prd := (List.range 17).reverse.map fun d =>
  (dig (fun x => if x < P / 4 ^ d % 4 then 1 else 0) (rPair s d), dig (fun x => if x = P / 4 ^ d % 4 then 1 else 0) (rPair s d))
def segs (n o m : Nat) : List Prd := (List.range m).map fun k => (ref n (o + 2 * k), ref n (o + 2 * k + 1))
/-- The steps of the three comparisons of side s: products and segments. -/
def r6 (s : Nat) := pairUp 6 (106 + 53 * s) (segsR s)
def r7 (s : Nat) := pairUp 7 (604 + 113 * s) (r6 s).2
def r8 (s : Nat) := pairUp 8 (43 + 19 * s) (r7 s).2
def r9 (s : Nat) := pairUp 9 (13 + 15 * s) (r8 s).2
def r10 (s : Nat) := pairUp 10 (6 + 7 * s) (r9 s).2
def a8 (s : Nat) := pairUp 8 (28 + 19 * s) (segs 7 (32 * s) 16)
def a9 (s : Nat) := pairUp 9 (6 + 15 * s) (a8 s).2
def a10 (s : Nat) := pairUp 10 (3 + 7 * s) (a9 s).2
def u9 (s : Nat) := pairUp 9 (15 * s) (segs 8 (14 * s) 7)
def u10 (s : Nat) := pairUp 10 (7 * s) (u9 s).2
def sides (f : Nat → List Prd) : List Prd := f 0 ++ f 1
/-- The relations with one product, in order. -/
def single : Nat → List Prd
  | 5 => pairP 42 4 ++ (List.range 7).flatMap (fun k => pairP (6 * k) 3) ++ sides fun s => pairP (oA s + 46) 2 ++
      (List.range 16).flatMap (fun k => [(mE s k 2, mE s k 1), (mE s k 4, mE s k 1), (mE s k 4, mE s k 2)]) ++ pairP (oR s) 17
  | 6 => nibP 42 0 0 ++ nibP 42 0 2 ++ (List.range 7).flatMap (fun k => nibP (6 * k) (4 + 3 * k) 0) ++ sides fun s =>
      nibP (oA s + 46) (25 + 67 * s) 0 ++ (List.range 16).map (fun k => (mE s k 3, mE s k 4)) ++ (r6 s).1 ++
      joinP (one27 s) (rPair s 14) 2 3 ++ nibP (oR s) (75 + 67 * s) 15
  | 7 => joinP (nib 42 0 0 0) (nib 42 0 2 9) 16 15 ++
      (List.range 7).flatMap (fun k => joinP (nib (6 * k) (4 + 3 * k) 0 (18 + 9 * k)) (pair (6 * k) (4 + 3 * k) 2) 16 3) ++
      sides fun s => (r7 s).1 ++ joinP (mLow s) (mHigh s) 8 15
  | 8 => sides fun s => (a8 s).1 ++ (r8 s).1
  | 9 => sides fun s => (u9 s).1 ++ (a9 s).1 ++ (r9 s).1
  | 10 => sides fun s => (u10 s).1 ++ (a10 s).1 ++ (r10 s).1
  | _ => []
/-- The number of relations with several products at the head of a round. -/
def wide (n : Nat) : Nat := if n = 7 then 64 else if n = 8 then 28 else 0
/-- The products of relation x of round n. -/
def prog (n x : Nat) : List Prd :=
  if n = 7 ∧ x < 64 then cmpP 8 (wA (x / 32) (15 - x % 32 / 2)) (oh 3 (mE (x / 32) (15 - x % 32 / 2))) (x % 2)
  else if n = 8 ∧ x < 28 then cmpP 64 (wU (x / 14) (6 - x % 14 / 2)) (fun v => oh 6 (mD (6 - x % 14 / 2)) (flip (x / 14) 64 v)) (x % 2)
  else [(single n).getD (x - wide n) (cst 0, cst 0)]
def seg (l : List Prd) (k : Nat) : Prd := l.getD k (cst 0, cst 0)
def live (s : Nat) : CF := sum ((List.range 256).filter fun β => flip s 256 β < 152) (oh 8 mU)
def nU (s : Nat) : CF := sum (List.range 256) fun β => smul (base row87p.F 42 (flip s 256 β)) (oh 8 mU β)
def nA (s : Nat) : CF := sum (List.range 16) fun β => smul (base row87p.A 46 β) (oh 4 (mA s) β)
/-- Value x of side s in round 11, as products and a linear part: the bit, noise plus mask, and the cells. -/
def final (s x : Nat) : List Prd × CF :=
  if x = 0 then ([], (seg (r10 s).2 0).1)
  else if x = 1 then
    ([(smul (2 ^ 27) (seg (u10 s).2 0).2, (seg (u10 s).2 1).1), (smul (-2 ^ 23) (seg (a10 s).2 0).2, (seg (a10 s).2 1).1)],
     add (smul (2 ^ 27) (add (add (nU s) (seg (u10 s).2 0).1) (cst (-1))))
      (add (smul (-2 ^ 23) (add (add (nA s) (seg (a10 s).2 0).1) (cst (-15))))
        (add (sum (List.range 69) fun t => smul (2 ^ (t % 23)) (bit (oA s + 50 + t))) (sum (List.range 34) fun t => smul (2 ^ t) (bit (oR s + t))))))
  else ([(live s, oh 7 (mR s) (x - 2)), (cst 0, cst 0)], cst 0)

def Ref.before (r : Ref) (n : Nat) : Bool := r.rnd < n && r.idx < per r.rnd
/-- The form reads only results of rounds before n. -/
def CF.Ok (n : Nat) (a : CF) : Prop := ∀ t ∈ a.1, t.2.before n = true
instance (n : Nat) (a : CF) : Decidable (a.Ok n) := inferInstanceAs (Decidable (∀ t ∈ a.1, _))
theorem before_iff {r : Ref} {n : Nat} (h : r.before n = true) : r.rnd < n ∧ r.idx < per r.rnd ∧ 4 ≤ r.rnd ∧ r.rnd ≤ 10 := by
  simp only [Ref.before, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, h.2, ?_⟩
  have := h.2; unfold per at this; split at this <;> omega
theorem ok_cst (n : Nat) (c : Int) : (cst c).Ok n := fun _ h => nomatch h
theorem ok_add {n : Nat} {a b : CF} (ha : a.Ok n) (hb : b.Ok n) : (add a b).Ok n := fun t h =>
  (List.mem_append.1 h).elim (ha t) (hb t)
theorem ok_smul {n : Nat} {a : CF} (w : Int) (ha : a.Ok n) : (smul w a).Ok n := fun t h => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h; exact ha u hu
theorem ok_sum {n : Nat} {l : List Nat} {f : Nat → CF} (h : ∀ x ∈ l, (f x).Ok n) : (sum l f).Ok n := by
  induction l with
  | nil => exact ok_cst _ _
  | cons x l ih => exact ok_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
theorem ok_oh {n k : Nat} {m : Nat → CF} (h : ∀ B, B < 2 ^ k → (m B).Ok n) (j : Nat) : (oh k m j).Ok n :=
  ok_sum fun B hB => ok_smul _ (h B (List.mem_range.1 (List.mem_filter.1 hB).1))
theorem CF.Ok.mono {n n' : Nat} {a : CF} (h : a.Ok n) (hn : n ≤ n') : a.Ok n' := fun t ht => by
  have := h t ht
  simp only [Ref.before, Bool.and_eq_true, decide_eq_true_eq] at this ⊢; omega
def singleOk (n : Nat) : Bool := (single n).length + wide n == per n && (single n).all fun p => decide (p.1.Ok n ∧ p.2.Ok n)
theorem single_ok : ∀ n, n < 11 → 5 ≤ n → singleOk n = true := by decide +kernel
set_option synthInstance.maxSize 4000 in
theorem mono_ok : (∀ B, B < 2 ^ 8 → (mU B).Ok 8) ∧ (∀ k, k < 7 → ∀ B, B < 2 ^ 6 → (mD k B).Ok 8) ∧ ∀ s, s < 2 →
    (∀ B, B < 2 ^ 4 → (mA s B).Ok 7) ∧ (∀ k, k < 16 → ∀ B, B < 2 ^ 3 → (mE s k B).Ok 7) ∧ (∀ B, B < 2 ^ 7 → (mR s B).Ok 8) ∧
    ∀ k, k < 2 → ((seg (r10 s).2 k).1.Ok 11 ∧ (seg (u10 s).2 k).1.Ok 11 ∧ (seg (u10 s).2 k).2.Ok 11 ∧ (seg (a10 s).2 k).1.Ok 11 ∧
      (seg (a10 s).2 k).2.Ok 11) ∧ (∀ t, t < 69 → (bit (oA s + 50 + t)).Ok 11) ∧ ∀ t, t < 34 → (bit (oR s + t)).Ok 11 := by decide +kernel
theorem ok_cmpP {n m e : Nat} {w d : Nat → CF} (hw : ∀ v, (w v).Ok n) (hd : ∀ v, (d v).Ok n) : ∀ p ∈ cmpP m w d e, p.1.Ok n ∧ p.2.Ok n := by
  intro p hp
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 hp
  refine ⟨hw v, ?_⟩
  split
  · exact ok_sum fun x _ => hd x
  · exact hd v
theorem prog_ok {n x : Nat} (h5 : 5 ≤ n) (h10 : n ≤ 10) : ∀ p ∈ prog n x, p.1.Ok n ∧ p.2.Ok n := by
  obtain ⟨mu, md, ms⟩ := mono_ok
  unfold prog
  split
  · rename_i h; obtain ⟨rfl, h⟩ := h
    have m := ms (x / 32) (by omega)
    exact ok_cmpP (fun _ => ok_sum fun _ _ => ok_oh m.1 _) fun _ => ok_oh (m.2.1 _ (by omega)) _
  split
  · rename_i h; obtain ⟨rfl, h⟩ := h
    exact ok_cmpP (fun _ => ok_sum fun _ _ => ok_oh mu _) fun _ => ok_oh (md _ (by omega)) _
  · intro p hp
    obtain rfl := List.mem_singleton.1 hp
    have o := single_ok n (by omega) h5
    simp only [singleOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at o
    rw [List.getD_eq_getElem?_getD]
    cases e : (single n)[x - wide n]? with
    | none => exact ⟨ok_cst _ _, ok_cst _ _⟩
    | some q => exact o.2 q (List.mem_of_getElem? e)
theorem final_ok {s : Nat} (hs : s < 2) (x : Nat) : (∀ p ∈ (final s x).1, p.1.Ok 11 ∧ p.2.Ok 11) ∧ (final s x).2.Ok 11 := by
  obtain ⟨mu, _, ms⟩ := mono_ok
  obtain ⟨ma, _, mr, k⟩ := ms s hs
  have k0 := k 0 (by omega); have k1 := (k 1 (by omega)).1
  have u : ∀ β, (oh 8 mU β).Ok 11 := fun _ => (ok_oh mu _).mono (by omega)
  unfold final
  split
  · exact ⟨fun _ h => (nomatch h), k0.1.1⟩
  split
  · refine ⟨fun p hp => ?_, ok_add (ok_smul _ (ok_add (ok_add (ok_sum fun _ _ => ok_smul _ (u _)) k0.1.2.1) (ok_cst _ _)))
      (ok_add (ok_smul _ (ok_add (ok_add (ok_sum fun _ _ => ok_smul _ ((ok_oh ma _).mono (by omega))) k0.1.2.2.2.1) (ok_cst _ _)))
        (ok_add (ok_sum fun t h => ok_smul _ (k0.2.1 t (List.mem_range.1 h))) (ok_sum fun t h => ok_smul _ (k0.2.2 t (List.mem_range.1 h)))))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨ok_smul _ k0.1.2.2.1, k1.2.1⟩
    · exact ⟨ok_smul _ k0.1.2.2.2.2, k1.2.2.2.1⟩
  · refine ⟨fun p hp => ?_, ok_cst _ _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨ok_sum fun _ _ => u _, (ok_oh mr _).mono (by omega)⟩
    · exact ⟨ok_cst _ _, ok_cst _ _⟩
/-- The number of products of a relation. -/
theorem prog_len (n x : Nat) : (prog n x).length = if n = 7 ∧ x < 64 then 8 else if n = 8 ∧ x < 28 then 64 else 1 := by
  unfold prog; repeat' split
  all_goals simp [cmpP]
theorem final_len (s x : Nat) : (final s x).1.length = if x = 0 then 0 else 2 := by
  unfold final; repeat' split
  all_goals rfl

namespace Task
variable (T : Task)

/-- The number, among the values opened in round r.rnd, of result r of coin ι: relations with several products stand first. -/
def glob (ι : Nat) (r : Ref) : Nat :=
  match r.rnd with
  | 4 => 3 * T.b + 356 * ι + r.idx
  | 5 => T.b + 159 * ι + r.idx
  | 6 => T.b + 187 * ι + r.idx
  | 7 => if r.idx < 64 then 64 * ι + r.idx else 64 * T.G + 766 * ι + (r.idx - 64)
  | 8 => if r.idx < 28 then 28 * ι + r.idx else 28 * T.G + 38 * ι + (r.idx - 28)
  | n => per n * ι + r.idx

theorem glob_masked {ι : Nat} {r : Ref} (hι : ι < T.G) (h : r.idx < per r.rnd) : T.IsMasked r.rnd (T.glob ι r) := by
  obtain ⟨n, x⟩ := r
  have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by
    simp only [per] at h; split at h <;> omega
  rcases this with e | e | e | e | e | e | e <;> subst e <;>
    simp only [IsMasked, IsZero, glob, per, cnt, zr] at * <;> (try split) <;> omega

/-- The relations of items 1 to 6 of specs/moulin-majority-bytes.md, section 7.4. -/
inductive Rel
  | sm (t p : Nat) | bits (n : Nat) | en (p : Nat) | nonce (p : Nat) | coin (n ι x : Nat) | last (ι c x : Nat)
def Rel.ok (T : Task) : Rel → Prop
  | .sm t p => t < 3 ∧ p < T.b | .bits n => n < 356 * T.G | .en p => p < T.b | .nonce p => p < T.b
  | .coin n ι x => 5 ≤ n ∧ n ≤ 10 ∧ ι < T.G ∧ x < per n | .last ι c x => ι < T.G ∧ c < 2 ∧ x < 124
def Rel.round : Rel → Nat
  | .sm _ _ => 4 | .bits _ => 4 | .en _ => 5 | .nonce _ => 6 | .coin n _ _ => n | .last _ _ _ => 11
/-- Its number among the values that the round opens. -/
def Rel.num (T : Task) : Rel → Nat
  | .sm t p => T.b * t + p | .bits n => 3 * T.b + n | .en p => p | .nonce p => p
  | .coin n ι x => T.glob ι ⟨n, x⟩
  | .last ι c x => if x = 0 then 2 * ι + c else 2 * T.G + 123 * (2 * ι + c) + (x - 1)
theorem sm_lt {t p : Nat} (ht : t < 3) (hp : p < T.b) : T.b * t + p < 3 * T.b := by
  have := divmod_lt hp ht; omega
theorem sm_masked {t p : Nat} (ht : t < 3) (hp : p < T.b) : T.IsMasked 4 (T.b * t + p) := by
  have := T.sm_lt ht hp
  simp only [IsMasked, IsZero, cnt, zr]; omega

theorem rel_cover {n j : Nat} (h4 : 4 ≤ n) (h : j < T.cnt n) : ∃ r : Rel, r.ok T ∧ r.round = n ∧ r.num T = j := by
  rcases T.cnt_cases h with e | e | e | e | e | e | e | e | e <;> subst e <;> simp only [cnt, zr] at h
  · omega
  · by_cases a : j < 3 * T.b
    · have b0 : 0 < T.b := by omega
      exact ⟨.sm (j / T.b) (j % T.b), ⟨div_lt_of_lt_mul' (by omega), Nat.mod_lt _ b0⟩, rfl, Nat.div_add_mod _ _⟩
    · exact ⟨.bits (j - 3 * T.b), by simp only [Rel.ok]; omega, rfl, by simp only [Rel.num]; omega⟩
  · by_cases a : j < T.b
    · exact ⟨.en j, a, rfl, rfl⟩
    · exact ⟨.coin 5 ((j - T.b) / 159) ((j - T.b) % 159), by simp only [Rel.ok, per]; omega, rfl,
        by simp only [Rel.num, glob]; omega⟩
  · by_cases a : j < T.b
    · exact ⟨.nonce j, a, rfl, rfl⟩
    · exact ⟨.coin 6 ((j - T.b) / 187) ((j - T.b) % 187), by simp only [Rel.ok, per]; omega, rfl,
        by simp only [Rel.num, glob]; omega⟩
  · by_cases b : j < 64 * T.G
    · exact ⟨.coin 7 (j / 64) (j % 64), by simp only [Rel.ok, per]; omega, rfl,
        by simp only [Rel.num, glob]; split <;> omega⟩
    · exact ⟨.coin 7 ((j - 64 * T.G) / 766) (64 + (j - 64 * T.G) % 766), by simp only [Rel.ok, per]; omega, rfl,
        by simp only [Rel.num, glob]; split <;> omega⟩
  · by_cases b : j < 28 * T.G
    · exact ⟨.coin 8 (j / 28) (j % 28), by simp only [Rel.ok, per]; omega, rfl,
        by simp only [Rel.num, glob]; split <;> omega⟩
    · exact ⟨.coin 8 ((j - 28 * T.G) / 38) (28 + (j - 28 * T.G) % 38), by simp only [Rel.ok, per]; omega, rfl,
        by simp only [Rel.num, glob]; split <;> omega⟩
  · exact ⟨.coin 9 (j / 30) (j % 30), by simp only [Rel.ok, per]; omega, rfl, by simp only [Rel.num, glob, per]; omega⟩
  · exact ⟨.coin 10 (j / 14) (j % 14), by simp only [Rel.ok, per]; omega, rfl, by simp only [Rel.num, glob, per]; omega⟩
  · by_cases a : j < 2 * T.G
    · exact ⟨.last (j / 2) (j % 2) 0, by simp only [Rel.ok]; omega, rfl, by simp only [Rel.num]; simp; omega⟩
    · exact ⟨.last ((j - 2 * T.G) / 123 / 2) ((j - 2 * T.G) / 123 % 2) (1 + (j - 2 * T.G) % 123),
        by simp only [Rel.ok]; omega, rfl, by simp only [Rel.num]; split <;> omega⟩

theorem glob_inj {n ι x ι' x' : Nat} (h5 : 5 ≤ n) (hι : ι < T.G) (hι' : ι' < T.G) (hx : x < per n) (hx' : x' < per n)
    (e : T.glob ι ⟨n, x⟩ = T.glob ι' ⟨n, x'⟩) : ι = ι' ∧ x = x' := by
  have : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by
    simp only [per] at hx; split at hx <;> omega
  rcases this with a | a | a | a | a | a <;> subst a <;> simp only [glob, per] at * <;> (repeat' split at e) <;> omega

theorem rel_inj {r r' : Rel} (h : r.ok T) (h' : r'.ok T) (e1 : r.round = r'.round) (e2 : r.num T = r'.num T) : r = r' := by
  cases r <;> cases r' <;> simp only [Rel.ok, Rel.round, Rel.num] at * <;>
    first
    | omega
    | (congr 1; omega)
    | (have := divmod_inj h.2 h'.2 e2; congr 1 <;> omega)
    | (have := T.sm_lt h.1 h.2; omega)
    | (have := T.sm_lt h'.1 h'.2; omega)
    | (subst e1; have := T.glob_inj h.1 h.2.2.1 h'.2.2.1 h.2.2.2 h'.2.2.2 e2; congr 1 <;> omega)
    | (subst e1; simp only [glob] at e2; omega)
    | ((repeat' split at e2) <;> (congr 1 <;> omega))

end Task
end MM.Index
