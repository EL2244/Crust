import Proof.Dsa.Calls
/-! # Checker rules for the calls of a signing attempt -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top
open Spec.Keccak (little sponge)
variable [π : Perm]

variable (T : Target) (P : Params) (cm : List Nat → Common)

def sizes (tag : List Nat) : List Nat := (@table Spec.Keccak.onLanes T P cm tag).sig.outSizes

def partAt (args : List Arg) (j : Nat) : Str := match args.getD j default with | .part l => l | _ => []
def ixAtom (args : List Arg) (j : Nat) : Nat := match args.getD j default with | .at _ ix _ _ => atomOf ix | _ => 0
def ixStr (args : List Arg) (j : Nat) : Str := match args.getD j default with | .at l _ _ _ => l | _ => []

def callAny (s : S) (a : Nat) : List Nat × List Arg :=
  match s.ext a with
  | some (.inr (.call t args)) => (t, args)
  | _ => ([], [])

/-- x is result j of a call with this tag, whose arguments begin with xs. -/
def made1 (s : S) (tag : List Nat) (j : Nat) (x : Str) (xs : List Str) : Bool :=
  x == outAt (sizes T P cm tag) (atomOf x) j && xs.all Str.solid &&
    (callAt s (atomOf x) tag).any fun args => args.take xs.length == xs.map .part

def entrySeed (key : Str) (r c : Nat) : Str := (sub key 0 32 ++ const c 1 ++ const r 1).norm
def rowList (rows : Nat → Nat → Str) : List Str := (List.range (P.l * P.k)).map fun n => rows (n / P.l) (n % P.l)

def rowsOk (s : S) (key : Str) (rows : Nat → Nat → Str) : Bool :=
  knows s .rows (key :: rowList P rows) ||
    (List.range P.k).all fun r => (List.range P.l).all fun c => entryOk s 0 (rows r c) (entrySeed key r c)

def shortAt (sk : Str) (n : Nat) : Str := sub sk (128 + sBytes P.η * n) (sBytes P.η)

def inRangeOk (s : S) (sk : Str) : Bool :=
  knows s .inr [sk] || (List.range (P.l + P.k)).all fun n => s.known.any fun
    | (.zero x, true) => made1 T P cm s [106] 1 x [shortAt P sk n]
    | _ => false

def keep (s : S) (op : Op) (xs : List Str) : S := if knows s op xs then s else learn s op xs

/-- The counter of this attempt. -/
def counter (s : S) : Str × Nat := (recall s fun | .rej c, xs => some (strAt xs 3, c) | _, _ => none).getD (const 0 8, 0)

/-- ct is the commitment hash c̃ of an attempt. -/
def commit (s : S) (ct : Str) : Option S :=
  let n := w1Bytes P
  let msg := absorbed s 20 (atom (atomOf ct) 200)
  let μ := sub msg 0 64
  let w1 (i : Nat) := sub msg (64 + n * i) n
  let args (i : Nat) := (callAny s (atomOf (w1 i))).2
  let rows (i c : Nat) := partAt (args i) c
  let hat (j : Nat) := partAt (args 0) (P.l + j)
  let mask (j : Nat) := partAt (callAny s (atomOf (hat j))).2 0
  let low (i : Nat) := outAt (sizes T P cm [108]) (atomOf (w1 i)) 1
  let ρ := sub (base s (mask 0)) 0 64
  let sk := (recall s fun | .inr, xs => some (strAt xs 0) | _, _ => none).getD
    (match factOf s (rows 0 0) 1024 with | some (_, [m]) => atom (atomOf m) (skBytes P) | _ => [])
  let κ := counter s
  let xs := [sk, μ, ρ, κ.1, ct] ++ (upTo P.l mask ++ (upTo P.k w1 ++ upTo P.k low))
  if xs.all (good s) && (rowList P rows).all (good s) && rowsOk P s sk rows && inRangeOk T P cm s sk && ct.len == P.lam / 4 &&
      streams s 136 (μ ++ (List.range P.k).flatMap w1).norm ct 0 &&
      (List.range P.l).all (fun j => (mask j).len == zBytes P.γ1 && maskIs s ρ κ.1 (κ.2 + j) (mask j) &&
        made1 T P cm s [107] 0 (hat j) [mask j]) &&
      (List.range P.k).all fun i => (args i).length == 2 * P.l && made1 T P cm s [108] 0 (w1 i) (upTo P.l (rows i) ++ upTo P.l hat) then
    some (learn (keep (keep s .rows (sk :: rowList P rows)) .inr [sk]) (.com κ.2) xs)
  else none

/-- The pointers from argument j on point into the window of entry n of s₁, s₂. -/
def windowed (s : S) (sk : Str) (o n j : Nat) (args : List Arg) : Bool :=
  let w := ixStr args j
  args.drop j == ats P.τ w o 1 T.termSize && Nat.ble (512 + T.termSize) w.len && made1 T P cm s [106] 0 w [shortAt P sk n]

def lowOk (s : S) (xs : List Str) (o i a : Nat) : Bool :=
  let c := callAny s a
  c.1 == [109, c.1.getD 1 0] && Nat.blt i P.k && c.2.take 1 == [.part (strAt xs (5 + P.l + P.k + i))] &&
    windowed T P cm s (strAt xs 0) o (P.l + i) 1 c.2

def zOk (s : S) (xs : List Str) (o j a : Nat) : Bool :=
  let c := callAny s a
  c.1 == [110, c.1.getD 1 0] && Nat.blt j P.l && c.2.take 1 == [.part (strAt xs (5 + j))] && Nat.ble 2 c.2.length &&
    windowed T P cm s (strAt xs 0) o j 2 c.2

def hintOk (s : S) (xs : List Str) (o i a : Nat) : Bool :=
  let c := callAny s a
  let low := partAt c.2 0
  let t := ixStr c.2 2
  c.1 == [112, c.1.getD 1 0] && c.2 == [low, strAt xs (5 + P.l + i)].map .part ++ ats P.τ t o 2 512 &&
    low == outAt [1024, 8] (atomOf low) 0 && lowOk T P cm s xs o i (atomOf low) &&
    made1 T P cm s [111] 0 t [sub (strAt xs 0) (128 + sBytes P.η * (P.l + P.k) + 416 * i) 416]

/-- The words that were added up, last first. -/
def summands (s : S) : Nat → Str → Option (List Str)
  | 0, x => if x = const 0 8 then some [] else none
  | n + 1, x => match binOf s x with
    | some (.add, t, y, z) => if isU64 t then (summands s n y).map (z :: ·) else none
    | _ => none

/-- x is the sum of the values returned by the hint calls, and w is ω; the result gives the calls. -/
def counted (s : S) (xs : List Str) (o : Nat) (w x : Str) : Option (Nat → Nat) :=
  (summands s P.k x).bind fun l =>
    let a (i : Nat) := atomOf (strAt l.reverse i)
    if w == const P.ω 8 && l.reverse == upTo P.k (fun i => outAt [32, 8] (a i) 1) &&
      (List.range P.k).all fun i => hintOk T P cm s xs o i (a i) then some a else none

def current (s : S) : Option (Nat × List Str) := recall s fun | .com c, xs => some (c, xs) | _, _ => none

def head4 (xs : List Str) : List Str := [strAt xs 0, strAt xs 1, strAt xs 2, strAt xs 3]

def earlier (s : S) (c : Nat) (xs : List Str) : Bool := knows s (.rej c) (head4 xs) || (strAt xs 3 == const 0 8 && c == 0)

/-- The atom with the offsets of this attempt. -/
def offsAtom (s : S) (xs : List Str) : Option Nat :=
  (s.rev.findSome? fun | (a, .ext (.inr (.fact (.offs _) _ _))) => some a | _ => none).filter fun o => offsFor s o == some (strAt xs 4)

/-- The attempt is rejected: the fact that follows. -/
def refusal (s : S) : Option (Nat × List Str) :=
  (current s).bind fun (c, xs) => (offsAtom s xs).bind fun o =>
    match s.known with
    | (.zero x, false) :: _ =>
      let a := atomOf x
      let f := (callAny s a).1.getD 1 0 / 832
      if xs.all Str.solid && earlier s c xs && ((x == outAt [1024, 8] a 1 && lowOk T P cm s xs o (f - P.l) a) ||
        (x == outAt [zBytes P.γ1, 8] a 1 && zOk T P cm s xs o f a)) then some (c + P.l, head4 xs) else none
    | (.lt w x, true) :: _ =>
      if xs.all Str.solid && earlier s c xs && (counted T P cm s xs o w x).isSome then some (c + P.l, head4 xs) else none
    | _ => none

def isZero (s : S) (x : Str) : Bool := look (.zero x) s.known == some true

/-- The attempt is accepted, and bits are its hints. -/
def acceptance (s : S) (bits : Str) : Option S :=
  (current s).bind fun (c, xs) => (offsAtom s xs).bind fun o =>
    (s.known.findSome? fun | (.lt w x, false) => counted T P cm s xs o w x | _ => none).bind fun a =>
      let zs := (s.known.filterMap fun | (.zero x, true) => if (callAny s (atomOf x)).1.head? = some 110 then some (atomOf x) else none | _ => none)
      let z (j : Nat) := zs.getD (P.l - 1 - j) 0
      let ys := [strAt xs 0, strAt xs 1, strAt xs 2, strAt xs 4 ++ (List.range P.l).flatMap fun j => outAt [zBytes P.γ1, 8] (z j) 0, bits]
      if xs.all Str.solid && ys.all (good s) && earlier s c xs && bits.len == 32 * P.k &&
        (List.range P.k).all (fun i => sub bits (32 * i) 32 == outAt [32, 8] (a i) 0 &&
          isZero s (outAt [1024, 8] (atomOf (partAt (callAny s (a i)).2 0)) 1)) &&
        (List.range P.l).all fun j => zOk T P cm s xs o j (z j) && isZero s (outAt [zBytes P.γ1, 8] (z j) 1)
      then some (learn s .good ys) else none

variable {T P cm} {s : S} {τ : List Bytes}

abbrev Fine (T P cm) (τ : List Bytes) (s : S) := Ok T P (table T P cm) τ s

variable {π}

theorem all_range {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true) {i : Nat} (hi : i < n) : p i = true :=
  List.all_eq_true.1 h i (List.mem_range.2 hi)

theorem callAny_ok (h : Fine T P cm τ s) {a tag} (e : (callAny s a).1 = tag) (ne : tag ≠ []) :
    ∃ i o, Args τ (callAny s a).2 i ∧ (table T P cm tag).post i o ∧ ∀ j, (outAt (sizes T P cm tag) a j).bytes τ = o[j]! := by
  have : callAt s a tag = some (callAny s a).2 := by
    unfold callAny at e ⊢; unfold callAt
    split at e <;> cases e
    · simp [*]
    · exact (ne rfl).elim
  obtain ⟨-, i, o, x, y, -, z⟩ := callAt_ok h this
  rw [table_sig] at z
  exact ⟨i, o, x, y, z⟩

theorem made1_ok (h : Fine T P cm τ s) {tag j x xs} (e : made1 T P cm s tag j x xs = true) : x.solid = true ∧ x.len = (sizes T P cm tag).getD j 0 ∧
    ∃ r o, (table T P cm tag).post (vals τ xs ++ r) o ∧ x.bytes τ = o[j]! ∧ (∀ j, (outAt (sizes T P cm tag) (atomOf x) j).bytes τ = o[j]!) ∧
      ((callAny s (atomOf x)).2.length = xs.length → r = []) := by
  simp only [made1, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at e
  obtain ⟨⟨e1, e2⟩, args, e3, e4⟩ := e
  obtain ⟨-, i, o, k, p, -, z⟩ := callAt_ok h e3
  rw [table_sig] at z
  rw [← List.take_append_drop xs.length args, e4] at k
  obtain ⟨r, rfl, k'⟩ := args_front k e2
  refine ⟨by rw [e1]; rfl, by rw [e1]; simp [outAt, Str.len, Piece.len], r, o, p, by rw [← z j, e1]; rfl, z, fun l => ?_⟩
  have : (callAny s (atomOf x)).2 = args := by
    unfold callAt at e3; unfold callAny
    split at e3
    · rename_i q; split at e3 <;> cases e3; rw [q]
    · cases e3
  rw [List.drop_of_length_le (by rw [← this, l])] at k'
  cases r with
  | nil => rfl
  | cons => exact k'.elim

theorem vals_upTo (n : Nat) (f : Nat → Str) : vals τ (upTo n f) = upTo n fun i => (f i).bytes τ := by simp [vals, upTo]
theorem vals_append (a b : List Str) : vals τ (a ++ b) = vals τ a ++ vals τ b := List.map_append
theorem upTo_at {α : Type} [Inhabited α] {n i : Nat} (f : Nat → α) (r : List α) (h : i < n) : (upTo n f ++ r)[i]! = f i := by
  simp [upTo, List.getElem?_append_left, h]
theorem upTo_after {α : Type} [Inhabited α] (n i : Nat) (f : Nat → α) (r : List α) : (upTo n f ++ r)[n + i]! = r[i]! := by
  simp [upTo, List.getElem?_append_right]

theorem five {a b c d e : Str} (r : List Bytes) (j : Nat) : (vals τ [a, b, c, d, e] ++ r)[5 + j]! = r[j]! := by
  rw [Nat.add_comm]; rfl

theorem layout (a b c d e : Str) (l k : Nat) (f g h : Nat → Str) :
    let v := vals τ ([a, b, c, d, e] ++ (upTo l f ++ (upTo k g ++ upTo k h)))
    (∀ j < l, v[5 + j]! = (f j).bytes τ) ∧ ∀ i < k, v[5 + l + i]! = (g i).bytes τ ∧ v[5 + l + k + i]! = (h i).bytes τ := by
  simp only [vals_append (τ := τ) [a, b, c, d, e], Nat.add_assoc, five]
  simp only [vals_append, vals_upTo, upTo_after]
  exact ⟨fun j hj => upTo_at _ _ hj, fun i hi => ⟨upTo_at _ _ hi, by simpa using upTo_at (fun i => (h i).bytes τ) [] hi⟩⟩

theorem rows_at {key : Str} {rows : Nat → Nat → Str} {r c : Nat} (hr : r < P.k) (hc : c < P.l) :
    (vals τ (key :: rowList P rows))[1 + P.l * r + c]! = (rows r c).bytes τ := by
  have : P.l * r + c < P.l * P.k := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr)
  rw [vals_at, Nat.add_assoc, Nat.add_comm 1]
  simp [strAt, rowList, this, Nat.mul_add_div (show 0 < P.l by omega), Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]

theorem seed_bytes (key : Str) (r c : Nat) :
    (entrySeed key r c).bytes τ = part (key.bytes τ) 0 32 ++ integerToBytes c 1 ++ integerToBytes r 1 := by
  rw [entrySeed, bytes_norm, bytes_append, bytes_append, bytes_sub, bytes_const, bytes_const]

theorem rowsOk_ok (h : Fine T P cm τ s) {key rows} (e : rowsOk P s key rows = true) :
    ∀ r < P.k, ∀ c < P.l, Entry (part (key.bytes τ) 0 32) r c ((rows r c).bytes τ) := fun r hr c hc => by
  rcases Bool.or_eq_true_iff.1 e with e | e
  · exact rows_at hr hc ▸ knows_ok h e r hr c hc
  · obtain ⟨-, n, a, b, f, le⟩ := entryOk_ok h (all_range (all_range e hr) hc)
    rw [seed_bytes, show n = 3 * (n / 3) by omega] at b f
    exact entry_of b f (by omega)

theorem window_status (h : Fine T P cm τ s) {x sk n} (e : made1 T P cm s [106] 1 x [shortAt P sk n] = true) :
    x.nat τ = 0 ↔ Below (P.η + 1) (shortOf P (sk.bytes τ) n) := by
  obtain ⟨-, -, r, o, p, q, -⟩ := made1_ok h e
  rw [Str.nat, q, shortOf, ← bytes_sub]; exact p.1

theorem inRangeOk_ok (h : Fine T P cm τ s) {sk} (e : inRangeOk T P cm s sk = true) : InRange P (sk.bytes τ) := by
  rcases Bool.or_eq_true_iff.1 e with e | e
  · exact knows_ok h e
  · intro n hn
    obtain ⟨c, hc, e⟩ := List.any_eq_true.1 (all_range e hn)
    split at e
    · exact (window_status h e).1 ((h.known _ hc).2.2 rfl)
    · cases e

theorem goods (h : Fine T P cm τ s) {xs : List Str} (e : xs.all (good s) = true) : xs.all (·.below τ.length) = true :=
  List.all_eq_true.2 fun x hx => (good_ok h (List.all_eq_true.1 e x hx)).2

theorem keep_ok (h : Fine T P cm τ s) {op xs} (b : xs.all (·.below τ.length) = true) (m : op.Mean T P (vals τ xs) [] []) :
    Fine T P cm τ (keep s op xs) := by unfold keep; split; exact h; exact learn_ok h b m

theorem commit_ok (h : Fine T P cm τ s) {ct s'} (e : commit T P cm s ct = some s') : Fine T P cm τ s' := by
  simp only [commit, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, beq_iff_eq] at e
  generalize absorbed s 20 (atom (atomOf ct) 200) = msg at e
  generalize hw : (fun i => sub msg (64 + w1Bytes P * i) (w1Bytes P)) = w1 at e
  simp only [show ∀ i, sub msg (64 + w1Bytes P * i) (w1Bytes P) = w1 i from fun i => congrFun hw i] at e
  generalize hh : (fun j => partAt (callAny s (atomOf (w1 0))).2 (P.l + j)) = hat at e
  simp only [show ∀ j, partAt (callAny s (atomOf (w1 0))).2 (P.l + j) = hat j from fun i => congrFun hh i] at e
  generalize hm : (fun j => partAt (callAny s (atomOf (hat j))).2 0) = mask at e
  simp only [show ∀ j, partAt (callAny s (atomOf (hat j))).2 0 = mask j from fun i => congrFun hm i] at e
  generalize Option.getD _ _ = sk at e
  generalize counter s = κ at e
  generalize sub (base s (mask 0)) 0 64 = ρ at e
  generalize sub msg 0 64 = μ at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, r⟩, ir⟩, lc⟩, st⟩, ms⟩, cs⟩, rfl⟩ := e
  have b1 := goods h g1
  have bk : sk.below τ.length = true := List.all_eq_true.1 b1 sk (by simp)
  have r := rowsOk_ok h r
  have ir := inRangeOk_ok h ir
  have hats : ∀ j < P.l, T.Hat ((hat j).bytes τ) (bitUnpack ((mask j).bytes τ) (P.γ1 - 1) P.γ1) := fun j hj => by
    have := all_range ms hj
    simp only [Bool.and_eq_true] at this
    obtain ⟨-, -, _, _, p, q, -⟩ := made1_ok h this.2
    rw [q]; exact p
  refine learn_ok (keep_ok (op := .inr) (xs := [sk]) (keep_ok (op := .rows) h (by simpa [bk] using goods h g2) fun i hi c hc => by
      rw [rows_at hi hc]; exact r i hi c hc) (by simp [bk]) ir) b1
    ⟨⟨fun i c => (partAt (callAny s (atomOf (w1 i))).2 c).bytes τ, fun j => (mask j).bytes τ, fun j => (hat j).bytes τ,
      fun i => (w1 i).bytes τ, fun i => (outAt (sizes T P cm [108]) (atomOf (w1 i)) 1).bytes τ, ir, r, fun j hj => ?_, hats, fun i hi => ?_⟩,
      ?_, fun j hj => ?_, fun i hi => ?_⟩
  · have := all_range ms hj
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    rw [maskIs_ok h this.1.2, this.1.1, Nat.add_assoc]; rfl
  · have := all_range cs hi
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨-, -, t, o, p, q, q', z⟩ := made1_ok h this.2
    rw [z (by simp [this.1, upTo]; omega), vals_append, vals_upTo, vals_upTo] at p
    rw [q, q' 1]
    exact p ⟨_, (row_of [] (fun c hc => (r i hi c hc).2.1) hats).1⟩
  · have := hashes_ok h st
    rw [bytes_norm, bytes_append, bytes_flat, lc] at this; exact this
  · exact (layout ..).1 j hj
  · have := (layout (τ := τ) sk μ ρ κ.1 ct P.l P.k mask w1 fun i => outAt (sizes T P cm [108]) (atomOf (w1 i)) 1).2 i hi
    dsimp only at this ⊢
    rw [this.1, this.2]
    exact ⟨rfl, rfl⟩

end PQ.Dsa
