import Proof.Dsa.Rules
/-! # What is checked at the leaves of a tree -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top
open Spec.Keccak (little)
variable [π : Perm]

variable (T : Target) (P : Params) (cm : List Nat → Common)

def Signs (sk μ rnd σ : Bytes) (status : Nat) : Prop := status = 1 ∧ InRange P sk ∧ signMu P sk μ rnd = some σ
def Verifies (pk μ σ : Bytes) (status : Nat) : Prop := Returns P (verifyMu P pk μ σ) pk σ status

/-- The condition has this value, if the simple ones have those that f accepts. -/
def impl (f : Cond N → Bool → Bool) : Cond N → Bool → Bool
  | .tt, v => v
  | .not c, v => impl f c (!v)
  | .and a b, true => impl f a true && impl f b true
  | .and a b, false => impl f a false || impl f b false
  | c, v => f c v

def refuted (f : Cond N → Bool → Bool) (s : S) : Bool := s.known.any fun e => impl f e.1 (!e.2)

def given (s : S) (c : Cond N) (v : Bool) : S := { s with known := assume c v s.known }

def verdict (f : Cond N → Bool → Bool) (yes : S → Bool) (s : S) (st : Str) : Bool :=
  good s st && ((s.value st == some 0 && refuted f s) ||
    ((s.zero st).2 && yes (given s (s.zero st).1 false) && (s.value st == some 1 || impl f (s.zero st).1 false)))

def filled (s : S) (kind n : Nat) (seeds : List Str) : Cond N → Bool → Bool
  | .eq c d, true => d == c256 && match factOf s c 8 with
    | some (.cnt k m, [x]) => k == kind && m == n && seeds.contains x
    | _ => false
  | _, _ => false

def fullA (s : S) (key : Str) := filled s 0 1008 ((List.range P.k).flatMap fun r => (List.range P.l).map (entrySeed key r))
def shortSeed (ρ : Str) (n : Nat) : Str := (ρ ++ const n 2).norm
def fullS (s : S) (ρ : Str) := filled s P.η 544 ((List.range (P.l + P.k)).map (shortSeed ρ))

def inR (s : S) (sk : Str) : Cond N → Bool → Bool
  | .zero x, true => (List.range (P.l + P.k)).any fun n => made1 T P cm s [106] 1 x [shortAt P sk n]
  | _, _ => false

def either (f g : Cond N → Bool → Bool) (c : Cond N) (v : Bool) : Bool := f c v || g c v

def flat (n : Nat) (f : Nat → Str) : Str := (List.range n).flatMap f

/-! ## Keys -/

def making (s : S) (x pk sk : Str) : Bool :=
  let t1 (i : Nat) := sub pk (32 + 320 * i) 320
  let t0 (i : Nat) := outAt (sizes T P cm [105]) (atomOf (t1 i)) 1
  let args (i : Nat) := (callAny s (atomOf (t1 i))).2
  let rows (i c : Nat) := partAt (args i) c
  let hat (j : Nat) := partAt (args 0) (P.l + j)
  let packed (n : Nat) := shortAt P sk n
  let short (n : Nat) := partAt (callAny s (atomOf (packed n))).2 0
  let tr := sub sk 64 64
  rowsOk P s x rows && tr.len == 64 && streams s 136 pk tr 0 && pk == (sub x 0 32 ++ flat P.k t1).norm &&
    sk == (sub x 0 32 ++ sub x 96 32 ++ tr ++ flat (P.l + P.k) packed ++ flat P.k t0).norm &&
    (List.range (P.l + P.k)).all (fun n => entryOk s P.η (short n) (shortSeed (sub x 32 64) n) && made1 T P cm s [103] 0 (packed n) [short n]) &&
    (List.range P.l).all (fun j => made1 T P cm s [104] 0 (hat j) [short j]) &&
    (List.range P.k).all fun i => (args i).length == 2 * P.l + 2 &&
      made1 T P cm s [105] 0 (t1 i) (upTo P.l (rows i) ++ upTo P.l hat ++ [short (P.l + i)])

def generated (s : S) (ξ pk sk st : Str) : Bool :=
  let seed := (ξ ++ const P.k 1 ++ const P.l 1).norm
  let x := (s.xof 136 seed 128).1
  x.len == 128 && streams s 136 seed x 0 && (s.value st == some 1 || sk == const 0 (skBytes P)) && verdict (either (fullA P s x) (fullS P s (sub x 32 64))) (making T P cm · x pk sk) s st

def rowsIn (o : List Str) (r c : Nat) : Str := strAt o (1 + P.l * r + c)
def t0At (sk : Str) (r : Nat) : Str := sub sk (128 + sBytes P.η * (P.l + P.k) + 416 * r) 416

def signer (s : S) (sk : Str) (o : List Str) : Bool :=
  sk.len == skBytes P && strAt o 0 == sub sk 32 96 && rowsOk P s sk (rowsIn P o) && inRangeOk T P cm s sk &&
    (List.range (P.l + P.k)).all (fun n => made1 T P cm s [106] 0 (strAt o (1 + P.l * P.k + n)) [shortAt P sk n]) &&
    (List.range P.k).all fun r => made1 T P cm s [111] 0 (strAt o (1 + P.l * P.k + (P.l + P.k) + r)) [t0At P sk r]

def verifier (s : S) (pk : Str) (o : List Str) : Bool :=
  pk.len == pkBytes P && (strAt o 0).len == 64 && streams s 136 pk (strAt o 0) 0 && rowsOk P s pk (rowsIn P o) &&
    (List.range P.k).all fun r => made1 T P cm s [114] 0 (strAt o (1 + P.l * P.k + r)) [sub pk (32 + 320 * r) 320]

/-! ## The message representative -/

def isMuIn (s : S) (trOk : Str → Bool) (domain : Str) (ctx text : Nat) (μ : Str) : Bool :=
  let m := base s μ
  let args := (callAny s (atomOf m)).2
  let a := s.absorb m []
  good s m && good s μ && m == outAt [200] (atomOf m) 0 && (callAny s (atomOf m)).1 == [120] && trOk (partAt args 0) && (partAt args 0).solid &&
    (partAt args 3).solid && (partAt args 3).len == 8 && isLength s (partAt args 3) ctx &&
    args == [.part (partAt args 0), .part domain, .whole ctx, .part (partAt args 3), .whole text, .part (partAt args 5)] &&
    (a.2.squeeze 136 a.1 64).1 == μ

def isMu (s : S) (trOk : Str → Bool) := isMuIn s trOk (const 0 8)

/-! ## Signing -/

def context (s : S) (sk rnd : Str) (muOk : Str → Bool) (xs : List Str) : Bool :=
  strAt xs 0 == sk && muOk (strAt xs 1) && (strAt xs 2).len == 64 && streams s 136 (sub sk 32 32 ++ rnd ++ strAt xs 1).norm (strAt xs 2) 0 &&
    (recall s fun | .rows, ys => if strAt ys 0 = sk then some () else none | _, _ => none).isSome

def signed (s : S) (sk rnd : Str) (muOk : Str → Bool) (σ st : Str) : Bool :=
  (recall s fun | .good, xs => some xs | _, _ => none).any fun xs =>
    let y := sub σ (strAt xs 3).len (P.ω + P.k)
    context s sk rnd muOk xs && inRangeOk T P cm s sk && st == const 1 8 && σ == (strAt xs 3 ++ y).norm && made1 T P cm s [118] 0 y [strAt xs 4]

def gaveUp (s : S) (sk rnd : Str) (muOk : Str → Bool) : Bool :=
  ((current s).any fun (c, xs) => context s sk rnd muOk xs && earlier s c xs && look (chal 272 (strAt xs 4)) s.known == some false) ||
  (lastRej s).any fun (c, xs) => context s sk rnd muOk xs && Nat.blt c 1000 && s.known.any fun
    | (.lt y d, false) => let r := lin s 80 y
      d == cLimit && y.len == 8 && r.2 * P.l == c && knows s .link [r.1, strAt xs 3]
    | _ => false

def refusing (s : S) (sk rnd : Str) (muOk : Str → Bool) : Bool :=
  gaveUp P s sk rnd muOk || refuted (either (inR T P cm s sk) (fullA P s sk)) s

/-! ## Verification -/

def zAt (σ : Str) (j : Nat) : Str := sub σ (P.lam / 4 + zBytes P.γ1 * j) (zBytes P.γ1)
def hintsAt (σ : Str) : Str := sub σ (P.lam / 4 + P.l * zBytes P.γ1) (P.ω + P.k)

def valid (s : S) (pk σ : Str) : Cond N → Bool → Bool
  | .zero x, true => (List.range P.l).any fun j => made1 T P cm s [113] 1 x [zAt P σ j]
  | .zero x, false => σ.len == sigBytes P && made1 T P cm s [119] 1 x [hintsAt P σ]
  | .sat (.inr (.fact (.chal 272) [c] [])), true => c == sub σ 0 (P.lam / 4)
  | c, v => fullA P s pk c v

/-- ct is the hash that verification compares with c̃. -/
def checking (s : S) (pk σ : Str) (muOk : Str → Bool) (ct : Str) : Bool :=
  let n := w1Bytes P
  let msg := absorbed s 20 (atom (atomOf ct) 200)
  let μ := sub msg 0 64
  let w1 (i : Nat) := sub msg (64 + n * i) n
  let args (i : Nat) := callAny s (atomOf (w1 i))
  let mask (i : Nat) := partAt (args i).2 0
  let rows (i c : Nat) := partAt (args i).2 (1 + c)
  let hat (j : Nat) := partAt (args 0).2 (1 + P.l + j)
  let c := partAt (args 0).2 (1 + 2 * P.l)
  let t1 (i : Nat) := partAt (args i).2 (2 + 2 * P.l)
  let terms := partAt (callAny s (atomOf c)).2 0
  let o := atomOf (partAt (callAny s (atomOf terms)).2 0)
  let u := outAt (sizes T P cm [119]) (atomOf (mask 0)) 0
  muOk μ && ct.len == P.lam / 4 && σ.len == sigBytes P && streams s 136 (μ ++ flat P.k w1).norm ct 0 && rowsOk P s pk rows &&
    offsFor s o == some (sub σ 0 (P.lam / 4)) && made1 T P cm s [117] 0 terms [sub (atom o 128) 0 (2 * P.τ)] && made1 T P cm s [115] 0 c [terms] &&
    made1 T P cm s [119] 0 u [hintsAt P σ] && look (.zero (outAt (sizes T P cm [119]) (atomOf u) 1)) s.known == some false &&
    (List.range P.l).all (fun j => made1 T P cm s [113] 0 (hat j) [zAt P σ j] && isZero s (outAt (sizes T P cm [113]) (atomOf (hat j)) 1)) &&
    (List.range P.k).all fun i => mask i == sub u (32 * i) 32 && made1 T P cm s [114] 0 (t1 i) [sub pk (32 + 320 * i) 320] &&
      (args i).2.length == 2 * P.l + 3 &&
      made1 T P cm s [116, (args i).1.getD 1 0] 0 (w1 i) (mask i :: (upTo P.l (rows i) ++ upTo P.l hat ++ [c, t1 i]))

/-- The comparison among the conditions, and the others. -/
def compared : Cond N → Option (Str × Str × Cond N)
  | .same x y => some (x, y, .tt)
  | .and a b => match compared a with
    | some r => some (r.1, r.2.1, .and r.2.2 b)
    | none => (compared b).map fun r => (r.1, r.2.1, .and a r.2.2)
  | _ => none

def verified (s : S) (pk σ : Str) (muOk : Str → Bool) (st : Str) : Bool :=
  good s st && ((s.value st == some 0 && refuted (valid T P cm s pk σ) s) ||
    ((s.zero st).2 && (compared (s.zero st).1.neg).any fun r =>
      r.2.1 == sub σ 0 (P.lam / 4) && impl (valid T P cm s pk σ) r.2.2 true && checking T P cm (given s r.2.2 true) pk σ muOk r.1))

variable {T P cm} {s : S} {τ : List Bytes}

def Tells (T : Target) (P : Params) (cm : List Nat → Common) (τ : List Bytes) (f : Cond N → Bool → Bool) : Prop :=
  ∀ c v, f c v = true → (c.Holds (sem T P (table T P cm)).sponge τ ↔ v = true)

variable {π}

theorem impl_ok {f} (k : Tells T P cm τ f) : Tells T P cm τ (impl f) := fun c v e => by
  fun_induction impl f c v with
  | case1 => simp [Cond.Holds, e]
  | case2 c v ih => have := ih e; cases v <;> simp_all [Cond.Holds]
  | case3 a b i1 i2 => simp only [Bool.and_eq_true] at e; simp [Cond.Holds, i1 e.1, i2 e.2]
  | case4 a b i1 i2 => rcases Bool.or_eq_true_iff.1 e with e | e <;> simp [Cond.Holds, *]
  | case5 => exact k _ _ e

theorem refuted_ok (h : Fine T P cm τ s) {f} (e : refuted f s = true) : ¬ Tells T P cm τ f := fun k => by
  obtain ⟨c, hc, e⟩ := List.any_eq_true.1 e
  have := (impl_ok k _ _ e).symm.trans (h.known c hc).2
  cases c.2 <;> simp_all

theorem Tells.either {f g} (a : Tells T P cm τ f) (b : Tells T P cm τ g) : Tells T P cm τ (either f g) :=
  fun c v e => (Bool.or_eq_true_iff.1 e).elim (a c v) (b c v)

theorem verdict_ok (h : Fine T P cm τ s) {f yes st} {Y : Prop} (e : verdict f yes s st = true)
    (y : ∀ s', Fine T P cm τ s' → yes s' = true → Y) : st.nat τ = 1 ∧ Y ∨ st.nat τ = 0 ∧ ¬ Tells T P cm τ f := by
  simp only [verdict, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at e
  have b := (good_ok h e.1).2
  have z := h.zero b
  rcases e.2 with e | ⟨⟨bit, e1⟩, e⟩
  · exact .inr ⟨h.value b e.1, refuted_ok h e.2⟩
  · by_cases c : st.nat τ = 0
    · refine .inr ⟨c, fun k => ?_⟩
      rcases e with e | e
      · have := h.value b e; omega
      · exact Bool.noConfusion ((impl_ok k _ _ e).1 (z.2.1.1 c))
    · exact .inl ⟨by have := z.2.2 bit; omega, y (given s (s.zero st).1 false)
        ⟨h.n, h.tab, h.known.assume z.1 (by simpa using mt z.2.1.2 c)⟩ e1⟩

theorem filled_ok (h : Fine T P cm τ s) {kind n seeds} (g : ∀ x ∈ seeds, (firsts kind (Str.bytes τ x) n).length = 256) :
    Tells T P cm τ (filled s kind n seeds) := fun c v e => by
  unfold filled at e
  split at e
  · simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨rfl, e⟩ := e
    split at e
    · rename_i q
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at e
      obtain ⟨⟨rfl, rfl⟩, e⟩ := e
      simp only [Cond.Holds, nat_c256, (cnt_ok h q).1, g _ e]
    · cases e
  · cases e

theorem fullA_ok (h : Fine T P cm τ s) {key} (g : FullA P (part (key.bytes τ) 0 32)) : Tells T P cm τ (fullA P s key) :=
  filled_ok h fun x hx => by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨r, hr, c, hc, rfl⟩ := hx
    rw [seed_bytes]; exact g.firsts hr hc

theorem short_bytes (ρ : Str) (n : Nat) : (shortSeed ρ n).bytes τ = ρ.bytes τ ++ integerToBytes n 2 := by
  rw [shortSeed, bytes_norm, bytes_append, bytes_const]

theorem fullS_ok (v : Valid P) (h : Fine T P cm τ s) {ρ} (g : FullS P (ρ.bytes τ)) : Tells T P cm τ (fullS P s ρ) :=
  filled_ok h fun x hx => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    rw [short_bytes]; exact g.firsts v (List.mem_range.1 hn)

theorem inR_ok (h : Fine T P cm τ s) {sk} (g : InRange P (sk.bytes τ)) : Tells T P cm τ (inR T P cm s sk) := fun c v e => by
  unfold inR at e
  split at e
  · obtain ⟨n, hn, e⟩ := List.any_eq_true.1 e
    simpa [Cond.Holds] using (window_status h e).2 (g n (List.mem_range.1 hn))
  · cases e

theorem length_H (m n) : (H m n).length = n := (List.length_map _).trans List.length_range

theorem making_ok (v : Valid P) (h : Fine T P cm τ s) {ξ x pk sk}
    (hx : x.bytes τ = H (ξ ++ integerToBytes P.k 1 ++ integerToBytes P.l 1) 128) (e : making T P cm s x pk sk = true) :
    keyGenInternal P ξ = some (pk.bytes τ, sk.bytes τ) := by
  simp only [making, Bool.and_eq_true, beq_iff_eq] at e
  generalize hw : (fun i => sub pk (32 + 320 * i) 320) = t1 at e
  simp only [show ∀ i, sub pk (32 + 320 * i) 320 = t1 i from fun i => congrFun hw i] at e
  generalize hs : (fun n => partAt (callAny s (atomOf (shortAt P sk n))).2 0) = short
  simp only [show ∀ n, partAt (callAny s (atomOf (shortAt P sk n))).2 0 = short n from fun i => congrFun hs i] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨r, lt⟩, tr⟩, epk⟩, esk⟩, ss⟩, hs⟩, rs⟩ := e
  have r := rowsOk_ok h r
  have sh : ∀ n < P.l + P.k, Short P (part (x.bytes τ) 32 64) n ((short n).bytes τ) := fun n hn => by
    obtain ⟨-, m, -, b, f, -⟩ := entryOk_ok h (Bool.and_eq_true_iff.1 (all_range ss hn)).1
    rw [short_bytes, bytes_sub] at b f
    exact short_of v b f
  have hat : ∀ j < P.l, T.Hat ((partAt (callAny s (atomOf (t1 0))).2 (P.l + j)).bytes τ) (small ((short j).bytes τ)) := fun j hj => by
    obtain ⟨-, -, _, _, p, q, -⟩ := made1_ok h (all_range hs hj)
    rw [q]; exact p (Below.mono (sh j (by omega)).2 (by have := eta_le v; omega))
  have row : ∀ i, ∃ j, i < P.k → (keyRow T 0 P).post (upTo P.l (fun c => (partAt (callAny s (atomOf (t1 i))).2 c).bytes τ) ++
      upTo P.l (fun j => (partAt (callAny s (atomOf (t1 0))).2 (P.l + j)).bytes τ) ++ [(short (P.l + i)).bytes τ, j])
      [(t1 i).bytes τ, (outAt (sizes T P cm [105]) (atomOf (t1 i)) 1).bytes τ] := fun i => by
    by_cases hi : i < P.k
    · obtain ⟨-, -, t, o, p, q, q', -⟩ := made1_ok h (Bool.and_eq_true_iff.1 (all_range rs hi)).2
      refine ⟨[], fun _ w hw => ?_⟩
      rw [vals_append, vals_append, vals_upTo, vals_upTo, List.append_assoc] at p
      have o1 := row_of (T := T) (vals τ [short (P.l + i)] ++ t) (fun c hc => (r i hi c hc).2.1) hat
      have o2 := row_of (T := T) [(short (P.l + i)).bytes τ, []] (fun c hc => (r i hi c hc).2.1) hat
      have a1 := after_row (l := P.l) (fun c => (partAt (callAny s (atomOf (t1 i))).2 c).bytes τ)
        (fun j => (partAt (callAny s (atomOf (t1 0))).2 (P.l + j)).bytes τ)
      have w' : Row T P.l _ w := ⟨o1.1.1, by
        have := hw.2
        simp only [List.append_assoc, List.drop_left' (show (upTo P.l _).length = P.l by simp [upTo]),
          List.take_left' (show (upTo P.l _).length = P.l by simp [upTo])] at this ⊢
        exact this⟩
      have := p ⟨⟨_, o1.1⟩, by
        rw [← Nat.add_zero (2 * P.l), a1]; exact Below.mono (sh (P.l + i) (by omega)).2 (by have := eta_le v; omega)⟩ w w'
      rw [o1.2, ← Nat.add_zero (2 * P.l), a1, ← q, ← q' 1] at this
      rw [o2.2, ← Nat.add_zero (2 * P.l), a1]
      exact this
    · exact ⟨[], fun c => (hi c).elim⟩
  obtain ⟨junk, row⟩ := Classical.skolem.1 row
  have := Making.result (st := 0) ⟨_, fun n => (short n).bytes τ, fun n => (shortAt P sk n).bytes τ, _, _, _, junk, hx ▸ r, hx ▸ sh, fun n hn => by
    obtain ⟨-, -, _, _, p, q, -⟩ := made1_ok h (Bool.and_eq_true_iff.1 (all_range ss hn)).2
    rw [q]; exact p (sh n hn).2, hat, row⟩
  have lx : (x.bytes τ).length = 128 := hx ▸ length_H ..
  have bpk : pk.bytes τ = (x.bytes τ).take 32 ++ glued P.k fun i => (t1 i).bytes τ := by
    rw [epk, bytes_norm, bytes_append, bytes_sub, flat, bytes_flat]; rfl
  have btr := hashes_ok h tr
  rw [lt] at btr
  dsimp only at this
  rw [← hx, ← bpk] at this
  rw [this, ← btr]
  conv => rhs; rw [esk]
  simp only [bytes_norm, bytes_append, flat, bytes_flat]
  rw [bytes_sub x 0, bytes_sub x 96, part, part, List.take_of_length_le (l := List.drop 96 _) (by rw [List.length_drop, lx])]; rfl

theorem generated_ok (v : Valid P) (h : Fine T P cm τ s) {ξ pk sk st} (b : st.below τ.length = true) (e : generated T P cm s ξ pk sk st = true) :
    st.nat τ = 1 ∧ keyGenInternal P (ξ.bytes τ) = some (pk.bytes τ, sk.bytes τ) ∨
      st.nat τ = 0 ∧ FallsShort P (ξ.bytes τ) ∧ sk.bytes τ = List.replicate (skBytes P) 0 := by
  simp only [generated, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at e
  have hx := hashes_ok h e.1.1.2
  rw [e.1.1.1, bytes_norm, bytes_append, bytes_append, bytes_const, bytes_const] at hx
  refine (verdict_ok h e.2 fun s' h' y => making_ok v h' hx y).imp_right fun k => ⟨k.1, fun g => k.2 (by
    rw [seeds, ← hx] at g
    exact (fullA_ok h g.1).either (fullS_ok v h (by rw [bytes_sub]; exact g.2))), ?_⟩
  · rcases e.1.2 with q | q
    · have := h.value b q; omega
    · rw [q, const, ← (Mt.const 0 _).eq rfl]; simp [List.map_const']

theorem signer_ok (h : Fine T P cm τ s) {sk o} (e : signer T P cm s sk o = true) : Signer T P (sk.bytes τ) (vals τ o) := by
  simp only [signer, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨l, k⟩, r⟩, ir⟩, w⟩, t⟩ := e
  have ir := inRangeOk_ok h ir
  refine ⟨(length_bytes _).trans l, by rw [vals_at, k, bytes_sub], fun i hi c hc => vals_at .. ▸ rowsOk_ok h r i hi c hc, ir,
    fun n hn => ?_, fun r hr => ?_⟩
  · obtain ⟨-, -, _, _, p, q, -⟩ := made1_ok h (all_range w hn)
    have := ir n hn
    rw [shortOf, ← bytes_sub] at this ⊢
    rw [vals_at, q]; exact p.2 this
  · obtain ⟨-, -, _, _, p, q, -⟩ := made1_ok h (all_range t hr)
    rw [vals_at, q, ← bytes_sub]; exact p

theorem verifier_ok (h : Fine T P cm τ s) {pk o} (e : verifier T P cm s pk o = true) : Verifier T P (pk.bytes τ) (vals τ o) := by
  simp only [verifier, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨l, k⟩, tr⟩, r⟩, t⟩ := e
  refine ⟨(length_bytes _).trans l, by rw [vals_at, hashes_ok h tr, k], fun i hi c hc => vals_at .. ▸ rowsOk_ok h r i hi c hc, fun r hr => ?_⟩
  obtain ⟨-, -, _, _, p, q, -⟩ := made1_ok h (all_range t hr)
  rw [vals_at, q, ← bytes_sub]; exact p

theorem isMuIn_ok (h : Fine T P cm τ s) {trOk d ctx text μ tr} (ht : ∀ x, trOk x = true → x.bytes τ = tr) (sd : d.solid = true)
    (e : isMuIn s trOk d ctx text μ = true) :
    μ.bytes τ = H (tr ++ ([(d.bytes τ)[0]!] ++ integerToBytes (τ.getD ctx []).length 1 ++ τ.getD ctx [] ++ τ.getD text [])) 64 := by
  simp only [isMuIn, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, e1⟩, e2⟩, t⟩, s0⟩, s3⟩, l3⟩, ln⟩, ea⟩, e⟩ := e
  obtain ⟨i, o, k, p, z⟩ := callAny_ok h e2 nofun
  rw [ea] at k
  have lm : ((base s μ).bytes τ).length = 200 := by rw [length_bytes, e1]; rfl
  obtain ⟨ε, h1, m1⟩ := h.absorb (x := Keccak.lanes ((base s μ).bytes τ)) (length_lanes _)
    (by rw [stateBytes_lanes lm]; exact .of (good_ok h g1).2 (good_ok h g1).1) .nil
  rw [absorb_nil (length_lanes _)] at m1
  obtain ⟨ε', -, m2⟩ := h1.squeeze (rate := 136) (by decide) (by decide) (length_permute _) m1 64
  rw [e, List.append_assoc] at m2
  rw [same_bytes m2 (good_ok h g2).1 (good_ok h g2).2, e1, show (outAt [200] (atomOf (base s μ)) 0).bytes τ = o[0]! from z 0,
    show Keccak.permute _ = _ from p]
  match i, k with
  | [a, z, c, n, x, y], ⟨ka, kd, kc, kn, kx, _⟩ =>
    have hn : n = word c.length := by
      rw [kc.2, ← isLength_ok h ln, Str.nat, ← Mt.eq kn s3]; exact word_of ((Mt.length kn).trans l3)
    have : message [a, z, c, n, x, y] = tr ++ ([(d.bytes τ)[0]!] ++ integerToBytes c.length 1 ++ c ++ x) := by
      rw [hn, Mt.eq kd sd, Mt.eq ka s0, ht _ t]
      simp [message, integerToBytes, word]
      exact BitVec.eq_of_toNat_eq (by simp)
    rw [this, kc.2, kx.2]; rfl

theorem isMu_ok (h : Fine T P cm τ s) {trOk ctx text μ tr} (ht : ∀ x, trOk x = true → x.bytes τ = tr) (e : isMu s trOk ctx text μ = true) :
    μ.bytes τ = mu tr (τ.getD ctx []) (τ.getD text []) := by
  rw [isMuIn_ok (d := const 0 8) h ht rfl e, mu, formatted, bytes_const, show [(integerToBytes 0 8)[0]!] = integerToBytes 0 1 by decide]

theorem context_ok (h : Fine T P cm τ s) {sk rnd muOk xs μ} (hμ : ∀ x, muOk x = true → x.bytes τ = μ) (e : context s sk rnd muOk xs = true) :
    (strAt xs 0).bytes τ = sk.bytes τ ∧ (strAt xs 1).bytes τ = μ ∧ (strAt xs 2).bytes τ = H (part (sk.bytes τ) 32 32 ++ rnd.bytes τ ++ μ) 64 ∧
      ∃ A, expandA P (part (sk.bytes τ) 0 32) = some A := by
  simp only [context, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at e
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, _, e⟩ := e
  obtain ⟨op, ys, e, k, -⟩ := recall_ok h e
  refine ⟨by rw [a], hμ _ b, by rw [hashes_ok h d, c, bytes_norm, bytes_append, bytes_append, bytes_sub, hμ _ b], ?_⟩
  split at e
  · split at e <;> cases e
    rename_i q
    simp only [Op.Mean, vals_at ys 0, q] at k
    exact ⟨_, expandA_eq (a := fun r c => (vals τ ys)[1 + P.l * r + c]!) k⟩
  · cases e

theorem signed_ok (h : Fine T P cm τ s) {sk rnd muOk σ st μ} (hμ : ∀ x, muOk x = true → x.bytes τ = μ)
    (e : signed T P cm s sk rnd muOk σ st = true) : Signs P (sk.bytes τ) μ (rnd.bytes τ) (σ.bytes τ) (st.nat τ) := by
  obtain ⟨xs, e1, e⟩ := (Option.any_eq_true ..).1 e
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨c, ir⟩, rfl⟩, es⟩, pk⟩ := e
  obtain ⟨c0, c1, c2, A, ea⟩ := context_ok h hμ c
  obtain ⟨op, ys, e1, k, -⟩ := recall_ok h e1
  split at e1 <;> cases e1
  simp only [Op.Mean, vals_at, c0, c1, c2] at k
  obtain ⟨-, -, _, _, p, q, -⟩ := made1_ok h pk
  refine ⟨nat_c8 1, inRangeOk_ok h ir, ?_⟩
  rw [signMu, show expandA P (skDecode P (sk.bytes τ)).ρ = some A from ea, es, bytes_norm, bytes_append, q, show _ = _ from p]
  exact k A ea

theorem gaveUp_ok (v : Valid P) (h : Fine T P cm τ s) {sk rnd muOk μ} (hμ : ∀ x, muOk x = true → x.bytes τ = μ)
    (e : gaveUp P s sk rnd muOk = true) : GivesUp P (sk.bytes τ) μ (rnd.bytes τ) := by
  have l : 0 < P.l ∧ P.l ≤ 7 := by rcases v with rfl | rfl | rfl <;> decide
  rcases Bool.or_eq_true_iff.1 e with e | e
  · obtain ⟨⟨c, xs⟩, e1, e⟩ := (Option.any_eq_true ..).1 e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨c0, c1, c2, A, ea⟩ := context_ok h hμ e.1.1
    obtain ⟨⟨t, d⟩, k⟩ := earlier_ok v h e.1.2
    obtain ⟨op, ys, e1, m, -⟩ := recall_ok h e1
    split at e1 <;> cases e1
    obtain ⟨m, ct, -⟩ := m
    have no : ¬ (Math.Dsa.challenge P.τ (take (shake256 (vals τ [strAt xs 4])[0]!) 272)).isSome := mt (h.known.look e.2).1 nofun
    have eA : A = matrixOf P m.a := Option.some.inj (ea.symm.trans (by rw [← c0, ← vals_at]; exact expandA_eq m.entry))
    have hc : commitHash P A (vals τ xs)[1]! (vals τ xs)[2]! (little (vals τ xs)[3]! + c) = (strAt xs 4).bytes τ := by
      rw [commitHash, eA, m.product, each_range, ← m.commitment, ← ct, vals_at]
    simp only [vals_at, c0, c1, c2] at k d hc
    refine ⟨A, t, ea, fun n hn => (k A ea n (by rw [d, Nat.mul_comm P.l]; exact Nat.mul_lt_mul_of_pos_right hn l.1)).1, .inr ?_⟩
    rw [Nat.mul_comm, ← d, hc, fullC_iff]; exact no
  · obtain ⟨⟨c, xs⟩, e1, e⟩ := (Option.any_eq_true ..).1 e
    simp only [Bool.and_eq_true, Nat.blt_eq, List.any_eq_true] at e
    obtain ⟨⟨cx, c1000⟩, y, hy, e⟩ := e
    obtain ⟨c0, c1, c2, A, ea⟩ := context_ok h hμ cx
    have k := (lastRej_ok h e1).1.2
    rw [c0, c1, c2] at k
    split at e
    · rename_i y d
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      have lk : (strAt xs 3).nat τ = (lin s 80 y).1.nat τ * P.l ∧ (lin s 80 y).1.nat τ ≤ 1024 ∧ _ := knows_ok h e.2
      have ge : ¬ _ < _ := mt (h.known _ hy).2.1 nofun
      have le := Nat.le_mul_of_pos_right (lin s 80 y).2 l.1
      rw [e.1.1.1, cLimit, const, nat_c8, lin_word h e.1.1.2 (Prod.eta _).symm rfl (by omega)] at ge
      refine ⟨A, 1024, ea, fun n hn => (k A ea n ?_).1, .inl rfl⟩
      rw [lk.1, ← e.1.2, ← Nat.add_mul]; exact Nat.mul_lt_mul_of_pos_right (by omega) l.1
    · cases e

theorem refusing_ok (v : Valid P) (h : Fine T P cm τ s) {sk rnd muOk μ} (hμ : ∀ x, muOk x = true → x.bytes τ = μ)
    (e : refusing T P cm s sk rnd muOk = true) : Refuses P (sk.bytes τ) μ (rnd.bytes τ) := by
  rcases Bool.or_eq_true_iff.1 e with e | e
  · exact .inr (.inr (gaveUp_ok v h hμ e))
  · by_cases a : InRange P (sk.bytes τ)
    · exact .inr (.inl fun b => refuted_ok h e ((inR_ok h a).either (fullA_ok h b)))
    · exact .inl a

theorem hints_bytes {σ : Str} (l : σ.len = sigBytes P) : (hintsAt P σ).bytes τ = (σ.bytes τ).drop (P.lam / 4 + P.l * zBytes P.γ1) := by
  rw [hintsAt, bytes_sub, part, List.take_of_length_le (by rw [List.length_drop, length_bytes, l, sigBytes, Nat.mul_comm P.l]; omega)]

theorem valid_ok (v : Valid P) (h : Fine T P cm τ s) {pk σ μ} (g : verifyMu P (pk.bytes τ) μ (σ.bytes τ) = some true)
    (a : FullA P (part (pk.bytes τ) 0 32)) (c : FullC P (part (σ.bytes τ) 0 (P.lam / 4))) : Tells T P cm τ (valid T P cm s pk σ) := fun x w e => by
  unfold valid at e
  split at e
  · obtain ⟨j, hj, e⟩ := List.any_eq_true.1 e
    obtain ⟨-, -, _, _, p, q, -⟩ := made1_ok h e
    simp only [Cond.Holds, iff_true, Str.nat, q]
    exact p.2.2 (Classical.byContradiction fun n => refused_z v (List.mem_range.1 hj) (by rw [← bytes_sub]; exact n) g)
  · simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨-, -, r, o, p, q, -⟩ := made1_ok h e.2
    simp only [Cond.Holds, Str.nat, q, Bool.false_eq_true, iff_false]
    replace p : (unpackHintsC T 0 P.k P.ω).post _ _ := p
    simp only [unpackHintsC, show (vals τ [hintsAt P σ] ++ r)[0]! = _ from hints_bytes e.1] at p
    split at p
    · rw [refused_hints ‹_›] at g; cases g
    · omega
  · rw [eq_of_beq e]
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    rw [← bytes_sub, fullC_iff] at c; exact c
  · exact fullA_ok h a _ _ e

theorem offsets_part (b : Bytes) {n : Nat} : offsetsOf n (part b 0 (2 * n)) = offsetsOf n b :=
  List.map_congr_left fun j hj => by
    have := List.mem_range.1 hj
    have lt : ∀ x ∈ b.map (·.toNat), x < 2 ^ 8 := fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact y.isLt
    have := digit_mod (c := 16) (x := little b) (i := j) (n := 8 * (2 * n)) (by omega)
    rw [part, List.drop_zero, field, field, little_eq (b.take _), List.map_take, (join_take_drop lt _).1, ← little_eq]
    simp only [Lanes.bits, Bool.false_and, Bool.false_eq_true, ite_false, Nat.shiftRight_eq_div_pow]
    exact congrArg (fun x : Nat => (x : Int).toNat) this

theorem small_offsets {os : List Nat} (d : (os.map fun o => (512 - o) % 256).Nodup) (r : ∀ o ∈ os, 1 ≤ o ∧ o ≤ 512) : Below 2 (ofOffsets os) := by
  intro k hk
  rw [ofOffsets, at_poly _ hk]
  have zero : ∀ l : List Nat, (∀ o ∈ l, 1 ≤ o ∧ o ≤ 512) → k ∉ l.map (fun o => (512 - o) % 256) → (l.map (termAt · k)).sum = 0 := fun l r n =>
    List.sum_eq_zero fun x hx => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      have := r o ho
      have : (512 - o) % 256 ≠ k := fun e => n (List.mem_map.2 ⟨o, ho, e⟩)
      rw [termAt, ite_eq_right (by omega), ite_eq_right (by omega)]
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.map_cons, List.nodup_cons] at d
    have ro := r o (by simp)
    have r' := fun o ho => r o (List.mem_cons_of_mem _ ho)
    rw [List.map_cons, List.sum_cons]
    by_cases c : (512 - o) % 256 = k
    · rw [zero os r' (c ▸ d.1), termAt]; split; · decide
      split <;> decide
    · rw [termAt, ite_eq_right (by omega), ite_eq_right (by omega), Int.zero_add]; exact ih d.2 r'

theorem checking_is (v : Valid P) (h : Fine T P cm τ s) {pk σ muOk ct μ} (hμ : ∀ x, muOk x = true → x.bytes τ = μ)
    (e : checking T P cm s pk σ muOk ct = true) :
    ∃ m : Checking T P 0 (pk.bytes τ) μ (σ.bytes τ), ct.bytes τ = H (μ ++ glued P.k m.w1) (P.lam / 4) ∧ ∀ j < P.l, Below (P.γ1 - P.β)
      (bitUnpack (part (σ.bytes τ) (P.lam / 4 + zBytes P.γ1 * j) (zBytes P.γ1)) (P.γ1 - 1) P.γ1) := by
  simp only [checking, Bool.and_eq_true, beq_iff_eq] at e
  generalize absorbed s 20 (atom (atomOf ct) 200) = msg at e
  generalize hw : (fun i => sub msg (64 + w1Bytes P * i) (w1Bytes P)) = w1 at e
  simp only [show ∀ i, sub msg (64 + w1Bytes P * i) (w1Bytes P) = w1 i from fun i => congrFun hw i] at e
  generalize partAt (callAny s (atomOf (w1 0))).2 (1 + 2 * P.l) = c at e
  generalize partAt (callAny s (atomOf c)).2 0 = terms at e
  generalize atomOf (partAt (callAny s (atomOf terms)).2 0) = o at e
  generalize outAt (sizes T P cm [119]) (atomOf (partAt (callAny s (atomOf (w1 0))).2 0)) 0 = u at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m, lc⟩, ls⟩, st⟩, r⟩, of⟩, sp⟩, tc⟩, un⟩, uz⟩, zs⟩, rs⟩ := e
  have r := rowsOk_ok h r
  obtain ⟨b1, -, b3, b4⟩ := offsFor_ok v h of
  have ch : small (terms.bytes τ) = ofOffsets (offsetsAt P τ o) := by
    obtain ⟨-, -, t, _, p, q, -⟩ := made1_ok h sp
    have : offsetsOf P.τ (vals τ [sub (atom o 128) 0 (2 * P.τ)] ++ t)[0]! = offsetsAt P τ o := by
      rw [offsetsAt, ← offsets_part ((atom o 128).bytes τ), ← bytes_sub]; rfl
    rw [q, ← this]; exact p (this ▸ b3) (this ▸ b4)
  have hc : T.C (c.bytes τ) (ofOffsets (offsetsAt P τ o)) := by
    obtain ⟨-, -, _, _, p, q, -⟩ := made1_ok h tc
    have := small_offsets b4 b3
    rw [← ch] at this ⊢
    rw [q]; exact p this
  have zz := fun j (hj : j < P.l) => made1_ok h (Bool.and_eq_true_iff.1 (all_range zs hj)).1
  have hat : ∀ j < P.l, T.Hat ((partAt (callAny s (atomOf (w1 0))).2 (1 + P.l + j)).bytes τ)
      (bitUnpack (part (σ.bytes τ) (P.lam / 4 + zBytes P.γ1 * j) (zBytes P.γ1)) (P.γ1 - 1) P.γ1) := fun j hj => by
    obtain ⟨-, -, _, _, p, q, -⟩ := zz j hj
    rw [q, ← bytes_sub]; exact p.1
  have rr := fun i (hi : i < P.k) => by simpa only [Bool.and_eq_true, beq_iff_eq] using all_range rs hi
  have t1 : ∀ i < P.k, T.T1 ((partAt (callAny s (atomOf (w1 i))).2 (2 + 2 * P.l)).bytes τ)
      (simpleBitUnpack (part (pk.bytes τ) (32 + 320 * i) 320) t1Max) := fun i hi => by
    obtain ⟨-, -, _, _, p, q, -⟩ := made1_ok h (rr i hi).1.1.2
    rw [q, ← bytes_sub]; exact p
  refine ⟨⟨_, _, _, fun i => (partAt (callAny s (atomOf (w1 i))).2 0).bytes τ, fun i => (w1 i).bytes τ, _,
      fun i => (callAny s (atomOf (w1 i))).1.getD 1 0, _, ?_, r, hat, bytes_sub .. ▸ b1, hc, t1, fun i hi => ?_⟩, ?_, fun j hj => ?_⟩
  · obtain ⟨-, -, t, w, p, q, q', -⟩ := made1_ok h un
    have nz : ¬ little _ = 0 := mt (h.known.look uz).1 nofun
    replace p : (unpackHintsC T 0 P.k P.ω).post _ _ := p
    simp only [unpackHintsC, show (vals τ [hintsAt P σ] ++ t)[0]! = _ from hints_bytes ls] at p
    split at p
    · exact (nz (q' 1 ▸ p)).elim
    · rename_i ms e
      rw [e, ← p.2, ← q]
      exact congrArg some (List.map_congr_left fun i hi => by rw [(rr i (List.mem_range.1 hi)).1.1.1, bytes_sub])
  · obtain ⟨-, -, t, w, p, q, -, z⟩ := made1_ok h (rr i hi).2
    rw [z (by simp [(rr i hi).1.2, upTo]; omega), List.append_nil] at p
    simp only [vals, List.map_cons, List.map_append, upTo, List.map_map, List.map_nil, Function.comp_def] at p
    rw [q]
    exact p ⟨_, _, _, verifying (fun c hc => (r i hi c hc).2.1) hat hc (t1 i hi)⟩
  · have ht := hashes_ok h st
    rwa [bytes_norm, bytes_append, flat, bytes_flat, lc, hμ _ m] at ht
  · obtain ⟨-, -, _, _, p, -, q, -⟩ := zz j hj
    rw [← bytes_sub]
    exact p.2.1 (q 1 ▸ isZero_ok h (Bool.and_eq_true_iff.1 (all_range zs hj)).2)

theorem checking_ok (v : Valid P) (h : Fine T P cm τ s) {pk σ muOk ct μ} (hμ : ∀ x, muOk x = true → x.bytes τ = μ)
    (e : checking T P cm s pk σ muOk ct = true) :
    verifyMu P (pk.bytes τ) μ (σ.bytes τ) = some true ↔ ct.bytes τ = part (σ.bytes τ) 0 (P.lam / 4) := by
  obtain ⟨m, ht, z⟩ := checking_is v h hμ e
  obtain ⟨b, e1, e2⟩ := m.result v
  rw [e1, Option.some.injEq, e2, ht, eq_comm, and_iff_right z]

theorem compared_ok {D : Sem N} : ∀ {c x y r}, compared c = some (x, y, r) →
    (c.Holds D τ ↔ x.bytes τ = y.bytes τ ∧ r.Holds D τ) ∧ ∀ k, c.under D.below k = true → r.under D.below k = true
  | .same .., _, _, _, e => by cases e; simp [Cond.Holds, Cond.under]
  | .and a b, _, _, _, e => by
    unfold compared at e
    split at e
    · cases e
      have := compared_ok (D := D) (c := a) ‹_›
      exact ⟨by simp only [Cond.Holds, this.1, and_assoc], fun k u => by
        simp only [Cond.under, Bool.and_eq_true] at u ⊢; exact ⟨this.2 k u.1, u.2⟩⟩
    · obtain ⟨r, q, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      have := compared_ok (D := D) (c := b) q
      exact ⟨by simp only [Cond.Holds, this.1, and_left_comm], fun k u => by
        simp only [Cond.under, Bool.and_eq_true] at u ⊢; exact ⟨u.1, this.2 k u.2⟩⟩

theorem verified_ok (v : Valid P) (h : Fine T P cm τ s) {pk σ muOk st μ} (hμ : ∀ x, muOk x = true → x.bytes τ = μ)
    (e : verified T P cm s pk σ muOk st = true) : Verifies P (pk.bytes τ) μ (σ.bytes τ) (st.nat τ) := by
  simp only [verified, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true] at e
  have b := (good_ok h e.1).2
  have z := h.zero b
  have fail : ¬ (verifyMu P (pk.bytes τ) μ (σ.bytes τ) = some true ∧ Tells T P cm τ (valid T P cm s pk σ)) →
      verifyMu P (pk.bytes τ) μ (σ.bytes τ) ≠ some true ∨ ¬ FullA P (part (pk.bytes τ) 0 32) ∨ ¬ FullC P (part (σ.bytes τ) 0 (P.lam / 4)) :=
    fun n => Classical.byContradiction fun x => by
      simp only [not_or, not_not] at x; exact n ⟨x.1, valid_ok v h x.1 x.2.1 x.2.2⟩
  rcases e.2 with e | ⟨bit, ⟨x, y, r⟩, q, ⟨ey, i⟩, ck⟩
  · exact .inr ⟨h.value b e.1, fail fun k => refuted_ok h e.2 k.2⟩
  · obtain ⟨c1, c2⟩ := compared_ok (τ := τ) (D := (sem T P (table T P cm)).sponge) q
    rw [(Cond.neg_ok _).2, ← z.2.1, show y = _ from ey, bytes_sub] at c1
    have key := fun (hr : r.Holds _ τ) => checking_ok v (s := given s r true)
      ⟨h.n, h.tab, h.known.assume (c2 _ (((Cond.neg_ok (τ := τ) _).1 _).trans z.1)) (by simpa using hr)⟩ hμ ck
    by_cases c : st.nat τ = 0
    · exact .inr ⟨c, fail fun k => have hr := (impl_ok k.2 _ _ i).2 rfl; c1.2 ⟨(key hr).1 k.1, hr⟩ c⟩
    · exact .inl ⟨by have := z.2.2 bit; omega, (key (c1.1 c).2).2 (c1.1 c).1⟩

end PQ.Dsa
