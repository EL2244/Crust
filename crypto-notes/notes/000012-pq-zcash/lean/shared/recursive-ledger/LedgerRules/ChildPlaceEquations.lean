import LedgerRules.ChildRelation
import LedgerRules.ChildKnownPlaces
/-! Converse of what the relation says of a row: word-level facts give every place equation. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildWeights
def gt (b : Bool) (x : U) : U := if b then x else 0
structure RowOk (L : Tab) (i : Nat) : Prop where
  sel : ∀ a, a < 13 → ∀ q, q < 4 → tb (L.T i 272) (4*a+q) = true → w4 (L.T i) (16*(a+1)+4*q) = L.out i a
  ex : ∀ a, a < 14 → L.s2 i a = true → w4 (L.T i) 252 = L.out i a
  par : ∀ a, a < 14 → ((decide (a < 13) && par4 (L.T i 272) (4*a)) ^^ L.s2 i a) = if a = 0 then L.s2 i 24 else par4 (L.T i 272) (4*(a-1))
  ct : L.s2 i 25 = true → w4 (L.T i) 260 = L.out i 14
  sa : L.s2 i 26 = true → w4 L.X 0 = L.out i 14
  pk : ∀ j, j < 4 → L.T i (264+j) = gt (L.s2 i 24) (lim L.pk j)
  cst : L.T i 268 = gt (L.s2 i 24) 0xab05000000000000 ∧ L.T i 269 = gt (L.s2 i 24) 0xab04000000000000 ∧
    L.T i 270 &&& 0xff00000000000000 = gt (L.s2 i 24) 0xac00000000000000 ∧
    L.T i 271 = (L.T i 270 &&& (0xffffff : U)) ^^^ (L.T i 270 &&& (0xffffff : U)) <<< (32 : U)
  iv : L.T i 280 = 0 ∧ L.T i 281 = gt (L.s2 i 24) 0x0000000a00000020 ∧ L.T i 286 = gt (L.s2 i 24) 0xA54FF53A3C6EF372 ∧
    L.T i 287 = gt (L.s2 i 24) 0xBB67AE856A09E667
  prev : w4 (L.T i) 256 = w4 (L.nx i) 260
  next : L.T i 274 = L.T i 276 ^^^ (L.nx i 274 ^^^ L.nx i 275)
  top : ∀ q, q < 4 → L.s2 i (20+q) = true → w4 (L.T i) 252 = w4 (L.T i) (224+4*q)
  rid : ∀ a, a < 8 → tb (L.T i 274) a = true → w4 L.X (6+6*a) = L.ka i ∧ L.s2 i 24 = true
  en : ∀ a, a < 8 → tb (L.T i 276) a = true → L.X (10+6*a) = L.T i 270 >>> 24 &&& 0xffffff
  st : ∀ a, a < 8 → tb (L.T i 275) a = true → tb (L.T i 274) a = true ∧ L.s2 i 26 = true
  gap : ∀ a, a < 3 → L.s2 i (16+a) = true → ∀ j, j < 8 → L.T i (244+j) = L.T i (4*a+j)
  g : L.T i 240 = L.T i 396 ^^^ L.T i 399 ∧ L.T i 241 = L.T i 397 ^^^ L.T i 398 ∧ ∀ a, a < 2 → L.T i (242+a) =
    ((L.T i (402+a) &&& (0x0000ffff0000ffff : U)) <<< (16 : U)) ^^^ ((L.T i (402+a) &&& (0xffff0000ffff0000 : U)) >>> (16 : U))
  bits : L.s2 i 24 = (L.s2 i 16 ^^ (L.s2 i 17 ^^ L.s2 i 18)) ∧ L.s2 i 24 = par4 (L.T i 273) 20 ∧ L.s2 i 24 = (L.s2 i 25 ^^ L.s2 i 26) ∧
    tb (L.T i 411) 63 = L.s2 i 24 ∧ tb (L.T i 415) 63 = L.s2 i 24
theorem lim_w4 (f : Nat → U) (w) {j} (h : j < 4) : lim (w4 f w) j = f (w+j) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl
theorem km_lo' (y : U) : km 16777216 (y >>> 24 &&& 0xffffff) = y &&& 0x0000ffffff000000 :=
  ext ((km_lin _).comp ((and_lin _).comp (shr_lin _))) (and_lin _) (by decide +kernel) y
theorem gate0 {b : Bool} {x : U} : ((if b = true then x else 0) = 0) = (b = true → x = 0) := by cases b <;> simp
theorem P3.to {L : Tab} {i l q k a b c} (p : P3 l q k a b c) (e : L.Eqn i l q k a b c) :
    L.Eqn i l q k (pl 0 l q 0) (pl 1 l q k) (pl 2 l q k) := by rw [p.1, p.2.1, p.2.2]; exact e
macro "eqg " p:term " with" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (refine P3.to $p ?_; simp only [Tab.Eqn, Tab.sum, s4,
  List.cons_append, List.nil_append, List.foldr, t_bt, wd, cs, t_m, bms, UInt64.and_neg_one, km_1, km_c, km_w, km_l, km_r, Tab.word,
  UInt64.xor_zero, UInt64.zero_xor, bU_xor, bU_one, one_bU, gate0,
  bU_zero, zero_one, ite_true, ite_false, ite_self, Nat.reduceLeDiff, Nat.le_refl, xor0, xor0', UInt64.reduceOfNat, Nat.zero_le, $ts,*]))
theorem RowOk.eqn {L : Tab} {i} (F : RowOk L i) (l) (hl : l < 16) (q) (hq : q < 8) (k) (hk : k < 8) :
    L.Eqn i l q k (pl 0 l q 0) (pl 1 l q k) (pl 2 l q k) := by
  by_cases n : Known l q k
  case neg =>
    obtain ⟨a, b, c⟩ := unknown hl hq hk n
    simp only [Tab.Eqn, a, b, Tab.sum, List.foldr, UInt64.zero_xor]
    split
    · next z =>
      split
      · next u =>
        by_cases v : k < 4
        · rw [c u v] at z; cases z
        · obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩; rfl
      · rfl
    · rfl
  have c4 : ∀ {k}, k < 4 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a0, ag⟩ := q7
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := q8
  rcases n with ⟨x, y, z⟩ | ⟨x, rfl, z⟩ | ⟨x, rfl, rfl⟩ | ⟨rfl, y, z⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, z⟩ | ⟨x, rfl, z⟩ | ⟨x, rfl, z⟩ |
    ⟨x, rfl, rfl⟩ | ⟨x, rfl, z⟩ | ⟨x, y, rfl⟩ | ⟨rfl, rfl, z⟩ | ⟨rfl, rfl, z⟩ | ⟨rfl, rfl, z⟩ | ⟨rfl, rfl, rfl⟩
  · eqg (q1 l x q y k z) with [show q ≤ 4 by omega]; exact fun s => by rw [← F.sel l x q y s, lim_w4 _ _ z]
  · eqg (q2 l x k z) with []; exact fun s => by rw [← F.ex l x s, lim_w4 _ _ z]
  · have p := F.par l x
    unfold par4 Tab.s2 at p
    have k1 : ∀ a b c d e f : Bool, ((true && (a ^^ (b ^^ (c ^^ d)))) ^^ e) = f → (a ^^ (b ^^ (c ^^ (d ^^ (e ^^ f))))) = false := by decide
    have k2 : ∀ a b c d e f : Bool, ((false && f) ^^ e) = (a ^^ (b ^^ (c ^^ d))) → (a ^^ (b ^^ (c ^^ (d ^^ e)))) = false := by decide
    have k3 : ∀ a b c d e f g h j : Bool, ((true && (e ^^ (f ^^ (g ^^ h)))) ^^ j) = (a ^^ (b ^^ (c ^^ d))) →
      (a ^^ (b ^^ (c ^^ (d ^^ (e ^^ (f ^^ (g ^^ (h ^^ j)))))))) = false := by decide +kernel
    cases l with
    | zero => eqg q3.1 with []; exact k1 _ _ _ _ _ _ p
    | succ l =>
      by_cases u : l < 12
      · eqg (q3.2.2 l u) with []; rw [decide_eq_true (by omega : l + 1 < 13)] at p; exact k3 _ _ _ _ _ _ _ _ _ p
      · obtain rfl : l = 12 := by omega
        eqg q3.2.1 with []; exact k2 _ _ _ _ _ _ p
  · have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl
    · eqg (q4 k z).1 with []; exact fun s => by rw [← F.ct s, lim_w4 _ _ z]
    · eqg (q4 k z).2.1 with []; exact fun s => by rw [← F.sa s, lim_w4 _ _ z, Nat.zero_add]
  · by_cases z : k < 4
    · eqg (q4 k z).2.2.1 with []; exact (F.pk k z).symm
    · have : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · eqg a1 with []; exact F.cst.1.symm
      · eqg a2 with []; exact F.cst.2.1.symm
      · eqg a3 with []; exact F.cst.2.2.1.symm
      · eqg a4 with []; exact F.cst.2.2.2
  · by_cases u : k < 4
    · eqg (q4 k u).2.2.2.1 with []; rw [← lim_w4 (L.T i) 256 u, F.prev, lim_w4 _ _ u]
    · obtain rfl : k = 4 := by omega
      eqg b6 with []; exact F.next
  · obtain ⟨l, rfl⟩ : ∃ j, l = 12 + j := ⟨l - 12, by omega⟩
    eqg ((q4 k z).2.2.2.2 l (by omega)) with []
    exact fun s => by rw [← lim_w4 (L.T i) 252 z, F.top l (by omega) s, lim_w4 _ _ z]
  · obtain ⟨d1, d2, d3, d4, d5, _⟩ := q5 l x
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · eqg d1 with []; exact fun s => congrArg W4.a (F.rid l x s).1
    · eqg d2 with []; exact fun s => congrArg W4.b (F.rid l x s).1
    · eqg d3 with []; exact fun s => congrArg W4.c (F.rid l x s).1
    · eqg d4 with []; exact fun s => congrArg W4.d (F.rid l x s).1
    · eqg d5 with []; exact fun s => (F.rid l x s).2
  · obtain ⟨l, rfl⟩ : ∃ j, l = 8 + j := ⟨l - 8, by omega⟩
    eqg (q5 l (by omega)).2.2.2.2.2.1 with []; exact fun s => by rw [F.en l (by omega) s, km_lo']
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · eqg (q5 l x).2.2.2.2.2.2.1 with []; exact fun s => (F.st l x s).1
    · eqg (q5 l x).2.2.2.2.2.2.2 with []; exact fun s => (F.st l x s).2
  · obtain ⟨l, rfl⟩ : ∃ j, l = 8 + j := ⟨l - 8, by omega⟩
    eqg (q6 l (by omega) k hk) with []; exact fun s => F.gap l (by omega) s k hk
  · rcases c4 z with rfl | rfl | rfl | rfl
    · eqg a5 with []; exact F.iv.1.symm
    · eqg a6 with []; exact F.iv.2.1.symm
    · eqg a7 with []; exact F.iv.2.2.1.symm
    · eqg a8 with []; exact F.iv.2.2.2.symm
  · rcases c4 z with rfl | rfl | rfl | rfl
    · eqg a9 with []; exact F.g.1
    · eqg a0 with []; exact F.g.2.1
    · eqg (ag 0 (by omega)) with []; exact F.g.2.2 0 (by omega)
    · eqg (ag 1 (by omega)) with []; exact F.g.2.2 1 (by omega)
  · obtain ⟨d1, d2, d3, d4, d5⟩ := F.bits
    unfold Tab.s2 par4 at *
    have k1 : ∀ a b : Bool, (a ^^ ((a ^^ b) ^^ b)) = false := by decide
    have k2 : ∀ a b : Bool, (a ^^ (b ^^ (a ^^ b))) = false := by decide
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · eqg b1 with []; rw [← d1, Bool.xor_self]
    · eqg b2 with []; rw [d2]; exact k1 _ _
    · eqg b3 with []; rw [d3]; exact k2 _ _
    · eqg b4 with []; rw [d4, Bool.xor_self]
    · eqg b5 with []; rw [d5, Bool.xor_self]
  · eqg q9 with []
end LedgerRules.ChainCircuits.ChildWeights
