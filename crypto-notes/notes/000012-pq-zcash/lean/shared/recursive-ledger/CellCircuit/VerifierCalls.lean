import CellCircuit.AssignmentBuilders
/-! Over a call relation: the rows of the signature gadget make all 330 calls of the AP verifier (t = 24), with its chaining, grinding, index bits and paths. -/
namespace SignatureCalls
open TowerField RowChecker
open Leaf hiding d4
/-- BLAKE3 keyed hash of one chunk, output block t -/
def KT (Lg : Calls) (t : K) (nb : Nat) : Nat → Bool → Dg → List K → Dg → Prop
  | 0, f, c, m, d => ∃ hi, C1 Lg t nb (26 + f.toNat) c m d hi
  | n + 1, f, c, m, d => ∃ y hi, C1 Lg 0 64 (16 + f.toNat) c m y hi ∧ KT Lg t nb n false y (m.drop 8) d
def KW (Lg : Calls) (k : Dg) (n : Nat) (m : List K) (t : K) (d : Dg) : Prop := KT Lg t (8 * (n - 8 * ((n - 1) / 8))) ((n - 1) / 8) true k m d
section
variable {α : Type} (σ : Nat → α)
def d4 (c : Nat) : D α := ⟨σ c, σ (c + 1), σ (c + 2), σ (c + 3)⟩
def out (k : Nat) := d4 σ (256 * (k + 1) + 184)
/-- message half h counted from call 0 -/
def half (h : Nat) := d4 σ (256 * (h / 2 + 1) + 168 + 4 * (h % 2))
def words (k n : Nat) : List α := (List.range n).map fun i => σ (256 * (k + i / 8 + 1) + 168 + i % 8)
def cap (j : Nat) := half σ (if j < 32 then j else j + 1)
/-- step n: first call, words (with the state), last call, counter. Steps 0-1 cap, ak, m; 2-4 R; 4 + i message i -/
def fst (n : Nat) : Nat := [0, 16, 27, 43, 59].getD n (62 + n)
def len (n : Nat) : Nat := [128, 76, 128, 128, 57].getD n (if n = 37 then 106 else if 26 ≤ n ∧ n < 32 then 6 else 8)
def lst (n : Nat) : Nat := fst n + (len n - 1) / 8
def nonce (n : Nat) := σ (256 * (lst n + 1) + 166)
end
def grind (n : Nat) : Nat := if n < 4 then 0 else if n = 4 then 10 else if n = 18 then 7 else if n = 37 then 8 else if 26 ≤ n ∧ n < 32 then 4 else 5
section
/- key kind n: kind 0 leaf, 1 node level, 2 transcript step, 3 squeeze -/
variable (Lg : Calls) (key : Nat → Nat → Dg) (ak m : Dg) (σ : Nat → K)
def qbit (n : Nat) : Bool := if n < 56 then (out σ 112).d.getLsbD (8 + n) else if n < 120 then (out σ 112).c.getLsbD (n - 56) else (out σ 113).d.getLsbD (n - 120)
def oct (n : Nat) : Nat := (qbit σ n).toNat + 2 * (qbit σ (n + 1)).toNat + 4 * (qbit σ (n + 2)).toNat
def StepOk (n : Nat) : Prop := KW Lg (key 2 n) (len n) (words σ (fst n) (len n)) (nonce σ n) (out σ (lst n)) ∧ (0 < n → half σ (2 * fst n) = out σ (lst (n - 1))) ∧
  (nonce σ n).toNat < if n < 4 then 1 else 2 ^ 32
def NodeOk (k l : Nat) (b : Bool) : Prop := KW Lg (key 1 l) 8 ((half σ (2 * k + 2)).l ++ (half σ (2 * k + 3)).l) 0 (out σ (k + 1)) ∧ out σ k = half σ (2 * k + 2 + b.toNat)
def Query (j : Nat) : Prop := let k := 114 + 9 * j
  KW Lg (key 0 0) 26 (words σ k 25 ++ [n64 (64 * j + 8 * oct σ (6 * j + 3) + oct σ (6 * j))]) 0 (out σ (k + 3)) ∧
  (∀ l < 5, NodeOk Lg key σ (k + 3 + l) l (qbit σ (6 * j + l))) ∧ out σ (k + 8) = cap σ (2 * j + (qbit σ (6 * j + 5)).toNat)
structure HashHalf (B : Nat) : Prop where
  chain : ∀ n < 38, StepOk Lg key σ n ∧ (out σ (lst n)).d.toNat % 2 ^ grind n = 0
  bind : half σ 49 = ak ∧ half σ 50 = m
  sq : KW Lg (key 3 1) 4 (out σ 25).l 0 (out σ 26) ∧ KW Lg (key 3 37) 4 (out σ 112).l 0 (out σ 113)
  bits : ∀ n < 144, σ (2 ^ 24 + B + n) = RowChecker.bitK (qbit σ n)
  path : ∀ j < 24, Query Lg key σ j
end
theorem twl : ∀ j < 24, ∀ q < 8, ∀ p < 8, n64 (64 * j) ^^^ n64 p ^^^ n64 (8 * q) = n64 (64 * j + 8 * q + p) := by decide +kernel
theorem and_fld (x : K) (k n : Nat) (m : K) (hm : m.toNat = (2 ^ n - 1) * 2 ^ k) : (x &&& m).toNat = x.toNat / 2 ^ k % 2 ^ n * 2 ^ k := by
  rw [BitVec.toNat_and, hm]; apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : k ≤ i
  · simp [h, Bool.and_comm]
  · simp [h]
variable [X : Ctx] (key : Nat → Nat → Dg) (τ : Nat → Nat)
def many {α} [Inhabited α] (f : M α) (n : Nat) : M (Nat → α) := do
  let ⟨g, _⟩ ← each (fun _ _ _ => True) (fun _ => do let a ← f; pure ⟨a, fun _ _ => trivial⟩) n; pure g
def pw (b : Nat → Bit) (lo sh e : Nat) : Nat → Kv
  | 0 => ck 0
  | n+1 => pw b lo sh e n ^^^ (b (lo + n)).v.sc (.twoPow 64 (sh + e * n))
theorem pw_bit {w} (hw : V w) (b lo sh n i) : ((pw b lo sh 1 n).e w).getLsbD i = (decide (i < 64 ∧ sh ≤ i ∧ i < sh + n) && (b (lo + (i - sh))).b w) := by
  induction n with
  | zero => simp [pw]
  | succ n ih =>
    rw [pw, e_xor, e_sc, BitVec.getLsbD_xor, ih, (b _).h w hw]
    by_cases e : i = sh + n
    · subst e; rw [Nat.add_sub_cancel_left]; cases (b (lo + n)).b w <;> simp [bitK]
    · have : (i < 64 ∧ sh ≤ i ∧ i < sh + (n + 1)) ↔ (i < 64 ∧ sh ≤ i ∧ i < sh + n) := by omega
      cases (b (lo + n)).b w <;> simp [bitK, this, Ne.symm e]
/-- the bits lo..hi of a word whose other bits are zero -/
def wbits (x : Kv) (lo hi : Nat) : G (Nat → Bit) fun b w => ∀ t < 64, (b t).b w = (x.e w).getLsbD t ∧ (t < lo ∨ hi ≤ t → (b t).b w = false) := do
  let g ← many bit (hi - lo); let ⟨h⟩ ← eqk (pw g 0 lo 1 (hi - lo)) x
  pure ⟨fun t => if lo ≤ t ∧ t < hi then g (t - lo) else bz, by
    sp; intro t ht; rw [← h, pw_bit hw]; split
    · exact ⟨by simp; omega, by omega⟩
    · simp; omega⟩
def fldG (x : Kv) (k n : Nat) : G Kv fun r w => nn r w = nn x w / 2 ^ k % 2 ^ n * 2 ^ k :=
  if hm : (n64 ((2 ^ n - 1) * 2 ^ k)).toNat = (2 ^ n - 1) * 2 ^ k then do let ⟨r, h⟩ ← andc x (n64 ((2 ^ n - 1) * 2 ^ k)); pure ⟨r, by sp; rw [nn, h]; exact and_fld _ _ _ _ hm⟩ else throw "mask"
def ktG (t : Kv) (nb : Nat) : (n : Nat) → (f : Bool) → (c : D Kv) → (m : List Kv) → G (D Kv) fun r w => KT w.Lg (t.e w) nb n f (c.e w) (ev w m) (r.e w)
  | 0, f, k, m => let c := n64 (1 <<< 56 + (26 + f.toNat) <<< 32 + nb)
    if hc : okf nb (26 + f.toNat) c then do
      let ⟨r, h⟩ ← block t (ck c) k (lD m) (lD (m.drop 4))
      pure ⟨r.1, by sp; obtain ⟨hi, a, -⟩ := h.1 _ _ (by simpa using hc); rw [e_lD, e_lD, ev_drop] at a; exact ⟨hi, a⟩⟩
    else throw "ctl"
  | n + 1, f, c, m => do
    let ⟨y, hy⟩ ← cmpG 0 64 (16 + f.toNat) c m; let ⟨r, h⟩ ← ktG t nb n false y (m.drop 8)
    pure ⟨r, by sp; obtain ⟨hi, a⟩ := hy; exact ⟨_, hi, a, by rwa [ev_drop] at h⟩⟩
def kwG (k : Dg) (n : Nat) (m : List Kv) (t : Kv) (d : D Kv) : C fun w => KW w.Lg k n (ev w m) (t.e w) (d.e w) := do
  let ⟨r, h⟩ ← ktG t (8 * (n - 8 * ((n - 1) / 8))) ((n - 1) / 8) true (cd k) m; let ⟨e⟩ ← eqd d r
  pure ⟨by sp; rw [e_cd, ← e] at h; exact h⟩
abbrev sv (c : Nat) : Kv := vr (τ c)
abbrev sg (w : Wv) (c : Nat) : K := w (τ c)
omit X in theorem e_d4 (c w) : (d4 (sv τ) c).e w = d4 (sg τ w) c := by simp only [d4, D.e, e_vr]
omit X in theorem e_out (c w) : (out (sv τ) c).e w = out (sg τ w) c := e_d4 ..
omit X in theorem e_half (c w) : (half (sv τ) c).e w = half (sg τ w) c := e_d4 ..
omit X in theorem e_words (k n w) : ev w (words (sv τ) k n) = words (sg τ w) k n := by simp only [words, ev, List.map_map]; exact List.map_congr_left fun _ _ => e_vr ..
def nonG (n : Nat) : C fun w => (nonce (sg τ w) n).toNat < if n < 4 then 1 else 2 ^ 32 :=
  if hn : n < 4 then do let ⟨a⟩ ← eqk (nonce (sv τ) n) (ck 0); pure ⟨by sp; simp only [nonce, e_vr, e_ck] at a; simp only [nonce, sg, a, hn]; decide⟩
  else do let t ← nw; let ⟨b⟩ ← below t 32; let ⟨a⟩ ← eqk (nonce (sv τ) n) t; pure ⟨by sp; simp only [nonce, e_vr] at a; simp only [nonce, sg, a, hn]; exact b⟩
def prevG (n : Nat) : C fun w => 0 < n → half (sg τ w) (2 * fst n) = out (sg τ w) (lst (n - 1)) :=
  if hn : 0 < n then do let ⟨a⟩ ← eqd (half (sv τ) (2 * fst n)) (out (sv τ) (lst (n - 1))); pure ⟨by sp; intro _; rwa [e_half, e_out] at a⟩ else pure ⟨fun _ _ a => absurd a hn⟩
def liveG (x : Kv) (i : Nat) : C fun w => i < 37 → nn x w % 2 ^ grind i = 0 :=
  if hi : 4 ≤ i ∧ i < 37 then do let ⟨a, ha⟩ ← fldG x 0 (grind i); let ⟨z⟩ ← eqk a (ck 0); pure ⟨by sp; intro _; simp only [nn, z, e_ck] at ha; simpa using ha.symm⟩
  else pure ⟨fun _ _ a => by rw [grind, if_pos (by omega)]; exact Nat.mod_one _⟩
def sqG (n k : Nat) : C fun w => KW w.Lg (key 3 n) 4 (out (sg τ w) k).l 0 (out (sg τ w) (k + 1)) := do
  let ⟨h⟩ ← kwG (key 3 n) 4 (out (sv τ) k).l (ck 0) (out (sv τ) (k + 1)); pure ⟨by sp; rwa [ev_l, e_out, e_out, e_ck] at h⟩
def stepG (n : Nat) : C fun w => StepOk w.Lg key (sg τ w) n ∧ (n < 37 → (out (sg τ w) (lst n)).d.toNat % 2 ^ grind n = 0) := do
  let ⟨a⟩ ← nonG τ n; let ⟨b⟩ ← prevG τ n
  let ⟨e⟩ ← kwG (key 2 n) (len n) (words (sv τ) (fst n) (len n)) (nonce (sv τ) n) (out (sv τ) (lst n)); let ⟨l⟩ ← liveG (out (sv τ) (lst n)).d n
  pure ⟨by
    sp; rw [e_words, e_out, nonce, e_vr] at e; refine ⟨⟨e, b, a⟩, ?_⟩
    simp only [nn, out, d4, e_vr] at l; exact l⟩
def nodeG (k l : Nat) (b : Bit) : C fun w => NodeOk w.Lg key (sg τ w) k l (b.b w) := do
  let ⟨r, h⟩ ← block (ck 0) (ck 0x100001b00000040 ^^^ (ck 12 ^^^ b.v.sc 60).sc 0x200000000000000) (cd (key 1 l)) (half (sv τ) (2 * k + 2)) (half (sv τ) (2 * k + 3))
  let ⟨hc⟩ ← eqd r.2 (out (sv τ) k); let ⟨e⟩ ← eqd r.1 (out (sv τ) (k + 1))
  pure ⟨by
    sp; simp only [e_xor, e_sc, e_ck, e_cd, b.h w hw, hc, e, e_out, e_half] at h
    have a : ∀ b : Bool, let c : K := 0x100001b00000040 ^^^ kmul (12 ^^^ kmul (bitK b) 60) 0x200000000000000
      okf 64 27 c ∧ ∀ u < 4, c.getLsbD (57 + (4 + 4 * b.toNat + u) / 2) = true := by decide +kernel
    obtain ⟨hi, c, -⟩ := h.1 _ _ (a _).1
    have s := fun u (hu : u < 4) => h.2 _ (by have := (b.b w).toNat_le; omega) ((a _).2 u hu)
    refine ⟨show KT _ 0 64 0 true _ _ _ from ⟨hi, c⟩, ?_⟩
    revert s; cases b.b w <;> intro s <;> exact D.ext (s 0 (by omega)).symm (s 1 (by omega)).symm (s 2 (by omega)).symm (s 3 (by omega)).symm⟩
def pickG (b : Bit) (x y c : Kv) : C fun w => c.e w = if b.b w then y.e w else x.e w := do
  let ⟨h⟩ ← gateIs b (x ^^^ y) (x ^^^ c); pure ⟨by sp; revert h; cases b.b w <;> simp [xz]; exact Eq.symm⟩
def o3 (b : Nat → Bit) (n : Nat) (c : K) : Kv := (b n).v.sc c ^^^ (b (n + 1)).v.sc (2 * c) ^^^ (b (n + 2)).v.sc (4 * c)
def qG (b : Nat → Bit) (j : Nat) : C fun w => j < 24 → (∀ n < 144, (b n).b w = qbit (sg τ w) n) → Query w.Lg key (sg τ w) j := do
  let ⟨e⟩ ← kwG (key 0 0) 26 (words (sv τ) (114 + 9 * j) 25 ++ [ck (n64 (64 * j)) ^^^ o3 b (6 * j) 1 ^^^ o3 b (6 * j + 3) 8]) (ck 0) (out (sv τ) (114 + 9 * j + 3))
  let ⟨f⟩ ← allC _ (fun l => nodeG key τ (114 + 9 * j + 3 + l) l (b (6 * j + l))) 5
  let x := cap (sv τ) (2 * j); let y := cap (sv τ) (2 * j + 1); let c := out (sv τ) (114 + 9 * j + 8); let u := b (6 * j + 5)
  let ⟨p1⟩ ← pickG u x.a y.a c.a; let ⟨p2⟩ ← pickG u x.b y.b c.b; let ⟨p3⟩ ← pickG u x.c y.c c.c; let ⟨p4⟩ ← pickG u x.d y.d c.d
  pure ⟨fun w hw hj B => by
    have e := e w hw; have f := f w hw; have p1 := p1 w hw; have p2 := p2 w hw; have p3 := p3 w hw; have p4 := p4 w hw
    have o : ∀ n, n + 2 < 144 → oct (sg τ w) n < 8 ∧ (o3 b n 1).e w = n64 (oct (sg τ w) n) ∧ (o3 b n 8).e w = n64 (8 * oct (sg τ w) n) := by
      intro n hn; simp only [o3, oct, e_xor, e_sc, Bit.h _ w hw]; rw [B _ (by omega), B _ (by omega), B _ (by omega)]
      cases qbit (sg τ w) n <;> cases qbit (sg τ w) (n + 1) <;> cases qbit (sg τ w) (n + 2) <;> decide +kernel
    have op := o (6 * j) (by omega); have oq := o (6 * j + 3) (by omega)
    beta_reduce at *
    rw [e_out, ev_app, e_words, ev_cons, ev_nil, e_xor, e_xor, e_ck, e_ck, op.2.1, oq.2.2, twl j hj _ oq.1 _ op.1] at e
    refine ⟨e, fun l hl => B (6 * j + l) (by omega) ▸ f l hl, ?_⟩
    rw [← B _ (by omega), ← e_out, cap, ← e_half]; revert p1 p2 p3 p4; simp only [u]; cases (b (6 * j + 5)).b w <;> intro p1 p2 p3 p4 <;> exact D.ext p1 p2 p3 p4⟩
def apG (B : Nat) : C fun w => HashHalf w.Lg key (d4 (sg τ w) 1) (d4 (sg τ w) 5) (sg τ w) B := do
  let ⟨s0⟩ ← allC _ (stepG key τ) 2; let ⟨g1⟩ ← sqG key τ 1 25; let ⟨s1⟩ ← allC _ (fun i => stepG key τ (i + 2)) 36; let ⟨g2⟩ ← sqG key τ 37 112
  let ⟨k1⟩ ← eqd (half (sv τ) 49) (d4 (sv τ) 1); let ⟨k2⟩ ← eqd (half (sv τ) 50) (d4 (sv τ) 5)
  let ⟨ba, ha⟩ ← wbits (out (sv τ) 112).d 8 64; let ⟨bb, hb⟩ ← wbits (out (sv τ) 112).c 0 64; let ⟨x, hx⟩ ← andc (out (sv τ) 113).d 0xffffff; let ⟨bc, hc⟩ ← wbits x 0 24
  let b := fun n => if n < 56 then ba (8 + n) else if n < 120 then bb (n - 56) else bc (n - 120)
  let ⟨hB⟩ ← allC _ (fun n => eqk (sv τ (2 ^ 24 + B + n)) (b n).v) 144
  let ⟨hq⟩ ← allC _ (qG key τ b) 24
  pure ⟨fun w hw => by
    have s0 := s0 w hw; have s1 := s1 w hw; have k1 := k1 w hw; have k2 := k2 w hw; have ha := ha w hw; have hb := hb w hw; have hx := hx w hw; have hc := hc w hw; have hq := hq w hw
    dsimp only at s0 s1 k1 k2 ha hb hx hc
    rw [e_half, e_d4] at k1 k2
    have S : ∀ n < 38, StepOk w.Lg key (sg τ w) n ∧ (n < 37 → (out (sg τ w) (lst n)).d.toNat % 2 ^ grind n = 0) := by
      intro n hn; by_cases c : n < 2
      · exact s0 n c
      · obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
        exact s1 i (by omega)
    simp only [out, d4, e_vr] at ha hb hx
    have Q : ∀ n < 144, (b n).b w = qbit (sg τ w) n := by
      intro n hn; simp only [b, qbit]; split
      · exact (ha _ (by omega)).1
      · split
        · exact (hb _ (by omega)).1
        · rw [(hc _ (by omega)).1, hx, BitVec.getLsbD_and]
          have : ∀ t < 24, (0xffffff : K).getLsbD t = true := by decide
          rw [this _ (by omega), Bool.and_true]; rfl
    refine ⟨fun i hi => ⟨(S i hi).1, ?_⟩, ⟨k1, k2⟩, ⟨g1 w hw, g2 w hw⟩, fun n hn => ?_, fun j hj => hq j hj hj Q⟩
    · by_cases c : i < 37
      · exact (S i hi).2 c
      · obtain rfl : i = 37 := by omega
        rw [show lst 37 = 112 from by decide, show grind 37 = 8 from rfl]
        apply Nat.eq_of_testBit_eq; intro t; rw [Nat.testBit_mod_two_pow, Nat.zero_testBit, BitVec.testBit_toNat]; by_cases a : t < 8
        · have := ha t (by omega); rw [this.1] at this; exact (congrArg _ (this.2 (.inl a))).trans (Bool.and_false _)
        · simp [a]
    · rw [← Q n hn, ← (b n).h w hw, ← hB w hw n hn, e_vr]⟩
omit X
/-- hash words stay, adders move behind the hashes, all else above 2^24 -/
def tau (Γ : Gd) (c : Nat) : Nat := if 256 ≤ c ∧ c / 256 ≤ Γ.nh ∧ c % 256 < 188 then c else if 256 ≤ c ∧ c / 256 ≤ Γ.na ∧ 188 ≤ c % 256 then c + 256 * Γ.nh else c + 2 ^ 24
def tab (Γ : Gd) : Array RowChecker.Row := (Γ.rows.map fun r => normR (ren (tau Γ) r)).toArray
def check (P : Cell.Par) (kn : String → Dg) (B : Nat) (Γ : Gd) (R : Array RowChecker.Row) (cols : Array Nat) (find : RowChecker.Row → Nat) : Except String Leaf.St :=
  ((@apG ⟨2 ^ 24, 1, 1 + Γ.nh + Γ.na, R, cols, find, P, kn, Γ⟩ key (tau Γ) B).run ⟨0, 1, 1 + Γ.nh, .replicate R.size false⟩).map (·.2)
theorem bk_congr {Lg} {z z' : Nat → K} (e : ∀ j < 256, z' j = z j) (h : BK Lg z) : BK Lg z' := by
  refine ⟨?_, fun u a => ?_, ?_⟩
  · simpa (disch := omega) only [Gate, Leaf.d4, e] using h.1
  · rw [e, e, e _ (by unfold Block.inW; split <;> omega)]; exact h.2.1 u a; omega; omega
  · unfold Block.AluRel Block.cin; rw [e 188, e 189, e 190, e 191, e 192]; exact h.2.2; all_goals omega
/-- If the checker accepts the gadget's rows, Vf implies the hash half of the AP verifier on the calls Lg. -/
theorem ap_hash {P kn} {Γ : Gd} {B cols find s Lg E Q ak m σ} (h : check key P kn B Γ (tab Γ) cols find = .ok s) (hn : Γ.nh + Γ.na < 65535) (L : Law P kn Γ Lg E Q) (hs : Γ.Sat (BK Lg) ak m σ) :
    HashHalf Lg key ak m σ B := by
  obtain ⟨h1, rfl, rfl, hh, ha, hr⟩ := hs; choose! zh hh using hh; choose! za ha using ha
  let w : Nat → K := fun c => if 2 ^ 24 ≤ c then σ (c - 2 ^ 24) else if c / 256 ≤ Γ.nh then zh (c / 256 - 1) (c % 256) else za (c / 256 - 1 - Γ.nh) (c % 256)
  have e : (fun c => w (tau Γ c)) = σ := by
    funext c; simp only [w, tau]; split
    · next a => rw [if_neg (by omega), if_pos a.2.1, ← (hh _ (by omega)).2 _ a.2.2]; congr 1; omega
    · split
      · next a => rw [if_neg (by omega), if_neg (by omega), ← (ha _ (by omega)).2 _ (by omega) (by omega)]; congr 1; omega
      · rw [if_pos (by omega), Nat.add_sub_cancel]
  unfold check at h; generalize StateT.run _ _ = r at h; cases r with
  | error => cases h
  | ok r =>
    have := r.1.down ⟨w, E, Q, Lg⟩ ⟨by show w (2 ^ 24) = _; simp only [w]; rw [if_pos (le_refl _), Nat.sub_self]; exact h1, fun b p q => ?_, fun r m => ?_, L⟩
    · beta_reduce at this; unfold sg at this; dsimp only at this; rw [e] at this; exact this
    · change 1 ≤ b at p; change b < 1 + Γ.nh + Γ.na at q; by_cases c : b ≤ Γ.nh
      · refine bk_congr (fun j hj => ?_) ((hh (b - 1) (by omega)).1); simp only [blk, w]; rw [if_neg (by omega), if_pos (by omega)]; congr 1 <;> omega
      · refine bk_congr (fun j hj => ?_) ((ha (b - 1 - Γ.nh) (by omega)).1); simp only [blk, w]; rw [if_neg (by omega), if_neg (by omega)]; congr 1 <;> omega
    · obtain ⟨r', m', rfl⟩ := List.mem_map.1 (List.mem_toArray.1 m); rw [holds_norm, ren_holds, e]; exact hr r' m'
/-! ## The remaining fresh words are functions of the words that the verifier's checks read -/
def isIn (B c : Nat) : Bool := c ≤ 8 || (256 ≤ c && c < 2 ^ 24 && (c % 256 == 166 || 168 ≤ c % 256 && c % 256 < 180 || 184 ≤ c % 256 && c % 256 < 188)) || (2 ^ 24 + B ≤ c && c < 2 ^ 24 + B + 144)
def kn (B : Nat) (A : Array Bool) (c : Nat) : Bool := isIn B c || (2 ^ 24 ≤ c && A.getD (c - 2 ^ 24) false)
def step (B : Nat) (r : RowChecker.Row) (A : Array Bool) (f : T → K) : Array Bool :=
  if r.ps.all fun p => (p.1 ++ p.2).all fun e => kn B A e.1 then
    match (norm (cp f r.c)).filter fun e => !kn B A e.1 with
    | [e] => if e.2 ≠ T.zero ∧ 2 ^ 24 ≤ e.1 then A.setIfInBounds (e.1 - 2 ^ 24) true else A
    | _ => A
  else A
def sweep (B : Nat) (rs : List RowChecker.Row) (A : Array Bool) : Array Bool := rs.foldl (fun A r => [T.c0, T.c1, T.c2].foldl (step B r) A) A
def Ag (B : Nat) (A : Array Bool) (σ σ' : Nat → K) : Prop := ∀ c, kn B A c → σ c = σ' c
theorem lcv_ag {p : Nat → Bool} {σ σ' : Nat → K} (h : ∀ c, p c → σ c = σ' c) (l : Lc) :
    fadd (lcv σ l) (lcv σ' l) = fadd (lcv σ (l.filter fun e => !p e.1)) (lcv σ' (l.filter fun e => !p e.1)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ih := congrArg iF ih; rw [List.filter_cons]; cases c : p e.1
    · simp only [Bool.not_false, if_true, lcv_cons]; tf; simp only [iF_add] at ih; linear_combination ih
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, lcv_cons, h _ c]; tf; simp only [iF_add] at ih; linear_combination ih + iF e.2 * iF (kT (σ' e.1)) * f2
theorem step_ag {B r A f σ σ'} (hf : f ∈ [T.c0, T.c1, T.c2]) (h : r.Holds σ) (h' : r.Holds σ') (a : Ag B A σ σ') : Ag B (step B r A f) σ σ' := by
  unfold step; split
  · next k =>
    split
    · next e he =>
      split
      · next nz =>
        have l : ∀ l : Lc, (l.all fun e => kn B A e.1) → lcv σ l = lcv σ' l := fun l hl => by
          have := lcv_ag a l; rw [List.filter_eq_nil_iff.2 (by simpa using hl)] at this; exact (fadd_eq _ _).1 (this.trans (by simp)).symm
        have d : ∀ ps : List (Lc × Lc), (ps.all fun p => (p.1 ++ p.2).all fun e => kn B A e.1) → dotv σ ps = dotv σ' ps := by
          intro ps; induction ps with
          | nil => exact fun _ => rfl
          | cons p ps ih => intro x; simp only [List.all_cons, List.all_append, Bool.and_eq_true] at x ih; simp only [dotv, l _ x.1.1, l _ x.1.2, ih x.2]
        have c : lcv σ (cp f r.c) = lcv σ' (cp f r.c) := by
          have e : lcv σ r.c = lcv σ' r.c := h.symm.trans ((d _ k).trans h'); have := comps σ r.c; have := comps σ' r.c
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl <;> simp only [cp, *]
        have q := lcv_ag a (norm (cp f r.c)); rw [he, lcv_norm, lcv_norm, c, fadd_self, fadd_eq] at q; simp only [lcv_cons, lcv_nil, fadd_zero] at q
        have q : σ e.1 = σ' e.1 := kT_inj (iF_inj (mul_left_cancel₀ (fun z => nz.1 ((iF_eq_zero _).1 z)) (by rw [← iF_mul, q, iF_mul])))
        intro x hx; by_cases ex : x = e.1
        · rw [ex]; exact q
        · apply a; revert hx; simp only [kn, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          refine Or.imp id fun ⟨u, v⟩ => ⟨u, ?_⟩; split at v
          · have := nz.2; omega
          · exact v
      · exact a
    · exact a
  · exact a
/-- two assignments that satisfy the rows and agree on ak, msg, the inputs and values of the calls and the index bits agree on every word the sweep marks -/
theorem alg_det {B n σ σ'} (rs : List RowChecker.Row) (h : ∀ r ∈ rs, r.Holds σ ∧ r.Holds σ') (a : ∀ c, isIn B c → σ c = σ' c) : Ag B (sweep B rs (.replicate n false)) σ σ' := by
  have : ∀ A, Ag B A σ σ' → Ag B (sweep B rs A) σ σ' := by
    induction rs with
    | nil => exact fun _ x => x
    | cons r rs ih =>
      intro A x; have p := h r (by simp)
      exact ih (fun r m => h r (by simp [m])) _ (step_ag (by simp) p.1 p.2 (step_ag (by simp) p.1 p.2 (step_ag (by simp) p.1 p.2 x)))
  refine this _ fun c k => a c ?_; simp only [kn, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at k; split at k <;> simpa using k
end SignatureCalls
#print axioms SignatureCalls.alg_det
#print axioms SignatureCalls.ap_hash
