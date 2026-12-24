import Faest.Proof.CSByte
import Faest.Proof.CSHom
/-! The list gadgets in the plain algebra, on bit-valued inputs. -/
namespace Faest
variable {n : Nat}

local notation "cb" => ZK.cbyte (pz n)

private theorem tab_succ' {α : Type} (n : Nat) (f : Nat → α) : tab (n + 1) f = tab n f ++ [f n] := by
  simp [tab, List.range_succ]
private theorem tab_congr' {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) :
    tab n f = tab n g := List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
private theorem four_eq {α : Type} {a b c d a' b' c' d' : α} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : [a, b, c, d] = [a', b', c', d'] := by rw [h1, h2, h3, h4]
private theorem addBytes_len (a b : List B8) : (addBytes a b).length = min a.length b.length := by
  simp [addBytes]
private theorem roundKey_len {α : Type} {N m j : Nat} {k : List α} (hk : k.length = 4 * N * m)
    (hj : j < m) : (roundKey N k j).length = 4 * N := by
  have : 4 * N * (j + 1) ≤ 4 * N * m := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at this
  simp only [roundKey, List.length_take, List.length_drop, hk]; omega

theorem flip_plain (n : Nat) (a : B8) :
    { ZK.cbyte (pz n) a with b0 := (pz n).A.add (ZK.cbyte (pz n) a).b0 ((pz n).cbit true) } =
      ZK.cbyte (pz n) (a + 1) := flip0_cb a

theorem addBits_plain (a b : List B8) :
    (pz n).addBits (a.map cb) (b.map cb) = (addBytes a b).map cb :=
  (map_zipWith' (fun x y => (addByte_cb x y).symm) a b).symm

theorem getD_cb (l : List B8) (i : Nat) : (l.map cb).getD i (pz n).z8 = cb (l.getD i 0) := by
  rw [pz_z8, ← map_getD]

theorem keyExpFwd_plain (p : OWF) (w : List B8) :
    (pz n).keyExpFwd p (w.map cb) = (p.keyFwdB w).map cb := by
  unfold ZK.keyExpFwd OWF.keyFwdB
  rw [← List.map_take]
  have key : ∀ (l : List Nat) (y0 : List B8) (i0 : Nat),
      (l.foldl (init := (y0.map cb, i0)) fun (y, iwd) j =>
        if j % p.Nk = 0 ∨ (p.Nk > 6 ∧ j % p.Nk = 4) then (y ++ word (w.map cb) iwd, iwd + 1)
        else (y ++ (pz n).addBits (word y (j - p.Nk)) (word y (j - 1)), iwd)).1 =
      (l.foldl (init := (y0, i0)) fun (y, iwd) j =>
        if j % p.Nk = 0 ∨ (p.Nk > 6 ∧ j % p.Nk = 4) then (y ++ word w iwd, iwd + 1)
        else (y ++ addBytes (word y (j - p.Nk)) (word y (j - 1)), iwd)).1.map cb := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons j l ih =>
      intro y0 i0
      simp only [List.foldl_cons]
      split
      · rw [← ih, List.map_append, map_word]
      · rw [← ih, List.map_append, ← addBits_plain, map_word, map_word]
  exact key _ _ _

theorem keyExpBkwd_plain (p : OWF) (x k : List B8) :
    (pz n).keyExpBkwd p (x.map cb) (k.map cb) = (p.keyBkwdB x k).map cb := by
  simp only [ZK.keyExpBkwd, OWF.keyBkwdB, map_tab, getD_cb, addByte_cb, addcByte_cb]
  congr; funext j
  split <;> exact inverseAffine_cb _

theorem keyExpCstrnts_plain (hn : StdN n) (p : OWF) (w : List B8) :
    (pz n).keyExpCstrnts p (w.map cb) =
      ((p.keyCstrB w).map (fun c => (emb n c, 2)), (p.keyFwdB w).map cb) := by
  simp only [ZK.keyExpCstrnts, OWF.keyCstrB, keyExpFwd_plain, ← List.map_drop, keyExpBkwd_plain,
    ← map_word, ← map_rotWord, ← apply_ite (List.map cb), getD_cb, squareAndCombine_cb,
    byteCombine_cb, pz_mul, pz_add, map_flatten_tab, List.map_cons, List.map_nil, emb_add,
    emb_mul hn]
  rfl

theorem flatten_tab_four {α : Type} (N : Nat) (f : Nat → α) :
    (tab N fun c => [f (4 * c), f (4 * c + 1), f (4 * c + 2), f (4 * c + 3)]).flatten = tab (4 * N) f := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [tab_succ', List.flatten_append, ih, show 4 * (N + 1) = 4 * N + 1 + 1 + 1 + 1 by omega]
    simp [tab_succ']

theorem mixColumns_eq (N : Nat) (s : List B8) : mixColumns N s = (tab N fun c =>
    let x (r : Nat) := s.getD (4 * c + r) 0
    [byte 2 * x 0 + byte 3 * x 1 + x 2 + x 3, byte 2 * x 1 + byte 3 * x 2 + x 3 + x 0,
     byte 2 * x 2 + byte 3 * x 3 + x 0 + x 1, byte 2 * x 3 + byte 3 * x 0 + x 1 + x 2]).flatten := by
  rw [mixColumns, ← flatten_tab_four]
  congr; funext c
  have e0 : 4 * c / 4 = c ∧ 4 * c % 4 = 0 := by omega
  have e1 : (4 * c + 1) / 4 = c ∧ (4 * c + 1) % 4 = 1 := by omega
  have e2 : (4 * c + 2) / 4 = c ∧ (4 * c + 2) % 4 = 2 := by omega
  have e3 : (4 * c + 3) / 4 = c ∧ (4 * c + 3) % 4 = 3 := by omega
  simp only [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

theorem byte_three : byte 3 = byte 2 + 1 := by decide
theorem byte_one : byte 1 = 1 := by decide

theorem bitwiseMixColumns_plain (N : Nat) (s : List B8) :
    (pz n).bitwiseMixColumns N (s.map cb) = (mixColumns N s).map cb := by
  simp only [ZK.bitwiseMixColumns, mixColumns_eq, map_flatten_tab, getD_cb, xtimeBits_cb, addByte_cb,
    List.map_cons, List.map_nil, byte_three]
  congr; funext c
  generalize s.getD (4 * c + 0) 0 = x0, s.getD (4 * c + 1) 0 = x1, s.getD (4 * c + 2) 0 = x2,
    s.getD (4 * c + 3) 0 = x3
  exact four_eq (congrArg _ (by grind)) (congrArg _ (by grind)) (congrArg _ (by grind))
    (congrArg _ (by grind))

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) {i : Nat} (h : i < l.length) (d : α) (e : β) :
    (l.map f).getD i e = f (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem mixColumnsBytes_plain (hn : StdN n) (N : Nat) (s : List B8) (h : s.length = 4 * N) :
    (pz n).mixColumnsBytes N (s.map fun c => (emb n c, 7)) =
      (mixColumns N s).map fun c => (emb n c, 7) := by
  simp only [ZK.mixColumnsBytes, mixColumns_eq, map_flatten_tab]
  congr 1
  apply tab_congr'
  intro c hc
  have g (r : Nat) (hr : r < 4) : (s.map fun c => (emb n c, 7)).getD (4 * c + r) (pz n).z1 =
      (emb n (s.getD (4 * c + r) 0), 7) := getD_map_lt _ _ (by omega) _ _
  rw [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega)]
  have e1 : (pz n).lift8 (byte 1) = 1 := by rw [byte_one]; exact emb_one
  simp only [pz_smul, pz_add, List.map_cons, List.map_nil, emb_add, emb_mul hn, e1, Nat.max_self, emb]
  have := hn.isField
  exact four_eq (Prod.ext (by grind) rfl) (Prod.ext (by grind) rfl) (Prod.ext (by grind) rfl)
    (Prod.ext (by grind) rfl)

theorem shiftRows_plain {β : Type} (f : B8 → β) (e : β) {N : Nat} (hN : 0 < N) (s : List B8)
    (h : s.length = 4 * N) : shiftRows e N (s.map f) = (shiftRows 0 N s).map f := by
  simp only [shiftRows, map_tab]
  apply tab_congr'
  intro i _
  have := Nat.mod_lt (i / 4 + rowShift N (i % 4)) hN
  exact getD_map_lt _ _ (by omega) _ _

theorem addRoundKeyBytes_plain (s k : List B8) :
    (pz n).addRoundKeyBytes (s.map fun c => (emb n c, 7)) (k.map cb) =
      (addBytes s k).map fun c => (emb n c, 7) :=
  (map_zipWith' (fun x y => by rw [byteCombine_cb, pz_add, emb_add]; rfl) s k).symm

theorem inverseShiftRows_plain (N : Nat) (s : List B8) :
    (pz n).inverseShiftRows N (s.map cb) = (invShiftRowsB N s).map cb := by
  simp only [ZK.inverseShiftRows, invShiftRowsB, map_tab, getD_cb]

theorem encMid_plain (p : OWF) (o w k : List B8) (r : Nat) :
    (pz n).encMid p (o.map cb) (w.map cb) (k.map cb) r = (p.encMidB o w k r).map cb := by
  simp only [ZK.encMid, OWF.encMidB, ← map_roundKey, addBits_plain, apply_ite (List.map cb)]

theorem encState_plain (p : OWF) (i o w k : List B8) (r : Nat) :
    (pz n).encState p (i.map cb) (o.map cb) (w.map cb) (k.map cb) r =
      (p.encStateB i o w k r).map cb := by
  cases r <;> simp only [ZK.encState, OWF.encStateB, ← map_roundKey, addBits_plain, encMid_plain,
    bitwiseMixColumns_plain]

private theorem encStateB_len {p : OWF} {inp out w k : List B8} (h : p.EncLen inp out w k) {r : Nat}
    (hr : r < p.R / 2) : (p.encStateB inp out w k r).length = 4 * p.Nst := by
  cases r with
  | zero =>
    rw [OWF.encStateB, addBytes_len, roundKey_len h.k (by omega), h.inp, Nat.min_self]
  | succ r =>
    rw [OWF.encStateB, addBytes_len, roundKey_len h.k (by omega), show (mixColumns p.Nst _).length = 4 * p.Nst by simp [mixColumns, tab], Nat.min_self]

theorem encCstrnts_plain (hn : StdN n) {p : OWF} {inp out w k : List B8} (h : p.EncLen inp out w k) :
    (pz n).encCstrnts p (inp.map cb) (out.map cb) (w.map cb) (k.map cb) =
      (p.encCstrB inp out w k).map (fun c => (emb n c, 7)) := by
  simp only [ZK.encCstrnts, OWF.encCstrB, map_flatten_tab]
  congr 1
  apply tab_congr'
  intro r hr
  have hN : 0 < p.Nst := by rcases h.nst with e | e | e <;> omega
  have s1 : ∀ l : List B8, (l.map cb).map (pz n).sBoxEval = (l.map sbox).map fun c => (emb n c, 7) :=
    fun l => by simp only [List.map_map, Function.comp_def, sBoxEval_cb hn]
  have s2 : ∀ l : List B8, (l.map cb).map (pz n).inverseSBoxEval =
      (l.map invSbox).map fun c => (emb n c, 7) :=
    fun l => by simp only [List.map_map, Function.comp_def, inverseSBoxEval_cb hn]
  rw [encState_plain, encMid_plain, inverseShiftRows_plain, s1, s2,
    shiftRows_plain _ _ hN _ (by rw [List.length_map, encStateB_len h hr]),
    mixColumnsBytes_plain hn _ _ (by simp [shiftRows, tab]), ← map_roundKey, addRoundKeyBytes_plain]
  exact (map_zipWith' (fun x y => by rw [pz_add, emb_add]; rfl) _ _).symm

end Faest
