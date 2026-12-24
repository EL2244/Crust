import Model.PW.TopA
/-! The entries of funR as answers of the first dealer. -/
namespace E2E.PW.Tp
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
attribute [local instance] Semiring.natCast Ring.intCast

theorem rows_glue (k : FKey) (B : HBat) (x : Base) (I : List Nat) {ts : List Nat} (er : Er) {cs : Ch} (h : cs.length ≤ 2 * ts.length) :
    rowsOf k (glue B x) I ts er cs = rowsOf k B I ts er cs := by
  unfold rowsOf
  refine List.map_congr_left fun y m => ?_
  obtain ⟨z, e⟩ : ∃ z, ∀ old, setKit old ts er (y.2.1 / 2) = z := ⟨_, fun _ => by unfold setKit; exact if_pos (wt_ts h m)⟩
  simp only [HBat.v, HBat.bit, e]
  rfl
theorem zip_left {α β γ : Type} (f : α → β → γ) : ∀ (t : List α) (a b : List β), t.length ≤ a.length →
    List.zipWith f t (a ++ b) = List.zipWith f t a
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => absurd h (by simp)
  | x :: t, y :: a, b, h => by
    rw [List.cons_append, List.zipWith_cons_cons, List.zipWith_cons_cons, zip_left f t a b (Nat.le_of_succ_le_succ h)]
theorem flat64 : ∀ l : List Y, (l.flatMap bytesOf).length = 64 * l.length
  | [] => rfl
  | y :: l => by
    have : (bytesOf y).length = 64 := by simp [bytesOf]
    rw [List.flatMap_cons, List.length_append, flat64 l, this, List.length_cons]; omega
theorem xor_cut (O : Bytes → Y) (t : Bytes) (f : Nat → Bytes) {m n : Nat} (h : t.length ≤ 64 * m) (hm : m ≤ n) :
    xorY t ((tab n f).map O) = xorY t ((tab m f).map O) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold xorY tab
  rw [List.range_add, List.map_append, List.map_append, List.flatMap_append]
  exact zip_left _ _ _ _ (by rw [flat64, List.length_map, List.length_map, List.length_range]; exact h)
theorem under_part (O : Bytes → Y) (j : Nat) (x v : List FP) (h : (List.replicate 64 0 ++ packP v).length ≤ 64 * 268) (g : Bytes → Rat) :
    (under O (partProg j x v)).E g = g (xorY (List.replicate 64 0 ++ packP v) ((tab 268 (partPt j x)).map O)) := by
  unfold partProg
  generalize List.replicate 64 0 ++ packP v = t at h ⊢
  rw [xor_cut O t _ (m := (t.length + 63) / 64) (by omega) (by omega)]
  simp only []
  rw [under_map, under_askAll]; rfl
theorem under_encResp' (O : Bytes → Y) (j : Nat) (x : List FP) (z : List Fq) (g : Bytes → Rat) :
    (under O (encRespProg j x z)).E g = g (xorY (encRespText z) ((tab 61 (encRespPt j x)).map O)) := by
  rw [encRespProg, under_map, under_askAll]; rfl
theorem under_mu (O : Bytes → Y) (k : Key) (M : Bytes) (g : Y → Rat) : (under O (muProg k M)).E g = g (O (bytesOf (O k.pk) ++ M)) := by
  simp only [muProg, askH, under_bind, under_ask, under_ret]
theorem under_pickP (O : Bytes → Y) (E k sh B V M ψ) {I} (h : (nonces I).length ≤ 3) (g : Option Ch → Rat) :
    (under O (pickP E k sh B V M ψ I)).E g = g (picked O E k sh B V M ψ I) := by
  unfold pickP picked
  rw [if_neg (Nat.not_lt.2 h), under_bind, under_mu, under_map, under_pickSeed]
theorem picked_cs {O E k sh B V M ψ I cs} (h : picked O E k sh B V M ψ I = some cs) : cs.length = 2 * (nonces I).length := by
  obtain ⟨ys, a, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [flatP_len, mapM_len _ a, List.length_map, List.length_zipIdx, List.length_map]

/-- The entries after the test, for the outputs o, the key ky and the sides L. -/
structure Ent (O : Bytes → Y) (E : Env) (B : HBat) (V : Views) (I : List Nat) (y : Dat) (i : Id) (o ky : Sec) (L : List (Nat × FP)) : Prop where
  row : AH.vec (form E o ky (.row (V.partySlot B i) I L)) = (ans0 O B V y i (.row I)).1
  part : ∀ j, 0 < j → j < (nonces I).length → ∀ g : AH → Rat,
    (under O (shut o ky I (.part (V.partySlot B i) L j))).E (fun z => g (.bytes z)) = g (ans0 O B V y i (.part I j)).1
  encResp : ∀ j, j < 2 * (nonces I).length → ∀ g : AH → Rat,
    (under O (shut o ky I (.encResp j (y.cs.getD j 0)))).E (fun z => g (.bytes z)) = g (ans0 O B V y i (.encResp I j)).1
  key : ∀ j, j < 2 * (nonces I).length → keyOf o (phNo I) j = keyX (y.T i i) j
  chk : ∀ j ys, j < (nonces I).length → AH.vec (form E o ky (.chk (V.partySlot B i) I j ys)) = (ans0 O B V y i (.chk I j ys)).1
attribute [local irreducible] partOf partY keyO keyX encRespText zShare TermOk termA partProg encRespProg tab packP slot11 acc in
theorem ent_of (O : Bytes → Y) (E : Env) {B : HBat} {V : Views} {I : List Nat} {y : Dat} {i : Id} {o ky : Sec} {L : List (Nat × FP)} (s : Shape I)
    (hp : ∀ j, j < (nonces I).length → partOf (V.partySlot B i) o I L j = partY B V I y i j)
    (hk : ∀ u, u < 8 → keyO o (phNo I) (pos u) (sgn u) = keyX (y.T i i) u)
    (hl : ∀ g, g < 2 * (nonces I).length → encRespText (zShare o ky ((nonces I).getD (g / 2) 0) (y.cs.getD g 0)) = text B V I y i g)
    (hc : ∀ j, j < 3 → ∀ l ∈ (V.partySlot B i).peers, ∀ z, TermOk o (phNo I) j l z ↔ z.tail = termA (acc V B.H y.T (phNo I) i) j l (z.headD 0))
    (ht : ∀ u, (text B V I y i u).length ≤ 64 * if u < 6 then 61 else 268) : Ent O E B V I y i o ky L := by
  have n3 := nonces_le s
  have n0 : 0 < (nonces I).length := by
    have := s.2.1; simp only [nonces, List.length_map, List.length_dropLast]; omega
  have ky' : ∀ j, j < 2 * (nonces I).length → keyOf o (phNo I) j = keyX (y.T i i) j := fun j hj => by
    have j6 : j < 6 := by omega
    rw [← hk j (by omega)]; unfold keyOf pos sgn; rw [if_pos j6, if_pos j6]
  refine ⟨?_, fun j j0 hj g => ?_, fun j hj g => ?_, ky', fun j ys hj => ?_⟩
  · show AH.vec ⟨partOf (V.partySlot B i) o I L 0, []⟩ = AH.vec ⟨partY B V I y i 0, []⟩
    rw [hp 0 n0]
  · have j6 : ¬ j + 5 < 6 := by omega
    have a := hk (j + 5) (by omega)
    have b := ht (j + 5)
    have c : text B V I y i (j + 5) = List.replicate 64 0 ++ packP (partY B V I y i j) := by
      unfold text; rw [if_neg j6, Nat.add_sub_cancel]
    unfold pos sgn at a
    rw [if_neg j6, if_neg j6, show j + 5 - 6 = j - 1 by omega] at a
    rw [if_neg j6, c] at b
    show (under O (partProg j (keyO o (phNo I) (j - 1) 0) (partOf (V.partySlot B i) o I L j))).E _ =
      g (.bytes (xorY (text B V I y i (j + 5)) ((usePts (j + 5) (keyX (y.T i i) (j + 5))).map O)))
    rw [hp j hj, a, under_part O _ _ _ b, c]
    unfold usePts; rw [if_neg j6, Nat.add_sub_cancel]
  · have j6 : j < 6 := by omega
    show (under O (encRespProg j (keyOf o (phNo I) j) (zShare o ky ((nonces I).getD (j / 2) 0) (y.cs.getD j 0)))).E _ =
      g (.bytes (xorY (text B V I y i j) ((usePts j (keyX (y.T i i) j)).map O)))
    rw [under_encResp', hl j hj, ky' j hj]
    unfold usePts; rw [if_pos j6]
  · simp only [form, ans0]
    refine congrArg (fun l => AH.vec ⟨l, []⟩) (List.map_congr_left fun x m => ?_)
    have q := hc j (by omega) x.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 m)) (slot11 ys x.2)
    by_cases c : TermOk o (phNo I) j x.1 (slot11 ys x.2)
    · rw [if_pos c, if_pos (q.1 c)]
    · rw [if_neg c, if_neg fun d => c (q.2 d)]

def Sh (V : Views) (I : List Nat) : Prop := Shape I ∧ phNo I < min nPh (V.vt.length / 3)
structure Frm (O : Bytes → Y) (E : Env) (k : FKey) (C B : HBat) (V : Views) (κ : Nat → List FP) (c : Nat × Nat → Cell) (i : Id) : Prop where
  seed : ∀ I, Sh V I → (tab 10 fun e => (C.d.ex (8192 * phNo I + e) : FP)) = κ (phNo I)
  psi : ∀ I, Sh V I → ∀ M, AH.vec (form E (V.out k C i) (V.key k i) (.psi I M)) = psiAns E V I i M (κ (phNo I))
  v : ∀ I, Sh V I → ∀ cs : Ch, cs.length = 2 * (nonces I).length →
    AH.vec (form E (V.out k C i) (V.key k i) (.v (tab 2816 fun n => (C.d.sh n : FP)) I (V.rows I cs))) = vAns E B V I (datAt k B c I cs) i
  ent : ∀ I, Sh V I → ∀ cs : Ch, cs.length = 2 * (nonces I).length →
    Ent O E B V I (datAt k B c I cs) i (V.out k C i) (V.key k i) (V.opens k C I cs)
theorem vAns_glue (E B x V I y i) : vAns E (glue B x) V I y i = vAns E B V I y i := rfl
theorem partY_glue (B x V I y i j) : partY (glue B x) V I y i j = partY B V I y i j := rfl
theorem text_glue (B x V I y i j) : text (glue B x) V I y i j = text B V I y i j := by unfold text; rw [partY_glue]
theorem frm (hF : StForms) (hT : StText) (O : Bytes → Y) (E : Env) {k B V κ c x i} (ok : BatOk B) (vo : V.Ok B)
    (fit : Fits k (glue B x) V κ c) (hi : i ∈ B.H) : Frm O E k (glue B x) B V κ c i := by
  have a := fun I (s : Sh V I) => hF E k (glue B x) V κ c ok (ok_glue vo x) fit i hi I s.1 s.2
  have r : ∀ (I : List Nat) (cs : Ch), cs.length = 2 * (nonces I).length → datOf cs (rowsOf k (glue B x) I (tsOf I)
      ((c (phNo I, 0)).er.take (nonces I).length) cs) (c (phNo I, 1)).T = datAt k B c I cs := fun I cs l => by
    rw [rows_glue k B x I _ (by simp only [tsOf, tab, List.length_map, List.length_range]; omega)]; rfl
  refine ⟨fun I s => (fit.ph _ s.2).1.symm, fun I s => (a I s).1, fun I s cs l => ?_, fun I s cs l => ?_⟩
  · have b := ((a I s).2 cs l).1
    rw [r I cs l, vAns_glue] at b
    exact b
  · have b := ((a I s).2 cs l).2
    rw [r I cs l] at b
    simp only [partY_glue, text_glue] at b
    exact ent_of O E s.1 b.1 b.2.1 b.2.2.1 b.2.2.2 fun u => (hT B V ok vo I _ i u).2.1 hi

end E2E.PW.Tp
