import Coordinator.DFaceC
import Honest.FRowB
import Honest.FPh2
/-! Strings under streams, and their places in message 3. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
open Hon
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {b : Bat} {i : Place}

theorem fb_slab {a : Bytes} {y n m : Nat} (h : (cut a y m).length = m) (hn : n ≤ m) : slab a y n = (cut a y m).take n := by
  unfold cut at h ⊢
  rw [List.length_take, List.length_drop] at h
  refine List.ext_getElem (by simp only [slab, PB.Alg.tab_len, List.length_take, List.length_drop]; omega) fun t h1 h2 => ?_
  simp only [slab, PB.Alg.tab_len] at h1
  simp only [slab, tab, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
theorem fb_zero : ∀ (n : Nat) (a c : Bytes), a.length = n → c.length = n → (xorB (xorB (zeros n) a) c = zeros n ↔ a = c)
  | 0, [], [], _, _ => by simp [xorB, zeros]
  | n + 1, x :: a, y :: c, h1, h2 => by
    have ih := fb_zero n a c (by simpa using h1) (by simpa using h2)
    unfold xorB zeros at ih ⊢
    simp only [List.replicate_succ, List.zipWith_cons_cons, List.cons.injEq, Nat.zero_xor, ih]
    refine and_congr_left fun _ => ⟨fun e => ?_, fun e => by rw [e, Nat.xor_self]⟩
    have := congrArg (· ^^^ y) e
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using this
  | 0, _ :: _, _, h, _ | 0, [], _ :: _, _, h | _ + 1, [], _, h, _ | _ + 1, _ :: _, [], _, h => by simp at h
theorem fb_take (a c : Bytes) (n : Nat) : (xorB a c).take n = xorB (a.take n) (c.take n) := List.take_zipWith
theorem fb_head (g : Nat → Y) {n : Nat} (h : 0 < n) : ((tab n g).flatMap bytesOf).take 64 = (bytesOf (g 0)).take 64 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [tab, List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.take_append_of_le_length (by rw [lb_bytes])]
theorem fb_len (pt : Nat → Bytes) (c : Bytes) : (under o pt c).length = c.length := (xor_cancel (by rw [lb_rows, PB.Alg.tab_len]; omega)).2
theorem fb_twice (pt : Nat → Bytes) (c : Bytes) : under o pt (under o pt c) = c := by
  rw [under, fb_len]; exact (xor_cancel (by rw [lb_rows, PB.Alg.tab_len]; omega)).1
theorem fb_under (pt : Nat → Bytes) {c : Bytes} (h : 64 ≤ c.length) : (under o pt c).take 64 = xorB (c.take 64) ((bytesOf (o.H (pt 0))).take 64) := by
  rw [under, fb_take, fb_head _ (by omega)]
/-- A text that starts with zeros, shut under pt, opens under pt' exactly if the streams start alike. -/
theorem fb_opens (pt pt' : Nat → Bytes) (v : Bytes) : let c := under o pt (zeros 64 ++ v)
    ((under o pt' c).take 64 = zeros 64 ↔ (bytesOf (o.H (pt 0))).take 64 = (bytesOf (o.H (pt' 0))).take 64) ∧
    under o pt' (c.take 64) = (under o pt' c).take 64 := by
  intro c
  have l : 64 ≤ (zeros 64 ++ v).length := by rw [List.length_append, zeros, List.length_replicate]; omega
  have l' : 64 ≤ c.length := by rw [fb_len]; exact l
  have t : (c.take 64).length = 64 := by rw [List.length_take]; omega
  refine ⟨?_, ?_⟩
  · rw [fb_under _ l', fb_under _ l, List.take_left' (show (zeros 64).length = 64 from List.length_replicate)]
    exact fb_zero 64 _ _ (by rw [List.length_take, lb_bytes]; rfl) (by rw [List.length_take, lb_bytes]; rfl)
  · rw [fb_under _ l', ← List.take_of_length_le (l := under o pt' (c.take 64)) (i := 64) (by rw [fb_len, t]), fb_under _ (by omega),
      List.take_take, Nat.min_self]
theorem fb_part (j : Nat) (κ v : List FP) : evalH o.H (partProg j κ v) = under o (partPt j κ) (zeros 64 ++ encP v) := by
  unfold partProg under
  dsimp only
  rw [Skel.Prog.map, lb_bind o.H (lb_all o.H _).1, (lb_all o.H _).2, tab, tab, List.map_map, rb_pack]; rfl
theorem fb_encResp (g : Nat) (κ : List FP) {z : List Fq} (hz : z.length = 1792) :
    evalH o.H (encRespProg g κ z) = under o (encRespPt g κ) (zeros 64 ++ encQ z) := by
  have e : encRespText z = zeros 64 ++ encQ z := rfl
  rw [lb_encResp, under, ← e, lb_tlen hz]
theorem fb_readQ {n : Nat} {z : List Fq} (h : z.length = n) : readQ n (encQ z) = some z := by
  have ex : ∃ y : List Fq, y.length = n ∧ encQ y = encQ z := ⟨z, h, rfl⟩
  unfold readQ
  rw [dif_pos ex, encQ_inj' (choose_spec ex).2]

/-- The places in a message of a first part, m strings of one length, and n further strings. -/
theorem fb_lay (A : Bytes) (F G : Nat → Bytes) (m n : Nat) {c : Nat} (hF : ∀ j, (F j).length = c) :
    let x := A ++ (tab m F).flatten ++ (tab n G).flatten; let y := fun g => A.length + c * m + ((List.range g).map fun u => (G u).length).sum
    x.length = y n ∧ x.take A.length = A ∧ (∀ j, j < m → slab x (A.length + c * j) c = F j) ∧
      ∀ g, g < n → ∀ r, r ≤ (G g).length → slab x (y g) r = (G g).take r := by
  intro x y
  have l : (tab m F).flatten.length = c * m := by rw [tab, ← List.flatMap_def, length_flat fun u _ => hF u, List.length_range]
  refine ⟨?_, ?_, fun j hj => ?_, fun g hg r hr => ?_⟩
  · simp only [x, y, List.length_append, l]
    rw [List.length_flatten, tab, List.map_map]; rfl
  · simp only [x]; rw [List.append_assoc, List.take_left]
  · have e := cut_flatten (l := tab m F) (n := c) (fun b hb => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 hb; exact hF _) A (tab n G).flatten (k := j)
      (by rw [PB.Alg.tab_len]; exact hj)
    rw [PB.Alg.tab_getD, if_pos hj] at e
    rw [fb_slab (m := c) (by rw [e, hF]) (Nat.le_refl _), e, List.take_of_length_le (by rw [hF])]
  · have e := rb_cut G (A ++ (tab m F).flatten) hg
    rw [List.length_append, l] at e
    rw [fb_slab (m := (G g).length) (by rw [e]) hr, e]

theorem fb_zlen (a c : Sec) (n : Nat) (x : Sig.NP Int) : (zShare a c n x).length = 1792 := PB.Alg.tab_len _ _
attribute [local irreducible] evalH zShare encRespProg partProg Bat.chalIx Bat.cs
theorem fb_encResp_eq : (tru o U s hon P b).encResp i =
    shutT o s (proc P b i) (.encResp (tru o U s hon P b).chalIx ((b.cs o s).getD (tru o U s hon P b).chalIx 0)) := rfl
section
variable (B : Base o U s hon P b) (h : (tru o U s hon P b).act i)
include B h
theorem fb_plen (z : Sec) (Z : List (Nat × FP)) (j : Nat) : (partOf (s.partySlotAt i) z s.I Z j).length = s.part := by
  obtain ⟨-, ok, -, -, e1, e2, e3, -⟩ := act_facts B h
  obtain ⟨_, _, _, _, -, -, rd⟩ := B.sheet
  have f := (sok_of rd).f
  rw [e3, partOf, part_len ok (e1 ▸ h.1), partLen, Sheet.part, ← e1, ← e2]
  omega
/-- Message 3 and its strings. -/
theorem fb_m3 (lk : Nat) : let V := tru o U s hon P b; let Q := proc P b i
    (V.m3 i lk).length = s.encRespAt lk (2 * s.n) ∧ (V.m3 i lk).take (lenP s.part) = encP (V.ent i 2) ∧
    (∀ j, j + 1 < s.n → slab (V.m3 i lk) (s.partAt (j + 1)) (64 + lenP s.part) =
      under o (partPt (j + 1) (keyO Q.out (phNo s.I) j 0)) (zeros 64 ++ encP (V.ent i (3 + j)))) ∧
    ∀ g, g < 2 * s.n → let c := shutT o s Q (.encResp g ((b.cs o s).getD g 0))
      slab (V.m3 i lk) (s.encRespAt lk g) 64 = c.take 64 ∧ (lk.testBit g = true → slab (V.m3 i lk) (s.encRespAt lk g) 5440 = c) := by
  intro V Q
  have en : ∀ j, V.ent i (2 + j) = partOf (s.partySlotAt i) Q.out s.I (b.opens o s) j := fun j => by
    show b.entT o s Q.out Q.share.sec i (2 + j) = _
    rw [Bat.entT, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have z : (b.cs o s).zipIdx = (List.range (2 * s.n)).map fun n => ((b.cs o s).getD n 0, n) := by
    rw [← cs_len (o := o) (b := b)]
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp at h1; simp [h1]
  have e : V.m3 i lk = encP (V.ent i 2) ++ (tab (s.n - 1) fun j => shutT o s Q (.part (s.partySlotAt i) (b.opens o s) (j + 1))).flatten ++
      (tab (2 * s.n) fun g => sent lk (.encResp g ((b.cs o s).getD g 0)) (shutT o s Q (.encResp g ((b.cs o s).getD g 0)))).flatten := by
    show encP (V.ent i 2) ++ List.flatten _ = _
    rw [shuts, List.map_append, List.flatten_append, z, List.append_assoc]
    simp only [tab, List.map_map]
    rfl
  have l0 : (encP (V.ent i 2)).length = lenP s.part := by rw [length_encP, show V.ent i 2 = _ from en 0, fb_plen B h]
  have p : ∀ j, shutT o s Q (.part (s.partySlotAt i) (b.opens o s) (j + 1)) =
      under o (partPt (j + 1) (keyO Q.out (phNo s.I) j 0)) (zeros 64 ++ encP (V.ent i (3 + j))) := fun j => by
    rw [show 3 + j = 2 + (j + 1) by omega, en, ← fb_part]; rfl
  have l3 : ∀ u, (shutT o s Q (.encResp u ((b.cs o s).getD u 0))).length = 5440 := fun u => rb_encResp _ _ _ (fb_zlen ..)
  have l4 : ∀ u, (sent lk (.encResp u ((b.cs o s).getD u 0)) (shutT o s Q (.encResp u ((b.cs o s).getD u 0)))).length =
      if lk.testBit u then 5440 else 64 := fun u => by
    show List.length (if lk.testBit u then _ else _) = _
    split
    · exact l3 u
    · rw [List.length_take, l3]; rfl
  have k := fb_lay (encP (V.ent i 2)) (fun j => shutT o s Q (.part (s.partySlotAt i) (b.opens o s) (j + 1)))
    (fun g => sent lk (.encResp g ((b.cs o s).getD g 0)) (shutT o s Q (.encResp g ((b.cs o s).getD g 0)))) (s.n - 1) (2 * s.n) (c := 64 + lenP s.part)
    fun j => by
      rw [p, fb_len, List.length_append, length_encP, show 3 + j = 2 + (j + 1) by omega, en, fb_plen B h, zeros, List.length_replicate]
  dsimp only at k
  rw [← e] at k
  simp only [l0, l4] at k
  obtain ⟨k1, k2, k3, k4⟩ := k
  refine ⟨k1, k2, fun j hj => (k3 j (by omega)).trans (p j), fun g hg => ⟨(k4 g hg 64 (by split <;> omega)).trans ?_, fun t => ?_⟩⟩
  · show List.take 64 (if lk.testBit g then _ else _) = _
    split
    · rfl
    · rw [List.take_take, Nat.min_self]
  · refine (k4 g hg 5440 (by rw [if_pos t])).trans ?_
    show List.take 5440 (if lk.testBit g then _ else _) = _
    rw [if_pos t, List.take_of_length_le (by rw [l3])]
/-- The key and the encrypted share of the response of the challenge. -/
theorem fb_chalIx (c : (tru o U s hon P b).chalIx < 6) : let V := tru o U s hon P b
    V.chalIx < 2 * s.n ∧ V.key i (V.chalIx / 2) = keyOf (proc P b i).out (phNo s.I) V.chalIx ∧ (V.z i).length = 1792 ∧
    V.encResp i = under o (encRespPt V.chalIx (V.key i (V.chalIx / 2))) (zeros 64 ++ encQ (V.z i)) := by
  intro V
  obtain ⟨a1, a2⟩ := ((faceC B).chalIx i h).2.2 c
  have k : V.key i (V.chalIx / 2) = keyOf (proc P b i).out (phNo s.I) V.chalIx := by
    show keyO _ _ _ (V.b (V.chalIx / 2)) = _
    rw [a2]; rfl
  have l : (V.z i).length = 1792 := fb_zlen ..
  refine ⟨by have : V.chalIx / 2 < s.n := a1; omega, k, l, ?_⟩
  rw [k, ← fb_encResp _ _ l]; rfl
end
end Threshold.Moulin.Out
