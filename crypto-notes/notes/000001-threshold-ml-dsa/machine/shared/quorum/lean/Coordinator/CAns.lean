import Coordinator.CHall
import Honest.LHear
import MoulinProg.HearN
import Moulin.JInjA
/-! The answers of honest parties in a dispute. -/
namespace Threshold.Moulin.Out.C
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Hon

abbrev pl (k : Nat) : Place := Fin.ofNat 256 k
theorem pl_val {k : Nat} (h : k < 128) : (pl k).val = k := Nat.mod_eq_of_lt (by omega)
theorem pl_self (j : Place) : pl j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
theorem pl_ne {k l : Nat} (hk : k < 128) (hl : l < 128) (h : k ≠ l) : pl k ≠ pl l := fun e => h (by rw [← pl_val hk, e, pl_val hl])
/-- The place of l among the others of i. -/
def ix (i l : Nat) : Nat := l - if i < l then 1 else 0
theorem fel_get {n i l : Nat} (h : l < n) (ne : l ≠ i) : ∀ k, l < k → (JPf.fel n i k)[ix i l]? = some (pl l)
  | k + 1, hk => by
    have e := JPf.fel_len n i k
    rw [JPf.fel_succ]
    by_cases c : l = k
    · subst c
      rw [if_pos ⟨h, ne⟩, List.getElem?_append_right (by unfold ix; rw [Nat.min_eq_left (by omega)] at e; omega),
        show ix i l - (JPf.fel n i l).length = 0 by unfold ix; rw [Nat.min_eq_left (by omega)] at e; omega]; rfl
    · have g := fel_get h ne k (by omega)
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 g).1, g]
variable {o : Ops} {m : Com} {d : Nat} {nm : Y} {x : File} {i j l : Nat}
theorem fel_facts (hN : m.N ≤ 128) (hi : i < m.N) : (fellows (cmtOf m d) (pl i)).length = m.N - 1 ∧
    ∀ l, l < m.N → l ≠ i → (fellows (cmtOf m d) (pl i))[ix i l]? = some (pl l) := by
  rw [JPf.fellows_eq, pl_val (by omega)]
  have e := JPf.fel_len m.N i 128
  rw [Nat.min_eq_right hN, if_pos hi] at e
  exact ⟨by show (JPf.fel m.N i 128).length = _; omega, fun l a b => fel_get a b 128 (by omega)⟩
theorem mem_fel (hN : m.N ≤ 128) (hi : i < m.N) (hl : l < m.N) (ne : l ≠ i) : pl l ∈ fellows (cmtOf m d) (pl i) :=
  List.mem_of_getElem? ((fel_facts hN hi).2 l hl ne)
theorem cut_fel (hN : m.N ≤ 128) (hi : i < m.N) (hl : l < m.N) (ne : l ≠ i) {G : Place → Bytes} {n : Nat} (hG : ∀ l, (G l).length = n) :
    cut ((fellows (cmtOf m d) (pl i)).map G).flatten (n * ix i l) n = G (pl l) := by
  obtain ⟨a, b⟩ := List.getElem?_eq_some_iff.1 ((fel_facts (d := d) hN hi).2 l hl ne)
  have := lh_cut hG [] [] a
  rwa [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add, b] at this
/-- The note from a to b on who, under the key k. -/
noncomputable def nt (o : Ops) (d : Nat) (nm : Y) (k : Bytes) (dg : Y) (a b who : Nat) : Bytes :=
  noteOf o k (pubH o (.ctx d nm dg)) (pl a) (pl b) (pl who)
theorem note_len (k cx a b w) : (noteOf o k cx a b w).length = 32 := length_take _ _
theorem nt_len (k dg a b w) : (nt o d nm k dg a b w).length = 32 := length_take _ _
theorem claim_read {st : Claim} (h : ClaimOk st) (s : Small st.ty) : claimRead (encClaim st) = some st := by
  have ex : ∃ s', ClaimOk s' ∧ Small s'.ty ∧ encClaim s' = encClaim st := ⟨st, h, s, rfl⟩
  rw [claimRead, dif_pos ex, encClaim_inj (choose_spec ex).1 h (choose_spec ex).2.2]
theorem hear_at (hl : l < 128) (k : Nat) (r : Bytes) {y : Option Hear} (e : hearRead m l (bytesOf nm ++ l :: k :: r) = y) :
    hear o m (d, Fin.ofNat 128 l) x (bytesOf nm ++ l :: k :: r) = y.elim .quiet (disputeCall o (cmtOf m d) d (pl l) x) := by
  have v : (Fin.ofNat 128 l).val = l := Nat.mod_eq_of_lt hl
  have w : oldId (Fin.ofNat 128 l) = pl l := Fin.ext (v.trans (pl_val hl).symm)
  unfold hear
  simp only [v, w, e]
  cases y <;> rfl
theorem read_at (k : Nat) (r : Bytes) : (bytesOf nm ++ l :: k :: r)[64]? = some l ∧ (bytesOf nm ++ l :: k :: r)[65]? = some k ∧
    (bytesOf nm ++ l :: k :: r).drop 66 = r := by
  have n := length_bytesOf nm
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getElem?_append_right (by omega), n]; rfl
  · rw [List.getElem?_append_right (by omega), n]; rfl
  · rw [List.drop_append, n, List.drop_eq_nil_of_le (by omega)]; rfl

variable (hN : m.N ≤ 128) (hi : i < m.N) (en : x.name = nm)
include hN hi en
theorem says_row {a} (e : a = outOf (hear o m (d, Fin.ofNat 128 i) x (bytesOf nm ++ [i, 0]))) : a.length = 96 * (m.N - 1) ∧ ∀ l, l < m.N → l ≠ i →
    cut (a.drop (64 * (m.N - 1))) (32 * ix i l) 32 = nt o d nm (x.pk (pl l)) (pubH o (.rowd nm (pl i) (tab (m.N - 1) fun v => cut a (64 * v) 64))) i l i := by
  obtain ⟨r1, r2, r3⟩ := read_at (nm := nm) (l := i) 0 []
  rw [hear_at (by omega) 0 [] (y := some .row) (by simp only [hearRead, r1, r2, r3, ne_eq, not_true, if_false, if_true]), Option.elim, lh_row, en] at e
  have g := (fel_facts (d := d) hN hi).1
  generalize hG : (fun l => (Spec.runHash o (x.pk l) nm (pl i) l).take 64) = G at e
  have fl : ∀ l, (G l).length = 64 := fun _ => hG ▸ length_take _ _
  have l1 := lh_len (G := fellows (cmtOf m d) (pl i)) fl
  have t : (tab (m.N - 1) fun v => cut a (64 * v) 64) = (fellows (cmtOf m d) (pl i)).map G := List.ext_getElem (by simp [tab, g]) fun v _ h2 => by
    rw [List.length_map] at h2
    have := lh_cut fl [] (a.drop (64 * (m.N - 1))) h2
    rw [List.nil_append, List.length_nil, Nat.zero_add, e, List.append_nil, List.drop_left' (by rw [l1, g])] at this
    simp only [tab, List.getElem_map, List.getElem_range, e, List.append_nil, this]
  rw [t, e, List.append_nil, List.drop_left' (by rw [l1, g]), List.length_append, l1, lh_len fun _ => note_len .., g]
  exact ⟨by omega, fun l a b => cut_fel hN hi a b fun _ => note_len ..⟩
theorem says_accuse {a st tk} (h : ClaimOk st) (s : Small st.ty) (t : tk.length = if (encClaim st ++ tk)[131]? = some 3 then 32 else 0)
    (e : a = outOf (hear o m (d, Fin.ofNat 128 i) x (bytesOf nm ++ i :: 1 :: (encClaim st ++ tk)))) (ne : a ≠ []) : a.length = 32 * (m.N - 1) ∧
    (∀ l, l < m.N → l ≠ i → cut a (32 * ix i l) 32 = nt o d nm (x.pk (pl l)) (pubH o (.claim st)) i l i) ∧
      Printed o (x.pk st.j) st ∧ ¬ Agrees o (x.pk st.j) st := by
  obtain ⟨r1, r2, r3⟩ := read_at (nm := nm) (l := i) 1 (encClaim st ++ tk)
  have z : (encClaim st ++ tk).length - (if (encClaim st ++ tk).getD 131 0 = 3 then 32 else 0) = (encClaim st).length := by
    rw [List.getD_eq_getElem?_getD, List.length_append, t]
    cases (encClaim st ++ tk)[131]? <;> simp
  rw [hear_at (by omega) 1 _ (y := some (.accuse st tk)) (by
    simp only [hearRead, r1, r2, r3, ne_eq, not_true, if_false, z, List.take_left', List.drop_left', claim_read h s, Option.map_some]), Option.elim] at e
  simp only [disputeCall] at e
  split at e
  · next c =>
    rw [lh_out, en] at e
    rw [e, lh_len fun _ => note_len .., (fel_facts hN hi).1]
    exact ⟨rfl, fun l a b => cut_fel hN hi a b fun _ => note_len .., c.2.2.2, c.2.2.1⟩
  · exact absurd e ne
theorem says_witness (hl : l < m.N) (hj : j < m.N) (n1 : l ≠ i) (n2 : j ≠ i) (dg : Y) {t : Bytes} (ht : t.length = 32) :
    outOf (hear o m (d, Fin.ofNat 128 l) x (bytesOf nm ++ l :: 2 :: i :: j :: (bytesOf dg ++ t))) =
      if t = nt o d nm (x.pk (pl i)) dg i l i then 1 :: (if j = l then [] else nt o d nm (x.pk (pl j)) dg l j i) else [0] := by
  obtain ⟨r1, r2, r3⟩ := read_at (nm := nm) (l := l) 2 (i :: j :: (bytesOf dg ++ t))
  have n := length_bytesOf dg
  rw [hear_at (by omega) 2 _ (y := some (.witness (pl i) (pl j) dg t)) (by
    simp only [hearRead, r1, r2, r3, ne_eq, not_true, if_false, List.length_cons, List.length_append, n, ht, if_true, List.getD_cons_zero,
      List.getD_cons_succ, List.drop_succ_cons, List.drop_left' n]
    rw [yAt_drop]; exact congrArg (fun y => some (Hear.witness _ _ y _)) (yAt_bytes ..)), Option.elim]
  have e : pl j = pl l ↔ j = l := ⟨fun z => Classical.byContradiction fun c => pl_ne (by omega) (by omega) c z, congrArg pl⟩
  simp only [disputeCall, en, e]
  rw [if_neg (not_not_intro ⟨mem_fel hN hl hi n1.symm, pl_ne (by omega) (by omega) n2.symm, (Decidable.em _).imp id (mem_fel hN hl hj)⟩)]
  unfold nt
  split
  · split <;> simp [outOf]
  · rfl
theorem says_show {a st} {sl : Nat → Bytes} (h : ClaimOk st) (s : Small st.ty) (hs : ∀ u, (sl u).length = 32) (ei : st.i.val = i) (hj : st.j.val < m.N)
    (e : a = outOf (hear o m (d, Fin.ofNat 128 st.j.val) x (bytesOf nm ++ st.j.val :: 3 :: (encClaim st ++ (List.range m.N).flatMap sl)))) :
    (a = [] ∨ a = x.pk st.i ∧ Printed o (x.pk st.i) st ∧ Agrees o (x.pk st.i) st) ∧
    (st.name = nm → st.Form → st.j ≠ st.i → Printed o (x.pk st.i) st → Agrees o (x.pk st.i) st → ∀ Z : List Nat, Z.Nodup → (i ∈ Z ∨ m.f < Z.length) →
      (∀ l ∈ Z, l < m.N ∧ l ≠ st.j.val ∧ sl l = nt o d nm (x.pk (pl l)) (pubH o (.claim st)) l st.j.val i) → a = x.pk st.i) := by
  subst ei
  obtain ⟨r1, r2, r3⟩ := read_at (nm := nm) (l := st.j.val) 3 (encClaim st ++ (List.range m.N).flatMap sl)
  have z : (encClaim st ++ (List.range m.N).flatMap sl).length - 32 * m.N = (encClaim st).length := by
    rw [List.length_append, length_flat (n := 32) fun _ _ => hs _, List.length_range]; omega
  rw [hear_at (by omega) 3 _ (y := some (.show st fun l => cut (encClaim st ++ (List.range m.N).flatMap sl) ((encClaim st).length + 32 * l.val) 32)) (by
    simp only [hearRead, r1, r2, r3, ne_eq, not_true, if_false, z, List.take_left', claim_read h s, Option.map_some]), Option.elim, pl_self] at e
  simp only [disputeCall] at e
  refine ⟨?_, fun c1 c2 c3 c4 c5 Z z1 z2 z3 => ?_⟩
  · split at e
    · next c => exact .inr ⟨by rw [e, lh_out]; simp, c.2.2⟩
    · exact .inl e
  have mem : ∀ l, l < m.N → l ≠ st.j.val → pl l ∈ fellows (cmtOf m d) st.j := fun l a b => pl_self st.j ▸ mem_fel hN hj a b
  refine e.trans (Eq.trans (congrArg outOf (if_pos ⟨⟨c1.trans en.symm, trivial, pl_self st.i ▸ mem _ hi fun z => c3 (Fin.ext z.symm), c2⟩, ?_, c4, c5⟩))
    (by rw [lh_out]; simp))
  have one : ∀ l ∈ Z, (pl l, true) ∈ (fellows (cmtOf m d) st.j).map fun l => (l, decide (cut (encClaim st ++ (List.range m.N).flatMap sl)
      ((encClaim st).length + 32 * l.val) 32 = noteOf o (x.pk l) (pubH o (.ctx d x.name (pubH o (.claim st)))) l st.j st.i)) := fun l hl => by
    obtain ⟨a, b, c⟩ := z3 l hl
    have k := cut_flatten (l := (List.range m.N).map sl) (n := 32) (fun y hy => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact hs _)
      (encClaim st) [] (k := l) (by simpa using a)
    rw [List.append_nil, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a, ← List.flatMap_def] at k
    refine List.mem_map.2 ⟨pl l, mem l a b, congrArg _ (decide_eq_true ?_)⟩
    rw [pl_val (by omega), k, en]; unfold nt at c; rw [pl_self, pl_self] at c; exact c
  by_cases c : st.i.val ∈ Z
  · exact .inl (by have := one _ c; rwa [pl_self] at this)
  refine .inr (Nat.lt_of_lt_of_le (by show (2 * m.f + 1 - 1) / 2 < (Z.map fun l => (pl l, true)).length; have := z2.resolve_left c; rw [List.length_map]; omega)
    (List.Nodup.length_le_of_subset (List.Pairwise.map _ (fun a b (k : a < 128 ∧ b < 128 ∧ a ≠ b) e => pl_ne k.1 k.2.1 k.2.2 (Prod.mk.inj e).1)
      (z1.imp_of_mem fun a b k => ⟨by have := (z3 _ a).1; omega, by have := (z3 _ b).1; omega, k⟩)) fun y hy => ?_))
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
  exact List.mem_filter.2 ⟨one l hl, decide_eq_true ⟨fun e => c (by rw [← e, pl_val (by have := (z3 _ hl).1; omega)]; exact hl), rfl⟩⟩
end Threshold.Moulin.Out.C
