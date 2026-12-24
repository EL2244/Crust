import MoulinProg.OTests0
import MoulinProg.OKeep
/-! A new phase in the table. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {U : Setup} {P : SP} {V : List Nat} {k : Key} {w : Nat → Fq} {pub hd : Vec}

theorem has_none {a : Vec} {x : Nat} (h : x ≤ a.size) : Has a x [] := has_iff.2 ⟨h, nofun⟩
/-- Item number k of the string a. -/
def cod (a : Vec) (k : Nat) : Nat := rd a (2 * k) + 256 * rd a (2 * k + 1)
theorem codes_eq (a : Vec) : codesOf a.toList = tab (a.size / 2) (cod a) := by
  unfold codesOf cod
  simp only [length_toList', getD_toList]
theorem codes_le {b : Bytes} (hb : IsBytes b) (he : b.length % 2 = 0) : (codesOf b).flatMap (Moulin.le 2) = b ∧ (codesOf b).length = b.length / 2 ∧
    ∀ c ∈ codesOf b, c < 2 ^ 16 := by
  have g : ∀ k, b.getD k 0 < 256 := fun k => by
    rw [List.getD_eq_getElem?_getD]
    cases e : b[k]? with
    | none => decide
    | some x => exact hb x (List.mem_of_getElem? e)
  refine ⟨?_, by simp [codesOf, tab], fun c hc => ?_⟩
  · have key : ∀ n, 2 * n ≤ b.length → (tab n fun k => b.getD (2 * k) 0 + 256 * b.getD (2 * k + 1) 0).flatMap (Moulin.le 2) = b.take (2 * n) := fun n => by
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro h
        have g1 := g (2 * n)
        have g2 := g (2 * n + 1)
        rw [tab, List.range_succ, List.map_append, List.flatMap_append, ← tab, ih (by omega), show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
          List.take_add_one, List.take_add_one, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), List.append_assoc]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at g1 g2
        simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show 2 * n < b.length by omega), List.getElem?_eq_getElem (show 2 * n + 1 < b.length by omega), Option.getD_some,
          Moulin.le, tab, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.append_nil, Option.toList_some]
        congr 2
        · omega
        · congr 1; omega
    rw [codesOf, key _ (by omega), List.take_of_length_le (by omega)]
  · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hc
    have := g (2 * k); have := g (2 * k + 1); omega
theorem code_run {s : Vec} {k : Nat} (bs : Bnd s 256) (hk : 2 * k + 2 ≤ s.size) (hn : k < 2 ^ 30) : j_code.Does O [k] [s] fun r _ => r = cod s k := by
  have a := bs (2 * k)
  have b := bs (2 * k + 1)
  vc_start
  vc
  rfl
theorem cod_lt {s : Vec} (bs : Bnd s 256) (k : Nat) : cod s k < 65536 ∧ cod s k % 32 = rd s (2 * k) % 32 ∧ cod s k % 256 = rd s (2 * k) := by
  have a := bs (2 * k)
  have b := bs (2 * k + 1)
  unfold cod; omega
/-- The tests on the first k of n + 1 items. -/
def Good (g : Nat → Nat) (Q : Nat → Prop) (n k : Nat) : Prop :=
  ∀ j, j < k → Q (g j) ∧ (j < n → (g j < 1024 ∧ g j < g (j + 1)) ∧ ∀ u, u < j → g u % 32 ≠ g j % 32)
theorem good_succ {g : Nat → Nat} {Q : Nat → Prop} {n k : Nat} : Good g Q n (k + 1) ↔ Good g Q n k ∧ Q (g k) ∧
    (k < n → (g k < 1024 ∧ g k < g (k + 1)) ∧ ∀ u, u < k → g u % 32 ≠ g k % 32) :=
  ⟨fun h => ⟨fun j hj => h j (by omega), h k (by omega)⟩, fun h j hj => if e : j = k then e ▸ h.2 else h.1 j (by omega)⟩
theorem codes_facts {g : Nat → Nat} {n : Nat} : (tab (n + 1) g).getLastD 0 = g n ∧ nonces (tab (n + 1) g) = tab n (fun k => g k % 32) ∧
    phNo (tab (n + 1) g) = g n - 1024 := by
  have a : (tab (n + 1) g).getLastD 0 = g n := by simp [tab, List.range_succ]
  exact ⟨a, by simp [nonces, tab, List.range_succ, Function.comp_def], by unfold phNo; rw [a]⟩
theorem rising {g : Nat → Nat} {n : Nat} (h : ∀ j, j < n → g j < g (j + 1)) : ∀ j i, i < j → j < n + 1 → g i < g j
  | j + 1, i, a, b => if e : i = j then e ▸ h i (by omega) else Nat.lt_trans (rising h j i (by omega) (by omega)) (h j (by omega))
theorem pair_tab {r : Nat → Nat → Prop} {g : Nat → Nat} {n : Nat} : (tab n g).Pairwise r ↔ ∀ j i, i < j → j < n → r (g i) (g j) := by
  rw [List.pairwise_iff_getElem]
  simp only [tab, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  exact ⟨fun h j i a b => h i j (by omega) b a, fun h i j _ b a => h j i a b⟩
theorem mem_tab {Q : Nat → Prop} {g : Nat → Nat} {n : Nat} : (∀ a ∈ tab n g, Q a) ↔ ∀ j, j < n → Q (g j) := by simp [tab]
theorem sub_lt {x : Nat} : x - 1024 < 32 ↔ x < 1056 := by omega
theorem good_iff {g : Nat → Nat} {Q : Nat → Prop} {n : Nat} (hn : 1 ≤ n ∧ n ≤ 3) (hQ : ∀ c, Q c → c < 1056) :
    (1024 ≤ g n ∧ Good g Q n (n + 1)) ↔ Shape (tab (n + 1) g) ∧ ∀ a ∈ tab (n + 1) g, Q a := by
  have d : (tab (n + 1) g).dropLast = tab n g := by simp [tab, List.range_succ]
  have l : (tab (n + 1) g).length = n + 1 := by simp [tab]
  rw [Shape, codes_facts.1, codes_facts.2.1, codes_facts.2.2, d, l, List.Nodup, pair_tab, pair_tab, mem_tab, mem_tab, sub_lt]
  exact ⟨fun ⟨a, h⟩ => ⟨⟨rising fun j hj => ((h j (by omega)).2 hj).1.2, by omega, by omega, a, hQ _ (h n (by omega)).1,
      fun j hj => ((h j (by omega)).2 hj).1.1, fun j i x y => ((h j (by omega)).2 y).2 i x⟩, fun j hj => (h j hj).1⟩,
    fun ⟨⟨a, _, _, b, _, c, e⟩, s⟩ => ⟨b, fun j hj => ⟨s j hj, fun x => ⟨⟨c j x, a _ _ (by omega) (by omega)⟩, fun u y => e j u y x⟩⟩⟩⟩
theorem last_code {x r v c : Nat} (a : 1024 ≤ x) (b : x < 1056) (e : x % 256 = r) (g : (x < 1024 ∧ x % 32 < c) ∨ (1024 ≤ x ∧ x < 1024 + min 24 (v / 3))) :
    r = x - 1024 ∧ 1024 + (x - 1024) = x ∧ x - 1024 < min 24 (v / 3) := by omega
theorem Shown.fresh (h : Shown U P V pub) (hK : P.hd.K ≤ 32) (c : Nat) : (c < 1056 ∧ rd pub (17408 + c) = 1) ↔ c ∈ P.unused := by
  have v := (h.count hK).2.2
  refine ⟨fun ⟨a, b⟩ => ?_, fun m => ?_⟩
  · rw [h.codes c a] at b
    split at b
    · assumption
    · split at b <;> omega
  · have a : c < 1056 := by have := h.apart.range c m; omega
    exact ⟨a, by rw [h.codes c a, if_pos m]⟩
theorem bit_both {p q : Prop} [Decidable p] [Decidable q] : bit p &&& bit q = bit (p ∧ q) := by by_cases p <;> by_cases q <;> simp [bit, *]
theorem shape_len {I : List Nat} (h : Shape I) : 2 ≤ I.length ∧ I.length ≤ 4 := ⟨h.2.1, h.2.2.1⟩
theorem fresh_spec {inp : Vec} (c : PCtx U P k w pub hd) (h : Shown U P V pub) (bi : Bnd inp 256) :
    j_fresh.Does O [] [pub, inp] fun r _ => r = bit (inp.size % 2 = 0 ∧ Shape (codesOf inp.toList) ∧ ∀ a ∈ codesOf inp.toList, a ∈ P.unused) := by
  have hK : P.hd.K ≤ 32 := K_le c.ok c.batch.1
  have fr := h.fresh hK
  have sz := c.size
  have bp := c.bnd
  clear c h
  rw [codes_eq]
  vc_start
  vc_step 1
  vc_split
  · vc_step 1
    have n4 : 1 ≤ n ∧ n ≤ 3 ∧ inp.size = 2 * n + 2 := by omega
    vc_call code_run O (k := n) bi (by omega) (by omega)
    vc_step 1
    vc_for ok = bit (1024 ≤ cod inp n ∧ Good (cod inp) (fun c => c < 1056 ∧ rd pub (17408 + c) = 1) n k)
    · rw [h_j_code]; exact bit_congr ⟨fun x => ⟨x, nofun⟩, And.left⟩
    · vc_call code_run O (k := k) bi (by omega) (by omega)
      vc_step 1
      have cl := cod_lt bi k
      vc_cut ok = bit ((1024 ≤ cod inp n ∧ Good (cod inp) (fun c => c < 1056 ∧ rd pub (17408 + c) = 1) n k) ∧ (cod inp k < 1056 ∧ rd pub (17408 + cod inp k) = 1))
      · vc_split
        · vc
          rw [hok, inv, bit_both, h_j_code]
          exact bit_congr (and_congr_right fun _ => ⟨fun x => ⟨h_j_code ▸ hc, x⟩, And.right⟩)
        · vc
          exact (bit_neg fun x => hc (h_j_code ▸ x.2.1)).symm
      vc_split
      · vc_call code_run O (k := k + 1) bi (by omega) (by omega)
        vc_step 1
        vc_for ok = bit ((((1024 ≤ cod inp n ∧ Good (cod inp) (fun c => c < 1056 ∧ rd pub (17408 + c) = 1) n k) ∧ (cod inp k < 1056 ∧ rd pub (17408 + cod inp k) = 1)) ∧
          cod inp k < 1024 ∧ cod inp k < cod inp (k + 1)) ∧ ∀ x, x < u → cod inp x % 32 ≠ cod inp k % 32)
        · rw [hok, hcut, bit_both, bit_both, h_j_code, h_j_code_1]
          exact bit_congr ⟨fun x => ⟨⟨x.1.1, x.1.2, x.2⟩, nofun⟩, fun x => ⟨⟨x.1.1, x.1.2.1⟩, x.1.2.2⟩⟩
        · vc
          rw [hok, inv, bit_both]
          refine bit_congr ?_
          rw [Nat.forall_lt_succ_right, (cod_lt bi u).2.1, cl.2.1]
          exact and_assoc
        · vc
          rw [inv]
          refine bit_congr ?_
          rw [good_succ]
          exact ⟨fun x => ⟨x.1.1.1.1, x.1.1.1.2, x.1.1.2, fun _ => ⟨x.1.2, x.2⟩⟩, fun x => ⟨⟨⟨⟨x.1, x.2.1⟩, x.2.2.1⟩, (x.2.2.2 hc).1⟩, (x.2.2.2 hc).2⟩⟩
      · vc
        rw [hcut]
        refine bit_congr ?_
        rw [good_succ]
        exact ⟨fun x => ⟨x.1.1, x.1.2, x.2, fun y => absurd y hc⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2.1⟩⟩
    · vc
      rw [inv, show inp.size / 2 = n + 1 by omega]
      refine bit_congr ((good_iff ⟨n4.1, n4.2.1⟩ fun _ x => x.1).trans ?_)
      simp only [fr]
      exact ⟨fun x => ⟨by omega, x⟩, And.right⟩
  · vc
    refine (bit_neg fun x => ?_).symm
    have := shape_len x.2.1
    simp only [tab, List.length_map, List.length_range] at this
    omega
theorem Shown.push {q : Vec} {φ : RPhase} (h : Shown U P V pub) (hK : P.hd.K ≤ 32) (hI : Shape φ.I ∧ ∀ a ∈ φ.I, a ∈ P.unused) (hr : φ.r = 1)
    (sq : q.size = pub.size) (c0 : rd pub 8747 < 24) (g1 : rd q 8747 = rd pub 8747 + 1)
    (g3 : ∀ c, c < 1056 → rd q (17408 + c) = if c ∈ φ.I then 2 else rd pub (17408 + c))
    (g4 : ∀ z, 18464 ≤ z → z ≠ 18560 + phNo φ.I → z < entry (rd pub 8747) ∨ entry (rd pub 8747) + 256 ≤ z →
      z < data (rd pub 8747) ∨ data (rd pub 8747) + 2048 ≤ z → rd q z = rd pub z) (g5 : PhaseAt V (rd pub 8747) φ q)
    (g6 : rd q (18560 + phNo φ.I) = rd pub 8747 + 1) :
    Shown U { P with unused := P.unused.filter (· ∉ φ.I), phases := P.phases ++ [φ] } V q := by
  have v := (h.count hK).2.2
  have ln := h.phases.1
  have en : ∀ s, entry s = 18688 + 256 * s := fun _ => rfl
  have dn : ∀ s, data s = 26880 + 2048 * s := fun _ => rfl
  have ap := h.apart.push hI hr
  have m : φ ∈ P.phases ++ [φ] := List.mem_append_right _ (List.mem_singleton_self _)
  have pn : phNo φ.I < 24 := by have := (ap.shape φ m).2.1; omega
  have last : (P.phases ++ [φ])[P.phases.length]? = some φ := by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  refine ⟨⟨h.valid.1.keep sq fun z _ _ => g4 z (by omega) (by omega) (by rw [en]; omega) (by rw [dn]; omega), h.valid.2⟩, fun c hc => ?_,
    ⟨by rw [g1, ← ln]; exact List.length_append, fun t ψ g => ?_⟩, ap, fun t ψ g => ?_, fun n hn => ?_⟩
  · rw [g3 c hc, h.codes c hc]
    by_cases m : c ∈ φ.I <;> simp [used, m]
  · by_cases c : t < P.phases.length
    · rw [List.getElem?_append_left c] at g
      exact (h.phases.2 t ψ g).keep (h.apart.shape ψ (List.mem_of_getElem? g)).1 sq fun z hz =>
        g4 z (by rw [en, dn] at hz; omega) (by rw [en, dn] at hz; omega) (by rw [en, dn] at hz; rw [en]; omega) (by rw [en, dn] at hz; rw [dn]; omega)
    · rw [List.getElem?_append_right (by omega)] at g
      have := (List.getElem?_eq_some_iff.1 g).1
      rw [List.length_singleton] at this
      rw [show t - P.phases.length = 0 by omega] at g
      cases g
      rw [show t = rd pub 8747 by omega]; exact g5
  · have g' : (P.phases ++ [φ])[t]? = some ψ := g
    by_cases c : t = P.phases.length
    · subst c
      cases last.symm.trans g'
      rw [ln]; exact g6
    · have ne := (ap.two _ _ _ _ g' last c).1
      have l := (List.getElem?_eq_some_iff.1 g').1
      have b := (ap.shape ψ (List.mem_of_getElem? g')).2.1
      rw [List.length_append, List.length_singleton] at l
      rw [List.getElem?_append_left (by omega)] at g'
      rw [g4 _ (by omega) (by omega) (by rw [en]; omega) (by rw [dn]; omega)]
      exact h.index.1 t ψ g'
  · by_cases c : phNo φ.I = n
    · exact .inr ⟨φ, m, c⟩
    · rw [g4 _ (by omega) (by omega) (by rw [en]; omega) (by rw [dn]; omega)]
      exact (h.index.2 n hn).imp id fun ⟨ψ, a, b⟩ => ⟨ψ, List.mem_append_left _ a, b⟩
theorem fresh_facts {inp : Vec} (c : PCtx U P k w pub hd) (h : Shown U P V pub) (bi : Bnd inp 256)
    (hI : inp.size % 2 = 0 ∧ Shape (codesOf inp.toList) ∧ ∀ a ∈ codesOf inp.toList, a ∈ P.unused) :
    4 ≤ inp.size ∧ inp.size ≤ 8 ∧ rd inp (inp.size - 2) = phNo (codesOf inp.toList) ∧ 1024 + phNo (codesOf inp.toList) ∈ P.unused ∧
      phNo (codesOf inp.toList) < min 24 (V.length / 3) ∧ rd pub 8747 < 24 := by
  have hK : P.hd.K ≤ 32 := K_le c.ok c.batch.1
  have v := (h.count hK).2.2
  have ct := (h.apart.push (φ := { I := codesOf inp.toList, ms := [], M := [], μ := fun _ => 0, th1 := fun _ => 0, th := fun _ => 0 }) hI.2 rfl).count
  rw [List.length_append, List.length_singleton, h.phases.1] at ct
  rw [codes_eq] at hI ⊢
  have l := shape_len hI.2.1
  simp only [tab, List.length_map, List.length_range] at l
  obtain ⟨n, hn⟩ : ∃ n, inp.size / 2 = n + 1 := ⟨inp.size / 2 - 1, by omega⟩
  rw [hn] at hI ⊢
  have a := hI.2.1.2.2.2.1
  have b := hI.2.1.2.2.2.2.1
  rw [codes_facts.1] at a
  rw [codes_facts.2.2, sub_lt] at b
  have m : cod inp n ∈ P.unused := mem_tab.1 hI.2.2 n (by omega)
  have z := last_code a b (cod_lt bi n).2.2 (h.apart.range _ m)
  have e : inp.size - 2 = 2 * n := by clear z a b m; omega
  rw [codes_facts.2.2, e, z.2.1]
  exact ⟨by clear z a b m; omega, by clear z a b m; omega, z.1, m, z.2.2, by clear z a b m; omega⟩
theorem oopen_spec {inp mu th one ms : Vec} {M : Bytes} {μ y y1 : Y} (c : PCtx U P k w pub hd) (h : Shown U P V pub) (bi : Bnd inp 256)
    (hI : inp.size % 2 = 0 ∧ Shape (codesOf inp.toList) ∧ ∀ a ∈ codesOf inp.toList, a ∈ P.unused)
    (hm : mu.toList = bytesOf μ) (ht : th.toList = bytesOf y) (h1 : one.toList = bytesOf y1) (hms : ms.size = 32 ∧ Bnd ms 256) :
    j_oopen.Does O [] [pub, inp, mu, th, one, ms] fun _ out => (out 0).size = pub.size ∧ Bnd (out 0) 256 ∧
      (∀ z, (z < 17408 ∧ z ≠ 8747) ∨ 108800 ≤ z → rd (out 0) z = rd pub z) ∧
      Shown U { P with unused := P.unused.filter (· ∉ codesOf inp.toList)
                       phases := P.phases ++ [{ I := codesOf inp.toList, ms := ms.toList, M := M, μ := μ, th1 := y1, th := y }] } V (out 0) := by
  have hK : P.hd.K ≤ 32 := K_le c.ok c.batch.1
  obtain ⟨f1, f2, f3, -, f5, f6⟩ := fresh_facts c h bi hI
  have v := (h.count hK).2.2
  have sz := c.size
  have bq := c.bnd
  have sm : mu.size = 64 := by rw [size_of_toList hm]; simp [bytesOf]
  have st : th.size = 64 := by rw [size_of_toList ht]; simp [bytesOf]
  have so : one.size = 64 := by rw [size_of_toList h1]; simp [bytesOf]
  have bo : Bnd one 256 := Pf.bnd_of_bytes h1 (Pf.bytesOf_lt _)
  obtain ⟨sms, bms⟩ := hms
  have bmu : Bnd mu 256 := Pf.bnd_of_bytes hm (Pf.bytesOf_lt _)
  have bth : Bnd th 256 := Pf.bnd_of_bytes ht (Pf.bytesOf_lt _)
  have lt : ∀ j, j < inp.size / 2 → cod inp j < 1056 := fun j hj =>
    ((h.fresh hK _).2 (hI.2.2 _ (by rw [codes_eq]; exact List.mem_map.2 ⟨j, by simpa using hj, rfl⟩))).1
  clear c
  vc_start
  vc_step 3
  have n4 : 1 ≤ n ∧ n ≤ 3 ∧ inp.size = 2 * n + 2 := by omega
  have ep : p = phNo (codesOf inp.toList) := by rw [hp, ← f3]; congr 1; omega
  vc
  obtain ⟨p1, e1⟩ : ∃ p1, splice (wr (wr (wr (wr pub e 1) (e + 1) 0) (e + 2) n) (e + 3) p) (e + 8) inp = p1 := ⟨_, rfl⟩
  have s1 : p1.size = pub.size := by rw [← e1]; simp only [size_splice, size_wr]
  have b1 : Bnd p1 256 := e1 ▸ ((((bq.wr (by decide)).wr (by decide)).wr (by omega)).wr (by omega)).splice bi
  have a1 : ∀ z, z < e ∨ e + 18 ≤ z → rd p1 z = rd pub z := fun z hz => by
    rw [← e1, rd_splice_out (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]
  have a2 : rd p1 e = 1 ∧ rd p1 (e + 1) = 0 ∧ rd p1 (e + 2) = n ∧ rd p1 (e + 3) = p := by
    rw [← e1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [rd_splice_out (by omega)] <;> (repeat rw [rd_wr_ne (by omega)]) <;> exact rd_wr_same (by (repeat rw [size_wr]); omega)
  have a3 : Has p1 (e + 8) inp.toList := e1 ▸ Has.splice (by simp only [size_wr]; omega)
  rw [e1]
  clear e1
  vc_for Bnd pub 256 ∧ (∀ z, z < e + 24 ∨ e + 32 ≤ z → rd pub z = rd p1 z) ∧
    ∀ j, j < k → rd pub (e + 24 + j) = cod inp j % 32 ∧ rd pub (e + 28 + j) = rd p1 (18464 + 3 * p + j)
  · exact ⟨b1, fun _ _ => rfl, nofun⟩
  · have bb := inv.1
    vc
    refine ⟨(bb.wr (by omega)).wr (bb _), fun z hz => ?_, fun j hj => ?_⟩
    · rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact inv.2.1 z hz
    · by_cases c : j = k
      · subst c
        rw [rd_wr_ne (by omega), rd_wr_same (by omega), rd_wr_same (by rw [size_wr]; omega), (cod_lt bi j).2.1]
        exact ⟨rfl, inv.2.1 _ (by omega)⟩
      · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact inv.2.2 j (by omega)
  obtain ⟨bb, i1, i2⟩ := inv
  vc_step 3
  obtain ⟨p3, e3⟩ : ∃ p3, splice (splice (splice pub (e + 72) mu) (e + 136) th) (e + 200) ms = p3 := ⟨_, rfl⟩
  have s3 : p3.size = pub_0.size := by rw [← e3]; simp only [size_splice]; exact sz_pub
  have b3 : Bnd p3 256 := e3 ▸ ((bb.splice bmu).splice bth).splice bms
  have d1 : ∀ z, z < e + 72 ∨ e + 232 ≤ z → rd p3 z = rd pub z := fun z hz => by
    rw [← e3, rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega)]
  have d2 : Has p3 (e + 72) (bytesOf μ) ∧ Has p3 (e + 136) (bytesOf y) ∧ Has p3 (e + 200) ms.toList := by
    rw [← e3, ← hm, ← ht]
    exact ⟨((Has.splice (by omega)).keep size_splice fun z _ h2 => rd_splice_out (by rw [length_toList'] at h2; omega)).keep size_splice
        fun z _ h2 => rd_splice_out (by rw [length_toList'] at h2; omega),
      (Has.splice (by rw [size_splice]; omega)).keep size_splice fun z _ h2 => rd_splice_out (by rw [length_toList'] at h2; omega),
      Has.splice (by rw [size_splice, size_splice]; omega)⟩
  have r3 : rd p3 8747 = rd pub_0 8747 := by rw [d1 _ (by omega), i1 _ (by omega), a1 _ (by omega)]
  rw [e3]
  vc
  rw [r3]
  obtain ⟨p2, e2⟩ : ∃ p2, splice p3 (28480 + 2048 * rd pub_0 8747) one = p2 := ⟨_, rfl⟩
  have s2 : p2.size = pub_0.size := by rw [← e2, size_splice]; exact s3
  have b2 : Bnd p2 256 := e2 ▸ b3.splice bo
  have c0 : ∀ z, z < 28480 + 2048 * rd pub_0 8747 ∨ 28544 + 2048 * rd pub_0 8747 ≤ z → rd p2 z = rd p3 z := fun z hz => by
    rw [← e2, rd_splice_out (by omega)]
  have c1 : ∀ z, z < e + 72 → rd p2 z = rd pub z := fun z hz => by rw [c0 z (by omega), d1 z (.inl hz)]
  have y64 : ∀ z : Y, (bytesOf z).length = 64 := fun z => by simp [bytesOf]
  have c2 : Has p2 (e + 72) (bytesOf μ) ∧ Has p2 (e + 136) (bytesOf y) ∧ Has p2 (e + 200) ms.toList ∧
      Has p2 (data (rd pub_0 8747) + 1600) (bytesOf y1) :=
    ⟨d2.1.keep (s2.trans s3.symm) fun z _ g => c0 z (by rw [y64] at g; omega), d2.2.1.keep (s2.trans s3.symm) fun z _ g => c0 z (by rw [y64] at g; omega),
      d2.2.2.keep (s2.trans s3.symm) fun z _ g => c0 z (by rw [length_toList'] at g; omega), by
        rw [← e2, ← h1, show data (rd pub_0 8747) + 1600 = 28480 + 2048 * rd pub_0 8747 by unfold data; omega]
        exact Has.splice (by omega)⟩
  have ec : codesOf inp.toList = tab (n + 1) (cod inp) := by rw [codes_eq, show inp.size / 2 = n + 1 by omega]
  have cf := @codes_facts (cod inp) n
  rw [← ec] at cf
  have ln : (nonces (codesOf inp.toList)).length = n := by rw [cf.2.1]; simp [tab]
  have pa : PhaseAt V (rd pub_0 8747) { I := codesOf inp.toList, ms := ms.toList, M := M, μ := μ, th1 := y1, th := y } p2 := by
    have ee : entry (rd pub_0 8747) = e := he.symm
    have li : inp.toList.length = 2 * n + 2 := by rw [length_toList']; omega
    have lt' : (kitsOf V (codesOf inp.toList)).length = n := by rw [kitsOf, ln, List.length_take, List.length_drop]; omega
    refine ⟨?_, ?_, fun _ => ?_⟩ <;> rw [ee]
    · rw [c1 _ (by omega), i1 _ (by omega)]; exact a2.2.1
    · refine ⟨by rw [c1 _ (by omega), i1 _ (by omega), ln]; exact a2.2.2.1, by rw [c1 _ (by omega), i1 _ (by omega), ← ep]; exact a2.2.2.2, ?_,
        has_iff.2 ⟨by rw [ln]; omega, fun j hj => ?_⟩, has_iff.2 ⟨by rw [lt']; omega, fun j hj => ?_⟩⟩
      · rw [(codes_le (fun x hx => bi.mem hx) (by omega)).1]
        exact a3.keep (s2.trans s1.symm) fun z _ _ => by rw [c1 _ (by omega), i1 _ (by omega)]
      · rw [ln] at hj
        rw [c1 _ (by omega), (i2 j hj).1, cf.2.1]; simp [tab, hj]
      · rw [lt'] at hj
        rw [c1 _ (by omega), (i2 j hj).2, a1 _ (by omega), Nat.add_assoc, h.valid.1.get (by omega), kitsOf, ln, ← ep]
        simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]
    · exact ⟨by rw [c1 _ (by omega), i1 _ (by omega)]; exact a2.1, c2.1, c2.2.1, fun x => absurd x (by dsimp only; decide), fun x => absurd x (by dsimp only; decide),
        fun _ => ⟨length_toList'.trans sms, c2.2.2⟩⟩
  have o2 : ∀ z, z < e ∨ e + 256 ≤ z → z < 28480 + 2048 * rd pub_0 8747 ∨ 28544 + 2048 * rd pub_0 8747 ≤ z → rd p2 z = rd pub_0 z := fun z hz hy => by
    rw [c0 z hy, d1 _ (by omega), i1 _ (by omega), a1 _ (by omega)]
  rw [e2]
  clear e2 e3 c0 d1 d2 r3 c1 c2 i1 i2 bb a1 a2 a3 b1 sz_pub
  vc_for Bnd pub 256 ∧ ∀ z, rd pub z = if 17408 ≤ z ∧ ∃ j, j < k ∧ cod inp j = z - 17408 then 2 else rd p2 z
  · exact ⟨b2, fun z => by simp⟩
  · have := lt k (by omega)
    vc_call code_run O (k := k) bi (by omega) (by omega)
    vc
    refine ⟨inv.1.wr (by decide), fun z => ?_⟩
    rw [rd_wr, inv.2, h_j_code]
    by_cases c : z = 17408 + cod inp k
    · rw [if_pos ⟨c, by omega⟩, if_pos ⟨by omega, k, by omega, by omega⟩]
    · rw [if_neg fun g => c g.1]
      exact ite_congr (propext ⟨fun ⟨a, j, b, d⟩ => ⟨a, j, by omega, d⟩, fun ⟨a, j, b, d⟩ => ⟨a, j, by
        have : j ≠ k := fun x => by subst x; omega
        omega, d⟩⟩) (fun _ => rfl) fun _ => rfl
  · have no : ∀ z, z < 17408 ∨ 18464 ≤ z → rd pub z = rd p2 z := fun z hz => by
      rw [inv.2, if_neg fun ⟨a, j, b, d⟩ => by have := lt j (by omega); omega]
    have r1 : rd pub 8747 = rd pub_0 8747 := (no _ (by omega)).trans (o2 _ (by omega) (by omega))
    have bz := inv.1
    have p24 : p < 24 := by omega
    have r2 : rd (wr pub 8747 (rd pub 8747 + 1)) 8747 = rd pub_0 8747 + 1 := by rw [rd_wr_same (by omega), r1]
    have bw : Bnd (wr pub 8747 (rd pub 8747 + 1)) 256 := bz.wr (by omega)
    vc
    have en : entry (rd pub_0 8747) = e := he.symm
    have dn : data (rd pub_0 8747) = 26880 + 2048 * rd pub_0 8747 := rfl
    refine ⟨by rw [size_wr, size_wr]; omega, bw.wr (by omega),
      fun z hz => by rw [rd_wr_ne (by omega), rd_wr_ne (by omega), no z (by omega), o2 z (by omega) (by omega)],
      h.push (φ := { I := codesOf inp.toList, ms := ms.toList, M := M, μ := μ, th1 := y1, th := y }) hK hI.2 rfl (by rw [size_wr, size_wr]; omega) f6
        (by rw [rd_wr_ne (by omega), r2]) (fun c hc => ?_) (fun z a d b g => by
          have d' : z ≠ 18560 + p := by rw [ep]; exact d
          rw [en] at b; rw [dn] at g; rw [rd_wr_ne d', rd_wr_ne (by omega), no z (by omega), o2 z b (by omega)])
        (pa.keep hI.2.1 (by rw [size_wr, size_wr]; omega) fun z hz => by
          have : 18688 ≤ z := by unfold entry data at hz; omega
          rw [rd_wr_ne (by omega), rd_wr_ne (by omega), no z (by omega)])
        (by show rd _ (18560 + phNo (codesOf inp.toList)) = _; rw [← ep, rd_wr_same (by rw [size_wr]; omega)]; omega)⟩
    rw [rd_wr_ne (by omega), rd_wr_ne (by omega), inv.2, o2 _ (by omega) (by omega), Nat.add_sub_cancel_left]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    show _ ↔ c ∈ codesOf inp.toList
    rw [ec]
    simp [tab]
end Threshold.JPf
