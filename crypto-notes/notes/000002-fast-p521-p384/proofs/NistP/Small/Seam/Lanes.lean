import NistP.Small.Seam.Lemmas
import NistP.Small.Check.SeamLanes
import NistP.Small.Refuse
/-! # The lanes of table and pick -/
namespace NistP.Small.Seam
variable [rt : Routines]
open Isa Isa.Sym NistP.Word Isa.Word NistP.Small.Inv
open NistP.SmallBase.Words.Modulus (Gives)
variable {F : Calls} {C : Curve} {R : C.S} {X : Format C.p} {D : Dump}

omit rt in
theorem signed_eval' {L g lo fetch flip} (x : List W) (lf : ∀ y, (F.fn fetch y).length = L) (lg : ∀ y, (F.fn flip y).length = L) :
    (signedFn L g lo fetch flip).eval F x = F.fn flip (F.fn fetch (Small.words x (List.range (2 * L * 2 ^ g + 1))) ++ [.ofNat 64 ((x.getD (2 * L * 2 ^ g) 0).toNat / 2 ^ lo % 2 ^ 16)]) := by
  rw [eval_cut, signed_eval _ (by simp [Small.words, signedFn]) (lf _) lg]
  simp [Small.words, signedFn]

omit rt in
theorem lay_shift {G : Calls} {split a} (h : ∀ y, G.fn 0 y = F.fn a y) (y) : (layFn D split a).eval F y = (layFn D split 0).eval G y := by
  have : ∀ (l : List Stmt) v, (l.map (calling a)).foldl (Stmt.exec F.fn) v = (l.map (calling 0)).foldl (Stmt.exec G.fn) v := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons s l ih => intro v; rw [List.map_cons, List.map_cons, List.foldl_cons, List.foldl_cons, ih]; cases s <;> simp [calling, Stmt.exec, h]
  simp only [Fn.eval, Fn.nodes, layFn, this]

omit rt in
theorem block_get {α β} {f : α × ℕ → List β} (len : ∀ x, (f x).length = 15) {i} (hi : i < 15) : ∀ {l : List α} {k g}, g ∈ l.zipIdx k →
    k ≤ g.2 ∧ ((l.zipIdx k).flatMap f)[15 * (g.2 - k) + i]? = (f g)[i]?
  | x :: l, k, g, h => by
    rw [List.zipIdx_cons] at h ⊢
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨le_rfl, by simp [List.getElem?_append_left (len _ ▸ hi)]⟩
    · obtain ⟨a, b⟩ := block_get len hi h
      exact ⟨by omega, by rw [List.getElem?_append_right (by rw [len]; omega), len, ← b]; congr 1; omega⟩

theorem scan_holds {L g h lo} (hh : h < 2) (hg : g ≤ 14) {x y : List W} (ly : y.length = L)
    (k : ∀ v, X.rep 0 ((fetchFn L g h lo).eval F x) v → X.rep h y (if h = 1 ∧ (x.getD (2 * L * 2 ^ g) 0).toNat / 2 ^ lo % 2 ^ 16 % 2 = 1 then -v else v)) :
    (scanLane L g h lo).Holds (flat X L) (ideal C R) x ((List.range L).map (y.getD · 0)) := by
  refine Lane.named (by split <;> decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  rename_i t dg
  have h2 : _ = [_] := h2
  rw [fetch_eval hh (by omega)] at k
  generalize (x.getD (2 * L * 2 ^ g) 0).toNat / 2 ^ lo = w at *
  have low (n) (hn : 15 ≤ n) : w % 2 ^ n / 2 % 2 ^ g = w / 2 % 2 ^ g := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
  rw [low 16 (by decide), ← low 15 le_rfl, show w % 2 ^ 16 % 2 = w % 2 ^ 15 % 2 by omega] at k
  generalize w % 2 ^ 15 = d at *
  simp only [Arg.Holds, Format.has, show 1000 + 2 ^ g ≠ 0 by positivity, if_false, flat, Nat.le_add_right, if_true, Nat.add_sub_cancel_left] at h1
  have lt : d / 2 < t.2.length := by split at pre <;> simpa [h2, ideal, asks] using pre
  have r := h1.2 _ lt
  rw [halfAt, chunk_words _ _ _ _ _ (lt.trans_le h1.1)] at r
  have := k _ (by rwa [Nat.mod_eq_of_lt (lt.trans_le h1.1)])
  simp only [Out.Holds, flat, Expr.value, Cert.Inv.range_map_getD ly, show Small.words y (List.range L) = y from Cert.Inv.range_map_getD ly, List.map, h2]
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  · simpa [ideal, gives] using this
  · simp only [ideal, gives, if_neg one_ne_zero, List.getD_cons_zero, List.headD_cons, ZMod.natCast_zmod_val, true_and] at this ⊢
    split at this <;> simpa [*] using this

/-- STATUS: if the check accepts and the parts fit the format, the functions from a on mean their lanes. -/
theorem lanes_sound {split} {parts : List Fn} {a} (c : aidsOk D split parts = true) (le : X.le 0 1) (fit : ∀ G, Gives G (parts.map some) → Fit X D.form.limbs D.form.entryClass G)
    (hv : Halves X D split) (B : Text.Part F a (aids D split parts a)) : ∀ e ∈ lanes D a, Means (flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2 := by
  simp only [aidsOk, Bool.and_eq_true, beq_iff_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩ := c
  have part (G : Calls) (i : ℕ) (f : Fn) (e : parts[i]? = some f) (x) : F.fn (a + i) x = f.eval G x :=
    (B.left i f e x).trans (eval_noApp (List.all_eq_true.1 c2 f (List.mem_of_getElem? e)) x)
  let S : Calls := ⟨fun i => F.fn (a + i), fun _ _ => True⟩
  have GS : Gives S (parts.map some) := fun i f e => part S i f (by
    rw [List.getElem?_map] at e; cases h : parts[i]? <;> simp_all)
  have ft := fit S GS
  have B' := B.right
  rw [c1] at B'
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · refine means_flat (List.all_eq_true.2 fun x hx => ?_) fun x M hM => ?_
    · have := List.all_eq_true.1 c7 x hx
      simp only [layLanes, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨m, -, h, -, rfl⟩ := hx
      simp_all [low]
    have k7 := List.all_eq_true.1 c7 M hM
    simp only [layLanes, List.mem_flatMap, List.mem_map, List.mem_range] at hM
    obtain ⟨m, hm, h, hh, rfl⟩ := hM
    have h2 : h < 2 := by simp at hh; omega
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at k7
    have M := Edge.Sym.Means.of (close_implements ⟨fun _ _ => [], fun _ _ => True⟩ _ c6)
    generalize Word.total _ = G at M
    obtain ⟨p0, p1, p2, rfl⟩ := List.length_eq_three.1 c1
    have g0 : ∀ y, G.fn 0 y = F.fn a y := fun y => (M.2 0 p0 rfl y).trans (part G 0 p0 rfl y).symm
    have g3 : G.fn 3 = (layFn D split 0).eval G := funext (M.2 3 _ rfl)
    have gw := funext (M.2 19 _ rfl)
    have BG : Text.Part G 4 (refs D.form.limbs 4 0) := fun i f e => M.2 _ f (by
      have lt := (List.getElem?_eq_some_iff.1 e).1
      simp only [Edge.Sym.fnAt, List.cons_append, List.nil_append, List.map_cons, Nat.add_comm 4 i, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map, e]; rfl)
    have lay : ∀ y, F.fn (a + 3) y = G.fn 3 y := fun y => (B' 0 _ rfl y).trans (g3 ▸ lay_shift g0 y)
    have t := Text.tie_sound (Gives.inlines M.2 _) c10 (x := x) nofun
    rw [show (List.map some ([p0, p1, p2] ++ layFn D split 0 :: refs D.form.limbs 4 0)).length = 19 from rfl,
      comp_eval (fun y => by rw [g3, ← c5]; exact List.length_map ..) (fun y => by rw [gw]; simp [Fn.eval, wrapFn]), gw, wrap_eval c8,
      wrap_eval (by
        simp only [List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq] at c9 ⊢
        intro q hq j hj
        have := List.mem_range'_1.1 hj; have := Nat.mul_le_mul_left D.form.limbs (Nat.succ_le_of_lt (c9 q hq)); rw [Nat.mul_succ] at this; omega),
      List.flatMap_map, List.flatMap_map, g3, show D.form.limbs * elements D = (layFn D split 0).nIn from rfl, ← eval_cut, ← g3, ← lay] at t
    have t := chunks (fun q => by simp [Part.value, view]) t
    have ly : (F.fn (a + 3) x).length = words D 2 := by rw [lay, g3, ← c5]; exact List.length_map ..
    refine Lane.named (by decide) ?_
    rintro vs hs - _ (_ | ⟨_, ⟨⟩⟩)
    have len : vs.length = size D 2 m := by simpa using hs.length_eq.symm
    have at' (i) (hi : i < vs.length) : Arg.Holds X x (.elem D.form.entryClass (List.range' (D.form.limbs * rank D (m, i, h)) D.form.limbs)) vs[i] := by
      simpa using hs.get (i := i) (by simpa [len] using hi) hi
    have fl : (vs.map (·.2)).flatten = vs.map (·.1.val) := by
      rw [show vs.map (·.2) = vs.map fun v => [v.1.val] from List.map_congr_left fun v hv => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv; exact (at' i hi).2]
      clear at' hs len; induction vs <;> simp_all
    simp only [Out.Holds, Format.has, if_neg k7.1.1.ne', ideal, gives, List.getD_cons_zero, fl, Cert.Inv.range_map_getD ly]
    refine hv 2 (by simp) m h _ _ (fun e he => mem_places hm (by simpa [len] using he) h2) (by simp [len]) fun e he => ?_
    have he : e < vs.length := by simpa using he
    have := t _ (mem_places hm (len ▸ he) h2)
    rw [view_value BG, List.drop_zero, Part.value, g0] at this
    rw [this]
    erw [Cert.Inv.range_map_getD (ft.1 _).1]
    simpa [he] using (ft.2 _ _ (by simp [Small.words])).1 (at' e he).1
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
    obtain ⟨g, hg, h, hh, q, hq, rfl⟩ := he
    have g9 : g.1 ≤ 14 := by have := of_decide_eq_true (List.all_eq_true.1 c4 g.1 (List.fst_mem_of_mem_zipIdx hg)); omega
    have at' (i : ℕ) (f : Fn) (hi : i < 15) (e : ((refs D.form.limbs (a + 4 + 15 * g.2) g.1).take 11 ++ (List.range 4).map fun q => signedFn D.form.limbs g.1 (16 * q) (a + 4 + 15 * g.2 + 7 + q) (a + 1))[i]? = some f) (y) :
        F.fn (a + 4 + 15 * g.2 + i) y = f.eval F y := by
      rw [show a + 4 + 15 * g.2 + i = a + 3 + (15 * g.2 + i + 1) by omega]
      exact B' _ f (by rw [List.getElem?_cons_succ, ← e]; exact (block_get (fun _ => rfl) hi hg).2) y
    intro x M hM
    cases List.mem_singleton.1 hM
    have fx (h u) (y) : ((fetchFn D.form.limbs g.1 h u).eval F y).length = D.form.limbs := by simp [Fn.eval, fetchFn, nodes]
    obtain rfl | rfl : h = 0 ∨ h = 1 := by simpa using hh
    · have e := at' (3 + q) (fetchFn D.form.limbs g.1 0 (16 * q)) (by omega) (by interval_cases q <;> rfl) x
      rw [show a + 4 + 15 * g.2 + 3 + 8 * 0 + q = a + 4 + 15 * g.2 + (3 + q) by omega, e]
      exact scan_holds (by decide) g9 (fx ..) fun v r => by simpa using r
    · have e := at' (11 + q) (signedFn D.form.limbs g.1 (16 * q) (a + 4 + 15 * g.2 + 7 + q) (a + 1)) (by omega) (by interval_cases q <;> rfl) x
      have f1 := fun y => at' (7 + q) (fetchFn D.form.limbs g.1 1 (16 * q)) (by omega) (by interval_cases q <;> rfl) y
      have fl := fun d => flip_sound c3 GS (fun y => (ft.1 y).2) (fx 1 (16 * q) x) d
      rw [show a + 4 + 15 * g.2 + 3 + 8 * 1 + q = a + 4 + 15 * g.2 + (11 + q) by omega, e,
        signed_eval' (F := F) (flip := a + 1) x (fun y => by rw [Nat.add_assoc _ 7, f1]; exact fx ..) (fl 0).1, Nat.add_assoc _ 7, f1,
        show 2 * D.form.limbs * 2 ^ g.1 + 1 = (fetchFn D.form.limbs g.1 1 (16 * q)).nIn from rfl, ← eval_cut]
      refine scan_holds (F := F) (by decide) g9 ((fl 0).1 _) fun v r => ?_
      erw [(fl _).2]
      generalize (x.getD _ 0).toNat / _ % 2 ^ 16 = d
      have : (BitVec.ofNat 64 d).toNat % 2 = d % 2 := by rw [BitVec.toNat_ofNat]; omega
      simp only [this, true_and]
      split
      · exact (ft.2 _ v (fx ..)).2 r
      · exact X.rep_mono le r

end NistP.Small.Seam
