import CoordinatorProg.LineKit
/-! Facts on the store of a replay. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable {o : Ops} {c : Lot} {B : Ledger} {Y : Rerun} {pub sec : Vec} {i : Place}

theorem y_did {s s' : Store} {r : Bytes} {Q : Store → Prop} (h : Q s') : Out.Did s [.commit s', .reply r []] r Q := by
  obtain ⟨a1, -, a3, a4, a5⟩ := trace_facts (s' := s') [] r []
  exact ⟨a1, a4, a3, a5.symm ▸ h⟩
theorem y_run {s : Store} {r : Bytes} (h : YRep o c B Y pub sec) :
    Out.Did s [.commit (pub.toList, sec.toList), .reply r []] r (Run o ((some Y).map (c, B, ·))) := y_did h
theorem y_marks {O : Oracle} {p : Lang.Proc} {a b d e g h r : Bytes} {z : Store} {Q : Store → Prop} (f : p.head.fits 0 ([a, b, d, e, g, h].map (·.length)) = true)
    (k : p.Gives O [a.toArray, b.toArray, d.toArray, e.toArray, g.toArray, h.toArray] fun l => Out.Did z l r Q) : Out.Did z (marks O p [a, b, d, e, g, h]) r Q :=
  Proc.Gives.marks (ins := [a, b, d, e, g, h]) f k
theorem y_not {p : Prop} {_ : Decidable p} : bit p ^^^ 1 = bit (¬ p) := by by_cases a : p <;> simp [bit, *]
theorem y_strip (x : Bytes) (y : E2E.Y) (w : Bool) (a : Bytes) : (strip o x y i w a).length = a.length := by simp [strip, xorB, length_take']
theorem y_mx (f : Fine c) : eng.mx c.R + 4096 < 2 ^ 25 := by
  have e := congrArg (·.2.2) (needs_eq c.R)
  have := (Pk.small f.ok.2.1 f.ok.1).2
  rw [needs, if_pos f.ok.2.1] at e
  dsimp only at e
  omega
theorem y_none {s : Bytes} (h : rd pub 0 = 0) : Run o none (pub.toList, s) := by
  show pub.toList.headD 0 = 0
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD, getD_toList, h]
theorem y_zero {z : Store} (h : Run o none z) : rd z.1.toArray 0 = 0 := by
  rw [← getD_toList, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, ← List.headD_eq_head?_getD]; exact h
theorem y_word {x : Nat} (h : x + 8 ≤ 608) : word (slice pub 64 608) x = word pub (64 + x) :=
  word_move fun k hk => by rw [rd_slice_lt (by omega), Nat.add_assoc]
theorem y_load (O : Oracle) {a : Vec} {x : Nat} (h : x + 8 ≤ a.size) (b : Bnd a 256) : load64.Does O [] [slice a x 8] fun r _ => r = word a x :=
  (load64.spec O _ (size_slice h) b.slice).mono fun _ _ h => h.1.trans (le_slice_zero (Nat.le_refl _))
theorem y_len (m : Inner) (k : List Bytes) : 64 ≤ (plain m k).length := by
  rw [plain, List.length_append, List.length_append, List.length_replicate]; omega
theorem y_one (v : Nat) : (wr (Lang.zeros 1) 0 v).toList = [v] := Fm.one_list size_zeros v
theorem y_seeds (f : Fine c) : (if c.R.kind = .batch ∧ i ∈ c.R.D then nPairs c.R else 0) = c.seedNo i ∧ nPairs c.R = 40 := by
  obtain ⟨-, -, -, k, -, -, -, -, -, -, -, -, -, p, -, b⟩ := Pk.task_eq f.ok.2.1 f.ok.1
  have e : nPairs c.R = 40 := by
    have L := (Pk.task_le c.R.task (Pk.task_eq f.ok.2.1 f.ok.1).2.2.2.2.2.1).1
    have := (f.ok.1.K_ok b).1
    have a : c.R.task.Ka = max 4 (c.R.task.K / 4) := rfl
    omega
  simp only [b, true_and, e, Lot.seedNo]
theorem y_at (f : Fine c) {k : Nat} : c.at k ∈ c.R.places ↔ k < c.R.places.length := by
  unfold Lot.at
  refine ⟨fun m => Classical.byContradiction fun n => ?_, fun h => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at m
    exact absurd ((Pk.task_eq f.ok.2.1 f.ok.1).2.2.2.2.2.2.2.2.2.2.2.1 _ m) (by decide)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
/-- The store from its parts. -/
theorem y_make (f : Fine c) {px sx hd ks : Vec} (bp : Bnd pub 256) (bs : Bnd sec 256) (z1 : pub.size = 108800 + px.size) (z2 : sec.size = 85672 + sx.size)
    (e1 : ∀ n, n < px.size → rd pub (108800 + n) = rd px n) (e2 : ∀ n, n < sx.size → rd sec (85672 + n) = rd sx n) (e3 : ∀ n, n < 85672 → rd sec n = rd ks n)
    (e4 : ∀ n, n < 608 → n ≠ 9 → rd pub (64 + n) = rd hd n) (H : Hdr c.R Y.i (eng.ep c.R) (eng.es c.R) (eng.mx c.R) hd px sx)
    (K : Keys o c.R Y.i B.rid (Y.view o c B).s zeroKey hd ks) (st : eng.St o c.R Y.i (Y.view o c B).s zeroKey c.x.key Y.tr px sx)
    (round : rd pub 0 = Y.tr.length + 2 ∧ Y.tr.length ≤ 15) (rho : Has pub 32 (rhoBytes c.x.key.ρ))
    (ths : ∀ n, n < 22 → Has pub (1024 + 64 * n) (bytesOf (B.ths n))) (om : Y.ω.1 = zeroOm.1 ∧ Y.ω.2.1 = zeroOm.2.1)
    (seeds : Y.seeds = tab (c.seedNo Y.i) (seedAt ks)) (t1 : Has sx (word hd 288) (Y.text o c B)) (t2 : Has pub 8 (Moulin.le 8 (Y.text o c B).length))
    (t3 : (Y.text o c B).length ≤ eng.mx c.R + 4096) : YRep o c B Y pub sec := by
  have mx := y_mx f
  have a : pxOf pub = px := vec_ext (by rw [size_pxOf (by omega)]; omega) fun n hn => by rw [size_pxOf (by omega)] at hn; rw [rd_pxOf, e1 n (by omega)]
  have b : sxOf sec = sx := vec_ext (by rw [size_sxOf (by omega)]; omega) fun n hn => by rw [size_sxOf (by omega)] at hn; rw [rd_sxOf, e2 n (by omega)]
  have d : ksOf sec = ks := vec_ext (by rw [size_ksOf (by omega), K.size]) fun n hn => by rw [size_ksOf (by omega)] at hn; rw [rd_ksOf hn, e3 n hn]
  have s : (slice pub 64 608).size = 608 := size_slice (by omega)
  have g : ∀ n, n < 608 → n ≠ 9 → rd (slice pub 64 608) n = rd hd n := fun n h1 h2 => by rw [rd_slice_lt h1, e4 n h1 h2]
  have w : word pub 352 = word hd 288 := word_move fun k hk => by rw [← e4 _ (by omega) (by omega), show 64 + (288 + k) = 352 + k by omega]
  exact ⟨f, ⟨by omega, by omega, bp, bs⟩, round, H.keep ⟨s, bp.slice⟩ (fun k _ _ _ _ _ => g k (by omega) (by omega)) ⟨by rw [a], bp.slice⟩ ⟨by rw [b], bs.slice⟩,
    rho, ths, by rw [d]; exact K.keep ⟨s.trans H.size.symm, fun k _ _ => g k (by omega) (by omega)⟩ ⟨K.size, K.bnd⟩ fun _ _ => rfl, om, by rw [d]; exact seeds,
    by rw [a, b]; exact st, by rw [b, w]; exact t1, word_le t2 (by omega), t3⟩
theorem y_le {a : Vec} {x : Nat} (h : a.toList = Moulin.le 8 x) : Bnd a 256 := Pf.bnd_of_bytes h fun y m => by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 m
  exact Nat.mod_lt _ (by decide)
/-- Writes to the room for messages change nothing. -/
theorem YRep.keep (h : YRep o c B Y pub sec) {p : Vec} (s : p.size = pub.size) (b : Bnd p 256) (e : ∀ k, k < 108800 + word pub 336 → rd p k = rd pub k) :
    YRep o c B Y p sec := by
  have z := h.size.1
  have hd : slice p 64 608 = slice pub 64 608 := slice_congr s fun j hj => e _ (by omega)
  have w : ∀ x, x < 1000 → word p x = word pub x := fun x hx => word_keep fun k _ _ => e k (by omega)
  have sp : (pxOf p).size = (pxOf pub).size := by rw [size_pxOf z, size_pxOf (by omega), s]
  refine ⟨h.fine, ⟨by omega, h.size.2.1, b, h.size.2.2.2⟩, by rw [e 0 (by omega)]; exact h.round, ?_,
    h.rho.keep s fun k _ hk => e k (by rw [show (rhoBytes c.x.key.ρ).length = 32 by simp [rhoBytes, tab]] at hk; omega),
    fun n hn => (h.ths n hn).keep s fun k _ hk => e k (by rw [len_y] at hk; omega), hd ▸ h.keys, h.om, h.seeds, ?_, ?_⟩
  · rw [hd]; exact h.hdr.keep ⟨h.hdr.size, h.hdr.bnd⟩ (fun _ _ _ _ _ _ => rfl) ⟨sp, b.slice⟩ ⟨rfl, h.hdr.bsx⟩
  · exact eng.frame _ _ _ _ _ _ _ _ _ _ _ _ h.hdr h.st sp rfl
      (fun n hn => by rw [y_word (by omega)] at hn; rw [rd_pxOf, rd_pxOf, e _ (Nat.add_lt_add_left hn _)]) fun _ _ _ => rfl
  · rw [w _ (by omega), w _ (by omega)]; exact h.text
end Threshold.JPf.Ln
