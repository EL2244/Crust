import MoulinProg.KRow
import MoulinProg.KTopCode
/-! Contract: the plan of a reply. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

/-- Only the lengths of the Sum stand in a. -/
def SumIn (R : Par) (r : Nat) (a : Vec) : Prop := a.size = 2320 ∧ (rd a 0, rd a 1) = R.sumLen r ∧ Bnd a (2 ^ 26) ∧ ∀ n, 2 ≤ n → rd a n = 0
theorem sumIn {R : Par} {r a b : Nat} (ha : a < 2 ^ 26) (hb : b < 2 ^ 26) (e : (a, b) = R.sumLen r) :
    SumIn R r (wr (wr (Lang.zeros 2320) 0 a) 1 b) ∧ (b = 0 → SumIn R r (wr (Lang.zeros 2320) 0 a)) ∧ (a = 0 → b = 0 → SumIn R r (Lang.zeros 2320)) := by
  have z : Bnd (Lang.zeros 2320) (2 ^ 26) := fun i => by rw [rd_zeros]; decide
  refine ⟨⟨by simp [size_wr, size_zeros], ?_, (z.wr ha).wr hb, fun n hn => ?_⟩, fun h => ⟨by simp [size_wr, size_zeros], ?_, z.wr ha, fun n hn => ?_⟩,
    fun h h' => ⟨size_zeros, by rw [rd_zeros, rd_zeros, ← e, h, h'], z, fun _ _ => rd_zeros⟩⟩
  · rw [← e]; simp [rd_wr, size_wr, size_zeros]
  · rw [rd_wr, if_neg (by omega), rd_wr, if_neg (by omega), rd_zeros]
  · rw [← e, h]; simp [rd_wr, size_zeros, rd_zeros]
  · rw [rd_wr, if_neg (by omega), rd_zeros]
theorem pl_ndeal {c w : Nat} (h : 2 ≤ w) : 2 * ((c + w - 1) / w) ≤ c + 1 := by
  have a := Nat.div_mul_le_self (c + w - 1) w
  generalize (c + w - 1) / w = x at *
  rcases x with _ | x
  · omega
  · have := Nat.mul_le_mul_left x h
    rw [Nat.succ_mul] at a; omega
def WordIn (R : Par) (r : Nat) (a : Vec) : Prop := a.size = 2320 ∧ (rd a 0, rd a 1) = R.sumLen r ∧ (rd a 3, rd a 4) = wordPlan R r ∧ Bnd a (2 ^ 26) ∧
  ∀ n, n = 2 ∨ 5 ≤ n → rd a n = 0
theorem SumIn.word {R r a} (h : SumIn R r a) : (∀ x y, x < 2 ^ 26 → y < 2 ^ 26 → (x, y) = wordPlan R r → WordIn R r (wr (wr a 3 x) 4 y)) ∧
    ((0, 0) = wordPlan R r → WordIn R r a) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x y hx hy e => ⟨by simp [size_wr, h1], by rw [← h2]; simp [rd_wr], by rw [← e]; simp [rd_wr, size_wr, h1], (h3.wr hx).wr hy, fun n hn => ?_⟩,
    fun e => ⟨h1, h2, by rw [h4 3 (by decide), h4 4 (by decide), e], h3, fun n hn => h4 n (by omega)⟩⟩
  rw [rd_wr, if_neg (by omega), rd_wr, if_neg (by omega), h4 n (by omega)]
def PiecesIn (R : Par) (i : Place) (l : List Place) (a b : Vec) : Prop := Bnd b (2 ^ 26) ∧ (∀ m, m < 528 ∨ 1552 ≤ m → rd b m = rd a m) ∧ ∀ j : Place,
  (rd b (528 + 2 * j), rd b (529 + 2 * j)) = (if j ∈ l then piecePlan R i 0 false j else (0, 0)) ∧
  (rd b (1040 + 2 * j), rd b (1041 + 2 * j)) = if j ∈ l then piecePlan R i 0 true j else (0, 0)
theorem PiecesIn.step {R i l a b} (h : PiecesIn R i l a b) (hb : b.size = 2320) {j : Place} {x a1 a2 a3 a4 : Nat} (hx : x = j.val)
    (e1 : (a1, a2) = piecePlan R i 0 false j) (e2 : (a3, a4) = piecePlan R i 0 true j) (k : a1 < 2 ^ 26 ∧ a2 < 2 ^ 26 ∧ a3 < 2 ^ 26 ∧ a4 < 2 ^ 26) :
    PiecesIn R i (l ++ [j]) a (wr (wr (wr (wr b (528 + 2 * x) a1) (529 + 2 * x) a2) (1040 + 2 * x) a3) (1041 + 2 * x) a4) := by
  subst hx
  have := j.isLt
  refine ⟨(((h.1.wr k.1).wr k.2.1).wr k.2.2.1).wr k.2.2.2, fun m hm => ?_, fun y => ?_⟩
  · simp (disch := omega) only [rd_wr, if_neg]; exact h.2.1 m hm
  · have := y.isLt
    by_cases e : y = j
    · subst e
      simp (disch := omega) only [rd_wr, size_wr, if_neg, if_pos, List.mem_append, List.mem_singleton, or_true, if_true, true_and, hb]
      exact ⟨e1, e2⟩
    · have : y.val ≠ j.val := fun x => e (Fin.ext x)
      simp (disch := omega) only [rd_wr, if_neg, List.mem_append, List.mem_singleton, e, or_false]
      exact h.2.2 y
theorem WordIn.plan {R : Par} {i r rc a b} (up : ¬ R.pk) (h : WordIn R r a) (hb : b.size = 2320)
    (k : r = 0 ∧ PiecesIn R i R.D a b ∨ r ≠ 0 ∧ b = a) : PlanE (runPlan R i r rc) b ∧ Bnd b (2 ^ 26) ∧
      ∀ n, n = 2 ∨ (8 ≤ n ∧ n < 528) ∨ 1552 ≤ n → rd b n = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases k with ⟨rfl, k1, k2, k3⟩ | ⟨n0, rfl⟩
  · refine ⟨⟨hb, by rw [k2 0 (by decide), k2 1 (by decide)]; exact h2, by rw [k2 3 (by decide), k2 4 (by decide)]; exact h3,
      by rw [k2 5 (by decide), h5 5 (by decide)]; simp [runPlan, up], by rw [k2 6 (by decide), k2 7 (by decide), h5 6 (by decide), h5 7 (by decide)]; simp [runPlan, up],
      fun j => ?_⟩, k1, fun n hn => by rw [k2 n (by omega), h5 n (by omega)]⟩
    rw [(k3 j).1, (k3 j).2]
    by_cases e : j ∈ R.D
    · rw [if_pos e, if_pos e]; exact ⟨rfl, rfl⟩
    · simp [e, runPlan, piecePlan, Par.Sends]
  · refine ⟨⟨hb, h2, h3, by rw [h5 5 (by decide)]; simp [runPlan, up], by rw [h5 6 (by decide), h5 7 (by decide)]; simp [runPlan, up], fun j => ?_⟩,
      h4, fun n hn => h5 n (by omega)⟩
    rw [h5 _ (by omega), h5 _ (by omega), h5 _ (by omega), h5 _ (by omega)]; simp [runPlan, piecePlan, n0]
theorem pl_facts {R : Par} {i : Place} {n : Nat} {hd : Vec} (up : ¬ R.pk) (ok : R.Ok) (hh : Params R i hd) (hr : n < R.stop i) :
    (2 ≤ R.wd ∧ R.cntP false ≤ 59186 ∧ R.cntP true ≤ 3253 ∧ R.cntQ false ≤ 64 ∧ R.cntQ true ≤ 2934 ∧ n < 22) ∧
    (rd hd 1 = 3 → (n = 2 → (2960, 1312) = R.sumLen n) ∧ (n ≠ 2 → (0, 0) = R.sumLen n)) ∧
    (rd hd 1 ≠ 3 → (n = 1 → (nsq R, 0) = R.sumLen n) ∧ (2 ≤ n → n < 15 → (rd j_rowT.data (20 * (n - 2)), 0) = R.sumLen n) ∧
      (n = 16 → (23304, 0) = R.sumLen n) ∧ (n = 18 → (7896, 0) = R.sumLen n) ∧
      (n ≠ 1 → ¬ (2 ≤ n ∧ n < 15) → n ≠ 16 → n ≠ 18 → (0, 0) = R.sumLen n)) ∧ (0, 0) = wordPlan R n := by
  have e1 := hh.par.1
  have p8 := (places_small up ok hh).2.2.2.2.2.2.2
  have w : 2 ≤ R.wd := by
    have := ok.f_pos; have := ok.S_len
    by_cases h : R.kind = .reshare
    · simp [Par.wd, Par.D, h]; omega
    · have := (p8 h).1; unfold Par.wd; omega
  rcases two_kinds up ok with h | h
  · obtain ⟨k15, -, -, -, c, -, e⟩ := numG h ok
    obtain ⟨c0, c1, c2, c3⟩ := cntG h
    have nr : R.kind ≠ .reshare := by rw [h]; exact nofun
    have h1 : rd hd 1 = 1 := by simp [e1, kindOf, h]
    have : n < 22 := by simpa [Par.stop, h, up, k15] using hr
    have m2 : R.M2 = 329 := rfl
    refine ⟨by omega, fun x => by omega, fun _ => ⟨fun x => ?_, fun x y => ?_, fun x => ?_, fun x => ?_, fun x y z u => ?_⟩, by simp [wordPlan, h]⟩
    all_goals rw [Par.sumLen, if_neg nr, if_neg up, k15]
    · rw [if_pos (by omega), x, c 0 (by decide)]; rfl
    · rw [if_pos (by omega), e n x (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), m2]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · have h1 : rd hd 1 = 3 := by simp [e1, kindOf, h]
    have : n < 5 := by simp only [Par.stop, h, if_true] at hr; split at hr <;> omega
    have c : R.cntP false = 32 ∧ R.cntP true = 2960 ∧ R.cntQ false = 64 ∧ R.cntQ true = 1312 := by simp [Par.cntP, Par.cntQ, h]
    refine ⟨by omega, fun _ => ⟨fun x => ?_, fun x => ?_⟩, fun x => absurd h1 x, by simp [wordPlan, h]⟩
    · rw [Par.sumLen, if_pos h, if_pos x]
    · rw [Par.sumLen, if_pos h, if_neg x]
theorem planK_spec {R : Par} {i : Place} {r rc : Nat} {pl hd : Vec} (up : ¬ R.pk) (ok : R.Ok) (hh : Params R i hd) (hr : r < R.stop i)
    (h9 : rd hd 9 = r + 2) (hp : pl = Lang.zeros 2320) : j_planK.Does O [] [pl, hd] fun _ out => PlanE (runPlan R i r rc) (out 0) ∧
      Bnd (out 0) (2 ^ 26) ∧ ∀ n, n = 2 ∨ (8 ≤ n ∧ n < 528) ∨ 1552 ≤ n → rd (out 0) n = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, n = r := ⟨r, rfl⟩
  obtain ⟨⟨w, c2, c3, q0, q1, n22⟩, F1, F2, F4⟩ := pl_facts up ok hh hr
  obtain ⟨-, -, -, -, -, -, -, -, e10⟩ := hh.par
  obtain ⟨-, -, p3, p4, -, p6, -⟩ := places_small up ok hh
  have sz := hh.size; have bh := hh.bnd
  have q2 : nsq R = 18728 := rfl
  have a1 := pl_ndeal (c := R.cntP false) w; have a2 := pl_ndeal (c := R.cntP true) w
  have a3 := pl_ndeal (c := R.cntQ false) w; have a4 := pl_ndeal (c := R.cntQ true) w
  have dl := p6.length_le
  have wl : R.wd ≤ R.D.length := Nat.sub_le ..
  have kg0 : ∀ g : Vec, g.size = 7 → j_kgeo.Does O [0] [g, hd] fun _ out => IsGeo R false (out 0) := fun g h => kgeo_spec O up ok hh h false
  have kg1 : ∀ g : Vec, g.size = 7 → j_kgeo.Does O [1] [g, hd] fun _ out => IsGeo R true (out 0) := fun g h => kgeo_spec O up ok hh h true
  subst hp
  vc_start
  vc
  have er : r = n := by omega
  subst er
  vc_call (fun (d : Vec) (hd' : d.size = 18) => offK_spec O up ok hh hd')
  obtain ⟨sd, -, -, -, -, -, -, -, d9, d10, d12, d13, d14, d15, d16⟩ := h_j_offK.row
  vc_call kg0
  have A := h_j_kgeo
  vc_call kg1
  have B := h_j_kgeo
  have g00 : rd g0 0 = R.D.length := rd_of_toList A
  have g01 : rd g0 1 = R.wd := rd_of_toList A
  vc_cut SumIn R r pl
  · vc_split
    · obtain ⟨x1, x2⟩ := F1 hc
      vc_split
      · vc; exact (sumIn (by decide) (by decide) (x1 hc)).1
      · vc; exact (sumIn (by decide) (by decide) (x2 hc)).2.2 rfl rfl
    obtain ⟨x1, x2, x3, x4, x5⟩ := F2 hc
    vc_split
    · vc; rw [d16]; exact (sumIn (by omega) (by decide) (x1 hc)).2.1 rfl
    have n1 := hc
    vc_split
    · have := j_rowT.bnd (20 * (r - 2))
      vc; exact (sumIn (by omega) (by decide) (x2 (by omega) (by omega))).2.1 rfl
    have n2 := hc
    vc_split
    · vc; exact (sumIn (by omega) (by decide) (x3 hc)).2.1 rfl
    have n3 := hc
    vc_split
    · vc; exact (sumIn (by omega) (by decide) (x4 hc)).2.1 rfl
    · vc; exact (sumIn (by decide) (by decide) (x5 n1 (by omega) n3 hc)).2.2 rfl rfl
  clear F1 F2
  have S2 := hcut.word.2 F4
  have s2 := S2.1
  vc_split
  · vc_for PiecesIn R i (R.places.take e) pl₀ pl
    · exact ⟨S2.2.2.2.1, fun _ _ => rfl, fun j => by simp [S2.2.2.2.2 _ (show 528 + 2 * j.val = 2 ∨ _ by omega), S2.2.2.2.2 _ (show 529 + 2 * j.val = 2 ∨ _ by omega),
        S2.2.2.2.2 _ (show 1040 + 2 * j.val = 2 ∨ _ by omega), S2.2.2.2.2 _ (show 1041 + 2 * j.val = 2 ∨ _ by omega)]⟩
    · have he : e < R.places.length := by omega
      have kat : rd hd (16 + e) = (R.places[e]!).val := by
        rw [hh.places.get (by simpa using he), getElem!_pos R.places e he]; simp [List.getD, he]
      have hi := List.idxOf_lt_length_of_mem hh.me
      have pos : R.places[rd hd 10]! = i := by rw [e10]; exact (getElem!_pos R.places _ hi).trans (List.getElem_idxOf hi)
      vc
      vc_call (sends_spec O up ok hh A he (by omega))
      have sa := h_j_sends
      vc_call (sends_spec O up ok hh B he (by omega))
      have sb := h_j_sends
      rw [pos] at sa sb
      have ba : a ≤ 1 := by rw [sa]; unfold bit; split <;> omega
      have bb : b ≤ 1 := by rw [sb]; unfold bit; split <;> omega
      have m1 : ∀ x y, x ≤ 1 → x * y ≤ y := fun x y h => by have := Nat.mul_le_mul_right y h; omega
      rw [← g01, ← d12] at a1; rw [← g01, ← d13] at a2; rw [← g01, ← d14] at a3; rw [← g01, ← d15] at a4
      have n1 := m1 a ((rd d 12 + rd g0 1 - 1) / rd g0 1) ba; have n2 := m1 a ((rd d 14 + rd g0 1 - 1) / rd g0 1) ba
      have n3 := m1 b ((rd d 13 + rd g0 1 - 1) / rd g0 1) bb; have n4 := m1 b ((rd d 15 + rd g0 1 - 1) / rd g0 1) bb
      vc
      rw [List.take_add_one, List.getElem?_eq_getElem he, ← getElem!_pos R.places e he]
      refine inv.step (by omega) (hj.trans kat) ?_ ?_ (by omega)
      · rw [sa, d12, d14, g01]; generalize R.places[e]! = z; unfold bit piecePlan ndeal; by_cases x : R.Sends false z i <;> simp [x, up]
      · rw [sb, d13, d15, g01]; generalize R.places[e]! = z; unfold bit piecePlan ndeal; by_cases x : R.Sends true z i <;> simp [x, up]
    · vc
      rw [g00, ← List.prefix_iff_eq_take.1 p6] at inv
      exact S2.plan up (by omega) (.inl ⟨by omega, inv⟩)
  · vc
    exact S2.plan up s2 (.inr ⟨by omega, rfl⟩)
end Threshold.JPf
