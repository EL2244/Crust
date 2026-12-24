import Signer.CoreSplitA
import Orc.Read
/-! Entries of the book, and the short vector behind a solution at a programmed point. -/
namespace MlDsa.Signer.Hop.Split
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y Env Mat Sol unifT polysQ tab abar)
open Problems.PK (coef_ext)
open Modular (Fq)
open Sig.Polys (Rq coef toq matVec ofInts ofInts_congr coef_add coef_sub coef_ofInts coef_zero coef_range)
open Sig.Encode (w1Encode)
open Rounding (highBits lowBits)
open Cover (Rets)

variable (A : Mat) (chal : Y → Sig.NP Int) (t : List Fq)
/-- A z - c t. -/
def back (y : Y) (z : Nat → Int) (i : Nat) : Rq := matVec A (polysQ z) i - toq (chal y) * polys t i
/-- The entry comes from a simulated attempt without shift. -/
def Made (e : (Req × View) × List Int) : Prop := ∃ z : Nat → Int, (∀ n < 1024, (z n).natAbs ≤ 130993) ∧ e.2 = tab 1024 z ∧
  e.1.2.w1 = high (back A chal t e.1.2.y z) ∧ (e.1.2.z = none ∨ e.1.2.z = some e.2)
theorem polys_nil (i : Nat) : polys [] i = 0 := coef_ext fun j hj => by
  rw [coef_zero]
  unfold coef polys Problems.polyQ
  rw [Sig.NP.coeff_ofCoeffs _ hj]; rfl
theorem unifNat_supp {n x : Nat} (h : (Problems.unifNat n).Supp x) : x < n := List.mem_range.1 (Orc.unif_supp h)
theorem passLaw_supp {b : Nat} (hb : b < 2 ^ 16) {z : Nat → Int} (h : (passLaw b).Supp z) : ∀ n < 1024, (z n).natAbs ≤ 130993 := fun n hn => by
  unfold passLaw at h
  obtain ⟨x, hx, e⟩ := supp_map ((Orc.draws_supp h).1 n hn)
  have := unifNat_supp hx
  omega
section
attribute [local irreducible] tab high
theorem made_view (r : Req) (y : Y) (fz fr : List Bool) (ok : Bool) {z : Nat → Int} (hz : ∀ n < 1024, (z n).natAbs ≤ 130993) :
    Made A chal t ((r, view y (high (back A chal t y z)) fz fr z ok), tab 1024 z) := by
  refine ⟨z, hz, rfl, rfl, ?_⟩
  unfold view
  split
  · exact .inl rfl
  · exact .inr rfl
theorem sim_made {r : Req} (hr : r.v = []) {y : Y} {p : View × List Int} (h : (simView A chal t r y).Supp p) :
    Made A chal t ((r, p.1), p.2) := by
  obtain ⟨m, _, h⟩ := supp_bind h
  obtain ⟨z, hz, e'⟩ := supp_map h
  have e : (fun i => commitment A r z i - toq (chal y) * polys t i) = back A chal t y z := funext fun i => by
    unfold commitment back
    rw [hr, polys_nil]; grind
  dsimp only at e'
  rewrite [e] at e'
  subst e'
  dsimp only
  exact made_view A chal t r y _ _ _ (passLaw_supp r.b.isLt hz)
end
theorem sim_inv (l : Book) (q : Low) (hl : ∀ e ∈ l, Made A chal t e) (hq : q.bare) :
    Rets (fun r => ∀ e ∈ r.2, Made A chal t e) (simStep A chal t l q) := by
  cases q with
  | inl p =>
    show Rets _ ((l.read p).map _)
    unfold Book.read
    cases look l.ov p with
    | none => exact fun _ => hl
    | some y => exact hl
  | inr r =>
    intro y _ p hp e he
    rcases List.mem_cons.1 he with rfl | he
    · exact sim_made A chal t hq.1 hp
    · exact hl e he

theorem length_w1 (w : Nat → Nat → Int) : (w1Encode w).length = 768 := Sig.Encode.length_w1Encode w
theorem look_ov (l : Book) (p : XQ) : look l.ov p = (l.find? fun e => hpt (e.1.1.μ ++ e.1.2.w1) = p).map (·.1.2.y) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    show (if hpt (e.1.1.μ ++ e.1.2.w1) = p then some e.1.2.y else look (Book.ov l) p) = _
    rw [List.find?_cons]
    by_cases c : hpt (e.1.1.μ ++ e.1.2.w1) = p
    · rw [if_pos c, decide_eq_true c]; rfl
    · rw [if_neg c, decide_eq_false c]; exact ih
theorem polysQ_sub {g a b : Nat → Int} {i : Nat} (h : ∀ j < 256, g (256 * i + j) = a (256 * i + j) - b (256 * i + j)) :
    polysQ g i = polysQ a i - polysQ b i := coef_ext fun j hj => by
  unfold polysQ
  rw [coef_sub, coef_ofInts _ hj, coef_ofInts _ hj, coef_ofInts _ hj, h j hj]; omega
theorem matVec_sub {g a b : Nat → Rq} (h : ∀ l < 4, g l = a l - b l) (i : Nat) : matVec A g i = matVec A a i - matVec A b i := by
  unfold matVec
  rw [← Sig.sumTo_sub]
  exact Sig.sumTo_congr fun l hl => by rw [h l hl]; grind
theorem split_poly (u : Rq) (w e : Nat → Int) (hw : ∀ j < 256, w j = highBits 95232 (coef u j)) :
    ofInts (fun j => e j + lowBits 95232 (coef u j)) + ofInts (fun j => 190464 * w j) = ofInts e + u := coef_ext fun j hj => by
  have a := (Rounding.decompose_spec (γ := 95232) (Or.inl (by decide)) (coef u j)).1
  have b := coef_range u j
  rw [coef_add, coef_add, coef_ofInts _ hj, coef_ofInts _ hj, coef_ofInts _ hj, hw j hj]
  omega
theorem ar_gap {a b c e f w u : Rq} (h1 : a - c + e = w) (h2 : u = b - c) (h3 : f + w = e + u) : a - b + f = 0 := by grind

theorem solves {x : Sol} {y : Y} {z : Nat → Int} (ok : x.Ok A t (chal y)) (hx : ∀ n < 1024, (x.z n).natAbs < 130994)
    (hz : ∀ n < 1024, (z n).natAbs ≤ 130993) (hw : high (back A chal t y z) = w1Encode x.w1) (ne : tab 1024 z ≠ tab 1024 x.z)
    {g : Nat → Int} (g1 : ∀ n < 1024, g n = x.z n - z n)
    (g2 : ∀ n < 1024, g (1024 + n) = x.e n + lowBits 95232 (flat (back A chal t y z) n)) : Solves A g := by
  have sp := fun r => Rounding.decompose_spec (γ := 95232) (Or.inl (by decide)) r
  refine ⟨?_, fun n hn => ?_, fun i hi => ?_⟩
  · refine Classical.byContradiction fun c => ne (List.map_congr_left fun n hn => ?_)
    have hn := List.mem_range.1 hn
    have : g n = 0 := Classical.byContradiction fun d => c ⟨n, by omega, d⟩
    have := g1 n hn
    omega
  · by_cases c : n < 1024
    · have := g1 n c; have := hx n c; have := hz n c; omega
    · have a := g2 (n - 1024) (by omega)
      have b := ok.2.2.1 (n - 1024) (by omega)
      have d := sp (flat (back A chal t y z) (n - 1024))
      rw [show 1024 + (n - 1024) = n by omega] at a
      omega
  · have w := Sig.Encode.w1Encode_inj (fun i j => ⟨(sp _).2.2.2.1, by have := (sp (coef (back A chal t y z i) j)).2.2.2.2; omega⟩) ok.1 hw
    have e1 : matVec A (polysQ g) i = matVec A (polysQ x.z) i - matVec A (polysQ z) i :=
      matVec_sub A (fun l hl => polysQ_sub fun j hj => g1 _ (by omega)) i
    have e2 : polysQ g (4 + i) = ofInts fun j => x.e (256 * i + j) + lowBits 95232 (coef (back A chal t y z i) j) :=
      ofInts_congr fun j hj => by
        rw [show 256 * (4 + i) + j = 1024 + (256 * i + j) by omega, g2 _ (by omega), flat, show (256 * i + j) / 256 = i by omega,
          show (256 * i + j) % 256 = j by omega]
    unfold abar
    rw [e1, e2]
    exact ar_gap (ok.2.2.2 i hi) rfl (split_poly _ _ _ fun j hj => (w i j hi hj).symm)

theorem back_tab (y : Y) (z : Nat → Int) : back A chal t y ((tab 1024 z).getD · 0) = back A chal t y z := funext fun i => by
  unfold back matVec
  rw [Sig.sumTo_congr fun l hl => congrArg (A i l * ·) (show polysQ ((tab 1024 z).getD · 0) l = polysQ z l from
    ofInts_congr fun j hj => congrArg (· % 8380417) (Orc.getD_tab z 0 (show 256 * l + j < 1024 by omega)))]
/-- A valid and fresh solution at a programmed point. -/
theorem programmed (E : Env) {x : Sol} {l : Book} (hl : ∀ e ∈ l, Made A E.chal t e) {y : Y} (hy : look l.ov (solPt x) = some y)
    {strong : Bool} (ok : x.Ok A t (E.chal y)) (fr : Fresh strong x (l.map (·.1))) :
    strong = true ∧ (Solves A (gap E A t (x, l)) ∨ Hit l (tab 1024 x.z)) := by
  rw [look_ov] at hy
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hy
  have mem := List.mem_of_find?_eq_some he
  have p0 := List.find?_some he
  have pt : e.1.1.μ ++ e.1.2.w1 = x.μ ++ w1Encode x.w1 := congrArg (fun p : XQ => p.2.1) (of_decide_eq_true p0)
  obtain ⟨z, hz, e2, ew, ez⟩ := hl e mem
  obtain ⟨eμ, e1⟩ := List.append_inj' pt (by rw [ew, high, length_w1, length_w1])
  cases strong with
  | false => exact absurd eμ (fr e.1 (List.mem_map_of_mem mem))
  | true =>
    refine ⟨rfl, ?_⟩
    by_cases c : tab 1024 z = tab 1024 x.z
    · rcases ez with ez | ez
      · exact .inr ⟨e, mem, ez, e2.trans c⟩
      · exact absurd ⟨eμ, e1, ez.trans (congrArg some (e2.trans c))⟩ (fr.2 e.1 (List.mem_map_of_mem mem))
    · refine .inl (solves A E.chal t ok fr.1 hz (ew.symm.trans e1) c (fun n hn => ?_) fun n hn => ?_)
      · simp only [gap, he, if_pos hn]
        rw [e2, Orc.getD_tab _ _ hn]
      · simp only [gap, he, if_neg (show ¬ 1024 + n < 1024 by omega), Nat.add_sub_cancel_left]
        rw [e2, ← back_tab A E.chal t _ z]; rfl
end MlDsa.Signer.Hop.Split
