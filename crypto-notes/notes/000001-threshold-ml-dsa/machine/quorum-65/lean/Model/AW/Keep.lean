import Model.AW.Fit
import Model.PW.Forms
import Model.PW.Base
/-! Observations that a move keeps, and the move at an adaptive corruption. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel PF2 PW PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab Sig.sumTo
variable {N : Nat} (E : Env) (k : FKey) (r : StS) (s : SL)

def Opened : Bool × Nat → Lin → Prop
  | (false, m), φ => m = 0 ∧ ∃ w, φ = .w w ∧ LinOk k r none w
  | (true, b), φ => φ = .w (.load k.rho 32) ∨ ∃ p ∈ s.phs, p.b = b ∧ ((∃ M, φ = .w (.psi p.I M)) ∨ ∃ cs v js z B x, p.y = some (cs, v, js, z) ∧
      s.bats[b]? = some B ∧ s.rd b = some x ∧ (φ = .w (.v (tab 2816 fun n => (B.1.d.sh n : FP)) p.I (x.2.2.rows p.I cs)) ∨
        φ ∈ forms p.I cs (((x.2.2.rows p.I cs).map (·.2.1)).zip v) js))
def keyed (x : Bool × Nat) (kd : Kind) (o : Sec) (d : Vec) : Sec := if x.1 then (stored kd o d).sec else .zero
/-- From u to u' the families move by amounts that are 0 at the places of corrupted parties and under all forms that have opened. -/
def Mv (u u' : Us N) : Prop := ∃ δ : Bool × Nat → Id → Sec, ∀ x F, s.fam x = some F →
  (∀ a j, Fam.vis { F with a := a } u' x j = (Fam.vis { F with a := a } u x j).add (δ x j)) ∧ (∀ c ∈ s.C F.m, ∀ o : Sec, o.add (δ x c) = o) ∧
  ∀ φ, Opened k r s x φ → ∀ j (o o' : Sec) kd d, φ.ev E (o.add (δ x j)) (keyed x kd (o'.add (δ (false, F.m) j)) d) = φ.ev E o (keyed x kd o' d)
def Stable (o : Us N → Ob) : Prop := ∀ u u', Mv E k r s u u' → o u' = o u
variable {E k r s}
theorem Stable.mono {r' : StS} {s' : SL} {o : Us N → Ob} (h : Stable E k r s o)
    (f : ∀ x F, s.fam x = some F → (∃ a, s'.fam x = some { F with a := a }) ∧ s.C F.m ⊆ s'.C F.m ∧ ∀ φ, Opened k r s x φ → Opened k r' s' x φ) :
    Stable E k r' s' o := fun u u' ⟨δ, e⟩ => h u u' ⟨δ, fun x F hx =>
  let ⟨⟨_, a⟩, b, c⟩ := f x F hx; let y := e x _ a
  ⟨y.1, fun z hz => y.2.1 z (b hz), fun φ hφ => y.2.2 φ (c φ hφ)⟩⟩
theorem show_stable {m : Nat} {i : Id} (h : i ∈ s.C m) : Stable E k r s (s.show (N := N) m i) := fun u u' ⟨δ, e⟩ => by
  refine Prod.ext rfl (funext fun x => ?_)
  simp only [SL.show]
  split
  · next z =>
    obtain ⟨F, c, rfl⟩ := Option.map_eq_some_iff.1 (_root_.of_decide_eq_true z)
    simp only [SL.vis, c, Option.map_some, Option.getD_some]
    exact ((e x F c).1 F.a i).trans ((e x F c).2.1 i h _)
  · rfl
theorem see_stable {x : Bool × Nat} {F F' : Fam} {l : List Lin} (c : s.fam x = some F) (c' : s.fam (false, F.m) = some F')
    (h : ∀ φ ∈ l, Opened k r s x φ) : Stable E k r s (s.see (N := N) E x l) := fun u u' ⟨δ, e⟩ => by
  refine Prod.ext (funext fun j => List.map_congr_left fun φ hφ => ?_) rfl
  have v : ∀ {y G}, s.fam y = some G → s.vis u' y j = (s.vis u y j).add (δ y j) := fun {y G} q => by
    simp only [SL.vis, q, Option.map_some, Option.getD_some]; exact (e y G q).1 G.a j
  have t := (e x F c).2.2 φ (h φ hφ) j (s.vis u x j) (s.vis u (false, F.m) j)
  rw [← v c, ← v c'] at t
  obtain ⟨_ | _, b⟩ := x
  · exact t .batch .nil
  · simp only [SL.fam, Option.bind_eq_some_iff, Option.map_eq_some_iff] at c
    obtain ⟨B, -, y, q, rfl⟩ := c
    simp only [SL.key, q, if_true, Option.map_some, Option.getD_some]
    exact t (kindOf y.1) y.2.1
/-- What the move needs. -/
structure Fine (N : Nat) (E : Env) (k : FKey) (r : StS) (s : SL) (h : Hid) : Prop where
  key : h.1 = k
  fam : ∀ x F, s.fam x = some F → x.2 < N ∧ F.f ≤ 63 ∧ F.C0 <:+ s.C F.m ∧ (∃ G, s.fam (false, F.m) = some G ∧ G.f = F.f ∧ G.m = F.m) ∧
    Inside F.msk ((s.hid h x).sub (s.fake E x))
  fit : ∀ x φ, Opened k r s x φ → s.fam x ≠ none → φ.Ok ∧ φ.ev E (s.hid h x) (if x.1 then hk k else .zero) = φ.ev E (s.fake E x) .zero
theorem sz (a : Sec) : a.add .zero = a := sec_ext (fun n => by simp only [Sec.add, Sec.zero]; grind) fun n => by simp only [Sec.add, Sec.zero]; grind
theorem drop_zero (C : List Id) (i j : Id) : drop .zero C i j = .zero :=
  sec_ext (fun n => by simp only [drop, Sec.sub, Sec.at, Sec.zero]; grind) fun n => by simp only [drop, Sec.sub, Sec.at, Sec.zero]; grind
theorem raw_zero (u : Us N) (y D i) (x : Bool × Nat) (h : y x = Sec.zero) : rawAt (shiftU y D i u) x = rawAt u x := funext fun t => by
  unfold rawAt; split
  · simp only [shiftU, h, Sec.zero]; congr 2 <;> funext n <;> grind
  · rfl
theorem gap_key (h : Hid) (m : Nat) : (∀ n, ((hk h.1).sub .zero).p n = if n < 2944 then ((s.hid h (false, m)).sub (s.fake E (false, m))).p n else 0) ∧
    ∀ n, ((hk h.1).sub .zero).q n = if n < 1280 then ((s.hid h (false, m)).sub (s.fake E (false, m))).q n else 0 := by
  refine ⟨fun n => ?_, fun n => ?_⟩ <;> simp only [SL.hid, SL.fake, Sec.sub, Sec.zero] <;> by_cases c : m = 0 <;>
    simp only [c, if_true, if_false, hidK, fakeK, hk] <;> grind
theorem corruption_mv {h : Hid} (g : Fine N E k r s h) {m : Nat} {G : Fam} (hm : s.fam (false, m) = some G) (hl : (s.C m).length < G.f) (i : Id) (u : Us N) :
    Mv E k r s u (shiftU (s.gap E h m) (s.since m) i u) := by
  refine ⟨fun x j => drop (s.gap E h m x) (s.C m) i j, fun x F c => ?_⟩
  obtain ⟨a1, a2, ⟨D, a3⟩, ⟨G', b1, b2, b3⟩, a5⟩ := g.fam x F c
  by_cases e : F.m = m
  · subst e
    obtain rfl : G = G' := Option.some.inj (hm.symm.trans b1)
    have y1 : s.gap E h F.m x = (s.hid h x).sub (s.fake E x) := if_pos (by simp [SL.on, c])
    have y2 : s.gap E h F.m (false, F.m) = (s.hid h (false, F.m)).sub (s.fake E (false, F.m)) := if_pos (by simp [SL.on, b1, b3])
    have d : s.since F.m x ++ F.C0 = s.C F.m := by simp only [SL.since, c, Option.map_some, Option.getD_some, ← a3]; simp
    refine ⟨fun a j => ?_, fun z hz o => drop_old o _ i hz, fun φ hφ j o o' kd v => ?_⟩
    · rw [← d]; exact vis_shift { F with a := a } u _ _ i x a1 a2 (by show _ < F.f; rw [d]; omega) (y1 ▸ a5) j
    · have t := g.fit x φ hφ (by rw [c]; nofun)
      simp only [add_drop, y1, y2, keyed]
      split
      · next q => rw [if_pos q, ← g.key] at t; rw [stored_lc kd o' _ v _ _ (gap_key h F.m).1 (gap_key h F.m).2]; exact ev_kept E φ t.1 t.2 ..
      · next q =>
        rw [if_neg q] at t
        have := ev_kept E φ t.1 t.2 o .zero (ell ptP (s.C F.m) (ptP j) - ell ptP (i :: s.C F.m) (ptP j))
          (ell ptQ (s.C F.m) (ptQ j) - ell ptQ (i :: s.C F.m) (ptQ j))
        rwa [show ∀ α β, lc .zero (Sec.zero.sub .zero) α β = .zero from fun _ _ =>
          sec_ext (fun n => by simp only [lc, Sec.sub, Sec.zero]; grind) fun n => by simp only [lc, Sec.sub, Sec.zero]; grind] at this
  · have y1 : s.gap E h m x = .zero := if_neg (by simp [SL.on, c, e])
    have y2 : s.gap E h m (false, F.m) = .zero := if_neg (by simp [SL.on, b1, b3, e])
    simp only [y1, y2, drop_zero, sz, Fam.vis, raw_zero u _ _ i x y1, implies_true, and_self]
/-- **The move at an adaptive corruption is valid.** -/
theorem corruption_valid {h : Hid} (g : Fine N E k r s h) {m : Nat} {G : Fam} (hm : s.fam (false, m) = some G) (hl : (s.C m).length < G.f) (i : Id)
    {L : List (Us N → Ob)} (hL : ∀ o ∈ L, Stable E k r s o) : Valid (unifT (Us N)) L (shiftU (s.gap E h m) (s.since m) i) :=
  ⟨pres_shift _ _ _, fun o ho u => hL o ho _ _ (corruption_mv g hm hl i u)⟩

/-- The bits of a tested phase on the fake values. -/
theorem fit_bit {b ws V} (t : Tidy s b V) {p : Ph} (m : p ∈ s.phs) (hb : p.b = b) {cs v js z} (y : p.y = some (cs, v, js, z))
    (l : v.length = (V.rows p.I cs).length) (hc : ∀ g, js = some g → g < v.length ∧ (cell1 (v.getD g 0)).isSome) {j : Nat} (hj : sOf js j / 3 = j) :
    bOf ((((V.rows p.I cs).map (·.2.1)).zip v).map (bShare (fakeB E s b ws V))) j = cOf (sOf js j) := by
  have one : ∀ g, ((((V.rows p.I cs).map (·.2.1)).zip v).map (bShare (fakeB E s b ws V))).getD g 0 = if js = some g then 1 else 0 := fun g => by
    by_cases c : g < v.length
    · have c' : g < (V.rows p.I cs).length := l ▸ c
      have q : (((V.rows p.I cs)[g]).1, ((V.rows p.I cs)[g]).2.1, v.getD g 0, if js = some g then some z else none) ∈ s.chalIxs b V :=
        List.mem_flatMap.2 ⟨p, List.mem_filter.2 ⟨m, decide_eq_true hb⟩, by
          rw [y]; exact List.mem_map.2 ⟨((V.rows p.I cs)[g], g), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem c'), rfl⟩⟩
      have := fit_b E ws t q
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
      simp only [List.getElem_zip, List.getElem_map, Option.map_some, Option.getD_some]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c, Option.getD_some] at this
      rw [this]
      by_cases o : js = some g
      · have w := (hc g o).2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c, Option.getD_some] at w
        simp [o, w]
      · simp [o]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), if_neg fun o => c (hc g o).1]; rfl
  unfold bOf
  rw [one, one]
  cases js with
  | none => simp only [sOf, reduceCtorEq, if_false]; unfold cOf; rw [if_pos (by omega)]; grind
  | some g =>
    simp only [sOf, Option.some.injEq] at hj ⊢
    by_cases c : g / 2 ≤ j
    · rw [if_pos c] at hj ⊢
      unfold cOf
      by_cases o : g % 2 = 0
      · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; grind
      · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; grind
    · rw [if_neg c]; unfold cOf; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; grind

end E2E.AW
