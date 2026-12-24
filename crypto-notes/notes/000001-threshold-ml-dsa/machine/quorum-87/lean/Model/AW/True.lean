import Model.AW.Keep
import Model.PF2.BlkCodes
/-! The relation of step L1, and that it gives what the move needs. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel PF2 PW PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab Sig.sumTo phNo HBat.v HBat.z bShare vShare
variable (E : Env) (k : FKey) (r : StS) (s : SL)

noncomputable def rowsT (B : HBat) (V : Views) (I : List Nat) (cs : Ch) : List Row :=
  (V.rows I cs).map fun x => (B.v k x.1 x.2.1 x.2.2, B.bit k x.1 x.2.1 x.2.2, B.z k x.1 x.2.2)
/-- The values that the dealer holds are the true ones. -/
structure Vals : Prop where
  pass : testSum k.s 0 = 1 ∧ testSum k.s 1 = 1
  t : r.h.kr.e.isSome → s.t = tOf (E.xa k.rho) k.s ∧ s.sd = k.sd
  d2 : ∀ V, r.tie = some V → s.d2 = (V, d2Of k (r.h.kr.w.getD fun _ => 0) V)
  len : s.bats.length = r.h.bats.length
  bat : ∀ (b : Nat) B, r.h.bats[b]? = some B → r.h.kr.e.isSome ∧ B.K = 32 ∧ (∀ t c, (B.d.nonceKit t).r c < 16291530649) ∧
    s.bats[b]? = some (pubB B.f B.H B.d.sh, PB.wsOf E k B) ∧ ∀ x, s.rd b = some x → Tidy s b x.2.2 ∧
      (∀ p e, p < nPh → e < 10 → x.2.2.ins (xb + (8192 * p + e)) = true) ∧ ∀ p ∈ s.phs, p.b = b → phNo p.I < nPh ∧
        p.ψ = (tab 10 fun e => (B.d.ex (8192 * phNo p.I + e) : FP)) ∧ ∀ cs v js z, p.y = some (cs, v, js, z) →
          (∀ y ∈ x.2.2.rows p.I cs, y.1 < 32 ∧ y.2.1 < 160 ∧ x.2.2.live (y.2.1 / 2) = true) ∧ v = (rowsT k B x.2.2 p.I cs).map (·.1) ∧
          js = firstChalIx ((rowsT k B x.2.2 p.I cs).map (·.2.1)) ∧ z = zOpen (rowsT k B x.2.2 p.I cs)
variable {E k r s}
theorem tab_self {α : Type} (n : Nat) (f : Nat → α) (z : α) : tab n ((tab n f).getD · z) = tab n f := tab_congr fun i h => by rw [tab_getD, if_pos h]
theorem flat_get (f : Nat → Nat → Fq) : ∀ {K a : Nat}, a < K → ∀ {m : Nat}, m < 2048 →
    ((List.range K).flatMap fun a => tab 2048 (f a)).getD (2048 * a + m) 0 = f a m
  | K + 1, a, h, m, hm => by
    have l := flat_len (List.range K) 2048 f
    rw [List.length_range] at l
    rw [List.range_succ, List.flatMap_append, List.getD_eq_getElem?_getD]
    by_cases c : a < K
    · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, flat_get f c hm]
    · rw [List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, List.flatMap_singleton, tab_getD, if_pos (by omega), l,
        show a = K by omega, Nat.add_sub_cancel_left]
theorem chalIx_mem {b V} {p : Ph} (m : p ∈ s.phs) (hb : p.b = b) {cs v js z} (y : p.y = some (cs, v, js, z)) {g : Nat} {x} (c : (V.rows p.I cs)[g]? = some x) :
    (x.1, x.2.1, v.getD g 0, if js = some g then some z else none) ∈ s.chalIxs b V :=
  List.mem_flatMap.2 ⟨p, List.mem_filter.2 ⟨m, decide_eq_true hb⟩, by rw [y]; exact List.mem_map.2 ⟨(x, g), List.mem_zipIdx_iff_getElem?.2 c, rfl⟩⟩
/-- The challenge that opens has the bit 1. -/
theorem chalIx_one {bs : List FP} (hb : ∀ b ∈ bs, b = 0 ∨ b = 1) {g : Nat} (h : firstChalIx bs = some g) : bs.getD g 0 = 1 := by
  have l : g < 6 := List.mem_range.1 (List.mem_of_find?_eq_some h)
  have e := bits_of hb (j := g / 2) (by omega) (by rw [h]; simp only [sOf, Nat.le_refl, if_true]; omega)
  have a := getD_bit hb (2 * (g / 2)); have b := getD_bit hb (2 * (g / 2) + 1)
  rw [h] at e; simp only [sOf, Nat.le_refl, if_true] at e; unfold cOf bOf at e
  have n1 : (1 : FP) ≠ 0 := by decide
  have n2 : (2 : FP) ≠ 0 := by decide
  by_cases o : g % 2 = 0
  · rw [if_neg (by omega), if_pos (by omega)] at e; rw [show g = 2 * (g / 2) by omega]; grind
  · rw [if_neg (by omega), if_neg (by omega)] at e; rw [show g = 2 * (g / 2) + 1 by omega]; grind
theorem cell_some {v : FP} {x : Nat} (l : x < 16291530649) (a : rowL.Admits v.val x) : (cell1 v).isSome := by
  unfold cell1
  rw [List.find?_isSome]
  exact ⟨x / 2 ^ 27, List.mem_range.2 (by omega), decide_eq_true ((admits_cell _ x).2 a)⟩
attribute [local irreducible] cell1
theorem fits (h : Vals E k r s) (x φ) (o : Opened k r s x φ) (f : s.fam x ≠ none) :
    φ.Ok ∧ φ.ev E (s.hid (k, r.h.kr.w.getD fun _ => 0, r.h.bats) x) (if x.1 then hk k else .zero) = φ.ev E (s.fake E x) .zero := by
  obtain ⟨_ | _, b⟩ := x
  · obtain ⟨rfl, w, rfl, c⟩ := o
    simp only [Lin.ev, SL.hid, SL.fake, if_true, Lin.Ok]
    cases w with
    | seed => exact ⟨rfl, (hid_seed' ..).trans (fit_seed ..).symm⟩
    | tz ρ d => rw [c.1, hid_tz', fit_tz, (h.t c.2).1]; exact ⟨rfl, vec_ext rfl (tab_self ..).symm⟩
    | tee V =>
      have e := fit_tee E s .zero
      rw [h.d2 V c] at e
      rw [hid_tee', e, h.pass.1, h.pass.2]; simp only [val, h.d2 V c]
      exact ⟨rfl, vec_ext (congrArg (· ++ _) (by rw [show (1 : FP) - 1 = 0 by grind])) rfl⟩
    | _ => exact c.elim
  · obtain ⟨F, c⟩ := Option.ne_none_iff_exists'.1 f
    simp only [SL.fam, Option.bind_eq_some_iff, Option.map_eq_some_iff] at c
    obtain ⟨B', c1, x, c2, -⟩ := c
    have lt : b < r.h.bats.length := h.len ▸ (List.getElem?_eq_some_iff.1 c1).1
    obtain ⟨e, K, rg, c3, c4⟩ := h.bat b _ (List.getElem?_eq_getElem lt)
    obtain ⟨t, ins, ph⟩ := c4 x c2
    simp only [SL.hid, SL.fake, List.getElem?_eq_getElem lt, c2, c3, if_true]
    generalize r.h.bats[b] = B at *
    rcases o with rfl | ⟨p, m, hb, ⟨M, rfl⟩ | ⟨cs, v, js, z, B2, x2, y, d1, d2, o⟩⟩
    · refine ⟨rfl, ?_⟩
      have a := fit_load E s b (PB.wsOf E k B) x.2.2
      rw [(h.t e).2] at a
      have a2 := hid_load' E k B x.2.2.live x.2.2.ins
      rw [show What.load k.rho B.K = .load k.rho 32 by rw [K]] at a2
      simp only [Lin.ev]
      rw [a2, show k.rho = FKey.rho ⟨fun _ => 0, k.sd⟩ from rfl, a]
      refine vec_ext rfl ?_
      unfold PB.wsOf; rw [K]
      exact flat_congr fun a ha => tab_congr fun n hn => (flat_get _ (List.mem_range.1 ha) hn).symm
    · refine ⟨rfl, ?_⟩
      simp only [Lin.ev, form]
      refine vec_ext (tab_congr fun n hn => ?_) rfl
      have a := fit_psi E (PB.wsOf E k B) t m hb hn
      rw [(ph p m hb).2.1, tab_getD, if_pos hn, ← hid_ex' k B x.2.2.live _ (ins _ _ (ph p m hb).1 hn)] at a
      simpa only [Nat.add_assoc] using a.symm
    · obtain rfl : x = x2 := Option.some.inj (c2.symm.trans d2)
      obtain rfl := Option.some.inj (c3.symm.trans d1)
      obtain ⟨lw, v1, v2, v3⟩ := (ph p m hb).2.2 cs v js z y
      have vg : ∀ {g w}, (x.2.2.rows p.I cs)[g]? = some w → v.getD g 0 = B.v k w.1 w.2.1 w.2.2 := fun {g w} q => by
        simp only [v1, rowsT, List.getD_eq_getElem?_getD, List.getElem?_map, q, Option.map_some, Option.getD_some]
      have bt : ∀ c ∈ (rowsT k B x.2.2 p.I cs).map (·.2.1), c = 0 ∨ c = 1 := fun c q => by
        simp only [rowsT, List.map_map, List.mem_map] at q
        obtain ⟨w, -, rfl⟩ := q
        simp only [Function.comp, HBat.bit, Sig.iv]; split <;> simp
      have op : ∀ g, js = some g → ∃ w, (x.2.2.rows p.I cs)[g]? = some w ∧ B.bit k w.1 w.2.1 w.2.2 = 1 := fun g q => by
        have := chalIx_one bt (v2.symm.trans q)
        simp only [rowsT, List.getD_eq_getElem?_getD, List.getElem?_map] at this
        cases w : (x.2.2.rows p.I cs)[g]? with
        | none => rw [w] at this; exact absurd (show (0 : FP) = 1 from this) (by decide)
        | some w' => rw [w] at this; exact ⟨w', rfl, this⟩
      rcases o with rfl | o
      · refine ⟨rfl, (hid_v' E k B _ _ p.I _ fun w q => by have := lw w q; exact ⟨by omega, by omega, by omega, this.2.2⟩).trans ?_⟩
        simp only [Lin.ev, form]
        refine vec_ext (List.map_congr_left fun w q => ?_) rfl
        obtain ⟨g, q'⟩ := List.getElem?_of_mem q
        exact ((fit_v E _ t (chalIx_mem m hb y q') (lw w q).1 _ _).trans (vg q')).symm
      · rcases List.mem_append.1 o with o | o
        · unfold tab at o
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 o
          split
          · next q =>
            have e1 : ((x.2.2.rows p.I cs).map (·.2.1)).zip v = (x.2.2.rows p.I cs).map fun w => (w.2.1, B.v k w.1 w.2.1 w.2.2) := by
              rw [v1, rowsT, List.map_map, List.zip_map']; rfl
            refine ⟨fun w q => by rw [e1] at q; obtain ⟨w', q', rfl⟩ := List.mem_map.1 q; have := lw w' q'; show w'.2.1 < 160; omega, ?_⟩
            simp only [Lin.ev]
            rw [fit_bit t m hb y (by simp [v1, rowsT]) (fun g q => ?_) q, e1, List.map_map,
              List.map_congr_left (f := bShare _ ∘ fun w : Nat × Nat × Sig.NP Int => (w.2.1, B.v k w.1 w.2.1 w.2.2)) (g := fun w => B.bit k w.1 w.2.1 w.2.2) fun w q =>
                hid_b' k B x.2.2.live x.2.2.ins _ ⟨by have := lw w q; omega, (lw w q).2.2⟩ (rg _ _)]
            · have := bits_of bt (List.mem_range.1 hj) (v2 ▸ q)
              rw [← v2, rowsT, List.map_map] at this
              rw [← this]; rfl
            · obtain ⟨w, w1, w2⟩ := op g q
              refine ⟨by simpa [v1, rowsT] using (List.getElem?_eq_some_iff.1 w1).1, ?_⟩
              rw [vg w1]
              simp only [HBat.bit, Sig.iv] at w2
              split at w2
              · next a =>
                exact cell_some (rg _ _) a.2
              · exact absurd w2 (by decide)
          · exact ⟨fun _ q => (nomatch q), by simp only [Lin.ev, List.map_nil]⟩
        · obtain ⟨g, q, rfl⟩ := List.mem_map.1 o
          have q : js = some g := by simpa using q
          obtain ⟨w, w1, -⟩ := op g q
          have w3 := w1
          simp only [Views.rows, withKits, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at w3
          obtain ⟨c, w4, w5⟩ := w3
          have e1 : (nonces p.I).getD (g / 2) 0 = w.1 := by rw [← w5]; simp
          have e2 : cs.getD g 0 = w.2.2 := by rw [← w5, List.getD_eq_getElem?_getD, w4]; rfl
          have l := (lw w (List.mem_of_getElem? w1)).1
          refine ⟨trivial, ?_⟩
          simp only [Lin.ev]
          rw [e1, e2, hid_z' k B _ _ (by omega)]
          refine vec_ext rfl (tab_congr fun n hn => ?_)
          have a := fit_z E (PB.wsOf E k B) t (chalIx_mem m hb y w1) l (if_pos q) hn
          have z0 := cf_lc (Sig.Assemble.toq w.2.2 * polyQ (fun _ => 0) 0 (n / 256)) (Sig.Assemble.toq w.2.2 * polyQ (fun _ => 0) 0 (n / 256)) 1 (n % 256)
          have z1 := congrFun (polyQ_lc (fun _ => 0) (fun _ => 0) 1 0) (n / 256)
          rw [show (fun _ : Nat => (0 : Fq) + 0 * 1) = fun _ => 0 from funext fun _ => by grind] at z1
          rw [show ∀ c y : Sig.Assemble.Rq, c * y + Sig.NP.C 1 * (c * y) = c * (y + Sig.NP.C 1 * y) from fun _ _ => by grind, ← z1] at z0
          rw [a, v3, zOpen, ← v2, q]
          simp only [tab_getD, if_pos hn, zAt, rowsT, List.getElem?_map, w1, Option.map_some, Option.getD_some, Sec.zero]
          grind

end E2E.AW
