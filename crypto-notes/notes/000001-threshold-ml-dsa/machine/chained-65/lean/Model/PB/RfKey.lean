import Model.PB.RfGate
set_option linter.unusedSectionVars false
namespace E2E.PB.Rf
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} {s : SSt} {ps : FS} {τ : Tb}
attribute [local irreducible] pickPts FKey.key FKey.kr Env.chal muProg pickSeed hidK hidB hk d2Of tab look
  bytesOf FKey.rho liveOf HBat.w HBat.v HBat.bit HBat.z Par.kits wsOf St2.at bShare nuOf zShare G2.tout G2.tkey G2.hid padAt keyAmong ell lag xb
  encRespProg termsOf

theorem mod_hi (p : Nat) {z : Nat} (h : z < 60) : ¬ (8192 * p + 7680 + z) % 8192 < 7680 := by omega
section
variable (hI : Inv E cap k j (h, g)) (L0 : LinkB E cap k j (h, g) (s, ps) τ) {n : Nat} {R : Par} {x : Fix} (hB : IsBat g n R x) {i : Id}
include hI L0 hB
/-- After the call chalIx of i, the functionality holds the key and the responses of i. -/
theorem after {I lam pos m L v} (f : h.Formed n i (.gate I lam pos m L) v) : i ∈ R.hon R.S ∧
    ∃ φ u g0, ps.at (g.s.blk n) I = some (g.bat R n, φ, u) ∧ φ.g = some g0 ∧ φ.rows.length = 2 * (nonces I).length ∧
      (∀ l, l < 2 * (nonces I).length → keyOf (g.tout k n i) (phNo I) l = (g.bat R n).keyAt g0 (phNo I) i l) ∧
      ∀ l y, φ.rows[l]? = some y → zShare (g.tout k n i) (g.tkey k n i) ((nonces I).getD (l / 2) 0) y.2.2 =
        tab 1280 fun m => (g0.zv i l).getD m 0 + (g.bat R n).z k y.1 y.2.2 m * g0.elq i := by
  obtain ⟨-, -, -, hi, hp, φ, u, o, rfl, b2, b3, b4, b5, b6, b7, b8, -, -, sh, hP, hn⟩ := gated hI L0 hB (.inr ⟨v, f⟩)
  have gz := L0.gate n R x hB i _ _ _ _ _ _ f
  obtain ⟨g0, c⟩ : ∃ g0, φ.g = some g0 := by
    have := b5.2.2.2.1
    cases c : φ.g with
    | none => rw [c] at this; simp only [this] at gz; cases gz
    | some g0 => exact ⟨g0, rfl⟩
  obtain ⟨-, -, -, -, -, gx, gv, gq⟩ := (b5.2.2.2.2 g0 c).2.2.2 i hi
  obtain ⟨-, v2, v3, v4⟩ := (truth_vis hI hB hp).2 i hi
  have p32 : phNo φ.I < 32 := sh.2.2.2.2.1
  have := nonces_len sh
  refine ⟨hi, φ, u, g0, b4, c, by rw [b7, rows_len, b8], fun l hl => tab_congr fun e he => ?_, fun l y hy => ?_⟩
  · have p2 := v4 (8192 * phNo φ.I + 7680 + (10 * l + e)) (by omega)
    rw [if_neg (mod_hi _ (by omega))] at p2
    rw [show pv + 8192 * phNo φ.I + 7680 + 10 * l + e = pv + (8192 * phNo φ.I + 7680 + (10 * l + e)) by omega, p2, gx]
    simp only [gateIn, HBat.xi, show (g.bat R n).H = R.hon R.S from rfl, Nat.add_assoc]
  · have m := List.mem_of_getElem? hy
    have ok := rows_ok (bat_ok hI hB) hB.2.1 sh hP hn b8 y (b7 ▸ m)
    have ea : (nonces φ.I).getD (l / 2) 0 = y.1 := (rows_get (b7 ▸ hy)).2.1.symm
    have ec : (φ.rows.map fun y => y.2.2).getD l 0 = y.2.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hy]; rfl
    rw [zShare_lc _ _ _ _ _ _ _ v2 v3, gv, gq]
    simp only [gateIn, ec, ea]
    rw [hid_bat hB, hid_z k (g.bat R n) _ _ ok.1]
    exact tab_congr fun m hm => by rw [Alg.tab_getD 1280 ((g.bat R n).z k y.1 y.2.2), if_pos hm]

theorem ent_key {I l y} (hl : Legal E h cap (.form n i (.key I l y))) (v0 : Vec) :
    Sure ((entry E s R x.cs n i v0 (.key I l y)).via (fun2 E k cap.blk) ps) τ (PostE E cap k j h g n i (.key I l y)) := by
  obtain ⟨-, -, -, R', cs, -, -, -, hlt, lam, pos, m, L, v, f⟩ := hl
  obtain ⟨hi, φ, u, g0, b4, c, b8, hk, -⟩ := after hI L0 hB f
  have hb : s.blk n = g.s.blk n := by rw [L0.core]; rfl
  have ev : g.entry E k n i (.key I l y) = if y = (g.bat R n).keyAt g0 (phNo I) i l then ⟨[1], []⟩ else .nil := by
    rw [entry_non rfl, ← hk l hlt]; rfl
  have test : i ∈ (g.bat R n).H ∧ l < φ.rows.length := ⟨hi, b8 ▸ hlt⟩
  have L1 := LB.of_link hI L0 (.form n i (.key I l y), .vec (g.entry E k n i (.key I l y)))
  simp only [entry, via, hb, fun2, b4, c, test, and_self, not_true_eq_false, if_false]
  by_cases q : y = (g.bat R n).keyAt g0 (phNo I) i l
  · rw [if_pos q] at ev ⊢
    refine Sure.ret ⟨congrArg VA.vec ev.symm, LB.to_link (ps := { ps with ret := (back I l).map (g.s.blk n, ·) ++ ps.ret })
      { L1 with ret := fun n' R' x' a i' I' l' y' f' c m => List.mem_append_right _ (L1.ret n' R' x' a i' I' l' y' f' c m) }
      fun _ _ c m => List.mem_append_left _ (List.mem_map_of_mem m)⟩
  · rw [if_neg q] at ev ⊢
    exact Sure.ret ⟨congrArg VA.vec ev.symm, L1.to_link fun _ z => by rw [ev] at z; cases z⟩

theorem encResp_eq {I l c} (hl : Legal E h cap (.encResp n i I l c)) :
    fun2 E k cap.blk ps (.encResp (g.s.blk n) I i l) = (encRespOf (g.tout k n i) (g.tkey k n i) I l c).map fun b => (.bytes b, ps) := by
  obtain ⟨-, -, -, ⟨lam, pos, m, L, v, f⟩, st, L', v', a, t, f', e⟩ := hl
  obtain ⟨hi, φ, u, g0, b4, hg, b8, hk, hz⟩ := after hI L0 hB f
  obtain ⟨-, φ', u', _, _, _, _, d4, _, _, _, _, hL, _⟩ := picks hI L0 hB (.inr ⟨v', f'⟩)
  cases Option.some.inj (b4.symm.trans d4)
  have hy := hL ▸ e
  have hH : ¬ i ∉ (g.bat R n).H := fun z => z hi
  simp only [fun2, b4, hg, hy, hH, if_false]
  rw [encRespOf, hk l (b8 ▸ (List.getElem?_eq_some_iff.1 hy).1), hz l _ hy]
end

end E2E.PB.Rf
