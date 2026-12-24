import MoulinProg.CKC
/-! Tests, plans and coins of the check of a key generation or a plain batch. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
set_option maxRecDepth 4000
section
variable {R : Par} (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (h9 : 9 ≤ R.k) {i : Place} {r rc : Nat}
include hk hp h9
theorem planK0 (h : r = R.k) : ∀ j ∈ R.D, (runPlan R i r rc).ent j = (12, 32) := fun j hj => by
  have e : R.lst r = some ⟨none, R.D, [], fun _ => (12, 32)⟩ := by unfold Par.lst; rw [if_neg hp, if_neg (by omega), if_neg hk, if_pos h]
  simp only [runPlan, e, on, if_pos hj]
theorem planK2 (h : r = R.k + 2 ∨ r = R.k + 4) : ∀ j ∈ R.D, (runPlan R i r rc).ent j = (12, 0) := fun j hj => by
  have e : R.lst r = some ⟨none, R.D, [], fun _ => (12, 0)⟩ := by unfold Par.lst; rw [if_neg hp, if_neg (by omega), if_neg hk, if_neg (by omega), if_pos h]
  simp only [runPlan, e, on, if_pos hj]
theorem planK5 (h : r = R.k + 5) : ∀ j ∈ R.S, (runPlan R i r rc).ent j = (if j ∈ R.D then 60 else 12, 32) := fun j hj => by
  have e : R.lst r = some ⟨some .gate, R.S, R.S, fun i => (if i ∈ R.D then 60 else 12, 32)⟩ := by
    unfold Par.lst; rw [if_neg hp, if_neg (by omega), if_neg hk, if_neg (by omega), if_neg (by omega), if_pos h]
  simp only [runPlan, e, on, if_pos hj]
theorem sumAt {w inp ix} (L : Located (runPlan R i r rc) w inp ix) (h : R.k ≤ r) : Has inp (rd ix 0) (encP w.1.x.com.sum.p) ∧
    (r = R.k + 1 → w.1.x.com.sum.p.length = 12 * (1944 - 2)) ∧ (r = R.k + 3 → w.1.x.com.sum.p.length = 24 * R.M2) := by
  have a := L.sum.1
  have b : w.1.x.com.sum.p.length = (R.sumLen r).1 := L.fits.1.1
  rw [if_neg (by simp only [runPlan, decide_eq_true_eq]; omega)] at a
  unfold Par.sumLen at b
  rw [if_neg hk, if_neg hp, if_neg (by omega)] at b
  exact ⟨a, fun e => by rwa [if_pos e] at b, fun e => by rwa [if_neg (by omega), if_pos e] at b⟩
omit hk hp in
theorem testK {cs : List Common} {c : Common} (h : R.k ≤ cs.length) : R.testKB cs c ↔
    let eP := fun i => (c.ents i).p; let eQ := fun i => (c.ents i).q
    (cs.length = R.k → FitAll ptP R.f R.D eP 0 12 ∧ FitAll ptQ R.f R.D eQ 0 32) ∧ (cs.length = R.k + 2 → FitAll ptP R.f R.D eP 0 12) ∧
    (cs.length = R.k + 4 → FitAll ptP R.f R.D eP 0 12 ∧ ∀ j, 1 ≤ j → j ≤ R.M2 → eltAt XP (valAt ptP R.D eP) 0 ≠ natE j) ∧
    (cs.length = R.k + 5 → FitAll ptP R.f R.S eP 0 12 ∧ FitAll ptQ R.f R.S eQ 0 32 ∧ FitAll ptP R.f R.D eP 12 60 ∧
      eltAt XP (valAt ptP R.D eP) 12 * eltAt XP (valAt ptP R.D eP) 24 = eltAt XP (valAt ptP R.D eP) 36) :=
  ⟨fun t => t.2.2.2, fun t => ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega, t⟩⟩
end
theorem coinE {p : Nat} [FermatPrime p] {E : Type} [Lean.Grind.Field E] {X : Ext (Zp p) E} {a : Vec} {g : Nat → Zp p} (h : IsV a X.dim g) :
    IsE X a (eltAt X g 0) := IsE.of_isV (h.congr fun _ _ => by rw [Nat.zero_add])
theorem Wd.elt {p : Nat} [FermatPrime p] {E : Type} [Lean.Grind.Field E] {X : Ext (Zp p) E} {a b : Vec} {e : E} {s o n : Nat} (h : IsE X a e) (hn : n = X.dim)
    (k : Wd s b o n fun t => (nat (rd a t) : Zp p)) : Wd s b o n (X.coord e) := k.congr fun t ht => by rw [IsV.get h (hn ▸ ht), nat_val]
theorem c_hascut {a : Vec} {o n : Nat} {l : List FP} (h : Has a o (encP l)) (e : l.length = 12 * n) :
    o + 54 * n ≤ a.size ∧ (slice a o (54 * n)).toList <+: encP (l.drop (12 * 0)) := by
  have z : (encP l).length = 54 * n := by rw [← encZ_P, length_encZ, lenZ_P, e]; unfold lenP; omega
  refine ⟨z ▸ h.1, ?_⟩
  rw [← z, h.slice]; exact List.prefix_refl _
theorem leaves {oc pc px sx px' sx'} (P : px'.size = px.size ∧ Bnd px' 256 ∧ ∀ n, n < pc ∨ pc + chkPub ≤ n → rd px' n = rd px n) (B : But (Out oc) sx sx') :
    Leaves oc pc px sx px' sx' := ⟨P.1, B.size, P.2.1, B.bnd, P.2.2, fun n _ _ => B.same n (by unfold Out; omega)⟩
theorem more {R : Par} (v : View) (i : Place) {tr : List Reply} (x : Reply) (h : R.k ≤ tr.length) (h9 : 9 ≤ R.k) :
    let cs := tr.map (·.com); let cs' := (tr ++ [x]).map (·.com)
    cs.length = tr.length ∧ cs'.length = tr.length + 1 ∧ (tr ++ [x]).length = tr.length + 1 ∧ R.shP v i (tr ++ [x]) = R.shP v i tr ∧
    R.shQ v i (tr ++ [x]) = R.shQ v i tr ∧ cs'.take R.k = cs.take R.k ∧ cs'.getD tr.length .nil = x.com ∧
    (∀ r, r < tr.length → R.coinAt cs' r = R.coinAt cs r) ∧ (R.k < tr.length → R.coinQ cs' = R.coinQ cs) ∧
    (R.k + 1 < tr.length → R.s2 cs' = R.s2 cs) ∧ (R.k + 3 < tr.length → R.s4 cs' = R.s4 cs) ∧
    ∀ r, r < tr.length → cs'.getD r .nil = cs.getD r .nil := by
  intro cs cs'
  have e : cs' = cs ++ [x.com] := List.map_append
  have l : cs.length = tr.length := List.length_map _
  have g : ∀ r, r < tr.length → cs'.getD r .nil = cs.getD r .nil := fun r hr => by
    rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  have hd : (tr ++ [x]).headD .nil = tr.headD .nil := by
    cases tr with
    | nil => simp at h; omega
    | cons => rfl
  refine ⟨l, by rw [e, List.length_append, l]; rfl, List.length_append, funext fun w => ?_, funext fun w => ?_,
    by rw [e, List.take_append_of_le_length (by omega)], by rw [e, ← l]; simp, fun r hr => by unfold Par.coinAt; rw [g r hr],
    fun hr => by unfold Par.coinQ; rw [g _ hr], fun hr => funext fun _ => by unfold Par.s2; rw [g _ hr], fun hr => funext fun _ => by unfold Par.s4; rw [g _ hr], g⟩
  · cases w <;> simp only [Par.shP, hd]
  · cases w <;> simp only [Par.shQ, hd]
end Threshold.JPf
