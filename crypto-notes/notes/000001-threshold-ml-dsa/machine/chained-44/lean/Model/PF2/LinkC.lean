import Model.PF2.LinkB
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] phNo encRespProg

section
variable (O : Bytes → Y) (E : Env) (k : FKey) (n : Nat)
noncomputable def after (G : A2 × S3 × Kap → Rat) (r : A2 × StL) : Rat :=
  (pool n).keys.E fun κ => G (r.1, toS3 O E k r.2, fill r.2.bats r.2.phs κ)
noncomputable def rhsK (s : StL) (q : Q2) (G : A2 × S3 × Kap → Rat) : Rat :=
  (pool n).keys.E fun κ => ((fun3 E k n (toS3 O E k s) q).run (stR n O) (fill s.bats s.phs κ)).E fun r => G (r.1.1, r.1.2, r.2)
def Step1 (q : Q2) : Prop := ∀ s, InvK n s → ∀ G : A2 × S3 × Kap → Rat, (∀ r, 0 ≤ G r) →
  (under O (funL E k n s q)).E (after O E k n G) ≤ rhsK O E k n s q G
end
variable {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat}
theorem fail_le {s : StL} {q : Q2} {G : A2 × S3 × Kap → Rat} (hG : ∀ r, 0 ≤ G r) :
    (under O (Prog.fail : Prog Bytes Y (A2 × StL))).E (after O E k n G) ≤ rhsK O E k n s q G := by
  rw [under_fail]; exact E_nonneg _ fun _ => E_nonneg _ fun _ => hG _

theorem stepK_hash (x : Bytes) : Step1 O E k n (.hash x) := fun s _ G _ => by
  simp only [funL, rhsK, fun3, under_map, E_run_map, run_liftP, askH, under_ask, under_ret]
  exact Rat.le_refl
theorem stepK_kg (q : KQ) : Step1 O E k n (.kg q) := fun s _ G _ => by
  simp only [funL, rhsK, fun3, under_coin, under_ret, run, E_bind, E_pure, after]
  exact le_of_eq' (E_comm _ _ _)
theorem stepK_sample (f K : Nat) (H : List Id) (xk : Nat → FP) : Step1 O E k n (.sample f K H xk) := fun s hI G hG => by
  simp only [funL]; split
  · exact fail_le hG
  · next c =>
    simp only [rhsK, fun3]
    simp only [show ¬ ¬ SampleOk n f K (toS3 O E k s).2.1 H ((toS3 O E k s).1.bats.map (·.K)) from c, if_false, under_coin, under_ret, run, E_bind, E_pure, after]
    refine le_of_eq' ((E_comm _ _ _).trans (E_congr _ fun κ => E_congr _ fun d => ?_))
    have a : ∀ B, s.phs.map (toP3 O E k (s.bats ++ [B])) = s.phs.map (toP3 O E k s.bats) := fun B =>
      List.map_congr_left fun φ hφ => by unfold toP3; rw [batAt_append (hI.ph φ hφ).b]
    have b : ∀ B, fill (s.bats ++ [B]) s.phs κ = fill s.bats s.phs κ := fun B => by
      funext x; unfold fill
      cases h : s.phs.find? fun z => decide (kf z = (x.1, x.2.1)) with
      | none => rfl
      | some φ =>
        have p := List.find?_some h
        simp only [decide_eq_true_eq] at p
        have e : φ.b = x.1 := congrArg Prod.fst p
        rw [batAt_append (e ▸ (hI.ph φ (List.mem_of_find?_eq_some h)).b)]
    simp only [toS3, a, b]
theorem stepK_test (b : Nat) (I : List Nat) : Step1 O E k n (.test b I) := fun s hI G hG => by
  simp only [funL]; split
  · next B' φ u h =>
    obtain ⟨B, hb, rfl, rfl, rfl, hu, h3⟩ := at_some (O := O) (E := E) (k := k) h
    split
    · exact fail_le hG
    · next c =>
      obtain ⟨ys, hy⟩ := Option.ne_none_iff_exists'.1 c
      have r := congrArg (List.map (·.1)) (rows_eq (E := E) (k := k) φ B B rfl rfl fun _ _ => over_z ..)
      rw [List.map_map] at r
      have e : (toP3 O E k s.bats φ).rows = some ((rows3 E k B φ).getD []) := by
        show rows3 E k (batAt _ _) φ = _
        rw [batAt_eq hb]; unfold rows3; rw [hy]; rfl
      simp only [rhsK, fun3, h3, e, under_ret, run, E_pure, after, ← r]
      exact Rat.le_refl
  · exact fail_le hG

theorem gated {s : StL} (hI : InvK n s) {φ : LPh} (hφ : φ ∈ s.phs) {B : HBat} (hb : s.bats[φ.b]? = some B) {x} (hg : φ.g = some x)
    {i : Id} (hi : i ∈ B.H) {j : Nat} (hj : j < 6) (κ : Kap) :
    fill s.bats s.phs κ (φ.b, phNo φ.I, some (i, j)) = (φ.over B).keyAt x.1 (phNo φ.I) i j ∧
    ∃ y, (toP3 O E k s.bats φ).g = some y ∧ y.g = x.1 ∧ (y.js = some j → y.at i =
      ((φ.over B).keyAt x.1 (phNo φ.I) i j, (tab 49 (encRespPt ((φ.over B).keyAt x.1 (phNo φ.I) i j))).map O)) := by
  have hp := (hI.ph φ hφ).sh.2.2.2.2.1
  rw [key_over hg hp B i hj]
  refine ⟨?_, ?_⟩
  · rw [fill_at hI hφ, batAt_eq hb]; unfold pickAt; rw [hg]; simp only [hi, hj, and_self, if_true]; rfl
  · refine ⟨_, by unfold toP3; rw [hg]; rfl, rfl, fun e => ?_⟩
    dsimp only at e ⊢
    rw [e, batAt_eq hb, at_ks _ _ _ _ hi]; simp only [hi, hj, and_self, if_true]
theorem stepK_encResp (b : Nat) (I : List Nat) (i : Id) (j : Nat) : Step1 O E k n (.encResp b I i j) := fun s hI G hG => by
  simp only [funL]; split
  · next B' φ u h =>
    obtain ⟨B, hb, rfl, rfl, rfl, hu, h3⟩ := at_some (O := O) (E := E) (k := k) h
    have hφ := List.mem_of_getElem? hu
    split
    · next x row hg hr =>
      split
      · exact fail_le hG
      · next hi =>
        have hi : i ∈ B.H := Classical.not_not.1 hi
        have r := rows_eq (E := E) (k := k) φ B B rfl rfl fun _ _ => over_z ..
        have r2 := congrArg (·[j]?) r
        simp only [List.getElem?_map, hr, Option.map_some] at r2
        have hj : j < 6 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 r2.symm).1 (rows_len (hI.ph φ hφ) B)
        have e : (toP3 O E k s.bats φ).rows = rows3 E k B φ := by show rows3 E k (batAt _ _) φ = _; rw [batAt_eq hb]
        rw [under_map, under_encResp]
        refine le_of_eq' (E_congr _ fun κ => ?_)
        obtain ⟨a, y, y1, y2, y3⟩ := gated (O := O) (E := E) (k := k) hI hφ hb hg hi hj κ
        simp only [fun3, h3, y1, e, ← r2, hi, not_true_eq_false, if_false]
        split
        · next c => rw [y3 c, y2]; simp only [run, E_pure]; rfl
        · rw [run_encResp (mem_some (lt_n hI (hI.ph φ hφ).b) (hI.ph φ hφ).sh.2.2.2.2.1 i hj), a, y2]
          simp only [run, E_pure]; rfl
    · exact fail_le hG
  · exact fail_le hG
theorem stepK_key (b : Nat) (I : List Nat) (i : Id) (j : Nat) (x : List FP) : Step1 O E k n (.key b I i j x) := fun s hI G hG => by
  simp only [funL]; split
  · next B' φ u h =>
    obtain ⟨B, hb, rfl, rfl, rfl, hu, h3⟩ := at_some (O := O) (E := E) (k := k) h
    have hφ := List.mem_of_getElem? hu
    split
    · next w hg =>
      by_cases c : i ∈ B.H ∧ j < φ.hph.rows.length
      · have r := congrArg List.length (rows_eq (E := E) (k := k) φ B B rfl rfl fun _ _ => over_z ..)
        rw [List.length_map] at r
        have hj : j < 6 := Nat.lt_of_lt_of_le (r ▸ c.2) (rows_len (hI.ph φ hφ) B)
        have e : (toP3 O E k s.bats φ).rows = rows3 E k B φ := by show rows3 E k (batAt _ _) φ = _; rw [batAt_eq hb]
        rw [if_neg (show ¬ ¬ (i ∈ (φ.over B).H ∧ _) from fun z => z c)]
        have L : (under O (if x = (φ.over B).keyAt w.1 (phNo φ.I) i j then
            Prog.ret (A2.bit true, { s with ret := (back φ.I j).map (φ.b, ·) ++ s.ret }) else .ret (.bit false, s))).E (after O E k n G) =
            (pool n).keys.E fun κ => G (.bit (decide (x = (φ.over B).keyAt w.1 (phNo φ.I) i j)),
              (if decide (x = (φ.over B).keyAt w.1 (phNo φ.I) i j) = true then
                { (toS3 O E k s).1 with ret := (back φ.I j).map (φ.b, ·) ++ (toS3 O E k s).1.ret } else (toS3 O E k s).1,
               (toS3 O E k s).2), fill s.bats s.phs κ) := by
          split
          · next z => rw [under_ret, decide_eq_true z]; rfl
          · next z => rw [under_ret, decide_eq_false z]; rfl
        rw [L]
        refine le_of_eq' (E_congr _ fun κ => ?_)
        obtain ⟨a, y, y1, y2, y3⟩ := gated (O := O) (E := E) (k := k) hI hφ hb hg c.1 hj κ
        simp only [fun3, h3, y1, e, ← r, c, and_self, not_true_eq_false, if_false]
        by_cases z : y.js = some j
        · rw [if_pos z, y3 z]; simp only [run, E_pure]
        · rw [if_neg z, run_test (mem_some (lt_n hI (hI.ph φ hφ).b) (hI.ph φ hφ).sh.2.2.2.2.1 i hj), a]
          simp only [run, E_pure]
      · rw [if_pos (show ¬ (i ∈ (φ.over B).H ∧ _) from c)]; exact fail_le hG
    · exact fail_le hG
  · exact fail_le hG

attribute [local irreducible] pickPts wShift selO in
theorem stepK_psi (b : Nat) (I : List Nat) (M : Bytes) (kn : Nat → Nat → Fq) (ts : List Nat) : Step1 O E k n (.psi b I M kn ts) :=
    fun s hI G hG => by
  simp only [funL]; split
  rotate_left
  · exact fail_le hG
  · next B sh hb he =>
    split
    · exact fail_le hG
    · next c =>
      have c' := Classical.not_not.1 c
      have hi := mem_none (lt_n hI (List.getElem?_eq_some_iff.1 hb).1) c'.1.2.2.2.2.1
      have nk := new_key hI c'
      have c3 : ¬ ¬ PsiOk B.K b I ts ((toS3 O E k s).1.phs.map fun φ => (φ.b, φ.I, φ.ts)) (toS3 O E k s).1.ret := by
        show ¬ ¬ PsiOk _ _ _ _ ((s.phs.map _).map _) _
        rw [List.map_map]; exact c
      have hb3 : (toS3 O E k s).1.bats[b]? = some B := hb
      have he3 : (toS3 O E k s).2.1.e = some sh := he
      have old : s.phs.find? (fun z => decide (kf z = (b, phNo I))) = none :=
        List.find?_eq_none.2 fun φ hφ => by simpa using nk φ hφ
      unfold rhsK Pool.keys
      rw [resample (d := (pool n).law) key_massK _ hi]
      simp only [fun3, hb3, he3, c3, if_false, run_open hi, run, E_bind, E_run_map, run_liftP, under_coin, under_bind, under_map,
        under_picks, under_pickSeed, muProg, askH, under_ask, under_ret]
      show _ ≤ key10.E _
      rw [key10, E_map]
      refine le_of_eq' (E_congr _ fun x => ?_)
      unfold after Pool.keys
      refine (E_comm _ _ _).trans (E_congr _ fun κ => E_congr _ fun er => ?_)
      have f0 : fill s.bats s.phs (setAt κ (b, phNo I, none) (tab 10 fun e => (x e : FP))) (b, phNo I, none) = tab 10 fun e => (x e : FP) := by
        unfold fill; rw [old]; exact setAt_self ..
      have f1 : ∀ o, fill s.bats (s.phs ++ [{ b := b, I := I, ts := ts, ψ := x, er := er, o := o }]) κ =
          fill s.bats s.phs (setAt κ (b, phNo I, none) (tab 10 fun e => (x e : FP))) := fun o => by
        funext y; unfold fill; rw [List.find?_append]
        by_cases e : (y.1, y.2.1) = (b, phNo I)
        · rw [e, old]
          obtain ⟨y1, y2, y3⟩ := y
          cases e
          simp only [Option.none_or, List.find?_cons, kf, decide_true, Option.bind_some, Option.bind_none, Option.getD_none]
          cases y3 with
          | none => rw [setAt_self]; rfl
          | some z => rw [setAt_ne _ _ (by simp)]; rfl
        · have e' : y ≠ (b, phNo I, none) := fun z => e (by rw [z])
          rw [setAt_ne _ _ e', List.find?_cons_of_neg (by simpa [kf] using fun z w => e (by rw [z, w])), List.find?_nil, Option.or_none]
      have hl : ((nonces I).map fun a m => B.w E k a m + kn a m).length ≤ 3 := by rw [List.length_map]; exact nonces_le3 c'.1
      have pts : ((pool n).pts (b, phNo I, none) (tab 10 fun e => (x e : FP))).map O =
          tab 3 fun j => O (gPt (tab 10 fun e => (x e : FP)) j) := by
        show (tab 3 _).map O = _
        unfold tab; rw [List.map_map]; rfl
      rw [f0, f1, pts, zip_tab _ hl _ fun w d => selO O E (E.xa k.rho) (O (bytesOf (O (k.key E sh).pk) ++ M)) w d]
      simp only [toS3, List.map_append, List.map_cons, List.map_nil, toP3, batAt_eq hb, rows3, Option.map_none, Option.map_map]
      rfl

end E2E.PF2
