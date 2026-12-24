import MoulinProg.KEngB
/-! The step of a key generation. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
variable {R : Par} {i : Place} {o : Ops} {v : View} {key : E2E.Vec} {k : Key} {hd px a ks d inp ix res rho : Vec} {tr : List Reply}
  {rc t r : Nat} {c : Common} {ok : Place → Bool}

/-- What a step of an engine with the state St gives. -/
def NextOut (St : List Reply → Vec → Vec → Prop) (o : Ops) (R : Par) (i : Place) (v : View) (key : E2E.Vec) (k : Key) (tr : List Reply) (x : Reply)
    (hd ks : Vec) (x0 r : Nat) (px a res : Vec) : Prop :=
  let tr' := tr ++ [x]; let m := R.send v key i tr'
  HdrK R i hd px a ∧ r ≤ 2 ∧ (r = 0 ↔ ¬ R.Form i tr.length x) ∧ (r = 2 ↔ R.Form i tr.length x ∧ R.test (tr.map (·.com)) x.com) ∧
    (r = 2 → St tr' px a ∧ if tr'.length = R.stop i ∧ R.keeps i then OutAt R (R.out v i tr') a ∧ Kept o R k (tr'.map (·.com)) px
      else Wrote { m with seeds := [] } (if m.seeds = [] then [] else (audOf R (tr'.map (·.com))).map (seedAt ks)) x0 (mxK R) hd a res ∧
        rd res 1 < 2 ^ 25 - 2 ^ 19)
theorem IsD.get (h : IsD R d) : d.size = 18 ∧ rd d 0 = oA R ∧ rd d 1 = oB R ∧ rd d 2 = oQ0 R ∧ rd d 3 = oQ1 R ∧ rd d 17 = oE R ∧
    (offK R).In R (slice d 0 11) :=
  ⟨size_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, by
    unfold OffK.In; rw [toList_slice_zero, h]; rfl⟩
theorem chk_le : chkMsg R.M2 ≤ mxK R ∧ chkMsg R.M2 < 2 ^ 19 := by
  have m : 200000 ≤ mxK R := Nat.le_max_left ..
  have l : R.M2 = 338 := rfl
  rw [l]; unfold chkMsg; omega
theorem out_vw (kb : KB R) (hk : R.Ok) : R.out v i tr = R.out (kvw v.s) i tr := by
  unfold Par.out
  rw [← shP_vw, ← shQ_vw, kb.key hk]

section
variable {x : Reply} {s : Nat} (kb : KB R) (M : Mid o R i v key k tr x hd ks s r px a res) (hr : tr.length < R.k)
include kb M hr
/-- The message before the check, or a failed test. -/
theorem Mid.early {x0 : Nat} {res' : Vec} (hs : s = word hd 288 + x0) (h : tr.length + 1 < R.k ∨ r ≠ 2) (h1 : res'.size = 4)
    (h2 : rd res' 1 = rd res 1 - s) (h3 : rd res' 2 = 0) (h4 : rd res' 3 = 0) :
    NextOut (StK o R i v.s k) o R i v key k tr x hd ks x0 r px a res' := by
  have l : (tr ++ [x]).length = tr.length + 1 := by simp
  refine ⟨M.hdr, M.res1.2.2.2, M.no, M.yes, fun t => ?_⟩
  have h : tr.length + 1 < R.k := h.elim id fun n => absurd t n
  obtain ⟨b1, b2, b3, b4⟩ := M.text t (by omega)
  rw [if_neg fun e => by have := kb.estop (i := i); omega]
  subst hs
  exact ⟨⟨kb, fun _ _ => M.sh t, fun _ _ => M.inv t, fun e => by omega, fun e => by omega⟩,
    wrote_of M.zero b2 b1 h1 h2 h3 h4 b3, by omega⟩
theorem Mid.logK (t : r = 2) (h : tr.length + 1 = R.k) : LogK R i (offK R) (R.shP v i (tr ++ [x])) (R.shQ v i (tr ++ [x]))
    (R.log (((tr ++ [x]).map (·.com)).take R.k)) hd px a := by
  have l : (tr ++ [x]).length = R.k := by simpa using h
  rw [List.take_of_length_le (by simpa using Nat.le_of_eq h), shP_vw, shQ_vw]
  exact logK_of (mx := 0) kb M.hdr (M.sh t) fun m => (l ▸ M.inv t _ (List.prefix_refl _)).logs kb M.hdr.ok m
/-- The list of the first coins. -/
theorem Mid.coins {x0 : Nat} {a' res' : Vec} (t : r = 2) (h : tr.length + 1 = R.k) (B : But (fun n => n < 8192 ∨ word hd 288 ≤ n) a a')
    (W : Wrote (R.sendKB v i (tr ++ [x])) [] x0 (chkMsg R.M2) hd a' res') :
    NextOut (StK o R i v.s k) o R i v key k tr x hd ks x0 r px a' res' := by
  have l : (tr ++ [x]).length = R.k := by simpa using h
  have w := M.hdr.words; have ck := chk_le (R := R)
  have A : Agr a a' 8192 (oE R) := ⟨B.size, fun n n1 n2 => B.same n (by omega)⟩
  refine ⟨M.hdr.kkeep rfl M.hdr.bpx B.size B.bnd (Nat.le_refl _), M.res1.2.2.2, M.no, M.yes, fun _ => ?_⟩
  rw [if_neg fun e => by have := kb.estop (i := i); omega, kb.esend]
  refine ⟨StK.keep M.hdr.ok ⟨kb, fun _ _ => M.sh t, fun _ e => by omega, fun _ _ => ⟨fun m => ?_, CkK.start (by simpa using h)⟩, fun _ z => ?_⟩ .refl A,
    (W.mono ck.1).plain (seeds_late (by omega) (by omega)), ?_⟩
  · rw [List.take_of_length_le (by simpa using Nat.le_of_eq h)]
    exact (l ▸ M.inv t _ (List.prefix_refl _)).logs kb M.hdr.ok m
  · refine InvK.last kb M.hdr.ok (by omega) z (l ▸ M.inv t _ ?_)
    rw [List.map_append (l₂ := z)]
    exact List.prefix_append ..
  · have := W.short; have := W.res.2.1; omega
end
/-- A step of the check. -/
theorem StK.check {x : Reply} {x0 : Nat} {px' a' a'' res' : Vec} (hh : HdrK R i hd px a) (S : StK o R i v.s k tr px a) (h1 : R.k ≤ tr.length)
    (h2 : tr.length ≤ R.k + 5) (F : R.Form i tr.length x) (B : Leaves (offK R).oc (offK R).pc px a px' a') (hv : r = 1 ∨ r = 2)
    (T : r = 2 ↔ R.testKB (tr.map (·.com)) x.com) (C : r = 2 → CkK R i (offK R) (R.shP v i tr) ((tr ++ [x]).map (·.com)) px' a' ∧
      Wrote (R.sendKB v i (tr ++ [x])) [] x0 (chkMsg R.M2) hd a' res')
    (Z : a'' = a' ∨ (tr.length = R.k + 5 ∧ a'' = splice a' (oA R) (Lang.zeros (oE R - oA R)))) :
    NextOut (StK o R i v.s k) o R i v key k tr x hd ks x0 r px' a'' res' := by
  have kb := S.kb
  have l : (tr ++ [x]).length = tr.length + 1 := by simp
  have w := hh.words; have ck := chk_le (R := R); have c := lay R
  have k1 : 1 ≤ R.k := by have := kb.ek_eq hh.ok; omega
  have A : Agr a a' 8192 (oC R) := ⟨B.ssx, B.sx⟩
  have A' : Agr px px' 0 292960 := ⟨B.spx, fun n _ n2 => B.px n (.inl n2)⟩
  have Z1 : Agr a' a'' 0 (oA R) ∧ Agr a' a'' (oE R) a'.size ∧ Bnd a'' 256 := by
    rcases Z with e | ⟨-, e⟩ <;> subst e
    · exact ⟨.refl, .refl, B.bsx⟩
    · exact ⟨.splice (.inl (Nat.le_refl _)), .splice (.inr (by rw [size_zeros]; omega)), B.bsx.splice (.zeros (by decide))⟩
  refine ⟨hh.kkeep B.spx B.bpx (Z1.1.1.trans B.ssx) Z1.2.2 (Nat.le_refl _), by omega, ⟨fun e => by omega, fun e => absurd F e⟩,
    by rw [kb.etest, T]; exact ⟨fun e => ⟨F, e⟩, fun e => e.2⟩, fun t => ?_⟩
  rw [if_neg fun e => by have := kb.estop (i := i); omega, kb.esend]
  have W := (C t).2
  refine ⟨⟨kb, fun _ e => ?_, fun _ e => by omega, fun _ e => ?_, fun _ z => ?_⟩,
    ((W.mono ck.1).keep (Z1.1.mono (by omega) (by omega)) (w.1 ▸ Z1.2.1)).plain (seeds_late (by omega) k1), by have := W.short; have := W.res.2.1; omega⟩
  · rcases Z with e' | ⟨e', -⟩
    · rw [e', shP_more _ (by omega), shQ_more _ (by omega)]
      exact (S.shares (by omega) h2).keep A (by omega) (by omega)
    · omega
  · rcases Z with e' | ⟨e', -⟩
    · rw [e', shP_more _ (by omega), List.map_append, List.take_append_of_le_length (by simpa using h1), ← List.map_append]
      exact ⟨fun m => ((S.log h1 h2).1 m).keep kb hh.ok (Nat.le_refl _) A (by omega) (by omega), shP_vw v tr ▸ (C t).1⟩
    · omega
  · rw [List.append_assoc]
    exact ⟨((S.out h1 _).1.kkeep A (by omega) (by omega)).kkeep Z1.1 (by omega) (by omega), (S.out h1 _).2.kkeep hh.ok (A'.mono (by omega) (by omega))⟩
/-- The echo locked. -/
theorem StK.locked {x : Reply} {x0 : Nat} (hh : HdrK R i hd px a) (S : StK o R i v.s k tr px a) (h1 : tr.length = R.k + 6) (F : R.Form i tr.length x) :
    NextOut (StK o R i v.s k) o R i v key k tr x hd ks x0 2 px a res := by
  have kb := S.kb
  have l : (tr ++ [x]).length = tr.length + 1 := by simp
  refine ⟨hh, Nat.le_refl _, ⟨nofun, fun e => absurd F e⟩, ⟨fun _ => ⟨F, ?_⟩, fun _ => rfl⟩, fun _ => ?_⟩
  · rw [kb.etest]
    unfold Par.testKB
    simp only [List.length_map]
    have e := kb.ek_eq hh.ok
    exact ⟨fun n => by omega, fun _ n => by omega, fun _ n => by omega, fun n => by omega, fun n => by omega, fun n => by omega,
      fun n => by omega⟩
  · rw [if_pos ⟨by have := kb.estop (i := i); omega, kb.estop.2⟩, out_vw kb hh.ok]
    exact ⟨⟨kb, fun _ e => by omega, fun _ e => by omega, fun _ e => by omega, fun _ z => by rw [List.append_assoc]; exact S.out (by omega) _⟩,
      S.out (by omega) _⟩
end Threshold.JPf
