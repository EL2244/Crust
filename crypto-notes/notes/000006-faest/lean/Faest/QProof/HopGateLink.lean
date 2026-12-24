import Faest.QProof.HopGateLinkA
/-! `G3` and `G4` as runs with the oracle as state. -/
namespace Faest
open Prog hiding pure bind
open HG0
namespace Ctx
namespace HG
variable {C : Ctx}

theorem gateOv_false (recs : List (QRec C)) (q) : gateOv (fun _ => false) recs q = none := by
  unfold gateOv
  simp

theorem qrun_lift {α : Type} (sel) (st : QSt C) (p : Prog C.O α) :
    (C.qrun (fun q => ask (S := C.TreeSig) (.ro q)) sel st p).lift C.treeIdeal =
      C.qrun (ask (S := C.O)) sel st p := by
  unfold qrun
  rw [lift_lift]
  congr 1; funext q
  cases sel st q with
  | some a => rfl
  | none => exact lift_ask (S := C.TreeSig) C.treeIdeal (.ro q)

def body3 (k : C.Key) (pk : PK C.P) : C.QBody C.O := fun mu δ ch1 ch2 =>
  (C.treeIdeal (.tree mu δ)).bind fun o => .pure (C.qTreeBody k pk mu δ ch1 ch2 o)

theorem G3_eq {d α} (A : QProg C.WSig C.P.M d α) (fin) (k pk) : C.G3 k pk A fin =
    C.qSimRun (ask (S := C.O)) (C.override fun _ => false) pk (body3 k pk) A fin := by
  unfold G3 treeGame qSimRun
  simp only [qlift_bind, qlift_simulate]
  congr 1
  · congr 1
    funext q s
    cases q with
    | ro q => simp only [qSimOracles, lift_bind, qrun_lift, lift_pure]
    | sign msg =>
      simp only [qSimOracles, qSign, bind_eq, pure_eq, lift_bind, qrun_lift, lift_pure, lift_bits,
        sampleUntil_lift, body3]
      simp only [lift_ask (S := C.TreeSig) C.treeIdeal]
  · funext r
    obtain ⟨a, st⟩ := r
    simp only [qlift_ofProg, qrun_lift]

theorem link3 (_hC : C.OK) {d α} (A : QProg C.WSig C.P.M d α) (fin) (k pk H) :
    (C.G3 k pk A fin).run H (qinit d) b2r = val C k pk false false A fin H := by
  rw [G3_eq]
  refine link_gen _ k pk _ false A fin H fun h st F hs => ?_
  have e : ∀ t g, ovr (C.override (fun _ => false) (push h t g st)) H =
      wr (progW C h t ++ []) (ovr (C.override (fun _ => false) st) H) := fun t g =>
    ovr_push hs [] (fun _ h => nomatch h) (fun q => by simp [gateOv_false]) H
  simp only [e, body3, treeIdeal, coins, mid, stageA, back, qTreeBody, bind_eq, pure_eq, ev_bind, ev_pure,
    ev_bits, ev_vec_bits, Bool.false_and, Bool.false_eq_true, ite_false]
  rfl

theorem gate_push (hC : C.OK) (k : C.Key) (h : Hd C) (t : Transcript C) (kn : List C.Key) (off : C.Key)
    (tail : Vector C.Ans C.P.nmult) (hl : t.labels = kn) (hn : kn.length = C.P.nmult)
    (hd : t.d.setWidth C.P.lam = k ^^^ off) (recs : List (QRec C)) (q : Query) :
    gateOv (· == k) (recOf h t (fun e _ => tail.getD e 0) :: recs) q =
      ((hidW C t.iv kn off tail).lookup q).or (gateOv (· == k) recs q) := by
  have hlt := hC.params.nmult_lt
  have hv : ∀ e, e < C.P.nmult →
      (recOf h t (fun e _ => tail.getD e 0)).masks.vals.getD e 0 = kn.getD e 0 ^^^ (k ^^^ off) := by
    intro e he
    simp [recOf, hl, hd, List.getD_eq_getElem?_getD, hn ▸ he]
  have look : ∀ (l : List Nat) e, (∀ j ∈ l, j < C.P.nmult) → e ∈ l →
      (l.map fun e => (hidPt C t.iv kn off e, tail.getD e 0)).lookup (hidPt C t.iv kn off e)
        = some (tail.getD e 0) := by
    intro l e hb he
    induction l with
    | nil => cases he
    | cons j l ih =>
      rw [List.map_cons]
      by_cases ej : e = j
      · subst ej; exact lookup_cons_self ..
      · rw [lookup_cons_ne]
        · exact ih (fun i hi => hb i (List.mem_cons_of_mem _ hi)) ((List.mem_cons.1 he).resolve_left ej)
        · intro z
          have := h5Input_inj (Nat.lt_trans (hb e he) hlt) (Nat.lt_trans (hb j List.mem_cons_self) hlt)
            (congrArg Query.inp z)
          exact ej this.2.1
  by_cases hq : ∃ e, e < C.P.nmult ∧ q = hidPt C t.iv kn off e
  · obtain ⟨e, he, rfl⟩ := hq
    rw [show (hidW C t.iv kn off tail).lookup _ = _ from
      look _ e (fun j hj => List.mem_range.1 hj) (List.mem_range.2 he)]
    have hx : kn.getD e 0 ^^^ off ^^^ (kn.getD e 0 ^^^ (k ^^^ off)) = k := by
      apply bv_ext; intro i _
      simp only [BitVec.getLsbD_xor]
      cases (kn.getD e 0).getLsbD i <;> cases off.getLsbD i <;> cases k.getLsbD i <;> rfl
    unfold gateOv
    simp only [hidPt, parse_h5_iv, parse_h5_e _ _ (Nat.lt_trans he hlt), parse_h5_lab, he, and_self, ite_true,
      List.findSome?_cons, hv e he, hx]
    simp [recOf]
  · have hnone : (hidW C t.iv kn off tail).lookup q = none := by
      cases e : (hidW C t.iv kn off tail).lookup q with
      | none => rfl
      | some a =>
        obtain ⟨j, hj, z⟩ := List.mem_map.1 (lookup_mem' e)
        exact absurd ⟨j, List.mem_range.1 hj, (congrArg Prod.fst z).symm⟩ hq
    rw [hnone, Option.none_or]
    unfold gateOv
    simp only []
    split
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      rw [List.findSome?_cons, ite_eq_right]
      rintro ⟨z1, z2⟩
      refine hq ⟨_, h2, ?_⟩
      rw [hv _ h2, beq_iff_eq] at z2
      obtain ⟨tag, inp⟩ := q
      simp only at h1 h3 z1 z2 ⊢
      subst h1
      unfold hidPt
      generalize (ofBits C.P.lam (inp.drop 160) : C.Key) = X at *
      have : kn.getD (ofBits 32 (inp.drop 128)).toNat 0 ^^^ off = X := by
        generalize kn.getD _ 0 = y at *
        apply bv_ext; intro i _
        have := congrArg (·.getLsbD i) z2
        simp only [BitVec.getLsbD_xor] at this ⊢
        revert this
        cases y.getLsbD i <;> cases off.getLsbD i <;> cases k.getLsbD i <;> cases X.getLsbD i <;> simp
      rw [this, show t.iv = ofBits 128 inp from z1, ← h3]
    · rfl

theorem link4 (hC : C.OK) {d α} (A : QProg C.WSig C.P.M d α) (fin) (k pk H) :
    (C.G4 k pk A fin).run H (qinit d) b2r = val C k pk true false A fin H := by
  unfold G4
  refine link_gen _ k pk _ true A fin H fun h st F hs => ?_
  obtain ⟨top, hcs⟩ := hC.cs
  have e : ∀ {n} (x : Mid C) (ω : Om C n) hs' (tail : Vector C.Ans C.P.nmult),
      ovr (C.override (· == k) (push h (trO C k pk h x ω hs') (fun e _ => tail.getD e 0) st)) H =
      wr (progW C h (trO C k pk h x ω hs') ++ hidW C x.iv (known C (C.chalOf h.a3)
        (preO C (C.chalOf h.a3) x ω)) (offO C h x ω) tail) (ovr (C.override (· == k) st) H) :=
    fun x ω hs' tail => ovr_push hs _ (fun e he => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 he; rfl)
      (gate_push hC k h (trO C k pk h x ω hs') (known C (C.chalOf h.a3)
        (preO C (C.chalOf h.a3) x ω)) (offO C h x ω) tail rfl (by simp only [known, List.length_map, List.length_zipIdx, labels_length])
        (by simp only [trO, treeT, offO, setWidth_xor', hcs.ext_prefix]) _) H
  simp only [body4, coins, mid, stageA, back, bind_eq, pure_eq, ev_bind, ev_pure,
    ev_bits, ev_vec_bits, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
  refine avg_congr fun ivpre => avg_congr fun nodes => avg_congr fun uhi => avg_congr fun coms =>
    avg_congr fun hid => ?_
  simp only [ev_avg]
  refine avg_congr fun tail => congrArg _ (funext fun iv => congrArg _ (funext fun uh =>
    congrArg _ (funext fun com => congrArg _ (funext fun hs' => ?_))))
  exact congrArg (F _ _) (e ⟨iv, com, _⟩ (ivpre, nodes, coms, hid, uhi) hs' tail)

end HG
end Ctx
end Faest
