import Faest.QProof.IcmForgeBase
import Faest.Proof.IdealForgeSane
/-! The hybrids for A2, as programs that call the cipher. -/
namespace Faest.QI.Forge
open Prog hiding pure bind
open Ctx Ideal.Calls Ideal.Forge
variable {C : Ctx} {d : Nat} {α : Type}

theorem qlift_lift {S T U : Sig} {m : Nat} (g : (q : S.Q) → Prog T (S.R q)) (g' : (q : T.Q) → Prog U (T.R q))
    (B : QProg S m d α) : (B.lift g).lift g' = B.lift fun q => (g q).lift g' := by
  induction B with
  | query q k ih => simp only [QProg.lift, QProg.lift_bind, QProg.lift_ofProg, ih]
  | _ => simp only [QProg.lift, *]

def fr' (E : C.Ciph) (f : Fresh C) : Fresh (C.withE E) := ⟨f.1, f.2, f.3, f.4, f.5⟩

theorem fresh_maps {S : Sig} (E : C.Ciph) : Maps (fr' E) (C.fresh : Prog S _) (C.withE E).fresh :=
  .same _ fun _ => .same _ fun _ => .same _ fun _ => .same _ fun _ => .same _ fun _ => .pure rfl

theorem patch_fr (E : C.Ciph) (l uh) (f : Fresh C) (ab) :
    (C.withE E).patch l uh (fr' E f) ab = fr' E (C.patch l uh f ab) := by
  obtain ⟨a, b⟩ := ab
  simp only [patch, apply_ite (fr' E)]
  rfl

theorem foldl_fr (E : C.Ciph) (l uh) (xs : List (Nat × List Block)) (f : Fresh C) :
    xs.foldl ((C.withE E).patch l uh) (fr' E f) = fr' E (xs.foldl (C.patch l uh) f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, patch_fr, ih]; rfl

/-- `hybOut (l + 1)`. -/
def hybB (C : Ctx) (l : Nat) (δ : C.Chal) (ivpre : Block) (uh : BitVec (3 * C.P.lam)) (f : Fresh C) :
    Prog (Blk C.P.lam) (TreeOut C) :=
  (expandB C (fun α => depth α < l + 1) (List.range (C.P.L - 1)) f.keys.toArray).bind fun keys =>
  (mapList (fun i => if l + 1 ≤ C.D then leafB C uh i (keys.getD (C.P.pos i (C.idx δ i)) 0)
    else .pure (f.sds.getD i 0, f.coms.getD i 0)) (List.range C.P.tau)).bind fun lv =>
  (mapList (fun i => if l + 1 < C.nh then prgB (lv.getD i (0, 0)).1 (i + 2 ^ 31) C.P.lhat
    else .pure (f.hid.getD i 0)) (List.range C.P.tau)).bind fun st =>
  .pure { ivpre := ivpre, nodes := (C.revealed δ).map fun α => keys.getD α 0, uhi := f.uhi
          coms := Vector.ofFn fun i => (lv.getD i (0, 0)).2, hid := Vector.ofFn fun i => st.getD i 0 }

def back (E : C.Ciph) (o : TreeOut (C.withE E)) : TreeOut C := ⟨o.1, o.2, o.3, o.4, o.5⟩

theorem ev_ite {S : Sig} {l} {β : Type} (e iv) (c : Prop) [Decidable c] {p : Prog (Blk l) β} {a} (b : β)
    (h : Ideal.Calls.ev (S := S) e iv p = .pure a) : Ideal.Calls.ev (S := S) e iv (if c then p else .pure b) = .pure (if c then a else b) := by
  split
  · exact h
  · rfl

theorem ev_hybB {S : Sig} (E : C.Ciph) (iv l δ ivpre uh f) : Ideal.Calls.ev (S := S) E.enc iv (hybB C l δ ivpre uh f) =
    .pure (back E ((C.withE E).hybOut (l + 1) δ ivpre iv uh (fr' E f))) := by
  rw [hybB, Ideal.Calls.ev_bind, Ideal.Sane.ev_expandB, pure_bind', Ideal.Calls.ev_bind,
    Ideal.Calls.ev_mapList fun i _ => ev_ite _ _ _ _ (ev_leafB C E iv uh i _), pure_bind', Ideal.Calls.ev_bind,
    Ideal.Calls.ev_mapList fun i _ => ev_ite _ _ _ _ (ev_prgB C E iv _ _ _), pure_bind']
  show Prog.pure _ = _
  congr 1
  simp only [back, hybOut, fr', Nat.succ_ne_zero, ite_false]
  congr 1
  · congr 1; funext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
    rfl
  · congr 1; funext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    simp [Vector.getD]

theorem hybB_count (hP : ParamsOK C.P) (l δ ivpre uh f) : (hybB C l δ ivpre uh f).AtMost (fun _ => true) C.W := by
  have hL : C.P.tau ≤ C.P.L := by have := Params.L_ge hP; omega
  have a0 : ∀ M k, (expandB C M (List.range (C.P.L - 1)) k).AtMost (fun _ => true) ((C.P.L - 1) * nblk (2 * C.P.lam)) :=
    fun M k => ((tr_expandB ..).mono fun _ _ h => by
      rw [← List.length_map (·.2), h, length_flatMap_const fun _ => prgSet_length ..]
      exact Nat.mul_le_mul_right _ (by simpa using List.length_filter_le _ (List.range (C.P.L - 1)))).atMost
  refine ((a0 _ _).bind fun keys => (atMost_mapList (n := nblk (leafBits C)) fun i _ => ?_).bind fun lv =>
    (atMost_mapList (n := nblk C.P.lhat) fun i _ => ?_).map _).mono ?_
  · split
    · exact ((tr_leafB ..).mono fun _ _ h => by rw [h.2, keyed_length]; exact Nat.le_refl _).atMost
    · trivial
  · split
    · exact prgB_count ..
    · trivial
  · have b1 := Nat.mul_le_mul_right (nblk (leafBits C)) hL
    have b2 := Nat.mul_le_mul_right (nblk C.P.lhat) hL
    simp only [List.length_range, W, leafBits, Nat.mul_add] at *; omega

abbrev Pre (C : Ctx) := Block × Block × BitVec (3 * C.P.lam) × Fresh C

/-- The part of `muHandler` that does not call the cipher. -/
def muPre (C : Ctx) (l : Nat) (mu : C.Mu) (δ : C.Chal) : Prog C.MuSig (Pre C) :=
  (ask (S := C.MuSig) (.new mu ((C.level l δ).map (C.levelSet l)))).bind fun r =>
  ((C.hash .H4 (C.zH4 r.1 mu) 128).lift fun q => ask (S := C.MuSig) (.ro q)).bind fun iv =>
  ((C.uhash iv).lift fun q => ask (S := C.MuSig) (.ro q)).bind fun uh =>
  C.fresh.bind fun f => .pure (r.1, iv, uh, ((C.level l δ).zip r.2).foldl (C.patch l uh) f)

def muC (C : Ctx) (l : Nat) : (q : TreeQ C) → C.Adv C.MuSig (C.TreeSig.R q)
  | .ro q => up (ask (S := C.MuSig) (.ro q))
  | .tree mu δ => (up (muPre C l mu δ)).bind fun x => enc x.2.1 (hybB C l δ x.1 x.2.2.1 x.2.2.2)

theorem muC_eq (E : C.Ciph) (l) {O : (q : MuQ C) → Prog C.O (C.MuSig.R q)}
    {O' : (q : MuQ (C.withE E)) → Prog C.O ((C.withE E).MuSig.R q)} (h1 : ∀ q, O (.ro q) = O' (.ro q))
    (h2 : ∀ mu s, O (.new mu s) = O' (.new mu s)) (q) :
    ((muC C l q).given E).lift O = ((treeTo E q).lift ((C.withE E).muHandler l)).lift O' := by
  have la {S T : Sig} (g : (q : S.Q) → Prog T (S.R q)) (q) : (ask q).lift g = g q := bind_pure' _
  have a1 (q) : Prog.lift O (ask (S := C.MuSig) (.ro q)) = O' (.ro q) := (la (S := C.MuSig) O _).trans (h1 q)
  have a2 (mu s) : Prog.lift O (ask (S := C.MuSig) (.new mu s)) = O' (.new mu s) := (la (S := C.MuSig) O _).trans (h2 mu s)
  have b1 (q) : Prog.lift O' (ask (S := (C.withE E).MuSig) (.ro q)) = O' (.ro q) := la (S := (C.withE E).MuSig) O' _
  have b2 (mu s) : Prog.lift O' (ask (S := (C.withE E).MuSig) (.new mu s)) = O' (.new mu s) := la (S := (C.withE E).MuSig) O' _
  cases q with
  | ro q =>
    exact ((congrArg (Prog.lift (S := C.MuSig) O) (given_up (S := C.MuSig) _ E)).trans (a1 q)).trans
      ((congrArg (Prog.lift (S := (C.withE E).MuSig) O') (la (S := (C.withE E).TreeSig) ((C.withE E).muHandler l) (.ro q))).trans (b1 q)).symm
  | tree mu δ =>
    rw [treeTo, lift_bind, la (S := (C.withE E).TreeSig) ((C.withE E).muHandler l) (.tree mu δ)]
    simp only [muC, Ideal.given_bind, given_up, given_enc, ev_hybB, muPre, muHandler, lift_bind, lift_pure,
      bind_eq, pure_eq, bind_assoc', pure_bind', lift_lift, a1, a2, b1, b2, lift_fresh]
    rw [fresh_maps E]
    simp only [bind_assoc', pure_bind', foldl_fr]
    rfl

theorem asks_muC {P : MuQ C → Bool} (hP : ∀ q, P (.ro q) = false) (l mu δ) :
    (muC C l (.tree mu δ)).Asks P (if P (.new mu ((C.level l δ).map (C.levelSet l))) then 1 else 0) := by
  have z {β : Type} (p : Prog C.O β) : AtMost (S := C.MuSig) P (p.lift fun q => ask (S := C.MuSig) (.ro q)) 0 :=
    atMost_lift_zero (fun q => by simpa [hP] using atMost_ask (S := C.MuSig) (p := P) (.ro q)) _
  exact AtMost.bind (m := 0) (asks_up (AtMost.bind (m := 0) (atMost_ask (S := C.MuSig) _) fun _ =>
    (z _).bind (m := 0) fun _ => (z _).bind (m := 0) fun _ => (atMost_fresh _).map _)) fun _ => asks_enc ..

theorem asks_ro {P : MuQ C → Bool} (hP : ∀ q, P (.ro q) = false) (l q) : (muC C l (.ro q)).Asks P 0 :=
  asks_up (by simpa [hP] using atMost_ask (S := C.MuSig) (p := P) (.ro q))

theorem asks_zero {P : MuQ C → Bool} (hP : ∀ q, P (.ro q) = false) (l)
    (h : ∀ mu δ, P (.new mu ((C.level l δ).map (C.levelSet l))) = false) (B : C.QAdv C.TreeSig d Bool) :
    QProg.Asks (B.lift (liftQ (muC C l))) P 0 :=
  asks_liftQ (a := 0) (P := fun _ => false) (fun q => by
    cases q with
    | ro q => exact asks_ro hP l q
    | tree mu δ => simpa [h] using asks_muC hP l mu δ) (asks_false B)

theorem mu_adv (hP : ParamsOK C.P) {B : C.QAdv C.TreeSig d Bool} {p c qs} (h1 : B.Calls p c) (h2 : B.Asks C.isTree qs)
    (_h3 : B.Asks C.isWideTree 0) (l : Nat) : ∃ B' : C.QAdv C.MuSig d Bool,
    (∀ E, (B'.given E).lift (C.muReal E) =
        ((C.withE E).qMuAdv ((B.given E).lift (treeTo E)) l).lift ((C.withE E).muOracle true) ∧
      (B'.given E).lift (C.muOracle false) =
        ((C.withE E).qMuAdv ((B.given E).lift (treeTo E)) l).lift ((C.withE E).muOracle false)) ∧
    B'.Calls p (c + qs * C.W) ∧ B'.Asks C.isNew qs ∧ B'.Asks (C.badNew C.muBlocks) 0 ∧
    B'.Asks (C.longNew (C.P.tau * C.muBlocks)) 0 := by
  refine ⟨B.lift (liftQ (muC C l)), fun E => ?_, ?_, ?_, asks_zero (fun _ => rfl) l (fun mu δ => level_new_ok hP l δ mu) B,
    asks_zero (fun _ => rfl) l (fun mu δ => ?_) B⟩
  · have e {O : (q : MuQ C) → Prog C.O (C.MuSig.R q)} {O' : (q : MuQ (C.withE E)) → Prog C.O ((C.withE E).MuSig.R q)}
        (a : ∀ q, O (.ro q) = O' (.ro q)) (b : ∀ mu s, O (.new mu s) = O' (.new mu s)) :
        QProg.lift (S := C.MuSig) O (QProg.given E (B.lift (liftQ (muC C l)))) =
          QProg.lift (S := (C.withE E).MuSig) O' ((C.withE E).qMuAdv ((B.given E).lift (treeTo E)) l) := by
      rw [given_liftQ, qlift_lift (T := C.MuSig), qMuAdv, qlift_lift (S := C.TreeSig) (T := (C.withE E).TreeSig),
        qlift_lift (S := C.TreeSig) (T := (C.withE E).MuSig)]
      exact congrArg (QProg.lift · _) (funext fun q => muC_eq E l a b q)
    exact ⟨e (fun _ => rfl) fun _ _ => rfl, e (fun _ => rfl) fun _ _ => rfl⟩
  · rw [Nat.mul_comm]
    refine calls_liftQ (fun q => ?_) h2 h1
    cases q with
    | ro q => exact calls_up _
    | tree mu δ =>
      have := AtMost.bind (calls_up (κ := C.P.lam) (n := 128) (muPre C l mu δ)) fun x =>
        calls_enc (S := C.MuSig) (iv := x.2.1) (hybB_count hP l δ x.1 x.2.2.1 x.2.2.2)
      rwa [Nat.zero_add] at this
  · rw [← Nat.one_mul qs]
    refine asks_liftQ (fun q => ?_) h2
    cases q with
    | ro q => exact asks_ro (fun _ => rfl) l q
    | tree mu δ => exact asks_muC (fun _ => rfl) l mu δ
  · have a := level_length (C := C) l δ
    have : ∀ xs : List Nat, (xs.map (C.levelSet l)).flatten.length ≤ xs.length * C.muBlocks := fun xs => by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have := levelSet_length (C := C) l x
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
    have b := Nat.le_trans (this _) (Nat.mul_le_mul_right _ a)
    simp only [longNew, decide_eq_false_iff_not]; omega

end Faest.QI.Forge
