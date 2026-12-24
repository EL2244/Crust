import Faest.Proof.IdealForge
import Faest.Proof.LevelsIdle
/-! The theorem `ForgeryIdealSane`. -/
namespace Faest.Ideal.Sane
open Prog hiding pure bind
open Ctx Calls Forge

variable (C : Ctx)

abbrev Tree := Array C.Key × Rows C × List (List C.Stream) × BitVec (10 * C.P.w)

/-- All that `sign` computes with the cipher. -/
def treeB (uh : BitVec (3 * C.P.lam)) (r : C.Key) : Prog (Blk C.P.lam) (Tree C) :=
  (expandB C (fun _ => false) (List.range (C.P.L - 1)) (C.noKeys.setIfInBounds 0 r)).bind fun k =>
    (leavesB C uh k).bind fun lv => (streamsB C lv).bind fun R =>
      (prgB r (2 ^ 31 - 1) _).bind fun u => .pure (k, lv, R, u)

theorem ev_expandB {S : Sig} (E : C.Ciph) (iv M k) : ev (S := S) E.enc iv (expandB C M (List.range (C.P.L - 1)) k) =
    .pure ((C.withE E).expandTree iv M k) := by
  unfold expandTree
  show _ = Prog.pure (List.foldl _ k (List.range (C.P.L - 1)))
  generalize List.range (C.P.L - 1) = l
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    rw [expandB, List.foldl_cons]
    split
    · exact ih _
    · rw [ev_bind, ev_prgB]; exact ih _

theorem tr_treeB (hP : ParamsOK C.P) (uh r) :
    Tr (fun o u => o.2.1.length = C.P.tau ∧ u.length ≤ C.W) (treeB C uh r) := by
  refine (tr_expandB ..).bind fun k u0 h0 => (tr_leavesB C uh k).bind fun lv u1 ⟨h1, h2, h3⟩ =>
    (tr_streamsB C lv).bind fun R u2 h4 => (tr_prgB ..).bind fun x u3 h5 => ⟨h1, ?_⟩
  have a0 : u0.length ≤ (C.P.L - 1) * nblk (2 * C.P.lam) := by
    rw [← List.length_map (·.2), h0, length_flatMap_const fun _ => prgSet_length ..]
    exact Nat.mul_le_mul_right _ (by simpa using List.length_filter_le _ (List.range (C.P.L - 1)))
  have a1 : u1.length = C.P.L * nblk (leafBits C) := by
    rw [← rowOffs_length hP (· + C.P.L - 1), ← rows_snd C (ks := rowKeys C k) fun i _ => by simp [rowKeys],
      List.length_map, h3]; rfl
  have a2 : u2.length = C.P.L * nblk C.P.lhat := by
    rw [← rowOffs_length hP (· + 2 ^ 31), ← rows_snd C (ks := fun i => (lv.getD i []).map (·.1)) fun i hi => ?_,
      List.length_map, h4]
    · refine congrArg (fun l => (List.flatten l).length) (List.ext_getElem (by simp [h1]) fun i hi _ => ?_)
      have hi : i < lv.length := by simpa using hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    · have := h2 (lv[i], i) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h1 ▸ hi)] using this.1
  simp only [List.length_append, List.length_nil, a1, a2, h5, keyed_length, W, leafBits, Nat.mul_add]; omega

def signTail (k : C.Key) (pk : PK C.P) (mu : C.Mu) (ivpre iv : Block) (o : Tree C) : Prog C.O (Option (Signature C.P)) := do
  let com ← C.hashComs (o.2.1.map (·.map (·.2)))
  let pre := C.signerPre o.2.2.1 o.2.2.2
  let hs ← mapList (fun (le : C.Key × Nat) => do
      let h0 ← C.h5 iv le.2 le.1
      let h1 ← C.h5 iv le.2 (le.1 ^^^ pre.u.setWidth _)
      pure (h0, h1)) (C.labels pre.Y).zipIdx
  let cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let ch1 ← C.hash .H21 (C.z1 mu com pre.c cmult ivpre) _
  let ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar
  let vt := C.voleHash ch1 V vbar
  let w := C.ext pk.x k
  let d := w ^^^ pre.u
  let ch2 ← C.hash .H22 (C.z2 ch1 ut vt d) _
  let a := C.owfProve pk w V pre.ubar vbar ch2
  match ← C.grind ch2 a.toList (2 ^ 32) 0 with
  | none => pure none
  | some (ch3, ctr) =>
    let δ : C.Chal := ch3.setWidth _
    let opened := (C.revealed δ).map fun α => o.1.getD α 0
    pure (some
      { c := pre.c, cmult := cmult, ut := ut, d := d
        a := Vector.ofFn fun j => a.getD (j + 1) 0
        coms := Vector.ofFn fun i => ((o.2.1.getD i []).getD (C.idx δ i) (0, 0)).2
        nodes := Vector.ofFn fun t => opened.getD t 0
        ch3 := ch3, ivpre := ivpre, ctr := ctr })

def signO (k : C.Key) (pk : PK C.P) (msg : Bits) (rho : C.Key) : C.Adv C.O (Option (Signature C.P)) :=
  (up (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam))).bind fun mu =>
  (up (C.hash .H3 (C.zH3 pk.x k mu rho) (C.P.lam + 128))).bind fun t =>
  (up (C.hash .H4 (C.zH4 (t.extractLsb' C.P.lam _) mu) 128)).bind fun iv => (up (C.uhash iv)).bind fun uh =>
  (enc iv (treeB C uh (t.extractLsb' 0 _))).bind fun o => up (signTail C k pk mu (t.extractLsb' C.P.lam _) iv o)

variable {C}

theorem grind_eq (E : C.Ciph) (ch2 a n ctr) : (C.withE E).grind ch2 a n ctr = C.grind ch2 a n ctr := by
  induction n generalizing ctr with
  | zero => rfl
  | succ n ih => simp only [grind, ih]; rfl

theorem bind_congr' {S : Sig} {α β : Type} {p p' : Prog S α} {f f' : α → Prog S β} (h : p = p') (hf : ∀ a, f a = f' a) :
    p.bind f = p'.bind f' := h ▸ congrArg p.bind (funext hf)

theorem tail_eq (E : C.Ciph) (k pk mu ivpre iv o) :
    signTail (C.withE E) k pk mu ivpre iv o = signTail C k pk mu ivpre iv o := by
  simp only [signTail, bind_eq, pure_eq, grind_eq]
  generalize 2 ^ 32 = n
  iterate 4 refine bind_congr' rfl fun _ => ?_
  refine bind_congr' rfl fun g => ?_
  match g with
  | none => rfl
  | some (_, _) => rfl

theorem ev_pure {S : Sig} {l α} (e iv) (a : α) : ev (S := S) (l := l) e iv (.pure a) = .pure a := rfl

theorem given_signO (E : C.Ciph) (k pk msg rho) : (signO C k pk msg rho).given E = (C.withE E).sign k pk msg rho := by
  simp only [signO, treeB, given_bind, given_up, given_enc, ev_bind, ev_expandB, ev_leavesB, ev_streamsB, ev_prgB, ev_pure,
    pure_bind', ← tail_eq E]
  simp only [signTail, sign, bind_eq, pure_eq]
  generalize 2 ^ 32 = n
  iterate 8 refine bind_congr' rfl fun _ => ?_
  refine bind_congr' rfl fun g => ?_
  match g with
  | none => rfl
  | some (_, _) => rfl

theorem atMost_grind (t : Tag) (ch2 : C.Ch2) (a : List C.K) (n ctr : Nat) :
    AtMost (S := C.O) (hasTag t) (C.grind ch2 a n ctr) (n * tg .H23 t) := by
  induction n generalizing ctr with
  | zero => trivial
  | succ n ih =>
    rw [grind, Nat.succ_mul, Nat.add_comm (n * _)]
    refine (atMost_hash ..).bind fun _ => ?_
    split
    · trivial
    · exact ih _

theorem atMost_tail (t : Tag) (k pk mu ivpre iv) {o : Tree C} (h : o.2.1.length = C.P.tau) :
    AtMost (S := C.O) (hasTag t) (signTail C k pk mu ivpre iv o) ((C.P.tau + 1) * tg .H1 t +
      (C.P.nmult * (tg .H5 t + tg .H5 t) + (tg .H21 t + (tg .H22 t + (2 ^ 32 * tg .H23 t + 0))))) := by
  unfold signTail
  simp only [bind_eq, pure_eq]
  refine AtMost.bind ?_ fun _ => AtMost.bind ?_ fun _ =>
    (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ => (atMost_grind ..).bind fun g => ?_
  · exact (atMost_hashComs _).mono (by simp [h])
  · refine (atMost_mapList fun _ _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).map _).mono ?_
    simp [length_labels']
  · match g with
    | none => trivial
    | some (_, _) => trivial

theorem asks_signO (hP : ParamsOK C.P) (t : Tag) (k pk msg rho) :
    (signO C k pk msg rho).Asks (hasTag t) (C.signCost t) := by
  refine AtMost.mono ((asks_up (atMost_hash ..)).bind fun _ => (asks_up (atMost_hash ..)).bind fun _ =>
    (asks_up (atMost_hash ..)).bind fun _ => (asks_up (atMost_uhash _)).bind fun _ =>
    (asks_enc _ _ _).bind_on (Levels.all_lift (Tr.all ((tr_treeB C hP _ _).mono fun _ _ h => h.1)) _)
      fun _ h => asks_up (atMost_tail t _ _ _ _ _ h)) ?_
  cases t <;> simp [tg, signCost] <;> omega

theorem calls_signO (hP : ParamsOK C.P) (k pk msg rho) : (signO C k pk msg rho).Calls C.W :=
  AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ =>
    AtMost.bind0 (calls_up _) fun _ =>
      (calls_enc ((tr_treeB C hP _ _).mono fun _ _ h => h.2).atMost).bind (m := 0) fun _ => calls_up _

def toWire (C : Ctx) : (q : (C.O.cipher C.P.lam 128).Q) → C.Adv C.WSig ((C.O.cipher C.P.lam 128).R q) :=
  both (fun q => ask (S := C.WSig.cipher C.P.lam 128) (.inl (.ro q))) cipAsk

noncomputable def winner (C : Ctx) : C.IForger := fun pk =>
  ((signO C (C.findKey pk) pk [] 0).lift (toWire C)).bind fun o => .pure ([], (o.map Signature.toBits).getD [])

theorem given_winner (E : C.Ciph) : (fun pk => (winner C pk).given E) = (C.withE E).wireForger := by
  funext pk
  rw [winner, wireForger, given_bind, ← given_signO E, given_lift]
  refine congrArg (Prog.bind · _) ?_
  unfold given; rw [lift_lift]; congr 1; funext q; cases q
  · exact lift_ask (S := C.WSig.cipher C.P.lam 128) _ _
  · exact lift_ask (S := C.WSig.cipher C.P.lam 128) _ _

theorem winner_bounded (hP : ParamsOK C.P) (h : ∀ t, C.signCost t ≤ 2 ^ 32) : C.IBounded (winner C) (2 ^ 32) 0 C.W := fun pk => by
  refine ⟨fun g => AtMost.map (AtMost.lift (fun q => ?_) ((asks_signO hP g ..).mono (h g))) _,
    AtMost.map (atMost_lift_zero (fun q => ?_) _) _, AtMost.map (AtMost.lift (fun q => ?_) (calls_signO hP _ _ _ _)) _⟩
  all_goals cases q <;> exact atMost_ask (S := C.WSig.cipher C.P.lam 128) _

theorem ow_idle (h : Levels.Spoilt C) (strong : Bool) :
    C.advOW (if strong then C.sufInverterCapped (Levels.idle C) else C.inverterCapped (Levels.idle C)) ≤ 0 := by
  have hA : C.Bounded (Levels.idle C) (fun _ => 0) 0 := fun _ => ⟨fun _ => trivial, trivial⟩
  have g := Levels.generic_idle (V := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ _ => 0, fun _ _ => 0⟩) h ⟨fun _ => Rat.le_refl, fun _ => Rat.le_refl, fun _ => Rat.le_refl,
    fun _ => Rat.le_refl, fun _ _ => Rat.le_refl, fun _ _ => Rat.le_refl⟩ .tree strong 0 0
  cases strong
  · exact g.2.1 _ fun pk => (testedCapped_length hA pk).always
  · exact g.2.1 _ fun pk => (sufTestedCapped_length hA pk).always

end Faest.Ideal.Sane

namespace Faest
open Prog Ctx Ideal.Sane Ideal.Forge

theorem forgeryIdealSane : ForgeryIdealSane := by
  intro s T b hT det strong
  have hC := faest_OK s T b hT
  refine ⟨⟨_, winner_bounded hC.params fun t => ?_, ?_⟩, ⟨fun _ => .pure ([], (Levels.spoilt s.params).toBits),
    fun _ => ⟨fun _ => trivial, trivial, trivial⟩, fun p => ?_⟩⟩
  · have h1 : (faest s T b).P.tau + 1 ≤ 2 ^ 32 := by
      show s.params.tau + 1 ≤ _; clear hC hT T; cases s <;> decide
    have h2 : 2 * (faest s T b).P.nmult ≤ 2 ^ 32 := by
      show 2 * s.params.nmult ≤ _; clear h1 hC hT T; cases s <;> decide
    cases t <;> simp only [signCost] <;> omega
  · rw [pAdm_eq]
    refine le_expect_on (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun E _ => ?_
    have := wireForger_wins (ok_withE hC E) det
    rw [← given_winner] at this
    split
    · exact this.2
    · exact this.1
  · refine expect_le _ fun E => Rat.le_trans ?_ (Levels.above_ideal.ow p)
    have e : ((faest s T b).withE E).adapt det (fun _ => .pure ([], (Levels.spoilt s.params).toBits)) =
        Levels.idle ((faest s T b).withE E) :=
      funext fun _ => congrArg (fun σ => Prog.pure (([] : Bits), σ)) (Signature.read_toBits _)
    have := ow_idle (C := (faest s T b).withE E) (Levels.spoilt_of s rfl) strong
    rw [← e] at this
    exact this

end Faest
