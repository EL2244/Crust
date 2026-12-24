import Gyre.Async.Proof.Keys.MapInjBase
import Gyre.Async.Quantum.Proof.Hashed.FollowFixRec
import Gyre.Async.Quantum.Proof.Hashed.Keep
open Gyre.Async.Coupling Gyre.Async.Digests Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow.Mir
open Gyre.Async.Arith Gyre.Async Gyre.Async.Rename Gyre.Async.Both Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical Gyre.Async.Hashed.Opening Gyre.Async.Opening
section
variable {P A : Type} {O : Opn P A} {g : Leaf P A → Leaf P A} (h : ∀ r, O.G (r.map g) = O.G r)
include h
theorem hd_on (H) : O.hd (onHd g H) = O.hd H := by simp [Opn.hd, onHd, h]
theorem sts_on (D) : O.sts (onSts g D) = O.sts D := by
  simp only [Opn.sts, onSts, List.map_map, Function.comp_def, Opn.stmt, onStmt, Option.map_map, onSay, hd_on h]
theorem dg_on (d) : O.dg (onDigest g d) = O.dg d := by simp only [Opn.dg, onDigest, sts_on h]
theorem check_on (s st j y) : O.pf s st 1 j (onProof g y) = O.pf s st 1 j y := by
  simp only [Opn.pf, onProof, Option.map_map, Function.comp_def, dg_on h]
end
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z Z' : Pairing I} {S : Scene L}
theorem digest_back (p : Game.Setup L) (τ lf) : Digests.digest p (back p τ lf) = Digests.digest p lf := by
  unfold back
  split
  · rename_i h
    by_cases hh : Hidden p lf
    · unfold Digests.digest
      rw [if_pos hh, if_pos (by exact hh)]
    · rw [lag_off h.1 (h.2.2.resolve_left fun e => hh ⟨h.2.1, .inl e⟩) fun e => hh ⟨h.2.1, .inr e⟩, zero_smul, add_zero]
  · rfl
theorem cls_back (τ r) : (cls S.p S.D).G (r.map (back S.q τ)) = (cls S.p S.D).G r := cls_digest (digest_back S.q τ) r
theorem inField_congr {X : Type} {sid : X → Sd L} {τ τ' : X → V L} {x x'} (h : sid x = sid x') (e : τ x = τ' x') :
    inField sid τ x = inField sid τ' x' := by
  unfold inField
  rw [h, e]
def place (B : Opn ℕ (V L)) : Place (V L) → Place (V L)
  | .deal s i n Hd => .deal s i n (B.hd Hd) | .kings dg => .kings (B.dg dg)
  | .check s st j b pf => .check s st j b (B.pf s st 1 j pf) | z => z
theorem τN_chain {x} (c : Luck.IsChain x) :
    S.τN x = inField sidOf (fun z => calls S.h S.τ (place (cls S.p S.D) z)) x := by
  have e : S.t.τ = inField sidOf fun z => calls S.h S.τ (place (cls S.p S.D) z) :=
    congrArg (inField sidOf) (funext fun z => by cases z <;> rfl)
  have e' : S.τN x = S.t.τ (onPlace (back S.q S.t.τ) x) := by cases x <;> first | exact c.elim | rfl
  rw [e']
  generalize back S.q S.t.τ = g, cls_back (S := S) S.t.τ = hg
  rw [e]
  cases x <;> first | exact c.elim | (refine inField_congr rfl ?_; simp only [onPlace, place, hd_on hg, dg_on hg, check_on hg])
def mulAt (p : Game.Setup L) (B : Opn ℕ (V L)) (e : SaltName (V L) → ℕ) (y : MulCall (V L)) : MulCall (V L) :=
  ⟨y.s, y.ds.map B.sts, y.st, y.j, y.n, ⟨none, y.pf.hashes.mapIdx fun k z => if p.pair y.s y.j (k + 1) then
    ([], e (y.s, y.st, y.j, k + 1)) else B.V y.s y.st y.j (k + 1) z, y.pf.ts, y.pf.masked⟩⟩
theorem υN_eq (y) : S.υN y = inField (·.s) (fun y => muls S.h (mulAt S.p (cls S.p S.D) S.e y)) y := by
  have e : S.t.υ = inField (·.s) fun y => muls S.h (mulAt S.p (cls S.p S.D) S.e y) := rfl
  rw [Scene.υN, reMul, e]
  generalize back S.q S.t.τ = g, cls_back (S := S) S.t.τ = hg
  refine inField_congr rfl ?_
  simp only [onMul, mulAt, List.map_map, Function.comp_def, sts_on hg, onProof]
  rfl
def eOf (σ : State ℕ (V L)) (y : SaltName (V L)) : ℕ := (σ.procs.findSome? (·.mem.findSome? fun
  | .proved s st 2 j pf => if (s, st, j) = (y.1, y.2.1, y.2.2.1) then pf.hashes[y.2.2.2 - 1]?.map (·.2) else none
  | _ => none)).getD 0
theorem eOf_state (T : Sh Fq (V L) ℕ) (σ) : eOf (T.state σ) = eOf σ := funext fun y => by
  simp only [eOf, procs_state, List.findSome?_map, Function.comp_def]
  congr 2
  funext x
  refine findSome_same T x _ fun z => ?_
  cases z <;> try rfl
  rename_i run _ _
  rcases run with _ | _ | _ | _ <;> rfl
theorem e_eq : S.e = eOf (S.at' S.l.length).1 := rfl
theorem q_veil : S.q.veilPay = S.p.veilPay := rfl
theorem names : Z.S.p.Names Z.sh.μ.toMove₂ := fun _ _ => rfl
theorem sh_m : mv Z.S.q Z.S.t = Z.sh.m := rfl
attribute [local irreducible] own Scene.mid Scene.c Setup.circuit Pairing.sh
theorem had_same (B : Z.Base) {k} (hk : k ≤ Z.n) {s st run j pf} :
    (Z.σ' k).Had (.proved s st run j pf) ↔ (Z.σ k).Had (.proved s st run j pf) := by
  have e {y} (h : (Z.σ k).Had (.proved s st run j y)) : Z.sh.pf s st run j y = y := by
    unfold Sh.pf
    split_ifs with r
    · subst r
      obtain ⟨x, hx, h⟩ := h
      have := noHashes (B.on k hk).fit (B.on k hk).now (B.on k hk).noLuck s st j _ (.inl ⟨_,
        List.mem_map_of_mem (List.mem_map_of_mem hx), List.mem_map_of_mem (List.mem_map_of_mem h)⟩)
      obtain ⟨_, _, _, _⟩ := y
      obtain rfl : _ = [] := this
      rfl
    · rfl
  rw [had_proved]
  exact ⟨fun ⟨y, h, e'⟩ => by rw [e', e h]; exact h, fun h => ⟨pf, h, (e h).symm⟩⟩
def liftS (p : Game.Setup L) (O : Opn ℕ (V L)) (σ : State ℕ (V L)) : Act ℕ (V L) → Option (Act ℕ (V L))
  | .loc pid (.send s l y) => σ.procs[pid]?.bind fun x => (x.mem.findSome? (sel s l y.name)).map fun y =>
      .loc pid (.send s l (p.veilPay s (Mv.position x.party s) (p.pair s l l) (O.pay s (Mv.position x.party s) y)))
  | .loc pid (.deal (.good s i H)) => some (.loc pid (.deal (.good s i (if (σ.running pid).isSome then O.hd H else H))))
  | .inject pid q (.frame fr) => some (.inject pid q (.frame
      { fr with pay := p.veilPay fr.sid fr.src False (O.pay fr.sid fr.src (shaped p σ fr.sid fr.pay)) }))
  | .inject pid q (.obj q' b) => some (.inject pid q (.obj q' (O.signed b)))
  | .read pid w e => some (.read pid w (O.entry e))
  | a => some a
theorem liftS_congr {p : Game.Setup L} {O O'} (a : Agree p O O') (σ b) : liftS p O σ b = liftS p O' σ b := by
  unfold liftS
  split <;> simp only [a.pay, hd_congr a.1, signed_congr a.1, entry_congr a.1]
theorem veil_open (s j) (y : Pay ℕ (V L)) : Z.S.p.veilPay s j False (onPay Z.sh.m.leaf (Z.S.O.pay s j y)) =
    Z.S.p.veilPay s j False (Z.O.pay s j y) := by
  cases y <;> simp only [Opn.pay, onPay, Setup.veilPay, hd_eq, stmt_eq, sts_eq, dg_eq, entry_eq, check_eq, pf_two,
    veil_proof names]
  · rfl
  rename_i st run i pf
  by_cases r : run = 1
  · rw [r, check_eq]
  · rw [Keep.pf_ne r, Keep.pf_ne r, pf_two, veil_proof names]
theorem lift_eq (B : Z.Base) {k} (hk : k ≤ Z.n) (a) : Z.S.lift (Z.σ k) a = liftS Z.S.p Z.O (Z.σ' k) a := by
  have := inj B
  cases a with
  | loc pid b =>
    cases b with
    | send s l y =>
      simp only [Scene.lift, liftS, named_send, Digests.held, hide_procs, sh_m, Mv.state, Opn.state, procs_state,
        List.getElem?_map]
      cases e : (Z.σ k).procs[pid]? with
      | none => rfl
      | some x =>
        have e1 : (Z.S.O.proc x).mem.findSome? (sel s l y.name) =
            (x.mem.findSome? (sel s l y.name)).map (Z.S.O.pay s (Mv.position x.party s)) := by
          refine Keep.findSome_proc x _ _ _ fun z => ?_
          cases z <;> try rfl
          simp only [Opn.fact, sel, Keep.pay_name]
          split_ifs with c
          · obtain ⟨rfl, -, -⟩ := c; rfl
          · rfl
        simp only [Option.map_some, Option.bind_some, sel_hide, Digests.sel_proc, sel_proc, e1, Digests.positionOf_proc,
          Option.map_map, party_proc, Keep.proc_party, q_veil]
        cases e2 : x.mem.findSome? (sel s l y.name) with
        | none => rfl
        | some w =>
          obtain ⟨z, hz, e3⟩ := List.exists_of_findSome?_eq_some e2
          obtain ⟨rfl, -⟩ := sel_iff.1 e3
          have e4 : positionOf (Z.S.O.proc x) s = Mv.position x.party s := by
            rw [positionOf, Keep.joinedAt_proc]
            exact B.placed k hk x (List.mem_of_getElem? e) s l w (.inl hz)
          simp only [Option.map_some, Function.comp_apply, e4, pay_eq]
          rw [veilPay_pay names fun hp => ((pair_both ..).1 hp).2]
          rfl
    | deal a =>
      cases a <;> try rfl
      rename_i s i H
      show some _ = some _
      simp only [Opn.act, Mv.act, sh_m, running_state, Keep.running_state, Option.isSome_map]
      cases (Z.σ k).running pid with
      | none => rfl
      | some x => simp only [Option.map_some, Option.elim_some, Opn.local, Mv.local, hd_eq, Option.isSome_some, if_true]
    | _ => rfl
  | inject pid q m =>
    cases m with
    | frame fr =>
      have e : shaped Z.S.p (Z.σ' k) fr.sid fr.pay = shaped Z.S.p (Z.σ k) fr.sid fr.pay := by
        cases fr.pay <;> simp only [shaped, had_same B hk]
      simp only [liftS, e, ← veil_open, ← sh_m]
      rfl
    | give => rfl
    | obj q' b => simp only [liftS, signed_eq, ← sh_m]; rfl
  | read pid w e => simp only [liftS, entry_eq, ← sh_m]; rfl
  | _ => rfl
variable (t : Twin Z Z') (T : Tracks L) (h : Z.Ok) (h' : Z'.Ok)
include t T h h'
theorem Twin.root : openRoot (rec' Z) = openRoot (rec' Z') :=
  openRoot_congr (Apart.moved h.ok.apart) (Apart.moved h'.ok.apart) (t.entries T h h')
theorem Twin.vec {s st j k} (n : ¬ Z.S.p.pair s j k) : openVec Z.S.D s st j k = openVec Z'.S.D s st j k := by
  rw [← openVec_kept h.ok.apart tabled (tabled' (T I Z h).1) (entry_off _ (mt (hon_pair s j k).1 n) st),
    ← openVec_kept h'.ok.apart tabled (tabled' (T I Z' h').1) (entry_off _ (mt (hon_pair s j k).1 (t.p ▸ n)) st)]
  exact openVec_congr (Apart.moved h.ok.apart) (Apart.moved h'.ok.apart) (t.entries T h h') (tabled' (T I Z h).1)
    (t.mix ▸ tabled' (T I Z' h').1) s st j k
omit t T h h' in
theorem stub_rec (a : Apart Z.S.D) : openStub (rec' Z) = openStub Z.S.D := funext fun z => by
  have e (z d) : sliceIn (rec' Z) z d = sliceIn Z.S.D z d := by
    rw [sliceIn, sliceIn, find_moved a]
    rcases find Z.S.D d with _ | x
    · rfl
    cases x <;> rfl
  simp only [openStub, filled, e]
theorem Twin.agree : Agree Z.S.p Z.O Z'.O :=
  ⟨funext fun r => by rw [← open_rec (T I Z h).1, ← open_rec (T I Z' h').1, t.root T h h'], fun s st j k n => funext fun e => by
    simp only [Sh.opn, entry_off _ (mt (hon_pair s j k).1 n), entry_off _ (mt (hon_pair (Z := Z') s j k).1 (t.p ▸ n))]
    exact congrFun (t.vec T h h' n) e, (stub_rec h.ok.apart).symm.trans ((openStub_congr (Apart.moved h.ok.apart)
      (Apart.moved h'.ok.apart) (t.entries T h h')).trans (stub_rec h'.ok.apart))⟩
theorem Twin.cls : (Hashed.cls Z.S.p Z.S.D).G = (Hashed.cls Z'.S.p Z'.S.D).G := by
  have e := t.root T h h'
  have e1 : (Hashed.cls Z.S.p (rec' Z)).G = _ := cls_moved_eq h.ok.apart keeps_leaf digest_leaf
  have e2 : (Hashed.cls Z'.S.p (rec' Z')).G = _ := cls_moved_eq h'.ok.apart keeps_leaf digest_leaf
  rw [← e1, ← e2]
  simp only [Hashed.cls, e, t.p]
theorem Twin.hash (x) (n : ¬ Test x) : Z.S.h x = Z'.S.h x := by
  have v {p : Game.Setup L} : ¬ Veiled p x := by cases x <;> first | exact id | exact (n trivial).elim
  rw [← h.open' x v, ← h'.open' x v, t.g]
theorem Twin.passes {k y} (e : Z.S.l[k]? = some y) (a : Z.S.Passes (Z.σ k) y) : Z'.S.Passes (Z'.σ k) y := fun pid b x n r c => by
  obtain ⟨x', b', hA, -, g, c'⟩ := t.symm.acts T h' h ⟨t.l ▸ e, n, r⟩ (by rintro s l y rfl; exact c)
  exact g.2 (a pid b' x' hA.2.1 hA.2.2 (c'.1 c))
end Gyre.Async.Hashed.Follow.Mir
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Hashed.Follow.Mir Classical
theorem fixed_of {L : Type} [Field L] [Algebra Fq L] (T : Tracks L) : Fixed L := by
  intro I Z Z' h h' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have t : Twin Z Z' := ⟨e1, e2, h.hash.symm.trans h'.hash, e3, e4, e5, e6, e7, e8, e9, e10⟩
  have c := t.cls T h h'
  refine ⟨by rw [Scene.q, Scene.q, sts_congr c, e1], ?_, funext fun y => ?_, fun x hx => ?_⟩
  · rw [Scene.acts, Scene.acts, List.take_length, List.take_length, ← e3]
    refine List.filterMap_congr fun ⟨y, k⟩ hy => ?_
    have e : Z.S.l[k]? = some y := List.mem_zipIdx_iff_getElem?.1 hy
    have hk : k ≤ Z.n := (List.getElem?_eq_some_iff.1 e).1.le
    refine if_congr ⟨t.passes T h h' e, t.symm.passes T h' h (e3 ▸ e)⟩ ?_ rfl
    rw [lift_eq (T I Z h).1 hk, lift_eq (T I Z' h').1 (t.n ▸ hk), liftS_congr (t.agree T h h'), t.state T h h' hk, e1]
  · have e : Z.S.e = Z'.S.e := by
      rw [e_eq, e_eq, ← eOf_state Z.sh, ← eOf_state Z'.sh (Z'.S.at' _).1]
      exact congrArg eOf ((t.state T h h' le_rfl).trans (congrArg Z'.σ' t.n))
    rw [υN_eq, υN_eq, muls_congr (t.hash T h h'), e]
    suffices k : mulAt Z.S.p (cls Z.S.p Z.S.D) Z'.S.e y = mulAt Z'.S.p (cls Z'.S.p Z'.S.D) Z'.S.e y by
      unfold inField
      simp only [k]
    simp only [mulAt, sts_congr c, Opening.cls_vec_eq tabled, MulCall.mk.injEq, Proof.mk.injEq, true_and, and_true]
    refine List.ext_getElem (by simp) fun k _ _ => ?_
    simp only [List.getElem_mapIdx, ← e1]
    split_ifs with n
    · rfl
    · rw [t.vec T h h' n]
  · have k : calls Z.S.h Z.S.τ (place (cls Z.S.p Z.S.D) x) = calls Z'.S.h Z'.S.τ (place (cls Z'.S.p Z'.S.D) x) := by
      cases x <;> first | exact hx.elim | (simp only [place, hd_congr c, dg_congr c, check_congr c]
                                           exact calls_congr (t.hash T h h') trivial)
    rw [τN_chain hx, τN_chain hx]
    unfold inField
    simp only [k]
end Gyre.Async.Hashed
