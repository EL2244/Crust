import Gyre.Async.Proof.Digests.Inst
import Gyre.Async.Proof.Digests.StepHere
import Gyre.Async.Proof.Keys.AgreeDealNear
import Gyre.Async.Quantum.Proof.Hashed.FollowMem
import Gyre.Async.Quantum.Proof.Hashed.FollowPlan
import Gyre.Async.Quantum.Proof.Hashed.Local
open Gyre.Async.Coupling Gyre.Async.Dealing Gyre.Async.Digests Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow.Mir
open Gyre.Async Gyre.Async.Rename Gyre.Async.Rename.Alg Gyre.Async.Both Gyre.Async.Ctx
section
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
def keyIn : Pay P A → Option (List A) | .deal _ k _ => some k | _ => none
theorem got_other : ∀ σ, c.From .none σ → ∀ x ∈ σ.procs, ∀ s h y, .got s h y ∈ x.mem → (keyIn y).isSome →
    ∃ l sh, l ≠ h ∧ .joined s l sh ∈ x.mem := by
  refine Basic.reach_inductF c .none (fun _ hs x hx => by simp [hs.1] at hx) ?_
  intro σ σ' act _ hs h x' hx' s i y hg hk
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
  have up {x : Proc P A} (hx : σ.procs[a]? = some x) : ∀ z ∈ x.mem, z ∈ x'.mem := by
    obtain ⟨x1, hx1, hl⟩ := Basic.step_later h hx
    rw [ha] at hx1
    cases hx1
    exact hl.mem
  have take {x : Proc P A} {au q m} (hx : σ.procs[a]? = some x) (hg : .got s i y ∈ c.take .none au x q m) :
      ∃ l sh, l ≠ i ∧ .joined s l sh ∈ x'.mem := by
    obtain ⟨-, -, -, -, -, ⟨z, hz, -, hne⟩, -⟩ := Basic.take_got hg
    exact ⟨z.1, z.2, hne.symm, up hx _ (Basic.live_some hz).2⟩
  rcases Basic.mem_origin h ha hg with ⟨x, hx, hg⟩ | ⟨x, fs, hx, hA, hg⟩
  · obtain ⟨l, sh, h1, h2⟩ := hs x (List.mem_of_getElem? hx) _ _ _ hg hk
    exact ⟨l, sh, h1, up hx _ h2⟩
  · have hx0 := (Basic.running_some.1 hx).1
    cases act with
    | loc a0 b =>
      obtain ⟨_, r, hr, rfl⟩ := hA
      have hk' := Basic.act_kinds hr _ hg
      cases y <;> simp only [keyIn, Option.isSome_none, Bool.false_eq_true] at hk <;>
        rcases b with a | a | a | a | _ | _ | _ | _ <;> (try cases a) <;>
        simp [Basic.factKind, Basic.payKind, Basic.actKinds, Basic.dealKinds, Basic.calcKinds, Basic.outKinds] at hk'
    | arrive a0 idx =>
      obtain ⟨rfl, m, -, -, rfl⟩ := hA
      exact take hx0 hg
    | inject a0 q m =>
      obtain ⟨rfl, -, rfl⟩ := hA
      exact take hx0 hg
    | approve a0 t =>
      obtain ⟨_, _, rfl⟩ := hA
      simp at hg
    | start => exact hA.elim
    | stop => exact hA.elim
    | read => exact hA.elim
theorem made_len (hG : c.Good) {σ} (hr : c.Reachable .none σ) {w} (hw : w ∈ σ.procs) {s l y k} (hl : l ∈ s.positions)
    (hm : .made s l y ∈ w.mem) (hk : keyIn y = some k) : k.length = s.f + 1 := by
  have := (Dealing.inv_reach hG hr).facts w hw _ hm
  cases y <;> simp only [keyIn, Option.some.injEq, reduceCtorEq] at hk
  subst hk
  obtain ⟨j, sh, keys, -, h2, rfl, -⟩ := this
  exact Alg.keyOf_len (keysOk_reach c σ hr w hw _ h2) hl
theorem got_len (hG : c.Good) {σ} (hr : c.Reachable .none σ) {x} (hx : x ∈ σ.procs) {s h y k} (hg : .got s h y ∈ x.mem)
    (hk : keyIn y = some k) (hh : c.honest s h = true) : k.length = s.f + 1 := by
  have hI := Dealing.inv_reach hG hr
  rcases Basic.frame_source c hr hx hg (by rintro rfl; cases hk) hh with ⟨sh, hj⟩ | ⟨w, hw, -, -, l, sh, hl, hm⟩
  · obtain ⟨l, sh', hne, hl⟩ := got_other σ (reach_from hr) x hx s h y hg (by rw [hk]; rfl)
    exact absurd ((hI.once x hx).2 _ _ _ _ _ hl hj).1 hne
  · exact made_len hG hr hw (party_position (hI.facts x hx _ hl).1) hm hk
theorem keyIn_open (O : Opn P A) (s src) (y : Pay P A) : keyIn (O.pay s src y) = keyIn y := by cases y <;> rfl
theorem got_pos (hG : c.Good) {σ} (hr : c.Reachable .none σ) {x} (hx : x ∈ σ.procs) {s h y} (hg : .got s h y ∈ x.mem) : h ≠ 0 := by
  have k {q} (e : s.party h = some q) : h ≠ 0 := by have := (mem_positions.1 (party_position e)).1; omega
  rcases Basic.gotFrom_reach c σ hr x hx s h _ hg with ⟨sh, hj⟩ | ⟨q, hq, -⟩ | ⟨w, -, hw, -⟩
  exacts [k ((Dealing.inv_reach hG hr).facts x hx _ hj).1, k hq, k hw]
theorem own_complaint : ∀ σ, c.From .none σ → ∀ x ∈ σ.procs, ∀ s h i b lvs, .got s h (.complaint i b lvs) ∈ x.mem →
    (∃ l sh, l ≠ h ∧ .joined s l sh ∈ x.mem) ∨ (∃ q, .failed s b i q ∈ x.mem) ∧ ∀ lf ∈ lvs, lf.sid = s ∧ lf.i = i := by
  refine Basic.reach_inductF c .none (fun _ hs x hx => by simp [hs.1] at hx) ?_
  intro σ σ' act _ hs h x' hx' s j i b lvs hg
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
  have up {x : Proc P A} (hx : σ.procs[a]? = some x) : ∀ z ∈ x.mem, z ∈ x'.mem := by
    obtain ⟨x1, hx1, hl⟩ := Basic.step_later h hx
    rw [ha] at hx1
    cases hx1
    exact hl.mem
  have take {x : Proc P A} {au q m} (hx : σ.procs[a]? = some x) (hg : .got s j (.complaint i b lvs) ∈ c.take .none au x q m) :
      ∃ l sh, l ≠ j ∧ .joined s l sh ∈ x'.mem := by
    obtain ⟨-, -, -, -, -, ⟨z, hz, -, hne⟩, -⟩ := Basic.take_got hg
    exact ⟨z.1, z.2, hne.symm, up hx _ (Basic.live_some hz).2⟩
  rcases Basic.mem_origin h ha hg with ⟨x, hx, hg⟩ | ⟨x, fs, hx, hA, hg⟩
  · exact (hs x (List.mem_of_getElem? hx) _ _ _ _ _ hg).imp (fun ⟨l, sh, h1, h2⟩ => ⟨l, sh, h1, up hx _ h2⟩)
      fun ⟨⟨q, h1⟩, h2⟩ => ⟨⟨q, up hx _ h1⟩, h2⟩
  · have hx0 := (Basic.running_some.1 hx).1
    cases act with
    | loc a0 b' =>
      obtain ⟨rfl, r, hr, rfl⟩ := hA
      have hk' := Basic.act_kinds hr _ hg
      have hf := hg
      have e : ∃ s' n i' hs, b' = .deal (.rebuild s' n i' hs) := by
        rcases b' with a | a | a | a | _ | _ | _ | _ <;> (try cases a) <;> first | exact ⟨_, _, _, _, rfl⟩ |
          simp [Basic.factKind, Basic.payKind, Basic.actKinds, Basic.dealKinds, Basic.calcKinds, Basic.outKinds] at hk'
      obtain ⟨s', n, i', hs', rfl⟩ := e
      obtain ⟨x₁, r₁, e1, e2, rfl⟩ := Basic.step_loc h
      obtain rfl := Option.some.inj (hx.symm.trans e1)
      obtain rfl := Option.some.inj (hr.symm.trans e2)
      obtain rfl := Option.some.inj ((Basic.add_self r hx).symm.trans ha)
      simp only [Ctx.act, Ctx.actDealing, Ctx.actRebuild, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Faults.none,
        Bool.false_or, Bool.false_eq_true, if_false, List.append_nil, Bool.and_eq_true] at hr
      obtain ⟨y, -, H, -, q, -, ⟨⟨-, hok⟩, -⟩, hr⟩ := hr
      split at hr <;> cases hr
      · simp at hf
      obtain ⟨l, -, e⟩ := List.mem_map.1 ((List.mem_cons.1 hf).resolve_left nofun)
      unfold toPosition at e
      split at e <;> cases e
      exact .inr ⟨⟨q, List.mem_append_left _ List.mem_cons_self⟩, fun lf hl =>
        let n := leafOk_names ((Dealing.leavesOk_spec hok).2.2 lf hl); ⟨n.1, n.2.2.1⟩⟩
    | arrive a0 idx =>
      obtain ⟨rfl, m, -, -, rfl⟩ := hA
      exact .inl (take hx0 hg)
    | inject a0 q m =>
      obtain ⟨rfl, -, rfl⟩ := hA
      exact .inl (take hx0 hg)
    | approve a0 t =>
      obtain ⟨_, _, rfl⟩ := hA
      simp at hg
    | start => exact hA.elim
    | stop => exact hA.elim
    | read => exact hA.elim
theorem got_complaint (hG : c.Good) {σ} (hr : c.Reachable .none σ) {x} (hx : x ∈ σ.procs) {s h i b lvs}
    (hg : .got s h (.complaint i b lvs) ∈ x.mem) (hh : c.honest s h = true) :
    c.honest s i = false ∧ ∀ lf ∈ lvs, lf.sid = s ∧ lf.i = i := by
  have hI := Dealing.inv_reach hG hr
  have hO : Dealing.OneHeld c := c.always_oneDecision hG
  rcases Basic.frame_source c hr hx hg nofun hh with ⟨sh, hj⟩ | ⟨w, hw, -, -, l, sh, -, hm⟩
  · rcases own_complaint σ (reach_from hr) x hx _ _ _ _ _ hg with ⟨l, sh', hne, hl⟩ | ⟨⟨q, hq⟩, k⟩
    · exact absurd ((hI.once x hx).2 _ _ _ _ _ hl hj).1 hne
    · exact ⟨Dealing.not_honest (hI.facts x hx _ hq).2 ((hI.facts x hx _ hq).1 hO), k⟩
  · exact ⟨(hI.facts w hw _ hm).1 hO, (hI.facts w hw _ hm).2⟩
structure Same (c c' : Ctx K A P) : Prop where
  (weighs : c'.weighs = c.weighs) (itemVals : c'.itemVals = c.itemVals) (sliceOk : c'.sliceOk = c.sliceOk)
  (total : c'.total = c.total) (itemAt : c'.itemAt = c.itemAt)
structure Lay (c c' : Ctx K A P) : Prop where
  (I : c'.I = c.I) (nmask : c'.nmask = c.nmask) (rows : c'.circ.rows = c.circ.rows)
theorem Lay.all {c' : Ctx K A P} (h : Lay c c') : c'.mkRoot = c.mkRoot ∧ c'.itemVals = c.itemVals ∧
    c'.sliceOk = c.sliceOk ∧ c'.total = c.total ∧ c'.itemAt = c.itemAt := by
  obtain ⟨h1, h2, h3⟩ := h
  cases c' with | mk I cor line tag nmask pad strm colW coefW b1 b2 masked forms digestW cM cF weight mM mF circ =>
  cases circ
  simp only at h1 h2 h3
  subst h1 h2 h3
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Lay.of_rel {c' : Ctx K A P} {O : Opn P A} (h : O.Rel c c') : Lay c c' := by
  rw [h.same]
  exact ⟨rfl, rfl, rfl⟩
theorem keyFrom_of {c' : Ctx K A P} (h : c'.I = c.I) : c'.keyFrom = c.keyFrom := by
  funext s lvs
  simp only [Ctx.keyFrom, h]
theorem bareOf_names (z : Leaf P A) : (bareOf z).sid = z.sid ∧ (bareOf z).i = z.i ∧ (bareOf z).l = z.l ∧
    (bareOf z).part = z.part := by
  unfold bareOf
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem stub_off (T : Sh K A P) {ex z} (h : ex = true → ¬ T.m.At z.sid z.i z.l) : T.stub ex z = z := by
  obtain ⟨a, b, d, e⟩ := bareOf_names z
  have k : T.m.whole ex (bareOf z) = bareOf z := by
    cases ex
    exacts [rfl, Alg.leaf_other (by rw [a, b, d]; exact h rfl)]
  rw [Sh.stub, k, e]
variable (m : Mv K A P)
theorem whole_l (ex : Bool) (lf : Leaf P A) : (m.whole ex lf).l = lf.l := (congrArg Leaf.l (whole_names m ex lf) :)
theorem whole_h (ex : Bool) (lf : Leaf P A) : (m.whole ex lf).h = lf.h := (congrArg Leaf.h (whole_names m ex lf) :)
theorem whole_of {ex : Bool} {lf : Leaf P A} (h : ex = false → m.leaf lf = lf) : m.whole ex lf = m.leaf lf := by
  cases ex
  exacts [(h rfl).symm, rfl]
end

open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Game
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z : Pairing I}
theorem inj (B : Z.Base) : Keep.Inj Z.S.O := Keep.inj_of B.lifted.rel
theorem rel (B : Z.Base) : Rename.Rel Z.sh.m (second Z.S.q Z.S.t) := Digests.rel B.lifted.blind
theorem own_I (σ circ) : (Z.own σ circ).I = nodes := rfl
theorem mid_nodes : Z.S.mid.I = nodes := rfl
theorem own_lay (σ) {circ} (h : circ.rows = (Z.S.p.circuit Z.S.u Z.S.H).rows) : Lay Z.S.mid (Z.own σ circ) :=
  ⟨(own_I σ circ).trans mid_nodes.symm, (Eq.refl masks : (Z.own σ circ).nmask = masks).trans
    (Eq.refl masks : Z.S.mid.nmask = masks).symm, (congrArg Circ.rows (Eq.refl circ : (Z.own σ circ).circ = circ)).trans
      (h.trans (congrArg Circ.rows (Eq.refl _ : Z.S.mid.circ = Z.S.p.circuit Z.S.u Z.S.H)).symm)⟩
theorem rec_rows (m : Rec L) (u c s y a b) : (m.circ u c s y a b).rows = c.circ.rows := rfl
theorem circ_rows (m σ x b) : (Z.circ m σ x b).rows = (Z.S.p.circuit Z.S.u Z.S.H).rows := by
  cases b
  case arith => exact (rec_rows ..).trans (congrArg Circ.rows (Eq.refl (Z.S.p.circuit Z.S.u Z.S.H)))
  all_goals rfl
theorem own_mkRoot (σ) : (Z.own σ (Z.S.p.circuit Z.S.u Z.S.H)).mkRoot = Z.S.mid.mkRoot := (own_lay σ rfl).all.1
theorem m_mkRoot (B : Z.Base) : Z.sh.m.c.mkRoot = Z.S.mid.mkRoot := (Lay.of_rel B.lifted.rel).all.1
theorem own_keyFrom (σ circ) : (Z.own σ circ).keyFrom = (second Z.S.q Z.S.t).keyFrom :=
  keyFrom_of ((own_I σ circ).trans (Eq.refl nodes : (second Z.S.q Z.S.t).I = nodes).symm)
theorem m_keyFrom : Z.sh.m.c.keyFrom = Z.S.mid.keyFrom :=
  keyFrom_of ((Eq.refl nodes : Z.sh.m.c.I = nodes).trans mid_nodes.symm)
theorem own_itemVals (σ) : (Z.own σ (Z.S.p.circuit Z.S.u Z.S.H)).itemVals = Z.S.mid.itemVals := (own_lay σ rfl).all.2.1
theorem calls_zero {p : Game.Setup L} {h g : In (V L) → Ans L} (e : ∀ x, ¬ Veiled p x → g x = h x) (τ τ' s i H) :
    inField sidOf (calls g τ') (.deal s i 0 H) = inField sidOf (calls h τ) (.deal s i 0 H) := by
  unfold inField
  simp only [calls, if_true, e (.deal ..) id]
def colsOn (τ : Place (V L) → V L) (rows : Sd L → List Shape → ℕ) (s : Sd L) (i : ℕ) (prev : List Shape) (N : List ℕ)
    (ro : List (List (Leaf ℕ (V L)))) : ℕ → V L →ₗ[Fq] V L :=
  colWeight (fun b => diag (nth (τ (.deal s i 0 ⟨prev, N, ro, [], []⟩)) (28 + b)))
    (1 + (rows s prev + masks s prev + s.f) / (s.f + 1))
theorem own_colW (B : Z.Base) (σ) {circ} (h : circ.rows = (Z.S.p.circuit Z.S.u Z.S.H).rows) :
    (Z.own σ circ).colW = Z.S.mid.colW := by
  have e1 : (Z.own σ circ).colW = colsOn (inField sidOf (calls Z.g Z.τ)) circ.rows := rfl
  have e2 : Z.S.mid.colW = colsOn (inField sidOf (calls Z.S.h Z.S.τ)) (Z.S.p.circuit Z.S.u Z.S.H).rows := rfl
  rw [e1, e2, h]
  funext s i prev N ro
  unfold colsOn
  rw [calls_zero B.ok.open']
theorem own_same (B : Z.Base) (σ m x b) : Same Z.S.mid (Z.own σ (Z.circ m σ x b)) := by
  have e := own_colW B σ (circ_rows m σ x b)
  obtain ⟨-, e1, e2, e3, e4⟩ := (own_lay σ (circ_rows m σ x b)).all
  refine ⟨?_, e1, e2, e3, e4⟩
  funext s i H
  simp only [Ctx.weighs, e]
attribute [local irreducible] own Scene.mid Setup.circuit
variable {k y pid x b}
theorem le_n (h : Z.Acts k y pid x b) : k < Z.n := (List.getElem?_eq_some_iff.1 h.1).1
theorem mem_procs (h : Z.Acts k y pid x b) : x ∈ (Z.σ k).procs := List.mem_of_getElem? (Basic.running_some.1 h.2.2).1
theorem position_live (B : Z.Base) (hx : x ∈ (Z.σ k).procs) {c : Ctx Fq (V L) ℕ} {s z} (h : c.live x s = some z) :
    Mv.position x.party s = z.1 := (Z.S.joined B.ok.ok.ok k x hx _ _ _ (Basic.live_some h).2).2.1
theorem frame_len (B : Z.Base) (hk : k ≤ Z.n) (hx : x ∈ (Z.σ k).procs) {s h nm y κ} (hf : x.frame s h nm = some y)
    (e : keyIn y = some κ) (hh : Z.sh.m.c.honest s h = true) : κ.length = s.f + 1 :=
  got_len B.lifted.good (B.lifted.reach k hk) (x := Z.S.O.proc x) (List.mem_map_of_mem hx) (y := Z.S.O.pay s h y)
    (List.mem_map_of_mem (f := Z.S.O.fact x.party) (Opening.frame_mem hf).1) ((keyIn_open _ _ _ _).trans e) hh
theorem root_key (B : Z.Base) {s : Sd L} {i prev N l κ} (h : Z.sh.m.At s i l → κ.length = s.f + 1) (item) :
    Z.S.mid.mkRoot s i prev N l (Z.sh.m.key s (prev.length + 1) i l κ) item =
      (Z.S.mid.mkRoot s i prev N l κ item).map Z.sh.m.leaf := by
  by_cases a : Z.sh.m.At s i l
  · rw [← m_mkRoot B, Alg.mkRoot_key (rel B) i prev N l (h a)]
  · rw [Alg.key_other a]
    refine ((List.map_congr_left fun lf hl => Alg.leaf_other ?_).trans (List.map_id _)).symm
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl; exact a
    · rw [List.mem_singleton.1 hl]; exact a
theorem frame_got (B : Z.Base) (hx : x ∈ (Z.σ k).procs) {s h nm y} (hf : x.frame s h nm = some y) :
    .got s h (Z.S.O.pay s h y) ∈ (Z.S.O.proc x).mem :=
  List.mem_map_of_mem (f := Z.S.O.fact x.party) (Opening.frame_mem hf).1

theorem tested_forward (c c' : Ctx Fq (V L) ℕ) (s n i l) : tested c' (Z.sh.proc x) (.deal (.forward s n i l)) =
    (tested c x (.deal (.forward s n i l))).map fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1,
      Z.sh.m.whole (Z.sh.m.c.honest s i) z.2.2.2.2) := by
  simp only [tested, firstHd_proc, frame_proc]
  rcases x.firstHd s n i with _ | H
  · rfl
  rcases x.frame s i (18, none, n, 0) with _ | y
  · rfl
  cases y <;> try rfl
  simp only [Option.bind_some, Option.map_some, Sh.pay, List.find?_map, Function.comp_def, whole_l]
  rcases List.find? _ _ with _ | lf <;> rfl
theorem tested_rebuild (c c' : Ctx Fq (V L) ℕ) (s n i hs) : tested c' (Z.sh.proc x) (.deal (.rebuild s n i hs)) =
    (tested c x (.deal (.rebuild s n i hs))).map fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1,
      Z.sh.m.whole (Z.sh.m.c.honest s z.2.2.2.2.h) z.2.2.2.2) := by
  simp only [tested, countedHere_proc, frame_proc, live_proc _ _ c c']
  rcases c.live x s with _ | z
  · rfl
  rcases countedHere .none x s n i with _ | H
  · rfl
  simp only [Option.map_some, Option.bind_some, Option.getD_some, List.map_map, Function.comp_def]
  refine .trans (congrArg _ ?_) (List.map_map (g := fun lf => (s, i, H, z.1, lf))
    (f := fun lf => Z.sh.m.whole (Z.sh.m.c.honest s lf.h) lf))
  rw [List.map_take, List.map_filterMap]
  congr 1
  refine List.filterMap_congr fun h _ => ?_
  rcases x.frame s h (3, none, n, i) with _ | y
  · rfl
  cases y <;> try rfl
  simp only [Option.map_some, Option.bind_some, Sh.pay, whole_h]
  split_ifs with e
  · subst e; rfl
  · rfl
theorem tested_relay (c c' : Ctx Fq (V L) ℕ) (s n i l hs) : tested c' (Z.sh.proc x) (.deal (.relay s n i l hs)) =
    (tested c x (.deal (.relay s n i l hs))).map fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1,
      Z.sh.m.whole (Z.sh.m.c.honest s z.2.2.2.1) z.2.2.2.2) := by
  simp only [tested, countedHere_proc, frame_proc]
  rcases countedHere .none x s n i with _ | H
  · rfl
  simp only [Option.map_some, Option.getD_some, List.map_filterMap]
  refine List.filterMap_congr fun h _ => ?_
  rcases x.frame s h (6, none, n, i) with _ | y
  · rfl
  cases y <;> rfl
theorem complaint_eq (B : Z.Base) (hk : k ≤ Z.n) (hx : x ∈ (Z.σ k).procs) (s n i H l) :
    complaintOf .none (Z.sh.proc x) s n i H l = complaintOf .none x s n i H l ∧
      ((complaintOf .none x s n i H l).isSome → ¬ Z.sh.m.At s i l) := by
  simp only [complaintOf, gateDeal_proc, frame_proc]
  rcases gateDeal .none x s n with _ | D
  · exact ⟨rfl, nofun⟩
  rcases e : x.frame s l (5, none, n, i) with _ | y
  · exact ⟨rfl, nofun⟩
  cases y <;> try exact ⟨rfl, nofun⟩
  rename_i i' n' zs
  obtain ⟨rfl, rfl⟩ : n' = n ∧ i' = i := by simpa [Pay.name] using (Opening.frame_mem e).2
  have g := fun hh => got_complaint B.lifted.good (B.lifted.reach k hk) (List.mem_map_of_mem hx) (frame_got B hx e) hh
  have no (a : Z.sh.m.At s i' l) : False := Bool.false_ne_true ((g a.2.2).1.symm.trans a.2.1)
  refine ⟨?_, fun _ => no⟩
  simp only [Option.bind_some, Option.map_some, Sh.pay]
  suffices e : zs.map (Z.sh.stub (Z.sh.m.c.honest s l)) = zs by rw [e]
  refine (List.map_congr_left (g := id) fun z hz => stub_off Z.sh fun hh a => ?_).trans (List.map_id zs)
  have := (g hh).2 _ (List.mem_map_of_mem hz)
  rw [open_names z] at this
  obtain ⟨a1, a2, -⟩ := bareOf_names z
  exact Bool.false_ne_true ((g hh).1.symm.trans (by rw [← this.1, ← this.2, a1, a2]; exact a.2.1))
end Gyre.Async.Hashed.Follow.Mir
