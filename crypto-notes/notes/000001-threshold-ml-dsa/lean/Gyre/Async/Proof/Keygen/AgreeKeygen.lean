import Gyre.Async.Proof.Fallback.ActsMem
import Gyre.Async.Proof.Keygen.Twin
import Gyre.Async.Proof.Signing.AgreeStep
import Gyre.Async.Proof.Signing.From
open Gyre.Async.Output
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Ag
open Gyre.Async.Base Gyre.Async.Both Classical
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c c' : Ctx K A P} {σ : State P A} {x : Proc P A} {s : Sid P A} {j run : ℕ} {sh : Share A} {st : Step}
variable {pub : Pub P A} {pt pt' : ℕ → Header P A → Val → A} {μ : Move₃ K A P}

theorem from_reach (h : c.Reachable .none σ) : c.From .none σ := by
  induction h with
  | refl => exact .refl ⟨rfl, rfl, nofun⟩
  | tail _ k ih => exact .tail ih k

def Marks (σ : State P A) (x : Proc P A) : Fact P A → Prop
  | .joined s .. => x.approvesTask s = true
  | .given q s _ => x.approvesTask s = true ∧ q ∈ s.committee.ps
  | .obj q b => σ.SignedBy q b
  | _ => True
omit [CommRing A] in
theorem approves_mono {x' : Proc P A} (h : ∀ y ∈ x.mem, y ∈ x'.mem) (k : x.approvesTask s = true) : x'.approvesTask s = true := by
  simp only [Proc.approvesTask, Proc.has, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k ⊢
  exact ⟨⟨h _ k.1.1, k.1.2.imp_right (h _)⟩, h _ k.2⟩
omit [CommRing A] in
theorem Marks.mono {σ' : State P A} (hs : ∀ q b, σ.SignedBy q b → σ'.SignedBy q b) {x' : Proc P A}
    (hx : ∀ y ∈ x.mem, y ∈ x'.mem) {f : Fact P A} (h : Marks σ x f) : Marks σ' x' f := by
  cases f with
  | joined => exact approves_mono hx h
  | given => exact ⟨approves_mono hx h.1, h.2⟩
  | obj => exact hs _ _ h
  | _ => trivial
omit [CommRing A] in
theorem marks_of_kind {f : Fact P A} (h : Basic.factKind f ≠ 2 ∧ Basic.factKind f ≠ 19 ∧ Basic.factKind f ≠ 21) : Marks σ x f := by
  cases f <;> first | trivial | simp [Basic.factKind] at h
theorem take_marks {q : P} {m : Msg P A} : ∀ f ∈ c.take .none (c.auth σ) x q m, Marks σ x f := by
  intro f hf
  cases m with
  | frame fr => rcases Basic.takeFrame_kinds f hf with ⟨H, rfl⟩ | rfl <;> trivial
  | give s j v =>
    obtain ⟨rfl, h1, h2⟩ := Output.takeGive_mem hf
    simp only [Faults.none, Bool.false_or, decide_eq_true_eq] at h1 h2
    exact ⟨h2, h1.2⟩
  | obj q' b => simp [Ctx.take] at hf
theorem marks (c : Ctx K A P) : ∀ σ, c.Reachable .none σ → ∀ (a : ℕ) x, σ.procs[a]? = some x → ∀ f ∈ x.mem, Marks σ x f := by
  refine Basic.reach_induct c .none (fun a x hx => by simp [State.init] at hx) ?_
  intro σ σ' act hσ ih hs a x' hx' f hf
  have hsig : ∀ q b, σ.SignedBy q b → σ'.SignedBy q b := fun _ _ => Basic.signedBy_step hs
  have later : ∀ {x : Proc P A}, σ.procs[a]? = some x → ∀ y ∈ x.mem, y ∈ x'.mem := fun hx y hy => by
    obtain ⟨x'', k1, k2⟩ := Basic.step_later hs hx
    rw [hx'] at k1
    cases k1
    exact k2.mem y hy
  rcases Basic.mem_origin hs hx' hf with ⟨x, hx, k⟩ | ⟨x, fs, hx, hA, k⟩
  · exact (ih a x hx f k).mono hsig (later hx)
  have hx0 := (Basic.running_some.1 hx).1
  cases act with
  | approve a0 t =>
    obtain ⟨-, -, rfl⟩ := hA
    rw [List.mem_singleton.1 k]
    trivial
  | loc a0 b =>
    obtain ⟨rfl, r, hr, rfl⟩ := hA
    have hk := Basic.act_kinds hr _ k
    by_cases h19 : Basic.factKind f ≠ 2 ∧ Basic.factKind f ≠ 19 ∧ Basic.factKind f ≠ 21
    · exact marks_of_kind h19
    obtain ⟨x0, r0, k1, k2, e⟩ := Basic.step_loc hs
    rw [hx] at k1
    cases k1
    rw [hr] at k2
    cases k2
    have obj {s b} (h : Ctx.signObj x s b = some r) : Marks σ' x' f := by
      obtain rfl := Output.signObj_some h
      rw [List.mem_singleton.1 k, e]
      exact ⟨⟨a0, x.party, b⟩, by simp [State.add], rfl, rfl⟩
    rcases b with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | (⟨s, j⟩ | _ | s | s | _) | s | _ | _ | _ <;>
      try (exfalso; simp [Basic.actKinds, Basic.dealKinds, Basic.calcKinds, Basic.outKinds] at hk; omega)
    · obtain ⟨y, pub, q, hy, -, -, rfl⟩ := Output.actGive_some (show c.actGive Faults.none x s j = some r from hr)
      rcases List.mem_cons.1 k with rfl | k
      · trivial
      · split_ifs at k with hq
        · rw [List.mem_singleton.1 k, hq.1]
          have hj := (Basic.live_some hy).2
          obtain ⟨-, a1, a2⟩ := Output.party_spec ((Output.inv_reach c hσ).facts a0 x hx0 _ hj).1
          exact ⟨approves_mono (later hx0) (ih a0 x hx0 _ hj), a2 ▸ List.getElem_mem a1⟩
        · simp at k
    · obtain ⟨_, _, -, -, -, h⟩ := Output.actAck_some (show c.actAck Faults.none x s = some r from hr)
      exact obj h
    · obtain ⟨_, _, _, -, -, -, h⟩ := Output.actShow_some (show c.actEndorse Faults.none x s = some r from hr)
      exact obj h
    · obtain ⟨j, sh, -, -, -, -, h, -, rfl⟩ := Basic.actJoin_some (show c.actJoin Faults.none x s = some r from hr)
      rw [List.mem_singleton.1 k]
      exact approves_mono (later hx0) (by simpa [Faults.none] using h)
  | arrive a0 idx =>
    obtain ⟨-, m, -, -, rfl⟩ := hA
    exact (take_marks f k).mono hsig (later hx0)
  | inject a0 q m =>
    obtain ⟨-, -, rfl⟩ := hA
    exact (take_marks f k).mono hsig (later hx0)
  | _ => exact hA.elim
theorem marks_mem (h : c.Reachable .none σ) (hx : x ∈ σ.procs) {f} (hf : f ∈ x.mem) : Marks σ x f :=
  (List.mem_iff_getElem?.1 hx).elim fun a ha => marks c σ h a x ha f hf
theorem committee_ok (h : c.Reachable .none σ) (hx : x ∈ σ.procs) (ha : x.approvesTask s = true) :
    c.committeeOk s.committee = true ∧ (s.hd.kind ≠ .sign → c.committeeOk s.hd.target = true) := by
  obtain ⟨a, e⟩ := List.mem_iff_getElem?.1 hx
  have I := (Output.inv_reach c h).facts a x e
  simp only [Proc.approvesTask, Proc.has, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
  exact ⟨I _ ha.1.1, fun k => I _ (ha.1.2.resolve_left k)⟩
theorem decoded_used (h : c.Reachable .none σ) (hx : x ∈ σ.procs) {v} (hv : .decoded s v ∈ x.mem) :
    x.approvesTask s = true ∧ ∃ pub, σ.Had (.used s .give 1 pub) := by
  obtain ⟨a, e⟩ := List.mem_iff_getElem?.1 hx
  have I := Output.inv_reach c h
  obtain ⟨js, vec, h1, h2, -, -, h3⟩ := I.facts a x e _ hv
  obtain ⟨n1, n2⟩ := Dealing.memberSet_spec.1 h1
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_length_pos (l := js) (by omega)
  obtain ⟨q0, g0, -, k0, -⟩ := h3 i0 hi0
  have ha := (marks_mem h hx k0).1
  obtain ⟨i, hi, hh⟩ := Opening.exists_honest c (committee_ok h hx ha).1 (js := js) (by
    simp only [positionSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨n1, fun l hl => Dealing.members_bounds (n2 l hl)⟩) h2
  obtain ⟨q, g, k1, k2, -⟩ := h3 i hi
  obtain ⟨-, j, -, k3⟩ := I.facts a x e _ k2
  simp only [Ctx.honest, k1, Option.any_some, Bool.not_eq_eq_eq_not, Bool.not_true] at hh
  obtain ⟨y, hy, -, k4⟩ := k3.resolve_left (by simp [hh])
  obtain ⟨z, hz, -, k5⟩ := I.net y hy
  rw [show y.x = (y.x.1, .give s j g) from Prod.ext rfl k4] at k5
  obtain ⟨-, _, _, pub, _, -, k6, -⟩ := k5
  exact ⟨ha, pub, z, List.mem_of_getElem? hz, k6⟩

omit [CommRing A] [DecidableEq A] [DecidableEq P] in
theorem find_congr {α β : Type} {f : α → Option β} {g h : α → α} (e : ∀ y, f (g y) = f (h y)) (l : List α) :
    (l.map g).findSome? f = (l.map h).findSome? f := by
  simp only [List.findSome?_map]
  exact congrArg (List.findSome? · l) (funext e)
theorem ptsOn_proc : (μ.proc x).ptsOn = (μ.toMove₂.proc x).ptsOn := by
  funext s i H; exact find_congr (fun y => by cases y <;> rfl) _
theorem joinedAt_proc : (μ.proc x).joinedAt = (μ.toMove₂.proc x).joinedAt := by
  funext s; exact find_congr (fun y => by cases y <;> rfl) _
theorem heldDec_proc : (μ.proc x).heldDec = x.heldDec := by
  rw [← μ.toMove₂.heldDec_proc x]; funext s k; exact find_congr (fun y => by cases y <;> rfl) _
theorem myPt_proc : c.myPt (μ.proc x) = c.myPt (μ.toMove₂.proc x) := by
  funext s i H v; simp only [Ctx.myPt, ptsOn_proc]
theorem gateDeal_proc {D} (h : x.heldDec s (.deal 1) = some (.deal s 1 D)) : Ctx.gateDeal .none (μ.proc x) s 1 = some D := by
  simp [Ctx.gateDeal, Ctx.gateDec, heldDec_proc, h, Faults.none]
theorem position_proc (hl : c.live x s = some (j, sh)) : (((μ.proc x).joinedAt s).map Prod.fst).getD 0 = j := by
  rw [joinedAt_proc]
  exact (congrFun (Move₂.position_proc μ.toMove₂ x) s).trans (Move.position_live x c hl)

abbrev lift (c c' : Ctx K A P) : Ctx K A P :=
  { c with circ := { c.circ with bits := c'.circ.bits, omega := c'.circ.omega, tee := c'.circ.tee } }
theorem lift_wires : (lift c c').wires .none s pub pt = c.wires .none s pub pt := by
  show (lift c c').wire .none s (c.shapes .none s pub.deals) _ pt = c.wire .none s _ _ pt
  funext w
  cases w with
  | a b r g => rw [Values.wire_a, Values.wire_a]; rfl
  | key k =>
    by_cases hk : k < s.chunks
    · rw [Values.wire_key hk, Values.wire_key hk]
    · rw [Values.wire_key_none (Nat.le_of_not_lt hk), Values.wire_key_none (Nat.le_of_not_lt hk)]
  | pk k ps =>
    rw [Values.wire_pk, Values.wire_pk]
    simp only [Ctx.fill, Values.wire_a]
    rfl
theorem wires₃ (h : Same₃ c c') : c'.wires .none s pub pt = c.wires .none s pub pt := (same_wires h _ _).trans lift_wires
theorem myPt₃ (h : Same₃ c c') : c'.myPt = c.myPt := same_myPt (c := lift c c') h
theorem shapeOn₃ (h : Same₃ c c') : c'.shapeOn .none s = c.shapeOn .none s := same_shapeOn (c := lift c c') h
theorem rows₃ (h : Same₃ c c') : c'.circ.rows = c.circ.rows := by obtain ⟨d, e⟩ := Same.eq h; rw [e]; rfl
theorem lift_mul {k} : (lift c c').stepVals .none s pub (.pre k) pt = c.stepVals .none s pub (.pre k) pt := by
  simp only [Ctx.stepVals, lift_wires]; rfl
theorem lift_proof {k} (salts) : (lift c c').proofOn .none s pub (.pre k) j pt salts = c.proofOn .none s pub (.pre k) j pt salts := by
  simp only [Ctx.proofOn, Ctx.colsOn, Ctx.masksOn, lift_wires, lift_mul]; rfl
theorem lift_vals (hst : (∃ k, st = .pre k) ∨ st.attemptNo ≠ none) :
    (lift c c').stepVals .none s pub st pt = c.stepVals .none s pub st pt := by
  cases st with
  | pre k => exact lift_mul
  | w r | psi r | lam r => simp only [Ctx.stepVals, lift_wires]; rfl
  | _ => simp [Step.attemptNo] at hst
theorem open_gap₃ (hs : Same₃ c c') (h1 : pub.deals = [pub.deal]) (hst : (∃ k, st = .pre k) ∨ st.attemptNo ≠ none)
    (hm : c.modeOn .none s pub st ≠ .mul) {a : K} {want : ℕ → A} {y : Wire → A} {pj p0 d : ℕ → Header P A → Val → A}
    (hf : c'.circ.forms s (c.shapeOn .none s pub) (formMsg pub st) pub.vals st =
      (c.circ.forms s (c.shapeOn .none s pub) (formMsg pub st) pub.vals st).zipIdx.map fun (φ, u) =>
        ⟨φ.lin, φ.cst + a • (want u - φ.ev y)⟩)
    (hy : y = c.wires .none s pub p0 + c.wires .none s pub d)
    (hw : ∀ u (h : u < (c.stepVals .none s pub st p0).length), (c.stepVals .none s pub st p0)[u] = want u)
    (h : c.wires .none s pub pt = c.wires .none s pub pj)
    (h' : c.wires .none s pub pt' = c.wires .none s pub fun i H v => pj i H v + a • d i H v) :
    c'.stepVals .none s pub st pt' = c.stepVals .none s pub st pt := by
  rw [← lift_vals (c := c) (c' := c') (pt := pt) hst]
  refine open_gap (c := lift c c') hs h1 hst hm (p0 := p0) (pj := pj) (d := d) hf ?_ ?_ ?_ ?_
  · rw [lift_wires, wires_lin, one_smul, hy]
  · simp only [lift_vals hst]; exact hw
  · exact lift_wires.trans (h.trans lift_wires.symm)
  · exact lift_wires.trans (h'.trans lift_wires.symm)
theorem presc_one (h : c.UsedPrescribed .none σ) (hu : σ.Had (.used s st run pub)) (hm : ∀ k, st ≠ .pre k) :
    run = 1 ∧ c.Prescribed .none σ s st pub :=
  (h _ _ _ _ hu).resolve_right fun k => by
    have := k.2.1.2
    cases st <;> first | cases this | exact absurd rfl (hm _)
theorem formMsg_eq (hp : c.Prescribed .none σ s st pub) : formMsg pub st = pub.msg := by
  cases st <;> first | rfl | skip
  simp [formMsg, Pub.msg, Opening.msgs_nil hp.2.1 rfl]
theorem vals_wires (hw : c.wires .none s pub pt' = c.wires .none s pub pt) :
    c.stepVals .none s pub st pt' = c.stepVals .none s pub st pt := by simp only [Ctx.stepVals, hw]
theorem newChunk_congr (h1 : c'.circ.secret = c.circ.secret) (h2 : c'.circ.coef = c.circ.coef) (h3 : c'.circ.bits = c.circ.bits) :
    c'.newChunk = c.newChunk := by
  funext s η vals y k j; simp only [Ctx.newChunk, Ctx.newVal, Ctx.coefWire, h1, h2, h3]
theorem comsVals_congr (h : c'.newChunk = c.newChunk) (h1 : c'.b1 = c.b1) (h2 : c'.b2 = c.b2) :
    c'.comsVals .none = c.comsVals .none := by
  have e : c'.com = c.com := by funext y; simp only [Ctx.com, h1, h2]
  funext s η vals acks y
  simp only [Ctx.comsVals, Ctx.shareWires_none, Ctx.newShare, h, e, Faults.none, Bool.false_and, Bool.false_eq_true, if_false]
theorem giveVals_eq : c.giveVals .none s pub j pt =
    (List.range s.chunks').map fun k => c.newChunk s (c.shapeOn .none s pub) pub.vals (c.wires .none s pub pt) k j := rfl
theorem vals_coms : c.stepVals .none s pub .coms pt =
    c.comsVals .none s (c.shapeOn .none s pub) pub.vals (pub.acks.getD []) (c.wires .none s pub pt) := rfl
theorem vals_rho : c.stepVals .none s pub .rho pt = c.circ.omega.map fun φ => φ.ev fun k => c.wires .none s pub pt (.key k) := rfl
theorem vals_pub : c.stepVals .none s pub .pub pt =
    (c.circ.tee (valsAt pub.vals .rho)).map fun φ => φ.ev fun k => c.wires .none s pub pt (.key k) := rfl
theorem add_range {n : ℕ} {a : K} {v w : ℕ → A × A} (h : ∀ k < n, w k = v k + a • μ.Γ s j k) :
    (List.range n).map w = μ.add s j a ((List.range n).map v) := by
  refine List.ext_getElem (by simp [Move₃.add]) fun k h1 _ => ?_
  simp only [Move₃.add, List.getElem_map, List.getElem_range, List.getElem_mapIdx]
  exact h k (by simpa using h1)
theorem encrypt_add {q r} {v : Share A} (h : ∀ k < v.length, c'.pad q s j r k = c.pad q s j r k - μ.Γ s j k) :
    c'.encryptShare q s j r (μ.add s j 1 v) = c.encryptShare q s j r v := by
  refine List.ext_getElem (by simp [Ctx.encryptShare, Move₃.add]) fun k _ h2 => ?_
  simp [Ctx.encryptShare, Move₃.add, h k (by simpa [Ctx.encryptShare] using h2)]
theorem position'_mem {q} (h : s.party' j = some q) : j ∈ s.positions' := by
  obtain ⟨h1, h2, -⟩ := Output.party_spec h
  simp only [Sid.positions', Sid.n', Committee.n, List.mem_range'_1]
  omega
theorem step_kind (hp : c.Prescribed .none σ s st pub) : (∃ k, st = .pre k) ∨ (st.attemptNo ≠ none ∧ s.hd.kind = .sign) ∨
    ((st = .coms ∨ st = .rho ∨ st = .pub ∨ st = .give) ∧ s.hd.kind ≠ .sign) := by
  have hs := hp.2.2.2.2.1
  rw [Ctx.hasStep_none, decide_eq_true_eq, Ctx.steps] at hs
  rcases hs with hs | ⟨rfl, hs⟩
  · rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hs
      exact .inl ⟨k, rfl⟩
    · refine .inr ?_
      cases hk : s.hd.kind <;> simp only [hk] at hs
      · obtain ⟨r, -, hs⟩ := List.mem_flatMap.1 hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> exact .inl ⟨nofun, rfl⟩
      · split_ifs at hs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs <;> exact .inr ⟨by tauto, nofun⟩
      · exact .inr ⟨.inl (List.mem_singleton.1 hs), nofun⟩
  · exact .inr (.inr ⟨by simp, hs⟩)
theorem decoded_true (hG : c.Good) (hB : c.BitsOk) (h : c.Reachable .none σ) (hN : c.NoLuck σ) (hx : x ∈ σ.procs) {v}
    (hj : positionIn s.hd.target x.party = some j) (hv : x.decodedAt s = some v) : j ∈ s.positions' ∧ binaryOpenings v = true ∧
    c.committeeOk s.committee = true ∧ ∃ pub, σ.Had (.used s .give 1 pub) ∧ pub.deals = [pub.deal] ∧
      v = c.giveVals .none s pub j (c.truePt s 0) := by
  have hm := Output.decodedAt_mem hv
  obtain ⟨j', pub, h1, h2, h3⟩ := (Top.decodedTrue c hG σ h hN).2.1 x hx s v hm
  obtain ⟨ha, pub', hu⟩ := decoded_used h hx hm
  obtain rfl := Opening.presc_unique hG (Top.oneDecision c hG σ h)
    (presc_one (Top.usedPrescribed c hG σ h hN) hu nofun).2 h2
  have hk : s.hd.kind ≠ .sign := by
    rcases step_kind h2 with ⟨_, k⟩ | ⟨k, -⟩ | ⟨-, k⟩
    · cases k
    · exact absurd rfl k
    · exact k
  obtain rfl : j' = j := Option.some.inj
    ((positionIn_of_party (committeeOk_spec c ((committee_ok h hx ha).2 hk)).1 h1).symm.trans hj)
  have e : pub'.deals = [pub'.deal] := by
    obtain ⟨D, e⟩ := List.length_eq_one_iff.1 h2.1
    simp [Pub.deal, e]
  refine ⟨position'_mem h1, ?_, (committee_ok h hx ha).1, pub', hu, e, h3⟩
  have := Output.bits_ok hG hB h2 (position'_mem h1)
  rw [h3, Ctx.giveVals, Ctx.shareWires_none, Opening.shapeOn_eq (Opening.presc_ne h2),
    wires_deals (pub := ⟨[pub'.deal], [], none, []⟩) e]
  exact this
end Gyre.Async.Coupling.Ag
