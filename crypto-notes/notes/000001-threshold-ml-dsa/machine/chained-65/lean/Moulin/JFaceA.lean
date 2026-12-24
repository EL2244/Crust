import Moulin.JFaceDef
/-! The public successor of a process, if all its secret tests pass. -/
namespace Threshold.Moulin
open E2E E2E.RO Fields MM Spec Classical
open MM.Share (groups)
noncomputable section

structure Pub where
  p : Party
  hd : E2E.Head
  i : Place
  name : Option Y
  nonce : Y
  keyed : List Place
  rid : Option Y
  rc : List Y
  th : Y
  round : Nat
  tr : List Common
  cs : Option (List Common)
  key : Option Key
  st : List FP
  unused : List Nat
  ph : List RPhase
  wh : List Fq
def blankPh (φ : RPhase) : RPhase := { φ with sent := .nil }
def pub (P : SP) : Pub := ⟨P.p, P.hd, P.i, P.name, P.nonce, P.cts.map (·.1), P.rid, P.rc, P.th, P.round, (P.t.tr P.i).map (·.com), P.cs,
  P.key, P.st, P.unused, P.phases.map blankPh, P.wh⟩
def Pub.sp (π : Pub) : SP :=
  { p := π.p, hd := π.hd, name := π.name, i := π.i, nonce := π.nonce, dk := [], cts := [], sv := [], share := .nil, pk := fun _ => []
    rid := π.rid, rc := π.rc, round := π.round, t := { RunSt.init with tr := fun _ => π.tr.map (⟨·, Reply.nil.prv⟩) }, cs := π.cs }
inductive Kd | quiet | msg (n : Option Nat) | sealed | report
  deriving DecidableEq
/-- The successor, the kind of the answer, and the key of the stored share. -/
abbrev Nxt := Pub × Kd × Option Key

variable (o : Ops) (U : Setup)
def comOf (y : Got) : Common := { y.1.x.com with aux := [y.2.2] }
def runNext (π : Pub) (rid : Y) (y : Got) : Nxt :=
  let R := U.par π.hd; let th := pubH o (.view π.th (comOf y))
  let tr := π.tr ++ [Spec.innerCom π.sp π.tr.length (comOf y) (Spec.innerWord o R π.sp rid π.tr.length (comOf y).word)]
  if π.tr.length + 1 = R.stop π.i ∧ R.keeps π.i then
    if π.hd.kind = .reshare then ({ π with th := th, tr := tr, cs := some tr, round := π.round + 1, key := π.hd.kh }, .sealed, π.hd.kh)
    else ({ π with th := th, tr := tr, cs := some tr, round := π.round + 1 }, .sealed, none)
  else ({ π with th := th, tr := tr, round := π.round + 1 }, .sealed, none)
def keyNext (π : Pub) (rid : Y) (cs : List Common) (y : Got) : Nxt :=
  let a := π.sp.at U; let c := comOf y; let th := pubH o (.view π.th c); let e := y.1.x.com.ents
  if 26 ≤ cs.length then (π, .report, none)
  else if cs.length = 22 then ({ π with th := th, cs := some (cs ++ [c]), round := π.round + 1 }, .sealed, none)
  else if cs.length = 23 then ({ π with th := th, round := π.round + 1, cs := some (cs ++ [{ c with word := .tie ((List.range 49).map
    fun l => tab 2816 fun n => (((o.ro (.pub (.tie rid (valV a.G e (12, 0)).p l))).byte n % 16 : Nat) : Int) - 8) }]) }, .sealed, none)
  else if cs.length = 24 then ({ π with th := th, cs := some (cs ++ [c]), round := π.round + 1 }, .sealed, none)
  else let ρ := rhoOf (valV a.G (cs.getD 23 .nil).ents (12, 0)).p
    let k : Key := ⟨ρ, moveT (o.E.xa ρ) (readLong ptQ a.f a.G (fun j => (e j).q) 1536) (dOf (cs.getD 22 .nil).sum)⟩
    ({ π with th := th, cs := some (cs ++ [bare c]), round := π.round + 1, key := some k }, .sealed, some k)
def batchNext (π : Pub) (cs : List Common) (y : Got) : Nxt :=
  let R := U.par π.hd; let a := π.sp.at U; let c := comOf y; let th := pubH o (.view π.th c)
  if cs.length = R.k + 7 then ({ π with th := th, cs := some (cs ++ [c]), round := π.round + 1 }, .sealed, none)
  else ({ π with th := th, cs := some (cs ++ [bare c]), st := readLong ptP a.f a.G (fun j => (y.1.x.com.ents j).p) 2816
                 wh := readLong ptQ a.f a.G (fun j => (y.1.x.com.ents j).q) (1536 * π.hd.K), unused := R.codes cs }, .quiet, none)
def stepNext (π : Pub) (y : Got) : Nxt :=
  match π.cs with
  | none => runNext o U π (π.rid.getD default) y
  | some cs => match π.hd.kind with
    | .keygen => keyNext o U π (π.rid.getD default) cs y
    | .batch => batchNext o U π cs y
    | .reshare => (π, .report, none)
def phaseNext (π : Pub) (cs : List Common) (k : Key) (t : Nat) (φ : RPhase) (x : RReply) : Nxt :=
  let a := π.sp.at U; let th := pubH o (.view φ.th (bare x.x.com)); let e := x.x.com.ents
  if φ.r = 1 then match evalH o.H (picksOf o.E (o.E.xa k.ρ) (U.par π.hd) cs π.wh φ.μ (valV a.G e (10, 0)).p φ.I) with
    | none => ({ π with ph := π.ph.set t { φ with over := true } }, .quiet, none)
    | some L => ({ π with ph := π.ph.set t { φ with th := th, r := φ.r + 1, picks := L } }, .msg none, none)
  else ({ π with ph := π.ph.set t { φ with r := 3 } }, .msg none, none)
def next (π : Pub) (e : Entry) (inp msg : Bytes) : Option Nxt :=
  let R := U.par π.hd; let pl := R.places
  match e with
  | .first => if π.rid.isSome then none else
      let nl := pl.map fun j => yAt inp (64 * pl.idxOf j); let rid := pubH o (.rid π.hd π.name nl)
      let rc := tab pl.length fun k => yAt inp (64 * pl.length + 1088 * π.keyed.length + 64 * k)
      some ({ π with rid := some rid, rc := rc, th := pubH o (.first rid nl rc), round := 2, tr := [] }, .msg none, none)
  | .step => ((stepPlan U π.sp).bind (·.read inp)).map (stepNext o U π)
  | .begin => match π.rid, π.cs, π.hd.kh, π.name with
    | some _, some cs, some k, some _ =>
      if inp.length % 2 = 0 ∧ msg.head? ≠ some 255 ∧ π.hd.kind = .batch ∧ cs.length = R.k + 9 ∧ Shape (codesOf inp) ∧
        ∀ t ∈ codesOf inp, t ∈ π.unused then
        some ({ π with unused := π.unused.filter (· ∉ codesOf inp), ph := π.ph ++ [{
          I := codesOf inp, M := msg, μ := evalH o.H (muProg k msg), th := pubH o (.view (pubH o (.sign π.th (codesOf inp) msg)) .nil) }] },
          .sealed, none) else none
    | _, _, _, _ => none
  | .phase => match π.cs, π.hd.kh, π.name, π.ph[inp.headD 255]? with
    | some cs, some k, some _, some φ => if φ.over ∨ 3 ≤ φ.r then none else
      ((phasePlan U π.sp φ).read inp.tail).map fun y => phaseNext o U π cs k (inp.headD 255) φ y.1
    | _, _, _, _ => none
  | .free => match π.ph[inp.headD 255]?, keyRead (inp.drop 2) with
    | some φ, some _ => let ph := π.ph.set (inp.headD 255) { φ with over := true }
      if φ.over then none else if 2 * (nonces φ.I).length ≤ inp.getD 1 0 then some ({ π with ph := ph }, .quiet, none)
      else if φ.r ≠ 3 then none
      else some ({ π with ph := ph, unused := returns (π.ph.flatMap (·.I)) π.unused φ.I (inp.getD 1 0) }, .msg none, none)
    | _, _ => none
  | .close => if π.rid.isSome ∧ π.cs = none ∧ inp = [] ∧ π.hd.kind = .batch ∧ π.tr.length < R.k + 6 then some (π, .sealed, none) else none
  | .handed => if π.rid.isSome then some (π, .quiet, none) else none
  | _ => none

def Is (P : SP) (e : Entry) : Kd → RAns K → Prop
  | .quiet, a => a = .quiet
  | .msg n, a => ∃ m tags extra, a = .msg m tags extra ∧ (∀ k, n = some k → m.ent.p.length = k) ∧ e ≠ .begin
  | .sealed, a => ∃ vt hh c, a = .sealed vt hh c ∧ c ≠ []
  | .report, a => ∃ k, P.key = some k ∧ a = .report P.p.1 P.th k P.name
/-- The call succeeds with the successor x. -/
structure Goes (P : SP) (e : Entry) (r : Res) (x : Nxt) : Prop where
  pub : pub r.2.1 = x.1
  ans : Is P e x.2.1 r.1
  file : r.2.2.map (·.key) = x.2.2
  dead : r.2.1.dead = decide (e = .close ∨ x.2.1 = .report)
  live : r.2.1.cs = none → r.2.1.t.dead P.i = false
  join : (r.2.1.t.join P.i).isSome
  seeds : r.2.1.seeds.length = if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then nPairs (U.par P.hd) else 0
  sums : r.2.1.psk.length = r.2.1.phases.length
theorem text_ne (m : Inner) (keys : List Bytes) (x : Big) : xorB (plain m keys) (x.take (plain m keys).length) ≠ [] := fun h => by
  have := congrArg List.length h
  simp [xorB, Big.take, tab, plain] at this
/-- The call ends the process. -/
def Dies (P : SP) (r : Res) : Prop := (r.1 = .quiet ∨ ∃ j, r.1 = .complaint j) ∧ r.2.2 = none ∧ (r.2.1 = { P with dead := true } ∨
  ∃ t, r.2.1 = { P with t := t } ∧ P.cs = none ∧ P.rid.isSome ∧ t.dead P.i = true ∧ t.join = P.t.join ∧ t.tr = P.t.tr)
end

variable {o : Ops} {U : Setup} {P : SP}
theorem ite_or {α : Type} (c : Prop) [Decidable c] (a b : α) : ite c a b = a ∨ ite c a b = b := by split; exact .inl rfl; exact .inr rfl
theorem dies_refuse (P : SP) (j : Option Place) : Dies P (refuse P j) := by
  refine ⟨?_, rfl, .inl rfl⟩
  cases j with
  | none => exact .inl rfl
  | some j => dsimp only [Spec.refuse]; split; exact .inr ⟨j, rfl⟩; exact .inl rfl
theorem receive_cases (x : RReply) (sum : Bytes) (rc : List Y) (k : Common → Y → Res) : receive o U P x sum rc k = refuse P ∨
    receive o U P x sum rc k = k { x.x.com with aux := [rc] } (pubH o (.view P.th { x.x.com with aux := [rc] })) := by
  unfold Spec.receive; dsimp only
  exact ite_or _ _ _
theorem judge_cases (a : At) (tags : List PTag) (nm : Tn) (pre : Prop) (ok : Place → Bool) (e : Place → Vec) (len : Nat × Nat)
    (k : (Place → Vec) → Res) : (∃ j, onOk P (a.judge tags nm pre ok e len) k = refuse P j) ∨ onOk P (a.judge tags nm pre ok e len) k = k e := by
  unfold At.judge
  split
  · exact .inl ⟨none, rfl⟩
  · split
    · exact .inl ⟨some _, rfl⟩
    · split
      · exact .inr rfl
      · exact .inl ⟨none, rfl⟩
theorem echo_cases (th : Y) (nm : Tn) (sent : Vec) (len : Nat × Nat) (x : RReply) (k : (Place → Vec) → Res) :
    (∃ j, Spec.echoIn o U P th nm sent len x k = refuse P j) ∨ Spec.echoIn o U P th nm sent len x k = k x.x.com.ents := by
  unfold Spec.echoIn; split
  · exact .inl ⟨none, rfl⟩
  · exact judge_cases ..
theorem spread_cases (th : Y) (nm : Tn) (sent : Vec) (x : RReply) (k : (Place → Vec) → Res) :
    (∃ j, Spec.spreadIn o U P th nm sent x k = refuse P j) ∨ ∃ e, Spec.spreadIn o U P th nm sent x k = k e := by
  unfold Spec.spreadIn; split
  · exact .inl ⟨none, rfl⟩
  · exact (judge_cases ..).imp id fun h => ⟨_, h⟩
attribute [local irreducible] Par.emit in
theorem reply_cases (R : Par) (ω : Om) {t : RunSt} {i : Place} {J : Join} (x : Reply) (hJ : t.join i = some J)
    (hn : ¬ (t.dead i = true ∨ R.stop i ≤ (t.tr i).length)) :
    (∃ a, (a = .quiet ∨ ∃ j, a = .complaint j) ∧ R.step ω t (.reply i x) = (a, { t with dead := E2E.upd t.dead i true })) ∨
      R.step ω t (.reply i x) = R.emit ω t J i (t.tr i ++ [x]) := by
  simp only [Par.step, hJ, if_neg hn]
  repeat' split
  all_goals first | exact .inr rfl | exact .inl ⟨_, .inl rfl, rfl⟩ | exact .inl ⟨_, .inr ⟨_, rfl⟩, rfl⟩
attribute [local irreducible] Par.send Par.newTags Par.out Par.conv in
theorem emit_cases (R : Par) (ω : Om) (t : RunSt) (J : Join) (i : Place) (tr : List Reply) :
    (tr.length = R.stop i ∧ R.keeps i) ∧ (∃ z v, R.emit ω t J i tr = (.pass z (tr.map (·.com)) v, { t with tr := E2E.upd t.tr i tr })) ∨
    ¬ (tr.length = R.stop i ∧ R.keeps i) ∧ ∃ m g, R.emit ω t J i tr = (.msg m, { t with tr := E2E.upd t.tr i tr, tags := g }) := by
  unfold Par.emit; dsimp only; split
  · next h => exact .inl ⟨h, _, _, rfl⟩
  · next h => exact .inr ⟨h, _, _, rfl⟩
theorem upd_at {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : E2E.upd g a b a = b := if_pos rfl
theorem stop_pos (R : Par) (i : Place) : 0 < R.stop i := by unfold Par.stop; repeat' split
                                                            all_goals omega
theorem plan_pub (h : P.cs = none → P.t.dead P.i = false) : stepPlan U (pub P).sp = stepPlan U P := by
  unfold stepPlan
  simp only [pub, Pub.sp, List.length_map, RunSt.init]
  cases hr : P.rid <;> cases hc : P.cs <;> try rfl
  simp only [h hc]
end Threshold.Moulin
