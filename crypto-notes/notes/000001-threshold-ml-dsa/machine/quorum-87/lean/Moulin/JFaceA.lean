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
def pub (P : SP) : Pub := ⟨P.p, P.hd, P.i, P.name, P.nonce, P.cts.map (·.1), P.rid, P.rc, P.th, P.round, (P.t.tr P.i).map (·.com), P.cs,
  P.key, P.st, P.unused, P.phases.map blankPh, P.wh⟩
def Pub.sp (π : Pub) : SP :=
  { p := π.p, hd := π.hd, name := π.name, i := π.i, nonce := π.nonce, dk := [], cts := [], sv := [], share := .nil, pk := fun _ => []
    rid := π.rid, rc := π.rc, round := π.round, t := { RunSt.init with tr := fun _ => π.tr.map (⟨·, Reply.nil.prv⟩) }, cs := π.cs }
inductive Kd | quiet | msg (n : Option Nat) | sealed | report | loud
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
  else if cs.length = 23 then ({ π with th := th, round := π.round + 1, cs := some (cs ++ [{ c with word := .tie ((List.range 86).map
    fun l => tab 3840 fun n => (((o.ro (.pub (.tie rid (valV a.G e (12, 0)).p l))).byte n % 16 : Nat) : Int) - 8) }]) }, .sealed, none)
  else if cs.length = 24 then ({ π with th := th, cs := some (cs ++ [c]), round := π.round + 1 }, .sealed, none)
  else let ρ := rhoOf (valV a.G (cs.getD 23 .nil).ents (12, 0)).p
    let k : Key := ⟨ρ, moveT (o.E.xa ρ) (readLong ptQ a.f a.G (fun j => (e j).q) 2048) (dOf (cs.getD 22 .nil).sum)⟩
    ({ π with th := th, cs := some (cs ++ [bare c]), round := π.round + 1, key := some k }, .sealed, some k)
def batchNext (π : Pub) (cs : List Common) (y : Got) : Nxt :=
  let R := U.par π.hd; let a := π.sp.at U; let c := comOf y; let th := pubH o (.view π.th c)
  if cs.length = R.k + 7 then ({ π with th := th, cs := some (cs ++ [c]), round := π.round + 1 }, .sealed, none)
  else ({ π with th := th, cs := some (cs ++ [bare c]), st := readLong ptP a.f a.G (fun j => (y.1.x.com.ents j).p) 3840
                 wh := readLong ptQ a.f a.G (fun j => (y.1.x.com.ents j).q) (2048 * π.hd.K), unused := R.codes cs }, .quiet, none)
def stepNext (π : Pub) (y : Got) : Nxt :=
  match π.cs with
  | none => runNext o U π (π.rid.getD default) y
  | some cs => match π.hd.kind with
    | .keygen => keyNext o U π (π.rid.getD default) cs y
    | .batch => batchNext o U π cs y
    | .reshare => (π, .report, none)
def openAt (l : List RPhase) (p : Nat) : Option (RPhase × Nat) := l.zipIdx.find? fun x => phNo x.1.I = p ∧ ¬ x.1.over
def next (π : Pub) (e : Entry) (inp msg : Bytes) : Option Nxt :=
  let R := U.par π.hd; let pl := R.places
  match e with
  | .first => if π.rid.isSome then none else
      let nl := pl.map fun j => yAt inp (64 * pl.idxOf j); let rid := pubH o (.rid π.hd π.name nl)
      let rc := tab pl.length fun k => yAt inp (64 * pl.length + 1568 * π.keyed.length + 64 * k)
      some ({ π with rid := some rid, rc := rc, th := pubH o (.first rid nl rc), round := 2, tr := [] }, .msg none, none)
  | .step => ((stepPlan U π.sp).bind (·.read inp)).map (stepNext o U π)
  | .begin | .assist => match π.rid, π.cs, π.hd.kh with
    | some _, some cs, some k => let I := codesOf (inp.drop 32); let ms := inp.take 32
      if (inp.length % 2 = 0 ∧ msg ≠ []) ∧ msg.head? ≠ some 255 ∧ (decide (e = .begin) = true ↔ π.i ∈ inMask ms 16) ∧ π.hd.kind = .batch ∧ cs.length = R.k + 9 ∧
        Shape I ∧ (∀ t ∈ I, t ∈ π.unused) ∧ Masks U π.hd π.i ms then
        some ({ π with unused := π.unused.filter (· ∉ I), ph := π.ph ++ [{
          I := I, ms := ms, M := msg, μ := evalH o.H (muProg k msg), th1 := pubH o (.sign π.th I (ms ++ msg)), th := default }] },
          .sealed, none) else none
    | _, _, _ => none
  | .phase => (openAt π.ph (inp.headD 255)).map fun x => ({ π with ph := π.ph.set x.2 { x.1 with r := x.1.r + 1 } }, .loud, none)
  | .free => match openAt π.ph (inp.headD 255), valsRead 10 (inp.drop 3) with
    | some y, some _ => let ph := π.ph.set y.2 { y.1 with over := true }
      if inp.getD 2 0 ≤ 1 then (if 2 * (nonces y.1.I).length ≤ inp.getD 1 0 then some ({ π with ph := ph }, .quiet, none)
        else if y.1.r ≠ 3 then none
        else some ({ π with ph := ph, unused := returns (π.ph.flatMap (·.I)) π.unused y.1.I (inp.getD 1 0) }, .msg none, none)) else none
    | _, _ => none
  | .close => if π.rid.isSome ∧ π.cs = none ∧ inp = [] ∧ π.hd.kind = .batch ∧ π.tr.length < R.k + 6 then some (π, .sealed, none) else none
  | .handed => if π.rid.isSome then some (π, .quiet, none) else none
  | _ => none

def Is (P : SP) (e : Entry) : Kd → RAns K → Prop
  | .quiet, a => a = .quiet
  | .msg n, a => ∃ m tags extra, a = .msg m tags extra ∧ (∀ k, n = some k → m.ent.p.length = k) ∧ e ≠ .begin
  | .sealed, a => ∃ vt hh c, a = .sealed vt hh c ∧ c ≠ []
  | .report, a => ∃ k, P.key = some k ∧ a = .report P.p.1 P.th k P.name
  | .loud, a => ∃ m tags extra, a = .msg m tags extra ∧ m.ent.p ≠ []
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
/-- The call changes nothing. In a phase it may show a verdict, or answer a step that does not count. -/
def Same (P : SP) (e : Entry) (inp : Bytes) (r : Res) : Prop := ∃ a, r = (a, P, none) ∧
  (a = .quiet ∨ e = .phase ∧ (a = .msg {} [] [] ∨ ∃ l, a = .said l ∧ inp.getD 1 0 ∉ [1, 2]))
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
theorem phaseAt_eq (P : SP) (p : Nat) : phaseAt P p = openAt P.phases p := rfl
theorem find_zipIdx {α : Type} (g : α → α) (q : α × Nat → Bool) (hq : ∀ a n, q (g a, n) = q (a, n)) (l : List α) (n : Nat) :
    ((l.map g).zipIdx n).find? q = ((l.zipIdx n).find? q).map fun x => (g x.1, x.2) := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.zipIdx_cons, List.zipIdx_cons, List.find?_cons, List.find?_cons, hq]
    cases q (a, n)
    · exact ih _
    · rfl
theorem openAt_map (g : RPhase → RPhase) (hg : ∀ φ, (g φ).I = φ.I ∧ (g φ).over = φ.over) (l : List RPhase) (p : Nat) :
    openAt (l.map g) p = (openAt l p).map fun x => (g x.1, x.2) :=
  find_zipIdx g _ (fun a _ => decide_eq_decide.2 (by dsimp only; rw [(hg a).1, (hg a).2])) l 0
theorem openAt_get {l : List RPhase} {p : Nat} {x : RPhase × Nat} (h : openAt l p = some x) : l[x.2]? = some x.1 ∧ x.1.over = false := by
  unfold openAt at h
  have a := List.find?_some h
  exact ⟨List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some h), Bool.eq_false_iff.2 (of_decide_eq_true a).2⟩
theorem openAt_pub (P : SP) (p : Nat) : openAt (pub P).ph p = (phaseAt P p).map fun x => (blankPh x.1, x.2) :=
  openAt_map blankPh (fun _ => ⟨rfl, rfl⟩) P.phases p
theorem same_still (P : SP) (e : Entry) (inp : Bytes) : Same P e inp (Spec.still P) := ⟨_, rfl, .inl rfl⟩
theorem upd_at {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : E2E.upd g a b a = b := if_pos rfl
theorem stop_pos (R : Par) (i : Place) : 0 < R.stop i := by unfold Par.stop; repeat' split
                                                            all_goals omega
theorem plan_pub (h : P.cs = none → P.t.dead P.i = false) : stepPlan U (pub P).sp = stepPlan U P := by
  unfold stepPlan
  simp only [pub, Pub.sp, List.length_map, RunSt.init]
  cases hr : P.rid <;> cases hc : P.cs <;> try rfl
  simp only [h hc]
end Threshold.Moulin
