import Shamir.Protocol.Lockstep
import Shamir.Protocol.Basic
import Shamir.Protocol.Place
import Rep3.Protocol.Strings
/-! Unless a bad event occurs, the actual run is part of the completed run. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (fit follow fit_self fit_append length_fit)
open List (finRange range)
variable {n : Nat}

namespace Agree
variable {G : Committee n}

/-- What a step adds to the output, if the whole output is o. -/
def record (o : Output) (out : Output) : Op n → Output
  | .opening x b _ => ⟨out.opened ++ fit x.length (o.opened.drop b), out.given⟩
  | .give x b => ⟨out.opened, fun a => out.given a ++ fit (x a).length ((o.given a).drop (b a))⟩
  | _ => out

def records : Op n → Bool | .opening .. | .give .. => true | _ => false

theorem opening_of_records {op : Op n} (h : records op = true) : op.isOpening = true := by cases op <;> cases h <;> rfl

def soFar (o : Output) (before : List Instr) : Output :=
  ⟨fit (openedBefore before) o.opened, fun a => fit (givenBefore before a) (o.given a)⟩

theorem fit_add (m k l) : fit (m + k) l = fit m l ++ fit k (l.drop m) := by simp [fit, List.range_add]

theorem foldl_quiet (o out : Output) {ops : List (Op n)} (h : ∀ op ∈ ops, records op = false) : ops.foldl (record o) out = out := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have := h op (by simp)
    rw [List.foldl_cons, show record o out op = out by cases op <;> first | rfl | cases this]
    exact ih fun op m => h op (by simp [m])

theorem foldl_ops (o : Output) (S : Settings n) (inputs before i) :
    (S.ops inputs before i).foldl (record o) (soFar o before) = soFar o (before ++ [i]) := by
  have c (m a b) : ∀ op ∈ (S.certify before m a b : List (Op n)), records op = false := by
    simp [Settings.certify, records]
  have c' : ∀ op ∈ (if (freshWires inputs before).isEmpty then [] else
      S.certify before 0 (freshWires inputs before) [] : List (Op n)), records op = false := by
    split
    · simp
    · exact c _ _ _
  have rv (b) (x : Op n) (h : records x = false) : ∀ op ∈ reveal b x, records op = false := by
    cases b <;> simp [reveal, h] <;> rfl
  have e (i : Instr) : soFar o (before ++ [i]) = ⟨fit (openedBefore before) o.opened ++ fit i.opens.length (o.opened.drop (openedBefore before)),
      fun a => fit (givenBefore before a) (o.given a) ++ fit (i.gives a).length ((o.given a).drop (givenBefore before a))⟩ := by
    simp only [soFar, ← fit_add]; simp [openedBefore, givenBefore]
  rw [e]
  cases i with
  | check =>
    rw [foldl_quiet]
    · simp [soFar, Instr.opens, Instr.gives]
    · intro op m
      simp only [Settings.ops, Settings.stage, List.mem_append, List.mem_flatMap, List.mem_cons] at m
      rcases m with ⟨k, -, m | rfl | m⟩ | rfl | m
      · split at m
        · exact c _ _ _ _ m
        · split at m
          · cases m
          · exact c _ _ _ _ m
      · rfl
      · split at m
        · exact rv _ _ rfl _ m
        · obtain rfl := List.mem_singleton.1 m; rfl
      · rfl
      · exact rv _ _ rfl _ m
  | opening x =>
    simp only [Settings.ops, List.foldl_append, foldl_quiet o _ c', reveal]
    split <;> simp [record, soFar, Instr.opens, Instr.gives]
  | give x =>
    simp only [Settings.ops, List.foldl_append, foldl_quiet o _ c']
    simp [record, soFar, Instr.opens]
  | _ => simp [Settings.ops, record, soFar, Instr.opens, Instr.gives]

theorem lengths_run (coins masks) (L : Listing) (s) :
    let o := L.run coins masks s
    openedBefore (follow L o.opened) = o.opened.length ∧ ∀ a, givenBefore (follow L o.opened) a = (o.given a).length := by
  induction L generalizing s with
  | done => exact ⟨rfl, fun _ => rfl⟩
  | step i next ih =>
    have l (x) : (readBits x s).length = x.length := List.length_map _
    have := ih (readBits i.opens s) (i.run coins masks s)
    simp only [openedBefore, givenBefore] at this
    simp only [Listing.run, follow, fit_append (l _), List.drop_left' (l _), openedBefore, givenBefore, List.map_cons, List.sum_cons,
      List.length_append, l, this.1, this.2, true_and, implies_true]

/-- What holds at each step that the member reaches. -/
structure Faithful (F : Full G) (a : Sent n) (o : Output) (i : Fin n) : Prop where
  honest : F.Honest i
  message : ∀ r, F.reach a r i → ∀ j, F.message r i j = (F.me r i).message (F.op r) j
  record : ∀ r out, F.reach a (r + 1) i → (F.me r i).record (F.op r) (F.inbox r i) out = record o out (F.op r)

section
variable {F : Full G} {a : Sent n} {o : Output} {m : Member G} (f : Faithful F a o m.i)
  (hs : m.streams = F.streams m.i) (hi : m.input = F.input m.i)
include f hs hi

omit hs hi in
theorem inbox_eq {r got} (x : F.reach a r m.i) (hg : ∀ j, got j = if G.link (F.op r) j m.i then F.message r j m.i else []) :
    (F.me r m.i).inbox (F.op r) got = F.inbox r m.i := by
  funext j
  show readKey (G.keys _ j m.i) (if j = m.i then _ else _) = readKey _ _
  split
  · subst j; rw [f.message r x]
  · rename_i ne
    rw [hg]
    split
    · rfl
    · rename_i nl
      have : G.keys (F.op r) j m.i = [] := by simpa [Committee.link, ne] using nl
      funext key; simp [readKey, this]

theorem steps_tracks {k rest} (ops : List (Op n)) {r out} (e : F.path.drop r = ops ++ rest) (x : F.reach a r m.i)
    (hk : F.reach a (r + ops.length) m.i →
      Lock.Tracks F a F.message m.i o (r + ops.length) (k ⟨F.state (r + ops.length) m.i, r + ops.length, ops.foldl (record o) out⟩)) :
    Lock.Tracks F a F.message m.i o r (m.steps k ops ⟨F.state r m.i, r, out⟩) := by
  induction ops generalizing r out with
  | nil => exact hk x
  | cons op ops ih =>
    have l : r < F.path.length := Nat.lt_of_not_le fun h => by rw [List.drop_eq_nil_of_le h] at e; cases e
    rw [List.drop_eq_getElem_cons l] at e
    obtain ⟨e1, e2⟩ := List.cons.inj e
    have eo : F.op r = op := by simp [Full.op, opAt, l, e1]
    subst eo
    have me : (⟨⟨m.i, r, (F.op r).supply, m.streams, m.input⟩, F.state r m.i⟩ : Me G) = F.me r m.i := by rw [hs, hi]; rfl
    have wf {got} (hg : ∀ j, got j = if G.link (F.op r) j m.i then F.message r j m.i else []) :
        G.wellFormed (F.op r) m.i got = G.wellFormed (F.op r) m.i (F.message r · m.i) := by
      refine congrArg (List.all _) (funext fun j => ?_)
      rw [hg]; cases G.link (F.op r) j m.i <;> rfl
    simp only [Member.steps, me]
    refine .round l (fun j => by rw [f.message r x]) (fun _ => rfl) (fun got y hg => ?_) fun got _ _ hg p => ?_
    · simp only [inbox_eq f x hg, wf hg]
      rw [ite_eq_left (show (G.wellFormed _ _ _ && (F.me r m.i).accepts _ _) = true from y.2.2.1), show (F.me r m.i).update _ (F.inbox r m.i) = F.state (r + 1) m.i from rfl,
        f.record r out y]
      exact ih e2 y (by simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hk)
    · simp only [inbox_eq f x hg, wf hg]
      exact ite_eq_right (by rw [← Full.passes, p]; nofun)

theorem run_tracks (L : Listing) {before r} (x : F.reach a r m.i)
    (e : F.path.drop r = m.settings.opsFrom m.inputs before (follow L (o.opened.drop (openedBefore before))))
    (fin : soFar o (before ++ follow L (o.opened.drop (openedBefore before))) = o) :
    Lock.Tracks F a F.message m.i o r (m.run L before ⟨F.state r m.i, r, soFar o before⟩) := by
  induction L generalizing before r with
  | done =>
    simp only [follow, List.append_nil] at fin e
    rw [Member.run, fin]
    exact .done (List.drop_eq_nil_iff.1 e)
  | step i next ih =>
    have b : openedBefore (before ++ [i]) = openedBefore before + i.opens.length := by simp [openedBefore]
    rw [follow, List.drop_drop, ← b] at e fin
    refine steps_tracks f hs hi _ e x fun y => ?_
    rw [foldl_ops]
    have : (soFar o (before ++ [i])).opened.drop (soFar o before).opened.length = fit i.opens.length (o.opened.drop (openedBefore before)) := by
      simp only [soFar, b, fit_add, List.drop_left]
    simp only [this]
    refine ih _ y ?_ (by simpa using fin)
    rw [← List.drop_drop, e, Settings.opsFrom, List.drop_left]

end

theorem bit_ofBool (b : Bool) : K.bit (.ofBool b) = b := by cases b <;> decide +kernel

theorem getD_only (R : Roles n) (Q o a b) : ((R.only Q o).given a).getD b false = ((o.given a).getD b false && Q (R.receiver a b)) := by
  simp only [Roles.only, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases (o.given a)[b]? <;> simp

theorem mem_givenTo {R : Roles n} {x b j e} (h : e ∈ givenTo R x b j) : R.receiver e.1 e.2.1 = j := by
  simp only [givenTo, List.mem_flatMap, List.mem_filter, List.mem_mapIdx] at h
  obtain ⟨a, -, ⟨k, _, rfl⟩, h⟩ := h
  simpa using h

theorem mem_mine {R : Roles n} {x : Party → List Lin} {b j a k} (l : k < (x a).length) :
    (a, b a + k) ∈ ((givenTo R x b j).map fun e => (e.1, e.2.1)) ↔ R.receiver a (b a + k) = j := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e, m, q⟩ := List.mem_map.1 h
    have := mem_givenTo m
    rw [← (Prod.mk.inj q).2, ← (Prod.mk.inj q).1]; exact this
  · refine List.mem_map.2 ⟨(a, b a + k, (x a)[k]), ?_, rfl⟩
    simp only [givenTo, List.mem_flatMap, List.mem_filter, List.mem_mapIdx]
    exact ⟨a, List.mem_finRange a, ⟨k, l, rfl⟩, by simpa using h⟩

theorem getD_idxOf {α : Type} [BEq α] [LawfulBEq α] (l : List α) (h : α → K) {x} (m : x ∈ l) : (l.map h).getD (l.idxOf x) 0 = h x := by
  have := List.idxOf_lt_length_of_mem m
  simp [List.getD_eq_getElem?_getD, this]

theorem record_eq (me : Me G) (op inbox) (o out : Output) (h : records op = true → G.values me.i op inbox = G.targets o me.i op) :
    me.record op inbox out = record (G.roles.only (· = me.i) o) out op := by
  cases op with
  | opening x b _ =>
    simp only [Me.record, record, h rfl, Committee.targets, List.map_map]
    exact congrArg (Output.mk · _) (congrArg _ (List.map_congr_left fun k _ => by simp [Roles.only]))
  | give x b =>
    simp only [Me.record, record, h rfl, Committee.targets]
    congr 1; funext a; congr 1
    refine List.map_congr_left fun k hk => ?_
    have l := List.mem_range.1 hk
    rw [show ∀ y : Bits, (y.drop (b a)).getD k false = y.getD (b a + k) false by simp, getD_only]
    by_cases c : G.roles.receiver a (b a + k) = me.i
    · have m := (mem_mine l).2 c
      have := getD_idxOf _ (fun e => GF.ofBool ((o.given e.1).getD e.2 false)) m
      simp only [List.map_map, Function.comp_def] at this
      rw [List.contains_iff_mem.2 m, this, bit_ofBool]; simp [c]
    · have m := mt (mem_mine l).1 c
      rw [Bool.eq_false_iff.2 (mt List.contains_iff_mem.1 m)]; simp [c]
  | _ => rfl

theorem length_targets (o j) {op : Op n} (h : records op = true) : (G.targets o j op).length = G.shows j op := by
  cases op <;> cases h <;> simp [Committee.targets, Committee.shows]

theorem forced_facts {F : Full G} {r j} (h : F.forces r j = true) : (F.op r).isOpening = true ∧
    (∀ o, (G.targets o j (F.op r)).length = G.shows j (F.op r)) ∧ (∀ me : Me G, (me.secrets j (F.op r)).length = G.shows j (F.op r)) ∧
    ∀ me : Me G, me.message (F.op r) j = (G.keys (F.op r) me.i j).map (me.reveal (F.op r) j (me.secrets j (F.op r))) := by
  unfold Full.forces at h
  split at h
  case h_4 => cases h
  all_goals
    rename_i e
    rw [e]
    refine ⟨rfl, fun _ => by simp [Committee.targets, Committee.shows], fun _ => by simp [Me.secrets, Committee.shows],
      fun me => List.map_congr_left fun key m => ?_⟩
    simp only [Committee.keys, List.mem_flatMap, List.mem_map] at m
    obtain ⟨g, -, p, -, rfl⟩ := m
    rfl

theorem targets_forced {F : Full G} {r j o} (e : F.out = G.roles.only F.corrupt o) (h : F.forces r j = true) :
    G.targets F.out j (F.op r) = G.targets o j (F.op r) := by
  unfold Full.forces at h
  rw [e]
  split at h
  · rename_i e'; rw [e']; rfl
  · rename_i e'; rw [e']; rfl
  · rename_i e'
    rw [e']
    exact List.map_congr_left fun y m => by rw [getD_only, mem_givenTo m, h, Bool.and_true]
  · cases h

/-- If the secrets have the values of the box, forcing changes nothing. -/
theorem unforced {F : Full G} {r o} (e : F.out = G.roles.only F.corrupt o)
    (w : (F.op r).isOpening = true → ∀ j k, k < G.shows j (F.op r) → F.worth (F.secret r j k) = (G.targets o j (F.op r)).getD k 0)
    {i} (hi : F.Honest i) (j) : F.message r i j = (F.me r i).message (F.op r) j := by
  rw [Full.message, Full.messageOf, ite_eq_right (by simp [hi])]
  split
  · rename_i h
    obtain ⟨op, lt, ls, cm⟩ := forced_facts h
    rw [cm, targets_forced e h]
    congr 2
    refine List.ext_getElem (by rw [List.length_mapIdx, lt, ls]) fun k h1 h2 => ?_
    have l : k < (G.targets o j (F.op r)).length := by simpa using h1
    funext p
    rw [List.getElem_mapIdx]
    show F.secret r j k i p + (G.scheme.one F.H).scale (_ + F.worth (F.secret r j k)) i p = _
    rw [w op j k (lt o ▸ l), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l, Option.getD_some]
    simp only [Full.secret, Table.scale, times, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    grind
  · rfl

end Agree

open Agree in
theorem agreeStep (hv : ValueStep) (ho : OrderStep) (hx : ExtractStep) : AgreeStep := by
  intro n I E h σ input sent coins hc o F sub hcoins good
  have g : F.Good I.C I.P I.D := I.good ..
  have v := hv n _ F _ _ _ g
  have ord := ho n _ F _ _ _ (sentOf h) g
  have ins : F.inputs I.P = I.inputs input sent := by
    simp only [Full.inputs, Inst.inputs, ← (hx n I).1 σ sent]; rfl
  have fo : F.out = I.G.roles.only F.corrupt o := rfl
  have w {r i} (x : F.reach (sentOf h) r i) (op : (F.op r).isOpening = true) :
      ∀ j k, k < I.G.shows j (F.op r) → F.worth (F.secret r j k) = (I.G.targets o j (F.op r)).getD k 0 := by
    have := v.opens coins sent r i hcoins (by rw [ins]; rfl) op (ord.sub _ _ _ sub x) good
    rwa [ins] at this
  refine Lock.play_tracks E _ h F hc sub _ o _ fun i hi => ?_
  let m : Member I.G := ⟨I.C.settings, I.P.inputs, i, input i, I.streams σ i⟩
  have f : Faithful F (sentOf h) (I.G.roles.only (· = i) o) m.i := by
    refine ⟨hi, fun r x => unforced fo (w x) hi, fun r out y => record_eq (F.me r i) _ _ o out fun rc => ?_⟩
    have op := opening_of_records rc
    have c := v.consistent sent r i op (ord.sub _ _ _ sub y.1) (fun c => good (.inl c)) (fun c => good (.inr (.inl c))) i
    have ns : (F.op r).isSpread = false := by revert rc; cases F.op r <;> first | exact fun _ => rfl | nofun
    have l := I.G.length_values g.laws i ns (F.inbox r i)
    refine List.ext_getElem (l.trans (length_targets o i rc).symm) fun k h1 h2 => ?_
    have hk : k < I.G.shows i (F.op r) := l ▸ h1
    have e : (I.G.values i (F.op r) (F.inbox r i)).getD k 0 = (I.G.targets o i (F.op r)).getD k 0 := by
      cases np : (F.op r).parts
      · cases fr : F.forces r i
        · rw [g.values_secret np ns fr c y.2.2.1 hk, w y.1 op i k hk]
        · rw [g.values_shown np ns c y.2.2.1 hk, g.worth_shown fr hk, targets_forced fo fr]
      · obtain ⟨s, rfl, es⟩ := g.before_parts np
        have fr : F.forces s i = true := by
          unfold Full.forces; rw [es]; revert rc np; cases F.op (s + 1) <;> first | exact fun _ _ => rfl | nofun
        have c := v.consistent sent s i (forced_facts fr).1 (ord.sub _ _ _ sub y.1.1) (fun c => good (.inl c)) (fun c => good (.inr (.inl c))) i
        rw [g.values_parts es rfl np c (fun j hj => ?_) y.2.2.1 hk, g.worth_shown fr (by rw [es]; exact hk), targets_forced fo fr, es]
        · rfl
        by_cases ji : j = i
        · exact ji ▸ y.1.2.2.1
        have hj : F.corrupt j = false := Full.H_honest hj
        have mem := (I.G.plane_mem (Op.reveals_of_parts np) j i _ ⟨0, g.laws.planes⟩).2 (I.G.lt_groups' g.laws hk)
        have := y.2.2.2 j (by simpa [Committee.link] using ⟨ji, List.ne_nil_of_mem mem⟩)
        rw [hj] at this
        exact this.2.2.1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at e
    exact (congrArg (·.getD 0) (List.getElem?_eq_getElem h1)).symm.trans (e.trans (congrArg (·.getD 0) (List.getElem?_eq_getElem h2)))
  refine steps_tracks (rest := I.C.settings.opsFrom I.P.inputs [] (follow I.C.listing o.opened)) f rfl rfl [.input (inputBits I.P.inputs) I.C.settings.first]
    (r := 0) rfl hi fun y => run_tracks (before := []) f rfl rfl _ y rfl ?_
  have len := lengths_run coins.getLsbD (fun _ => 0) I.C.listing (.start fun i => (I.inputs input sent i).getLsbD)
  rw [I.valid.listing.computes] at len
  show soFar _ (follow I.C.listing o.opened) = _
  exact congr (congrArg Output.mk (fit_self len.1.symm)) (funext fun a => fit_self (List.length_mapIdx.trans (len.2 a).symm))

end Faest.Shamir
