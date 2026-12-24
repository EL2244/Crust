import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Inner
/-! # The steps of a process -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
open Moulin.Engine (nth)
variable {G : Setup} {C : Finset (Party G)} {ν : MoulinMajority.Sealed.OnBytes.Moves.Made → Dig} {E : Wishes C} {D : MoulinMajority.Sealed.OnBytes.Moves.Wire (G.static C)} {W : Gear G} {β β' : Type}

abbrev upResult (ν : MoulinMajority.Sealed.OnBytes.Moves.Made → Dig) (y : MoulinMajority.Sealed.OnBytes.Moves.Result (G.static C)) : Result G := y.map fun z => (z.1.up, z.2.1.up ν, z.2.2.map (upRecord ν))
theorem GearsMatch.form (h : GearsMatch D W) : Matches (MoulinMajority.Sealed.OnBytes.Moves.formOf D) (formOf W) := ⟨fun l => by cases l <;> rfl, h.wire⟩
variable (hE : Tied ν E) (i : Party G)
include hE
theorem old_follows (κ : MoulinMajority.Sealed.OnBytes.Moves.Ring (G.static C)) {f : β → β'} {p p'} (h : AlikeSteps f p p') : Follows E f (MoulinMajority.Sealed.OnBytes.Moves.old κ p) (old (upRing ν κ) p') :=
  .via h fun x => hE (.old κ x) nofun
/-- One call of a process whose answer is the same on both sides. -/
theorem want_follows (κ : MoulinMajority.Sealed.OnBytes.Moves.Ring (G.static C)) (x : MoulinMajority.Sealed.OnBytes.Want (G.static C)) :
    Follows E id (MoulinMajority.Sealed.OnBytes.Moves.old κ (MoulinMajority.Sealed.OnBytes.want x)) (downWant x <$> old (upRing ν κ) (want x.up)) := hE (.old κ x) nofun
theorem hash_follows (κ : MoulinMajority.Sealed.OnBytes.Moves.Ring (G.static C)) (x : MoulinMajority.Sealed.OnBytes.Hashed (G.static C)) {x'} (e : x.up = x') :
    Follows E id (MoulinMajority.Sealed.OnBytes.Moves.old κ (MoulinMajority.Sealed.OnBytes.want (.hash x))) (old (upRing ν κ) (want (.hash x'))) := e ▸ hE (.old κ (.hash x)) nofun
variable (a : MoulinMajority.Sealed.OnBytes.Moves.Seat (G.static C)) (h : GearsMatch D W)
include h
theorem seat_needs (u) (x : MoulinMajority.Sessions.Need (G.static C)) : Follows E id (a.needs i D u x) (downNeed x <$> (a.up ν).needs W i u (upNeed x)) := by
  have other : Follows E id (MoulinMajority.Sealed.OnBytes.Moves.old a.ring (MoulinMajority.Sealed.OnBytes.needs i (MoulinMajority.Sealed.OnBytes.Moves.formOf D) a.proc.rid u (MoulinMajority.Sealed.OnBytes.faceOf a.proc.memory 0) x))
      (downNeed x <$> old (upRing ν a.ring) (OnBytes.needs i (formOf W) a.proc.rid u (faceOf (upMemory a.proc.memory) 0) (upNeed x))) := by
    rw [up_faceOf, old, ← Hop.via_map]
    exact old_follows hE a.ring (needs_same i h.form a.proc.rid u _ x)
  cases x with
  | stream t j out => exact hE (.flow j (a.ring j) a.proc.rid out a.ring.new) nofun
  | _ => exact other
theorem seat_tags (f : MoulinMajority.Sealed.OnBytes.Face (G.static C)) (v) (b : MoulinMajority.Message (G.static C)) : Follows E id (a.tags i D f v b) ((a.up ν).tags W i f.up v b.up) := by
  refine Follows.ite .rfl (fun _ => Follows.each (g := id) fun j => ?_) fun _ => .pure rfl
  have e : W.said f.up i (b.up.entry j) = D.said f i (b.entry j) := up_said h.form f i _
  rw [e]; exact want_follows hE a.ring (.tag ..)
theorem greet_follows (k : Knows ν E a.proc.t a.proc.parts) (n : ¬ (a.proc.t matches .batch ..)) (nonces cts list own) :
    Follows E (upResult ν) (a.greet i D nonces cts list own) ((a.up ν).greet W i nonces cts list.up own) := by
  unfold MoulinMajority.Sealed.OnBytes.Moves.Seat.greet Seat.greet
  dsimp only
  rw [show (a.up ν).proc.t = a.proc.t.up from rfl, up_mates, up_everyone, up_ordered, up_committee, up_target]
  refine .next (hE (.cts _) nofun) fun _ => .ite .rfl (fun _ => .pure rfl) fun _ => .next (hash_follows hE _ _ rfl) fun rid => .next (hash_follows hE _ _ rfl) fun th =>
    (k n).bind fun cx => ?_
  let κ : MoulinMajority.Sealed.OnBytes.Moves.Ring (G.static C) := { a.ring with of := fun j => if j ∈ MoulinMajority.Sealed.OnBytes.Moves.mates i a.proc.t then some (if i < j then (⟨cx, a.proc.t.committee, MoulinMajority.Sealed.OnBytes.Moves.target a.proc.t⟩, a.sent j, cts j)
    else (⟨cx, a.proc.t.committee, MoulinMajority.Sealed.OnBytes.Moves.target a.proc.t⟩, cts j, a.sent j)) else a.ring j }
  have ring : (fun j => if j ∈ MoulinMajority.Sealed.OnBytes.Moves.mates i a.proc.t then
      some (if i < j then ((⟨ν ⟨cx, a.proc.t.committee, MoulinMajority.Sealed.OnBytes.Moves.target a.proc.t⟩, a.proc.t.committee, MoulinMajority.Sealed.OnBytes.Moves.target a.proc.t⟩ : Made), (a.up ν).sent j, cts j)
        else (⟨ν ⟨cx, a.proc.t.committee, MoulinMajority.Sealed.OnBytes.Moves.target a.proc.t⟩, a.proc.t.committee, MoulinMajority.Sealed.OnBytes.Moves.target a.proc.t⟩, cts j, (a.up ν).sent j)) else (a.up ν).ring.of j) = (upRing ν κ).of :=
    funext fun j => by simp only [upRing, κ]; split_ifs <;> rfl
  rw [ring]
  refine (Follows.via (dealt_same i a.proc.t) (seat_needs hE i ⟨{ a.proc with rid := rid, first := th, th := th }, κ, a.share, a.sent⟩ h th)).bind fun y => .pure ?_
  obtain ⟨⟨_ | _ | _ | _, _⟩, _⟩ := y <;> rfl
theorem reply_follows (r handed tags sum list own) :
    Follows E (upResult ν) (a.reply i D r handed tags sum list own) ((a.up ν).reply W i r.up handed tags sum list.up own) := by
  unfold MoulinMajority.Sealed.OnBytes.Moves.Seat.reply Seat.reply
  refine .next (hash_follows hE _ _ rfl) fun _ => .ite .rfl (fun _ => .pure rfl) fun _ => ?_
  rw [show (a.up ν).proc.depth = a.proc.depth from up_depth _, show (a.up ν).proc.t = a.proc.t.up from rfl, up_tagging]
  refine Follows.fork (g := id) .rfl (.pure rfl) (by cases sum; exacts [.pure rfl, want_follows hE _ (.due ..)]) fun _ => .ite .rfl (fun _ => .pure rfl) fun _ => ?_
  refine .next (hash_follows hE _ _ rfl) fun th =>
    Follows.fork (g := id) (and_congr (by cases a.proc.t <;> rfl) (up_commits _ ▸ .rfl)) (hE (.wide ..) nofun) (.pure rfl) fun w => ?_
  refine (Follows.via (replied_same i a.proc.t a.proc.memory a.share a.proc.rid w r handed tags) (seat_needs hE i a h a.proc.th)).bind fun y => ?_
  obtain ⟨⟨w, u⟩, m, z⟩ := y
  cases w with
  | sent b =>
    let p := { a.proc with th := th, past := r :: a.proc.past, memory := m }
    have d := up_depth p
    have tg := seat_tags hE i a h (MoulinMajority.Sealed.OnBytes.faceOf m 0) th b
    rw [← up_faceOf] at tg
    refine tg.next fun u => ?_
    have s := up_bytes p i h.form b 0 u
    have (l l' : Bool) (e : l = l') : Follows E id (MoulinMajority.Sealed.OnBytes.Moves.old a.ring (MoulinMajority.Sealed.OnBytes.want (.close .view th (MoulinMajority.Sealed.OnBytes.Moves.tagging a.proc.t p.depth) l
        (p.bytes i (MoulinMajority.Sealed.OnBytes.Moves.formOf D) b 0 u)))) (old (a.up ν).ring (want (.close .view th (tagging a.proc.t.up p.up.depth) l' (p.up.bytes i (formOf W) b.up 0 u)))) := by
      subst e; rw [s, d, up_tagging]; exact want_follows hE _ (.close ..)
    have l {x x' : Prop} (e : x ↔ x') : (x ∧ i ∉ a.proc.t.receivers ∧ p.depth = 5) ↔ (x' ∧ i ∉ a.proc.t.up.receivers ∧ p.up.depth = 5) := by rw [d, up_receivers, e]
    refine (this _ _ (decide_eq_decide.2 (l ?_))).bind fun _ => .pure ?_
    · dsimp only; cases a.proc.t <;> rfl
    · refine congrArg some (Prod.ext rfl (Prod.ext ?_ ?_))
      · refine congrArg (fun x => ({ a.up ν with proc := { p.up with live := x } } : Seat G)) (decide_eq_decide.2 (l ?_).not)
        dsimp only; cases a.proc.t <;> rfl
      · rcases z with _ | z
        · rfl
        · exact congrArg (fun x => some (z.1.up, z.2, (⟨x, ∅⟩ : Ring G))) (funext fun j => apply_ite (Option.map (upHandle ν)) ..)
  | _ => exact .pure (congrArg (fun x => some (x, _)) (up_confirmed m).symm)
omit hE h in
theorem up_own : (keyIn (a.up ν).proc.t).toList.map (i, ·, (a.up ν).share) = upKept (C := C) ((MoulinMajority.Sealed.OnBytes.Moves.keyIn a.proc.t).toList.map (i, ·, a.share)) := by
  rw [show (a.up ν).proc.t = a.proc.t.up from rfl]; cases a.proc.t <;> rfl
theorem take_follows (k : Knows ν E a.proc.t a.proc.parts) (armed x) : Follows E (upResult ν) (a.take i D armed x) ((a.up ν).take W i (armed.map upRequest) x.up) := by
  cases x with
  | layer x =>
    refine Follows.ite (by rw [show (a.up ν).proc.t = a.proc.t.up from rfl]; cases a.proc.t <;> rfl) (fun _ => ?_) fun _ => ?_
    · rw [up_own]
      exact (old_follows hE a.ring (take_same a.proc i _ h.form armed x)).map fun y => by cases y <;> rfl
    · cases x with
      | reply r u v w y z => exact .ite (up_waits a.proc ▸ .rfl) (fun _ => reply_follows hE i a h ..) fun _ => .pure rfl
      | drop => exact .ite (up_waits a.proc ▸ up_depth a.proc ▸ .rfl) (fun _ => .pure rfl) fun _ => .pure rfl
      | _ => exact .pure rfl
  | greet u c l y =>
    refine .ite (and_congr .rfl (and_congr (up_depth a.proc ▸ .rfl) (and_congr ?_ ?_))) (fun c => greet_follows hE i a h k (fun e => c.2.2.1 (by revert e; cases a.proc.t <;> exact id)) ..) fun _ => .pure rfl
    · rw [show (a.up ν).proc.t = a.proc.t.up from rfl]; cases a.proc.t <;> rfl
    · rw [show (a.up ν).proc.t = a.proc.t.up from rfl, up_bare, h.cts, up_everyone, up_ordered]; rfl
omit hE in
theorem up_filed (p : MoulinMajority.Sealed.OnBytes.Proc (G.static C)) (y : MoulinMajority.Sealed.OnBytes.Feed) (x) : filed W p.up y.up x.up = (MoulinMajority.Sealed.OnBytes.Moves.filed D p y x).up := by
  cases y with
  | sign k y =>
    simp only [MoulinMajority.Sealed.OnBytes.Feed.up, filed, MoulinMajority.Sealed.OnBytes.Moves.filed, show p.up.t = p.t.up from rfl, up_afterCommit, up_keyIn]
    rcases decodeParts y with _ | _ | ⟨rid, _ | ⟨count, _ | ⟨msg, _ | ⟨report, _ | _⟩⟩⟩⟩ <;> cases p.t.afterCommit <;> try rfl
    simp only [MoulinMajority.Task.up, apply_ite MoulinMajority.Sealed.OnBytes.Input.up]
    rw [Option.toList_map, up_holding h.form.level]; rfl
  | _ => rfl
theorem reads_follows (y) : Follows E (·.up) (a.reads i D y) ((a.up ν).reads W i y.up) := by
  refine Follows.ite (by rw [show (a.up ν).proc.t = a.proc.t.up from rfl]; cases a.proc.t <;> rfl) (fun _ => ?_) fun _ => .pure ?_
  · rw [up_own]
    exact (old_follows hE a.ring (reads_same h.form i _ a.proc y)).map fun x => congrArg Given.layer (up_filed h a.proc y x).symm
  cases y with
  | reply y =>
    simp only [MoulinMajority.Sealed.OnBytes.Feed.up]
    rw [show (a.up ν).proc.t = a.proc.t.up from rfl, show (a.up ν).proc.memory = upMemory a.proc.memory from rfl, show (a.up ν).proc.depth = a.proc.depth from up_depth _,
      up_everyone, up_ordered, up_lastEntry, up_bare, h.cts, h.wire.nonces, h.wire.own]
    simp only [h.wire.common]
    rw [show unframe = MoulinMajority.Sealed.OnBytes.unframe from rfl, show (a.up ν).proc.rid = a.proc.rid from rfl]
    generalize MoulinMajority.Sealed.OnBytes.unframe _ = c
    refine (apply_ite MoulinMajority.Sealed.OnBytes.Moves.Given.up ..).trans (ite_congr rfl (fun _ => rfl) fun _ => (apply_ite MoulinMajority.Sealed.OnBytes.Moves.Given.up ..).trans (ite_congr rfl (fun _ => ?_) fun _ => ?_))
    · cases D.nonces a.proc.t c.1 <;> cases D.cts (MoulinMajority.Sealed.OnBytes.Moves.bare a.proc.t) i c.2 <;> rfl
    · cases D.common a.proc.t a.proc.depth a.proc.rid 0 c.1 <;> cases D.own a.proc.t a.proc.depth i (MoulinMajority.Sealed.OnBytes.lastEntry i a.proc.memory) c.2 <;> rfl
  | _ => rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
