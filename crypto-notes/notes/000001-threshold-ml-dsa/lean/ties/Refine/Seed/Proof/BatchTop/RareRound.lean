import Refine.Seed.Proof.SessionTop.RareLocalA
import Seed.Proof.PhaseMono
import Seed.Proof.PhaseNoted

/-! # A round of the keys phase reads few digests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells
open Classical Finset _root_.Seed _root_.Seed.Phase
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec)
variable {F I D : Type} [Field F] {τ : Types}

/-- Two plans that differ in their digests alone. -/
structure Same (q q' : Plan F τ) : Prop where
  committee : q'.committee = q.committee
  T : q'.T = q.T
  timely : q'.timely = q.timely
  «name» : q'.«name» = q.«name»
  blank : q'.blank = q.blank
  root : q'.root = q.root
  kem : q'.kem = q.kem
  check : q'.check = q.check
  streamed : q'.streamed = q.streamed
  place : q'.place = q.place
  mask : q'.mask = q.mask
  square : q'.square = q.square
  digit : q'.digit = q.digit
  lin : q'.lin = q.lin
  const : q'.const = q.const
  decDigits : q'.decDigits = q.decDigits
  decCol : q'.decCol = q.decCol

/-- A plan whose digests each read one cell, and two for a malformed dealing. -/
structure Family (q : (I → D) → Plan F τ) : Prop where
  same : ∀ h h', Same (q h) (q h')
  run : ∀ n J, Dec Set.univ 1 fun h => (q h).run n J
  part : ∀ y, Dec Set.univ 1 fun h => (q h).part y
  id : ∀ r i d, Dec Set.univ 1 fun h => (q h).id r i d
  junk : ∀ r i u, Dec Set.univ 2 fun h => (q h).junk r i u
  junky : Dec Set.univ 1 fun h => (q h).junky
  counted : ∀ r y, Dec Set.univ 1 fun h => (q h).counted r y
  slice : ∀ y, Dec Set.univ 1 fun h => (q h).slice y
  read : ∀ c y, Dec Set.univ 1 fun h => (q h).read c y
  go : ∀ c y, Dec Set.univ 1 fun h => (q h).go c y

/-- The digests that name the contexts of m. -/
def names (q : Plan F τ) (m : Member F τ) : τ.Run × τ.Counted × τ.Go :=
  (runOf q m, countedOf q m, q.go (countedOf q m) (m.squares.getD 0))

/-! ## The digests apart from the rest of a plan -/

variable (F τ) in
structure Digs where
  run : τ.Name → (F → Option τ.EK) → τ.Run
  part : Option (Part F τ) → τ.PartD
  id : τ.Run → F → Dealing F τ → τ.Id
  junk : τ.Run → F → τ.Junk → τ.Id
  junky : τ.SliceD → Prop
  counted : τ.Run → (F → Option τ.Id) → τ.Counted
  slice : Option (Slice F τ) → τ.SliceD
  read : τ.Counted → (F → Option (F → τ.SliceD)) → τ.Read
  go : τ.Counted → (Slot τ → F) → τ.Go
/-- The plan q with the digests d. -/
def dg (q : Plan F τ) (d : Digs F τ) : Plan F τ := { q with
  run := d.run, part := d.part, id := d.id, junk := d.junk, junky := d.junky, counted := d.counted, slice := d.slice
  read := d.read, go := d.go }
def digs (q : Plan F τ) : Digs F τ := ⟨q.run, q.part, q.id, q.junk, q.junky, q.counted, q.slice, q.read, q.go⟩
theorem Same.eq {q q' : Plan F τ} (s : Same q q') : q' = dg q (digs q') := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := s
  cases q; cases q'
  dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
  subst_vars
  rfl
/-- The plan q with the one run r. -/
def atRun (q : Plan F τ) (r : τ.Run) : Plan F τ := { q with run := fun _ _ => r }

section Tools
variable {β X : Type} {l : List F} {n : ℕ}
theorem optN {g : X → (I → D) → β} (d : ∀ x, Dec Set.univ n (g x)) : ∀ o : Option X, Dec Set.univ n fun h => o.map (g · h)
  | none => .const fun _ _ _ _ => rfl
  | some x => (d x).of fun _ _ _ _ w => congrArg some w
/-- Values at the places of l where o has one. -/
theorem dec_at {g : F → X → (I → D) → β} (d : ∀ j x, Dec Set.univ n (g j x)) {o : F → Option X} (ho : ∀ j ∉ l, o j = none) :
    Dec Set.univ (l.length * n) fun h j => (o j).map (g j · h) :=
  .pi (f := fun j h => (o j).map (g j · h)) l (fun j _ => optN (d j) _) fun j c _ _ _ _ => by simp only [ho j c, Option.map_none]
/-- Values at the places of l, and one value elsewhere. -/
theorem dec_fun {g : F → (I → D) → β} (k : ∀ j ∈ l, Dec Set.univ n (g j)) {b : (I → D) → β} (hb : Dec Set.univ 1 b)
    (e : ∀ j ∉ l, ∀ h, g j h = b h) : Dec Set.univ (1 + l.length * n) fun h j => g j h :=
  hb.bind fun _ _ => .pi l (fun j c => (k j c).sub (Set.subset_univ _)) fun j c h x h' y => by rw [e j c, e j c, x.2, y.2]
end Tools

section Fixed
variable {q₀ : Plan F τ} {d : (I → D) → Digs F τ} (fam : Family fun h => dg q₀ (d h)) {l : List F}
  (hl : ∀ j ∈ q₀.committee, j ∈ l) {m : Member F τ} {H : _root_.Seed.Phase.Tables F τ} {e : Env F τ}
  {x : Step → F → Option (Got F τ)}

theorem off (hl : ∀ j ∈ q₀.committee, j ∈ l) {j : F} (c : j ∉ l) : j ∉ active q₀ m := fun a => c (hl j (mem_sdiff.1 a).1)

include fam
theorem d_run (m : Member F τ) : Dec Set.univ 1 fun h => runOf (dg q₀ (d h)) m :=
  fam.run (nameOf q₀ m) (frameOf q₀ m).joins
theorem d_ids (r) {o : F → Option (Dealing F τ)} (ho : ∀ j ∉ l, o j = none) :
    Dec Set.univ l.length fun h i => (o i).map ((d h).id r i) :=
  (dec_at (g := fun i u h => (d h).id r i u) (fun i u => fam.id r i u) ho).le (by omega)
theorem d_parts {o : F → Option (Part F τ)} (ho : ∀ j ∉ l, o j = none) :
    Dec Set.univ (l.length + 1) fun h j => (d h).part (o j) :=
  (dec_fun (g := fun j h => (d h).part (o j)) (fun j _ => fam.part (o j)) (fam.part none) fun j c _ => by rw [ho j c]; rfl).le
    (by omega)
theorem d_slices {o : F → Option (Slice F τ)} (ho : ∀ j ∉ l, o j = none) :
    Dec Set.univ (l.length + 1) fun h j => (d h).slice (o j) :=
  (dec_fun (g := fun j h => (d h).slice (o j)) (fun j _ => fam.slice (o j)) (fam.slice none) fun j c _ => by rw [ho j c]; rfl).le
    (by omega)
theorem d_counted (hm : ∀ j ∉ l, m.held j = none) :
    Dec Set.univ (l.length + 2) fun h => (runOf (dg q₀ (d h)) m, countedOf (dg q₀ (d h)) m) := by
  have d1 := (d_run fam m).next (fun h => runOf (dg q₀ (d h)) m) (fun r h i => (m.held i).map ((d h).id r i))
    (fun _ _ w => w) fun h => d_ids fam _ hm
  have d2 := d1.next (fun h => (runOf (dg q₀ (d h)) m, fun i => (m.held i).map ((d h).id (runOf (dg q₀ (d h)) m) i)))
    (fun a h => (d h).counted a.1 a.2) (fun _ _ w => w) fun h => fam.counted _ _
  exact (d2.of fun h _ h' _ w => Prod.ext (congrArg (·.1.1) w) (congrArg (·.2) w)).le (by omega)
theorem d_go (hm : ∀ j ∉ l, m.held j = none) (y) : Dec Set.univ (l.length + 3) fun h =>
    (runOf (dg q₀ (d h)) m, countedOf (dg q₀ (d h)) m, (d h).go (countedOf (dg q₀ (d h)) m) y) :=
  ((d_counted fam hm).next (fun h => countedOf (dg q₀ (d h)) m) (fun c h => (d h).go c y)
    (fun _ _ w => congrArg (·.2) w) fun _ => fam.go _ _).of fun _ _ _ _ w =>
      Prod.ext (congrArg (·.1.1) w) (Prod.ext (congrArg (·.1.2) w) (congrArg (·.2) w))

include hl
theorem d_recorded : Dec Set.univ (2 * l.length + 2) fun h => (runOf (dg q₀ (d h)) m, recorded (dg q₀ (d h)) m) := by
  let g (r : τ.Run) (h : I → D) (i : F) : Option τ.Id := if i ∈ active q₀ m then match m.seen .deal i with
    | some (_, .deal u) => some ((d h).id r i u) | some (_, .malformed _ u) => some ((d h).junk r i u)
    | _ => none else none
  have d1 := (d_run fam m).next (m := l.length * 2) (fun h => runOf (dg q₀ (d h)) m) g (fun _ _ w => w) fun h => by
    generalize runOf (dg q₀ (d h)) m = r
    refine .pi (f := fun i h => g r h i) l (fun i _ => ?_) fun i c _ _ _ _ => by simp only [g, if_neg (off hl c)]
    simp only [g]
    split
    · split
      · exact ((fam.id _ _ _).of fun _ _ _ _ w => congrArg some w).le (by omega)
      · exact (fam.junk _ _ _).of fun _ _ _ _ w => congrArg some w
      · exact .const fun _ _ _ _ => rfl
    · exact .const fun _ _ _ _ => rfl
  have d2 := d1.next (fun h => (runOf (dg q₀ (d h)) m, g (runOf (dg q₀ (d h)) m) h))
    (fun a h => (d h).counted a.1 a.2) (fun _ _ w => w) fun h => fam.counted _ _
  exact (d2.of fun h _ h' _ w => Prod.ext (congrArg (·.1.1) w) (congrArg (·.2) w)).le (by omega)

theorem d_catchUp (y : Inbox F τ) : Dec Set.univ (2 * l.length + 3) fun h => catchUp (dg q₀ (d h)) m y := by
  let m₁ := note q₀ (late q₀ m y (.name (nameOf q₀ m)) .join) y (.name (nameOf q₀ m)) .decide
  let J := joinsIn q₀ m₁ (under y (.name (nameOf q₀ m₁))).1
  let m₂ : Member F τ := { m₁ with joins := m₁.joins <|> some J }
  let mid (r : τ.Run) := late q₀ (late q₀ m₂ y (.run r) .deal) y (.run r) .state
  let fin (n : Member F τ) (c : τ.Counted) := note q₀ (late q₀ n y (.counted c) .spread) y (.counted c) .gather
  have eq (h) : catchUp (dg q₀ (d h)) m y = if m₁.joins = none ∧ (q₀.timely ∨ ∃ j ∈ active q₀ m₁, J j = none) then m₁
      else fin (mid (runOf (dg q₀ (d h)) m₂)) (recorded (dg q₀ (d h)) (mid (runOf (dg q₀ (d h)) m₂))) := rfl
  have d1 := (d_run fam m₂).next (fun h => runOf (dg q₀ (d h)) m₂)
    (fun r h => (runOf (dg q₀ (d h)) (mid r), recorded (dg q₀ (d h)) (mid r))) (fun _ _ w => w)
    fun h => d_recorded fam hl
  refine (d1.of fun h _ h' _ w => ?_).le (by omega)
  obtain ⟨w1, w2⟩ := Prod.mk.inj w
  rw [eq, eq, (Prod.mk.inj w2).2, w1]

/-! ### Dealings and the replay -/

omit fam hl in
theorem parts_off {q : Plan F τ} {fr : Frame F τ} {i s j} (c : j ∉ fr.active) : parts q H fr i s j = none :=
  if_neg fun a => c (mem_of_mem_erase a)
/-- A dealing with the digests P of its parts. -/
def dealWith (q : Plan F τ) (H : _root_.Seed.Phase.Tables F τ) (fr : Frame F τ) (i : F) (s : τ.Bs) (P : F → τ.PartD) :
    Dealing F τ :=
  (P, fun κ x => if x ∈ nodes q fr κ i then (sharing q H fr i s κ x).2 +
    q.check fr.active κ (H.weigh (fr.run q) κ i P) (sharing q H fr i s κ x).1 else 0)
/-- The dealing under the run r. -/
def dealAt (q₀ : Plan F τ) (u : Digs F τ) (H : _root_.Seed.Phase.Tables F τ) (fr : Frame F τ) (r : τ.Run) (i : F)
    (s : τ.Bs) : Dealing F τ := dealWith (atRun q₀ r) H fr i s fun j => u.part (parts (atRun q₀ r) H fr i s j)
omit fam hl in
theorem dealing_at (u : Digs F τ) (fr : Frame F τ) (i s) :
    dealing (dg q₀ u) H fr i s = dealAt q₀ u H fr (fr.run (dg q₀ u)) i s := rfl
theorem d_dealAt (n : Member F τ) (r i s) : Dec Set.univ (l.length + 1) fun h => dealAt q₀ (d h) H (frameOf q₀ n) r i s :=
  (d_parts fam (o := parts (atRun q₀ r) H (frameOf q₀ n) i s) fun _ c => parts_off (off hl c)).of fun _ _ _ _ w =>
    congrArg (dealWith (atRun q₀ r) H (frameOf q₀ n) i s) w
/-- The points of true dealings, from the dealings D. -/
def shareWith (q : Plan F τ) (H : _root_.Seed.Phase.Tables F τ) (fr : Frame F τ) (sd : F → Option τ.Bs)
    (D : F → Option (Dealing F τ)) (j i : F) : Option (Shares F τ) := (sd i).bind fun si => (sd j).bind fun sj =>
  if i = j then some fun κ => (sharing q H fr i si κ i).1 else
    (D i).bind fun u => (parts q H fr i si j).bind (checked q H fr i u j sj)
omit fam hl in
theorem trueShare_eq (u : Digs F τ) (sd) : trueShare (dg q₀ u) H m sd =
    shareWith (atRun q₀ (runOf (dg q₀ u) m)) H (frameOf q₀ m) sd (trueDeal (dg q₀ u) H m sd) := by
  funext j i
  unfold trueShare shareWith trueDeal
  cases sd i <;> rfl
omit fam hl in
theorem trueSlices_eq (u : Digs F τ) (sd j) : trueSlices (dg q₀ u) H m sd j =
    slices (active q₀ m) (maskedOf q₀ (active q₀ m) (trueShare (dg q₀ u) H m sd j)) := rfl

/-- What a replay reads. -/
def replayed (q : Plan F τ) (H : _root_.Seed.Phase.Tables F τ) (m : Member F τ) (sd : F → Option τ.Bs) (l : List F) :=
  (runOf q m, recorded q m, trueDeal q H m sd, trueSlices q H m sd, trueId q H m sd, trueRead q H m sd,
    fun i r => if i ∈ l then q.slice (trueSlices q H m sd i r) else q.slice none)
theorem d_replay {sd : F → Option τ.Bs} (hs : ∀ j ∉ l, sd j = none) :
    Dec Set.univ (3 * (l.length + 2) ^ 2) fun h => replayed (dg q₀ (d h)) H m sd l := by
  have d1 := (d_recorded fam hl (m := m)).next (fun h => runOf (dg q₀ (d h)) m)
    (fun r h i => (sd i).map fun s => dealAt q₀ (d h) H (frameOf q₀ m) r i s) (fun _ _ w => congrArg (·.1) w)
    fun h => dec_at (g := fun i s h' => dealAt q₀ (d h') H (frameOf q₀ m) _ i s) (fun i s => d_dealAt fam hl m _ i s) hs
  have d2 : Dec Set.univ _ fun h => (runOf (dg q₀ (d h)) m, recorded (dg q₀ (d h)) m, trueDeal (dg q₀ (d h)) H m sd,
      trueSlices (dg q₀ (d h)) H m sd) := d1.of fun h _ h' _ w => by
    obtain ⟨w1, w2⟩ := Prod.mk.inj w
    obtain ⟨w0, w1⟩ := Prod.mk.inj w1
    have w3 : trueDeal (dg q₀ (d h')) H m sd = trueDeal (dg q₀ (d h)) H m sd := w2
    have w4 : trueSlices (dg q₀ (d h')) H m sd = trueSlices (dg q₀ (d h)) H m sd := funext fun j => by
      rw [trueSlices_eq, trueSlices_eq, trueShare_eq, trueShare_eq, w0, w3]
    rw [w0, w1, w3, w4]
  have d3 := d2.next (m := l.length) (fun h => (runOf (dg q₀ (d h)) m, trueDeal (dg q₀ (d h)) H m sd))
    (fun a h i => (a.2 i).map ((d h).id a.1 i)) (fun _ _ w => Prod.ext (congrArg (·.1) w) (congrArg (·.2.2.1) w))
    fun h => d_ids fam _ fun j c => by simp only [trueDeal, hs j c, Option.map_none]
  have d4 := d3.next (m := 1 + l.length * (l.length + 1)) (fun h => trueSlices (dg q₀ (d h)) H m sd)
    (fun a h i r => if i ∈ l then (d h).slice (a i r) else (d h).slice none) (fun _ _ w => congrArg (·.1.2.2.2) w)
    fun h => by
      have o : ∀ i, ∀ r ∉ l, trueSlices (dg q₀ (d h)) H m sd i r = none := fun i r c => if_neg (off hl c)
      generalize trueSlices (dg q₀ (d h)) H m sd = a at o
      refine dec_fun (g := fun i h r => if i ∈ l then (d h).slice (a i r) else (d h).slice none)
        (b := fun h _ => (d h).slice none) (fun i c => ?_)
        ((fam.slice none).of fun _ _ _ _ w => funext fun _ => w) fun i c _ => by simp only [if_neg c]
      simp only [if_pos c]
      exact d_slices fam (o i)
  have rd (h) : trueRead (dg q₀ (d h)) H m sd = (d h).read (recorded (dg q₀ (d h)) m) fun j => if j ∈ active q₀ m then
      some fun r => if j ∈ l then (d h).slice (trueSlices (dg q₀ (d h)) H m sd j r) else (d h).slice none else none := by
    refine congrArg ((d h).read _) (funext fun j => ?_)
    by_cases c : j ∈ active q₀ m
    · rw [if_pos c, if_pos (show j ∈ active (dg q₀ (d h)) m from c)]
      simp only [if_pos (hl j (mem_sdiff.1 c).1)]
      rfl
    · rw [if_neg c, if_neg (show j ∉ active (dg q₀ (d h)) m from c)]
  have d5 := d4.next (fun h => (recorded (dg q₀ (d h)) m,
      fun i r => if i ∈ l then (d h).slice (trueSlices (dg q₀ (d h)) H m sd i r) else (d h).slice none))
    (fun a h => (d h).read a.1 fun j => if j ∈ active q₀ m then some (a.2 j) else none)
    (fun _ _ w => Prod.ext (congrArg (·.1.1.2.1) w) (congrArg (·.2) w)) fun h => fam.read _ _
  refine (d5.of fun h _ h' _ w => ?_).le (by nlinarith)
  simp only [Prod.mk.injEq] at w
  obtain ⟨⟨⟨⟨w1, w2, w3, w4⟩, w5⟩, w6⟩, w7⟩ := w
  exact Prod.ext w1 (Prod.ext w2 (Prod.ext w3 (Prod.ext w4 (Prod.ext w5 (Prod.ext
    ((rd h').trans (w7.trans (rd h).symm)) w6)))))

omit fam hl in
theorem compare_congr {q : Plan F τ} {s c} {b b' : F → Option (Body F τ)} (e : ∀ j ∈ active q m, b j = b' j) :
    Phase.compare q m s c b = Phase.compare q m s c b' := by
  unfold Phase.compare
  dsimp only
  rw [filter_congr (p := fun j => ∃ x ∈ m.seen s j, ∃ y ∈ b j, x ≠ (c, y)) (q := fun j => ∃ x ∈ m.seen s j, ∃ y ∈ b' j, x ≠ (c, y))
    fun j a => by rw [e j a], filter_congr (p := fun j => m.seen s j = none ∨ b j = none)
    (q := fun j => m.seen s j = none ∨ b' j = none) fun j a => by rw [e j a]]
omit fam in
theorem replay_congr {u u' : Digs F τ} {sd two} (w : replayed (dg q₀ u') H m sd l = replayed (dg q₀ u) H m sd l) :
    replay (dg q₀ u') H m sd two = replay (dg q₀ u) H m sd two := by
  simp only [replayed, Prod.mk.injEq] at w
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := w
  have w8 : trueShare (dg q₀ u') H m sd = trueShare (dg q₀ u) H m sd := by rw [trueShare_eq, trueShare_eq, w1, w3]
  have c (v : Digs F τ) : Phase.compare (dg q₀ v) m = Phase.compare q₀ m := rfl
  have a (v : Digs F τ) : active (dg q₀ v) m = active q₀ m := rfl
  have sp : Phase.compare q₀ m .spread (.counted (recorded (dg q₀ u) m))
      (fun j => some (.spread fun r => (dg q₀ u').slice (trueSlices (dg q₀ u) H m sd j r))) =
      Phase.compare q₀ m .spread (.counted (recorded (dg q₀ u) m))
      (fun j => some (.spread fun r => (dg q₀ u).slice (trueSlices (dg q₀ u) H m sd j r))) :=
    compare_congr fun j k => by
      have := congrFun w7 j
      simp only [if_pos (hl j (mem_sdiff.1 k).1), w4] at this
      rw [this]
  have st : statements (dg q₀ u') H m sd = statements (dg q₀ u) H m sd := by
    unfold statements; rw [w5, w8]; rfl
  have rs : results (dg q₀ u') H m sd = results (dg q₀ u) H m sd := by
    unfold results; rw [w4, w6]; rfl
  unfold replay
  rw [c, c, w1, w2, w3, w4, w8, st, rs, sp]
  rfl

omit fam hl in
theorem ctx_names {u u' : Digs F τ} (w : names (dg q₀ u') m = names (dg q₀ u) m) :
    context (dg q₀ u') m = context (dg q₀ u) m := by
  simp only [names, Prod.mk.injEq] at w
  funext s
  cases s <;> first | rfl | exact congrArg Ctx.run w.1 | exact congrArg Ctx.counted w.2.1 | exact congrArg Ctx.go w.2.2

/-! ### The steps -/

omit fam hl in
theorem go_post (u : Digs F τ) (y : Slot τ → F) (w : Bool) : context (dg q₀ u) { m with squares := some y, went := w } .digits =
    .go (u.go (countedOf (dg q₀ u) m) y) := rfl
omit hl in
theorem d_follow (hm : ∀ j ∉ l, m.held j = none) : Dec Set.univ (l.length + 3) fun h => follow (dg q₀ (d h)) e m x := by
  refine (d_go fam hm ((m.squares <|> decoded q₀ m x).getD 0)).of fun h _ h' _ w => ?_
  have w := (Prod.mk.inj (Prod.mk.inj w).2).2
  have c (u : Digs F τ) : follow (dg q₀ u) e m x = if q₀.T ≤ votes q₀ m x none then reveal q₀ e m else
      match m.values, m.squares <|> decoded q₀ m x with
      | some a, some y => if q₀.T ≤ votes q₀ m x (some (u.go (countedOf (dg q₀ u) m) y)) then
          some ({ m with squares := some y, went := true, last := some .digits },
            some (.go (u.go (countedOf (dg q₀ u) m) y), .digits fun l => a (q₀.digit l), fun _ => none, fun _ => none))
        else pause { m with squares := some y }
      | _, _ => pause m := rfl
  rw [c, c]
  generalize (m.squares <|> decoded q₀ m x) = o at w
  cases o with
  | none => cases m.values <;> rfl
  | some y => cases m.values with
    | none => rfl
    | some a => dsimp only [Option.getD_some] at w ⊢; rw [w]
theorem d_deal : Dec Set.univ (l.length + 2) fun h => deal (dg q₀ (d h)) H e m x := by
  let n : Member F τ := { m with joins := some (joinsIn q₀ m x) }
  have c (u : Digs F τ) : deal (dg q₀ u) H e m x = if ∃ j ∈ active q₀ m, joinsIn q₀ m x j = none then void q₀ m else
      if joinsIn q₀ m x e.me ≠ some (keyPair q₀ H (nameOf q₀ m) e.me (seedOf q₀ e m)).1 then pause m else
      some ({ n with last := some .deal }, some (.run (runOf (dg q₀ u) n),
        .deal (dealAt q₀ u H (frameOf q₀ n) (runOf (dg q₀ u) n) e.me (seedOf q₀ e n)),
        parts (atRun q₀ (runOf (dg q₀ u) n)) H (frameOf q₀ n) e.me (seedOf q₀ e n), fun _ => none)) := rfl
  refine (((d_run fam n).next (fun h => runOf (dg q₀ (d h)) n)
    (fun r h => dealAt q₀ (d h) H (frameOf q₀ n) r e.me (seedOf q₀ e n)) (fun _ _ w => w)
    fun h => d_dealAt fam hl n _ _ _).of fun h _ h' _ w => ?_).le (by omega)
  obtain ⟨w1, w2⟩ := Prod.mk.inj w
  rw [c, c, w2, w1]
/-- The digests of the parts and slices that came at the step s. -/
def came (u : Digs F τ) (l : List F) (x : Step → F → Option (Got F τ)) (s : Step) :=
  (u.junky, fun j => if j ∈ l then some (u.part ((x s j).bind (·.2.1)), u.slice ((x s j).bind (·.2.2))) else none)
omit hl in
theorem d_came (s : Step) : Dec Set.univ (2 * l.length + 1) fun h => came (d h) l x s := by
  refine (fam.junky.pair (.pi (m := 2) (f := fun j h => if j ∈ l then
    some ((d h).part ((x s j).bind (·.2.1)), (d h).slice ((x s j).bind (·.2.2))) else none) l (fun j c => ?_)
    fun j c _ _ _ _ => by simp only [if_neg c])).le (by omega)
  simp only [if_pos c]
  exact ((fam.part _).pair (fam.slice _)).of fun _ _ _ _ w => congrArg some w
section Came
variable {u u' : Digs F τ} {s : Step} (w : came u' l x s = came u l x s)
omit fam
include w
theorem came_at {j a} (hj : j ∈ active q₀ m) (k : x s j = some a) :
    u'.part a.2.1 = u.part a.2.1 ∧ u'.slice a.2.2 = u.slice a.2.2 := by
  have := congrFun (Prod.mk.inj w).2 j
  simp only [if_pos (hl j (mem_sdiff.1 hj).1), k, Option.bind_some] at this
  exact Prod.mk.inj (Option.some.inj this)
theorem came_iff {j b a c} (hj : j ∈ active q₀ m) (k : x s j = some (b, a, c)) (y) :
    Came (dg q₀ u') y a c ↔ Came (dg q₀ u) y a c := by
  have e1 : (dg q₀ u').slice c = (dg q₀ u).slice c := (came_at hl w hj k).2
  have e2 : (dg q₀ u').junky = (dg q₀ u).junky := (Prod.mk.inj w).1
  unfold Came
  rw [e1, e2]
theorem lacking_iff : Lacking (dg q₀ u') e m x s ↔ Lacking (dg q₀ u) e m x s := by
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rcases k : x s j with _ | ⟨b, a, c⟩
  · rfl
  cases b
  case deal => exact not_congr (by rw [show (dg q₀ u').part a = (dg q₀ u).part a from (came_at hl w hj k).1])
  case spread => exact not_congr (came_iff hl w hj k _)
  all_goals rfl
end Came
theorem d_state : Dec Set.univ (3 * l.length + 2) fun h => state (dg q₀ (d h)) H e m x := by
  let o (i : F) : Option (Dealing F τ) := if i ∈ l then match x .deal i with | some (.deal u, _) => some u | _ => none else none
  have d1 := ((d_came fam (l := l) (x := x) .deal).pair (d_run fam m)).next (m := l.length)
    (fun h => runOf (dg q₀ (d h)) m) (fun r h i => (o i).map ((d h).id r i)) (fun _ _ w => congrArg (·.2) w)
    fun h => d_ids fam _ fun j c => if_neg c
  refine (d1.of fun h _ h' _ w => ?_).le (by omega)
  obtain ⟨w1, w3⟩ := Prod.mk.inj w
  obtain ⟨w1, w2⟩ := Prod.mk.inj w1
  have r (i) : receive (dg q₀ (d h')) H e m x i = receive (dg q₀ (d h)) H e m x i := by
    have c (u : Digs F τ) : receive (dg q₀ u) H e m x i = if i ∉ active q₀ m then none else match x .deal i with
      | some (.deal v, y, _) =>
        if i = e.me then some (v, some fun κ => (sharing (atRun q₀ (runOf (dg q₀ u) m)) H (frameOf q₀ m) i
          (seedOf q₀ e m) κ i).1, true)
        else if u.part y = v.1 e.me then some (v, y.bind (checked (atRun q₀ (runOf (dg q₀ u) m)) H (frameOf q₀ m) i v e.me
          (seedOf q₀ e m)), true)
        else some (v, none, false)
      | _ => none := rfl
    rw [c, c, w2]
    split
    · rfl
    · split
      · rename_i hi _ v y z k
        rw [show (d h').part y = (d h).part y from (came_at hl w1 (not_not.1 hi) k).1]
      · rfl
  have r' := funext r
  have t (i) : ((receive (dg q₀ (d h)) H e m x i).bind fun r => if r.2.2 then
      some (r.2.1.isSome, (d h').id (runOf (dg q₀ (d h)) m) i r.1) else none) =
      (receive (dg q₀ (d h)) H e m x i).bind fun r => if r.2.2 then
        some (r.2.1.isSome, (d h).id (runOf (dg q₀ (d h)) m) i r.1) else none := by
    rcases k : receive (dg q₀ (d h)) H e m x i with _ | v
    · rfl
    obtain ⟨a1, y, z, a2, -⟩ := receive_eq k
    have := congrFun w3 i
    simp only [o, if_pos (hl i (mem_sdiff.1 a1).1), a2, Option.map_some, w2] at this
    simp only [Option.bind_some, Option.some.inj this]
  have c (u : Digs F τ) : state (dg q₀ u) H e m x = some ({ m with
      held := fun i => (receive (dg q₀ u) H e m x i).map (·.1)
      shares := fun i => (receive (dg q₀ u) H e m x i).bind (·.2.1), last := some .state },
      some (.run (runOf (dg q₀ u) m), .state fun i => (receive (dg q₀ u) H e m x i).bind fun r =>
        if r.2.2 then some (r.2.1.isSome, u.id (runOf (dg q₀ u) m) i r.1) else none, fun _ => none, fun _ => none)) := rfl
  rw [c, c, r', w2, funext t]
theorem d_spread (hm : ∀ j ∉ l, m.held j = none) : Dec Set.univ (3 * l.length + 3) fun h => spread (dg q₀ (d h)) m x := by
  let sl := slices (active q₀ m) (maskedOf q₀ (active q₀ m) m.shares)
  have d1 := ((d_counted fam hm).next (m := l.length) (fun h => runOf (dg q₀ (d h)) m)
    (fun r h i => (m.held i).map ((d h).id r i)) (fun _ _ w => congrArg (·.1) w) fun h => d_ids fam _ hm).pair
    (d_slices fam (l := l) (o := sl) fun j c => if_neg (off hl c))
  refine (d1.of fun h _ h' _ w => ?_).le (by omega)
  simp only [Prod.mk.injEq] at w
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := w
  have c (u : Digs F τ) : spread (dg q₀ u) m x = if ∀ i ∈ active q₀ m, (m.shares i).isSome ∧ ∃ v ∈ m.held i,
      ∀ j ∈ active q₀ m, ∃ y a, x .state j = some (.state y, a) ∧ y i = some (true, u.id (runOf (dg q₀ u) m) i v) then
      some ({ m with values := some (valuesOf q₀ (active q₀ m) m.shares), last := some .spread },
        some (.counted (countedOf (dg q₀ u) m), .spread fun j => u.slice (sl j), fun _ => none, sl))
      else void q₀ m := rfl
  rw [c, c, w2, w4]
  refine if_congr (forall₂_congr fun i _ => and_congr_right fun _ => exists_congr fun v => and_congr_right fun k => ?_)
    rfl rfl
  have := congrFun w3 i
  rw [show m.held i = some v from k] at this
  rw [show (d h').id (runOf (dg q₀ (d h')) m) i v = _ from Option.some.inj this]
theorem d_gather (hm : ∀ j ∉ l, m.held j = none) : Dec Set.univ (3 * l.length + 4) fun h => gather (dg q₀ (d h)) e m x := by
  have d1 := ((d_came fam (l := l) (x := x) .spread).pair (d_counted fam hm)).next
    (fun h => countedOf (dg q₀ (d h)) m) (fun c h => (d h).read c (headsIn q₀ m x)) (fun _ _ w => congrArg (·.2.2) w)
    fun h => fam.read _ _
  refine (d1.of fun h _ h' _ w => ?_).le (by omega)
  simp only [Prod.mk.injEq] at w
  obtain ⟨⟨w1, -, w2⟩, w3⟩ := w
  have c (u : Digs F τ) : gather (dg q₀ u) e m x = some ({ m with last := some .gather },
      some (.counted (countedOf (dg q₀ u) m), .gather (if ∀ j ∈ active q₀ m, ∃ y a c,
        x .spread j = some (.spread y, a, c) ∧ Came (dg q₀ u) (y e.me) a c then
        some (u.read (countedOf (dg q₀ u) m) (headsIn q₀ m x), result (active q₀ m) fun j => (x .spread j).bind (·.2.2))
        else none), fun _ => none, fun _ => none)) := rfl
  rw [c, c, w3, w2, if_congr (forall₂_congr fun j hj => exists₃_congr fun y a c => and_congr_right fun k =>
    came_iff hl w1 hj k _) rfl rfl]
omit hl in
theorem d_decide (hm : ∀ j ∉ l, m.held j = none) : Dec Set.univ (2 * l.length + 6) fun h => Phase.decide (dg q₀ (d h)) e m x := by
  refine (((d_go fam hm ((decoded q₀ m x).getD 0)).pair (d_follow fam (e := e) (x := x) hm)).of fun h _ h' _ w => ?_).le
    (by omega)
  simp only [Prod.mk.injEq] at w
  obtain ⟨⟨-, -, w1⟩, w2⟩ := w
  have c (u : Digs F τ) : Phase.decide (dg q₀ u) e m x = match decoded q₀ m x with
      | some y => some ({ m with squares := some y, last := some .decide },
          some (.name (nameOf q₀ m), .decide (some (u.go (countedOf (dg q₀ u) m) y)), fun _ => none, fun _ => none))
      | none => if ¬ q₀.timely ∧ ∃ j ∈ active q₀ m, x .gather j = none then follow (dg q₀ u) e m x else void q₀ m := rfl
  rw [c, c, w2]
  generalize decoded q₀ m x = o at w1
  cases o with
  | none => rfl
  | some y => dsimp only [Option.getD_some] at w1 ⊢; rw [w1]
theorem d_spreadKeys (hm : ∀ j ∉ l, m.held j = none) :
    Dec Set.univ (2 * l.length + 4) fun h => spreadKeys (dg q₀ (d h)) e m x := by
  have c (u : Digs F τ) : spreadKeys (dg q₀ u) e m x = (q₀.decDigits (digitsIn q₀ m x)).bind fun W =>
      m.values.bind fun a => m.squares.bind fun y => some ({ m with digits := some (W 0), last := some .spreadKeys },
        some (.go (u.go (countedOf (dg q₀ u) m) (m.squares.getD 0)),
          .spreadKeys (e.tails.map fun _ j => u.slice (keyList q₀ e m y (W 0) a j)), fun _ => none,
          keyList q₀ e m y (W 0) a)) := rfl
  simp only [c]
  rcases q₀.decDigits (digitsIn q₀ m x) with _ | W
  · exact .const fun _ _ _ _ => rfl
  rcases m.values with _ | a
  · exact .const fun _ _ _ _ => rfl
  have g := d_go fam hm (m.squares.getD 0)
  generalize m.squares.getD 0 = z at g ⊢
  rcases m.squares with _ | y
  · exact .const fun _ _ _ _ => rfl
  refine ((g.pair (d_slices fam (l := l) (o := keyList q₀ e m y (W 0) a) fun j k => ?_)).of fun h _ h' _ w => ?_).le
    (by omega)
  · unfold keyList
    cases e.tails
    · rfl
    · exact if_neg (off hl k)
  simp only [Prod.mk.injEq] at w
  have k := fun j => congrFun w.2 j
  simp only [Option.bind_some, w.1.2.2, k]
theorem d_gatherKeys (hm : ∀ j ∉ l, m.held j = none) :
    Dec Set.univ (3 * l.length + 4) fun h => gatherKeys (dg q₀ (d h)) e m x := by
  refine (((d_came fam (l := l) (x := x) .spreadKeys).pair (d_go fam hm (m.squares.getD 0))).of
    fun h _ h' _ w => ?_).le (by omega)
  simp only [Prod.mk.injEq] at w
  obtain ⟨w1, -, -, w2⟩ := w
  have c (u : Digs F τ) : gatherKeys (dg q₀ u) e m x =
      if ¬ q₀.timely ∧ q₀.decCol m.squares (keySlicesIn (dg q₀ u) e m x) = none then none else
      some ({ m with last := some .gatherKeys }, some (.go (u.go (countedOf (dg q₀ u) m) (m.squares.getD 0)),
        .gatherKeys ((q₀.decCol m.squares (keySlicesIn (dg q₀ u) e m x)).map (· 0)), fun _ => none, fun _ => none)) := rfl
  have k : keySlicesIn (dg q₀ (d h')) e m x = keySlicesIn (dg q₀ (d h)) e m x := funext fun j => by
    unfold keySlicesIn
    refine if_ctx_congr Iff.rfl (fun hj => ?_) fun _ => rfl
    split
    · rename_i y a z k
      rcases z with _ | z
      · rfl
      simp only [Option.filter_some, show (dg q₀ (d h')).slice (some z) = (dg q₀ (d h)).slice (some z) from
        (came_at hl w1 hj k).2]
    · rfl
  rw [c, c, k, w2]
omit hl in
theorem d_show : Dec Set.univ 0 fun h => «show» (dg q₀ (d h)) m x := .const fun _ _ _ _ => rfl
theorem d_blame (hm : ∀ j ∉ l, m.held j = none) (y : Inbox F τ) :
    Dec Set.univ (3 * l.length + 6 + 3 * (l.length + 2) ^ 2) fun h => blame (dg q₀ (d h)) H m y := by
  have vw {u u' : Digs F τ} (w : names (dg q₀ u') m = names (dg q₀ u) m) : view (dg q₀ u') m y = view (dg q₀ u) m y := by
    unfold view; rw [ctx_names w]
  have d1 := ((d_go fam hm (m.squares.getD 0)).pair (d_catchUp fam hl (m := m) y)).next
    (fun h => (catchUp (dg q₀ (d h)) m y, seedsIn q₀ m (view (dg q₀ (d h)) m y).1))
    (fun a h => replayed (dg q₀ (d h)) H a.1 a.2 l)
    (fun h h' w => Prod.ext (congrArg (·.2) w) (by rw [vw (congrArg (·.1) w)]))
    fun h => d_replay fam hl fun j c => if_neg (off hl c)
  refine (d1.of fun h _ h' _ w => ?_).le (by omega)
  obtain ⟨w1, w3⟩ := Prod.mk.inj w
  obtain ⟨w1, w2⟩ := Prod.mk.inj w1
  have v := vw w1
  dsimp only at w3
  rw [w2, v] at w3
  have c (u : Digs F τ) : blame (dg q₀ u) H m y =
      let z := replay (dg q₀ u) H (catchUp (dg q₀ u) m y) (seedsIn q₀ m (view (dg q₀ u) m y).1)
        {j ∈ active q₀ m | ∃ a ∈ (view (dg q₀ u) m y).1 .reveal j, ∃ b ∈ (view (dg q₀ u) m y).2 .reveal j, a.1 ≠ b}
      if ¬ q₀.timely ∧ ¬ z.2.2 ⊆ z.1 then pause (catchUp (dg q₀ u) m y) else
      some ({ batch := m.batch + 1, out := m.out ∪ z.1 ∪ if q₀.timely then z.2.1 else ∅, found := some (z.1, z.2.1) },
        none) := rfl
  rw [c, c, w2, v, replay_congr hl w3]

/-- The step after s, on the posts y and with the delivery noted in n. -/
def stepAt (q : Plan F τ) (H : _root_.Seed.Phase.Tables F τ) (e : Env F τ) (n : Member F τ)
    (y : Step → F → Option (Got F τ)) (z : Inbox F τ) : Step → Out F τ
  | .join => deal q H e n y | .deal => state q H e n y | .state => spread q n y | .spread => gather q e n y
  | .gather => Phase.decide q e n y | .decide => follow q e n y | .reveal => blame q H n z
  | .digits => spreadKeys q e n y | .spreadKeys => gatherKeys q e n y | .gatherKeys => «show» q n y | .show => none
theorem d_stepAt (hm : ∀ j ∉ l, m.held j = none) (z s) :
    Dec Set.univ (3 * l.length + 6 + 3 * (l.length + 2) ^ 2) fun h => stepAt (dg q₀ (d h)) H e m x z s := by
  cases s
  exacts [(d_deal fam hl).le (by omega), (d_state fam hl).le (by omega), (d_spread fam hl hm).le (by omega),
    (d_gather fam hl hm).le (by omega), (d_decide fam hm).le (by omega), (d_follow fam hm).le (by omega),
    d_blame fam hl hm z, (d_spreadKeys fam hl hm).le (by omega), (d_gatherKeys fam hl hm).le (by omega),
    (d_show fam).le (by omega), .const fun _ _ _ _ => rfl]
theorem d_round (hm : ∀ j ∉ l, m.held j = none) (z : Inbox F τ) :
    Dec Set.univ (8 * (l.length + 2) ^ 2) fun h => round (dg q₀ (d h)) H e m z := by
  rcases hs : m.last with _ | s
  · have c (u : Digs F τ) : Phase.round (dg q₀ u) H e m z = Phase.join q₀ H e m := by unfold Phase.round; rw [hs]; rfl
    exact .const fun _ _ _ _ => by rw [c, c]
  let y (k : Step → Ctx τ) : Step → F → Option (Got F τ) := fun s => (under z (k s)).1 s
  let n (k : Step → Ctx τ) : Member F τ := if s.noted then note q₀ m z (k s) s else m
  let g (k : Step → Ctx τ) (h : I → D) : Out F τ :=
    if ¬ q₀.timely ∧ s.early ∧ Lacking (dg q₀ (d h)) e (n k) (y k) s then follow (dg q₀ (d h)) e (n k) (y k)
    else stepAt (dg q₀ (d h)) H e (n k) (y k) z s
  have c (h) : Phase.round (dg q₀ (d h)) H e m z = g (context (dg q₀ (d h)) m) h := by
    unfold Phase.round; rw [hs]; cases s <;> rfl
  have hn (k) : ∀ j ∉ l, (n k).held j = none := fun j a => by
    simp only [n]
    split <;> exact hm j a
  have d1 := (d_go fam hm (m.squares.getD 0)).next
    (m := (2 * l.length + 1) + (l.length + 3) + (3 * l.length + 6 + 3 * (l.length + 2) ^ 2))
    (fun h => context (dg q₀ (d h)) m) g (fun _ _ w => ctx_names w) fun h => by
      generalize context (dg q₀ (d h)) m = k
      refine (((d_came fam (l := l) (x := y k) s).pair (d_follow fam (e := e) (x := y k) (hn k))).pair
        (d_stepAt fam hl (H := H) (e := e) (x := y k) (hn k) z s)).of fun h _ h' _ w => ?_
      simp only [Prod.mk.injEq] at w
      simp only [g, w.1.2, w.2, lacking_iff hl w.1.1]
  refine (d1.of fun h _ h' _ w => ?_).le (by nlinarith)
  rw [c, c]
  exact congrArg (·.2) w
end Fixed

/-! ## Any family -/

variable {q : (I → D) → Plan F τ} (fam : Family q) {l : List F} (hl : ∀ h, ∀ j ∈ (q h).committee, j ∈ l)
  {m : Member F τ}

theorem context_of_names {q q' : Plan F τ} (s : Same q q') (h : names q' m = names q m) : context q' m = context q m := by
  rw [s.eq] at h ⊢
  exact ctx_names (u := digs q) h
include fam
/-- A family has the form of one plan with other digests. -/
theorem Family.fixed {β : Type} {n : ℕ} {Φ : Plan F τ → β} (k : ∀ (h₀ : I → D) (d : (I → D) → Digs F τ),
    (Family fun h => dg (q h₀) (d h)) → Dec Set.univ n fun h => Φ (dg (q h₀) (d h))) :
    Dec Set.univ n fun h => Φ (q h) := by
  by_cases a : Nonempty (I → D)
  · obtain ⟨h₀⟩ := a
    have e : q = fun h => dg (q h₀) (digs (q h)) := funext fun h => (fam.same h₀ h).eq
    exact (k h₀ (fun h => digs (q h)) (e ▸ fam)).of fun h _ h' _ w => by
      rw [(fam.same h₀ h).eq, (fam.same h₀ h').eq]; exact w
  · exact .const fun h => absurd ⟨h⟩ a
theorem dec_names (hm : ∀ j ∉ l, m.held j = none) : Dec Set.univ (l.length + 3) fun h => names (q h) m :=
  fam.fixed (Φ := fun q => names q m) fun _ _ f => d_go f hm _
include hl
theorem dec_recorded : Dec Set.univ (2 * l.length + 2) fun h => (runOf (q h) m, recorded (q h) m) :=
  fam.fixed (Φ := fun q => (runOf q m, recorded q m)) fun h₀ _ f => d_recorded f (hl h₀)
theorem dec_catchUp (x : Inbox F τ) : Dec Set.univ (2 * l.length + 4) fun h => catchUp (q h) m x :=
  fam.fixed (Φ := fun q => catchUp q m x) fun h₀ _ f => (d_catchUp f (hl h₀) x).le (by omega)
/-- What the shown seeds give in a replay. -/
theorem dec_replay (H : _root_.Seed.Phase.Tables F τ) {sd : F → Option τ.Bs} (hs : ∀ j ∉ l, sd j = none) :
    Dec Set.univ (3 * (l.length + 2) ^ 2) fun h => (runOf (q h) m, recorded (q h) m, trueDeal (q h) H m sd,
      trueSlices (q h) H m sd, trueId (q h) H m sd, trueRead (q h) H m sd,
      fun i r => if i ∈ l then (q h).slice (trueSlices (q h) H m sd i r) else (q h).slice none) :=
  fam.fixed (Φ := fun q => replayed q H m sd l) fun h₀ _ f => d_replay f (hl h₀) hs
theorem dec_round (hm : ∀ j ∉ l, m.held j = none) (H : _root_.Seed.Phase.Tables F τ) (e : Env F τ) (x : Inbox F τ) :
    Dec Set.univ (8 * (l.length + 2) ^ 2) fun h => round (q h) H e m x :=
  fam.fixed (Φ := fun q => round q H e m x) fun h₀ _ f => d_round f (hl h₀) hm x

end Refine.Seed.BatchTop.Proof.Cells
