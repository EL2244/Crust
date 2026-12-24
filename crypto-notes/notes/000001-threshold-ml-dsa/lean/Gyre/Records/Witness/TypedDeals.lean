import Gyre.Records.Witness.TypedPaths
import Gyre.Records.Proof.TypedSeats
import Gyre.Reshare.Witness.Armed
/-! # Slots, links, the check of a record, and honest dealings that pass the test -/
noncomputable section
namespace Gyre.Records.Typed.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Members View Ext header)
open Gyre.Reshare (Committee)
open Gyre.Keyed (Key Digest spread)
open Gyre.Keyed.Typed (flat embed)
open Gyre.Records.Witness (Le)
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} {w : Scene p π} {b b' : Book p.N π} {σ σ' : Drawn p π}

/-! ## Slots and links -/
variable (w) in
/-- Each drawn key is the key of its slot, is shown, and is signed by the honest party that drew it. -/
def Seeded (σ : Drawn p π) (b : Book p.N π) : Prop := ∀ (a : ℕ) x, σ[a]? = some x →
  ∃ h : a < π.slots, x.2.2.2 = (w.z.kem ⟨a, h⟩).1 ∧ ⟨a, h⟩ ∈ b.shown ∧ x.1 ∉ p.C ∧ Signed w b x.1 .link (.link x.2.1 x.2.2.2)
theorem Seeded.mono (h : Seeded w σ b) (l : Le b b') : Seeded w σ b' := fun a x e =>
  let ⟨k, h1, h2, h3, h4⟩ := h a x e; ⟨k, h1, l.shown h2, h3, h4.mono l⟩
theorem slot_some {P a} (e : σ.slot P = some a) : ∃ x, σ[a.val]? = some x ∧ P x := by simpa using List.find?_some e
theorem Seeded.slot_none (h : Seeded w σ b) {P} (e : σ.slot P = none) {x} (hx : x ∈ σ) : ¬ P x := fun hP => by
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hx
  obtain ⟨k, -⟩ := h a x ha
  simpa [ha, hP] using List.find?_eq_none.1 e ⟨a, k⟩ (List.mem_finRange _)
theorem Seeded.slot_key (h : Seeded w σ b) {P a a' ek} (e : σ.slot P = some a) (hP : ∀ x, P x → x.2.2.2 = ek) (ha : (w.z.kem a').1 = ek) :
    a = a' := by
  obtain ⟨x, hx, hp⟩ := slot_some e
  obtain ⟨k, h1, -⟩ := h _ x hx
  exact w.apart (h1.symm.trans ((hP x hp).trans ha.symm))
theorem Seeded.slot_eq (h : Seeded w σ b) {i u o ek a} (hx : (i, u, o, ek) ∈ σ) (ha : (w.z.kem a).1 = ek) :
    (σ.slot fun x => x.1 = i ∧ x.2.1 = u ∧ x.2.2.2 = ek) = some a := by
  cases e : σ.slot fun x => x.1 = i ∧ x.2.1 = u ∧ x.2.2.2 = ek with
  | none => exact absurd ⟨rfl, rfl, rfl⟩ (h.slot_none e hx)
  | some a' => rw [h.slot_key e (fun y hy => hy.2.2) ha]
/-- The encapsulation that `linkTo` gives. -/
def Scene.toward (w : Scene p π) (σ : Drawn p π) (i : Party p) (u : Digest) (c : Committee p) (ek : π.kem.EK) : π.kem.CT × Key :=
  match σ.slot fun x => x.2.2.2 = ek ∧ x.2.1 = u, σ.slot fun x => x.2.2.2 = ek ∧ x.2.2.1 = some u with
  | some b, _ => w.linkAt c i false b
  | none, some b => w.linkAt c i true b
  | none, none => π.wrap ek 0
theorem gives_linkTo {i} {c : Committee p} (ok : c.Ok) (hi : i ∈ c.members) (a u) {ek} (h : ∀ c, (w.z.kem c).1 = ek → c ∈ b.shown) :
    Gives w b (linkTo σ a i u c ek) (some (w.toward σ i u c ek)) := by
  unfold linkTo Scene.toward
  split <;> rename_i e <;> simp only [*]
  exacts [gives_linkAt ok hi _ _, gives_linkAt ok hi _ _, gives_wrap a h]
theorem Seeded.opens (h : Seeded w σ b) {l u u' o ek a c} (i) (hx : (l, u', o, ek) ∈ σ) (hu : u' = u ∨ o = some u)
    (ha : (w.z.kem a).1 = ek) : Gives w b' (use (.decaps a (w.toward σ i u c ek).1)) (w.toward σ i u c ek).2 := by
  suffices e : w.opens a (w.toward σ i u c ek).1 = (w.toward σ i u c ek).2 from e ▸ gives_decaps _ _
  unfold Scene.toward
  split
  · rename_i e; rw [← h.slot_key e (fun _ x => x.1) ha]; exact opens_linkAt ..
  · rename_i e; rw [← h.slot_key e (fun _ x => x.1) ha]; exact opens_linkAt ..
  · rename_i e e'
    exact (hu.elim (fun x => h.slot_none e hx ⟨rfl, x⟩) fun x => h.slot_none e' hx ⟨rfl, x⟩).elim
/-- The digests of the purpose of a record and of the record. -/
def Scene.purpose (w : Scene p π) (c : Record p π) : Digest := w.hash (.purpose c.label c.origin c.parent c.f c.T c.ids)
def Scene.record (w : Scene p π) (c : Record p π) : Digest := w.hash (.record (w.purpose c) c.links)
theorem gives_named (c : Record p π) : Gives w b (named c) (w.purpose c, w.record c) := (gives_hash _).bind ((gives_hash _).map rfl)
variable [Inhabited π.kem.EK]
variable (w) in
/-- A record that its sheet gives, that passes its check, and whose honest members have drawn their keys for its purpose, after the purpose `o`. -/
structure Listed (σ : Drawn p π) (b : Book p.N π) (o : Option Digest) (c : Record p π) : Prop where
  ok : c.com.Ok
  one : 1 ≤ c.com.f
  inj : Set.InjOn c.keys c.com.members
  seated : c.toSheet.seated w.z.public = c
  links : (everyone c.com).map c.keys = c.links
  ids : (everyone c.com).map c.vk = c.ids.map some
  vk : ∀ l ∈ c.com.members, c.vk l = some (w.z.public l)
  signed : ∀ l ∈ c.com.members, Signed w b l .link (.link (w.purpose c) (c.keys l))
  drawn : ∀ l ∈ c.com.members, l ∉ p.C → (l, w.purpose c, o, c.keys l) ∈ σ
  shown : ∀ l ∈ c.com.members, ∀ a, (w.z.kem a).1 = c.keys l → a ∈ b.shown
theorem Listed.mono {o c} (h : Listed w σ b o c) (s : σ <+: σ') (l : Le b b') : Listed w σ' b' o c :=
  ⟨h.ok, h.one, h.inj, h.seated, h.links, h.ids, h.vk, fun i hi => (h.signed i hi).mono l, fun i hi c => s.subset (h.drawn i hi c),
    fun i hi a e => l.shown (h.shown i hi a e)⟩
/-- The signatures of the members on their keys. -/
def Scene.links (w : Scene p π) (c : Record p π) : Sigs p π := fun l =>
  if l ∈ c.com.members then some (w.on l .link (.link (w.purpose c) (c.keys l))) else none
theorem Listed.checks {o c} (h : Listed w σ b o c) : Gives w b (sound w.enc (w.purpose c) c (w.links c)) True :=
  (Gives.each (v := fun _ => True) fun l => by
    unfold Scene.links
    split <;> rename_i k
    exacts [gives_signed (h.vk l k) (h.signed l k), Gives.pure rfl]).map (eq_true ⟨h.ok, h.one, h.inj, h.links, h.ids, fun _ _ => trivial⟩)

/-! ## A batch whose dealers draw the keys 0 -/
/-- The task, the list, the dealers with the numbers of their processes, the drawn link keys, the purpose before that of the record,
the slots of the dealers and the sharing of the key. -/
structure Bat (p : Setup) (π : Primitives) where
  (duty : Duty p π) (M : Hellos p π) (D : Finset (Party p)) (num : Party p → ℕ) (σ : Drawn p π) (old : Option Digest)
  (slot : Party p → Slot π) (key : Vec 5 Fq[X])
variable (w) (B : Bat p π)
abbrev Bat.com : Committee p := B.duty.who.com
abbrev Bat.rows : ℕ := B.duty.rows B.M
/-- The number of a member in the record. -/
abbrev Bat.no (i : Party p) : ℕ := Typed.num B.com i
def Bat.sid : Digest := w.hash (.list B.duty.task (hellos B.com B.M) (pairs B.com ∅))
def Bat.stream (i l : Party p) : Rows p Fq := if (B.M l).isSome then spread B.rows (w.g (.stream 0 (B.sid w) (B.no i) (B.no l))) else 0
def Bat.poly (i : Party p) : Rows p (Poly p) := fun t => through B.com (listed B.M) i (B.stream w i · t)
def Bat.parcel (i l : Party p) : Parcel π :=
  let e := w.toward B.σ i B.duty.purpose B.duty.who.com (B.duty.who.keys l); let κ := w.g (.kappa 0 (B.sid w) (B.no i) (B.no l))
  ⟨e.1, 0 + w.g (.mask false e.2 e.1 (B.sid w) (B.no i) (B.no l) κ), κ,
    if l ∈ seeded B.com (listed B.M) i then [] else flat B.rows fun t => B.com.at (B.poly w i t) l - B.stream w i l t⟩
def Bat.parcels (i l : Party p) : Option (Parcel π) := ((B.M l).filter fun _ => l ≠ i).map fun _ => B.parcel w i l
def Bat.digests (i : Party p) : List Digest := (roll B.com (listed B.M)).map fun l => w.hash (.parcel (B.parcels w i l))
def Bat.gamma (i : Party p) : Ext Fq := w.g (.coin (w.hash (.gamma (B.sid w) (B.no i) (B.digests w i))))
def Bat.head (i : Party p) : Head p := ⟨B.digests w i, values B.com (listed B.M) i (header B.rows (B.poly w i) (B.gamma w i)).sigma⟩
/-- The signed form of a header. -/
def Bat.signs (i : Party p) : Node p π := .head (B.sid w) (B.no i) ((B.head w i).lines B.com)
def Bat.heads : Party p → Option (Head p) := fun i => if i ∈ B.D then some (B.head w i) else none
def Bat.matrix : Option Digest := match B.duty.job with | .keygen _ => none | _ => some (w.hash (.matrix (w.mat B.duty.key.1 B.duty.key.2.1)))
/-- The digest of the view after the events `U`. -/
def Bat.view (U : View p) : Digest :=
  U.foldl (fun V e => w.hash (.next V e)) (w.hash (.first (B.sid w) (numbers B.com B.D) (lines B.com (B.heads w) (B.matrix w))))
def Bat.nonce (j : Party p) : Digest := w.g (.nonce (B.num j) j B.duty.task w.spare.1)
/-- The process of a member at its start, after its dealing, and after the events `U` with the statements `sd`. -/
def Bat.fresh (j : Party p) : Proc p π := ⟨j, B.duty, B.slot j, fun i => (B.key i).eval (B.com.point j), B.nonce w j, w.spare, none, 0, 0,
  none, 0, ∅, fun _ => none, 0, none, false, [], none⟩
def Bat.dealt (j : Party p) : Proc p π := { B.fresh w j with
  batch := some ⟨B.sid w, B.M, ∅⟩, own := some (B.head w j, B.parcels w j), mine := fun t => B.com.at (B.poly w j t) j }
def Bat.proc (U : View p) (sd : Party p → List Digest) (j : Party p) : Proc p π := { B.dealt w j with
  keys := fun i => if i ∈ B.D ∧ i ≠ j then some 0 else none
  points := fun i => if i ∈ B.D then fun t => B.com.at (B.poly w i t) j else 0
  seen := some ⟨B.D, U, B.view w U⟩, said := sd j }
def Bat.hellos : Sigs p π := fun i => (B.M i).map fun m => w.on i .hello (.hello B.duty.task (B.no i) m.1 m.2)
structure Bat.Ok (b : Book p.N π) : Prop where
  seeded : Seeded w B.σ b
  listed : Listed w B.σ b B.old B.duty.who
  purpose : B.duty.purpose = w.purpose B.duty.who
  slot : ∀ j ∈ B.D, (w.z.kem (B.slot j)).1 = B.duty.who.keys j
  honest : ∀ j ∈ B.D, j ∉ p.C
  dealers : ∀ j ∈ B.D, B.M j = some (B.nonce w j, w.spare.1)
  members : ∀ j, (B.M j).isSome → j ∈ B.com.members
  quorum : B.com.T ≤ #B.D
  cap : #{i | (B.M i).isSome} ≤ B.com.T + B.com.f
  low : ∀ i, (B.key i).natDegree ≤ B.com.f
variable {w B}
theorem Bat.Ok.mono (h : B.Ok w b) (l : Le b b') : B.Ok w b' :=
  { h with seeded := h.seeded.mono l, listed := h.listed.mono (List.prefix_refl _) l }
theorem Bat.Ok.card (h : B.Ok w b) : #B.D ≤ #{i | (B.M i).isSome} := card_le_card fun j hj => by simp [h.dealers j hj]
theorem Bat.Ok.inside (h : B.Ok w b) (l) (hl : (Typed.listed B.M l).isSome) : l ∈ B.com.members := h.members l (by simpa [Typed.listed] using hl)
theorem Bat.Ok.many (h : B.Ok w b) : B.com.f + 1 ≤ #{l | (Typed.listed B.M l).isSome} := by
  have := h.quorum.trans h.card; have := h.listed.ok.2.1
  simp only [Typed.listed, Option.isSome_map]; unfold Bat.com at *; omega
theorem view_snoc (U : View p) (e) : B.view w (U ++ [e]) = w.hash (.next (B.view w U) e) := List.foldl_append
theorem stream_out (i l : Party p) {t : Fin (p.rows + 16)} (h : B.rows ≤ t.val) (h' : t.val < p.rows) : B.stream w i l t = 0 := by
  unfold Bat.stream spread; split; swap; · rfl
  exact (if_neg (by omega)).trans (if_neg (by omega))
theorem poly_out (i : Party p) {t : Fin (p.rows + 16)} (h : B.rows ≤ t.val) (h' : t.val < p.rows) : B.poly w i t = 0 := by
  unfold Bat.poly; rw [funext fun l => stream_out i l h h', through_zero]
theorem poly_trim (i : Party p) : trim B.rows (B.poly w i) = B.poly w i := by
  funext t
  unfold trim
  split <;> rename_i d
  exacts [(poly_out i d.1 d.2).symm, rfl]
theorem Bat.Ok.vk (h : B.Ok w b) {i} (hi : (B.M i).isSome) : B.duty.who.vk i = some (w.z.public i) := h.listed.vk i (h.members i hi)
theorem gives_gamma (sid i d) : Gives w b (gamma sid i d) (w.g (.coin (w.hash (.gamma sid i d)))) := (gives_hash _).bind (gives_ask (.coin _))
/-- A member deals on the list, and signs its header. -/
theorem deals (h : B.Ok w b) {j} (hj : j ∈ B.D) (hello : ∀ i m, B.M i = some m → Signed w b i .hello (.hello B.duty.task (B.no i) m.1 m.2)) :
    Ends w b (fun r b' => r.2 = B.dealt w j ∧ r.1.head = some (B.head w j, B.parcels w j) ∧ Signed w b' j .header (B.signs w j))
      (deal w.enc B.σ (B.fresh w j) B.M (B.hellos w) fun _ _ => none) := by
  let e (l : Party p) := w.toward B.σ j B.duty.purpose B.duty.who.com (B.duty.who.keys l)
  unfold deal vetted
  refine Gives.bind ((Gives.each (v := fun _ => True) fun i => ?_).bind ((Gives.each fun l => Gives.each fun _ => Gives.pure rfl).bind
    (Gives.pure rfl))) ?_
  · unfold Bat.hellos
    cases c : B.M i with
    | none => exact Gives.pure rfl
    | some m => exact gives_signed (h.vk (by simp [c])) (hello i m c)
  rw [if_neg (not_not.2 ⟨rfl, h.dealers j hj, h.members, fun _ => trivial, fun _ _ => trivial⟩),
    show ({y | ((fun _ _ => none : Party p → Sigs p π) y.1 y.2).isSome} : Finset (Party p × Party p)) = ∅ by simp]
  refine (gives_hash _).bind ((Gives.sample (a := (0, 0)) (PMF.mem_support_uniformOfFintype _)).bind ?_)
  refine (Gives.each (v := fun l => (B.M l).map fun _ => e l) fun l => ?_).bind ?_
  · cases c : B.M l with
    | none => exact Gives.pure rfl
    | some m => exact gives_linkTo h.listed.ok (h.members j (by simp [h.dealers j hj])) _ _ (h.listed.shown l (h.members l (by simp [c])))
  rw [if_neg (not_not.2 ⟨h.quorum.trans h.card, h.cap, fun l hl => by simpa using hl⟩)]
  refine (Gives.each (v := fun l => if (B.M l).isSome then w.g (.kappa 0 (B.sid w) (B.no j) (B.no l)) else 0) fun l => by
    split; exacts [gives_ask _, Gives.pure rfl]).bind ((Gives.each (v := B.stream w j) fun l => by
      unfold Bat.stream; split; exacts [(gives_ask _).map rfl, Gives.pure rfl]).bind ?_)
  refine (Gives.each (v := B.parcels w j) fun l => ?_).bind ((Gives.mapM (fun l => gives_hash _) _).bind
    ((gives_gamma ..).bind ((ends_sign (h.honest j hj) _ _).bind fun _ _ _ s => Ends.pure fun _ l => ⟨rfl, rfl, s.2.mono l⟩)))
  unfold Bat.parcels
  cases c : B.M l with
  | none => exact Gives.pure rfl
  | some m =>
    by_cases d : l = j
    · rw [show (some m).filter (fun _ => decide (l ≠ (B.fresh w j).party)) = none by simp [d, Bat.fresh],
        show (some m).filter (fun _ => decide (l ≠ j)) = none by simp [d]]
      exact Gives.pure rfl
    · rw [show (some m).filter (fun _ => decide (l ≠ (B.fresh w j).party)) = some m by simp [d, Bat.fresh],
        show (some m).filter (fun _ => decide (l ≠ j)) = some m by simp [d]]
      simp only [Option.bind_some, c, Option.map_some, Option.elim_some, Option.isSome_some, if_true]
      exact ((gives_ask (.mask ..)).map rfl).map rfl
theorem unmask_link {x : Proc p π} {sid M i y} (ho : x.objected = ∅) : unmask x ⟨sid, M, ∅⟩ i y none = (do
    let K ← use (.decaps x.slot y.ct)
    let k : Key := y.c - (← ask (.mask false K y.ct sid (x.num i) (x.num x.party) y.kappa))
    pure (if (← ask (.kappa k sid (x.num i) (x.num x.party))) = y.kappa then some k else none)) := by
  have e : i ∉ x.objected := by simp [ho]
  unfold unmask
  rw [if_neg e]
  dsimp only
  rw [decide_eq_false (by simp)]; rfl
/-- The parcels that the dealers sent to member `j`. -/
def Bat.inbox (w : Scene p π) (B : Bat p π) (j : Party p) : Party p → Option (Parcel π) := fun i => if i ∈ B.D then B.parcels w i j else none
/-- A member accepts the headers of all dealers. -/
theorem passes (h : B.Ok w b) {j} (hj : j ∈ B.D) (heads : ∀ i ∈ B.D, Signed w b i .header (B.signs w i)) :
    Gives w b (test w.enc w.mat (B.dealt w j) ⟨B.sid w, B.M, ∅⟩ B.D (B.heads w) (B.inbox w j)
      (fun i => some (w.on i .header (B.signs w i))) fun _ => none) ({}, B.proc w [] (fun _ => []) j) := by
  have hm := h.dealers _ hj
  have ok := h.listed.ok
  have sent {i} (d : i ≠ j) : B.parcels w i j = some (B.parcel w i j) := by simp [Bat.parcels, hm, Option.filter, d.symm]
  have box (i) : B.inbox w j i = if i ∈ B.D ∧ i ≠ j then some (B.parcel w i j) else none := by
    by_cases c : i ∈ B.D <;> by_cases d : i = j <;> simp [Bat.inbox, Bat.parcels, c, hm, hj, Option.filter, d, Ne.symm]
  unfold test signed opened
  refine ((Gives.each (v := fun _ => True) fun i => ?_).map rfl).bind ?_
  · unfold Bat.heads; split
    · exact gives_signed (h.vk (by simp [h.dealers i ‹_›])) (heads i ‹_›)
    · exact Gives.pure rfl
  rw [if_neg (not_not.2 fun _ => trivial)]
  refine Gives.bind ((Gives.each fun i => gives_hash _).bind ((Gives.each (v := fun i => if i ∈ B.D then B.gamma w i else 0) fun i => ?_).bind
    (Gives.pure rfl))) ?_
  · unfold Bat.heads
    by_cases c : i ∈ B.D <;> simp only [c, if_true, if_false, Option.elim, ite_self]
    · rw [if_pos]
      exacts [gives_gamma .., ⟨ok, h.members i (by simp [h.dealers i c])⟩]
    · exact Gives.pure rfl
  dsimp only
  rw [if_neg]
  swap
  · refine not_not.2 ⟨⟨hj, h.quorum, (box j).trans (if_neg fun x => x.2 rfl), fun i => ?_⟩, if_pos hj⟩
    rw [box]
    by_cases c : i ∈ B.D
    · simp only [Bat.heads, if_pos c, Option.elim_some]
      refine ⟨c, by simp [listed, h.dealers i c], fun e he => if_neg (not_le.2 he), List.length_map _, (eq_or_ne i j).imp id fun d => ?_⟩
      rw [if_pos ⟨c, d⟩]
      refine ⟨_, rfl, ?_, ?_⟩
      · show (if j ∈ seeded B.com (listed B.M) i then [] else flat B.rows _).length = if j ∈ seeded B.com (listed B.M) i then 0 else B.rows + 16
        split_ifs <;> simp [flat]
      · show ((roll B.com (listed B.M)).map _)[(roll B.com (listed B.M)).idxOf j]? = _
        rw [List.getElem?_map, List.getElem?_idxOf (roll_mem.2 (by simp [listed, hm])), Option.map_some, sent d]
    · simp [Bat.heads, c]
  refine (Gives.each (v := (B.proc w [] (fun _ => []) j).keys) fun i => ?_).bind ?_
  · show Gives w b ((B.inbox w j i).elim _ _) (if _ then _ else _)
    rw [box]; split; swap; · exact Gives.pure rfl
    rw [Option.elim_some, unmask_link rfl]
    refine (h.seeded.opens i (h.listed.drawn j (h.members j (by simp [hm])) (h.honest j hj)) (.inl h.purpose.symm) (h.slot j hj)).bind
      ((gives_ask _).bind ((gives_ask _).bind (Gives.pure ?_)))
    have z (m : Key) : 0 + m - m = 0 := add_sub_cancel_right ..
    exact (if_pos (congrArg (fun k => w.g (.kappa k (B.sid w) (B.no i) (B.no j))) (z _))).trans (congrArg some (z _))
  rw [if_neg (by
    rintro ⟨i, hi⟩
    obtain ⟨a, hy, -⟩ := (mem_filter.1 hi).2
    rw [box] at hy; simp only [Bat.proc] at a; split at a <;> simp_all)]
  refine (Gives.each (v := (B.proc w [] (fun _ => []) j).points) fun i => ?_).bind ?_
  · show Gives w b (match (if _ then _ else _ : Option Key), B.inbox w j i with | some k, some y => _ | _, _ => _) (if _ then _ else _)
    rw [box]
    by_cases c : i ∈ B.D ∧ i ≠ j
    · simp only [if_pos c, if_pos c.1]
      refine (gives_ask _).map (Eq.trans (congrArg (· + _) (if_pos (by simp [hm]) : B.stream w i j = _).symm) ?_)
      show B.stream w i j + embed B.rows (if j ∈ seeded B.com (listed B.M) i then [] else flat B.rows _) = _
      split_ifs with k
      · funext t; simp [embed, Bat.poly, through_at ok h.inside k]
      · rw [Keyed.Typed.embed_flat fun t a a' => by simp [poly_out i a a', stream_out i j a a', Committee.at]]
        funext t; simp
    · simp only [if_neg c]
      refine Gives.pure ?_
      by_cases d : i = j
      · subst d; rw [if_pos hj]; exact if_pos rfl
      · rw [if_neg fun x => c ⟨x, d⟩]; exact if_neg d
  rw [if_pos]
  · split <;> rename_i e <;> refine Gives.bind (a := B.matrix w) ?_ ((gives_hash _).map rfl)
    · exact Gives.pure (by rw [Bat.matrix, show B.duty.job = _ from e])
    · exact (gives_hash _).map (by unfold Bat.matrix; split; exacts [(e _ ‹_›).elim, rfl])
  refine fun i hi => ⟨by by_cases d : i = j <;> simp [Bat.proc, Bat.dealt, Bat.fresh, hi, d], fun y hy => ?_⟩
  simp only [Bat.heads, if_pos hi, Option.mem_def, Option.some.injEq] at hy
  subst hy
  show ∑ e, B.com.point j ^ e.val • coefficients B.com (listed B.M) i (values _ _ _ _) e = _
  rw [coefficients_values ok h.inside h.many (cut_header _ (q := B.poly w i) (fun t => cut_through ..) _)]
  simp only [Bat.proc, if_pos hi, header, poly_trim]
  exact Reshare.Witness.total_at ..
end Gyre.Records.Typed.Witness
