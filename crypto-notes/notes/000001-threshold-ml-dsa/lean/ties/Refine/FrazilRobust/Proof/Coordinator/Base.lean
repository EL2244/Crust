import Refine.FrazilRobust.Proof.Coordinator.Sets
import Refine.FrazilRobust.Proof.Profile
/-! # The state of the coordinator within a call -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

/-! ## Items in stock -/
/-- Items with their kinds: attempts 0, kits 1 and coins 2. -/
abbrev Tagged := List (ℕ × Ident)
def tags (c : Course) : Tagged := c.positions.map (0, ·.1) ++ c.positions.map (1, ·.2) ++ [(2, c.coin)]
def loose (O : Office) : Tagged := O.free[0]!.map (0, ·) ++ O.free[1]!.map (1, ·) ++ O.free[2]!.map (2, ·)
def aside (β : Option (Course × Got)) : Tagged := β.elim [] (tags ·.1)
/-- The items of the list in work. -/
def listedIn : Work → Tagged
  | .list c => tags c
  | _ => []
/-- The batch s holds the item x. -/
def Has (s : Stored) (x : ℕ × Ident) : Prop := bytes s.digest.val = x.2.1 ∧
  if x.1 = 0 then s.attempts.val[x.2.2]?.join.isSome = true else if x.1 = 1 then x.2.2 < s.source.order.kits.val else x.1 = 2 ∧ x.2.2 < s.source.order.coins.val
/-- The batches hold the items I, and count them. -/
structure Stock (g : Group) (exact : Prop) (bs : List (Stored × ℕ × ℕ)) (I : Tagged) : Prop where
  once : I.Nodup
  names : (bs.map fun b => b.1.digest).Nodup
  rids : ∀ a ∈ bs, ∀ b ∈ bs, a.1.source.rid = b.1.source.rid → a.1.source = b.1.source
  fit : ∀ b ∈ bs, FitStored g b.1 ∧ b.2.2 &&& crew b.1.source = b.2.2
  count : ∀ b ∈ bs, I.countP (·.2.1 = bytes b.1.digest.val) ≤ b.2.1 ∧ (exact → I.countP (·.2.1 = bytes b.1.digest.val) = b.2.1)
  known : ∀ x ∈ I, ∃ b ∈ bs, Has b.1 x

/-! ## The invariant -/
/-- Lists of parts with room for more. -/
def Light (a : ℕ) (L : List (List Part)) : Prop := ∀ l ∈ L, l.length < 2 ^ 60 + a ∧ ∀ x ∈ l, x.1 < 128 ∧ x.2.length < 2 ^ 44
def Filed (x : Exhibit) : Prop := FitExhibit x ∧ x.body.val.length < 2 ^ 44
/-- Counts with room for more. -/
structure Low (a : ℕ) (s : Score) : Prop where
  plain : ∀ c ∈ [s.lists, s.masked, s.bodies, s.tested, s.passed, s.refused, s.disputes, s.trials, s.events, s.lost], c < 2 ^ 60 + a
  spent : s.spent.length = 3 ∧ ∀ c ∈ s.spent, c < 2 ^ 60 + a
/-- The answers of a round. -/
def FitGot (g : Group) (got : Got) : Prop := got.length = g.profile.n.val ∧ ∀ x, some x ∈ got → x.length < 2 ^ 40
/-- What holds between two steps of a call. No job is open, β is the list beside, E are the items that are neither free nor in β, and a bounds what
the call has added so far. -/
structure Inv (g : Group) (t : Terms) (B : Board) (a : ℕ) (β : Option (Course × Got)) (O : Office) (E : Tagged) : Prop where
  fixed : FirmGroup g ∧ Valid t ∧ Serves t g.profile ∧ B.keys.length = g.profile.n.val ∧ Scheduled O.schedule ∧ Chooses g O.choice
  holders : O.stays.length = g.profile.n.val ∧ O.owed.length = g.profile.n.val ∧ O.counted.length = g.profile.n.val ∧
    O.riding.length = g.profile.n.val ∧ O.again.length = g.profile.n.val
  queue : O.named < 2 ^ g.profile.n.val ∧ O.late.Nodup ∧ (∀ j ∈ O.late, j < g.profile.n.val) ∧ ∀ c ∈ O.stays, c < 2 ^ 60 + a
  line : (∀ j ∈ O.late, ¬ O.named.testBit j) ∧ card O.named + O.late.length ≤ g.profile.f.val
  asked : O.asked < 2 ^ g.profile.n.val
  owed : Light a O.owed
  riding : Light a O.riding
  again : Light a O.again
  free : O.free.length = 3
  stock : Stock g (¬ O.broken) O.batches (loose O ++ (aside β ++ E))
  few : O.batches.length + (loose O ++ (aside β ++ E)).length < 2 ^ 41
  idle : O.work = .none
  beside : O.beside = β ∧ ∀ x ∈ β, Waits g x.1 ∧ x.1.tale.steps = [] ∧ x.1.cut = 0
  docket : O.docket.length < 2 ^ 60 + a ∧ ∀ x ∈ O.docket, Filed x
  task : ∀ μ ∈ O.task, μ.length = 64
  numbers : O.drawn < 2 ^ 60 + a ∧ O.number < 2 ^ 60 + a ∧ O.certificates.length < 2 ^ 60 + a
  score : Low a O.score

variable [X : Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a a' : ℕ} {β : Option (Course × Got)} {C C' : Coordinator} {O O' : Office}
  {E E' : Tagged}
/-- The laws on outside calls, and a group with its terms. -/
structure Ground (g : Group) (t : Terms) : Prop where
  sound : ∃ aes, Sound aes
  group : FirmGroup g
  terms : Valid t ∧ Serves t g.profile
/-- The code holds a state that meets the invariant. -/
structure St (g : Group) (t : Terms) (B : Board) (R : Roster) (a : ℕ) (β : Option (Course × Got)) (C : Coordinator) (O : Office) (E : Tagged) : Prop where
  sound : ∃ aes, Sound aes
  is : IsOffice g t B C O
  roster : C.roster = R
  inv : Inv g t B a β O E
omit X in
/-- The code has given the turn and the state of y, which fits. -/
def Gave (g : Group) (t : Terms) (B : Board) (R : Roster) (y : Office × Said) (r : Turn × Coordinator) : Prop :=
  said r.1 = y.2 ∧ IsOffice g t B r.2 y.1 ∧ r.2.roster = R ∧ FitOffice g t B y.1
omit X in
/-- The same against a script, which does not refuse. -/
def Turns' (g : Group) (t : Terms) (B : Board) (R : Roster) (code : Result (Turn × Coordinator)) (x : Turns) : Prop :=
  Tracks code (fun r y => ∃ z, y = .ok z ∧ Gave g t B R z r) x
omit X in
theorem Turns'.pure {code y} (h : code ⦃ Gave g t B R y ⦄) : Turns' g t B R code (pure y) := Tracks.pure (spec_mono h fun _ k => ⟨_, rfl, k⟩)
omit X in
theorem Turns'.rich {code y} (h : ∀ z, y = some z → code ⦃ Gave g t B R z ⦄) : Turns' g t B R code (rich y) :=
  fun _ e => by obtain ⟨z, e', rfl⟩ := rich_ok e; exact spec_mono (h z e') fun _ k => ⟨_, rfl, k⟩

theorem St.ground (h : St g t B R a β C O E) : Ground g t := ⟨h.sound, h.inv.fixed.1, h.inv.fixed.2.1, h.inv.fixed.2.2.1⟩
theorem Ground.words (h : Ground g t) : Words64 := h.sound.elim fun _ k => k.words
theorem Ground.max (h : Ground g t) : Usize.max = 2 ^ 64 - 1 := usize_max h.words
theorem Ground.robust (h : Ground g t) : Robust g.profile := h.group.row
theorem Ground.served (h : Ground g t) : Served g.profile := (rows_holds.2 _ h.robust).1
theorem Ground.on (h : Ground g t) : GroupOn Served g := { h.group with row := h.served }
omit X in
theorem robust_sizes {p : Profile} (h : Robust p) : 1 ≤ p.f.val ∧ p.f.val ≤ 8 ∧ p.n.val = 3 * p.f.val + 1 ∧ p.t.val = 2 * p.f.val + 1 := by
  obtain ⟨x, hx, -⟩ := h.row
  refine ⟨?_, ?_, h.sizes.1, h.sizes.2.1⟩ <;> unfold rows at hx <;> split at hx <;> simp_all
/-- f, N and T, also as the terms hold them, and the lanes. -/
theorem Ground.sizes (h : Ground g t) : 1 ≤ g.profile.f.val ∧ g.profile.f.val ≤ 8 ∧ g.profile.n.val = 3 * g.profile.f.val + 1 ∧
    g.profile.t.val = 2 * g.profile.f.val + 1 ∧ t.n.val = g.profile.n.val ∧ t.f.val = g.profile.f.val ∧ t.slots.val = g.profile.f.val + 1 ∧
    lanes g.profile = g.profile.f.val + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := robust_sizes h.robust
  obtain ⟨e1, e2, e3⟩ := h.terms.2
  exact ⟨h1, h2, h3, h4, by rw [e1], by rw [e2], by rw [e3, h.robust.sizes.2.2.1], congrArg (·.1) (rows_holds.2 _ h.robust).2.2.1⟩
theorem Ground.all_spec (h : Ground g t) : Profile.all g.profile ⦃ r => r.val = everyone g.profile ⦄ :=
  Frazil.Proof.all_on h.served.toTabled

/-! ## Readings -/
omit X
abbrev partsOf (v : alloc.vec.Vec (alloc.vec.Vec (U8 × alloc.vec.Vec U8))) : List (List Part) := v.val.map (partsIn ·.val)
abbrev batchesOf (v : alloc.vec.Vec (Stored × Usize × U32)) : List (Stored × ℕ × ℕ) := v.val.map fun x => (x.1, x.2.1.val, x.2.2.val)
abbrev freeOf (v : Array (alloc.vec.Vec Name) 3#usize) : List (List Ident) := v.val.map (·.val.map ident)
/-- The state that C holds, with a job and a list beside. -/
def office (C : Coordinator) (w : Work) (β : Option (Course × Got)) : Office :=
  ⟨C.schedule, bytes C.coins.1.val.val, C.coins.2.val, C.broken, C.named.val, nats C.late.val, nats C.stays.val, batchesOf C.batches, freeOf C.free,
    partsOf C.owed, C.number.val, C.asked.val, nats C.counted.val, C.written.val, w, β, C.task.map (bytes ·.val), C.signing, C.docket.val, partsOf C.riding,
    partsOf C.again, C.choice, C.certificates.val.map fun x => (x.1.val, bytes x.2.val), scoreIn C.counts⟩
theorem IsOffice.eq (h : IsOffice g t B C O) : ∃ w b, O = office C w b := ⟨_, _, h.rest⟩
/-- All fields at once. -/
structure Fields (C : Coordinator) (O : Office) : Prop where
  schedule : C.schedule = O.schedule
  key : bytes C.coins.1.val.val = O.key
  drawn : C.coins.2.val = O.drawn
  broken : C.broken = O.broken
  named : C.named.val = O.named
  late : nats C.late.val = O.late
  stays : nats C.stays.val = O.stays
  batches : batchesOf C.batches = O.batches
  free : freeOf C.free = O.free
  owed : partsOf C.owed = O.owed
  number : C.number.val = O.number
  asked : C.asked.val = O.asked
  counted : nats C.counted.val = O.counted
  written : C.written.val = O.written
  task : C.task.map (bytes ·.val) = O.task
  signing : C.signing = O.signing
  docket : C.docket.val = O.docket
  riding : partsOf C.riding = O.riding
  again : partsOf C.again = O.again
  choice : C.choice = O.choice
  certificates : C.certificates.val.map (fun x => (x.1.val, bytes x.2.val)) = O.certificates
  score : scoreIn C.counts = O.score
theorem _root_.Refine.FrazilRobust.IsOffice.fields (h : IsOffice g t B C O) : Fields C O := by
  obtain ⟨w, b, rfl⟩ := IsOffice.eq h
  constructor <;> rfl
/-- A state with the same keys, job and list beside, and with fields that agree. -/
theorem _root_.Refine.FrazilRobust.IsOffice.move (h : IsOffice g t B C O) (f : Fields C' O')
    (e : (C'.group, C'.terms, C'.roster, C'.table, C'.verifier) = (C.group, C.terms, C.roster, C.table, C.verifier) := by rfl)
    (w : IsWork C'.job O'.work ∧ Option.Rel (fun a b => IsCourse a.1 b.1 ∧ gotIn a.2.val = b.2) C'.beside O'.beside := by exact ‹IsOffice _ _ _ _ _›.work) :
    IsOffice g t B C' O' := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  refine ⟨by rw [e1, e2, e3, e4, e5]; exact h.fixed, w, ?_⟩
  obtain ⟨⟩ := f
  cases O'
  simp_all
theorem ident_inj : Function.Injective ident := fun a b h => by
  cases a; cases b
  simp only [ident, Prod.mk.injEq, bytes_inj] at h
  congr
  exacts [Std.Array.ext _ _ h.1, UScalar.eq_of_val_eq h.2]
theorem idle_job (h : IsWork C.job .none) : C.job = .None := by
  revert h
  rcases C.job with _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ | _ | _ <;> simp [IsWork]

/-! ## Weaker bounds and other orders -/
theorem Light.mono {L} (h : Light a L) (k : a ≤ a') : Light a' L := fun l m => ⟨by have := (h l m).1; omega, (h l m).2⟩
theorem Low.mono {s} (h : Low a s) (k : a ≤ a') : Low a' s :=
  ⟨fun c m => by have := h.plain c m; omega, h.spent.1, fun c m => by have := h.spent.2 c m; omega⟩
theorem Inv.mono (h : Inv g t B a β O E) (k : a ≤ a') : Inv g t B a' β O E :=
  { h with
    queue := ⟨h.queue.1, h.queue.2.1, h.queue.2.2.1, fun c m => by have := h.queue.2.2.2 c m; omega⟩
    owed := h.owed.mono k, riding := h.riding.mono k, again := h.again.mono k
    docket := ⟨by have := h.docket.1; omega, h.docket.2⟩
    numbers := by have := h.numbers; omega
    score := h.score.mono k }
theorem Stock.perm {x bs I I'} (h : Stock g x bs I) (p : I.Perm I') : Stock g x bs I' :=
  { h with once := p.nodup_iff.1 h.once, count := fun b m => by rw [← p.countP_eq]; exact h.count b m, known := fun y m => h.known y (p.mem_iff.2 m) }
theorem Inv.perm (h : Inv g t B a β O E) (p : E.Perm E') : Inv g t B a β O E' :=
  have q := (p.append_left (aside β)).append_left (loose O)
  { h with stock := h.stock.perm q, few := q.length_eq ▸ h.few }
theorem Light.get {L : List (List Part)} (h : Light a L) (j : ℕ) : L[j]!.length < 2 ^ 60 + a ∧ ∀ x ∈ L[j]!, x.1 < 128 ∧ x.2.length < 2 ^ 44 := by
  by_cases c : j < L.length
  · rw [getElem!_pos L j c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg L j c]; exact ⟨by show 0 < _; omega, nofun⟩
theorem Light.empty (n : ℕ) : Light a (.replicate n []) := fun l m => by rw [List.eq_of_mem_replicate m]; exact ⟨by show 0 < _; omega, nofun⟩
variable [X : Ext]
theorem St.mono (h : St g t B R a β C O E) (k : a ≤ a') : St g t B R a' β C O E := { h with inv := h.inv.mono k }
theorem St.perm (h : St g t B R a β C O E) (p : E.Perm E') : St g t B R a β C O E' := { h with inv := h.inv.perm p }
theorem St.fields (h : St g t B R a β C O E) : Fields C O := h.is.fields
theorem St.group (h : St g t B R a β C O E) : C.group = g := h.is.fixed.1
theorem St.terms (h : St g t B R a β C O E) : C.terms = t := h.is.fixed.2.1
theorem St.board (h : St g t B R a β C O E) : SeedEngineFirm.IsRoster C.roster B := h.is.fixed.2.2.1
theorem St.job (h : St g t B R a β C O E) : C.job = .None := idle_job (h.inv.idle ▸ h.is.work.1)
/-- A step that keeps keys, job and the list beside. -/
theorem St.move (h : St g t B R a β C O E) (f : Fields C' O') (i : Inv g t B a' β O' E')
    (e : (C'.group, C'.terms, C'.roster, C'.table, C'.verifier, C'.job, C'.beside) =
      (C.group, C.terms, C.roster, C.table, C.verifier, C.job, C.beside) := by rfl) : St g t B R a' β C' O' E' := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  refine ⟨h.sound, h.is.move f (by rw [e1, e2, e3, e4, e5]) ?_, e3 ▸ h.roster, i⟩
  rw [e6, e7, i.idle, i.beside.1, ← h.inv.idle, ← h.inv.beside.1]
  exact h.is.work

end Refine.FrazilRobust.Proof.Bureau
