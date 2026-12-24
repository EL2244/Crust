import Common.Basic
import Common.MLDSA
import Refine.MoulinMajorityFull.Proof.AbsLine
import Refine.MoulinMajorityFull.Proof.ClaimGame
import Refine.MoulinMajorityFull.Proof.ClaimSpec
import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Proof.KeyShareForm
import Refine.MoulinMajorityFull.Proof.KeyShareKey
import Refine.MoulinMajorityFull.Proof.KeyShareRead
import Refine.MoulinMajorityFull.Proof.KeyShareWrite
import Refine.MoulinMajorityFull.Proof.SignerProgram
import Refine.MoulinMajorityFull.Witness.Top.Spec
import Replay.Held
import Replay.Premises
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Participant
import Rust.MoulinMajorityFull.Types.SignerParty
import Rust.Std.Bytes
import MoulinMajority.Model.Bytes.Encoding
import MoulinMajority.Model.Bytes.Wire
import MoulinMajority.Model.Task
/-! The game on code, played by the run. Each roster, start and call is a World.move of the claim's game at the program
signerProgram and the standard tables. The run keeps a small state, and its type carries a world that moves have reached and that
the state stands for. A function here tests conditions that suffice for the game's own tests, and gives none where one fails.

*Trusted:* diskOf, by which a disk that was made as Disk.out d shows its d (wr_captured of replay.c). -/
open Aeneas Aeneas.Std MoulinMajority Refine.MoulinMajorityFull moulin_majority_full Function
open Common Rust
noncomputable section
namespace Replay

/-- The calls that run are those of signerProgram at the standard tables. -/
theorem start_eq {G : Setup} : (signerProgram (G := G) TopWitness.extOf).start tables = SignerProgram.start (X := ext) := by rw [ext_eq]; rfl
theorem call_eq {G : Setup} : (signerProgram (G := G) TopWitness.extOf).call tables = SignerProgram.call (X := ext) := by rw [ext_eq]; rfl

/-! ## Disks as lists -/
abbrev Disk := List (Bytes × Bytes)
@[noinline] def Disk.out (d : Disk) (a : Dig) : Option Bytes := d.lookup (List.ofFn a)
def probeDisk : (Dig → Option Bytes) × Nat := (Disk.out [], 0)
@[inline] unsafe def diskOfImpl (f : Dig → Option Bytes) : Option {d : Disk // d.out = f} := captured f probeDisk.1
@[implemented_by diskOfImpl] def diskOf (f : Dig → Option Bytes) : Option {d : Disk // d.out = f} := none
theorem Disk.out_nil : Disk.out [] = fun _ => none := by
  funext a; unfold Disk.out; generalize List.ofFn a = k; rfl
theorem Disk.out_cons (d : Disk) (a : Dig) (x : Bytes) : Disk.out ((List.ofFn a, x) :: d) = update d.out a (some x) := by
  funext b
  by_cases h : b = a
  · subst h; rw [update_self, Disk.out, List.lookup_cons, beq_self_eq_true]
  · have : (List.ofFn b == List.ofFn a) = false := beq_false_of_ne fun e => h (List.ofFn_injective e)
    rw [update_of_ne h, Disk.out, List.lookup_cons, this]; rfl
def create (h : Refine.MoulinMajorityFull.Host) (a : Dig) (x : Bytes) : Bool × Refine.MoulinMajorityFull.Host :=
  if (h.files a).isNone ∧ h.fault 1 = true then
    match diskOf h.files with
    | some d => (h.fault 2, { h with files := Disk.out ((List.ofFn a, x) :: d.1) })
    | none => (h.fault 2, { h with files := update h.files a (some x) })
  else (false, h)
@[csimp] theorem create_eq : @Host.create = @create := by
  funext h a x
  unfold Host.create create
  split
  · split
    · next d _ => rw [Disk.out_cons, d.2]
    · rfl
  · rfl
def keeps (old new : Disk) : Bool :=
  (old.all fun e => new.lookup e.1 == old.lookup e.1) && new.all fun e => e.2.length < 2 ^ 64
theorem lookup_mem {k v : Bytes} : ∀ {d : Disk}, d.lookup k = some v → (k, v) ∈ d
  | [], h => by cases h
  | (k', v') :: d, h => by
    rw [List.lookup_cons] at h
    split at h
    · next e => cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)
theorem keeps_spec {old new : Disk} (h : keeps old new = true) : Keeps' old.out new.out ∧ Fit new.out := by
  simp only [keeps, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨fun a ha => ?_, fun a b hb => h.2 _ (lookup_mem hb)⟩
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ha
  exact h.1 _ (lookup_mem hv)

/-! ## Worlds that moves reach -/
variable {a b : ℕ}
abbrev P (a b : ℕ) : Program (setup a b) := signerProgram TopWitness.extOf
abbrev W (a b : ℕ) := World (P a b) tables
/-- A move of the game, in which a process takes at most 1,000 calls. -/
abbrev move (u : Fin 3 → Sixty) (x : Refine.MoulinMajorityFull.Move (setup a b)) (w : W a b) := World.move (kitOf a b) 1000 (P a b) tables u x w
/-- The worlds that n moves reach from the first world of play on the seeds s. -/
inductive Played (s : Party (setup a b) → Dig) : ℕ → W a b → Prop
  | first : Played s 0 { pk := fun j => (mlkem.gen (s j)).1, seeds := s }
  | next {n w} (u x) : Played s n w → Played s (n + 1) (move u x w).2

structure State (a b : ℕ) where
  (seeds : List Bytes) (rosters : List (ℕ × Bytes)) (procs : Vector (Option signer.party.Signer) (a + b))
  (disks : Vector Disk (a + b)) (moves : ℕ)
def State.seed (c : State a b) (j : Fin (a + b)) : Dig := fix 64 (c.seeds.getD j.val [])
structure Rep (c : State a b) (w : W a b) : Prop where
  pk : w.pk = fun j => (mlkem.gen (c.seed j)).1
  seeds : w.seeds = c.seed
  rosters : w.committees = c.rosters
  proc : ∀ h : Fin (a + b), w.proc h = c.procs[h]
  disk : ∀ h : Fin (a + b), w.disk h = c.disks[h].out
  calls : ∀ h, w.calls h ≤ c.moves
  log : w.log.length ≤ c.moves
  sound : w.broke = false
/-- The state stands for a world that its count of moves has reached, and that no call has broken. -/
def State.Reached (c : State a b) : Prop := ∃ w, Played c.seed c.moves w ∧ Rep c w
/-- The move x on the fresh values u shows z and leads from c to c'. -/
def Step (c : State a b) (u : Fin 3 → Sixty) (x : Refine.MoulinMajorityFull.Move (setup a b)) (z : x.Reply) (c' : State a b) : Prop :=
  c'.seeds = c.seeds ∧ c'.moves = c.moves + 1 ∧ ∀ w, Rep c w → (move u x w).1 = z ∧ Rep c' (move u x w).2
theorem Step.reached {c c' : State a b} {u x z} (s : Step c u x z c') : c.Reached → c'.Reached := fun ⟨w, p, r⟩ =>
  ⟨_, by rw [s.2.1, show c'.seed = c.seed from funext fun j => by simp [State.seed, s.1]]; exact .next u x p, (s.2.2 w r).2⟩
def State.first (a b : ℕ) (seeds : List Bytes) : State a b := ⟨seeds, [], .replicate _ none, .replicate _ [], 0⟩
theorem first_rep (c : State a b) (w : W a b) (h : c.rosters = [] ∧ c.procs = .replicate _ none ∧ c.disks = .replicate _ [])
    (k : Party (setup a b) → Bytes) (hk : k = fun j => (mlkem.gen (c.seed j)).1) (e : w = { pk := k, seeds := c.seed }) : Rep c w := by
  refine ⟨by rw [e]; exact hk, by rw [e], by rw [e, h.1], fun j => ?_, fun j => ?_, fun j => ?_, ?_, by rw [e]⟩
  · rw [e, h.2.1]; exact (Vector.getElem_replicate j.isLt).symm
  · rw [e, show c.disks[j] = [] from by rw [h.2.2]; exact Vector.getElem_replicate j.isLt, Disk.out_nil]
  · rw [e]; exact Nat.zero_le _
  · rw [e]; exact Nat.zero_le _
theorem first_reached (seeds : List Bytes) : (State.first a b seeds).Reached :=
  ⟨_, .first, first_rep _ _ ⟨rfl, rfl, rfl⟩ _ rfl rfl⟩
theorem returned_ok {β : Type} (x : β) : returned (Result.ok x) = some x := by
  unfold returned
  have h : ∃ y, (Result.ok x : Result β) = .ok y := ⟨x, rfl⟩
  rw [dif_pos h, ← Result.ok_injective h.choose_spec]
theorem spawn_ok {G : Setup} {P : Program G} {g} (w : World P g) (h d) (s : P.σ g) : w.spawn h d (.ok (some s)) = (true, { w with
    proc := update w.proc h (some s), calls := update w.calls h 0, made := w.made + 1, started := update w.started h (w.made, d) }) := by
  simp only [World.spawn, returned_ok]
theorem take_ok {G : Setup} {P : Program G} {g} (w : World P g) (h x z) (s : P.σ g) (k : Keeps' (w.disk h) (P.disk g s) ∧ Fit (P.disk g s)) :
    w.take h x (.ok (z, s)) = (z, { w with
      proc := update w.proc h (some s), calls := update w.calls h (w.calls h + 1), disk := update w.disk h (P.disk g s)
      log := ⟨h, (w.started h).1, (w.started h).2, x, z, P.disk g s⟩ :: w.log }) := by
  simp only [World.take, returned_ok, k, and_self, not_true, if_false]
/-- The value of a call that has returned. -/
def okOf {β : Type} (r : Result β) : Option {x : β // r = .ok x} := match h : r.match with
  | .ok x => some ⟨x, Result.match.isOk.1 h⟩
  | _ => none

/-- No two seeds give one host key, so the play does not stop at its start. -/
def keysApart (c : State a b) : Bool := decide (List.ofFn fun j : Fin (a + b) => (kemGen (c.seed j)).1).Nodup
theorem keysApart_spec {c : State a b} (h : keysApart c = true) : ¬ Clash (kitOf a b) c.seed := fun ⟨_, _, _, _, ne, e⟩ =>
  ne (List.nodup_ofFn.1 (of_decide_eq_true h) e)

/-! ## Rosters -/
def home (a j : ℕ) : ℕ := if j < a then 0 else 1
def point (a j : ℕ) : ℕ := if j < a then j + 1 else j - a + 1
def seats (a b ρ : ℕ) : ℕ := if ρ = 0 then a else if ρ = 1 then b else 0
def fits (c : State a b) (ρ : ℕ) (data : Bytes) : Bool :=
  let key (p : ℕ) := (data.drop (3 + 1568 * p)).take 1568
  data.take 3 = [3, seats a b ρ, 97].map (.ofNat 256) ∧ data.length = 3 + 1568 * seats a b ρ + 96 ∧
    ((List.range (seats a b ρ)).map key).Nodup ∧ (∀ x ∈ c.rosters, x.1 ≠ ρ ∧ x.2 ≠ data) ∧
    ∀ j : Fin (a + b), home a j = ρ → key (point a j - 1) = (kemGen (c.seed j)).1
def roster (c : State a b) (ρ : ℕ) (data : Bytes) : Option {c' // Step c 0 (.committee ρ data) true c'} :=
  if h : fits c ρ data then some ⟨{ c with rosters := (ρ, data) :: c.rosters, moves := c.moves + 1 }, rfl, rfl, fun w r => by
    have f : w.Fits (kitOf a b) ρ data := by
      simp only [fits, decide_eq_true_eq] at h
      unfold World.Fits
      rw [card_on, r.rosters, r.pk]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j hj =>
        (if_neg (show ¬ j ∈ (setup a b).corrupt from Finset.notMem_empty j)).mpr (h.2.2.2.2 j (Finset.mem_filter.1 hj).2)⟩
    simp only [move, World.move, if_pos f]
    exact ⟨trivial, r.pk, r.seeds, by rw [r.rosters], r.proc, r.disk, fun h => (r.calls h).trans (Nat.le_succ _),
      r.log.trans (Nat.le_succ _), r.sound⟩⟩
  else none

/-! ## Starts -/
/-- A source that does not fail, and a disk that tells and writes. -/
def sound : Fault := ⟨false, false, true, true⟩
theorem get_set {α : Type} {n : ℕ} (v : Vector α n) (h j : Fin n) (x : α) : (v.set h x)[j] = update (fun i : Fin n => v[i]) h x j := by
  by_cases e : j = h
  · subst e; simp
  · rw [update_of_ne e]; simp [Vector.getElem_set, show ¬ h.val = j.val from fun k => e (Fin.ext k.symm)]
def spawn (c : State a b) (h : Fin (a + b)) (data hedge : Bytes) (count : ℕ) (u : Fin 3 → Sixty) :
    Option {c' // Step c u (.spawn h data hedge count sound) true c'} :=
  if t : (∃ x ∈ c.rosters, x.2 = data) ∧ hedge.length = 64 ∧ count < 2 ^ 64 then
    match okOf (SignerProgram.start (X := ext) (List.ofFn (c.seed h)) hedge data count ⟨u, sound, c.disks[h].out, count⟩) with
    | some ⟨some s, e⟩ => some ⟨{ c with procs := c.procs.set h (some s), moves := c.moves + 1 }, rfl, rfl, fun w r => by
        have g : (kitOf a b).host h = h ∧ (∃ x ∈ w.committees, x.2 = data) ∧ hedge.length = 64 ∧ count < 2 ^ 64 := ⟨rfl, r.rosters ▸ t⟩
        have m : move u (.spawn h data hedge count sound) w = w.spawn h data (.ok (some s)) := by
          refine (if_pos g).trans ?_
          rw [start_eq, r.seeds, r.disk, e]; rfl
        rw [m, spawn_ok (P := P a b) w h data s]
        refine ⟨rfl, r.pk, r.seeds, r.rosters, fun j => ?_, r.disk, fun j => ?_, r.log.trans (Nat.le_succ _), r.sound⟩
        · show update w.proc h (some s) j = _
          rw [get_set, show w.proc = fun i => c.procs[i] from funext r.proc]; rfl
        · show update w.calls h 0 j ≤ c.moves + 1
          by_cases k : j = h
          · subst k; simp
          · rw [update_of_ne k]; exact (r.calls j).trans (Nat.le_succ _)⟩
    | _ => none
  else none

/-! ## The tests of a call -/
def readParts : ℕ → Bytes → List Bytes
  | fuel + 1, n :: d =>
    let len := (d.take n.val).foldl (fun x y => 256 * x + y.val) 0 / 8
    (d.drop n.val).take len :: readParts fuel ((d.drop n.val).drop len)
  | _, _ => []
def cohort (data : Bytes) : Bytes := List.ofFn (hashRun (encode [label "cohort", data]))
theorem cohort_eq (data : Bytes) : cohort data = hashOf tables data := by rw [cohort, hashRun_eq]; rfl
def holds (c : State a b) (y : Bytes) : Bool := c.rosters.any fun x => cohort x.2 = y
theorem holds_spec {c : State a b} {w : W a b} (r : Rep c w) {y} (h : holds c y = true) : w.Holds y := by
  obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h
  exact ⟨x, r.rosters ▸ hx, by rw [← cohort_eq]; exact of_decide_eq_true e⟩
/-- The crate's own reader finds in these bytes a record of this name, roster and key. -/
def isRecord (named old key y : Bytes) : Bool :=
  if l : named.length = 64 ∧ y.length ≤ Usize.max then
    match okOf (key_share.KeyShare.read (X := ext) (arr 64#usize (fix _ named)) (.from (unbytes y) (by simpa [unbytes] using l.2))) with
    | some ⟨some p, _⟩ => (match okOf (key_share.key_hash (X := ext) p.key) with
      | some ⟨k, _⟩ => bytes k.val = key ∧ cohort (bytes (show alloc.vec.Vec U8 from p.committee).val) = old
      | none => false)
    | _ => false
  else false
theorem isRecord_spec {named old key y : Bytes} (h : isRecord named old key y = true) :
    ∃ r, savedIn tables named y = some r ∧ hashOf tables r.committee = old ∧ tables.keyHash r.rho r.t = key := by
  unfold isRecord at h
  split at h
  · next l =>
    split at h
    · next p e _ =>
      split at h
      · next k ek _ =>
        have s := keyShare_read_spec (X := ext) (arr 64#usize (fix _ named)) (.from (unbytes y) (by simpa [unbytes] using l.2))
        rw [e, WP.spec_ok, bytes_arr, ofFn_fix (64#usize).val _ l.1, Slice.from_val, bytes_unbytes] at s
        obtain ⟨r, hr, is⟩ : ∃ r, savedIn tables named y = some r ∧ KeyShareIs tables p r := by
          rw [ext_tables] at s
          generalize hq : savedIn tables named y = q at s
          cases s with
          | some i => exact ⟨_, rfl, i⟩
        have t := key_hash_spec (X := ext) (rho := r.rho) (T := r.t) (k := p.key) (by rw [ext_tables]; exact is.key)
        rw [ek, WP.spec_ok, ext_tables] at t
        have h := of_decide_eq_true h
        exact ⟨r, hr, by rw [← cohort_eq, ← is.committee]; exact h.2, by rw [← t]; exact h.1⟩
      · cases h
    · cases h
  · cases h
def stored (c : State a b) (named old key : Bytes) : Bool :=
  decide (∃ h : Fin (a + b), ∃ e ∈ c.disks[h], e.1.length = 64 ∧ c.disks[h].lookup e.1 = some e.2 ∧ isRecord named old key e.2 = true)
theorem stored_spec {c : State a b} {w : W a b} (r : Rep c w) {named old key} (h : stored c named old key = true) :
    w.Stored (kitOf a b) named old key := by
  obtain ⟨j, e, -, l, k, i⟩ := of_decide_eq_true h
  obtain ⟨s, hs⟩ := isRecord_spec i
  exact ⟨j, fix 64 e.1, e.2, s, rfl, by rw [r.disk, Disk.out, ofFn_fix _ _ l, k], hs⟩
def task (c : State a b) (joins : Bool) (d : Bytes) : Bool :=
  let p := readParts 16 d
  encode p = d ∧ holds c (p.getD 3 []) = true ∧ (p.getD 1 [] = [3] → holds c (p.getD 6 []) = true) ∧
    (joins = true → stored c (p.getD 5 []) (p.getD 3 []) (p.getD 7 []) = true)
def admits (c : State a b) : Public → Bool
  | .start d => task c false d
  | .join d => task c true d
  | _ => true
def passes (c : State a b) (x : Public) (count : ℕ) : Bool :=
  (∀ s ∈ x.strings, s.length < 2 ^ 60) ∧ (∀ n ∈ x.nums, n < 2 ^ 64) ∧ c.moves < 1000 ∧ admits c x = true ∧ count + 5 < 2 ^ 64
theorem passes_spec {c : State a b} {w : W a b} (r : Rep c w) (h : Fin (a + b)) {x count} (t : passes c x count = true) :
    w.Passes (kitOf a b) 1000 h x ∧ x.lastCount count < 2 ^ 64 := by
  obtain ⟨s, n, m, ad, l⟩ := of_decide_eq_true t
  have dec {j d} (hd : d.length < 2 ^ 60) (k : task c j d = true) : decodeParts d = some (readParts 16 d) := by
    have e := (of_decide_eq_true k).1
    have := Code.decodeParts_encode (p := readParts 16 d) (by rw [e]; omega)
    rwa [e] at this
  have calls := r.calls h
  have log (f : Logged (setup a b) → Bool) : (w.log.filter f).length < 1000 :=
    lt_of_le_of_lt ((List.length_filter_le ..).trans r.log) m
  refine ⟨⟨rfl, s, n, by omega, by omega, ?_, ?_, fun d _ => ⟨fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩⟩, ?_⟩
  · cases x with
    | start d | join d =>
      have k := of_decide_eq_true ad
      exact ⟨_, dec (s d (by simp [Public.strings])) ad, holds_spec r k.2.1, fun e => holds_spec r (k.2.2.1 e)⟩
    | _ => trivial
  · rintro d rfl
    exact ⟨_, dec (s d (by simp [Public.strings])) ad, stored_spec r ((of_decide_eq_true ad).2.2.2 rfl)⟩
  · refine le_trans (Nat.mul_le_mul_left _ (log _)) (by show 256 * 1000 ≤ 2 ^ 20; decide)
  · exact lt_trans (log _) (by show 1000 < 2 ^ 23; decide)
  · exact lt_trans (log _) (by show 1000 < 2 ^ 20; decide)
  · cases x <;> simp only [Public.lastCount] <;> omega

/-! ## Calls -/
/-- A call that is under way on a thread of its own, from the process s with the disk d. -/
structure Job (a b : ℕ) where
  (h : Fin (a + b)) (x : Public) (u : Fin 3 → Sixty) (count : ℕ) (s : signer.party.Signer) (d : Disk)
  (r : _root_.Task (Result (Refine.MoulinMajorityFull.Shown × signer.party.Signer)))
  is : r.get = SignerProgram.call (X := ext) x ⟨u, sound, d.out, count⟩ s
def Job.From (j : Job a b) (c : State a b) : Prop := c.procs[j.h] = some j.s ∧ c.disks[j.h] = j.d
@[noinline] def callRun (x : Public) (u : Fin 3 → Sixty) (d : Disk) (count : ℕ) (s : signer.party.Signer) :=
  SignerProgram.call (X := ext) x ⟨u, sound, d.out, count⟩ s
def begins (c : State a b) (h : Fin (a + b)) (x : Public) (u : Fin 3 → Sixty) (count : ℕ) : Option {j : Job a b // j.From c} :=
  match e : c.procs[h] with
  | some s => some ⟨⟨h, x, u, count, s, c.disks[h], Task.spawn (prio := .dedicated) fun _ => callRun x u c.disks[h] count s, rfl⟩, e, rfl⟩
  | none => none
/-- The move of a call that has ended. The state keeps all other hosts. -/
def ends (c : State a b) (j : Job a b) (f : j.From c) : Option {y : Refine.MoulinMajorityFull.Shown × State a b //
    Step c j.u (.ask j.h j.x sound j.count) y.1 y.2 ∧ ∀ i : Job a b, i.h ≠ j.h → i.From c → i.From y.2} :=
  if t : passes c j.x j.count then
    match okOf j.r.get with
    | some ⟨(z, s), e⟩ =>
      match diskOf (Host.files s.participant.host) with
      | some d =>
        if k : keeps j.d d.1 then
          some ⟨(z, { c with procs := c.procs.set j.h (some s), disks := c.disks.set j.h d.1, moves := c.moves + 1 }), ⟨rfl, rfl, fun w r => by
            obtain ⟨p, l⟩ := passes_spec r j.h t
            have g : w.Passes (kitOf a b) 1000 j.h j.x ∧ j.x.lastCount j.count < 2 ^ 64 ∧
                (sound.fails = true → ∀ d, j.x ≠ .start d ∧ j.x ≠ .join d) := ⟨p, l, nofun⟩
            have wd : w.disk j.h = j.d.out := by rw [r.disk, f.2]
            have pd : (P a b).disk tables s = d.1.out := d.2.symm
            have kf := keeps_spec k
            have m : move j.u (.ask j.h j.x sound j.count) w = w.take j.h j.x (.ok (z, s)) := by
              simp only [move, World.move, r.proc, f.1, if_pos g]
              rw [call_eq, wd, ← j.is, e]; rfl
            rw [m, take_ok (P := P a b) w j.h j.x z s (by rw [wd, pd]; exact kf), pd]
            refine ⟨rfl, r.pk, r.seeds, r.rosters, fun i => ?_, fun i => ?_, fun i => ?_, Nat.succ_le_succ r.log, r.sound⟩
            · show update w.proc j.h (some s) i = _
              rw [get_set, show w.proc = fun i => c.procs[i] from funext r.proc]; rfl
            · show update w.disk j.h d.1.out i = _
              rw [get_set]
              by_cases q : i = j.h
              · subst q; simp
              · rw [update_of_ne q, update_of_ne q, r.disk]
            · show update w.calls j.h (w.calls j.h + 1) i ≤ c.moves + 1
              by_cases q : i = j.h
              · subst q; simpa using r.calls _
              · rw [update_of_ne q]; exact (r.calls i).trans (Nat.le_succ _)⟩,
            fun i ne fi => ⟨by show (c.procs.set j.h _)[i.h] = _; rw [get_set, update_of_ne ne]; exact fi.1,
              by show (c.disks.set j.h _)[i.h] = _; rw [get_set, update_of_ne ne]; exact fi.2⟩⟩
        else none
      | none => none
    | none => none
  else none
/-- The calls show the values zs in turn, and lead from c to c'. -/
inductive Steps : State a b → List (Job a b) → List Refine.MoulinMajorityFull.Shown → State a b → Prop
  | nil (c) : Steps c [] [] c
  | cons {c c₁ c' j z js zs} : Step c j.u (.ask j.h j.x sound j.count) z c₁ → Steps c₁ js zs c' → Steps c (j :: js) (z :: zs) c'
theorem Steps.reached {c c' : State a b} {js zs} (s : Steps c js zs c') : c.Reached → c'.Reached := by
  induction s with
  | nil => exact id
  | cons s _ ih => exact ih ∘ s.reached
/-- The moves of calls at distinct hosts. The number is the place of the call that the tests refused. -/
def endAll (c : State a b) : (js : List (Job a b)) → (js.map (·.h)).Nodup → (∀ j ∈ js, j.From c) →
    Except ℕ {y : List Refine.MoulinMajorityFull.Shown × State a b // Steps c js y.1 y.2}
  | [], _, _ => .ok ⟨([], c), .nil c⟩
  | j :: js, n, f =>
    match ends c j (f j List.mem_cons_self) with
    | none => .error j.h.val
    | some ⟨(z, c₁), s, o⟩ =>
      match endAll c₁ js (List.nodup_cons.1 n).2 fun i hi => o i
          (fun e => (List.nodup_cons.1 n).1 (List.mem_map.2 ⟨i, hi, e⟩)) (f i (List.mem_cons_of_mem _ hi)) with
      | .error e => .error e
      | .ok ⟨(zs, c'), t⟩ => .ok ⟨(z :: zs, c'), .cons s t⟩
abbrev Game (a b : ℕ) := {c : State a b // c.Reached}
/-- Calls at distinct hosts, formed side by side and then taken in turn as moves. -/
def askAll (c : Game a b) (l : List (Fin (a + b) × Public × (Fin 3 → Sixty) × ℕ)) : Except ℕ (List Refine.MoulinMajorityFull.Shown × Game a b) :=
  match l.mapM fun (h, x, u, n) => begins c.1 h x u n with
  | none => .error 1000
  | some js =>
    if n : ((js.map (·.1)).map (·.h)).Nodup then
      match endAll c.1 (js.map (·.1)) n (fun j hj => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj; exact i.2) with
      | .error e => .error e
      | .ok ⟨(zs, c'), s⟩ => .ok (zs, ⟨c', s.reached c.2⟩)
    else .error 1001
/-- A game's state stands for a world of play on code that no call has broken. -/
theorem Game.unbroken (c : Game a b) : ∃ w : W a b, Played c.1.seed c.1.moves w ∧ w.broke = false :=
  let ⟨w, p, r⟩ := c.2; ⟨w, p, r.sound⟩
end Replay
