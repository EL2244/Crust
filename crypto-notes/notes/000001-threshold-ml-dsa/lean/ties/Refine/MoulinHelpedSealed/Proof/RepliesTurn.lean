import Refine.MoulinHelpedSealed.Proof.RepliesRead
import Refine.MoulinHelpedSealed.Proof.FormatsSize
import Refine.MoulinHelpedSealed.Proof.ValuesAlike
/-! # The tests on a reply and the bytes of the next message, for each round of a batch -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Helped.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
variable {G : Setup} {V α : Type}
open Refine.Helped (Sound RoundOk Flies isTagged partyList)
namespace Fixed
variable {F : Fixed G V} {a : Proc G} {H : Here G} {key : KeyInfo} {v : Vals} {pl : Place G} {y inner : Bytes} {row : List Dig}
theorem holders_sub {t : MoulinHelped.Task G} : t.holders ⊆ t.parties := t.holders_subset
/-- What the process and the state share in each round: the batch, the parties and the keys. -/
structure Ground (F : Fixed G V) (a : Proc G) (H : Here G) : Prop where
  (sound : Sound H.l.task) (whole : Sound a.t) (batch : ∃ S key K, H.l.task = .batch S key K) (batch' : ∃ S key K, a.t = .batch S key K) (new : H.l.task.receivers = ∅)
  (party : H.l.party = F.i) (mem : F.i ∈ H.l.task.parties) (sub : H.l.task.parties ⊆ a.t.parties) (home : ∀ j ∈ a.t.parties, F.In j)
  (keys : ∀ j ∈ a.t.parties, j ≠ F.i → H.keys j = List.ofFn (F.key j)) (zero : H.l.attempts = 0) (many : H.l.task.attempts ≠ 0)
theorem matches_of {t : MoulinHelped.Task G} : (∃ S key K, t = .batch S key K) → (t matches .batch ..) = true := by rintro ⟨_, _, _, rfl⟩; rfl
theorem code_eq' {t : MoulinHelped.Task G} {N : Setting G V} {i} {past : List (Broadcast G)} (h : Sound t) (hb : ∃ S key K, t = .batch S key K) (hd : past ≠ []) (y : Inner G)
    (hs : ∀ S, .octets S ∈ (roundAt t (past.length + 1)).2 → i ∈ S → ((List.finRange 64).flatMap fun c => (y.2.1 c).elim [] List.ofFn).length = 64 * t.audits) :
    List.ofFn (N.wire.code t i past y) = body (linkAt t (past.length + 1) i) y.1 ((List.finRange 64).flatMap fun c => (y.2.1 c).elim [] List.ofFn) y.2.2 ∧
    48 + (List.ofFn (N.wire.code t i past y)).length ≤ 2 ^ 25 := by
  obtain ⟨_, _, _, rfl⟩ := hb; exact code_eq rfl h hd y hs
theorem Ground.hi (g : F.Ground a H) : F.In F.i := g.home _ (g.sub g.mem)
theorem Ground.ok (g : F.Ground a H) : RoundOk H.l := Refine.Helped.roundOk_session g.sound g.zero (.inl g.new)
theorem old_of {t : MoulinHelped.Task G} (h : t.receivers = ∅) {j} (m : j ∈ partyList t) : j ∈ t.parties := by
  have := Refine.Helped.mem_partiesOf.1 m; rw [h] at this; simpa using this
/-- The run c waits in the round at which H stands. -/
structure Waiting {O Q β : Type} {R : Q → Type} (F : Fixed G V) (a : Proc G) (H : Here G) (c : MoulinHelped.Run G O O Q R β) (k) (lock : Bool) : Prop where
  (ground : F.Ground a H) (face : faceOf a.memory 0 = faceAt c) (entry : lastEntry F.i a.memory = H.l.last.entry F.i) (wait : c.wait = some k)
  (last : F.Last c H lock) (task : c.transcript.task = H.l.task) (count : c.transcript.past.length = H.l.n) (quiet : ∀ r ∈ c.transcript.past, r.request.1 = [])
  (round : Rounding a.t a.depth H) (begun : F.Begun a H) (n0 : H.l.n ≠ 0) (two : a.depth = 2 ↔ H.l.n = 2) (d0 : a.depth ≠ 0)
  (live : a.live = true) (waits : a.waits = true) (unready : ready a.memory = false)
section
variable {O Q β : Type} {R : Q → Type} {c : MoulinHelped.Run G O O Q R β} {k lock}
theorem facing_of (g : F.Ground a H) (l : F.Last c H lock) (t : c.transcript.task = H.l.task) (n : c.transcript.past.length = H.l.n)
    (q : ∀ r ∈ c.transcript.past, r.request.1 = []) : Facing (faceAt c) H := by
  obtain ⟨-, s, u, e, h₁, h₂, h₃, -, p, -⟩ := l
  have : faceAt c = ⟨c.transcript.task, c.transcript.past, s.step, s.echo, s.lists, s.spread⟩ := by unfold faceAt; rw [e]; rfl
  rw [this]; exact facing_batch q t n g.zero p h₁ h₂ h₃
theorem Waiting.facing (w : F.Waiting a H c k lock) : Facing (faceAt c) H := facing_of w.ground w.last w.task w.count w.quiet
theorem Ground.knows (g : F.Ground a H) (p : H.l.picks = []) : Knows H.l := knows_batch (matches_of g.batch) g.zero p
theorem Ground.later (g : F.Ground a H) (n0 : H.l.n ≠ 0) : Later H.l := later_batch (matches_of g.batch) g.zero n0
/-- The common part as the process reads it. -/
def heardAt (F : Fixed G V) (a : Proc G) (H : Here G) (x : Cut G) (c : Bytes) : Broadcast G := { (H.landingAt F.X x c).r with
  sid := if a.depth = 1 then block 64 x.word 0 else a.rid
  audited := if a.depth = 2 ∧ ¬ Served (H.auditAt F.X x) a.t.audits a.t.candidates 0 then ∅ else (H.landingAt F.X x c).r.audited }
theorem Ground.word (g : F.Ground a H) (hn : H.l.n = 1 ∨ H.l.n = 2) {c p} {x : Cut G} (hx : H.l.cut c p = some x) : x.word.length = 64 := by
  obtain ⟨S, key, K, e⟩ := g.batch
  have := (Refine.Helped.Prep.rounds_facts (t := H.l.task) (key := key) ⟨S, K, e⟩ H.l.n (by unfold lockAt; split <;> omega)).2.2.2.2.1 hn
  rw [← show H.l.fields = _ from if_pos g.zero] at this
  exact (Refine.Helped.word_slice g.ok hx this).2
theorem Waiting.audit (w : F.Waiting a H c k lock) {c' p x} (hx : H.l.cut c' p = some x) : F.auditFor a c' = H.auditAt F.X x := by
  unfold auditFor Here.auditAt
  by_cases d : a.depth = 2
  · have := w.ground.word (.inr (w.two.1 d)) hx
    rw [if_pos d, if_pos ⟨w.two.1 d, w.ground.many⟩, show F.D.wire = F.N.wire from rfl, word_at (d ▸ w.round) hx, point_audit (by omega), Here.ridAt, if_neg w.n0, w.begun.rid]
  · rw [if_neg d, if_neg fun u => d (w.two.2 u.1)]
theorem inner_short (h : F.Passes a y inner row) (hy : y.length < 2 ^ 60) : (unframe inner).1.length < 2 ^ 60 := by
  have := congrArg List.length h.whole
  simp only [List.length_append] at this
  simp only [unframe, List.length_take, List.length_drop]; omega
/-- A reply that is not cut ends the batch. -/
theorem Waiting.uncut (w : F.Waiting a H c k lock) (h : F.Passes a y inner row) (hx : H.l.cut (unframe inner).1 (unframe inner).2 = none) (armed) :
    Drops a .nothing (F.takes armed a (.reply y)) := by
  have e : F.runs (a.reads F.i F.D F.store.1 (.reply y)) = .drop := by
    rw [reads_passes h w.unready]; dsimp only; rw [if_neg w.d0]
    rcases read_none (N := F.N) (rid := a.rid) (u := F.auditFor a (unframe inner).1) (e := lastEntry F.i a.memory) w.round w.ground.party hx with u | u
    · rw [show F.D.wire = F.N.wire from rfl, u]
    · rw [show F.D.wire = F.N.wire from rfl, u]; split <;> first | rfl | simp_all
  rw [takes, e]
  simp only [Proc.take, w.live, w.waits, not_true_eq_false, if_false, or_true, if_true, runs_drop]
  exact ⟨_, rfl, rfl, rfl, Iff.rfl, fun _ => rfl⟩
/-- A reply that is cut goes to the inner step. -/
theorem Waiting.takes_eq (w : F.Waiting a H c k lock) (h : F.Passes a y inner row) {x}
    (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed) : F.takes armed a (.reply y) =
    F.runs (a.reply F.i F.D F.store.1 (F.heardAt a H x (unframe inner).1) ((H.linkAt F.X x (unframe inner).1).received x) (tagIn x) (F.dueAt a)
      (listing a inner row) ((unframe inner).2 ++ (F.dueAt a).elim [] List.ofFn)) := by
  rw [takes, reads_passes h w.unready]; dsimp only
  rw [if_neg w.d0, show F.D.wire = F.N.wire from rfl, common_at w.round w.n0 hx (w.audit hx), own_at w.round w.ground.party w.entry hx,
    w.audit hx]
  simp only [Proc.take, w.live, w.waits, not_true_eq_false, if_false, if_true]
  rfl
/-- The tests of the inner step. -/
theorem Waiting.took (w : F.Waiting a H c k lock) (bk : H.ReadsBack F.X) {c' p x} (hx : H.l.cut c' p = some x) :
    let r := F.heardAt a H x c'
    let o := Sessions.took c r ((H.linkAt F.X x c').received x) fun j e => F.tests a.th (faceOf a.memory 0) j e (tagIn x j)
    match H.testAt F.X c' p with
    | .ok x' => x' = x ∧ o = some (.inr (k r (H.landingAt F.X x c').lst))
    | .error (_, u) => u = none ∧ o = some (.inl .quiet) ∨ ∃ j ∈ a.t.parties, u = some (le 1 (G.point j)) ∧ o = some (.inl (.complaint j)) := by
  intro r o
  obtain ⟨pa, s, u, e, h₁, h₂, h₃, -, pk, ft⟩ := w.last
  have g := w.ground; have kn := g.knows pk
  have := took_eq (N := F.N) (a := c) (k := k) (s := s) (b := H.l.last) (r := r) (handed := (H.linkAt F.X x c').received x)
    (τ := fun j e => F.point (.keyed (F.key j) (.echo j F.i a.th e))) w.facing kn ft g.ok bk (g.later w.n0) g.many w.wait (by rw [e]; rfl) (pa.trans g.party.symm) rfl
    ⟨h₁, h₂, h₃⟩ hx (by rw [h₃, landing_lst]; rfl) fun j hj f hf tg y hy => by
      obtain ⟨f', m, tg', sr⟩ := ft.sources j hj
      have jm : j ∈ H.l.task.parties := by
        have : j ∈ f'.senders H.l.task := by
          cases f' <;> first | exact (List.mem_filter.1 sr).1 | cases tg'
        exact old_of g.new ((g.ok.senders f' m).2 this)
      have ne : j ≠ F.i := g.party ▸ ne_of_mem_erase hj
      rw [g.party]
      exact tag_from g.new g.party g.hi (g.home j (g.sub jm)) ne (g.keys j (g.sub jm) ne) w.begun.th (kn.short f hf) (by omega)
  dsimp only at this
  have eo : o = Sessions.took c r ((H.linkAt F.X x c').received x) fun j e =>
      decide (tagIn x j = F.point (.keyed (F.key j) (.echo j F.i a.th (F.N.wire.said (faceAt c) j e)))) := by simp only [o, w.face]; rfl
  rw [← eo] at this
  split <;> rename_i e' <;> rw [e'] at this
  · exact this
  · rcases this with ⟨-, b, d⟩ | ⟨j, m, -, b, d⟩
    · exact .inl ⟨b, d⟩
    · exact .inr ⟨j, g.sub (mem_of_mem_erase m), by rw [b, number_plain g.new], d⟩
/-- The bytes of the message m, which the run c has sent in the state H of the process a. -/
theorem bytes_eq (g : F.Ground a H) (l : F.Last c H lock) (t : c.transcript.task = H.l.task) (n : c.transcript.past.length = H.l.n)
    (q : ∀ r ∈ c.transcript.past, r.request.1 = []) (rd : Rounding a.t (a.past.length + 1) H) (n0 : H.l.n ≠ 0) (ne : a.past ≠ [])
    (th : H.l.digest = List.ofFn a.th) (cn : Canon H.l H.l.last) (seeds : Fin 64 → Dig)
    (oct : ∀ S, .octets S ∈ H.l.fields → F.i ∈ S → let o := (List.finRange 64).flatMap fun c : Fin 64 => ((H.l.last.seeds c).map fun _ => seeds c).elim [] List.ofFn
      o = H.entryAt F.X H.l.last (.octets S) ∧ o.length = 64 * a.t.audits) :
    let m := a.bytes F.i F.D H.l.last seeds (F.tagsFor a.th (faceAt c) (.sent H.l.last))
    m = H.messageAt F.X H.l.last ∧ 48 + m.length ≤ 2 ^ 25 := by
  intro m
  have fc := facing_of g l t n q
  obtain ⟨-, -, -, -, -, -, -, -, pk, ft⟩ := l
  have kn := g.knows pk
  obtain ⟨e₁, e₂⟩ := code_eq' (N := F.N) (i := F.i) g.whole g.batch' ne
    ({ H.l.last with seeds := fun _ => none }, fun c => (H.l.last.seeds c).map fun _ => seeds c, F.tagsFor a.th (faceAt c) (.sent H.l.last))
    fun S m u => (oct S (rd.fields ▸ m) u).2
  refine ⟨e₁.trans ((body_seeds ..).trans ?_), e₂⟩
  refine body_message (N := F.N) (τ := fun j e => F.point (.keyed (F.key j) (.echo F.i j a.th e))) ⟨rd.task, g.party.symm, rd.fields⟩ fc kn ft g.ok
    (g.later n0) cn (fun u j => ?_) (fun f hf tg j hj y hy => ?_) fun S m u => (oct S m (g.party ▸ u)).1
  · simp only [tagsFor]; rw [if_pos (g.party ▸ u), g.party]; rfl
  · obtain ⟨-, sb, nm⟩ := g.ok.targets f hf H.l.party
    have jm := old_of g.new (sb hj)
    have ne : j ≠ F.i := fun u => nm (by have v : j = H.l.party := u.trans g.party.symm; subst v; exact hj)
    rw [g.party]
    exact tag_to g.new g.party g.hi (g.home j (g.sub jm)) (g.keys j (g.sub jm) ne) th (kn.short f hf) (by omega)
end
end Fixed
end Refine.MoulinHelpedSealed
