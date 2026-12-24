import Refine.MoulinHelpedSealed.Proof.RepliesTurn
import Refine.MoulinHelpedSealed.Proof.ValuesSteps
import Refine.MoulinHelpedSealed.Proof.FormatsSteps
/-! # Where the process waits, and what a reply leaves -/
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
variable {F : Fixed G V} {a : Proc G} {H : Here G} {key : KeyInfo} {v : Vals} {pl : Place G} {y inner : Bytes} {row : List Dig} {s}
theorem Beside.inside (h : F.Beside key v a H pl) : ∀ j ∈ a.t.parties, F.In j := fun j m => by
  obtain ⟨S, K, e⟩ := h.task
  have := h.ok.1.1 m
  rw [e] at this
  show j ∈ G.members F.N.home
  rw [← h.home]; exact this
theorem Beside.sound (h : F.Beside key v a H pl) (hF : F.Good) : Sound a.t := ⟨hF.suits.laid.ok, h.ok.1, hF.suits.wide⟩
theorem Beside.ground (h : F.Beside key v a H pl) (hF : F.Good) (sh : Shown F.X key s H pl) (sub : H.l.task.parties ⊆ a.t.parties) : F.Ground a H :=
  have so := sh.flies.ok.sound
  ⟨so, h.sound hF, let ⟨S, K, e⟩ := sh.batch; ⟨S, _, K, e⟩, let ⟨S, K, e⟩ := h.task; ⟨S, _, K, e⟩, sh.batch.new, h.party,
    h.party ▸ old_of sh.batch.new sh.ch.choose_spec.choose_spec.member, sub, h.inside, h.keys, sh.attempts, by have := (sh.batch.attempts so).1; omega⟩
theorem quiet_snoc {l : List (Broadcast G)} (h : ∀ r ∈ l, r.request.1 = []) : ∀ r ∈ l ++ [({} : Broadcast G)], r.request.1 = [] := fun r m => by
  rcases List.mem_append.1 m with m | m
  exacts [h r m, by rw [List.mem_singleton.1 m]]
theorem Early.waiting {b k lock} (e : F.Early a H b lock) (h : F.Beside key v a H pl) (g : F.Ground a H) (w : b.wait = some k) (n : H.l.n < 18) :
    F.Waiting a H b k lock := by
  have d := e.depth; have c := e.count
  obtain ⟨pa, s, l, hl, r⟩ := e.last
  refine ⟨g, by simp only [faceOf, e.phases, e.batch, if_true], by simp only [lastEntry, e.phases, e.batch, hl]; rfl, w, ⟨pa, s, l, hl, r⟩,
    by rw [e.transcript, e.task], by rw [e.transcript, c]; simp, by rw [e.transcript]; exact quiet_snoc h.requests,
    rounding_early e.task d.symm g.zero (.inr (by omega)), e.begun, by omega, by rw [d], by omega, h.live,
    by simp only [Proc.waits, e.phases, e.batch, w]; rfl, by rw [ready, e.phases]; rfl⟩
theorem Loading.depth {c keep n} (e : F.Loading a H c keep n) : a.depth = n + if a.t.slots = 0 then 0 else 1 := by
  obtain ⟨b, hb, -⟩ := e.batch; rw [Proc.depth, hb, ← e.count.2.2]; rfl
theorem Loading.waiting {c keep n k} (e : F.Loading a H c keep n) (h : F.Beside key v a H pl) (g : F.Ground a H) (w : c.wait = some k) (hn : 17 ≤ n) :
    F.Waiting a H c k false := by
  have d := e.depth; have cn := e.count
  obtain ⟨pa, s, l, hl, r⟩ := e.last
  obtain ⟨S, K, et⟩ := h.task
  refine ⟨g, by simp only [faceOf, e.load], by simp only [lastEntry, e.load, hl]; rfl, w, ⟨pa, s, l, hl, r⟩, e.task.2.trans e.task.1.symm,
    cn.2.1.trans cn.1.symm, e.quiet, ?_, e.begun, by omega, by split at d <;> omega, by omega, h.live, by simp only [Proc.waits, e.load, w]; rfl,
    by rw [ready, e.load]; simp [e.open']⟩
  by_cases z : a.t.slots = 0
  · rw [if_pos z] at d
    exact rounding_early (e.task.1.trans ((Refine.Helped.Prep.after_facts ⟨S, K, et⟩).2.2.2.2 z)) (cn.1.trans d.symm) g.zero (.inl z)
  · rw [if_neg z] at d; exact rounding_late e.task.1 (by omega) g.zero z (by omega)
/-- The process after a reply, with the memory m. -/
def moved (F : Fixed G V) (a : Proc G) (inner : Bytes) (row : List Dig) (r : Broadcast G) (m : Memory G) : Proc G :=
  { a with th := F.nextHash a inner row, past := r :: a.past, memory := m }
section
variable {O Q β : Type} {R : Q → Type} {c : MoulinHelped.Run G O O Q R β} {k lock} {x : Cut G}
/-- A reply that is cut, by the inner step z. -/
theorem Waiting.reply_eq (w : F.Waiting a H c k lock) (h : F.Passes a y inner row) (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed) :
    let r := F.heardAt a H x (unframe inner).1; let z := F.stepped a r ((H.linkAt F.X x (unframe inner).1).received x) (tagIn x); let b := F.moved a inner row r z.2
    F.takes armed a (.reply y) = match z.1.1 with
    | .sent m => let last := F.i ∉ a.t.holders ∧ commits z.2
      some (.sealed (F.asks (.close .view b.th (taggers b.t b.depth) last
        (b.bytes F.i F.D m (F.asks (.seeds a.source a.first)) (F.tagsFor b.th (faceOf z.2 0) (.sent m))))), { b with live := ¬ last })
    | .complaint j => some (.complaint j, { b with live := false })
    | _ => F.runs (b.deposit F.i F.D) :=
  (w.takes_eq h hx armed).trans (runs_reply h w.d0 _ rfl _ _)
theorem drops_moved (d0 : a.depth ≠ 0) (r) {m : Memory G} (hm : m.batch.isSome) (u) : Drops a u (some (u, { F.moved a inner row r m with live := false })) :=
  ⟨_, rfl, rfl, rfl, ⟨fun e => by simp [Proc.depth, moved, hm] at e, fun e => absurd e d0⟩, fun _ => rfl⟩
/-- With no ready batch there is no deposit, and the process drops the batch. -/
theorem deposit_unready {b : Proc G} (h : ready b.memory = false) : F.runs (b.deposit F.i F.D) = some (.nothing, { b with live := false }) := by
  have : pool b.memory = none := by
    unfold ready at h; unfold pool
    rcases e : b.memory.phases 0 with _ | c
    · rfl
    · rw [e] at h; simpa using h
  unfold Proc.deposit; rw [this]; rfl
theorem moved_depth (d0 : a.depth ≠ 0) (r) {m : Memory G} (hm : m.batch.isSome) : (F.moved a inner row r m).depth = a.depth + 1 := by
  have : a.memory.batch.isSome := by_contra fun n => d0 (if_neg n)
  simp only [Proc.depth, moved, hm, this, if_true, List.length_cons]
/-- The state after a reply, past the first. -/
theorem shut_later (n0 : H.l.n ≠ 0) (c tail : Bytes) : let H' := shutAfter F.X H [] x c tail
    H'.l.task = H.l.task ∧ H'.l.party = H.l.party ∧ H'.l.n = H.l.n + 1 ∧ H'.l.attempts = H.l.attempts ∧ H'.l.nonce = H.l.nonce ∧ H'.l.sid = H.l.sid ∧
    H'.l.digest = List.ofFn (F.X.hashOf "view" [H.l.digest, c, tail]) ∧ H'.keys = H.keys ∧ H'.runs = H.runs ∧ H'.seeds = H.seeds ∧
    H'.past = (H.landingAt F.X x c).r :: H.past ∧ H'.l.audited = if H.l.n = 2 then (H.landingAt F.X x c).r.audited else H.l.audited := by
  simp only [shutAfter, shutView, Here.afterAt, Here.tailAt, Here.landingAt, Here.linkAt, Here.ridAt, if_neg n0, true_and]
  exact ⟨rfl, rfl⟩
theorem Waiting.begun' (w : F.Waiting a H c k lock) (hF : F.Good) (h : F.Passes a y inner row) (hy : y.length < 2 ^ 60) (r m) :
    F.Begun (F.moved a inner row r m) (shutAfter F.X H [] x (unframe inner).1 (row.flatMap List.ofFn)) := by
  obtain ⟨-, -, -, -, e₁, e₂, e₃, -, -, e₄, -⟩ := shut_later (F := F) (x := x) w.n0 (unframe inner).1 (row.flatMap List.ofFn)
  have := inner_short h hy
  have few : row.length ≤ 128 := by
    rw [h.count]
    refine (card_le_card (fun j m => w.ground.home j ?_)).trans (hF.suits.laid.card_le F.N.home)
    unfold taggers at m; split at m
    exacts [holders_sub m, m]
  exact ⟨e₂.trans w.begun.rid, by rw [e₃, w.begun.th]; exact congrArg _ (point_view (by omega) (by omega)).symm, e₁.trans w.begun.nonce, e₄.trans w.begun.seeds⟩
end
/-- The heard common part is that of the state but for the salt and a spent audit. -/
theorem heard_same {x : Cut G} {c} (n0 : H.l.n ≠ 0) (sid : H.l.sid = List.ofFn a.rid) (d1 : a.depth ≠ 1)
    (d2 : a.depth = 2 → Served (H.auditAt F.X x) a.t.audits a.t.candidates 0) : F.heardAt a H x c = (H.landingAt F.X x c).r := by
  rw [heardAt, if_neg d1, if_neg fun h => h.2 (d2 h.1), ← landing_sid (X := F.X) n0 sid x c]
end Fixed
end Refine.MoulinHelpedSealed
