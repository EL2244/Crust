import Refine.MoulinMajorityFull.Proof.JoinPlanKeysEarly
import Refine.MoulinMajorityFull.Proof.JoinPlanKeysSched
import Refine.MoulinMajorityFull.Proof.JoinSettleHelp
import Refine.MoulinMajorityFull.Proof.StartOpenLast
import MoulinMajority.Proof.AlgSeats
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking
variable {G : Setup} {X : Tables} {K : Kem} {d : Duty G} {t : MoulinMajority.Task G} {r : RunOf G} {H : Here G} {c p : Bytes} {x : Cut G}

def keyTail : Last Unit → Run G (Last Bytes) | .done _ => (Last.done ·.report) <$> get | .last m => pure (.last m)
variable (X d t) in
def Static (r : RunOf G) : Prop := r.party ∈ t.parties ∪ t.receivers ∧
  (r.kind ≠ 3 → r.storedUnder = List.ofFn (X.hashOf "cohort" [d.committee]) ∧ r.origin = d.origin)
variable (X K d t) in
def LateK (r : RunOf G) (k : Cont G (Last Bytes)) : Prop :=
  ∃ (H : Here G) (keep : OutputShares) (kf : Broadcast G → (Party G → Vals) → PostCommit G Unit), Stands t r H ∧ Static X d t r ∧ passAt t < r.round ∧
    (∀ c p φ, k (some (c, p, φ)) = Run.prog (Here.take K c p >>= fun y => late K keep (serve d keep) (kf y.1 y.2) >>= keyTail) H) ∧
    (r.Reports ∧ H.lists = false ∧ H.report = r.report.write ∧ (∀ y l, ∃ key, kf y l = .ask (.report key) .done) ∨
      ¬ r.Reports ∧ ∀ y l x r', (H.spread = false → r.kind = 1 → ∀ v, fit G.point t.parties t.f l = some v → x = v) → Heard r x r' →
        Sched t (kf y l) r')

theorem kinds (k : Kind t r) (z : t.attempts = 0) (ok : t.Ok) : r.kind = 1 ∨ r.kind = 3 ∨ r.kind = 4 := by
  cases t with
  | keygen => exact .inl k
  | batch => have := ok.2.2.2.1; simp only [Task.attempts] at z; omega
  | reshare => dsimp only [Kind] at k; split at k <;> simp [k]
theorem heard_static : (r.heard X c p).storedUnder = r.storedUnder ∧ (r.heard X c p).origin = r.origin ∧ (r.heard X c p).named = r.named := by
  unfold RunOf.heard RunOf.keyed; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem Static.heard (h : Static X d t r) : Static X d t (r.heard X c p) := by
  unfold Static; rw [(heard_kind c p).1, (heard_kind c p).2.2, heard_static.1, heard_static.2.1]; exact h
theorem Static.kept (h : Static X d t r) (m) : Static X d t (r.kept t m) := by
  unfold RunOf.kept; split_ifs <;> exact h
def fittedOf (r : RunOf G) (c p : Bytes) : ℕ → Vals := Trace.fitted (G := G)
  { party := r.party, parts := [], r := ⟨[], [], 0, 0, []⟩, new := [], makes := true, joins := true, n := r.round - 1 } c p
theorem heard_heard (k5 : r.kind ≠ 5) : Heard r (fittedOf r c p) (r.heard X c p) := by
  unfold RunOf.heard RunOf.keyed Heard fittedOf
  rw [if_neg k5]
  dsimp only
  split_ifs <;> first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | omega
theorem fitted_eq (hS : Stands t r H) (st : Static X d t r) (k : r.kind = 1) (hx : H.l.cut c p = some x) {v}
    (hv : fit G.point t.parties t.f (commonL X H x c).list = some v) : fittedOf r c p = v := by
  have run := hS.run (by omega)
  have kind := hS.kind'
  have et := hS.task
  cases t with
  | batch => dsimp only [Kind] at kind; omega
  | reshare => dsimp only [Kind] at kind; split at kind <;> omega
  | keygen ρ =>
    obtain rfl : G.committee r.party = ρ := by simpa [Task.parties, Task.receivers, Setup.members] using st.1
    unfold fittedOf Trace.fitted
    dsimp only
    rw [show Link.cut _ c p = H.l.cut c p by
      unfold Link.cut Link.fields; simp only [et, hS.party, run.1, if_true, show r.round - 1 = H.l.n by omega], hx, Option.bind_some]
    rw [show (Link.common _ x _ 0 c).list = (commonL X H x c).list by simp only [commonL, Link.common, et], hv]; rfl
theorem link_late {L L₀ : Link G} (e : L = { L₀ with runBelow := L.runBelow, taken := L.taken }) (b c d f) :
    ({ L with live := b, taken := c, last := d, picks := f } : Link G) =
      { L₀ with runBelow := L.runBelow, live := b, taken := c, last := d, picks := f } := by
  rw [e]
theorem last_at (ok : t.Ok) (z : t.attempts = 0) (k : Kind t r) (m : r.party ∈ t.parties ∪ t.receivers) {n : ℕ} (h3 : 3 ≤ n) (h5 : r.kind = 3 → n ≤ 5) :
    LastAt t r.party n = decide (r.kind = 3 ∧ n = 5) := by
  cases t with
  | keygen ρ => rw [lastAt_make ρ _ (by simpa [Task.receivers] using m), eq_comm, decide_eq_false_iff_not]; have : r.kind = 1 := k; omega
  | batch => have := ok.2.2.2.1; simp only [Task.attempts] at z; omega
  | reshare S key ρ =>
    have dis := ok_disjoint _ ok
    dsimp only [Kind] at k
    by_cases o : r.party ∈ (Task.reshare S key ρ : MoulinMajority.Task G).parties
    · have n' := disjoint_left.1 dis o
      rw [if_pos o] at k
      have := h5 k
      interval_cases n <;> simp [LastAt, Task.rounds, Task.partyList, Task.receiverList, o, n', k]
    · have n' := (mem_union.1 m).resolve_left o
      rw [if_neg o] at k
      rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> first | omega | simp [LastAt, Task.rounds, Task.partyList, Task.receiverList, o, n', k]
theorem stored_field (hG : G.Ok) (ok : t.Ok) (k : Kind t r) (m : r.party ∈ t.parties ∪ t.receivers) (k14 : r.kind = 1 ∨ r.kind = 4) :
    ∃ A, t.rounds.getD (storesAt r.kind) [] = [.echo "stored" A A] ∧ r.party ∈ A ∧ 3 ≤ A.length := by
  cases t with
  | keygen ρ =>
    have := f_bounds hG ok
    rw [show r.kind = 1 from k]
    exact ⟨_, rfl, by simpa [Task.receivers, Task.partyList] using m, by rw [Task.partyList, length_sort]; omega⟩
  | batch => dsimp only [Kind] at k; omega
  | reshare S key ρ =>
    dsimp only [Kind] at k
    split at k
    · omega
    next o =>
    have n' := (mem_union.1 m).resolve_left o
    rw [k]
    refine ⟨_, rfl, by simpa [Task.receiverList] using n', ?_⟩
    rcases (hG.2 ρ).2.2 with e | e
    · exact absurd n' (by simp [Task.receivers, e])
    · rw [Task.receiverList, length_sort]; exact e.1.trans e.2.1

variable (ok : t.Ok) (z : t.attempts = 0) (hS : Stands t r H) (st : Static X d t r) (hx : H.l.cut c p = some x) {H' : Here G}
  (hl : H'.l = { headLink X c H x with runBelow := H'.l.runBelow, taken := H'.l.taken }) (seeds : H'.seeds = H.seeds) (bare : H'.bare = H.bare)
include ok z hS st hx hl seeds bare
theorem send_step (pass : passAt t ≤ r.round) {keep s k} (h : Sched t (.send s k) (r.heard X c p)) (L : Line) :
    ¬ r.Stores ∧ ¬ r.Reports ∧
    ((r.kind = 3 ∧ r.round = 5) ∧ (∃ m H₂, next X (Run.prog (late K keep (serve d keep) (.send s k) >>= keyTail) H') L =
      .done (.ok (.last m, H₂)) L ∧ m.length ≠ 1) ∨
    ¬ (r.kind = 3 ∧ r.round = 5) ∧ ∃ m k', next X (Run.prog (late K keep (serve d keep) (.send s k) >>= keyTail) H') L = .wait m k' L ∧
      LateK X K d t ((r.heard X c p).kept t (m.getD [])) k' ∧ (m.getD []).length ≠ 1 ∧ (r.Wide → ∃ m', m = some m' ∧ m' ≠ [])) := by
  have ks := kinds hS.kind' z ok
  have run := hS.run (by omega)
  obtain ⟨e1, e2, e3⟩ := heard_kind (X := X) (r := r) c p
  obtain ⟨b, h⟩ := h
  rw [e1, e2] at b
  have ns : ¬ r.Stores := fun u => by have := u.1; have := u.2; split at b <;> omega
  refine ⟨ns, fun u => by have := u.1; have := u.2; split at b <;> omega, ?_⟩
  have en : H'.l.n = r.round := by rw [hl]; exact run.2.1
  have et : H'.l.task = t := by rw [hl]; exact hS.task
  have es : H'.l.party = r.party := by rw [hl]; exact hS.party
  have tr : H'.l.attempts = 0 := by rw [hl]; exact run.1
  have three := Keep.Core.passAt_pos t
  obtain ⟨m, hm, h1, len⟩ := message_ends (X := X) (H := H'.staged s.step) (s.body keep) (bare.trans hS.bare)
    fun _ => ⟨by show H'.l.n ≠ 0; omega, seeds ▸ run.2.2.2.2⟩
  have last : lastOf (H'.staged s.step).l = decide (r.kind = 3 ∧ r.round = 5) := by
    rw [lastOf_eq (l := (H'.staged s.step).l) tr]
    show LastAt H'.l.task H'.l.party H'.l.n = _
    rw [en, et, es]
    exact last_at ok z hS.kind' st.1 (by rcases t with ρ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | ⟨S, key, ρ⟩ <;> simp only [passAt, ↓reduceIte, Nat.add_one_ne_zero] at pass <;> omega) fun u => by rwa [if_pos u] at b
  rw [Refused.late_send, LawfulMonad.bind_assoc, round_next _ (hm L), last]
  by_cases u : r.kind = 3 ∧ r.round = 5
  · rw [if_pos (decide_eq_true u)]
    exact .inl ⟨u, m, _, rfl, h1⟩
  rw [if_neg (by simpa using u)]
  have hpass : ¬ (r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt) := fun x => by have := x.1; omega
  have hpass' : ¬ (t.slots ≠ 0 ∧ r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt) := fun x => hpass x.2
  have kept (m) : (r.heard X c p).kept t m = { r.heard X c p with round := r.round + 1 } := by
    unfold RunOf.kept
    rw [if_neg fun v => ns (by unfold RunOf.Stores at v ⊢; rwa [e1, e2] at v), if_neg fun v => by have h' := v.2.1; rw [e1] at h'; omega,
      if_neg (by omega), e2]
  refine .inr ⟨u, _, _, rfl, ⟨sentAt H' (s.body keep) s.echo s.lists s.spread s.step, keep, k,
    hS.next ok hx _ (link_late hl ..) seeds bare (by omega),
    st.heard.kept _, by rw [kept]; show _ < r.round + 1; omega, fun c p φ => congrArg (Run.prog · _) (answer_reply ..), .inr ?_⟩,
    sends_getD h1, fun w => ?_⟩
  · rw [kept]
    refine ⟨fun v => ?_, fun y l x r' a => e2 ▸ h (by rwa [e1, e2]) y l x r' a⟩
    have := v.1; have := v.2
    dsimp only at *
    rw [e1] at *
    split at b <;> omega
  · have kind := hS.kind'
    have w1 := w.1
    cases t with
    | batch => dsimp only [Kind] at kind; omega
    | reshare => dsimp only [Kind] at kind; split at kind <;> omega
    | keygen ρ =>
      have hf : (H'.staged s.step).l.fields = [.sum (Task.keygen ρ : MoulinMajority.Task G).partyList [(false, 1301), (true, 1301)]] := by
        show (if H'.l.attempts = 0 then H'.l.task.rounds.getD H'.l.n [] else _) = _
        rw [if_pos tr, et, en, w.2]; rfl
      have sends : (H'.staged s.step).l.party ∈ Field.senders (H'.staged s.step).l.task (.sum (Task.keygen ρ : MoulinMajority.Task G).partyList [(false, 1301), (true, 1301)]) := by
        show H'.l.party ∈ _
        rw [es]; simpa [Field.senders, Task.partyList, Task.receivers] using st.1
      have := len _ hf sends
      exact ⟨m, if_pos ⟨_, by rw [hf]; simp, sends⟩, fun e => by
        rw [e] at this; exact absurd (show 0 = Form.size [(false, 1301), (true, 1301)] from this) (by decide)⟩
end Refine.MoulinMajorityFull.Send
