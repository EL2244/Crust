import MoulinHelped.Proof.LinkKeepInv
noncomputable section
namespace MoulinHelped.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (g : Fix') (s : Wires G) (σ : Mach G)

def OnFirm (claim : (G : Setup) → Kit G → Fix' → Wires G → Mach G → Prop) : Prop :=
  ∀ G k g s σ, k.Ok → Firm k g s σ → ¬ Excused σ → claim G k g s σ
def ReadsFun : Prop := OnFirm fun G _ _ s σ => ∀ p (t t' : Task G), Reads s σ p t → Reads s σ p t' → t = t'
def ChainInj : Prop := OnFirm fun G _ g s σ => ∀ (t t' : Task G) p p' nb nb' rid rid' y n n' tr tr' st st' past past',
  (t.slots ≠ 0 → n < 18) → (t'.slots ≠ 0 → n' < 18) → Chain g s σ t p nb rid y n tr st past → Chain g s σ t' p' nb' rid' y n' tr' st' past' →
  t = t' ∧ p = p' ∧ nb = nb' ∧ rid = rid' ∧ n = n' ∧ tr = tr' ∧ st = st' ∧ past = past'
def Freshly : Prop := OnFirm fun _ _ g s σ => ∀ l r, Ready g s σ l r → (∀ y ∈ σ.2.firsts, y.1 ≠ l.first) →
  σ.2.Fresh (sh σ) l.first (ridOf l.task r) l
def Checked (l : Link G) (x : Cut G) (bad : Finset (Party G)) : Prop := ∀ z ∈ x.ps, Field.Tags z.1.1 → z.1.2 ∉ bad →
  ∀ c, pairOf (sh σ) l z.1.2 = some (.inl c) → (c, encode (l.tagged (nameOf' z.1.1) z.1.2 l.party
    (if z.1.1 matches .batched .. then z.2.take (z.2.length - 32) else x.bytes z.1.2))) ∈ (sh σ).tagged
def Mate (l : Link G) (j : Party G) : Prop := ∃ y ∈ σ.2.firsts, y.2.2.party = j ∧ y.2.2.sid = l.sid ∧ pairOf (sh σ) l j = pairOf (sh σ) y.2.2 l.party
def Logs : Prop := OnFirm fun G _ g s σ => ∀ (H O Q β : Type) (R : Q → Type) (a : Run G H O Q R β) (l l' : Link G) common private' x bad tidy u,
  Snap σ l → Digests g s σ l a.transcript → a.party = l.party → l.cut common private' = some x → Checked σ l x bad → Hears l → Brief l →
  (∀ y ∈ a.log.head?, Shaped l.task l.party tidy l.fields y.1) → l'.task = l.task → l'.party = l.party →
  Logged a (tagsAt σ a.transcript) (Mate σ l) (l'.common x s u common) ⟨fun _ => none, l'.received x, bad⟩
def Unnamed : Prop := OnFirm fun _ _ _ _ σ => ∀ l j, Snap σ l → j ∈ others l → j ∉ Setup.corrupt _ → Mate σ l j →
  ¬ σ.2.Names l.first j ∧ ∀ a ∈ (wd σ).runs[l.first]?, ∀ (e : ℕ), ∀ b ∈ (wd σ).runs[e]?, b.party = j → b.transcript.sid = a.transcript.sid → ¬ σ.2.Names e l.party
def OpenCalm : Prop := OnFirm fun _ _ _ s σ => ∀ x, OpenOk s σ x → x ∉ (sh σ).edges.map (·.1)
def PairCalm : Prop := OnFirm fun G k _ s σ => ∀ o ∈ origins s, ∀ j ∈ targets o, j ∉ G.corrupt → ∀ y ct a, Ctx σ o y → ct.length = 1568 →
  (sh σ).kems[(o.sent j).2]? = some (.inl a) → a ∉ (sh σ).edges.map (·.1.1) → let b := (sh σ).dec k (k.host o.party) ct
  (∀ c, ((c, encode (yOf o j y ct)), .inl a, encode (xOf o j y ct)) ∈ (sh σ).edges → b = .inl c ∧ Belongs s σ c o.party j) ∧
  ((¬ ∃ c, b = .inl c ∧ ((c, encode (yOf o j y ct)), .inl a, encode (xOf o j y ct)) ∈ (sh σ).edges) →
    (a, encode (xOf o j y ct)) ∉ (lg σ).opened ∧ (.inl a, encode (xOf o j y ct)) ∉ (b, encode (yOf o j y ct)) :: (sh σ).edges.map (·.2)) ∧
  ((∃ o' ∈ origins s, o'.party = j ∧ o'.parts = o.parts ∧ (o'.sent o.party).1 = ct) → b.isLeft)
def Inherited : Prop := OnFirm fun G _ _ s σ => ∀ l, stat l ∈ origins s → Inherits s l → ∀ j ∈ others l, j ∉ targets l →
  if j ∈ G.corrupt then ∃ b, pairOf (sh σ) l j = some (.inr b) else ∃ c, pairOf (sh σ) l j = some (.inl c) ∧ Belongs s σ c l.party j
def Named' : Prop := OnFirm fun _ _ g s σ => ∀ x, RecOk g s σ x → ∀ x' ∈ s.stored, x.2.1 = x'.2.1 →
  x.2.2.1.runNo = x'.2.2.1.runNo ∧ x.2.2.1.keyNo = x'.2.2.1.keyNo
def PadsCalm : Prop := OnFirm fun _ _ g s σ => ∀ l d, Snap σ l → Digests g s σ l d → Agreed σ l → l.attempts ≠ 0 → l.task.slots = 0 →
  σ.2.Pads (sh σ) l ∧ ∀ y ∈ σ.2.pads, (padKey y.1 = padKey l ↔ y.2 = d)
def SealsCalm : Prop := OnFirm fun _ _ _ _ σ => ∀ l, Snap σ l → SealOk σ l → l.task.attempts ≠ 0 → σ.2.Seals (sh σ) l

def moved (l : Link G) (z z' : GameState G) : Link G :=
  let at' := if z.2.runs.length < z'.2.runs.length then .inr z.2.runs.length else l.runBelow
  let turn := z.2.runs.length < z'.2.runs.length ∧ l.task.slots ≠ 0
  { l with task := if turn then l.task.afterCommit else l.task, n := if turn then 17 else l.n, runBelow := at', live := match at'.getRight?.bind ((z'.2.runs.map (·.log.head?.elim Step.other (·.1.step)))[·]?) with
      | some (Step.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live }
structure Stepped' (l : Link G) (d : Transcript G) (went : Prop) (z z' : GameState G) (y : Response G) : Prop where
  early : z.1.tags ⊆ z'.1.tags ∧ z.1.committed <+: z'.1.committed ∧ z'.1.runs.length = z.1.runs.length ∧
    ∀ e, l.runBelow ≠ .inl e → z'.1.runs[e]? = z.1.runs[e]?
  late : z.2.tags ⊆ z'.2.tags ∧ z.2.runs.length ≤ z'.2.runs.length ∧ ∀ e < z.2.runs.length, l.runBelow ≠ .inr e → z'.2.runs[e]? = z.2.runs[e]?
  waits : ∀ e, l.runBelow ≠ .inr e → z'.2.fast.waits.lookup e = z.2.fast.waits.lookup e
  run : ∀ e, l.runBelow = .inl e → ∀ a ∈ z.1.runs[e]?, ∃ a' ∈ z'.1.runs[e]?, a'.party = a.party ∧ a'.transcript = if went then d else a.transcript
  zero : (∀ y ∈ z.1.committed, y.2 = 0) → ∀ y ∈ z'.1.committed, y.2 = 0
  pass : (moved l z z').runBelow ≠ l.runBelow → went ∧ l.runBelow.isLeft ∧ l.n = passAt l.task ∧ ¬ Leaver l.task l.party
  recs : z'.2.stored = z.2.stored ∨ (moved l z z').runBelow.isRight ∧ ∀ x ∈ z'.2.stored.head?, Numbers z'.1 d x.2.1
  still : ∀ b e, y = .sent b → (moved l z z').runBelow = .inl e → went ∧ l.n < passAt l.task ∧ ∃ a ∈ z'.1.runs[e]?, WaitsEarly { l with last := b } a
  later : ∀ e, (moved l z z').runBelow = .inr e → ∃ a ∈ z'.2.runs[e]?, a.party = l.party ∧ a.transcript = d.afterCommit ∧ Tidy a.own.2 ∧
    ((∃ p, a.result = some (some p)) → l.attempts = 0 ∧ l.task.receivers = ∅ ∧ (y matches .sent _ → l.n = 19 ∧ l.task.attempts ≠ 0 ∧ l.task.slots = 0)) ∧
    ∀ b, y = .sent b → (¬ ∃ p, a.result = some (some p)) →
      if l.fast then Waiting z'.2 e ∧ a.result = none else WaitsLate z'.1 { moved l z z' with last := b } a
  tags : ∀ b, y = .sent b → ∀ taken, ∀ f ∈ ({ moved l z z' with taken := taken } : Link G).fields.find? Field.Tags,
    l.party ∈ f.senders (moved l z z').task →
    if d.past.length < passAt d.task then (l.party, d, b.entry) ∈ z'.1.tags else (l.party, d.afterCommit, b.entry) ∈ z'.2.tags
def StepsEarly : Prop := ∀ (G : Setup) (g : Fix') (l l' : Link G) (e : ℕ) (a : PrepRun G) r p d v z y z', G.Ok → l.task.Ok →
  l.party ∈ l.task.parties ∪ l.task.receivers → z.1.runs[e]? = some a → WaitsEarly l a → l'.task = l.task → l'.party = l.party → l'.n = l.n + 1 →
  l'.attempts = 0 → l'.start = 0 → l'.runBelow = .inl e → l'.live = 0 ∧ l'.fast = false → (∀ y ∈ z.1.committed, y.2 = 0) →
  Moves g (.reply e r p d v) z y z' →
  Stepped' l' ⟨l.task, r :: a.transcript.past⟩ (∃ q, a.heard r p = some (.inr q)) z z' y
def StepsLate : Prop := ∀ (G : Setup) (g : Fix') (l l' : Link G) (e : ℕ) (a : OnlineRun G) r p z y z', z.2.runs[e]? = some a →
  a.party = l.party → a.transcript.task = l.task → a.transcript.past.length = (if l.attempts = 0 then l.n else l.n + 1) → passAt l.task ≤ l.n ∧ l.task.slots = 0 → l.start ≤ l.n →
  Tidy a.own.2 → (¬ ∃ p, a.result = some (some p)) → WaitsLate z.1 l a → l'.task = l.task → l'.party = l.party → l'.n = l.n + 1 →
  l'.attempts = l.attempts → l'.start = l.start → l'.runBelow = .inr e → l'.live = l.live ∧ l'.fast = false ∧ l.fast = false →
  Moves g (.next e r p) z y z' → Stepped' l' ⟨l.task, r :: a.transcript.past⟩ True z z' y
def StepsShort : Prop := ∀ (G : Setup) (g : Fix') (l' : Link G) (e : ℕ) (a : OnlineRun G) r v z y z', z.2.runs[e]? = some a →
  a.party = l'.party → a.transcript.task = l'.task → l'.task.slots = 0 → l'.attempts ≠ 0 → l'.fast → Tidy a.own.2 → a.result = none →
  Waiting z.2 e → l'.runBelow = .inr e → Moves g (.fastNext e r v) z y z' → Stepped' l' ⟨l'.task, r :: a.transcript.past⟩ True z z' y
def StartsShort : Prop := ∀ (G : Setup) (g : Fix') (e : ℕ) (a : OnlineRun G) ts msg v z y z', z.2.runs[e]? = some a →
  Moves g (.fastSign e ts msg v) z y z' →
  z'.1 = z.1 ∧ z'.2.stored = z.2.stored ∧ z.2.tags ⊆ z'.2.tags ∧ (∀ e' < z.2.runs.length, e' ≠ e → z'.2.runs[e']? = z.2.runs[e']?) ∧
  (∃ a' ∈ z'.2.runs[e]?, a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.own = a.own ∧ a'.wait = a.wait ∧ a'.log = a.log ∧
    ((∃ p, a'.result = some (some p)) → ∃ p, a.result = some (some p))) ∧
  (∀ e' < z.2.runs.length, z'.2.fast.waits.lookup e' = z.2.fast.waits.lookup e') ∧
  ∀ b, y = .sent b → ((∃ p, a.result = some (some p)) ∧ a.party ∈ a.transcript.task.signers) ∧ ∃ a' ∈ z'.2.runs[z.2.runs.length]?, a'.party = a.party ∧
    a'.transcript = ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩ ∧ a'.own = a.own ∧ a'.result = none ∧
    Waiting z'.2 z.2.runs.length
def StartsWave : Prop := ∀ (G : Setup) (g : Fix') (l' : Link G) (e : ℕ) (a : OnlineRun G) ts msg z y z', G.Ok → l'.task.Ok ∧ l'.task.slots = 0 →
  l'.party ∈ l'.task.parties ∪ l'.task.receivers → z.2.runs[e]? = some a → a.party = l'.party → a.transcript.task = l'.task → Tidy a.own.2 →
  ((∃ p, a.result = some (some p)) → l'.task.receivers = ∅ ∧ a.transcript.past.length = l'.n ∧ passAt l'.task ≤ l'.n) → l'.start = l'.n → l'.attempts = ts.length →
  l'.runBelow = .inr z.2.runs.length → l'.live = 0 ∧ l'.fast = false → Moves g (.move (.online (.sign e ts msg))) z y z' →
  z'.1 = z.1 ∧ (z'.2.stored = z.2.stored ∧ z'.2.fast = z.2.fast) ∧ z.2.tags ⊆ z'.2.tags ∧ (∀ e' < z.2.runs.length, e' ≠ e → z'.2.runs[e']? = z.2.runs[e']?) ∧
  (∃ a' ∈ z'.2.runs[e]?, a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.own = a.own ∧ a'.wait = a.wait ∧ a'.log = a.log ∧
    ((∃ p, a'.result = some (some p)) → ∃ p, a.result = some (some p))) ∧
  ∀ b, y = .sent b → ts ≠ [] ∧ (∃ p, a.result = some (some p)) ∧ let d : Transcript G := ⟨l'.task, { request := (ts, msg) } :: a.transcript.past⟩
    (l'.party, d, b.entry) ∈ z'.2.tags ∧ ∃ a' ∈ z'.2.runs[z.2.runs.length]?, a'.party = l'.party ∧ a'.transcript = d ∧ Tidy a'.own.2 ∧
      a'.result = none ∧ WaitsLate z'.1 { l' with last := b } a'

variable {s σ} {l L : Link G} {z z' : GameState G}
theorem moved_stay (h : ¬ (z.2.runs.length < z'.2.runs.length ∧ l.task.slots ≠ 0)) : (moved l z z').task = l.task ∧ (moved l z z').n = l.n :=
  ⟨if_neg h, if_neg h⟩
theorem moved_plain (h : l.task.slots = 0) : (moved l z z').task = l.task ∧ (moved l z z').n = l.n := moved_stay fun u => u.2 h
theorem moved_turn (h : z.2.runs.length < z'.2.runs.length) (hk : l.task.slots ≠ 0) : (moved l z z').task = l.task.afterCommit ∧ (moved l z z').n = 17 :=
  ⟨if_pos ⟨h, hk⟩, if_pos ⟨h, hk⟩⟩
theorem moved_new : (moved l z z').task.receivers = l.task.receivers := by
  by_cases h : z.2.runs.length < z'.2.runs.length ∧ l.task.slots ≠ 0
  exacts [by rw [(moved_turn h.1 h.2).1, Task.after_new], by rw [(moved_stay h).1]]
theorem after_length {d : Transcript G} (hk : d.task.slots ≠ 0) (h : d.past.length = 18) : d.afterCommit.past.length = 17 := by
  simp [Transcript.afterCommit, hk, h]
theorem orig_reads (r : Reads s σ l.parts l.task) : orig l = l.task := by
  obtain ⟨-, v, kind, K, y, seats, name, more, ρ, e, -, m⟩ := r
  unfold orig; rw [e]
  rcases ht : l.task with _ | ⟨S, key, K', a, b, U⟩ | _
  · rfl
  · rw [ht] at m; obtain ⟨-, rfl, -, ⟨rfl, -⟩, h, ⟨T, -, ⟨-, -, rfl⟩ | ⟨a', b', -, rfl, rfl, rfl⟩⟩, -⟩ := m
    exacts [by split <;> simp_all, rfl]
  · rfl
theorem orig_after (r : Reads s σ l.parts l.task) (hk : l.task.slots ≠ 0) (e' : L.parts = l.parts) (t : L.task = l.task.afterCommit) : orig L = l.task := by
  obtain ⟨-, v, kind, K, y, seats, name, more, ρ, e, -, m⟩ := r
  obtain ⟨S, key, K', a, b, U, ht⟩ := Task.packed hk
  unfold orig; rw [e', e, t, ht]; rw [ht] at m
  obtain ⟨-, rfl, -, ⟨rfl, -⟩, h, ⟨T, -, ⟨u, -⟩ | ⟨a', b', -, u, v, rfl⟩⟩, -⟩ := m
  · cases u
  · exact congrArg _ (congrArg₂ (Size.mk K' · · U) u.symm v.symm)
theorem back_eq (h : orig l = l.task) : back l = l := by unfold back; rw [h]
theorem back_congr (h : stat L = stat l) : stat (back L) = stat (back l) := by
  have e : orig L = orig l := by
    unfold orig; rw [show L.task = l.task from congrArg (·.task) h, show L.parts = l.parts from congrArg (·.parts) h]
  unfold back; rw [e]; exact congrArg (fun x : Link G => ({ x with task := orig l } : Link G)) h
theorem mem_origins (m : l ∈ s.links) (h : orig l = l.task) : stat l ∈ origins s := List.mem_map.2 ⟨l, m, by rw [back_eq h]⟩
theorem Turn.left {t : Task G} (h : Turn t l) {e} (u : l.runBelow = .inl e) : l.task = t := h.resolve_right fun v => by simp [u] at v
theorem Turn.here {t : Task G} (h : Turn t l) (ok : t.Ok) (m : l.party ∈ (t.parties ∪ t.receivers) \ G.corrupt) :
    l.task.Ok ∧ l.party ∈ (l.task.parties ∪ l.task.receivers) \ G.corrupt := by
  rcases h with e | ⟨-, e, o, u, -⟩
  exacts [e ▸ ⟨ok, m⟩, ⟨o, mem_sdiff.2 ⟨mem_union_left _ (by rw [e, Task.after_old]; exact u), (mem_sdiff.1 m).2⟩⟩]
theorem Turn.others (h : Turn L.task l) (e : L.party = l.party) : Linking.others l ⊆ Linking.others L := fun j m => by
  rcases h with e' | ⟨hk, e', -⟩
  · unfold Linking.others at *; rwa [e, ← e']
  · simp only [Linking.others, Task.partyList, Task.receiverList, e', Task.after_old, Task.after_new, Task.new_packed hk, sort_empty, List.append_nil,
      (sort_nodup ..).mem_erase_iff, mem_sort, e] at m ⊢
    exact ⟨m.1, L.task.holders_subset m.2⟩
variable {k g} (F : Firm k g s σ)
include F
theorem Snap.here (u : Snap σ l) : l.task.Ok ∧ l.party ∈ (l.task.parties ∪ l.task.receivers) \ G.corrupt := by
  obtain ⟨y, my, -, e, -, -, -, -, h⟩ := u
  obtain ⟨-, -, ⟨r, -, d⟩, -⟩ := F.firsts.1 y my
  have M := (F.made _ d.origin).1
  exact h.here M.ok ((congrArg (·.party) e : y.2.2.party = l.party) ▸ M.seat)
theorem Rides.here (m : l ∈ s.links) (R : Rides g s σ l) : l.task.Ok ∧ l.party ∈ (l.task.parties ∪ l.task.receivers) \ G.corrupt := by
  replace R := R.2
  rcases e : l.runBelow with e' | e' <;> rw [e] at R
  · have M := (F.made _ (mem_origins m R.2.1.2)).1; exact ⟨M.ok, M.seat⟩
  · obtain ⟨a, -, -, u, -⟩ := R; exact u.here F
end MoulinHelped.Linking.Keep
