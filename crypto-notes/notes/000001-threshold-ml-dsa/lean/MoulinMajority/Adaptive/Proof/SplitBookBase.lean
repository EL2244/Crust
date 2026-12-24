import MoulinMajority.Adaptive.Proof.SplitBookOnly
/-! # The invariant after the commit point, and how it grows -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {l l' : Ledger G} {F F' : Finset (Party G)} {s s' : State G} {I : SessionId G} {a a' b : OnlineRun G}

abbrev Batch (d : Transcript G) : Prop := d.task matches .batch ..
/-- The ledger, the fallen parties, the tags and the stored shares grow. -/
structure Up (l : Ledger G) (F : Finset (Party G)) (s : State G) (l' : Ledger G) (F' : Finset (Party G)) (s' : State G) : Prop where
  cm : l.cm <+: l'.cm
  same : ∀ I ∈ l.cm, l'.E I = l.E I ∧ l'.L I = l.L I
  fallen : F ⊆ F'
  tags : s.tags ⊆ s'.tags
  stored : s.stored ⊆ s'.stored
/-- The run lies in session I and holds the outputs of the ledger. -/
structure Seat (l : Ledger G) (s : State G) (a : OnlineRun G) (I : SessionId G) : Prop where
  sid : a.transcript.sid = some I
  no : l.cm[a.own.1]? = some I
  mem : a.party ∈ I.1.parties ∪ I.1.receivers
  one : 1 ≤ l.L I
  make : ∀ ρ, I.1 = .keygen ρ → a.own.2 .key = l.E I a.party .key ∧ a.own.2 .tieMask = l.E I a.party .tieMask
  hand : ∀ S key ρ, I.1 = .reshare S key ρ → (a.party ∈ S → a.own.2 .checkCoin = l.E I a.party .checkCoin ∧
    a.own.2 .blind = l.E I a.party .blind ∧ (a.party, key, a.own.2 .key) ∈ s.stored) ∧ (a.party ∉ S → a.own.2 .keyMask = l.E I a.party .keyMask)
/-- The coin has opened on true values. -/
def Coined (l : Ledger G) (F : Finset (Party G)) (s : State G) (I : SessionId G) (S : Finset (Party G)) (d : Transcript G) (c : ℕ → Vals) : Prop :=
  fit G.point S I.1.f (d.reply 5).list = some c ∧ ∀ h ∈ S \ F, s.Tagged h (d.upto 4) ∧ l.E I h .checkCoin = curve I.1.f c (G.point h)
/-- The last message f and the waiting steps k of the run. -/
def Waits (l : Ledger G) (F : Finset (Party G)) (s : State G) (I : SessionId G) (a : OnlineRun G) (f : Outgoing G OutputShares)
    (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) : Prop :=
  let d := a.transcript; let t := I.1; let n := d.past.length; let L := l.L I; let no := a.own.1
  (∀ ρ, t = .keygen ρ → (n = L ∧ ∀ r v, ∃ f' k', k r v = .send f' k' ∧ f'.echo = t.parties ∧
      ∀ r' v', Only (Keyed t no (l.of no) r.sum) (· = none) (k' r' v')) ∨
    (L + 1 ≤ n ∧ (∀ r v, Only (Keyed t no (l.of no) (d.reply (L + 1)).sum) (· = none) (k r v)) ∧ (n = L + 1 → f.echo = t.parties) ∧
      (L + 2 ≤ n → ∀ h ∈ t.parties \ F, s.Tagged h (d.upto (L + 1))))) ∧
  ∀ S key ρ, t = .reshare S key ρ → (n = 3 ∧ k = fun r _ => noPool (handCoin t a.party key ρ no r.sum)) ∨
    (n = 4 ∧ f = coinSent t a.party ∧ k = coinNext t a.party key ρ no (d.reply 4).sum) ∨
    (n = 5 ∧ ∃ c, Coined l F s I S d c ∧ f = rowsSent t a.party (ResharingField.wide (c 0)) ∧
      k = rowsNext t a.party key ρ no (d.reply 4).sum (ResharingField.wide (c 0))) ∨
    (6 ≤ n ∧ ∃ key', k = fun _ _ => noPool (ask (.report key')))
/-- The entries of a tag in a resharing are the true values. -/
def Says (l : Ledger G) (s : State G) (τ : Tag G) : Prop := ∃ I ∈ l.cm, τ.2.1.sid = some I ∧ ∀ S key ρ, I.1 = .reshare S key ρ →
  (τ.2.1.past.length = 4 → τ.2.2 = fun _ => l.E I τ.1 .checkCoin) ∧
  (τ.2.1.past.length = 5 → ∃ c x, fit G.point S I.1.f (τ.2.1.reply 5).list = some c ∧
    τ.2.2 = (fun _ => ResharingField.fitSum (2944, 1280) (ResharingField.wide (c 0)) x) ∧
    (τ.1 ∈ S → ∃ v, (τ.1, key, v) ∈ s.stored ∧ x = cat (2944, 1280) v (l.E I τ.1 .blind)) ∧ (τ.1 ∉ S → x = l.E I τ.1 .keyMask))
def Fine (l : Ledger G) (F : Finset (Party G)) (s : State G) (a : OnlineRun G) : Prop :=
  (Batch a.transcript ∧ ∀ k ∈ a.wait, ∀ r v, Only (fun _ _ => False) (fun _ => True) (k r v)) ∨
  ¬ Batch a.transcript ∧ ∃ I, Seat l s a I ∧ (∀ p, a.result ≠ some (some p)) ∧ ∀ k ∈ a.wait, ∃ f, a.log.head? = some (f, f.body a.own.2) ∧
    (a.party ∈ f.echo → (a.party, a.transcript, (f.body a.own.2).entry) ∈ s.tags) ∧ Waits l F s I a f k
def Sessions (l : Ledger G) (F : Finset (Party G)) (s : State G) : Prop := l.cm.Nodup ∧ ∀ (n : ℕ) I, l.cm[n]? = some I → I.1.Ok ∧
  ∀ S key ρ, I.1 = .reshare S key ρ → key.runNo < n ∧ ∀ j ∈ S \ F, ∃ v, (j, key, v) ∈ s.stored
def After (a b : OnlineRun G) : Prop := b.party = a.party ∧ a.transcript.Pre b.transcript
def Parted (s : State G) : Prop := ∀ (c c' : ℕ) a b, s.runs[c]? = some a → s.runs[c']? = some b → ¬ Batch a.transcript → ¬ Batch b.transcript →
  a.party = b.party → a.transcript.sid = b.transcript.sid → c = c'
/-- The runs, tags and stored shares after the commit point are those that the ledger gives. -/
structure Kept (l : Ledger G) (F : Finset (Party G)) (s : State G) : Prop where
  sessions : Sessions l F s
  stored : ∀ x ∈ s.stored, Made l F s x ∨ Moved l F s x
  runs : ∀ a ∈ s.runs, Fine l F s a
  apart : Parted s
  tags : ∀ τ ∈ s.tags, ¬ Batch τ.2.1 → Says l s τ ∧ ∃ a ∈ s.runs, a.party = τ.1 ∧ τ.2.1.Pre a.transcript

theorem sid_facts {d : Transcript G} (h : d.sid = some I) : I.1 = d.task ∧ 1 ≤ d.past.length := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨rfl, List.length_pos_iff.2 fun e => by simp [e] at hr⟩
theorem Up.refl (tags : s.tags ⊆ s'.tags) (stored : s.stored ⊆ s'.stored) : Up l F s l F s' :=
  ⟨List.prefix_refl _, fun _ _ => ⟨rfl, rfl⟩, Subset.rfl, tags, stored⟩
section
variable (U : Up l F s l' F' s')
include U
theorem Up.get {n : ℕ} (h : l.cm[n]? = some I) : l'.cm[n]? = some I ∧ l'.E I = l.E I ∧ l'.L I = l.L I ∧ l'.of n = l.of n := by
  obtain ⟨m, e⟩ := U.cm
  have lt := (List.getElem?_eq_some_iff.1 h).1
  have x := U.same I (List.mem_of_getElem? h)
  exact ⟨by rw [← e, List.getElem?_append_left lt, h], x.1, x.2, by rw [Ledger.of, ← e, List.take_append_of_le_length lt.le]; rfl⟩
theorem Up.out {S : Finset (Party G)} {h} (m : h ∈ S \ F') : h ∈ S \ F := mem_sdiff.2 ⟨(mem_sdiff.1 m).1, fun x => (mem_sdiff.1 m).2 (U.fallen x)⟩
theorem Up.tagged {h d} (t : s.Tagged h d) : s'.Tagged h d := t.imp fun _ x => ⟨U.tags x.1, x.2⟩
theorem Up.made {x} (h : Made l F s x) : Made l' F' s' x := by
  obtain ⟨I, ρ, d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := U.get h1
  exact ⟨I, ρ, d, e1, h2, e4 ▸ h3, h4, h5, h6, e3 ▸ h7, fun h m => U.tagged (h8 h (U.out m)), e2 ▸ e3 ▸ h9⟩
theorem Up.moved {x} (h : Moved l F s x) : Moved l' F' s' x := by
  obtain ⟨I, S, key, ρ, d, h1, h2, h3, h4, h5, h6, h7, h8, c, u, y, h9, h10, h11⟩ := h
  obtain ⟨e1, e2, -⟩ := U.get h1
  refine ⟨I, S, key, ρ, d, e1, h2, h3, h4, h5, h6, fun h m => U.tagged (h7 h (U.out m)), e2 ▸ h8, c, u, y, fun i m => ?_,
    fun i m => e2 ▸ h10 i (U.out m), h11⟩
  obtain ⟨p, v, hv, q⟩ := h9 i (U.out m)
  exact e2 ▸ ⟨p, v, U.stored hv, q⟩
theorem Up.says {τ} (h : Says l s τ) : Says l' s' τ := by
  obtain ⟨I, m, sid, h⟩ := h
  refine ⟨I, U.cm.subset m, sid, fun S key ρ ht => ?_⟩
  rw [(U.same I m).1]
  refine ⟨(h S key ρ ht).1, fun n => ?_⟩
  obtain ⟨c, x, h1, h2, h3, h4⟩ := (h S key ρ ht).2 n
  exact ⟨c, x, h1, h2, fun y => (h3 y).imp fun _ z => ⟨U.stored z.1, z.2⟩, h4⟩
theorem Up.seat (h : Seat l s a I) : Seat l' s' a I := by
  obtain ⟨e1, e2, e3, -⟩ := U.get h.no
  refine ⟨h.sid, e1, h.mem, e3 ▸ h.one, e2 ▸ h.make, fun S key ρ ht => ?_⟩
  rw [e2]
  exact ⟨fun y => let z := (h.hand S key ρ ht).1 y; ⟨z.1, z.2.1, U.stored z.2.2⟩, (h.hand S key ρ ht).2⟩
theorem Up.waits (no : l.cm[a.own.1]? = some I) {f k} (h : Waits l F s I a f k) : Waits l' F' s' I a f k := by
  obtain ⟨-, e2, e3, e4⟩ := U.get no
  unfold Waits at h ⊢
  dsimp only at h ⊢
  rw [e3, e4]
  refine ⟨fun ρ ht => (h.1 ρ ht).imp_right fun x => ⟨x.1, x.2.1, x.2.2.1, fun n h m => U.tagged (x.2.2.2 n h (U.out m))⟩,
    fun S key ρ ht => (h.2 S key ρ ht).imp_right (Or.imp_right (Or.imp_left fun x => ⟨x.1, x.2.imp fun c y => ⟨⟨y.1.1, fun h m => ?_⟩, y.2⟩⟩))⟩
  exact e2 ▸ ⟨U.tagged (y.1.2 h (U.out m)).1, (y.1.2 h (U.out m)).2⟩
theorem Up.fine (h : Fine l F s a) : Fine l' F' s' a := h.imp_right fun ⟨nb, I, st, res, w⟩ =>
  ⟨nb, I, U.seat st, res, fun k hk => let ⟨f, h1, h2, h3⟩ := w k hk; ⟨f, h1, fun e => U.tags (h2 e), U.waits st.no h3⟩⟩
theorem Up.sessions (e : l'.cm = l.cm) (h : Sessions l F s) : Sessions l' F' s' := by
  unfold Sessions; rw [e]
  exact ⟨h.1, fun n I hn => ⟨(h.2 n I hn).1, fun S key ρ ht => ⟨((h.2 n I hn).2 S key ρ ht).1, fun j m =>
    (((h.2 n I hn).2 S key ρ ht).2 j (U.out m)).imp fun _ x => U.stored x⟩⟩⟩
end

theorem After.refl (a : OnlineRun G) : After a a := letI := Bad.of (G := G) ∅; ⟨rfl, .refl _⟩
theorem Fine.sid (h : Fine l F s a) (nb : ¬ Batch a.transcript) : ∃ I, Seat l s a I := by
  rcases h with h | ⟨-, I, st, -⟩
  exacts [absurd h.1 nb, ⟨I, st⟩]
theorem Kept.parted (K : Kept l F s) (back : ∀ (c : ℕ) b, s'.runs[c]? = some b → ¬ Batch b.transcript → ∃ a, s.runs[c]? = some a ∧ After a b) :
    Parted s' := by
  let _ := Bad.of (G := G) ∅
  have sid {c : ℕ} {a b : OnlineRun G} (h : s.runs[c]? = some a) (o : After a b) (nb : ¬ Batch b.transcript) :
      ¬ Batch a.transcript ∧ a.transcript.sid = b.transcript.sid := by
    have na : ¬ Batch a.transcript := by unfold Batch; rw [o.2.t]; exact nb
    obtain ⟨I, st⟩ := (K.runs a (List.mem_of_getElem? h)).sid na
    exact ⟨na, o.2.rid (sid_facts st.sid).2⟩
  intro c c' b b' hb hb' nb nb' e e'
  obtain ⟨a, ha, o⟩ := back c b hb nb
  obtain ⟨a', ha', o'⟩ := back c' b' hb' nb'
  exact K.apart c c' a a' ha ha' (sid ha o nb).1 (sid ha' o' nb').1 (o.1.symm.trans (e.trans o'.1))
    ((sid ha o nb).2.trans (e'.trans (sid ha' o' nb').2.symm))
theorem Kept.grow (K : Kept l F s) (U : Up l F s l' F' s') (sessions : Sessions l' F' s')
    (stored : ∀ x ∈ s'.stored, x ∈ s.stored ∨ Made l' F' s' x ∨ Moved l' F' s' x) (runs : ∀ a ∈ s'.runs, a ∈ s.runs ∨ Fine l' F' s' a)
    (apart : Parted s') (old : ∀ a ∈ s.runs, ∃ b ∈ s'.runs, After a b)
    (tags : ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ (¬ Batch τ.2.1 → Says l' s' τ ∧ ∃ a ∈ s'.runs, a.party = τ.1 ∧ τ.2.1.Pre a.transcript)) : Kept l' F' s' := by
  let _ := Bad.of (G := G) ∅
  refine ⟨sessions, fun x hx => (stored x hx).elim (fun h => (K.stored x h).imp U.made U.moved) id,
    fun a ha => (runs a ha).elim (fun h => U.fine (K.runs a h)) id, apart, fun τ hτ nb => (tags τ hτ).elim (fun h => ?_) (· nb)⟩
  obtain ⟨sy, a, ha, e, p⟩ := K.tags τ h nb
  obtain ⟨b, hb, o⟩ := old a ha
  exact ⟨U.says sy, b, hb, o.1.trans e, p.trans o.2⟩
/-- One run changes. -/
theorem Kept.set (K : Kept l F s) {c : ℕ} (ha : s.runs[c]? = some a) (e : s'.runs = s.runs.set c a') (o : After a a')
    (tags : s.tags ⊆ s'.tags) (st : s.stored ⊆ s'.stored) (stored : ∀ x ∈ s'.stored, x ∈ s.stored ∨ Made l F s' x ∨ Moved l F s' x)
    (fine : Fine l F s' a') (new : ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ τ.1 = a'.party ∧ τ.2.1 = a'.transcript ∧ (¬ Batch τ.2.1 → Says l s' τ)) :
    Kept l F s' := by
  let _ := Bad.of (G := G) ∅
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have mem : a' ∈ s'.runs := e ▸ List.mem_of_getElem? (List.getElem?_set_self lt)
  have U : Up l F s l F s' := .refl tags st
  refine K.grow U (U.sessions rfl K.sessions) stored (fun b hb => (List.mem_or_eq_of_mem_set (e ▸ hb)).imp id fun (x : b = a') => x ▸ fine)
    (K.parted fun n b hb _ => ?_) (fun b hb => ?_) fun τ hτ => (new τ hτ).imp id fun ⟨x, y, z⟩ nb => ⟨z nb, a', mem, x.symm, y ▸ .refl _⟩
  · rw [e, List.getElem?_set] at hb
    split_ifs at hb with h
    · cases hb; exact ⟨a, h ▸ ha, o⟩
    · exact ⟨b, hb, .refl b⟩
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
    by_cases h : c = n
    · subst h; cases ha.symm.trans hn; exact ⟨a', mem, o⟩
    · exact ⟨b, List.mem_of_getElem? (by rw [e, List.getElem?_set_ne h]; exact hn), .refl b⟩
/-- A run is added. -/
theorem Kept.add (K : Kept l F s) (fine : Fine l F s a) (new : ¬ Batch a.transcript → ∀ b ∈ s.runs, b.party = a.party → b.transcript.sid ≠ a.transcript.sid) :
    Kept l F (s.add a) := by
  have U : Up l F s l F (s.add a) := .refl (fun _ => id) fun _ => id
  have get {c : ℕ} {b} (h : (s.add a).runs[c]? = some b) : s.runs[c]? = some b ∨ c = s.runs.length ∧ b = a := by
    change (s.runs ++ [a])[c]? = _ at h
    rcases lt_or_ge c s.runs.length with x | x
    · rw [List.getElem?_append_left x] at h; exact .inl h
    · rw [List.getElem?_append_right x] at h
      obtain ⟨y, e⟩ := List.getElem?_eq_some_iff.1 h
      simp only [List.length_singleton] at y
      exact .inr ⟨by omega, by simpa using e.symm⟩
  refine K.grow U (U.sessions rfl K.sessions) (fun _ => .inl) (fun b hb => (List.mem_append.1 hb).imp id fun (x : b ∈ [a]) => by
    rw [List.mem_singleton.1 x]; exact U.fine fine) (fun c c' b b' hb hb' nb nb' e e' => ?_) (fun b hb => ⟨b, List.mem_append_left _ hb, .refl b⟩) fun _ => .inl
  rcases get hb with h | ⟨rfl, rfl⟩ <;> rcases get hb' with h' | ⟨rfl, rfl⟩
  · exact K.apart c c' b b' h h' nb nb' e e'
  · exact absurd e' (new nb' b (List.mem_of_getElem? h) e)
  · exact absurd e'.symm (new nb b' (List.mem_of_getElem? h') e.symm)
  · rfl
end MoulinMajority.Adaptive.Apart
