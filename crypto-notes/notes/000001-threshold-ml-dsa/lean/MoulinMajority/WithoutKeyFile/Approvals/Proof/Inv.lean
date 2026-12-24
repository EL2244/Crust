import MoulinMajority.WithoutKeyFile.Approvals.Proof.Numbered
import MoulinMajority.WithoutKeyFile.Approvals.Statement
import MoulinMajority.WithoutKeyFile.Proof.Approvals.GateReply
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Exact
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte
open MoulinMajority.WithoutKeyFile.Approvals.Wire (runAt)
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d d' : Hosts G} {z z' : St G} {f f' : ℕ → ℕ}

variable (h) in
/-- y is the hash of the identifier x and of the replies cs, the newest first, and the layer has noted each input. -/
inductive Trail (seen : List Bytes) (x : Bytes) : List Bytes → Bytes → Prop
  | base (p) : encode (label "rid" :: p) ∈ seen → x = hashOf h "rid" p → Trail seen x [] x
  | view {cs y} (c) : Trail seen x cs y → encode [label "view", y, c] ∈ seen → Trail seen x (c :: cs) (hashOf h "view" [y, c])
theorem Trail.mono {l l' x cs y} (u : Trail h l x cs y) (s : l ⊆ l') : Trail h l' x cs y := by
  induction u with
  | base p m e => exact .base p (s m) e
  | view c _ m ih => exact .view c ih (s m)
theorem Trail.length {l x cs y} (u : Trail h l x cs y) : y.length = 64 := by
  cases u with
  | base p _ e => rw [e]; exact hashOf_length ..
  | view => exact hashOf_length ..
theorem Trail.same {l x cs y y'} (u : Trail h l x cs y) (u' : Trail h l x cs y') : y = y' := by
  induction u generalizing y' with
  | base => cases u'; rfl
  | view c _ _ ih => cases u' with | view _ v _ => rw [ih v]
theorem encode_one {a a' : Bytes} (e : encode [a] = encode [a']) : a = a' := by
  have mono {n n' : ℕ} (u : n ≤ n') : lenBytes n ≤ lenBytes n' := by
    unfold lenBytes
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.log_mono_right (by omega)))
  have l := congrArg List.length e
  simp only [encode_cons, encode_nil, List.length_append, List.length_cons, List.length_reverse, le_length, List.length_nil] at l
  have n : a.length = a'.length := by
    rcases Nat.lt_trichotomy a.length a'.length with c | c | c
    exacts [by have := mono c.le; omega, c, by have := mono c.le; omega]
  simp only [encode_cons, encode_nil, n, List.append_nil] at e
  exact List.append_cancel_left e
theorem Trail.inj {l x x' cs cs' y} (n : ¬ Clash h l) (u : Trail h l x cs y) (u' : Trail h l x' cs' y) : x = x' ∧ cs = cs' := by
  have apart : label "rid" ≠ label "view" := by decide
  generalize e : y = y' at u'
  induction u generalizing y' cs' with
  | base p m v => cases u' with
    | base => exact ⟨e, rfl⟩
    | view c _ m' => exact (apart (encode_head label_short label_short (same_input n m m' (v.symm.trans e))).1).elim
  | view c v m ih => cases u' with
    | base p m' v' => exact (apart (encode_head label_short label_short (same_input n m m' (e.trans v'))).1.symm).elim
    | view c' v' m' =>
      obtain ⟨a, b⟩ := encode_head (by rw [v.length]; norm_num) (by rw [v'.length]; norm_num)
        (encode_head label_short label_short (same_input n m m' e)).2
      obtain ⟨a₁, a₂⟩ := ih _ a v'
      exact ⟨a₁, by rw [a₂, encode_one b]⟩
variable (h d) in
/-- y is the hash of the first n replies of the transcript. -/
def Rode (D : Transcript G) (n : ℕ) (y : Bytes) : Prop := 0 < n ∧ n ≤ D.past.length ∧ ∃ cs : List Bytes,
  (D.past.drop (D.past.length - n)).map (·.aux) = cs.map (·.map (·.val)) ∧ Trail h d.seen (List.ofFn (sid D)) cs y
theorem later_reply {D D' : Transcript G} (u : D.past <:+ D'.past) {n} (a : 0 < n) (b : n ≤ D.past.length) : D'.reply n = D.reply n := by
  obtain ⟨x, e⟩ := u
  simp only [Transcript.reply, ← e, List.reverse_append, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega)]
theorem Rode.mono {D D' : Transcript G} {n y} (u : Rode h d D n y) (s : d.seen ⊆ d'.seen) (v : D.past <:+ D'.past) : Rode h d' D' n y := by
  obtain ⟨a, b, cs, e, t⟩ := u
  refine ⟨a, b.trans v.length_le, cs, ?_, by rw [sid, later_reply v one_pos (by omega)]; exact t.mono s⟩
  obtain ⟨x, w⟩ := v
  rw [← e, ← w, List.length_append, show x.length + D.past.length - n = x.length + (D.past.length - n) by omega, List.drop_append]
  simp
variable (d) in
def Pays (j : Party G) (g : Grant G) : Task G → Prop
  | .keygen ρ => (ρ, g.new) ∈ d.committees
  | .reshare S key ρ => (g.joins ↔ j ∉ S) ∧ (ρ, g.new) ∈ d.committees ∧ (key.committee, g.r.committee) ∈ d.committees ∧ g.r.rho = key.rho ∧ g.r.t = key.t
  | _ => False
theorem Pays.mono {j g t} (u : Pays d j g t) (s : Grows d d') : Pays d' j g t := by
  cases t with
  | keygen => exact s.rosters u
  | batch => exact u
  | reshare => exact ⟨u.1, s.rosters u.2.1, s.rosters u.2.2.1, u.2.2.2⟩
variable (h f d z) in
/-- The trace and link number c of a key generation or resharing. -/
structure Line (c : ℕ) (τ : Trace G) (l : Link G) : Prop where
  paid : ∃ g, d.spent.reverse[f c]? = some (τ.party, g) ∧ g.r.name = τ.parts.getD 5 [] ∧ Pays d τ.party g l.task
  rides : l.isOpen → l.n ≠ 0 → τ.digest = l.digest ∧ ∃ D, runAt z.2 l.runBelow = some (l.party, D) ∧ Rode h d D l.n l.digest
variable (d z) in
def Made (D : Transcript G) (e : Party G × Report) : Prop := match D.task with
  | .keygen ρ => (ρ, e.2.committee) ∈ d.committees ∧ e.2.origin = [] ∧ e.2.rho = rhoIn D.task (D.reply 25).list ∧
      e.2.t = Moulin.Proof.reduced fun c => (coeffs D.task (D.reply 27).list (c % (G.f ρ + 1)) (c / (G.f ρ + 1))).1
  | .reshare _ old ρ => e.1 ∈ G.members ρ ∧ (ρ, e.2.committee) ∈ d.committees ∧ (∃ x ∈ z.1.stored, x.2.1 = e.2.origin ∧ x.2.2.1 = old) ∧
      e.2.rho = old.rho ∧ e.2.t = old.t
  | _ => False
/-- The transcript up to the reply at which the run stores. -/
def upTo (D : Transcript G) : Transcript G := ⟨D.task, D.past.drop (D.past.length - storesAt D.task)⟩
theorem later_upTo {D D' : Transcript G} (e : D'.task = D.task) (v : D.past <:+ D'.past) (n : storesAt D.task ≤ D.past.length) : upTo D' = upTo D := by
  obtain ⟨x, w⟩ := v
  rw [upTo, upTo, e, ← w, List.length_append, show x.length + D.past.length - storesAt D.task = x.length + (D.past.length - storesAt D.task) by omega,
    List.drop_append]
  simp
variable (z) in
/-- Party j stored the share with the public part key at the end of the transcript D. -/
structure Echoed (j : Party G) (D : Transcript G) (key : KeyInfo) : Prop where
  (stored : ByteMove.Tie.Stored z.2.2.tags j D key) (pub : (j, key) ∈ pubs z.2)
  parsed : ∀ r past, D.past = r :: past → (∃ x, ByteMove.Tie.Parsed D.task x past.length r) ∧ r.aux = (ByteMove.Tie.bytesOf r).map (·.val)
  seals : ∃ I ∈ D.sid, I ∈ z.2.1.committed.map (·.1) ∧ let no := (z.2.1.committed.map (·.1)).idxOf I; Seals D.task no (made z.2.1 no) key
  keyed : ∀ ρ, D.task = .keygen ρ → key.rho = rhoIn D.task (D.reply 25).list ∧
    key.t = Moulin.Proof.reduced fun c => (coeffs D.task (D.reply 27).list (c % (G.f ρ + 1)) (c / (G.f ρ + 1))).1
theorem Echoed.mono {j D key} (u : Echoed z j D key) (x : ByteMove.Tie.Lasts z.2 z'.2) (p : pubs z.2 ⊆ pubs z'.2) : Echoed z' j D key := by
  obtain ⟨I, m, a, b⟩ := u.seals
  refine ⟨u.stored.mono x.tags, p u.pub, u.parsed, ⟨I, m, ?_⟩, u.keyed⟩
  have := made_mono x.passed (idx_le I)
  obtain ⟨t, e⟩ := x.passed
  rw [← e, List.map_append, List.idxOf_append_of_mem a]
  exact ⟨List.mem_append_left _ a, by dsimp only; rw [this]; exact b⟩
def Goes (z z' : GameState G) : Prop := Extends z z' ∧ (ByteMove.Tie.Sane z → Stays z z')
theorem Goes.refl {z : GameState G} : Goes z z := ⟨.refl, .refl⟩
def Idles (z z' : GameState G) : Prop := Goes z z' ∧ (ByteMove.Tie.Sane z → ∀ b ∈ early z', b.2.past ≠ [] → b ∈ early z)
theorem Idles.refl {z : GameState G} : Idles z z := ⟨.refl, fun _ _ m _ => m⟩
variable (d) in
def Spelled (s : Wires G) (parts : List Bytes) : Task G → Prop
  | .keygen ρ => ∃ v K ro se, parts = [v, [1], K, ro, se, []] ∧ (ρ, ro) ∈ d.committees
  | t@(.reshare _ old ρ) => (∃ v K ro se nm new y, parts = [v, [3], K, ro, se, nm, new, y] ∧ (old.committee, ro) ∈ d.committees ∧
      (ρ, new) ∈ d.committees) ∧ Found s t parts
  | _ => False
variable (h d) in
/-- The first reply of a run: its identifier is the hash of the task's bytes and of the nonces, which name first links. -/
def Drawn (s : Wires G) (t : Task G) (r : Broadcast G) : Prop := ∃ (parts : List Bytes) (b : Party G → Bytes),
  let p := parts ++ (t.partyList ++ t.receiverList).map b
  encode (label "rid" :: p) ∈ d.seen ∧ List.ofFn r.sid = hashOf h "rid" p ∧ Short p ∧ Spelled d s parts t ∧
  ∀ j, (∀ i, r.nonces j = .inl i → j ∉ G.corrupt ∧ ∃ x ∈ (s.links.map mark).find? fun x => x.1 = j ∧ b j = x.2.1, x.2.2 = i) ∧
    ∀ n, r.nonces j = .inr n → n = integer (b j)
theorem Drawn.mono {s s' : Wires G} {t r} (u : Drawn h d s t r) (g : Grows d d') (a : s.stored ⊆ s'.stored) (b : s.links.map mark <+: s'.links.map mark) :
    Drawn h d' s' t r := by
  obtain ⟨parts, f, u₁, u₂, u₃, u₄, u₅⟩ := u
  refine ⟨parts, f, g.seen u₁, u₂, u₃, ?_, fun j => ⟨fun i e => ((u₅ j).1 i e).imp_right fun ⟨x, m, v⟩ => ⟨x, ?_, v⟩, (u₅ j).2⟩⟩
  · cases t with
    | keygen => exact let ⟨v, K, ro, se, a, b⟩ := u₄; ⟨v, K, ro, se, a, g.rosters b⟩
    | batch => exact u₄
    | reshare => exact let ⟨⟨v, K, ro, se, nm, new, y, p, q, q'⟩, w⟩ := u₄
                 ⟨⟨v, K, ro, se, nm, new, y, p, g.rosters q, g.rosters q'⟩, fun S key ρ e => (w S key ρ e).imp fun _ v => ⟨a v.1, v.2⟩⟩
  · obtain ⟨t, e⟩ := b; rw [← e, List.find?_append, Option.mem_def.1 m]; rfl
variable (h d z) in
def Put (e : Party G × Report) : Prop := ∃ (i : ℕ) (D : Transcript G) (key : KeyInfo),
  (late z.2)[i]? = some (e.1, D) ∧ Rode h d D (storesAt D.task) e.2.name ∧ Made d z D e ∧ Echoed z e.1 (upTo D) key
theorem Put.mono {e} (u : Put h d z e) (s : Grows d d') (x : Goes z.2 z'.2) (sn : ByteMove.Tie.Sane z.2) (r : z.1.stored ⊆ z'.1.stored)
    (p : pubs z.2 ⊆ pubs z'.2) : Put h d' z' e := by
  obtain ⟨i, D, key, a, b, c, ec⟩ := u
  obtain ⟨⟨j, D'⟩, a', e₁, e₂, e₃⟩ := x.1.2 i _ a
  obtain rfl : j = e.1 := e₁
  have e₂ : D'.task = D.task := e₂
  have e₃ : D.past <:+ D'.past := e₃
  refine ⟨i, D', key, a', e₂ ▸ b.mono s.seen e₃, ?_, later_upTo e₂ e₃ b.2.1 ▸ ec.mono (x.2 sn).lasts p⟩
  have n := b.2.1
  unfold Made at c ⊢
  rw [e₂]
  revert c n
  cases D.task with
  | keygen ρ =>
    intro c (n : 27 ≤ D.past.length)
    rw [later_reply (n := 25) e₃ (by norm_num) (by omega), later_reply (n := 27) e₃ (by norm_num) n]
    exact ⟨s.rosters c.1, c.2⟩
  | batch => exact fun c _ => c
  | reshare => exact fun c _ => ⟨c.1, s.rosters c.2.1, c.2.2.1.imp fun _ v => ⟨r v.1, v.2⟩, c.2.2.2⟩
variable (h f d z) in
structure Sharp : Prop where
  lines : ∀ (c : ℕ) τ l, d.traces[c]? = some τ → z.1.links[c]? = some l → l.task.attempts = 0 → Line h d z f c τ l
  apart : ∀ (c c' : ℕ) l l', z.1.links[c]? = some l → z.1.links[c']? = some l' → l.task.attempts = 0 → l'.task.attempts = 0 → f c = f c' → c = c'
  names : ∀ τ ∈ d.traces, τ.joins → τ.r.name = τ.parts.getD 5 []
  found : Quiet z.1 z.1
  same : z.1.stored.map (fun x => (x.1, x.2.2.1)) = pubs z.2
  lined : List.Forall₂ (fun e x => e.1 = x.1 ∧ e.2.name = x.2.1) d.disk z.1.stored
  put : ∀ e ∈ d.disk, Put h d z e
  (sane : ByteMove.Tie.Sane z.2) (known : Known z.2)
  first : ∀ b ∈ early z.2, b.2.task.attempts = 0 → b.2.past ≠ [] → Drawn h d z.1 b.2.task (b.2.reply 1)
  one : ∀ x ∈ z.1.stored, ∀ y ∈ z.1.stored, x.2.1 = y.2.1 → x.2.2.1 = y.2.2.1
  root : ∀ y ∈ pubs z.2, ∃ e ∈ d.disk, e.2.origin = [] ∧ ∃ key, (e.1, key) ∈ pubs z.2 ∧ key.keyNo = y.2.keyNo ∧ key.rho = y.2.rho ∧ key.t = y.2.t
theorem Line.mono {c τ l} (u : Line h d z f c τ l) (s : Grows d d') (sp : d.spent.reverse <+: d'.spent.reverse) (x : Goes z.2 z'.2)
    (e : f' c = f c) (b b' : Bool) (w : b' → l.isOpen) : Line h d' z' f' c { τ with live := b } { l with isOpen := b' } := by
  obtain ⟨⟨g, a₁, a₂, a₃⟩, r⟩ := u
  refine ⟨⟨g, ?_, a₂, a₃.mono s⟩, fun op n => ?_⟩
  · obtain ⟨t, v⟩ := sp
    rw [e, ← v, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a₁).1]; exact a₁
  · obtain ⟨r₁, D, r₂, r₃⟩ := r (w op) n
    obtain ⟨⟨j, D'⟩, v₁, v₂, -, v₃⟩ := x.1.run r₂
    obtain rfl : j = l.party := v₂
    exact ⟨r₁, D', v₁, r₃.mono s.seen v₃⟩
theorem Quiet.found {s s' : Wires G} (q : Quiet s s') : Quiet s' s' :=
  ⟨rfl, fun l m S key ρ e => by rw [q.1]; exact q.2.1 l m S key ρ e, List.prefix_rfl⟩
/-- A step that stores nothing. -/
theorem Sharp.keep (m : Sharp h d z f) (s : Grows d d') (e : d'.disk = d.disk) (q : Quiet z.1 z'.1) (x : Idles z.2 z'.2)
    (pb : pubs z'.2 = pubs z.2) (t : ∀ τ ∈ d'.traces, τ.joins → τ.r.name = τ.parts.getD 5 [])
    (a : ∀ (c : ℕ) τ l, d'.traces[c]? = some τ → z'.1.links[c]? = some l → l.task.attempts = 0 → Line h d' z' f' c τ l)
    (b : ∀ (c c' : ℕ) l l', z'.1.links[c]? = some l → z'.1.links[c']? = some l' → l.task.attempts = 0 → l'.task.attempts = 0 → f' c = f' c' → c = c') :
    Sharp h d' z' f' :=
  ⟨a, b, t, q.found, by rw [q.1, pb, m.same], by rw [e, q.1]; exact m.lined, fun y w => (m.put y (e ▸ w)).mono s x.1 m.sane (by rewrite [q.1]; exact fun _ => id) (by rewrite [pb]; exact fun _ => id),
    (x.1.2 m.sane).lasts.sane, (x.1.2 m.sane).known m.known,
    fun b w tz n => (m.first b (x.2 m.sane b w n) tz n).mono s (by rewrite [q.1]; exact fun _ => id) q.2.2, by rw [q.1]; exact m.one, by rw [pb, e]; exact m.root⟩
/-- A step that changes neither traces nor links, but for closing the link c. -/
theorem Sharp.still (m : Sharp h d z f) (s : Grows d d') (e : d'.disk = d.disk) (sp : d'.spent = d.spent) (t : d'.traces = d.traces)
    (q : Quiet z.1 z'.1) (x : Idles z.2 z'.2) (pb : pubs z'.2 = pubs z.2) {c} (v : Closed c z.1 z'.1) : Sharp h d' z' f := by
  have get {c' : ℕ} {l'} (u : z'.1.links[c']? = some l') : ∃ l b, z.1.links[c']? = some l ∧ l' = { l with isOpen := b } ∧ (b → l.isOpen) := by
    rcases v with v | ⟨l, a, v⟩
    · exact ⟨l', l'.isOpen, v ▸ u, rfl, id⟩
    rw [v, List.getElem?_set] at u
    split_ifs at u with w w'
    exacts [⟨l, false, w ▸ a, (Option.some.inj u).symm, nofun⟩, ⟨l', l'.isOpen, u, rfl, id⟩]
  refine m.keep s e q x pb (t ▸ m.names) (fun c τ l a b n => ?_) fun c c' l l' a a' n n' => ?_
  · obtain ⟨l₀, b', u, rfl, w⟩ := get b
    exact (m.lines c τ l₀ (t ▸ a) u n).mono s (by rw [sp]) x.1 rfl τ.live b' w
  · obtain ⟨l₀, _, u, rfl, -⟩ := get a; obtain ⟨l₁, _, u', rfl, -⟩ := get a'
    exact m.apart c c' l₀ l₁ u u' n n'
theorem Sharp.words (m : Sharp h d z f) (s : Grows d d') (e : d'.disk = d.disk) (sp : d'.spent = d.spent) (t : d'.traces = d.traces) : Sharp h d' z f :=
  m.still (c := 0) s e sp t m.found .refl rfl (.inl rfl)
theorem Sharp.saw (m : Sharp h d z f) (l) : Sharp h (d.saw l) z f := m.words (grows_saw l) rfl rfl rfl
end MoulinMajority.WithoutKeyFile.Approvals.Exact
