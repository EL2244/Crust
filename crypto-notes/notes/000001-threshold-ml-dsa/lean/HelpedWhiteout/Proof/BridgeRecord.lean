import HelpedWhiteout.Proof.BridgeMatch
/-! # Deal, Reveal and Answer keep the match -/
noncomputable section
namespace HelpedWhiteout.Bridge
open Common Common.Hop Classical Finset Function Plan
variable {G : Setting} {m : Mem G} {J J' J'' : Core G} {p : ℕ} {a : Process G}

/-! ## Deal -/
/-- The record grew by one shape and at the labels in a set alone. -/
structure Grown (β : Shape G) (T : Label G → Prop) (J J' : Core G) : Prop where
  shapes : ∀ β' ∈ J'.L.shapes, β' = β ∨ β' ∈ J.L.shapes
  lent : ∀ x, ¬ T x → (x ∈ J'.L.lent ↔ x ∈ J.L.lent)
  other : ∀ x, ¬ T x → J'.L.token x = J.L.token x ∧ J'.tok x = J.tok x ∧ ∀ p, J'.mine (p, x) = J.mine (p, x)
  bound : J'.L.bound = J.L.bound
  charged : J'.L.charged = J.L.charged
theorem Grown.refl (β : Shape G) (T) (J) : Grown β T J J := ⟨fun _ => .inr, fun _ _ => .rfl, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩
theorem Grown.trans {β : Shape G} {T T' U} (h : Grown β T J J') (h' : Grown β T' J' J'') (i : ∀ x, T x → U x) (i' : ∀ x, T' x → U x) :
    Grown β U J J'' :=
  ⟨fun b e => (h'.shapes b e).elim .inl (h.shapes b), fun x n => (h'.lent x (mt (i' x) n)).trans (h.lent x (mt (i x) n)), fun x n =>
    let ⟨a, b, c⟩ := h.other x (mt (i x) n); let ⟨a', b', c'⟩ := h'.other x (mt (i' x) n)
    ⟨a'.trans a, b'.trans b, fun p => (c' p).trans (c p)⟩, h'.bound.trans h.bound, h'.charged.trans h.charged⟩
theorem Grown.has {β : Shape G} {T x t} (h : Grown β T J J') (n : ¬ T x) (e : Has J p x t) : Has J' p x t :=
  let ⟨u, a, b, c, d, s⟩ := e; let ⟨a', b', c'⟩ := h.other x n
  ⟨u, a'.trans a, b, c, d, (c' p).trans (s.trans b'.symm)⟩
theorem Grown.fits {β : Shape G} {T} (h : Grown β T J J') (f : J.L.Fits β) : J'.L.Fits β :=
  ⟨f.1, f.2.1, f.2.2.1, fun b e r => (h.shapes b e).elim id fun e => f.2.2.2 b e r⟩
/-- The place is not yet in the record. -/
def Free (J : Core G) (x : Label G) : Prop := J.L.token x = none ∧ x ∉ J.L.lent
/-- The place is in the record: a new token of a signer, or a piece that a helper lent. -/
def Done (J : Core G) (p : ℕ) (S : Finset (Party G)) (x : Label G) (cm : Dig) : Prop :=
  (x.2.2 ∈ S → Has J p x ⟨cm, none⟩) ∧ (x.2.2 ∉ S → x ∈ J.L.lent)
theorem Grown.free {β : Shape G} {T x} (h : Grown β T J J') (n : ¬ T x) (e : Free J x) : Free J' x :=
  ⟨(h.other x n).1.trans e.1, mt (h.lent x n).1 e.2⟩
theorem Grown.done {β : Shape G} {T S x cm} (h : Grown β T J J') (n : ¬ T x) (e : Done J p S x cm) : Done J' p S x cm :=
  ⟨fun s => h.has n (e.1 s), fun s => (h.lent x n).2 (e.2 s)⟩
theorem Match.free (h : Match m J) {i rid} (new : ∀ b, m.Did i b → b.rid ≠ rid) (k) : Free J (rid, k, i) :=
  ⟨Option.eq_none_iff_forall_ne_some.2 fun t e => let ⟨b, d, r⟩ := h.token _ t e; new b d r,
    fun e => let ⟨b, d, r⟩ := h.lent _ e; new b d r⟩
theorem Match.deal (h : Match m J) (bi : Book.Inv G.board m) (ha : m.procs p = some a) {b : Batch G}
    (d : Book.Deals G.board Book.all m p b) (new : ∀ b', m.Did a.i b' → b'.rid ≠ b.rid) (keep) (cm : ℕ → Dig)
    (grown : Grown (shape b) (fun x => x.1 = b.rid ∧ x.2.2 = a.i) J J') (done : ∀ k < b.K, Done J' p b.S (b.rid, k, a.i) (cm k)) :
    Match (next m (.deal p b keep cm)) J' := by
  rw [next, Book.next_deal ha (d.1 rfl) (d.2 a ha rfl)]
  have old {i b'} (e : m.Did i b') := did_mono (m' := ⟨m.procs, m.disk, .dealt a.i b (b.opened :: a.last) a.old :: m.log⟩) (List.subset_cons_self ..) e
  have off {x : Label G} {b'} (e : m.Did x.2.2 b') (r : b'.rid = x.1) : ¬ (x.1 = b.rid ∧ x.2.2 = a.i) :=
    fun c => new b' (c.2 ▸ e) (r.trans c.1)
  refine ⟨fun β e => ?_, fun x e => ?_, fun j b' ⟨sv, o, e⟩ n k hk => ?_, fun x t e => ?_, fun p' x t e => ?_, fun i β rq e => ?_,
    fun i rq e r => ?_⟩
  · rcases grown.shapes β e with rfl | e
    exacts [⟨a.i, b, ⟨_, _, .head _⟩, rfl⟩, let ⟨i, b', d, r⟩ := h.shapes β e; ⟨i, b', old d, r⟩]
  · by_cases c : x.1 = b.rid ∧ x.2.2 = a.i
    exacts [⟨b, ⟨_, _, by rw [c.2]; exact .head _⟩, c.1.symm⟩, let ⟨b', d, r⟩ := h.lent x ((grown.lent x c).1 e); ⟨b', old d, r⟩]
  · rcases List.mem_cons.1 e with e | e
    · cases e; exact (done k hk).2 n
    · exact (grown.lent _ (off (x := (b'.rid, k, j)) ⟨sv, o, e⟩ rfl)).2 (h.lends j b' ⟨sv, o, e⟩ n k hk)
  · by_cases c : x.1 = b.rid ∧ x.2.2 = a.i
    exacts [⟨b, ⟨_, _, by rw [c.2]; exact .head _⟩, c.1.symm⟩, let ⟨b', d, r⟩ := h.token x t ((grown.other x c).1.symm.trans e); ⟨b', old d, r⟩]
  · have keep (e : Holds m p' x t) : Has J' p' x t :=
      let ⟨a', h', e1, e2, e3, _⟩ := e; let ⟨r, d, _⟩ := bi.held p' a' _ h' e1 e3
      grown.has (off (e2 ▸ d) r) (h.live p' x t e)
    rcases holds_put e with ⟨rfl, i, h', r, r'⟩ | ⟨-, e⟩
    swap; · exact keep e
    obtain ⟨rid, k, j⟩ := x
    obtain rfl : a.i = j := i
    by_cases c : rid = b.rid
    · subst c
      simp only [update_self, Option.some.injEq] at r; subst r
      dsimp only at r'; split_ifs at r' with s
      cases r'; exact (done k s.2).1 s.1
    · exact keep ⟨a, h', ha, rfl, by simpa [c] using r, r'⟩
  · obtain ⟨b', msg, d, r⟩ := h.bound i β rq (grown.bound ▸ e); exact ⟨b', msg, .tail _ d, r⟩
  · rw [grown.charged]; exact h.charged i rq e ((List.mem_cons.1 r).resolve_left nofun)

/-! ## Reveal and Answer -/
/-- A change of one token in the record and in its process. -/
theorem live_put (h : Match m J) (bi : Book.Inv G.board m) (ha : m.procs p = some a) {rid k hd} (hh : a.held rid = some hd)
    {hd' : Holding G} (o) (tk : hd'.token = update hd.token k o) {u} (L : Sessions.Log G) (e : L.token = update J.L.token (rid, k, a.i) u)
    (new : ∀ t, o = some t → Has { J with L := L } p (rid, k, a.i) t) (d l) (p' x t)
    (r : Holds ⟨update m.procs p (some (a.hold rid (some hd'))), d, l⟩ p' x t) : Has { J with L := L } p' x t := by
  have keep (n : x ≠ (rid, k, a.i)) (r : Holds m p' x t) : Has { J with L := L } p' x t :=
    let ⟨v, a, b⟩ := h.live p' x t r; ⟨v, by simpa [e, n] using a, b⟩
  rcases holds_put r with ⟨rfl, i, h', r, r'⟩ | ⟨c, r⟩
  swap; · exact keep (fun n => c (holds_one bi ha hh (n ▸ r))) r
  obtain ⟨rid', k', j⟩ := x
  obtain rfl : a.i = j := i
  by_cases c : rid' = rid
  · subst c
    simp only [Book.Proc.hold, update_self, Option.some.injEq] at r; subst r
    by_cases c : k' = k
    · subst c; exact new t (by simpa [tk] using r')
    · exact keep (by simp [c]) ⟨a, hd, ha, rfl, hh, by simpa [tk, c] using r'⟩
  · exact keep (by simp [c]) ⟨a, h', ha, rfl, by simpa [Book.Proc.hold, c] using r, r'⟩
theorem token_put (h : Match m J) {x₀ u u'} (e : J.L.token x₀ = some u) (x t) (r : update J.L.token x₀ (some u') x = some t) :
    ∃ b, m.Did x.2.2 b ∧ b.rid = x.1 := by
  by_cases c : x = x₀
  exacts [h.token x u (c ▸ e), h.token x t (by simpa [c] using r)]
theorem Match.reveal (h : Match m J) (bi : Book.Inv G.board m) (ha : m.procs p = some a) {rq : Request G} {hd}
    (hh : a.held rq.rid = some hd) (msg) {u} (e : J.L.token (rq.rid, rq.k, a.i) = some u) (cm : u.sent.1 = rq.L a.i) (sp : ¬ u.spent)
    (s : J.mine (p, rq.rid, rq.k, a.i) = J.tok (rq.rid, rq.k, a.i)) : Match (next m (.reveal p msg rq)) { J with
      L := { J.L.put (rq.rid, rq.k, a.i) { u with bound := rq } with bound := (a.i, shape hd.b, rq) :: J.L.bound } } := by
  rw [next, Book.next_reveal ha hh]
  have old {i b'} (e : m.Did i b') := did_mono (m' := ⟨m.procs, m.disk, .bound a.i hd.b msg rq :: m.log⟩) (List.subset_cons_self ..) e
  refine ⟨fun β e => let ⟨i, b, d, r⟩ := h.shapes β e; ⟨i, b, old d, r⟩, fun x e => let ⟨b, d, r⟩ := h.lent x e; ⟨b, old d, r⟩,
    fun j b ⟨sv, o, e⟩ => h.lends j b ⟨sv, o, (List.mem_cons.1 e).resolve_left nofun⟩,
    fun x t r => let ⟨b, d, r⟩ := token_put h e x t r; ⟨b, old d, r⟩,
    live_put h bi ha hh (some ⟨rq.L a.i, some rq⟩) (by rfl) _ (by rfl) (fun t r => ?_) _ _, fun i β rq' e => ?_,
    fun i rq e r => h.charged i rq e ((List.mem_cons.1 r).resolve_left nofun)⟩
  · cases r; exact ⟨_, update_self .., cm, rfl, sp, s⟩
  · rcases List.mem_cons.1 e with e | e
    · cases e; exact ⟨_, msg, .head _, rfl⟩
    · obtain ⟨b, msg, d, r⟩ := h.bound i β rq' e; exact ⟨b, msg, .tail _ d, r⟩
theorem Match.answer (h : Match m J) (bi : Book.Inv G.board m) (ha : m.procs p = some a) {rid k hd t} {rq : Request G}
    (hh : a.held rid = some hd) (ht : hd.token k = some t) (hb : t.bound = some rq) {u} (e : J.L.token (rid, k, a.i) = some u)
    (o : Option (Challenge × Share G)) : Match (next m (.answer p rid k (o.map fun o => G.load o.1))) { J with
      L := { J.L.put (rid, k, a.i) { u with spent := true } with charged := (o.toList.map fun o => (rq, o.1)) ++ J.L.charged } } := by
  rw [next, Book.next_answer ha hh ht hb]
  have old {i b'} (e : m.Did i b') := did_mono (m' := ⟨m.procs, m.disk, (o.map fun o => G.load o.1).toList.map (.answered a.i rq) ++ m.log⟩)
    (List.subset_append_right ..) e
  refine ⟨fun β e => let ⟨i, b, d, r⟩ := h.shapes β e; ⟨i, b, old d, r⟩, fun x e => let ⟨b, d, r⟩ := h.lent x e; ⟨b, old d, r⟩,
    fun j b ⟨sv, o, e⟩ => h.lends j b ⟨sv, o, (List.mem_append.1 e).resolve_left (by simp)⟩,
    fun x t r => let ⟨b, d, r⟩ := token_put h e x t r; ⟨b, old d, r⟩, live_put h bi ha hh none (by rfl) _ (by rfl) nofun _ _,
    fun i β rq' e => let ⟨b, msg, d, r⟩ := h.bound i β rq' e; ⟨b, msg, List.mem_append_right _ d, r⟩, fun i rq' e r => ?_⟩
  rcases List.mem_append.1 r with r | r
  · rcases o with _ | o
    · cases r
    · cases List.mem_singleton.1 r; exact ⟨o.1, .head _, rfl⟩
  · obtain ⟨c, d, r⟩ := h.charged i rq' e r; exact ⟨c, List.mem_append_right _ d, r⟩
end HelpedWhiteout.Bridge
