import Sylvanite.Witness.Tokens.TokControls
import Sylvanite.Proof.Impl.Tokens.DeskFeedsWit
/-! Single clauses of the statements on origins, lists of keys and the client's machine: each theorem draws one consequence from
a statement, or refutes it for a small source of lists, and fails if the clause is weakened. Times of keys are in days: key A is
valid from day 100 to 150 and key B from 120 to 220, and the window is a week. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Witness.TokClauses
open Tok Impl Impl.Tok

/-! ### Origins -/

section
variable {O : Tok.Bytes → Block} [H : Hashing O] {o : origin.Origin} {c : auth.Credential} {x : origin.Claim} {now : U64}

/-- With a period of 10 seconds, the challenges open at 35 end at 50 and 40, and the code returns them with these ends. -/
theorem challenge_ends (h : Challenges) (p : o.period = 10#u64) : ∀ y ∈ [(0#u64, 50), (1#u64, 40)], ∃ ch t,
    origin.challenge_at o 35#u64 y.1 = ok (ch, t) ∧ t.val = y.2 ∧ be 8 y.2 <+: bytesV ch.context.val ∧
      bytesV ch.issuer.val = bytesV o.issuer.val ∧ bytesV ch.origin_info.val = bytesV o.origin_info.val := fun y hy => by
  obtain ⟨ch, t, e, a, b⟩ := (h O H o 35#u64).1 y.1
  have z : challengeEnd o (35#u64 : U64).val y.1.val = y.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> simp [challengeEnd, p]
  refine ⟨ch, t, e, b.trans z, ?_, congrArg Challenge.issuer a, congrArg Challenge.info a⟩
  rw [show bytesV ch.context.val = _ from congrArg Challenge.context a]
  simp only [challengeOf, z]
  rw [if_neg (by simp [p])]; exact List.prefix_append ..

/-- The challenge offered at 35 is the one that ends at 50. -/
theorem offers_current (h : Challenges) (k : origin.origin_ok o = ok true) (p : o.period = 10#u64) {y}
    (e : origin.offer o 35#u64 = ok (.Ok y)) : be 8 50 <+: bytesV y.challenge.context.val := by
  obtain ⟨r, q, a⟩ := (h O H o 35#u64).2 k
  cases Result.ok_injective (q.symm.trans e)
  rw [show bytesV y.challenge.context.val = _ from congrArg Challenge.context (a y rfl).1]
  simp only [challengeOf, show challengeEnd o (35#u64 : U64).val 0 = 50 by simp [challengeEnd, p]]
  rw [if_neg (by simp [p])]; exact List.prefix_append ..

/-- A token for the challenge of two periods ago is passed on only if that challenge and an open one collide under SHA-256. -/
theorem stale_collides (h : InForce) (k : origin.origin_ok o = ok true) (p : o.period = 10#u64)
    (d : bytesV c.token.digest.val = sha256 (challengeOf O o 15 0).enc) (e : origin.check o c 35#u64 = ok (.Ok x)) :
    ∃ back, (challengeOf O o 35 back).enc ≠ (challengeOf O o 15 0).enc ∧
      sha256 (challengeOf O o 35 back).enc = sha256 (challengeOf O o 15 0).enc := by
  obtain ⟨r, q, a, -⟩ := h O H o c 35#u64 k
  cases Result.ok_injective (q.symm.trans e)
  obtain ⟨⟨-, -, -, -, -, -, -, back, le, z, -⟩, -⟩ := a x rfl
  refine ⟨back, fun s => ?_, z.trans d⟩
  have l (t : Tok.Bytes) : (macWith O (bytesV o.secret.val) t).length = num(digestBytes) := length_keyed ..
  have n : ¬ o.period.val = 0 := by simp [p]
  have a : challengeEnd o 15 0 = 30 := by simp [challengeEnd, p]
  have b : challengeEnd o 35 back = 50 ∨ challengeEnd o 35 back = 40 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le with rfl | rfl <;> simp [challengeEnd, p]
  simp only [Challenge.enc, challengeOf, if_neg n, a, List.append_assoc, List.append_cancel_left_eq, List.length_append,
    List.length_take, l, be, List.length_map, List.length_reverse, List.length_range] at s
  rcases b with b | b <;> rw [b] at s <;> exact absurd (List.append_inj s (by simp)).1 (by decide)

/-- The nonce is kept while the token can be accepted, and no longer than its key lasts. -/
theorem kept_until (h : InForce) (k : origin.origin_ok o = ok true) (p : o.period = 10#u64)
    (e : origin.check o c 35#u64 = ok (.Ok x)) : 35 < x.expires.val ∧ x.expires.val ≤ 50 ∧
      ∃ y ∈ o.keys.val[x.key.val]?, x.expires.val ≤ y.not_after.val := by
  obtain ⟨r, q, a, -⟩ := h O H o c 35#u64 k
  cases Result.ok_injective (q.symm.trans e)
  obtain ⟨⟨-, -, y, hy, -, v, -, back, le, -, t⟩, -⟩ := a x rfl
  have b : challengeEnd o (35#u64 : U64).val back = 50 ∨ challengeEnd o (35#u64 : U64).val back = 40 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le with rfl | rfl <;> simp [challengeEnd, p]
  have : 35 < y.not_after.val := v.2
  exact ⟨by omega, by omega, y, hy, by omega⟩

/-- The tag that goes to verification is one that the origin lists, and the input, authenticator and nonce are the token's. -/
theorem passes_own (h : InForce) (k : origin.origin_ok o = ok true) (e : origin.check o c now = ok (.Ok x)) :
    (o.kind.tagged → x.info ∈ o.extensions.val) ∧ bytesV x.input.val ++ bytesV x.auth.val = (tokenV c.token).enc ∧
      x.nonce = c.token.nonce := by
  obtain ⟨r, q, a, -⟩ := h O H o c now k
  cases Result.ok_injective (q.symm.trans e)
  obtain ⟨⟨-, t, -⟩, a, b, d, n⟩ := a x rfl
  exact ⟨fun z => a ▸ (if_pos z ▸ t :), by rw [b, d]; rfl, n⟩
end

section
variable {T K St Sk E : Type} (I : sylvanite_core.scheme.Scheme T K St Sk E) [sylvanite_core.Hasher]

/-- No token is admitted if the OPRF confirms none, or if the check passes none on. -/
theorem unconfirmed_refused (h : Admission) (o keys field now x)
    (n : (∀ a b c d, I.verify a b c d = ok false) ∨ ∀ c y, origin.check o c now ≠ ok (.Ok y)) :
    serve.admit I o keys field now ≠ ok (.Ok x) := fun e => by
  obtain ⟨c, -, q, k, -, v⟩ := (h.1 I o keys field now x).1 e
  rcases n with n | n
  · cases Result.ok_injective ((n ..).symm.trans v)
  · exact n c x q

/-- A token that passes the check and that the OPRF confirms is admitted. -/
theorem confirmed_accepted (h : Admission) {o keys field now x c} (y : ∀ a b c d, I.verify a b c d = ok true)
    (r : auth.read_credential field = ok (.Ok c)) (q : origin.check o c now = ok (.Ok x)) (l : x.key.val < keys.val.length) :
    serve.admit I o keys field now = ok (.Ok x) :=
  (h.1 I o keys field now x).2 ⟨c, r, q, _, List.getElem?_eq_getElem l, y ..⟩
end

/-- A header is read as the token in it. -/
theorem header_read (h : Admission) : ∃ c, auth.read_credential Toy.field = ok (.Ok c) ∧ tokenV c.token = Toy.tok ∧ c.extensions.val = [] :=
  let ⟨c, a, b, d⟩ := h.2 Toy.field Toy.tok [] Toy.tok_wf (by decide) (.inl rfl) (by rw [Toy.field, Slice.from_val]; exact bytesV_mk _)
  ⟨c, a, b, by simpa [bytesV] using d⟩

theorem limit_returns (h : TestsReturn) (m) : issuer.limit m ≠ .fail .panic := fun e => by
  obtain ⟨r, q⟩ := h.2.1 m
  rw [e] at q; simp at q

/-! ### Lists of keys -/

open Keys Desk.Wit

/-- A list more than a window old is refused. -/
theorem old_list_refused (h : Listed) (c text now d) (date : U64) (rest) (e : bytesV text.val = be 8 date.val ++ rest)
    (l : date.val + c.window.val < now.val) : machine.list c text now ≠ ok (.Ok d) := fun q => by
  obtain ⟨r, q', a⟩ := h c text now
  cases Result.ok_injective (q'.symm.trans q)
  obtain ⟨x, u, g, b, -⟩ := (a d).1.1 rfl
  have := congrArg beVal (List.append_inj (e.symm.trans g) (by simp)).1
  rw [beVal_be _ _ (by scalar_tac), beVal_be _ _ (by scalar_tac)] at this
  omega

/-- An accepted list is the one in the text, and each of its keys lasts a window. -/
theorem list_keeps (h : Listed) {c text now d} (q : machine.list c text now = ok (.Ok d)) :
    (∃ rest : Slice U8, bytesV rest.val = (bytesV text.val).drop 8 ∧ json.read_directory rest = ok (.Ok d.listed)) ∧
      ∀ e ∈ d.listed.keys.val, c.window.val ≤ e.not_after.val - e.not_before.val := by
  obtain ⟨r, q', a⟩ := h c text now
  cases Result.ok_injective (q'.symm.trans q)
  obtain ⟨x, u, g, -, b, -⟩ := (a d).1.1 rfl
  exact ⟨⟨u, by rw [g, List.drop_left' (by simp)], b⟩, fun e he => (le_max_left ..).trans (((a d).2 rfl).long e he)⟩

/-- A list within the rules is accepted on its date. -/
theorem list_taken (h : Listed) (c : accept.Config) (w : c.window = 604800#u64) (text rest : Slice U8) (now : U64)
    (e : bytesV text.val = be 8 now.val ++ bytesV rest.val) (r : json.read_directory rest = ok (.Ok dB)) :
    machine.list c text now = ok (.Ok ⟨dB⟩) := by
  obtain ⟨x, q, a⟩ := h c text now
  exact q.trans (congrArg _ ((a ⟨dB⟩).1.2 ⟨now, rest, e, by omega, r, w ▸ lawful (by rw [wB]; decide +kernel)⟩))

theorem mem_B {e} : e ∈ dB.keys.val ↔ e = rB ∨ e = rA := by simp [dB]

/-- The list of both keys selects B on day 120, and nothing on day 220. -/
theorem selects_newest (h : Selection) : directory.current ⟨dB⟩ 0x5303#u16 10368000#u64 = ok (some rB) ∧
    directory.current ⟨dB⟩ 0x5303#u16 19008000#u64 = ok none := by
  constructor
  · obtain ⟨r, q, -, a⟩ := h ⟨dB⟩ 0x5303#u16 10368000#u64
    refine q.trans (congrArg _ (a 604800#u64 rB (lawful (by rw [wB]; decide +kernel)) rfl
      ⟨mem_B.2 (.inl rfl), by unfold ValidAt; decide, fun x m _ _ n => ?_⟩))
    obtain rfl := (mem_B.1 m).resolve_left n
    decide
  · obtain ⟨_ | e, q, a, -⟩ := h ⟨dB⟩ 0x5303#u16 19008000#u64
    · exact q
    obtain ⟨-, m, v, -⟩ := a e rfl
    rcases mem_B.1 m with rfl | rfl <;> exact absurd v.2 (by decide)

/-- An older key that is still valid is not selected. -/
theorem older_not_selected (h : Selection) : directory.current ⟨dB⟩ 0x5303#u16 10368000#u64 ≠ ok (some rA) := fun e => by
  obtain ⟨r, q, a, -⟩ := h ⟨dB⟩ 0x5303#u16 10368000#u64
  cases Result.ok_injective (q.symm.trans e)
  exact absurd ((a rA rfl).2.2.2 rB (mem_B.2 (.inl rfl)) rfl (by decide) fun z => absurd (congrArg (·.not_before.val) z) (by decide)) (by decide)

/-- A client does not fall back on a key that had started at the earlier reading. -/
theorem no_fallback (h : OneKey 0 0) {w l c c' k e e'} {n n' : U64} (H : History w l) (f : Fresh 0 0 l c.listed n.val)
    (f' : Fresh 0 0 l c'.listed n'.val) (p : 0 < w.val) (le : n.val ≤ n'.val) (x : directory.current c k n = ok (some e))
    (x' : directory.current c' k n' = ok (some e')) (s : e'.not_before.val ≤ n.val) : e = e' :=
  (h w l c c' _ _ k n n' e e' H f f' (by omega) (by omega) le x x').resolve_right (by omega)

theorem B_not_A : rB ∉ dA.keys.val := fun m => by
  obtain z : rB = rA := by simpa [dA] using m
  exact absurd (congrArg (·.not_before.val) z) (by decide)

/-- On day 110 a mirror that lists B does not drop it, although B starts more than a window and a day later. -/
theorem announced_stays (h : MirrorRules) {m m'} (s : m.served = dB) : mirror.next m dA 9504000#u64 604800#u64 ≠ ok (.Ok m') :=
  fun e => B_not_A ((h _ _ _ _ _ e).2.2.2.2.2.2.2.2.1 rB (s ▸ mem_B.2 (.inl rfl)) (by decide))

/-- On day 113 it is too late to announce B. -/
theorem late_key_refused (h : MirrorRules) {m m'} (s : m.served = dA) (t : rA ∈ m.seen.val) :
    mirror.next m dB 9763200#u64 604800#u64 ≠ ok (.Ok m') := fun e =>
  absurd ((h _ _ _ _ _ e).2.2.2.2.2.1 rB (mem_B.2 (.inl rfl)) (s ▸ B_not_A) ⟨rA, t, rfl⟩ (by decide)) (by decide)

/-- A version keeps the address, does not precede the version before it, and is the one served. -/
theorem version_keeps (h : MirrorRules) {m d now w m'} (e : mirror.next m d now w = ok (.Ok m')) :
    m'.served.uri = m.served.uri ∧ m.at.val ≤ m'.at.val :=
  let ⟨a, b, c, u, _⟩ := h _ _ _ _ _ e
  ⟨b ▸ u, c ▸ a⟩

/-- A key that ends before an older one is not dropped while the older one is listed. -/
theorem older_not_left (h : MirrorRules) {m d now w m' x e} (i : x ∈ m.served.keys.val) (n : x ∉ d.keys.val) (j : e ∈ d.keys.val)
    (k : e.kind = x.kind) (a : e.not_before.val < x.not_before.val) (b : x.not_before.val < e.not_after.val) (z : 0 < x.not_after.val) :
    mirror.next m d now w ≠ ok (.Ok m') := fun q => by
  obtain ⟨-, -, -, -, -, -, r, s, -⟩ := h _ _ _ _ _ q
  have := s x (r x (.inr ⟨i, n, z⟩)) e j k a
  omega

/-- What was seen or dropped is remembered, and a new key has not ended. -/
theorem remembers (h : MirrorRules) {m d now w m'} (q : mirror.next m d now w = ok (.Ok m')) :
    (∀ e ∈ m.seen.val, e ∈ m'.seen.val) ∧ (∀ e ∈ m.dropped.val, e ∈ m'.dropped.val) ∧
      ∀ e ∈ d.keys.val, e ∈ m'.seen.val ∧ (e ∈ m.seen.val ∨ now < e.not_after) :=
  let ⟨_, _, _, _, s, _, r, _, _, f⟩ := h _ _ _ _ _ q
  ⟨fun e i => (s e).2 (.inl i), fun e i => r e (.inl i), fun e i => ⟨(s e).2 (.inr i), or_iff_not_imp_left.2 (f e i).1⟩⟩

/-- A key that ends more than 800 days ahead is refused. -/
theorem far_key_refused (h : MirrorRules) {m d now w m' e} (i : e ∈ d.keys.val) (f : now.val + 800 * 86400 < e.not_after.val) :
    mirror.next m d now w ≠ ok (.Ok m') := fun q => by
  have := ((h _ _ _ _ _ q).2.2.2.2.2.2.2.2.2 e i).2
  omega

/-- The list `d` is read on day `a` and the list `d'` on day `a'`. -/
def Two (d : directory.Directory) (a : ℕ) (d' : directory.Directory) (a' : ℕ) (x : directory.Directory) (n : ℕ) : Prop :=
  x = d ∧ n = a * 86400 ∨ x = d' ∧ n = a' * 86400

def dB₁ : directory.Directory := ⟨.new _, .from [rB] (by simp; scalar_tac)⟩
theorem wB₁ : dirV dB₁ = ⟨[], [Dir.keyB]⟩ := by simp [dirV, dB₁, vB]
theorem A_ne_B : (ok (some rA) : Result _) ≠ ok (some rB) := fun e =>
  absurd (congrArg (·.not_before.val) (Option.some.inj (Result.ok_injective e))) (by decide)

/-- Lists with two addresses are not common. -/
theorem other_address {S} : ¬ Common 604800 0 0x5303#u16 (Two dA 110 { dA with uri := .from [47#u8] (by simp; scalar_tac) } 110) S := fun C => by
  have := congrArg (·.val.length) (C.uri _ _ _ _ (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩))
  simp [dA] at this

/-- Nor are a list that selects B on day 130 and one that selects A on day 131, when no key starts or ends between. -/
theorem unlike : ¬ Common 604800 0 0x5303#u16 (Two dB 130 dA 131) (· ∈ dB.keys.val) := fun C => by
  have b : picks dB 0x5303#u16 11232000#u64 = ok (some rB) := current_of (by rw [vB]; simp only [consistentV, wB]; decide +kernel)
  have a : picks dA 0x5303#u16 11318400#u64 = ok (some rA) := current_of (by rw [vA]; simp only [consistentV, wA]; decide +kernel)
  rcases C.alike dB dA 11232000#u64 11318400#u64 (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) (by decide) with e | ⟨x, m, -, e⟩
  · exact A_ne_B (a.symm.trans (e.symm.trans b))
  · rcases mem_B.1 m with rfl | rfl <;> exact absurd e (by decide)

/-- Nor are a list that selects B on day 120 and one that still selects A within the week. -/
theorem short_span {S} : ¬ Common 604800 0 0x5303#u16 (Two dB 120 dA 126) S := fun C => by
  have b : picks dB 0x5303#u16 10368000#u64 = ok (some rB) := current_of (by rw [vB]; simp only [consistentV, wB]; decide +kernel)
  have a : picks dA 0x5303#u16 10886400#u64 = ok (some rA) := current_of (by rw [vA]; simp only [consistentV, wA]; decide +kernel)
  obtain ⟨t, l, -, -, q⟩ := C.span dB 10368000#u64 rB (.inl ⟨rfl, rfl⟩) b
  have l : 10368000 + 604800 ≤ t := l
  rcases (q dA 10886400#u64 (.inr ⟨rfl, rfl⟩) (by decide)).1 (show 10886400 < t by omega) with e | e
  · exact A_ne_B (a.symm.trans e)
  · exact absurd e (by decide)

/-- Nor are two lists that both select B on day 125, if one has dropped A, which the other selects for day 110. -/
theorem dropped_early {S} : ¬ Common 604800 0 0x5303#u16 (Two dB 125 dB₁ 125) S := fun C => by
  have a : picks dB 0x5303#u16 9504000#u64 = ok (some rA) := current_of (by rw [vA]; simp only [consistentV, wB]; decide +kernel)
  have e := (C.back dB _ dB₁ _ 9504000#u64 9504000#u64 rA (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) (by decide) (by decide) a).1 rfl (by decide)
  have := of_ok (current_spec ..) e
  rw [Option.map_some, vA] at this
  simp only [consistentV, wB₁] at this
  exact absurd this (by decide +kernel)

/-! ### The client's machine -/

open Runs
variable {c : accept.Config} {o : Run}

/-- A key is held only after a Validate or Load that succeeded, and a later failure drops it. -/
theorem held_last (k x) : held [] = none ∧ held [(.Validate k x, some (.Flag false)), (.Validate k x, some (.Flag true))] = none ∧
    held [(.Load k x, none), (.Validate k x, some (.Flag true))] = none ∧ held [(.List, none), (.Load k x, some (.Flag true))] = some (str k) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A time leaves the count after a day, and one far ahead counts as now. -/
theorem last_day : lastDay [1, 2, 90001, 90002] 86401 = [2, 90001, 86401] := by decide

/-- A Blind follows a list, an accepted key and a raised count that was below the limit. -/
theorem blind_after (h : BlindOk) {xs tag} (r : Reach c o) (a : o.act = .Blind xs tag) :
    (∃ text, (.List, .Bytes text) ∈ o.cur) ∧ held o.hist ≠ none ∧ 0 < c.failures.val ∧
      (∃ old new, (.Swap 3#u8 old new, .Flag true) ∈ o.cur) ∧ ∃ y ∈ c.cells.val, str tag = str y.extensions := by
  obtain ⟨d, e, g, ⟨⟨t, m, -⟩, -⟩, k, ⟨i, y, f, z, -⟩, ⟨old, new, _, _, s, -, -, l, -⟩, -⟩ := h c o xs tag r a
  exact ⟨⟨t, m⟩, by simp [k], Nat.zero_lt_of_lt l, ⟨old, new, s⟩, y, List.mem_of_getElem? f.1, z⟩

/-- The inputs of a Blind name the key that is held. -/
theorem blind_names (h : BlindOk) {xs tag} (r : Reach c o) (a : o.act = .Blind xs tag) :
    ∃ k, held o.hist = some k ∧ ∀ x ∈ xs.val, sha256 k <:+ str x := by
  obtain ⟨d, e, g, -, k, -, -, q⟩ := h c o xs tag r a
  refine ⟨_, k, fun x hx => ?_⟩
  obtain ⟨n, -, z⟩ := (q xs tag (a ▸ .head _)).2 x hx
  rw [z]; exact List.suffix_append ..

/-- With a period of 10 seconds, the key of a refill at 15 is selected for 10 and lasts until 30. -/
theorem current_lasts {d e} (h : Current c o d e) (p : c.period = 10#u64) (n : o.now = 15#u64) :
    directory.current d c.kind.value 10#u64 = ok (some e) ∧ 30 ≤ e.not_after.val := by
  obtain ⟨-, ⟨t, a, b⟩, l, -⟩ := h
  simp only [till, begun, p, n] at a l
  exact ⟨(UScalar.eq_of_val_eq (j := 10#u64) (by simpa using a) ▸ b :), by simpa using l⟩

/-- The body of a Post after one Blind is the type, one byte, the result of that Blind and the extensions of a cell. -/
theorem post_body (h : PostOk) {u f b l x} (r : Reach c o) (a : o.act = .Post u f b l) (n : o.count isBlind ≤ 1)
    (e : results o.cur = [x]) : o.count isBlind = 1 ∧ ∃ t, ∃ y ∈ c.cells.val,
      str b = be 2 c.kind.value.val ++ [t] ++ vecVar x ++ str y.extensions := by
  obtain ⟨z, d, k, g, ext, -, ⟨i, y, w, rfl, -⟩, q⟩ := h c o u f b l r a
  refine ⟨by omega, (sha256 (str k.key)).getD 31 0, y, List.mem_of_getElem? w.1, q.trans ?_⟩
  rw [if_neg (by omega), e]; rfl

/-- A Post is the first of its operation, and a Finalize follows one. -/
theorem one_post (h : OneTry) (r : Reach c o) :
    (isPost o.act → o.count isPost = 0) ∧ (isFinalize o.act → ∃ x ∈ o.cur, isPost x.1) :=
  ⟨fun a => ((h c o r).1 (.inl a)).1, fun a => List.countP_pos_iff.1 (Nat.pos_of_ne_zero ((h c o r).2.1 a).1)⟩

/-- A visit neither blinds, posts nor asks for a list. -/
theorem visit_silent (h : Silent) (r : Reach c o) (v : o.op = 0#u8) : ¬ isBlind o.act ∧ ¬ isPost o.act ∧ o.act ≠ .List := by
  rcases (h c o r).1 (by simp [v]) with (e | ⟨_, _, e⟩) | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> simp [e, isBlind, isPost]

/-- Without other addresses in the settings, requests and fetches of keys go to the issuer's base. -/
theorem under_base (h : UrlOk) (r : Reach c o) (a : c.request_url.val = []) (b : c.key_base.val = []) :
    (∀ u f x l, o.act = .Post u f x l → str c.base ++ ascii "/" <+: str u) ∧ ∀ u l, o.act = .Get u l → str c.base <+: str u := by
  refine ⟨fun u f x l e => by simpa [a] using (h c o r).1 u f x l e, fun u l e => ?_⟩
  obtain ⟨d, k, -, q⟩ := (h c o r).2 u l e
  rw [q, if_neg (by simp [b])]; exact List.prefix_append ..

/-- A token that is shown was in the wallet, has not ended, and leaves a shorter wallet behind. -/
theorem shown_taken (h : ShowOk) {b} (r : Reach c o) (a : o.act = .Header b) : (∀ x ∈ o.cur, ¬ isPost x.1) ∧
    ∃ old new w w', (.Swap 2#u8 old new, .Flag true) ∈ o.cur ∧ record.read_wallet old.deref = ok (some w) ∧
      record.read_wallet new.deref = ok (some w') ∧ w'.held.val.length < w.held.val.length ∧
      ∃ x ∈ w.held.val, o.now < x.ends ∧ str b = headerOf (tokenV x.token) (str x.extensions) := by
  obtain ⟨-, t, ext, e, -, -, -, q, old, new, w, w', p, x, s, -, m, r₁, r₂, z, z', l, -, rfl, rfl, -⟩ := h c o b r a
  refine ⟨fun y hy => ?_, old, new, w, w', m, r₁, r₂, ?_, x, by simp [z], l.2, e⟩
  · rcases q y hy with k | ⟨_, _, k⟩ <;> simp [k, isPost]
  · rw [z, z']
    exact (List.length_filter_le ..).trans_lt (by simp)

/-- A token is shown only for a cell whose origin_info passes the test of the site. -/
theorem shown_allowed (h : ShowOk) {b} (r : Reach c o) (a : o.act = .Header b) :
    ∃ y ∈ c.cells.val, message.allows_origin y.info.deref o.origin = ok true := by
  obtain ⟨p, t, ext, -, -, -, ⟨i, y, ⟨f, ⟨q, -⟩ | ⟨-, _, _, x, _, -, -, k, -⟩⟩, -⟩, -⟩ := h c o b r a
  · rw [p] at q; exact absurd q (by decide)
  · exact ⟨y, k.cell.1, k.info⟩

end Sylvanite.Witness.TokClauses
