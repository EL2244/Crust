import Sylvanite.Proof.Impl.Tokens.ForgeLedger
/-!
The issuer plans a single request exactly if it is well formed, `Keyed` and of the announced form. An answer of the
right length is sent as it is, a challenge is written without a panic, and an honest token passes the checks of `claim`, with a fresh
store taking its nonce.
-/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

theorem Keyed.unique {keys al now r a b} (h : Keyed keys al now r a) (h' : Keyed keys al now r b) : a = b := by
  have one {i} (h : Keyed keys al now r (some i)) : ¬ Keyed keys al now r none := by
    obtain ⟨x, ⟨e, he, y⟩, -⟩ := h
    rintro (c | c)
    · exact c x
    · exact c e (List.mem_of_getElem? he) y
  have le {i j} (h : Keyed keys al now r (some i)) (h' : Keyed keys al now r (some j)) : j ≤ i := by
    obtain ⟨-, ⟨e, he, y⟩, -⟩ := h
    by_contra c
    exact h'.2.2 e (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt (not_le.1 c)]; exact he)) y
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exact absurd h (one h')
  · exact absurd h' (one h)
  · rw [le_antisymm (le h' h) (le h h')]

theorem request_inj {x y : Request} (h : x.WF) (h' : y.WF) (e : x.enc = y.enc) : x = y :=
  (Request.enc_prefix h h' (r := []) (r' := []) (by simpa using e)).1

/-- A single request is planned under key `i` if and only if it is well formed, of the form announced, and `Keyed`. -/
theorem plan_iff (keys : Slice directory.Entry) (al) (form : U8) (body : Slice U8) (now : U64) (h : Short keys.val)
    (hf : form.val ≠ 2) (i : ℕ) :
    (∃ p, val (issuer.plan keys al form body now) = some (.Ok p) ∧ keysV p.keys.val = [some i]) ↔
      ∃ r : Request, r.WF ∧ bytesV body.val = r.enc ∧ formOf r.kind = form.val ∧
        Keyed (entriesV keys.val) (listV al.val) now.val r (some i) := by
  obtain ⟨p | s, a, b⟩ := val_of_spec (plan_spec keys al form body now h) <;> rw [a]
  · have c := b.parsed
    rw [if_neg hf] at c
    obtain ⟨r, j, c1, c2, c3, c4, c5⟩ := c
    have k : Keyed (entriesV keys.val) (listV al.val) now.val (requestV r) (some j.val) := by
      simpa [c1, c2, keysV] using b.keyed
    constructor
    · rintro ⟨_, ⟨⟩, e⟩
      obtain rfl : j.val = i := by simpa [c2, keysV] using e
      exact ⟨_, c3, c4, c5, k⟩
    · rintro ⟨r', d1, d2, -, d4⟩
      obtain rfl := request_inj c3 d1 (c4.symm.trans d2)
      exact ⟨p, rfl, by rw [c2, ← Keyed.unique k d4]; rfl⟩
  · refine iff_of_false (by simp) ?_
    rintro ⟨r, d1, d2, d3, d4⟩
    simp only [Turned, if_neg hf] at b
    rcases b with ⟨-, b⟩ | ⟨r', b1, b2, b3⟩
    · exact b r d1 d2
    · obtain rfl := request_inj b1 d1 (b2.symm.trans d2)
      rw [if_pos d3] at b3
      cases Keyed.unique b3.2 d4

/-- An answer of the right length is sent as it is. -/
theorem reply_done {keys al form body now p} (hp : Planned keys al form body now p) (hf : form ≠ 2)
    (b : alloc.vec.Vec U8) (hb : ∀ r ∈ p.requests.val, b.val.length = r.kind.response.val) :
    replyOf p [.Done b] = (200, bytesV b.val) := by
  have c := hp.parsed
  rw [if_neg hf] at c
  obtain ⟨r, j, c1, c2, -⟩ := c
  simp [replyOf, sentAll, c1, c2, sent, hb r (by simp [c1]), hp.form_eq, hf]

variable {𝒪 : Bytes → Block} [Hashing 𝒪]

/-- The challenge that an origin sends is written without a panic. -/
theorem offer_written (o : origin.Origin) (now : U64) (h : (originV o).WF) : ∃ r, val (origin.offer o now) = some r ∧
    ∀ x, r = .Ok x → ∃ t, val (auth.write_offer x) = some t ∧ bytesV t.val = (offerV x).text := by
  obtain ⟨r, a, b⟩ := val_of_spec (offer_spec o now)
  refine ⟨r, a, ?_⟩
  rintro x rfl
  obtain ⟨b1, ⟨e, e1, -, -, e2⟩, -, b4⟩ := b
  refine val_of_spec (write_offer_spec x (b1 ▸ h.challengeAt _ _) (fun k hk => ?_) ?_)
  · obtain rfl : e.key = k := by simpa [e2] using hk
    exact (short_of_ok h.keys e e1).trans (by norm_num)
  · have : (bytesV x.extensions.val).length ≤ 256 := by
      rw [b4]; split
      · cases c : (originV o).exts with
        | nil => simp
        | cons y _ => exact (h.exts y (by simp [c])).length.2
      · simp
    simp at this ⊢; omega

omit [Hashing 𝒪] in
theorem lt_expires {o : Origin} {t ext now i x} (h : o.Admits t ext now i x) (hk : ∀ e ∈ o.keys, e.WF) : now < x := by
  obtain ⟨-, -, e, he, n, back, hb, -, rfl⟩ := h
  have := n.2.1.2
  have := (hk e (List.mem_of_getElem? he)).2.2.2
  refine lt_min ?_ (by omega)
  unfold Origin.endAt
  split
  · omega
  · refine lt_min ?_ (by omega)
    calc now < (now / o.period + 1) * o.period := by
          rw [mul_comm]; exact Nat.lt_mul_div_succ _ (Nat.pos_of_ne_zero ‹_›)
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

omit [Hashing 𝒪] in
/-- A store that has just been opened on an empty disk accepts a nonce whose expiry time is later than now. -/
theorem fresh_accepts (how : Restart) (hl : how.last = []) (n : Nonce) (e now : U64) (h : now.val < e.val) :
    ∃ st st', Store.empty.restart how = some st ∧ st.insert n e now [] = some (.Ok (), st') := by
  obtain ⟨⟨r, m, d⟩, a, -, -, -, -, -, f⟩ := val_of_spec (insert_spec ⟨how.key, 0#u64, .new _⟩
    (Disk.crash {} how.junk, []) n e now ⟨by simp, by simp, .inl rfl⟩)
  obtain rfl : r = .Ok () := f rfl ⟨by simp, by simp⟩ (by simp [Unspent]) (by simp; omega) h
  exact ⟨⟨some ⟨how.key, 0#u64, .new _⟩, Disk.crash {} how.junk⟩, ⟨some m, d.1⟩,
    by simp [Store.restart, Store.empty, hl, spent.new, val_ok, Disk.loadAll, Disk.crash], by simp [Store.insert, a]⟩

/-- The header of a token for a current challenge, under a key that is valid now and with allowed extensions, passes
the checks. What is left is to verify the token's own input and authenticator, and a fresh store takes the nonce. -/
theorem redeem_correct (o : origin.Origin) (field : Slice U8) (now : U64) (h : (originV o).WF)
    (hk : kindV o.kind ∈ kinds) {t : Token} {ext i x} (ht : t.WF) (hf : bytesV field.val = headerOf t ext)
    (ha : (originV o).Admits t ext now.val i x) :
    ∃ c, claim o field now = some (.Ok c) ∧ (originV o).Admits t ext now.val c.key.val c.expires.val ∧
      bytesV c.info.val = ext ∧ bytesV c.input.val = t.input ∧ bytesV c.auth.val = t.auth ∧
      bytesV c.nonce.val = t.nonce ∧ ∀ how : Restart, how.last = [] →
        ∃ st st', Store.empty.restart how = some st ∧ st.insert c.nonce c.expires now [] = some (.Ok (), st') := by
  have kd : kind t.kind = some (kindV o.kind) := (kind_iff _ _).2 ⟨hk, ha.1.symm⟩
  have eo : ExtOk t.kind ext := by
    have := ha.2.1
    unfold Allowed at this
    split at this
    · exact .inr ⟨h.exts _ this, _, kd, ‹_›⟩
    · exact .inl this
  obtain ⟨r, a, b⟩ := val_of_spec (read_credential_spec field)
  rw [hf, readCredential_headerOf ht (by simp [kd]) eo] at b
  rcases r with y | _
  swap; · cases b
  obtain ⟨e1, e2⟩ : tokenV y.token = t ∧ bytesV y.extensions.val = ext := by simpa [okV, credV] using b
  obtain ⟨c | _, c0, d⟩ := val_of_spec (origin_check_spec o y now h) <;> rw [e1, e2] at d
  · obtain ⟨d1, d2, d3, d4, d5⟩ := d
    exact ⟨c, by simp [claim, a, c0], d1, by rw [d2, e2], d3, by rw [d4, ← e1]; rfl, by rw [d5, ← e1]; rfl,
      fun how hl => fresh_accepts how hl _ _ _ (lt_expires d1 h.keys)⟩
  · exact absurd ha (d _ _)

end Sylvanite.Impl.Tok
