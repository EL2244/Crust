import Sylvanite.Spec.Tokens.Forge
import Sylvanite.Proof.Impl.Tokens.Origin
import Sylvanite.Proof.Impl.Tokens.Store
import Sylvanite.Proof.Impl.Tokens.Auth
/-! What holds of the ledger of the forging game, and what a win then gives. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok
open Final hiding Bytes

/-- `m` lists the answered requests that count; `rest` tokens are charged and not yet evaluated. -/
def Counted (k : Kind) (s : Ledger) (rest : ℕ) : Prop :=
  ∃ m : List (ℕ × Bytes), (∀ i t, s.book.cnt i t = m.count (i, t)) ∧ m.length * k.outputs + rest ≤ s.charged ∧
    ∀ x ∈ m, k.tagged → x.2 ∈ s.allowed

/-- What lies behind an accepted token. -/
structure Ghost where
  r : Redeemed
  nonce : Nonce
  exp : U64
  c : Challenge
  t : Token

structure Ghost.Ok (home : ℕ × Bytes × Bytes → ℕ) (s : Ledger) (g : Ghost) : Prop where
  t : g.t.WF
  input : g.r.input = g.t.input
  nonce : g.t.nonce = bytesV g.nonce.val
  c : g.c.WF
  digest : sha256 g.c.enc = g.t.digest
  logged : g.c.enc ∈ s.challenges
  exp : g.exp.val = min g.c.end g.r.na
  kept : g.r.expires = g.exp.val
  home : g.r.home = home (g.c.kind, g.c.issuer, g.c.info)
  covered : Covered (s.stores g.r.home) g.nonce g.exp

def Spends (home : ℕ × Bytes × Bytes → ℕ) (s : Ledger) : Prop :=
  (∀ h, StoreOk (s.stores h)) ∧ ∃ G : List Ghost, G.map (·.r) = s.redeemed ∧ (∀ g ∈ G, g.Ok home s) ∧
    G.Pairwise fun g g' => g.r.home = g'.r.home → g.nonce = g'.nonce → g'.exp.val < g.exp.val

def Collides (x : Bytes × Bytes) : Prop := x.1 ≠ x.2 ∧ sha256 x.1 = sha256 x.2

theorem collides_of {s : Ledger} {a b} (ha : a ∈ s.challenges) (hb : b ∈ s.challenges) (h : Collides (a, b)) :
    Collides s.collision := by
  unfold Ledger.collision
  cases e : (s.challenges.product s.challenges).find? fun x => x.1 ≠ x.2 ∧ sha256 x.1 = sha256 x.2
  · have := List.find?_eq_none.1 e (a, b) (List.pair_mem_product.2 ⟨ha, hb⟩)
    simp only [decide_eq_true_eq] at this
    exact absurd h this
  · simpa [Collides] using List.find?_some e

/-- Double spending needs a collision. -/
theorem Spends.once {home s} (h : Spends home s) (ht : s.Twice) : Collides s.collision := by
  obtain ⟨-, G, e, ok, pw⟩ := h
  by_contra hc
  apply ht
  rw [← e, List.pairwise_map]
  refine pw.imp_of_mem fun {g g'} m m' h1 heq => ?_
  have a := ok g m
  have a' := ok g' m'
  simp only [Prod.mk.injEq, a.input, a'.input] at heq
  obtain ⟨-, e1, e2, -⟩ := Token.input_inj a.t a'.t heq.2
  have ec : g.c = g'.c := Challenge.enc_inj a.c a'.c <| by
    by_contra ne
    exact hc (collides_of a.logged a'.logged ⟨ne, by simp [a.digest, a'.digest, e2]⟩)
  have eh : g.r.home = g'.r.home := by rw [a.home, a'.home, ec]
  have en : g.nonce = g'.nonce := (Array.eq_iff _ _).2 (bytesV_inj.1 (by rw [← a.nonce, ← a'.nonce, e1]))
  have := h1 eh en
  have := a.exp
  have := a'.exp
  have := a.kept
  rw [ec] at *
  exact ⟨eh, by omega⟩

theorem length_le_of_count {α} [BEq α] [LawfulBEq α] {l m : List α} {n : ℕ} (h : ∀ x, l.count x ≤ m.count x * n) :
    l.length ≤ m.length * n := by
  have : l.Subperm (List.replicate n m).flatten := List.subperm_ext_iff.2 fun x _ => by
    simpa [List.count_flatten, mul_comm] using h x
  simpa [mul_comm] using this.length_le

theorem length_under (s : Ledger) (i ext) :
    (s.under i ext).length = s.honest.countP fun r => r.key = i ∧ r.ext = ext := by
  simp [Ledger.under, List.countP_eq_length_filter]

theorem Counted.first {k s} (h : Counted k s 0) (ho : s.Over k) :
    ∃ r ∈ s.honest, s.book.cnt r.key r.ext * k.outputs < (s.under r.key r.ext).length := by
  obtain ⟨m, h1, h2, h3⟩ := h
  by_contra hn
  have le (i ext) : (s.honest.countP fun r => r.key = i ∧ r.ext = ext) ≤ m.count (i, ext) * k.outputs := by
    by_contra c
    obtain ⟨r, hr, e⟩ := List.countP_pos_iff.1 (Nat.zero_lt_of_lt (not_le.1 c))
    simp only [decide_eq_true_eq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact hn ⟨r, hr, by rw [length_under, h1]; omega⟩
  rcases ho with ⟨i, ext, h⟩ | h | ⟨r, hr, t, h⟩
  · have := le i ext; rw [h1] at h; omega
  · have := length_le_of_count (l := s.honest.map fun r => (r.key, r.ext)) (m := m) (n := k.outputs) fun x => by
      refine le_trans (le_of_eq ?_) (le x.1 x.2)
      rw [List.count_eq_countP, List.countP_map]
      exact List.countP_congr (by simp [Prod.ext_iff])
    simp at this; omega
  · have := (List.countP_pos_iff.2 ⟨r, hr, by simp⟩).trans_le (le r.key r.ext)
    exact h (h3 _ (List.count_pos_iff.1 (Nat.pos_of_mul_pos_right this)) t)

theorem mem_under {s : Ledger} {i ext io} (h : io ∈ s.under i ext) : ∃ r ∈ s.redeemed, r.key = i ∧ r.ext = ext ∧
    io = (r.input, r.auth) ∧ i ∉ s.book.corrupt ∧ (i, ext, io.1) ∉ s.book.given := by
  simp only [Ledger.under, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨r, ⟨a, rfl, rfl⟩, rfl⟩ := h
  have := (List.pwFilter_sublist _).subset a
  simp only [List.mem_filter, decide_eq_true_eq] at this
  obtain ⟨a, b, c⟩ := this
  exact ⟨r, a, rfl, rfl, rfl, b, c⟩

theorem Counted.oneMore {Q R Leak} (S : Scheme Q R Leak) {k s} (hk : k.outputs = S.nOut) (h : Counted k s 0)
    (ho : s.Over k) : S.OneMore s.book (s.forgery k.outputs) ∧
      ∀ io ∈ (s.forgery k.outputs).2.2, ∃ r ∈ s.redeemed, r.key = (s.forgery k.outputs).1 ∧
        r.ext = (s.forgery k.outputs).2.1 ∧ io = (r.input, r.auth) := by
  obtain ⟨r0, m0, h0⟩ := h.first ho
  unfold Ledger.forgery
  cases e : s.honest.find? fun r => s.book.cnt r.key r.ext * k.outputs < (s.under r.key r.ext).length
  · simpa [h0] using List.find?_eq_none.1 e r0 m0
  · rename_i r
    have h1 : s.book.cnt r.key r.ext * k.outputs < (s.under r.key r.ext).length := by simpa using List.find?_some e
    obtain ⟨io, hio⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt h1)
    obtain ⟨_, -, -, -, -, nc, -⟩ := mem_under hio
    refine ⟨⟨nc, by simp [← hk]; omega, ?_, fun io h => ?_⟩, fun io h => ?_⟩
    · refine List.Nodup.sublist ((List.take_sublist _ _).map _) ?_
      simp only [Ledger.under, List.map_map, List.Nodup, List.pairwise_map]
      refine ((List.pairwise_pwFilter _).sublist List.filter_sublist).imp_of_mem ?_
      intro a b ha hb ne e
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      exact ne (Prod.ext (ha.2.1.trans hb.2.1.symm) (Prod.ext (ha.2.2.trans hb.2.2.symm) e))
    · obtain ⟨_, -, -, -, -, -, g⟩ := mem_under (List.mem_of_mem_take h); exact g
    · obtain ⟨x, a, b, c, d, -⟩ := mem_under (List.mem_of_mem_take h); exact ⟨x, a, b, c, d⟩

theorem tokenV_wf (t : message.Token) : (tokenV t).WF :=
  ⟨t.kind.hBounds, by simp [tokenV, bytesV], by simp [tokenV, bytesV], by simp [tokenV, bytesV],
    by simp [tokenV, bytesV]⟩

variable {𝒪 : Bytes → Block} [Hashing 𝒪] in
theorem mem_inForce (o : origin.Origin) (now : U64) {back : ℕ} (h : back ≤ 1) :
    ((originV o).challengeAt now.val back).enc ∈ inForce o now := by
  obtain ⟨x, a, b, -⟩ := val_of_spec (challenge_at_spec o now 0#u64)
  obtain ⟨y, c, d, -⟩ := val_of_spec (challenge_at_spec o now 1#u64)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with rfl | rfl <;> simp [inForce, a, b, c, d]

variable {𝒪 : Bytes → Block} [Hashing 𝒪] in
theorem claim_spec (o : origin.Origin) (field : Slice U8) (now : U64) (h : (originV o).WF) :
    ∃ r, claim o field now = some r ∧ ∀ c, r = .Ok c → ∃ t : Token, t.WF ∧ bytesV c.input.val = t.input ∧
      t.nonce = bytesV c.nonce.val ∧ (originV o).Admits t (bytesV c.info.val) now.val c.key.val c.expires.val := by
  obtain ⟨x | e, a, -⟩ := val_of_spec (read_credential_spec field)
  · obtain ⟨r, b, c⟩ := val_of_spec (origin_check_spec o x now h)
    refine ⟨r, by simp [claim, a, b], ?_⟩
    rintro c' rfl
    obtain ⟨c1, c2, c3, -, c5⟩ := c
    exact ⟨_, tokenV_wf _, c3, by rw [c5]; rfl, c2 ▸ c1⟩
  · exact ⟨.Err e, by simp [claim, a], by simp⟩

theorem Spends.same {home s book refs charged allowed} (h : Spends home s) :
    Spends home { s with book, refs, charged, allowed } := by
  obtain ⟨a, G, e, ok, pw⟩ := h
  exact ⟨a, G, e, fun g m => { ok g m with }, pw⟩

theorem Spends.update {home s} (h : Spends home s) (i : ℕ) {st : Store} (h1 : StoreOk st)
    (h2 : ∀ x t, Covered (s.stores i) x t → Covered st x t) :
    Spends home { s with stores := Function.update s.stores i st } := by
  obtain ⟨a, G, e, ok, pw⟩ := h
  refine ⟨fun j => ?_, G, e, fun g m => { ok g m with covered := ?_ }, pw⟩
  · by_cases c : j = i
    · subst c; simpa using h1
    · simpa [c] using a j
  · by_cases c : g.r.home = i
    · subst c; simpa using h2 _ _ (ok g m).covered
    · simpa [c] using (ok g m).covered

theorem Spends.log {home s} (h : Spends home s) (l : List Bytes) :
    Spends home { s with challenges := l ++ s.challenges } := by
  obtain ⟨a, G, e, ok, pw⟩ := h
  exact ⟨a, G, e, fun g m => { ok g m with logged := List.mem_append_right _ (ok g m).logged }, pw⟩

theorem Spends.add {home s s'} (h0 : Spends home s) (h : Spends home s') (he : s'.redeemed = s.redeemed) (g : Ghost)
    (hg : g.Ok home s') (hn : ∀ t, Covered (s.stores g.r.home) g.nonce t → t.val < g.exp.val)
    (hs : ∀ x : Ghost, x.Ok home s → x.Ok home s') : Spends home { s' with redeemed := g.r :: s'.redeemed } := by
  obtain ⟨-, G, e, ok, pw⟩ := h0
  refine ⟨h.1, g :: G, by simp [e, he], fun x m => ?_, .cons (fun x m e1 e2 => ?_) pw⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact { hg with }
    · exact { hs x (ok x m) with }
  · exact hn _ (e1 ▸ e2 ▸ (ok x m).covered)

end Sylvanite.Impl.Tok
