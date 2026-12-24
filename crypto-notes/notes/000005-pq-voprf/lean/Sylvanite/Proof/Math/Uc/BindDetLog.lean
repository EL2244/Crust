import Sylvanite.Proof.Math.Uc.BindDefs
/-! What a log without late digests determines. -/
namespace Sylvanite.Final.Uc.Bind
open Function (partialInv)
open Nizk Consts Seeding Suite
open _root_.Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}
  {L L' : TLog C c k}

/-- The digests that a log mentions or holds. -/
def ment (L : TLog C c k) : List Digest := L.flatMap fun e => refs e.1 ++ (out e).toList

theorem ment_mono (h : L ⊆ L') : ment L ⊆ ment L' := fun _ hd => by
  obtain ⟨e, he, h'⟩ := List.mem_flatMap.1 hd
  exact List.mem_flatMap.2 ⟨e, h he, h'⟩

theorem ment_ref {e d} (he : e ∈ L) (h : d ∈ refs e.1) : d ∈ ment L :=
  List.mem_flatMap.2 ⟨e, he, List.mem_append_left _ h⟩

theorem ment_out {e d} (he : e ∈ L) (h : out e = some d) : d ∈ ment L :=
  List.mem_flatMap.2 ⟨e, he, List.mem_append_right _ (by simp [h])⟩

theorem Late.mono (h : L <:+ L') (hl : Late L) : Late L' := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact hl
  | cons e t ih => exact .inl ih

theorem early (h : L <:+ L') (hl : ¬ Late L') {e d} (he : e ∈ L') (ho : out e = some d)
    (hd : d ∈ ment L) : e ∈ L := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact he
  | cons e' t ih =>
    rcases List.mem_cons.1 he with rfl | he
    · exact absurd (.inr ⟨d, ho, List.mem_append_right _
        (ment_mono (List.subset_append_right _ _) hd)⟩) hl
    · exact ih (fun h => hl (.inl h)) he

theorem out_inj (hl : ¬ Late L) {e e' d} (he : e ∈ L) (he' : e' ∈ L) (ho : out e = some d)
    (ho' : out e' = some d) : e = e' := by
  induction L with
  | nil => cases he
  | cons a L ih =>
    have late : ∀ x ∈ L, out x = some d → out a = some d → False := fun x hx h1 h2 =>
      hl (.inr ⟨d, h2, List.mem_append_right _ (ment_out hx h1)⟩)
    rcases List.mem_cons.1 he with rfl | h1 <;> rcases List.mem_cons.1 he' with h2 | h2
    · exact h2.symm
    · exact (late _ h2 ho' ho).elim
    · exact (late _ h1 ho (h2 ▸ ho')).elim
    · exact ih (fun h => hl (.inl h)) h1 h2

theorem mem_ent {q d} : (q, d) ∈ ent L ↔ ∃ e ∈ L, e.1 = q ∧ kept q ∧ out e = some d := by
  simp only [ent, List.mem_filterMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  split_ifs with h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq]
    exact ⟨fun ⟨_, a, b, c⟩ => ⟨b, b ▸ h, c ▸ a⟩, fun ⟨a, _, b⟩ => ⟨_, b, a, rfl⟩⟩
  · exact ⟨nofun, fun ⟨a, b, _⟩ => absurd (a ▸ b) h⟩

theorem of_pre {α} {d} {f : ZQ C c k → Option α} {a} (h : (ent L).pre d f = some a) :
    ∃ e ∈ L, out e = some d ∧ f e.1 = some a := by
  obtain ⟨⟨q, d'⟩, he, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨e, he', rfl, -, ho⟩ := mem_ent.1 he
  split_ifs at h with e
  exact ⟨_, he', e ▸ ho, h⟩

theorem pre_eq (hl : ¬ Late L) {α} {e d} (f : ZQ C c k → Option α) (he : e ∈ L) (hk : kept e.1)
    (ho : out e = some d) : (ent L).pre d f = f e.1 := by
  cases h : (ent L).pre d f with
  | some a =>
    obtain ⟨e', he', ho', h⟩ := of_pre h
    rw [← h, out_inj hl he he' ho ho']
  | none =>
    have := List.findSome?_eq_none_iff.1 h (e.1, d) (mem_ent.2 ⟨e, he, rfl, hk, ho⟩)
    simpa using this.symm

/-- The log holds the three hashes from a key and its proof to the id. -/
def Chain (L : TLog C c k) (kid : Digest) (pk : PubKey C.hashes)
    (π : (proofs C.hashes c k).pk.Proof) : Prop :=
  ∃ d d' : Digest, ⟨.inr (.kid0 d d'), kid⟩ ∈ L ∧ ⟨.inr (.kid1 pk), d⟩ ∈ L ∧ ⟨.inr (.kid2 π), d'⟩ ∈ L

theorem Chain.mono (h : L ⊆ L') {kid pk π} : Chain L kid pk π → Chain L' kid pk π :=
  fun ⟨d, d', a, b, c⟩ => ⟨d, d', h a, h b, h c⟩

theorem Chain.ment {kid pk π} (h : Chain L kid pk π) : kid ∈ ment L :=
  let ⟨_, _, a, _⟩ := h; ment_out a rfl

theorem Chain.early (h : L <:+ L') (hl : ¬ Late L') {kid pk π} (hc : Chain L' kid pk π)
    (hk : kid ∈ Bind.ment L) : Chain L kid pk π := by
  obtain ⟨d, d', a, b, e⟩ := hc
  have a' := Bind.early h hl a rfl hk
  exact ⟨d, d', a', Bind.early h hl b rfl (ment_ref a' (by simp [refs])),
    Bind.early h hl e rfl (ment_ref a' (by simp [refs]))⟩

theorem Chain.key (hl : ¬ Late L) {kid pk π} (h : Chain L kid pk π) :
    (ent L).key kid = some (pk, π) := by
  obtain ⟨d, d', a, b, e⟩ := h
  simp only [Entries.key, pre_eq hl _ a rfl rfl, pre_eq hl _ b rfl rfl, pre_eq hl _ e rfl rfl,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rfl

theorem Chain.unique (hl : ¬ Late L) {kid pk π pk' π'} (h : Chain L kid pk π)
    (h' : Chain L kid pk' π') : pk = pk' ∧ π = π' := by
  simpa using (h.key hl).symm.trans (h'.key hl)

theorem chain_of_key {kid pk π} (h : (ent L).key kid = some (pk, π)) : Chain L kid pk π := by
  simp only [Entries.key, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨⟨d, d'⟩, h0, _, h1, _, h2, rfl, rfl⟩ := h
  obtain ⟨⟨q, r⟩, a, a1, a2⟩ := of_pre h0
  obtain ⟨⟨q', r'⟩, b, b1, b2⟩ := of_pre h1
  obtain ⟨⟨q'', r''⟩, e, e1, e2⟩ := of_pre h2
  dsimp only at a2 b2 e2
  split at a2 <;> cases a2
  split at b2 <;> cases b2
  split at e2 <;> cases e2
  cases a1; cases b1; cases e1
  exact ⟨_, _, a, b, e⟩

/-! ### Leaves -/

/-- The hash calls of key proofs. -/
abbrev PH (C : Consts P) (k : KeyCfg P) := Nizk.HQ (PubKey C.hashes)
  (TailB.Msg (ZMod P.q) (k.k + k.l) k.η (k.J + 0) k.ρ k.dq)
  (Leaf (ZMod P.q) (TailB.Row k.nr k.ρ k.nb) k.η) Digest

def ph (q : PH C k) (d : Digest) : Σ q, ZR C c k q := ⟨.inl (.inr (.inr (.inl q))), d⟩

/-- `H` is the table of these calls in the log. -/
def Tab (L : TLog C c k) (H : PH C k → Option Digest) : Prop := ∀ q d, H q = some d ↔ ph q d ∈ L

variable {H : PH C k → Option Digest}

theorem Tab.inj (h : Tab L H) (hl : ¬ Late L) : HTab.Inj H := fun q q' d a b => by
  have := congrArg Sigma.fst (out_inj hl ((h _ _).1 a) ((h _ _).1 b) rfl rfl)
  exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj this)))

theorem leaf_sound (h : Tab L H) {i rt v} : ∀ n j d, 1 ≤ j →
    Merkle.Path (fun j a b => H (.node j a b)) j d rt → (ent L).leaf i n j d = some v →
    ∃ d', H (.leaf (j * 2 ^ n + i % 2 ^ n) v) = some d' ∧
      Merkle.Path (fun j a b => H (.node j a b)) (j * 2 ^ n + i % 2 ^ n) d' rt
  | 0, j, d, _, p, e => by
    obtain ⟨⟨q, r⟩, a, a1, a2⟩ := of_pre e
    dsimp only at a2
    split at a2
    · split_ifs at a2 with hj
      cases a2; cases a1; subst hj
      exact ⟨_, by simpa [Nat.mod_one] using (h _ _).2 a, by simpa [Nat.mod_one] using p⟩
    · cases a2
  | n + 1, j, d, hj, p, e => by
    simp only [Entries.leaf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨x, y⟩, e0, e⟩ := e
    obtain ⟨⟨q, r⟩, a, a1, a2⟩ := of_pre e0
    dsimp only at a2 e
    split at a2
    swap; · cases a2
    split_ifs at a2 with hq
    cases a2; cases a1
    have hn := (h (.node j _ _) _).2 (by subst hq; exact a)
    have := Nat.mod_pow_succ (x := i) (b := 2) (k := n)
    split_ifs at e with hb
    · have r := leaf_sound h n _ _ (by omega) (.right hj hn p) e
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
      rwa [show j * 2 ^ (n + 1) + i % 2 ^ (n + 1) = (2 * j + 1) * 2 ^ n + i % 2 ^ n by
        rw [this, hb]; ring]
    · have r := leaf_sound h n _ _ (by omega) (.left hj hn p) e
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
      rwa [show j * 2 ^ (n + 1) + i % 2 ^ (n + 1) = 2 * j * 2 ^ n + i % 2 ^ n by
        rw [this, show i / 2 ^ n % 2 = 0 by omega]; ring]

theorem leaf_complete (h : Tab L H) (hl : ¬ Late L) {i rt v} {N : ℕ} {d₀}
    (h₀ : H (.leaf (2 ^ N + i) v) = some d₀) (hi : i < 2 ^ N)
    (p : Merkle.Path (fun j a b => H (.node j a b)) (2 ^ N + i) d₀ rt) :
    (ent L).leaf i N 1 rt = some v := by
  have key : ∀ n ≤ N, ∃ d, Merkle.Path (fun j a b => H (.node j a b)) ((2 ^ N + i) / 2 ^ n) d rt ∧
      (ent L).leaf i n ((2 ^ N + i) / 2 ^ n) d = some v := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨d₀, by simpa using p, ?_⟩
      rw [Entries.leaf, pre_eq hl _ ((h _ _).1 h₀) rfl rfl]; simp [ph]
    | succ n ih =>
      obtain ⟨d, p, e⟩ := ih (by omega)
      obtain ⟨m, rfl⟩ : ∃ m, N = n + 1 + m := ⟨N - (n + 1), by omega⟩
      have e1 : (2 ^ (n + 1 + m) + i) / 2 ^ n = i / 2 ^ n + 2 * 2 ^ m := by
        rw [show 2 ^ (n + 1 + m) = 2 ^ n * (2 * 2 ^ m) by ring, add_comm,
          Nat.add_mul_div_left _ _ (by positivity)]
      have e2 : (2 ^ (n + 1 + m) + i) / 2 ^ (n + 1) = (i / 2 ^ n + 2 * 2 ^ m) / 2 := by
        rw [pow_succ 2 n, ← Nat.div_div_eq_div_mul, e1]
      rw [e1] at p e
      rw [e2]
      have : 0 < 2 ^ m := by positivity
      have hb := Nat.testBit_eq_decide_div_mod_eq (x := i) (i := n)
      generalize i / 2 ^ n = z at *
      obtain ⟨h1, -⟩ | ⟨-, s, d', hp, p'⟩ := p.inv
      · omega
      refine ⟨d', p', ?_⟩
      unfold Merkle.parent at hp
      split_ifs at hp with hpar
      · rw [Entries.leaf, pre_eq hl _ ((h _ _).1 hp) rfl rfl]
        simp only [ph, if_true, Option.bind_eq_bind, Option.bind_some]
        rw [if_neg (by rw [hb]; simp; omega)]
        convert e using 2; omega
      · rw [Entries.leaf, pre_eq hl _ ((h _ _).1 hp) rfl rfl]
        simp only [ph, if_true, Option.bind_eq_bind, Option.bind_some]
        rw [if_pos (by rw [hb]; simp; omega)]
        convert e using 2; omega
  obtain ⟨d, p, e⟩ := key N le_rfl
  rw [show (2 ^ N + i) / 2 ^ N = 1 by
    rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hi]] at p e
  obtain ⟨-, rfl⟩ | ⟨h2, -⟩ := p.inv
  exacts [e, by omega]

theorem leaf_eq (h : Tab L H) (hl : ¬ Late L) {N i rt} (hi : i < 2 ^ N) :
    (ent L).leaf i N 1 rt = committedIn H N rt i := by
  cases e : (ent L).leaf i N 1 rt with
  | some v =>
    have := leaf_sound h N 1 rt le_rfl (.top _) e
    rw [one_mul, Nat.mod_eq_of_lt hi] at this
    exact (committedIn_eq (h.inj hl) this).symm
  | none =>
    rw [committedIn, dif_neg]
    rintro ⟨v, d, a, p⟩
    rw [leaf_complete h hl a hi p] at e; cases e

end Sylvanite.Final.Uc.Bind
