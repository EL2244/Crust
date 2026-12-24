import Sylvanite.Proof.Impl.NizkDecsDefs
import Sylvanite.Proof.Math.Nizk.Wire
/-! The verifier on words, for messages at fixed word offsets. -/
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]
namespace Sylvanite.Impl
open Nizk Hash

/-- A successful parse consumes exactly `n` words. -/
def Sized {α : Type} (p : Parser α) (n : ℕ) : Prop :=
  ∀ ws a rest, p ws = some (a, rest) → n ≤ ws.length ∧ rest = ws.drop n

theorem Sized.map {α β : Type} {p : Parser α} {n} (h : Sized p n) (f : α → β) :
    Sized (fun ws => (p ws).map fun o => (f o.1, o.2)) n := by
  intro ws a rest e
  obtain ⟨⟨a', r'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  cases e2; exact h _ _ _ e1

theorem Sized.map' {α β : Type} {p : Parser α} {n} (h : Sized p n) (f : α × List Word → β) :
    Sized (fun ws => (p ws).map fun o => (f o, o.2)) n := by
  intro ws a rest e
  obtain ⟨⟨a', r'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  cases e2; exact h _ _ _ e1

theorem sized_section (bits n bound : ℕ) : Sized (section_ bits n bound) (packedWords bits n) := by
  intro ws a rest e
  obtain ⟨v, e1, e2⟩ := Option.map_eq_some_iff.1 e
  cases e2
  refine ⟨?_, rfl⟩
  unfold unpack at e1
  simp only at e1
  split at e1
  · rename_i h; have := h.1; simp at this; omega
  · cases e1

theorem sized_secF (q bits n : ℕ) : Sized (secF q bits n) (packedWords bits n) := Sized.map (sized_section bits n q) _
theorem sized_secM (q bits a b : ℕ) : Sized (secM q bits a b) (packedWords bits (a * b)) :=
  Sized.map (sized_secF q bits (a * b)) fun o i j => o (finProdFinEquiv (i, j))
theorem sized_secZ (q zb J : ℕ) : Sized (secZ q zb J) (packedWords zb J) :=
  Sized.map (sized_section zb J (2 ^ zb)) fun o (i : Fin J) => (((((o.getD i 0 : ℕ) : ℤ) - 2 ^ (zb - 1) : ℤ)) : ZMod q)
theorem sized_decZ (q : ℕ) {J₀ J₁ : ℕ} (zb₀ zb₁ : ℕ) :
    Sized (decZ q (J₀ := J₀) (J₁ := J₁) zb₀ zb₁) (packedWords zb₀ J₀ + packedWords zb₁ J₁) := by
  intro ws a rest e
  obtain ⟨⟨a0, r0⟩, e0, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨a1, r1⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  cases e2
  obtain ⟨h0, rfl⟩ := sized_secZ _ _ _ _ _ _ e0
  obtain ⟨h1, rfl⟩ := sized_secZ _ _ _ _ _ _ e1
  simp only [List.length_drop, List.drop_drop] at h1 ⊢
  exact ⟨by omega, trivial⟩

/-- The chain of hash states for the sections between the offsets `off`. -/
def chainH (dom : ℕ) (ws : List Word) (off : ℕ → ℕ) (h₁ : Digest) : ℕ → Digest
  | 0 => h₁
  | i + 1 => hAbs dom i (chainH dom ws off h₁ i) ((ws.drop (off i)).take (off (i + 1) - off i))

variable {St Wit Coins Msg Leaf Part : Type} {B : ℕ} (c : Codec St Msg Leaf Part) {off len : ℕ → ℕ} {n : ℕ}

theorem decMsgs_off (hoff : ∀ i < n, off (i + 1) = off i + len i) (hsz : ∀ i < n, Sized (c.decMsg i) (len i))
    (ws : List Word) (r i : ℕ) (hr : i + r = n) (hi : off i ≤ ws.length) (ms rest) :
    c.decMsgs i r (ws.drop (off i)) = some (ms, rest) ↔ off n ≤ ws.length ∧ rest = ws.drop (off n) ∧
      ms.length = r ∧ ∀ j < r, (c.decMsg (i + j) (ws.drop (off (i + j)))).map (·.1) = ms[j]? := by
  induction r generalizing i ms with
  | zero =>
    obtain rfl : i = n := by omega
    simp only [Codec.decMsgs, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; simp [hi]
    · rintro ⟨_, rfl, h, _⟩; exact ⟨(List.length_eq_zero_iff.1 h).symm, rfl⟩
  | succ r ih =>
    have key : ∀ m r', c.decMsg i (ws.drop (off i)) = some (m, r') →
        off (i + 1) ≤ ws.length ∧ r' = ws.drop (off (i + 1)) := fun m r' e => by
      obtain ⟨h1, rfl⟩ := hsz i (by omega) _ _ _ e
      rw [hoff i (by omega), List.drop_drop]
      exact ⟨by simp at h1; omega, rfl⟩
    simp only [Codec.decMsgs, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨m, r'⟩, e, ⟨ms', r''⟩, e', rfl, rfl⟩
      obtain ⟨h1, rfl⟩ := key _ _ e
      obtain ⟨a, b, l, d⟩ := (ih (i + 1) (by omega) h1 ms').1 e'
      refine ⟨a, b, by simp [l], fun j hj => ?_⟩
      cases j with
      | zero => simp [e]
      | succ j => simpa [add_assoc, add_comm 1 j] using d j (by omega)
    · rintro ⟨a, b, l, d⟩
      obtain _ | ⟨m, ms'⟩ := ms
      · simp at l
      have d0 := d 0 (by omega)
      obtain ⟨⟨m', r'⟩, e, e2⟩ := Option.map_eq_some_iff.1 d0
      obtain rfl : m' = m := e2
      obtain ⟨h1, rfl⟩ := key _ _ e
      refine ⟨_, e, ⟨ms', rest⟩, (ih (i + 1) (by omega) h1 ms').2 ⟨a, b, by simpa using l, fun j hj => ?_⟩, rfl, rfl⟩
      simpa [add_assoc, add_comm 1 j] using d (j + 1) (by omega)

theorem replay_off (hmsg : ∀ i, Parses (c.decMsg i) (c.msg i)) (hoff : ∀ i < n, off (i + 1) = off i + len i)
    (hsz : ∀ i < n, Sized (c.decMsg i) (len i)) (hn : n < 2 ^ 32) (hB : B ≤ 2 ^ 64) (ws : List Word) (h₁ : Digest)
    (ms : List Msg) (i : ℕ) (hr : i + ms.length = n)
    (d : ∀ j < ms.length, (c.decMsg (i + j) (ws.drop (off (i + j)))).map (·.1) = ms[j]?) :
    Iop.replay (m := Id) (c.oracle B hashFn) (chainH c.dom ws off h₁ i)
      ((List.range i).map fun j => rawChal c.dom B j (chainH c.dom ws off h₁ j)) ms =
      (chainH c.dom ws off h₁ n, (List.range n).map fun j => rawChal c.dom B j (chainH c.dom ws off h₁ j)) := by
  induction ms generalizing i with
  | nil => obtain rfl : i = n := by simpa using hr
           rfl
  | cons m ms ih =>
    simp only [List.length_cons] at hr d
    rw [replay_cons c _ _ _ _ (by simp; omega) hB]
    obtain ⟨⟨m', r'⟩, e, e2⟩ := Option.map_eq_some_iff.1 (d 0 (by omega))
    obtain rfl : m' = m := e2
    obtain ⟨h1, hr'⟩ := hsz i (by omega) _ _ _ e
    obtain ⟨s, es, hs⟩ := (hmsg i _ _ _).1 e
    have : s = (ws.drop (off i)).take (off (i + 1) - off i) := by
      have hl := congrArg List.length hs
      rw [hr'] at hl
      simp only [add_zero, List.length_append, List.length_drop] at hl h1
      rw [hoff i (by omega), add_zero] at *
      rw [hs, List.take_left' (by omega)]
    simp only [List.length_map, List.length_range]
    rw [oracle_absorb c.toWire _ (by omega) es, this]
    have := ih (i + 1) (by omega) fun j hj => by simpa [add_assoc, add_comm 1 j] using d (j + 1) (by omega)
    rw [List.range_succ, List.map_append] at this
    exact this

variable (P : Iop St Wit Coins Msg Part Leaf (Raw B))

theorem verify_off {g l lp : ℕ} (hN : P.logN ≤ 16) (hB : B ≤ 2 ^ 64) (hg : P.grind = Raw.grind g)
    (hpos : P.pos = Raw.pos g P.logN l) (hmsg : ∀ i, Parses (c.decMsg i) (c.msg i)) (hc : c.n = n) (hP : P.n = n)
    (h6 : off 0 = num(digestWords)) (hoff : ∀ i < n, off (i + 1) = off i + len i) (hsz : ∀ i < n, Sized (c.decMsg i) (len i))
    (hp : Sized c.decParts lp) (hn : n < 2 ^ 32) (st : St) (ws : List Word) {H : ℕ → Digest} {xs}
    (hH : H = chainH c.dom ws off (hRoot c.dom ((c.oracle B hashFn).hash (.init st)) (rootOf ws)))
    (hx : xs = (List.range n).map fun j => rawChal c.dom B j (H j)) :
    c.verify P hashFn st ws = true ↔ off n + 1 + lp ≤ ws.length ∧ ∃ ms parts S,
      ms.length = n ∧ (∀ i < n, (c.decMsg i (ws.drop (off i))).map (·.1) = ms[i]?) ∧
      (ws.getD (off n) 0).toNat < 2 ^ 32 ∧ (c.decParts (ws.drop (off n + 1))).map (·.1) = some parts ∧
      num(digestWords) ∣ (ws.drop (off n + 1 + lp)).length ∧
      (rawQuery c.dom B (H n) (ws.getD (off n) 0).toNat).pos g P.logN l = some S ∧ parts.length = S.length ∧
      Merkle.root (m := Id) (hNode c.dom) P.logN ((S.zip parts).map fun ip =>
        (ip.1, hLeaf c.dom (2 ^ P.logN + ip.1) (c.leaf (P.derive st ms xs ip.1 ip.2))))
        (digests (ws.drop (off n + 1 + lp))) = some (rootOf ws) ∧
      P.check st ms xs = true := by
  have mono : ∀ i ≤ n, 6 ≤ off i := fun i hi => by
    induction i with
    | zero => omega
    | succ i ih => rw [hoff i (by omega)]; have := ih (by omega); omega
  have rep : ∀ ms : List Msg, ms.length = n → (∀ i < n, (c.decMsg i (ws.drop (off i))).map (·.1) = ms[i]?) →
      Iop.replay (m := Id) (c.oracle B hashFn)
        (hRoot c.dom ((c.oracle B hashFn).hash (.init st)) (rootOf ws)) [] ms = (H n, xs) := fun ms l d => by
    subst hx hH
    exact replay_off c hmsg hoff hsz hn hB ws _ ms 0 (by omega) (by simpa [l] using d)
  have D := fun h => decMsgs_off c hoff hsz ws n 0 (by omega) h
  rw [h6] at D
  rw [verify_iff c P hN hB hg hpos, hc, hP]
  constructor
  · rintro ⟨h, ms, nonce, rest, parts, sw, S, h', xs', e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
    obtain ⟨a, b, l, d⟩ := (D h _ _).1 e1
    simp only [zero_add] at d
    have hlt : off n < ws.length := by
      by_contra hh; rw [List.drop_eq_nil_of_le (by omega)] at b; cases b
    rw [List.drop_eq_getElem_cons hlt] at b
    obtain ⟨rfl, rfl⟩ := List.cons.inj b
    obtain ⟨s1, rfl⟩ := hp _ _ _ e3
    rw [rep ms l d] at e5
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e5
    rw [List.drop_drop] at e4 e9
    have hg' : ws.getD (off n) 0 = ws[off n] := by simp [hlt]
    rw [hg']
    exact ⟨by simp at s1; omega, ms, parts, S, l, d, e2, by rw [e3]; rfl, e4, e6, e8, e9, e10⟩
  · rintro ⟨h, ms, parts, S, l, d, e2, e3, e4, e6, e8, e9, e10⟩
    have hlt : off n < ws.length := by omega
    have hg' : ws.getD (off n) 0 = ws[off n] := by simp [hlt]
    rw [hg'] at e2 e6
    obtain ⟨⟨p', sw⟩, e3', rfl⟩ := Option.map_eq_some_iff.1 e3
    obtain ⟨s1, rfl⟩ := hp _ _ _ e3'
    have h0 : num(digestWords) ≤ ws.length := by have := mono n le_rfl; omega
    rw [← List.drop_drop (j := off n + 1)] at e4 e9
    exact ⟨h0, ms, _, _, _, _, S, _, _, (D h0 _ _).2
      ⟨hlt.le, (List.drop_eq_getElem_cons hlt).symm, l, by simpa using d⟩, e2, e3', e4, rep ms l d, e6, l, e8, e9, e10⟩

end Sylvanite.Impl
