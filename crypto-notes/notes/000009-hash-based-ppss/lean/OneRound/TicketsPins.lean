import OneRound.Tickets
import OneRound.Play

/-! Cases that pin down the two-round protocol of Tickets.lean, line by line of Figure 1. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Pins.Tickets

open OneRound.Tickets

variable {X : Type} {Y : X → Type} {Server W V Key : Type} {T L B : ℕ} (O : Oracle (Value Y Server W V Key T L))

/-! ### Set-up -/

section
variable [Fintype Server] [AddCommGroup V]

/-- The key and the check value are the two halves of `H₂(s, pw)`, and each server keeps its own PRF key. -/
theorem setup_key (pw : W) (s σ k) : let r := (setup pw (s, σ)).run O
    r.1 = (O (.h₂ (s, pw))).2 ∧ (r.2 k).C = (O (.h₂ (s, pw))).1 ∧ (r.2 k).key = σ k := by
  simp [setup, h₂]

/-- A member of the set keeps `c_z = s + ∑ r_k`, for the answers on the digest of the salt and the password. -/
theorem setup_masked (pw : W) (s σ k) (z : Ticket Server T L) :
    let d : V := O (.h₁ (z, fun i => if i ∈ z.1.1 then some (O (.prf i (σ i) (.inl z))) else none, pw))
    (((setup pw (s, σ)).run O).2 k).c z =
      if k ∈ z.1.1 then some (s + ∑ i ∈ z.1.1, (show V from O (.prf i (σ i) (.inr (z, d))))) else none := by
  have (z : Ticket Server T L) : (Alg.each fun k => if k ∈ z.1.1 then some <$> prf k (σ k) (.inl z) else pure none).run O =
      fun k => if k ∈ z.1.1 then some (O (.prf k (σ k) (.inl z))) else none := by simp [Alg.run_ite, prf]
  simp only [setup, Alg.run_bind', Alg.run_each (fun z : Ticket Server T L => _), this]
  simp [h₁, h₂, prf, Alg.run_ite]

end

/-! ### Servers -/

theorem least : leastOutside ({0, 2} : Finset (Fin 4)) = some 1 ∧ leastOutside (univ : Finset (Fin 4)) = none := by decide

section
variable (k : Server) (st : Stored Server V Key T L) (marks held : Finset (Ticket Server T L)) (count : ℕ)
  (S : Sets Server T) (j : Fin L)

/-- Lines 1 and 2: on an unmarked index, named or the least one, the server sends its part with its earlier marks, marks the
ticket and remembers it in the session. The count stays. -/
theorem salt_served {asked c} (h : asked.or (leastOutside (univ.filter fun i => (S, i) ∈ marks)) = some j)
    (hc : st.c (S, j) = some c) (new : (S, j) ∉ marks) :
    (serve B k st (marks, count) held (.salt S asked)).run O =
      (some (.inl ⟨j, O (.prf k st.key (.inl (S, j))), c, st.C, univ.filter fun i => (S, i) ∈ marks⟩),
        (insert (S, j) marks, count), insert (S, j) held) := by
  simp [serve, h, hc, new, prf]

/-- A named index that is marked or has no stored value, and a set with all indices marked, are refused without a change
of state. -/
theorem salt_refused :
    ((S, j) ∈ marks ∨ st.c (S, j) = none →
      (serve B k st (marks, count) held (.salt S (some j))).run O = (none, (marks, count), held)) ∧
    ((∀ i, (S, i) ∈ marks) → (serve B k st (marks, count) held (.salt S none)).run O = (none, (marks, count), held)) := by
  refine ⟨fun h => ?_, fun h => by simp [serve, h, leastOutside]; rfl⟩
  cases e : st.c (S, j) <;> simp_all [serve]

/-- Line 4: the server answers on a ticket of the session if the count is below the cap, and counts the answer. -/
theorem digest_served (z d) : (serve B k st (marks, count) held (.digest z d)).run O =
    if z ∈ held ∧ count < B then (some (.inr (O (.prf k st.key (.inr (z, d))))), (marks, count + 1), held)
    else (none, (marks, count), held) := by
  simp only [serve]
  split_ifs <;> simp [prf]

end

/-! ### Clients -/

/-- Two parts with the indices `a` and `b` and the earlier marks `A` and `B`. -/
def two (a b : Fin 4) (A B : Finset (Fin 4)) : Bool → Option (Tickets.Part Unit 4)
  | false => some ⟨a, (), (), (), A⟩
  | true => some ⟨b, (), (), (), B⟩

/-- Line 2: the largest proposed index, or, if a server had marked it, the least index in no reply. -/
theorem pick_cases : pick (two 0 2 ∅ {0, 1}) = some 2 ∧ pick (two 0 2 {2} {1}) = some 3 ∧ pick (two 1 2 {2} {3}) = some 0 ∧
    pick (two 0 2 {2, 3} {1}) = none ∧ pick (fun _ : Bool => (none : Option (Tickets.Part Unit 4))) = none := by
  decide

section
variable (S : Sets Server T) (pw : W) (a : Agreed Server W V T L) (replies : Server → Option (Rep V L))

/-- Line 3: a new password is hashed with the salt and its digest goes to the members; a password tried before is not sent. -/
theorem digest_cases : (digest a pw).run O =
    if pw ∈ a.tried then (.failed a, fun _ => none, none)
    else (.asked ⟨a.z, a.u, a.c, a.C, pw :: a.tried⟩ pw,
      fun k => if k ∈ a.z.1.1 then some (.digest a.z (O (.h₁ (a.z, a.u, pw)))) else none, none) := by
  simp only [digest]
  split_ifs <;> simp [h₁]

/-- Line 3: the client goes on with the common `(j, c_z, C)` and the parts of the members. -/
theorem agree_equal (hT : 1 ≤ T) {parts : Server → Option (Tickets.Part V L)} {j c C}
    (h : ∀ k ∈ S.1, ∃ p, parts k = some p ∧ (p.j, p.c, p.C) = (j, c, C)) :
    agree (Y := Y) (Key := Key) S parts pw =
      digest ⟨(S, j), fun k => if k ∈ S.1 then (parts k).map (·.u) else none, c, C, []⟩ pw := by
  have ex : ∃ t : Fin L × V × V, ∀ k ∈ S.1, ∃ p, parts k = some p ∧ (p.j, p.c, p.C) = t := ⟨_, h⟩
  obtain ⟨k, hk⟩ := card_pos.1 (hT.trans_eq S.2.symm)
  obtain ⟨p, e, t⟩ := h k hk
  obtain ⟨p', e', t'⟩ := ex.choose_spec k hk
  obtain rfl := Option.some.inj (e.symm.trans e')
  simp only [agree, ex, ↓reduceDIte, ← t', t]

/-- Line 3: two members with different values, or a missing part, end the recovery with `⊥`. -/
theorem agree_unequal {parts : Server → Option (Tickets.Part V L)} {k k'} (hk : k ∈ S.1) (hk' : k' ∈ S.1)
    (h : parts k = none ∨ (parts k).map (fun p => (p.j, p.c, p.C)) ≠ (parts k').map fun p => (p.j, p.c, p.C)) :
    (agree S parts pw).run O = (.done, fun _ => none, some none) := by
  rw [agree, dite_eq_right]
  · rfl
  · rintro ⟨t, all⟩
    obtain ⟨p, e, rfl⟩ := all k hk
    obtain ⟨p', e', t'⟩ := all k' hk'
    simp [e, e', t'] at h

variable [Fintype Server] [AddCommGroup V]

/-- Line 1: the client asks the members for a salt. A finished client does nothing, and a failed one tries the new password. -/
theorem next_plain :
    (next (.fresh S) pw replies).run O = (.opened S, fun k => if k ∈ S.1 then some (.salt S none) else none, none) ∧
    (next .done pw replies).run O = (.done, fun _ => none, none) ∧
    next (Y := Y) (Key := Key) (.failed a) pw replies = digest a pw := ⟨rfl, rfl, rfl⟩

/-- Line 2: a missing part gives `⊥`, equal indices lead to line 3, and otherwise the members with another index than the
chosen one are asked again. -/
theorem next_opened {parts : Server → Option (Tickets.Part V L)} (e : ∀ k, replies k = (parts k).map .inl) :
    ((∃ k ∈ S.1, parts k = none) → (next (.opened S) pw replies).run O = (.done, fun _ => none, some none)) ∧
    ((∀ k ∈ S.1, parts k ≠ none) →
      (∀ j, (∀ k ∈ S.1, (parts k).map (·.j) = some j) →
        next (Y := Y) (Key := Key) (.opened S) pw replies = agree S parts pw) ∧
      ((∀ j, ∃ k ∈ S.1, (parts k).map (·.j) ≠ some j) →
        (pick parts = none → (next (.opened S) pw replies).run O = (.done, fun _ => none, some none)) ∧
        ∀ j, pick parts = some j → (next (.opened S) pw replies).run O = (.again S j parts,
          fun k => if k ∈ S.1 ∧ (parts k).map (·.j) ≠ some j then some (.salt S (some j)) else none, none))) := by
  have left (k) : (replies k).bind Sum.getLeft? = parts k := by rw [e]; cases parts k <;> rfl
  refine ⟨fun h => ?_, fun all => ⟨fun j h => ?_, fun h => ⟨fun p => ?_, fun j p => ?_⟩⟩⟩ <;> simp only [next, left]
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right (by simpa using all), ite_eq_left ⟨j, h⟩]
  all_goals rw [ite_eq_right (by simpa using all), ite_eq_right (by simpa using h), p]; rfl

/-- Line 3 after line 2: first parts with the chosen index are kept, and the others are replaced by the new replies. -/
theorem next_again (j first) : next (Y := Y) (Key := Key) (.again S j first) pw replies =
    agree S (fun k => if (first k).map (·.j) = some j then first k else (replies k).bind Sum.getLeft?) pw := rfl

/-- Line 5: the client subtracts the answers, hashes with the password of the digest and compares the check values. A
missing answer gives `⊥`. -/
theorem next_asked (tried : W) {r : Server → Option V} (e : ∀ k, replies k = (r k).map .inr) :
    let y := O (.h₂ (a.c - ∑ k ∈ a.z.1.1, (r k).getD 0, tried))
    (next (.asked a tried) pw replies).run O =
      if ∃ k ∈ a.z.1.1, r k = none then (.done, fun _ => none, some none)
      else if y.1 = a.C then (.done, fun _ => none, some (some y.2)) else (.failed a, fun _ => none, some none) := by
  have right (k) : (replies k).bind Sum.getRight? = r k := by rw [e]; cases r k <;> rfl
  simp only [next, right]
  split_ifs <;> simp [h₂, stop, *]

end

/-! ### The scheme and its oracle -/

/-- The adversary may query all but the PRF under a server's key, queries to `H₁` and `H₂` count, digests are the last
round, and servers start without marks and answers. -/
theorem scheme_fields [Fintype Server] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] (x p q k key y S j z d) :
    let P := scheme Y Server W V Key T L B
    (P.Public (.pub x) ∧ P.Public (.h₁ p) ∧ P.Public (.h₂ q) ∧ ¬ P.Public (.prf k key y)) ∧
    (¬ P.Counted (.pub x) ∧ P.Counted (.h₁ p) ∧ P.Counted (.h₂ q) ∧ ¬ P.Counted (.prf k key y)) ∧
    (¬ P.Last (.salt S j) ∧ P.Last (.digest z d)) ∧
    P.state = (∅, 0) ∧ P.session = ∅ ∧ P.serve = serve B ∧ P.start S = .fresh S ∧ P.shown (.digest z d) = .digest z d := by
  simp

/-- The scheme runs these parties, and the channels show all requests. -/
theorem scheme_parties [Fintype Server] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] :
    let P := scheme Y Server W V Key T L B
    P.setup = setup ∧ (∀ now pw r, P.next now pw r = next now pw) ∧ ∀ req, P.shown req = req :=
  ⟨rfl, fun _ _ _ => rfl, fun _ => rfl⟩

theorem game_fields [Fintype Server] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] [Fintype X]
    [∀ x, Fintype (Y x)] [Fintype W] {C D I : Type} [Fintype C] [Fintype D] (F : Key → Input Server V T L → Alg Y V)
    (M) (word : D ↪ W) (typed : I → D → W) : let G := game B F M C word typed
    G.M = M ∧ G.word = word ∧ G.typed = typed ∧ G.oracle = oracle F := ⟨rfl, rfl, rfl, rfl⟩

theorem oracle_values (F : Key → Input Server V T L → Alg Y V) (R : Oracle Y) (H : Hashes Server W V T L) (x p q k key y) :
    oracle F (R, H) (.pub x) = R x ∧ oracle F (R, H) (.h₁ p) = H.1 p ∧ oracle F (R, H) (.h₂ q) = H.2 q ∧
      oracle F (R, H) (.prf k key y) = (F key y).run R := ⟨rfl, rfl, rfl, rfl⟩

end OneRound.Pins.Tickets
