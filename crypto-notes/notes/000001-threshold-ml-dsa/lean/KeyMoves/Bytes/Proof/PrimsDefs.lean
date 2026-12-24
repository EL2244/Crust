import KeyMoves.Bytes.Proof.LogicLists

/-! # Strings of keys and secrets, and keys under labels -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
/-- The terms on which the relation asks nothing. -/
def Term.plain : Term T → Bool | .hash (.order _) | .seal _ | .cell .. | .pad .. | .cover .. | .cap _ | .sec _ => false | _ => true
class Easy (S : Term T → Prop) : Prop where
  of : ∀ σ : Term T, σ.plain = true → S σ
instance {S S' : Term T → Prop} [h : Easy S] : Easy fun σ => S σ ∨ S' σ := ⟨fun σ e => .inl (h.of σ e)⟩
namespace Case
variable (X : Case F) (b : Book F)
abbrev Word (w w' : Word (On T)) : Prop := X.Stays b (·.word X.G w) w'
/-- Under the label `w` the string of `k` reads as `k'`. -/
abbrev Under (k : KeyMoves.Key (On T)) (w : KeyMoves.Word (On T)) (k' : KeyMoves.Key (On T)) : Prop := X.Stays b (·.under X.G (Bytes.bits k) (X.G.H w)) k'
/-- The string of a key that a call gives, as a key on bytes. -/
abbrev own (k : KeyMoves.Key (On T)) : KeyMoves.Key (On T) := .own (X.str (.key k))
/-- The digest of a name. -/
def dig (n : ℕ) : ℕ := (X.G.word n).elim 0 fun w => X.str (.hash w)
/-- The string of a secret of the KEM. -/
def secret : KeyMoves.Key (On T) → ℕ
  | k@(.kept ..) => F.suite.secretBits (if X.G.IsSlot k then (X.raw (.sec k)).secret else (X.G.capsule k (X.raw (.cap k))).2)
  | .stray p _ c => if h : p < F.n then F.suite.secretBits (F.suite.dec (X.G.keys ⟨p, h⟩).2 (match c with | .both (.own c) .common => c | k => X.str (.cap k))) else 0
  | _ => 0
/-- Signatures on names, and the list of signed digests after them. -/
def signs : List (Place × ℕ) → List (Place × ℕ) → List ℕ × List (Place × ℕ)
  | [], signed => ([], signed)
  | (p, n) :: l, signed => let z := signs l ((p, X.dig n) :: signed); ((X.raw (.sig signed.length p (X.dig n))).sig :: z.1, z.2)
/-- The bytes that go out for the key `x` at place `i` of the stream `k`. -/
def sent (k : KeyMoves.Key (On T)) (x : KeyMoves.Key (On T)) (i : ℕ) : ℕ := if b.Has (.pad k i) then X.bits x ^^^ X.str (.pad k i) else X.str (.cover k i x)
/-- The test passes on these proofs. -/
def Pass (signed : List (Place × ℕ)) (ev : Proofs) : Need T → Prop
  | .sig K j w => ∃ x ∈ K.line j, X.G.strict signed (X.G.vkBack x.2) (X.str (.hash w)) (ev (X.str (.hash w))) = true
  | .tag k w => ev (X.str (.hash w)) = X.str (.mac k (X.G.H w))

variable {X b} {S : Term T → Prop} {u : Store F} {k k' x y : KeyMoves.Key (On T)} {w w' : KeyMoves.Word (On T)} {p n i j s d : ℕ} {K own' : Com (On T)}
@[simp] theorem dig_H : X.dig (X.G.H w) = X.str (.hash w) := by simp [dig]
theorem key_of (h : b.Has (.key k)) (f : X.Fit b) : X.Key b (X.own k) k := stays_key h f
theorem Key.bits (h : X.Key b k k') (f : X.Fine b) : Bytes.bits k = X.bits k' := by rw [← h b le_rfl f, f.key_bits]
theorem Key.has (h : X.Key b k k') (f : X.Fine b) (m : Made k') : b.Has (.key k') := by
  obtain rfl : b.key X.G (Bytes.bits k) = k' := h b le_rfl f
  exact f.key_has m
theorem stays_nonce (h : b.Has (.nonce p n)) (_f : X.Fit b) : X.Stays b (·.nonce X.G (0, X.str (.nonce p n))) (p, n) :=
  fun _ le g => by simp only [Book.nonce, g.find_of (h.up le) rfl]
theorem stays_ct (h : b.Has (.cap (.kept p K j n))) (_f : X.Fit b) :
    X.Stays b (·.ct X.G ⟨0, .own (X.str (.cap (.kept p K j n)))⟩) ⟨((K.line j).getD (0, 0)).1, .kept p K j n⟩ :=
  fun _ le g => by simp only [Book.ct, Book.via, g.find_of (h.up le) rfl, Option.bind_some, Option.getD_some]
theorem stays_base (h : b.Has (.cap k)) (_f : X.Fit b) : X.Stays b (·.base X.G k) (some (X.secret k)) := fun c le g => by
  obtain ⟨⟨p, K, j, n, rfl⟩, s⟩ := g.shape _ (h.up le)
  simp only [Book.base, secret]
  split
  · next e => rw [g.toFit.got_eq (s e)]; rfl
  · rw [g.toFit.got_eq (h.up le)]; rfl
/-- A ciphertext that reads as a kept one was made by an honest place. -/
theorem has_cap {c c' : Ct (On T)} (h : X.Stays b (·.ct X.G c) c') (f : X.Fine b) (e : c'.secret = .kept p K j n) :
    b.Has (.cap c'.secret) ∧ c = ⟨0, .own (X.str (.cap c'.secret))⟩ ∧ c'.target = ((K.line j).getD (0, 0)).1 := by
  have : b.ct X.G c = c' := h b le_rfl f
  rcases Fine.ct_cases (X := X) (b := b) c with a | ⟨d, p', K', j', n', rfl, a, a'⟩
  · rw [← this, a] at e; cases e
  · rw [a'] at this; subst this; cases e
    exact ⟨f.find_has a, by rw [f.find_str a], rfl⟩
/-- A ciphertext in a message reads as a kept one or as its string. -/
theorem ct_forms {c' : Ct (On T)} (h : X.Stays b (·.ct X.G ⟨0, .own s⟩) c') (f : X.Fine b) : c' = ⟨F.n, junk (.own s)⟩ ∨
    ∃ q K j n, c' = ⟨((K.line j).getD (0, 0)).1, .kept q K j n⟩ ∧ b.Has (.cap (.kept q K j n)) ∧ s = X.str (.cap (.kept q K j n)) := by
  rw [← h b le_rfl f]
  rcases Fine.ct_cases (X := X) (b := b) ⟨0, .own s⟩ with a | ⟨d, p', K', j', n', e, a, a'⟩
  · exact .inl a
  · cases e; exact .inr ⟨_, _, _, _, a', f.find_has a, (f.find_str a).symm⟩
theorem stays_open {c' : Ct (On T)} (h : X.Stays b (·.ct X.G ⟨0, .own s⟩) c') (f : X.Fine b) (hp : p < F.n) :
    X.Stays b (·.base X.G (c'.open p)) (some (X.secret (c'.open p))) := by
  rcases ct_forms h f with rfl | ⟨q, K, j, n, rfl, a, -⟩
  · intro c _ _
    simp only [Ct.open, if_neg hp.ne', Book.base, secret, dif_pos hp, junk, Option.map_some]
  · unfold Ct.open
    split
    · exact stays_base a f.toFit
    · intro c le g
      simp only [Book.base, secret, dif_pos hp, g.toFit.got_eq (a.up le), Option.map_some]; rfl
theorem under_plain (h : X.Key b k k') (a : X.G.aim (X.G.H w) = none) (e : X.G.paired (X.G.H w) = false) : X.Under b k w k' :=
  fun c le g => by simp only [Book.under, a, e, Bool.false_eq_true, if_false]; exact h c le g
theorem under_base (h : X.Stays b (·.base X.G k') (some s)) (a : X.G.aim (X.G.H w) = some k') : X.Under b (.own s) w k' :=
  fun c le g => by simp only [Book.under, a, Bytes.bits]; exact if_pos (h c le g)
theorem under_common (a : X.G.aim (X.G.H w) = some .common) : X.Under b (.own s) w (.own s) :=
  fun c _ _ => by simp only [Book.under, a, Bytes.bits]; exact if_neg nofun
theorem under_guess (a : X.G.aim (X.G.H w) = some k') (e : X.G.IsSlot k') (g : (k', s) ∈ X.guess) : X.Under b (.own s) w (.own s) := fun c _ f => by
  simp only [Book.under, a, Bytes.bits]
  refine if_neg fun h => f.guess _ g ?_
  cases k' <;> try exact e.elim
  simp only [Book.base, if_pos e, Option.map_eq_some_iff] at h
  obtain ⟨r, a, h⟩ := h
  rwa [f.got _ r a] at h
theorem under_pair (m : X.G.Mates x y) (hx : b.Has (.key x)) (hy : b.Has (.key y)) (_f : X.Fit b) (a : X.G.aim (X.G.H w) = none)
    (e : X.G.paired (X.G.H w) = true) : X.Under b (.own (X.str (.key x) ^^^ X.str (.key y))) w (.both x y) := fun c le g => by
  simp only [Book.under, a, e, if_true, Bytes.bits, g.sum_iff.2 ⟨x, y, rfl, m, hx.up le, hy.up le, rfl⟩, Option.getD_some]
theorem under_zero (h : 0 ∈ X.lost) (a : X.G.aim (X.G.H w) = none) (e : X.G.paired (X.G.H w) = true) : X.Under b (.own 0) w (.own 0) := fun c le g => by
  simp only [Book.under, a, e, if_true, Bytes.bits, stays_lost h c le g, Option.getD_none]
end Case

end KeyMoves.Bytes
