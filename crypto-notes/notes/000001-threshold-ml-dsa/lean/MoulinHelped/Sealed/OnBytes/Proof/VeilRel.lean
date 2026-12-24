import MoulinHelped.Sealed.OnBytes.Proof.VeilAlg
/-! # From pads to strings: the relation between the game with pads and the host between -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Veil
open Classical Finset Function Common Common.Hop MoulinMajority MoulinMajority.Linking.Guess MoulinHelped.Sessions
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

abbrev Tb (G : Setup) := Tab (Below G)
def padCell (T : Tb G) (v : Dig) (p : Party G × Party G) : Option Lane := T (.inl (.pad v p))
def laneCell (T : Tb G) (rid : Dig) (p : Party G × Party G) : Option Lane := T (.inl (.lane rid p))
def stringCell (T : Tb G) (v : Dig) (j : Party G) : Option Lane := T (.inl (.string v j))
def spareCell (T : Tb G) (v : Dig) (j : Party G) : Option Lane := T (.inl (.spare v j j))
/-- The pad of j from its honest partners, as the table holds it. -/
def padIn (T : Tb G) (v : Dig) (S : Finset (Party G)) (j : Party G) : Vals := ∑ k ∈ rest S j, sgn j k ((padCell T v (pairOf j k)).getD 0)
/-- What party j sent first on the context v is its message under its pad, but at its own places, where a spare cell holds these values. -/
structure Said (T T' : Tb G) (t : Mid G) (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (j : Party G) (y w : Vals) : Prop where
  full : ∀ k ∈ rest S j, (padCell T v (pairOf j k)).isSome
  fits : ∀ c < 2 ^ 21, (w c).1 = ((y + padIn T v S j) c).1 ∧ (¬ (own ∧ Owns S n j c) → (w c).2 = ((y + padIn T v S j) c).2)
  spare : ¬ t.Closed v S → ∃ h, spareCell T' v j = some h ∧ ∀ c, own → Owns S n j c → (nth h c).2 = ((y + padIn T v S j) c).2
structure Rel (s : Mid G) (T : Tb G) (t : Mid G) (T' : Tb G) : Prop where
  state : s = reset s t
  uses : s.uses = t.uses
  named : s.named = t.named
  keys : ∀ k, (s.spoke.lookup k).isSome = (t.spoke.lookup k).isSome
  plain : Agree Plain T T'
  one : ∀ a ∈ t.uses, ∀ b ∈ t.uses, a.1 = b.1 → a.2 = b.2
  owner : ∀ rid v, t.named.lookup rid = some v → (v, .inl rid) ∈ t.uses
  dep : ∀ v rid, (v, .inl rid) ∈ t.uses → (t.named.lookup rid).isSome ∧
    ∀ p, padCell T v p = if t.named.lookup rid = some v then laneCell T' rid p else padCell T' v p
  free : ∀ v, (∀ x, (v, x) ∉ t.uses) → ∀ p, padCell T v p = none ∧ padCell T' v p = none
  lanes : ∀ rid, t.named.lookup rid = none → ∀ p, laneCell T' rid p = none
  spoken : ∀ v j, (t.spoke.lookup (v, j)).isSome → ∃ S n own, (v, .inr (S, n, own)) ∈ t.uses ∧ j ∈ S \ G.corrupt
  unspoken : ∀ v j, t.spoke.lookup (v, j) = none → stringCell T' v j = none ∧ spareCell T' v j = none
  round : ∀ v S n own, (v, .inr (S, n, own)) ∈ t.uses → n.1 ≤ 2 ^ 21 ∧ n.2 ≤ 2 ^ 21 ∧
    (∀ a b, t.spoke.lookup (v, a) = none → t.spoke.lookup (v, b) = none → padCell T v (pairOf a b) = none) ∧
    ∀ j y w, t.spoke.lookup (v, j) = some (y, w) → Said T T' t v S n own j y w
variable {s t : Mid G} {T T' U U' : Tb G}
theorem Said.grow {v S n own j y w} (h : Said T T' t v S n own j y w) (e : ∀ k ∈ rest S j, padCell U v (pairOf j k) = padCell T v (pairOf j k))
    {t' : Mid G} (e' : ¬ t'.Closed v S → ¬ t.Closed v S ∧ spareCell U' v j = spareCell T' v j) : Said U U' t' v S n own j y w := by
  have p : padIn U v S j = padIn T v S j := sum_congr rfl fun k m => by rw [e k m]
  refine ⟨fun k m => by rw [e k m]; exact h.full k m, by rw [p]; exact h.fits, fun c => ?_⟩
  rw [(e' c).2, p]; exact h.spare (e' c).1
/-- Calls that read plain cells alone keep the relation. -/
theorem Rel.grow (h : Rel s T t T') (a : Agree Plain U U') (g : Grew Plain T U) (g' : Grew Plain T' U') (r : Mid G) : Rel (reset s r) U (reset t r) U' := by
  have p (v p) : padCell U v p = padCell T v p := g _ id
  have p' (v p) : padCell U' v p = padCell T' v p := g' _ id
  have l' (v p) : laneCell U' v p = laneCell T' v p := g' _ id
  have s' (v j) : stringCell U' v j = stringCell T' v j := g' _ id
  have x' (v j) : spareCell U' v j = spareCell T' v j := g' _ id
  refine ⟨rfl, h.uses, h.named, h.keys, a, h.one, h.owner, fun v rid m => ⟨(h.dep v rid m).1, fun q => ?_⟩, fun v m q => ?_, fun rid m q => ?_, h.spoken,
    fun v j m => ?_, fun v S n own m => ?_⟩
  · rw [p, l', p']; exact (h.dep v rid m).2 q
  · rw [p, p']; exact h.free v m q
  · rw [l']; exact h.lanes rid m q
  · rw [s', x']; exact h.unspoken v j m
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.round v S n own m
    exact ⟨h₁, h₂, fun a b u u' => (p ..).trans (h₃ a b u u'), fun j y w u => (h₄ j y w u).grow (fun _ _ => p ..) fun c => ⟨c, x' ..⟩⟩
theorem Rel.tables (h : Rel s T t T') (a : Agree Plain U U') (g : Grew Plain T U) (g' : Grew Plain T' U') : Rel s U t U' := by
  have := h.grow a g g' t
  rwa [← h.state] at this
theorem Rel.keys' (h : Rel s T t T') : s.keys = t.keys := by rw [h.state]; rfl
theorem Rel.serves (h : Rel s T t T') {v x} : s.Serves v x ↔ t.Serves v x := by rw [Mid.Serves, Mid.Serves, h.uses]
/-- The cells of the pads with corrupt parties. -/
def opens (t : Mid G) (i : Party G) (v : Dig) : List (Cell G ⊕ Moulin.Proof.Box.Ora) :=
  (List.finRange G.n).map fun j => .inl (.base (.keyed (t.keys.1 (pairOf i j)) (.pad v (pairOf i j))))
theorem plain_opens {i v} : ∀ z ∈ opens t i v, Plain z := fun z m => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; trivial
def openAt (T : Tb G) (t : Mid G) (i : Party G) (v : Dig) (j : Party G) : Lane :=
  (show Option Lane from T (.inl (.base (.keyed (t.keys.1 (pairOf i j)) (.pad v (pairOf i j)))))).getD 0
/-- The part of the pad that comes from corrupt parties. -/
def openPad (T : Tb G) (t : Mid G) (i : Party G) (v : Dig) (S : Finset (Party G)) : Vals := ∑ j ∈ S.erase i, sgn i j (if j ∈ G.corrupt then openAt T t i v j else 0)
variable {i : Party G} {v : Dig} {S : Finset (Party G)}
theorem known_look {c : Cell G} {y : c.Ans} (e : T (.inl c) = some y) : Known (belowLaw G) T (look c) y := Known.ask e
theorem known_open (f : ∀ z ∈ opens t i v, (T z).isSome) (j : Party G) :
    Known (belowLaw G) T (look (.base (.keyed (t.keys.1 (pairOf i j)) (.pad v (pairOf i j))))) (openAt T t i v j) := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (f _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩))
  have : openAt T t i v j = y := by unfold openAt; exact congrArg (Option.getD · 0) e
  rw [this]; exact known_look e
theorem known_loose (hi : i ∉ G.corrupt) (f : ∀ z ∈ opens t i v, (T z).isSome) : Known (belowLaw G) T (padOf i S (t.lane true none i v)) (openPad T t i v S) :=
  known_padOf fun j _ => by
    unfold Mid.lane
    by_cases c : j ∈ G.corrupt
    · rw [if_pos (.inr c), if_pos c]; exact known_open f j
    · rw [if_neg (not_or.2 ⟨hi, c⟩), if_neg c]; exact .pure
theorem known_tight (hi : i ∉ G.corrupt) (k : s.keys = t.keys) (f : ∀ z ∈ opens t i v, (T z).isSome) (full : ∀ j ∈ rest S i, (padCell T v (pairOf i j)).isSome) :
    Known (belowLaw G) T (padOf i S (s.lane false none i v)) (openPad T t i v S + padIn T v S i) := by
  rw [openPad, padIn, ← split_pad]
  refine known_padOf fun j m => ?_
  unfold Mid.lane
  by_cases c : j ∈ G.corrupt
  · rw [if_pos (.inr c), if_pos c, k]; exact known_open f j
  · rw [if_neg (not_or.2 ⟨hi, c⟩), if_neg c]
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (full j (mem_erase.2 ⟨ne_of_mem_erase m, mem_sdiff.2 ⟨mem_of_mem_erase m, c⟩⟩))
    rw [e]; exact known_look e
theorem openPad_eq (a : Agree Plain T T') : openPad T t i v S = openPad T' t i v S :=
  sum_congr rfl fun j _ => by
    unfold openAt; rw [a (.inl (.base (.keyed (t.keys.1 (pairOf i j)) (.pad v (pairOf i j))))) trivial]
theorem filled_right (a : Agree Plain T T') (f : ∀ z ∈ opens t i v, (T z).isSome) : ∀ z ∈ opens t i v, (T' z).isSome :=
  fun z m => a z (plain_opens z m) ▸ f z m
/-- Once all others have sent, what they owe is the pad of i, at each place that no other party owns. -/
theorem owed_eq {n own} (hi : i ∈ S \ G.corrupt) (all : ∀ j ∈ rest S i, ∃ y w, t.spoke.lookup (v, j) = some (y, w) ∧ Said T T' t v S n own j y w) :
    t.owed v S i + ∑ j ∈ rest S i, ((t.spoke.lookup (v, j)).elim 0 (·.2) - ((t.spoke.lookup (v, j)).elim 0 (·.1) + padIn T v S j)) = padIn T v S i := by
  have z := sum_pads (S \ G.corrupt) fun p => (padCell T v p).getD 0
  rw [← add_sum_erase _ _ hi] at z
  rw [show padIn T v S i = -∑ j ∈ rest S i, padIn T v S j from eq_neg_of_add_eq_zero_left z, Mid.owed, ← rest, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j m => ?_
  obtain ⟨y, w, e, -⟩ := all j m
  rw [e]; simp only [Option.elim_some]; abel
end MoulinHelped.Sealed.OnBytes.Veil
