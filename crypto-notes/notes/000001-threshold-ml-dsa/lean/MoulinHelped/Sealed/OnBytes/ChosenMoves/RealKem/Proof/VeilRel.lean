import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.VeilBase
/-! # From pads to strings: the relation between the game with pads and the host between -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Veil.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Finset Function Common Common.Hop MoulinMajority MoulinMajority.Linking.Guess
open MoulinHelped.Sessions hiding Room Given
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MoulinHelped.Sealed.OnBytes.Veil (Known Agree Grew alike counted' rest sgn nth_zero' sgn_zero nth_at known_padOf pair_swap' pair_inj pair_eq sum_pads tr avg_padded trade
  avg_swapped leaves_congr only_mono dropped avg_pair guess swap swap_swap filter_owns calls_neither rest_eq)
variable {G : Setup}

abbrev Tb (G : Setup) := Tab (Below G)
def padCell (T : Tb G) (v : Dig) (p : Party G × Party G) : Option Lane := T (.inl (.inl (.pad v p)))
def laneCell (T : Tb G) (rid : Dig) (p : Party G × Party G) : Option Lane := T (.inl (.inl (.lane rid p)))
def stringCell (T : Tb G) (v : Dig) (j : Party G) : Option Lane := T (.inl (.inl (.string v j)))
def spareCell (T : Tb G) (v : Dig) (j : Party G) : Option Lane := T (.inl (.inl (.spare v j j)))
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
theorem Rel.serves (h : Rel s T t T') {v x} : s.Serves v x ↔ t.Serves v x := by rw [Mid.Serves, Mid.Serves, h.uses]
theorem Rel.lay (h : Rel s T t T') (i κ v S) : Rel (s.lay i κ v S) T (t.lay i κ v S) T' := by
  have := h.grow h.plain (fun _ _ => rfl) (fun _ _ => rfl) (t.lay i κ v S)
  rwa [show reset s (t.lay i κ v S) = s.lay i κ v S by rw [h.state]; rfl] at this
/-- What a pad holds beside the cell of an honest pair: the pad toward a corrupt party, or the difference under a changed name. -/
def beside (t : Mid G) (i : Party G) (κ : Ring G) (v : Dig) (j : Party G) : Low G Lane :=
  if j ∈ G.corrupt then do look (.base (.keyed (← t.key i j (κ j)) (.pad v (marks (κ j) κ.new (pairOf i j).1 (pairOf i j).2))))
  else if t.lanes.lookup (v, pairOf i j) = some (κ j) then pure 0 else peek (.slip (κ j) v (pairOf i j))
variable {i : Party G} {κ : Ring G} {v : Dig} {S : Finset (Party G)} {e : Party G → Lane}
theorem only_beside (j) : Only Plain (beside t i κ v j) := by
  unfold beside; split_ifs; exacts [(only_key ..).bind fun _ => ⟨trivial, fun _ => trivial⟩, trivial, only_peek]
theorem still_beside (j) : Still (beside t i κ v j) := by
  unfold beside; split_ifs
  · refine Still.bind ?_ fun _ _ => trivial
    cases κ j; exacts [trivial, fun _ _ => trivial]
  · trivial
  · exact fun _ => trivial
def Opens (T : Tb G) (t : Mid G) (i : Party G) (κ : Ring G) (v : Dig) (e : Party G → Lane) : Prop := ∀ j, Reads T (beside t i κ v j) (e j)
def openPad (i : Party G) (S : Finset (Party G)) (e : Party G → Lane) : Vals := ∑ j ∈ S.erase i, sgn i j (e j)
theorem filled_right (a : Agree Plain T T') (f : Opens T t i κ v e) : Opens T' t i κ v e := fun j => (f j).agree (only_beside j) a
theorem opened {d} {q q' : Low G Bool} (i κ v) (g : Agree Plain T T') (h : ∀ e U U', Agree Plain U U' → Grew Plain T U → Grew Plain T' U' → Opens U t i κ v e →
    lazy (RealKem.belowLaw G) q U true ≤ lazy (RealKem.belowLaw G) q' U' true + d) : lazy (RealKem.belowLaw G) q T true ≤ lazy (RealKem.belowLaw G) q' T' true + d :=
  have : Inhabited Lane := ⟨0⟩
  settle_all (f := beside t i κ v) only_beside still_beside (List.finRange G.n) g fun e U U' a x y _ r => h e U U' a x y fun j => r j (List.mem_finRange j)
theorem known_look {c : Cell G} {y : c.Ans} (e : T (.inl (.inl c)) = some y) : Known (RealKem.belowLaw G) T (look c) y := Known.ask e
theorem lane_honest {j} (c : j ∉ G.corrupt) (l rid) : t.lane true l rid i κ v j = (match rid with
    | some rid => if l ∧ t.named.lookup rid = some v then look (.lane rid (pairOf i j)) else look (.pad v (pairOf i j))
    | none => if l then pure 0 else look (.pad v (pairOf i j)) : Low G Lane) >>= fun y => (y + ·) <$> beside t i κ v j := by
  have z (y : Lane) : (if t.lanes.lookup (v, pairOf i j) = some (κ j) then pure y else (y + ·) <$> peek (.slip (κ j) v (pairOf i j)) : Low G Lane) =
      (y + ·) <$> beside t i κ v j := by
    unfold beside; rw [if_neg c]; split_ifs
    · rw [map_pure, add_zero]
    · rfl
  unfold Mid.lane
  simp only [if_neg c, not_true, if_false, z]
  cases rid <;> simp only [] <;> split_ifs <;> rfl
theorem lane_corrupt {j} (c : j ∈ G.corrupt) (l rid) : t.lane true l rid i κ v j = beside t i κ v j := by
  unfold Mid.lane beside; simp only [if_pos c]
theorem Rel.beside (h : Rel s T t T') : beside s i κ v = beside t i κ v := by rw [h.state]; rfl
theorem known_loose (f : Opens T t i κ v e) : Known (RealKem.belowLaw G) T (padOf i S (t.lane true true none i κ v)) (openPad i S e) :=
  known_padOf fun j _ => by
    by_cases c : j ∈ G.corrupt
    · rw [lane_corrupt c]; exact (f j).known
    · rw [lane_honest c, if_pos rfl, pure_bind]
      have := (f j).known (ν := RealKem.belowLaw G) |>.map ((0 : Lane) + ·)
      rwa [zero_add (e j)] at this
theorem sgn_add (i j : Party G) (x y : Lane) : sgn i j (x + y) = sgn i j x + sgn i j y := by
  have : nth (x + y) = nth x + nth y := by funext c; simp only [nth, Pi.add_apply]; split_ifs <;> simp
  unfold sgn; split_ifs <;> rw [this]; abel
theorem known_tight (k : beside s i κ v = beside t i κ v) (f : Opens T t i κ v e) (full : ∀ j ∈ rest S i, (padCell T v (pairOf i j)).isSome) :
    Known (RealKem.belowLaw G) T (padOf i S (s.lane true false none i κ v)) (openPad i S e + padIn T v S i) := by
  have split : openPad i S e + padIn T v S i = ∑ j ∈ S.erase i, sgn i j (if j ∈ G.corrupt then e j else (padCell T v (pairOf i j)).getD 0 + e j) := by
    have r : rest S i = (S.erase i).filter (· ∉ G.corrupt) := by ext j; simp [rest]; tauto
    rw [openPad, padIn, r, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases c : j ∈ G.corrupt <;> simp [c, sgn_add, add_comm]
  rw [split]
  refine known_padOf fun j m => ?_
  by_cases c : j ∈ G.corrupt
  · rw [lane_corrupt c, if_pos c, k]; exact (f j).known
  · rw [lane_honest c, if_neg c, if_neg nofun, k]
    obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (full j (mem_erase.2 ⟨ne_of_mem_erase m, mem_sdiff.2 ⟨mem_of_mem_erase m, c⟩⟩))
    rw [u]; exact (known_look u).bind ((f j).known.map _)
/-- Once all others have sent, what they owe is the pad of i, at each place that no other party owns. -/
theorem owed_eq {n own} (hi : i ∈ S \ G.corrupt) (all : ∀ j ∈ rest S i, ∃ y w, t.spoke.lookup (v, j) = some (y, w) ∧ Said T T' t v S n own j y w) :
    t.owed v S i + ∑ j ∈ rest S i, ((t.spoke.lookup (v, j)).elim 0 (·.2) - ((t.spoke.lookup (v, j)).elim 0 (·.1) + padIn T v S j)) = padIn T v S i := by
  have z := sum_pads (S \ G.corrupt) fun p => (padCell T v p).getD 0
  rw [← add_sum_erase _ _ hi] at z
  rw [show padIn T v S i = -∑ j ∈ rest S i, padIn T v S j from eq_neg_of_add_eq_zero_left z, Mid.owed, ← rest, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j m => ?_
  obtain ⟨y, w, e, -⟩ := all j m
  rw [e]; simp only [Option.elim_some]; abel
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Veil.Wider
