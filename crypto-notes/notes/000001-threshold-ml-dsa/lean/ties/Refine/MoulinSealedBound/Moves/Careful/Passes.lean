import Refine.MoulinSealedBound.Moves.Careful.Witness
import Refine.MoulinSealedBound.Moves.Careful.Proof
import Refine.MoulinSealedBound.Moves.Witness.Limits
import Refine.MoulinSealedBound.Moves.Witness.Stores
/-! # The run that moves a key passes the test, and the controls -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves.Careful
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making MoulinMajority.Sealed.OnBytes.Moves.Making.Seen
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH zeros)
open Refine.Moulin (Tables part)
variable {G : Setup} {T : Site} {X : Tables}

theorem start_silent {pk i seed hedge d p task period u joins y} (h : step (G := G) T X pk i seed hedge d (.inr (.open p task period u joins)) = some y) : y.1.mark = none := by
  cases joins <;> simp only [step, opens, reading, sharing] at h <;>
    repeat' first | (replace h := after_some h; obtain ⟨_, h⟩ := h) | (replace h := elim_some h; obtain h | ⟨_, h⟩ := h) | split at h | (cases h <;> rfl)
theorem start_keeps (w : World G) (i run p task period u joins) (b : Budget w.log) (c : Caps w.log) :
    let v := (World.move T X (.step i run (.inr (.open p task period u joins))) w).2; Budget v.log ∧ Caps v.log := by
  simp only [World.move]
  split
  swap; · exact ⟨b, c⟩
  split
  swap; · exact ⟨b, c⟩
  rename_i y e
  have m := start_silent e
  have ran (t rid) : Ran (w.log.add (.step i run (Sum.map id (fun _ => Order.copy 0 0) (.inr (Bid.open p task period u joins) : Command (Sessions.types G Unit) ⊕ Bid)) y.1 [])) t rid ↔ Ran w.log t rid :=
    ⟨fun ⟨j, r, x, v, n, notes, q, k⟩ => (List.mem_cons.1 q).elim (fun q => by cases q; rw [m] at k; cases k) fun q => ⟨j, r, x, v, n, notes, q, k⟩,
     fun ⟨j, r, x, v, n, notes, q, k⟩ => ⟨j, r, x, v, n, notes, .tail _ q, k⟩⟩
  refine ⟨fun t rid u => ?_, ?_⟩
  · obtain ⟨g, hg, a, n⟩ := b t rid ((ran t rid).1 u)
    refine ⟨g, hg, fun q => a (by simpa [Log.Corrupt, Log.add] using q), ?_⟩
    obtain ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆⟩, y₂⟩ := y
    cases m
    exact n
  · simp only [Caps, ran]; exact c
theorem drops : Drops := fun G T X w i run p task period u => by
  refine ⟨fun key h => ?_, fun joins b c => ?_⟩
  · rw [move, checked, if_neg fun m => h _ m ⟨rfl, rfl, rfl, rfl⟩, List.find?_eq_none.2 fun z m => by simpa using h z m]; rfl
  · rcases joins with _ | key
    · exact start_keeps w i run p task period u none b c
    simp only [move, checked]
    split_ifs
    · exact start_keeps w i run p task period u _ b c
    rcases (stored w.log).find? (Matches (part task 5) key ·) with _ | z
    exacts [⟨b, c⟩, start_keeps w i run p task period u _ b c]
theorem plain_step (w : World G) (i : Party G) (hi : ¬ w.log.Corrupt i) (b : Bid) (j : checked (G := G) (stored w.log) (.inr b) = some (.inr b)) (sh : Short (G := G) (.inr b)) (y d)
    (e : step T X (fun j => (X.K.gen (w.seed j)).1) i (w.seed i) (w.hedge i) (w.bench i) (.inr b) = some (y, d)) :
    (move T X (.step i 0 (.inr b)) w).2 = { w with log := w.log.add (.step i 0 (.inr (.copy 0 0)) y []), bench := update w.bench i d } := by
  rw [move, j, Option.elim, World.move, if_pos ⟨sh, hi, by simp⟩, e]; rfl
theorem forks : Forks := fun G T X w i s rid age y m s' hi sy h0 h1 hr => by
  simp only [List.foldl_cons, List.foldl_nil]
  rw [plain_step w i hi (.copy 0 1) rfl trivial _ _ rfl]
  rw [plain_step _ i (by simpa [Log.Corrupt, Log.add] using hi) (.feed 0 (.reply y)) rfl sy _ _
    (by simp only [step, update_self, h1, if_true, h0, update_of_ne (show (0 : ℕ) ≠ 1 by decide), Option.elim, feeds, MoulinSealedBound.after_ok hr]; rfl)]
  rw [plain_step _ i (by simpa [Log.Corrupt, Log.add] using hi) (.feed 1 (.reply y)) rfl sy _ _
    (by simp only [step, update_self, h1, if_true, h0, update_of_ne (show (1 : ℕ) ≠ 0 by decide), Option.elim, feeds, MoulinSealedBound.after_ok hr]; rfl)]
  refine ⟨fun g => ?_, _, _, _, _, _, _, .head _, rfl⟩
  have := g.2
  simp [ages, Log.add] at this
theorem stored_move {w : World G} {z} (h : z ∈ stored w.log) (x : Call G) : z ∈ stored (World.move T X x w).2.log := by
  cases x with
  | step i run x =>
    simp only [World.move]
    split
    · split
      · obtain ⟨e, m, q⟩ := List.mem_filterMap.1 h; exact List.mem_filterMap.2 ⟨e, .tail _ m, q⟩
      · exact h
    · exact h
  | _ => exact h
theorem same_fold (l : List (Party G × Bid)) : ∀ w : World G, (∀ x ∈ l, ∀ z ∈ joining (G := G) (.inr x.2), z ∈ stored w.log) →
    l.foldl (fun w x => (move T X (.step x.1 0 (.inr x.2)) w).2) w = l.foldl (fun w x => (World.move T X (.step x.1 0 (.inr x.2)) w).2) w := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons x l ih =>
    intro w h
    have c : checked (G := G) (stored w.log) (.inr x.2) = some (.inr x.2) := by
      obtain ⟨j, ⟨p, y, a, b, _ | k⟩ | _ | _⟩ := x <;> first | rfl | exact if_pos (h _ (.head _) _ rfl)
    rw [List.foldl_cons, List.foldl_cons, move, c, Option.elim]
    exact ih _ fun y m z u => stored_move (h y (.tail _ m) z u) _
theorem logged {e} {seeds hedge : Party G → Dig} {spare} (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) (hT : Suits T G X.K) (l)
    (n : ¬ Doubled (nexts T X e seeds hedge spare l (first T X seeds hedge spare))) :
    (Moves.ends T X l seeds hedge).log = (Moves.seen (nexts T X e seeds hedge spare l (first T X seeds hedge spare))).log := by
  choose At l₁ h₁ using fun i => mk G (at' T X e seeds hedge spare i) hT
  choose Mv l₂ h₃ using fun i => mv G (at' T X e seeds hedge spare i) hT
  have all (i) (k) (m : k ∈ [0, 1, 3]) : (at' T X e seeds hedge spare i).Opens (At i) (Mv i) k ∧ (at' T X e seeds hedge spare i).Feeds (At i) (Mv i) k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [us G _ hT _ _ (l₁ i) (l₂ i), h₁ i _ (l₂ i), h₃ i _ (l₁ i)]
  exact (follows wp (At := At) (Mv := Mv) l₁ l₂ (fun i k m => (all i k m).1) (fun i k m => (all i k m).2) l
    (w := ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seeds, hedge, fun _ => {}, false⟩)
    ⟨first_base, by simp [first, Moves.seen, asRead, RealKem.plain, List.map_map, Function.comp_def], rfl, rfl, rfl, fun _ => ⟨rfl, .nil, fun _ => .none⟩⟩ n).log
theorem passes_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : Passes := fun wide => by
  obtain ⟨g, f, l, key, home, s, h, l₁, l₂, rfl, named, q₁, q₂⟩ := run_split (P := fun x => Short (G := Tri) (.inr x.2)) (fun _ => open_short) fun t b n j p => feed_short t b n j p
  have len (x : Dig) : (Seen.kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  let X : Tables := ⟨f, g, Seen.kem, 0, fun _ => Classical.arbitrary _, 0, 0⟩
  have suits : Suits Seen.site Tri X.K := ⟨tri_laid, fun _ => by simp [zeros],
    ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩
  let e : (z : Spare Tri) → Spare.Ans Tri z := fun x => tableAt g f 0 (.inr (.inr x))
  have t : tab X e = tableAt g f 0 := funext fun z => by rcases z with z | z | z <;> rfl
  have same (l : List (Sit × Bid)) (s : ∀ x ∈ l, Short (G := Tri) (.inr x.2)) (c) (b : Base Seen.site X e seed 0 0 c) : nexts Seen.site X e seed 0 0 l c = Seen.after (tableAt g f 0) l c := by
    induction l generalizing c with
    | nil => rfl
    | cons x l ih =>
      refine (ih (fun y m => s y (by simp [m])) _ (next_base wp b (bidding x)).1).trans (Eq.trans ?_ (after_cons _ x l c).symm)
      exact congrArg (Seen.after _ l) ((next_eq b x (s x (by simp))).trans (by rw [t]))
  have st : first Seen.site X seed 0 0 = start := by rw [first, show Tri.corrupt = ∅ from rfl, toList_empty]; rfl
  have all : Seen.Ends key 1 1 one (nexts Seen.site X e seed 0 0 (l₁ ++ l₂) (first Seen.site X seed 0 0)) := by rw [same _ s _ first_base, st]; exact h
  refine ⟨Tri, Seen.site, X, l₁ ++ l₂, key, 1, 1, one, seed, 0, suits, site_codes, code_one.symm, by rw [home]; decide, by rw [home]; decide, by decide, ?_⟩
  have mid : (Moves.ends Seen.site X l₁ seed 0).log = (Moves.seen (nexts Seen.site X e seed 0 0 l₁ (first Seen.site X seed 0 0))).log :=
    logged wp us mk mv suits l₁ fun u => (show ¬ Doubled (nexts Seen.site X e seed 0 0 (l₁ ++ l₂) (first Seen.site X seed 0 0)) from fun u => u.elim all.2.2.2.2.2.1 all.2.2.2.2.2.2.1)
      (by rw [nexts, List.foldl_append]; exact (nexts_base wp l₂ (nexts_base wp l₁ first_base).1).2 u)
  have known : (zeros 64, key) ∈ stored (Moves.ends Seen.site X l₁ seed 0).log := by
    rw [mid, same l₁ (fun x m => s x (List.mem_append_left _ m)) _ first_base, st]
    obtain ⟨i, r, x, y, n, m, a, b⟩ := named
    exact List.mem_filterMap.2 ⟨_, m, by simp [a, b]⟩
  have eq : ends Seen.site X (l₁ ++ l₂) seed 0 = Moves.ends Seen.site X (l₁ ++ l₂) seed 0 := by
    rw [ends, Moves.ends, List.foldl_append, List.foldl_append, same_fold l₁ _ fun x m z u => ?_]
    · refine same_fold l₂ _ fun x m z u => ?_
      obtain ⟨j, ⟨p, y, a, b, _ | k⟩ | _ | _⟩ := x <;> cases u
      obtain ⟨rfl, rfl⟩ := q₂ _ m _ _ _ _ _ rfl
      have e' : partsOf (tH k) = partsOf (tH ⟨0, 0, 0, 0, 0⟩) := rfl
      have l : (encode (partsOf (tH ⟨0, 0, 0, 0, 0⟩))).length < 2 ^ 60 := by decide +kernel
      rw [e', Refine.Moulin.part, Byte.decode_encode _ (l.trans (Nat.pow_lt_pow_right (by decide) (by decide)))]
      exact known
    · obtain ⟨j, ⟨p, y, a, b, _ | k⟩ | _ | _⟩ := x <;> cases u
      exact (q₁ _ m _ _ _ _ _ rfl).elim
  rw [eq]
  exact handed wp us mk mv suits _ key _ _ _ all
theorem honest_of (l : List (Party G × Bid)) (w : World G) (h : ∀ i, w.log.Corrupt i → (w.bench i).shares = []) :
    let v := l.foldl (fun w x => (move T X (.step x.1 0 (.inr x.2)) w).2) w; ∀ i, v.log.Corrupt i → (v.bench i).shares = [] := by
  induction l generalizing w with
  | nil => exact h
  | cons x l ih =>
    refine ih _ fun i => ?_
    rcases c : checked (G := G) (stored w.log) (.inr x.2) with _ | x' <;> simp only [move, c, Option.elim]
    · exact h i
    simp only [World.move]
    split
    swap; · exact h i
    rename_i c
    split
    swap; · exact h i
    intro u
    have u' : w.log.Corrupt i := by simpa [Log.Corrupt, Log.add] using u
    have ne : i ≠ x.1 := fun e => c.2.1 (e ▸ u')
    simp only [update_of_ne ne]
    exact h i u'
theorem found_of (passes : Passes) : Found := fun wide => by
  obtain ⟨G, T, X, l, key, ρ, no, rid, seed, hedge, s, c, -, -, -, ⟨i, hi⟩, h⟩ := passes wide
  have honest : ¬ (Careful.ends T X l seed hedge).log.Corrupt i := fun u => by
    obtain ⟨x, m, -⟩ := h.2.2.2.2.2.2.2.1 i hi
    have := honest_of (T := T) (X := X) l _ (fun _ _ => rfl) i u
    rw [Careful.ends, this] at m; cases m
  obtain ⟨a, e⟩ := exposed_holds G _ key ρ no rid h i hi honest
  refine ⟨G, T, X, l, seed, hedge, a, s, c, h.1, ?_⟩
  rw [← e]
  have f := h.2.2.1.2.1; have t := h.2.2.1.2.2
  simp only [finding, RealKem.exposed, Capped, World.read, f, t, and_true]
end Refine.MoulinSealedBound.Moves.Careful
