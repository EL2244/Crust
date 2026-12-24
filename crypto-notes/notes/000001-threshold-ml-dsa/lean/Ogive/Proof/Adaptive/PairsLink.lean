import Ogive.Proof.Adaptive.PairsSteps
import Ogive.Proof.Adaptive.ThreeLink
/-! # Two pairs: a request to one party, in the adaptive game and in the static one -/
noncomputable section
namespace Ogive.Pairs.Adaptive
open Classical Finset Function Common Common.Hop Ogive.Adaptive
variable {slots : Bool} {Γ : Setting} {u : Γ.Party} (g : Table (.pairs slots) (Γ.beside u))

/-- The move does not pass the cap on the attempts c, and the attempts after its reply. -/
def Capped : Move slots Γ → Finset (Hash × ℕ) → Prop
  | .open _ pid b K .., c => #(c ∪ block pid b K) ≤ Γ.Qa
  | _, _ => True
def added : (m : Move slots Γ) → m.Reply → Finset (Hash × ℕ) → Finset (Hash × ℕ)
  | .open _ pid b K .., r, c => if r.isSome then c ∪ block pid b K else c
  | _, _, c => c
theorem Capped.mono {m : Move slots Γ} {c c' : Finset (Hash × ℕ)} (h : Capped m c) (i : c' ⊆ c) : Capped m c' := by
  cases m <;> first | trivial | exact (card_le_card (union_subset_union_left i)).trans h
theorem added_mono (m : Move slots Γ) (r) {c c' : Finset (Hash × ℕ)} (i : c' ⊆ c) : added m r c' ⊆ added m r c := by
  cases m <;> first | exact i | (simp only [added]; split_ifs; exacts [union_subset_union_left i, i])

/-- The table that the party i reads. -/
abbrev sight (i : Γ.Party) : Table (.pairs slots) (Γ.beside i) := view (pull (Γ := Γ.beside i) u g)
theorem tw_request (a x) {m : Move slots Γ} (hm : Asks m) {i : Γ.Party} (hi : party m = i) {k : Keeper slots (Γ.beside i)}
    {τ : Pairs.State slots (Γ.beside u)} {key : Option (Fin 2 → Pair)} (hk : τ.key = key) (h : Alike (Γ := Γ.beside i) u k (τ.keepers i))
    {c : Finset (Hash × ℕ)} (cap : Capped m c) (cap' : Capped m τ.attempts) :
    Tw (sight g i) g (alone (Γ := Γ.beside i) a (key.map (held a.2 i)) c k (m.recast i)) (Pairs.answer a x (m.recast u) τ)
      fun r r' => m.back i r.1 = m.back u r'.1 ∧ r.2.2.2 = added m (m.back i r.1) c ∧ ∃ k', Alike (Γ := Γ.beside i) u r.2.1 k' ∧
        r'.2 = { τ with keepers := update τ.keepers i k', log := r.2.2.1.map (Entry.recast (Γ := Γ.beside i) u) ++ τ.log,
                        attempts := added m (m.back i r.1) τ.attempts } := by
  have ag (i : Γ.Party) : Agree (Γ := Γ.beside i) u (sight g i) g := agree_view (Γ := Γ.beside i) u g
  have hs (i : Γ.Party) (s : Fin 2 → Pair) : ∀ v ≠ hidden (Γ.beside i), held a.2 i s v = s v := fun v c => update_of_ne c ..
  have hv (i : Γ.Party) (s : Fin 2 → Pair) : vector a.2 (held a.2 i s) = vector a.2 s := sum_held ..
  have one {α : Type} {i : Γ.Party} {key} {k : Keeper slots (Γ.beside i)} {p : Keeper slots (Γ.beside i) → Code slots (Γ.beside i) (α × _)}
      {q : Keeper slots (Γ.beside u) → Code slots (Γ.beside u) (α × _)}
      (e : Tw (sight g i) g (p k) (q (τ.keepers i)) fun y y' => y.1 = y'.1 ∧ Alike (Γ := Γ.beside i) u y.2 y'.2) :
      Tw (sight g i) g ((fun r => (r.1, r.2.keepers i, r.2.log, r.2.attempts)) <$> Pairs.State.at ⟨true, key, [], c, fun _ => k, []⟩ i p) (τ.at i q)
        fun r r' => r.1 = r'.1 ∧ r.2.2.2 = c ∧ ∃ k', Alike (Γ := Γ.beside i) u r.2.1 k' ∧
          r'.2 = { τ with keepers := update τ.keepers i k', log := r.2.2.1.map (Entry.recast (Γ := Γ.beside i) u) ++ τ.log, attempts := τ.attempts } := by
    unfold Tw Pairs.State.at at *
    simp only [eval_map, update_self]
    exact ⟨e.1, trivial, _, e.2, rfl⟩
  have same {i : Γ.Party} : τ = { τ with
      keepers := update τ.keepers i (τ.keepers i), log := List.map (Entry.recast (Γ := Γ.beside i) u) [] ++ τ.log, attempts := τ.attempts } := by
    rw [update_eq_self]; rfl
  obtain ⟨dealt, _, runs, attempts, keepers, log⟩ := τ
  obtain rfl : _ = key := hk
  rename_i key
  cases m with
  | commit j pid b K => obtain rfl : j = i := hi; simp only [alone, Move.recast, Pairs.answer]; refine one ?_; exact tw_commit (ag j) pid a.2 h b K
  | take j pid b K sd => obtain rfl : j = i := hi; simp only [alone, Move.recast, Pairs.answer]; refine one ?_; exact tw_takeBlock (ag j) pid h b K sd
  | «open» j pid b K cm sum link =>
    obtain rfl : j = i := hi
    have e := tw_open (ag j) pid h b K cm sum link
    simp only [alone, Move.recast, Pairs.answer, if_pos (show #(c ∪ block pid b K) ≤ Γ.Qa from cap),
      if_pos (show #(attempts ∪ block pid b K) ≤ Γ.Qa from cap'), Pairs.State.at]
    refine Tw.left (Tw.map (Tw.map e (R' := fun y y' => y.1 = y'.1 ∧ ∃ k₁ k₁', Alike (Γ := Γ.beside j) u k₁ k₁' ∧
      y.2 = ⟨true, key.map (held a.2 j), [], c, update (fun _ => k) j k₁, []⟩ ∧ y'.2 = ⟨dealt, key, runs, attempts, update keepers j k₁', log⟩)
      fun y y' e => ⟨e.1, _, _, e.2, rfl, rfl⟩) ?_)
    rintro ⟨r, _⟩ ⟨_, _⟩ ⟨rfl, k₁, k₁', e, rfl, rfl⟩
    cases r <;> exact ⟨rfl, rfl, k₁', by simpa using e, rfl⟩
  | flags j d₁ start n coin =>
    obtain rfl : j = i := hi
    cases key with
    | none => exact ⟨rfl, rfl, _, h, same⟩
    | some s =>
      simp only [alone, Move.recast, Pairs.answer, Option.map_some, Option.elim_some, hv]; refine one ?_
      exact tw_flags (ag j) a.2 _ h (hs j s) d₁ start n coin
  | «call» j d₁ n value =>
    obtain rfl : j = i := hi
    cases key with
    | none => exact ⟨rfl, rfl, _, h, same⟩
    | some s =>
      simp only [alone, Move.recast, Pairs.answer, Option.map_some, Option.elim_some]; refine one ?_; exact tw_call (ag j) a.2 h (hs j s) d₁ n value
  | list j r =>
    obtain rfl : j = i := hi
    simp only [alone, Move.recast, Pairs.answer]
    refine Tw.left (Tw.orElse' ⟨rfl, rfl, _, h, same⟩ (TwO.bind (R := fun s s' => s = held (Γ := Γ) a.2 j s') (TwO.need ?_) ?_))
    · cases key <;> constructor; rfl
    rintro _ s rfl
    have two (pk pk' : PK) (e : pk = pk') : TwO (sight g j) g (list k pk (r.recast j)) (list (keepers j) pk' (r.recast u))
        fun y y' => y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ Alike (Γ := Γ.beside j) u y.2.2 y'.2.2 := e ▸ tw_list (ag j) h pk (r.recast j)
    refine TwO.bind (two _ _ (congrArg (PK.of a) (hv j s))) ?_
    rintro ⟨z, d, k₁⟩ ⟨z', d', k₁'⟩ ⟨rfl, rfl, e⟩
    exact TwO.pure ⟨rfl, rfl, k₁', by simpa using e, rfl⟩
  | _ => exact hm.elim
end Ogive.Pairs.Adaptive
