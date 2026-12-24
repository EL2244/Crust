import Glaze.Committees.Statement.Sessions
/-! # Single use on the machine of states -/
namespace Glaze.Committees.Sessions
open Function Ogive
variable {X C : Type} {P : Pool X C} {w : World X C}

theorem state_set (i a K s e l b) : (w.set i a K s e).state l b = if l = i ∧ b = (a, K) then some s else w.state l b := by
  simp only [World.set, update_apply]; split_ifs <;> simp_all
structure Inv (P : Pool X C) (w : World X C) : Prop where
  below : ∀ i a K, w.state i (a, K) ≠ none → a + K ≤ w.next i ∧ 1 ≤ K ∧ i ∈ P.H
  apart : ∀ i a K a' K' j, w.state i (a, K) ≠ none → w.state i (a', K') ≠ none → Holds a K j → Holds a' K' j → (a, K) = (a', K')
  past : ∀ i a K x, .bind i a K x ∈ w.log → w.state i (a, K) ≠ none ∧ w.state i (a, K) ≠ some .committed
  once : ∀ i a K x x', .bind i a K x ∈ w.log → .bind i a K x' ∈ w.log → x = x'
  bound : ∀ i a K x, w.state i (a, K) = some (.bound x) → .bind i a K x ∈ w.log
  scored : ∀ i a K x, w.state i (a, K) = some (.scored x) → .score i a K x ∈ w.log
  score : ∀ i a K x, .score i a K x ∈ w.log → Complete P w a K x
  answer : ∀ i a K x j o, .answer i a K x j o ∈ w.log → .score i a K x ∈ w.log ∧ Holds a K j ∧ (∀ g, Form.three.Holds i g → o g = P.value a K x j g) ∧ P.passes j o
  count : ∀ i a K, w.log.countP (Event.answers i a K) ≤ 4 ∧ (w.state i (a, K) ≠ some .spent → w.log.countP (Event.answers i a K) = 0)
/-- A step on a state that exists. -/
theorem Inv.move (I : Inv P w) {i a K s s' e} (h : w.state i (a, K) = some s) (fresh : s' ≠ .committed)
    (bind : ∀ l b L x, .bind l b L x ∈ e → (l, b, L) = (i, a, K) ∧ s = .committed ∧ e = [.bind i a K x]) (bound : ∀ x, s' = .bound x → .bind i a K x ∈ e)
    (scored : ∀ x, s' = .scored x → .score i a K x ∈ e) (score : ∀ l b L x, .score l b L x ∈ e → Complete P w b L x)
    (answer : ∀ l b L x j o, .answer l b L x j o ∈ e → .score l b L x ∈ w.log ∧ Holds b L j ∧ (∀ g, Form.three.Holds l g → o g = P.value b L x j g) ∧ P.passes j o)
    (count : ∀ l b L, e.countP (Event.answers l b L) = 0 ∨ (e.length ≤ 4 ∧ (l, b, L) = (i, a, K) ∧ s ≠ .spent ∧ s' = .spent)) (stay : s = .spent → s' = .spent) :
    Inv P (w.set i a K s' e) := by
  have same (l b) : (w.set i a K s' e).state l b ≠ none ↔ w.state l b ≠ none := by rw [state_set]; split_ifs with c <;> simp [c, h]
  have log : (w.set i a K s' e).log = e ++ w.log := rfl
  refine ⟨fun l b L u => I.below l b L ((same ..).1 u), fun l b L b' L' j u u' => I.apart l b L b' L' j ((same ..).1 u) ((same ..).1 u'), fun l b L x u => ?_,
    fun l b L x x' u u' => ?_, fun l b L x u => ?_, fun l b L x u => ?_, fun l b L x u m hm => ?_, fun l b L x j o u => ?_, fun l b L => ?_⟩
  · rw [state_set]; split_ifs with c
    · simpa using fresh
    · exact I.past l b L x ((List.mem_append.1 u).resolve_left fun m => c (by simpa using (bind _ _ _ _ m).1))
  · rcases List.mem_append.1 u with u | u <;> rcases List.mem_append.1 u' with u' | u'
    · have := (bind _ _ _ _ u).2.2.symm.trans (bind _ _ _ _ u').2.2; simpa using this
    · obtain ⟨c, rfl, -⟩ := bind _ _ _ _ u; cases c; exact absurd h (I.past _ _ _ _ u').2
    · obtain ⟨c, rfl, -⟩ := bind _ _ _ _ u'; cases c; exact absurd h (I.past _ _ _ _ u).2
    · exact I.once l b L x x' u u'
  · rw [state_set] at u; split_ifs at u with c
    · obtain ⟨rfl, c⟩ := c; cases c; exact List.mem_append_left _ (bound x (Option.some.inj u))
    · exact List.mem_append_right _ (I.bound l b L x u)
  · rw [state_set] at u; split_ifs at u with c
    · obtain ⟨rfl, c⟩ := c; cases c; exact List.mem_append_left _ (scored x (Option.some.inj u))
    · exact List.mem_append_right _ (I.scored l b L x u)
  · exact List.mem_append_right _ ((List.mem_append.1 u).elim (score l b L x) (I.score l b L x) m hm)
  · exact ((List.mem_append.1 u).elim (answer l b L x j o) (I.answer l b L x j o)).imp_left (List.mem_append_right _)
  · rw [log, List.countP_append, state_set]
    obtain ⟨c1, c2⟩ := I.count l b L
    rcases count l b L with z | ⟨len, c, ns, rfl⟩
    · rw [z, Nat.zero_add]
      refine ⟨c1, fun u => c2 fun v => u ?_⟩
      split_ifs with c
      · obtain ⟨rfl, c⟩ := c; cases c; rw [stay (Option.some.inj (h.symm.trans v))]
      · exact v
    · cases c
      rw [c2 (by rw [h]; simpa using ns)]
      exact ⟨List.countP_le_length.trans len, by simp⟩
theorem Inv.step (s1 : P.s1) (s5 : P.s5) (s7 : P.s7) (I : Inv P w) {w'} (h : Step P w w') : Inv P w' := by
  cases h with
  | @commit i a K hi next k1 _ _ =>
    have new : w.state i (a, K) = none := by by_contra c; have := I.below i a K c; have := next s1; omega
    have st (l b) := state_set (w := w) i a K .committed [] l b
    have up (l) : w.next l ≤ update w.next i (a + K) l := by rw [update_apply]; split_ifs with c; exacts [c ▸ (next s1).trans (Nat.le_add_right ..), le_rfl]
    refine ⟨fun l b L u => ?_, fun l b L b' L' j u u' m m' => ?_, fun l b L x u => ?_, I.once, fun l b L x u => ?_, fun l b L x u => ?_, I.score, I.answer, fun l b L => ⟨(I.count l b L).1, fun u => ?_⟩⟩
    all_goals simp only [st] at *
    · split_ifs at u with c
      · obtain ⟨rfl, c⟩ := c; cases c; exact ⟨by simp, k1, hi⟩
      · exact (I.below l b L u).imp_left (·.trans (up l))
    · have := next s1
      unfold Holds at m m'
      split_ifs at u u' with c c' c'
      · exact c.2.trans c'.2.symm
      · obtain ⟨rfl, c⟩ := c; cases c; have := I.below _ _ _ u'; omega
      · obtain ⟨rfl, c'⟩ := c'; cases c'; have := I.below _ _ _ u; omega
      · exact I.apart l b L b' L' j u u' m m'
    · rw [if_neg fun c => (I.past l b L x u).1 (by rw [c.1, c.2, new])]; exact I.past l b L x u
    · split_ifs at u
      · cases u
      · exact I.bound l b L x u
    · split_ifs at u
      · cases u
      · exact I.scored l b L x u
    · refine (I.count l b L).2 fun v => ?_
      rw [if_neg fun c => by rw [c.1, c.2, new] at v; cases v] at u; exact u v
  | reveal x h => exact I.move h (by simp) (by simp +contextual) (by simp) (by simp) (by simp) (by simp) (by simp [Event.answers]) (by simp)
  | @score i a K x h tags =>
    refine I.move h (by simp) (by simp) (by simp) (by simp) (fun l b L y m n hn => ?_) (by simp) (by simp [Event.answers]) (by simp)
    cases List.mem_singleton.1 m
    by_cases c : n = i
    exacts [c ▸ I.bound _ _ _ _ h, tags s5 n hn c]
  | @respond i a K x ts h len ok =>
    refine I.move h (by simp) (by simp) (by simp) (by simp) (by simp) (fun l b L y j o m => ?_) (fun l b L => ?_) (by simp)
    · obtain ⟨t, ht, e⟩ := List.mem_map.1 m
      cases e
      exact ⟨I.scored _ _ _ _ h, ⟨(ok t ht).1, (ok t ht).2.1⟩, (ok t ht).2.2.1 s7, (ok t ht).2.2.2⟩
    · by_cases c : (l, b, L) = (i, a, K)
      · exact .inr ⟨by simpa using len, c, by simp, rfl⟩
      · refine .inl (List.countP_eq_zero.2 fun e m => ?_)
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 m
        simp only [Event.answers, decide_eq_true_eq]
        exact fun u => c (by rw [u.1, u.2.1, u.2.2])
  | abort h => exact I.move h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
theorem singleUse : SingleUse := by
  intro X C P s1 s5 s7 two w h
  have I : Inv P w := by
    induction h with
    | refl => constructor <;> simp
    | tail _ s ih => exact ih.step s1 s5 s7 s
  obtain ⟨l, hl⟩ := Finset.card_pos.1 (by omega : 0 < P.H.card)
  have one (a K x a' K' x' j) (c : Complete P w a K x) (c' : Complete P w a' K' x') (m : Holds a K j) (m' : Holds a' K' j) : (a, K, x) = (a', K', x') := by
    cases I.apart l a K a' K' j (I.past _ _ _ _ (c l hl)).1 (I.past _ _ _ _ (c' l hl)).1 m m'
    rw [I.once l a K x x' (c l hl) (c' l hl)]
  have rel (a K x j o) (r : Released P w a K x j o) : Complete P w a K x ∧ Holds a K j ∧ o = P.value a K x j ∧ P.passes j o := by
    obtain ⟨s, m, -, p⟩ := I.answer _ _ _ _ _ _ (r l hl)
    refine ⟨I.score _ _ _ _ s, m, funext fun g => ?_, p⟩
    obtain ⟨n, hn, holds⟩ := (by decide : ∀ (H : Finset (Fin 3)) (g : Fin 3), 2 ≤ H.card → ∃ n ∈ H, n = g ∨ n = g + 1) P.H g two
    exact (I.answer _ _ _ _ _ _ (r n hn)).2.2.1 g holds
  refine ⟨I.apart, I.once, one, I.score, rel, fun a K x a' K' x' j o o' r r' => ?_, fun i a K => (I.count i a K).1⟩
  obtain ⟨c, m, rfl, -⟩ := rel _ _ _ _ _ r
  obtain ⟨c', m', rfl, -⟩ := rel _ _ _ _ _ r'
  cases one _ _ _ _ _ _ j c c' m m'; rfl
theorem runs : Runs := by
  have m0 (a b c) : (0 : Fin 3) ∈ (toy a b c).H := by simp [toy]
  have m1 (a b c) : (1 : Fin 3) ∈ (toy a b c).H := by simp [toy]
  have two {a b c} (x y : Bool) : ∃ w, Reach (toy a b c) w ∧ w.state 0 (0, 1) = some (.bound x) ∧ w.state 1 (0, 1) = some (.bound y) ∧ w.log = [.bind 1 0 1 y, .bind 0 0 1 x] :=
    ⟨_, (((Relation.ReflTransGen.single (.commit (a := 0) (K := 1) (m0 ..) (fun _ => le_rfl) le_rfl (by decide) (by simp [toy]))).tail
      (.commit (a := 0) (K := 1) (m1 ..) (fun _ => le_rfl) le_rfl (by decide) (by simp [toy]))).tail (.reveal (i := 0) (a := 0) (K := 1) x rfl)).tail
      (.reveal (i := 1) (a := 0) (K := 1) y rfl), rfl, rfl, rfl⟩
  have full {c} (o : Bool) (ok : c → o = false) : ∃ w, Reach (toy True True c) w ∧ Released (toy True True c) w 0 1 true 0 fun _ => o := by
    obtain ⟨w, r, a, b, l⟩ := two (a := True) (b := True) (c := c) true true
    refine ⟨_, (((r.tail (.score a fun _ n hn ne => ?_)).tail (.score (i := 1) (a := 0) (K := 1) (x := true) (by simp [state_set, b]) fun _ n hn ne => ?_)).tail
      (.respond (i := 0) (a := 0) (K := 1) (x := true) [(0, fun _ => o)] (by simp [state_set]) (by simp) (by simpa [toy] using fun h _ _ => ok h))).tail
      (.respond (i := 1) (a := 0) (K := 1) (x := true) [(0, fun _ => o)] (by simp [state_set]) (by simp) (by simpa [toy] using fun h _ _ => ok h)), ?_⟩
    · simp [toy] at hn; rcases hn with rfl | rfl <;> simp [l]
    · simp [toy] at hn; rcases hn with rfl | rfl <;> simp [World.set, l]
    · simp [Released, toy, World.set]
  refine ⟨full false fun _ => rfl, ?_, ?_, full true False.elim⟩
  · obtain ⟨w, r, -, -, l⟩ := two (a := False) (b := True) (c := True) true true
    exact ⟨_, (((r.tail (.commit (a := 0) (K := 1) (m0 ..) False.elim le_rfl (by decide) (by simp [toy]))).tail
      (.commit (a := 0) (K := 1) (m1 ..) False.elim le_rfl (by decide) (by simp [toy]))).tail (.reveal (i := 0) (a := 0) (K := 1) false (by simp [World.set]))).tail
      (.reveal (i := 1) (a := 0) (K := 1) false (by simp [World.set])), by simp [Complete, toy, World.set, l], by simp [Complete, toy, World.set]⟩
  · obtain ⟨w, r, a, b, -⟩ := two (a := True) (b := False) (c := True) true false
    exact ⟨_, (r.tail (.score a False.elim)).tail (.score (i := 1) (a := 0) (K := 1) (x := false) (by simp [state_set, b]) False.elim), by simp [World.set], by simp [World.set]⟩
end Glaze.Committees.Sessions
