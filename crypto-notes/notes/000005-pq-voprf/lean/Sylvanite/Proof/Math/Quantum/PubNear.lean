import Sylvanite.Spec.QuantumStart
import Sylvanite.Proof.Math.Cost.Pub
import Sylvanite.Proof.Math.Final.LazyCount
/-!
Lemmas for the simulator that stops reading at the first good nonce and sets digests only: the streams in its log, its
agreement on near tapes, its query counts, and its evaluation against `lazySim`.
-/
set_option linter.unusedSectionVars false
namespace Sylvanite
open Suite
open Sylvanite.Comp hiding pure

theorem Comp.Cost.trace {Q α : Type} {R : Q → Type} {p : Q → Bool} {c : Comp Q R α} {n}
    (h : c.Cost (fun q => if p q then 1 else 0) n) (H) :
    ((c.trace H).2.filter (p ·.1)).length ≤ n := by
  induction h with
  | pure a n => simp
  | sample q k n _ ih => exact ih _
  | query q k n _ ih =>
    have := ih (H q)
    simp only [Comp.trace, List.filter_append, List.length_append, List.filter_cons]
    split_ifs <;> simp <;> omega

theorem Log.overlay_filter {Q : Type} {R : Q → Type} [DecidableEq Q] {p : Q → Bool} {E : Log Q R}
    {H : ∀ q, R q} (h : ∀ e ∈ E, p e.1 = false → e.2 = H e.1) (L : Log Q R)
    (hL : ∀ e ∈ L, p e.1) : Log.overlay (E.filter (p ·.1) ++ L) H = Log.overlay (E ++ L) H := by
  funext q
  induction E with
  | nil => rfl
  | cons e E ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨q', r⟩ := e
    simp only [Log.overlay] at ih ⊢
    by_cases hp : p q'
    · simp only [List.filter_cons, hp, if_true, List.cons_append]
      by_cases e : q = q'
      · subst e; simp
      · rw [Log.get_cons_ne e, Log.get_cons_ne e, ih]
    · simp only [List.filter_cons, hp, List.cons_append]
      by_cases e : q = q'
      · subst e
        have : Log.get (E.filter (p ·.1) ++ L) q = none := by
          by_contra n
          obtain ⟨x, hx, rfl⟩ := Log.get_ne_none.1 n
          rcases List.mem_append.1 hx with hx | hx
          exacts [hp (List.mem_filter.1 hx).2, hp (hL x hx)]
        simpa [this] using (h ⟨q, r⟩ List.mem_cons_self (by simpa using hp)).symm
      · rw [Log.get_cons_ne e]; exact ih

namespace Nizk.Iop
variable {St Wit Coins Msg Part Leaf X D : Type} [DecidableEq (Q St Msg Leaf D)]
  [Fintype X] [Nonempty X] [Fintype D] [Nonempty D] [Inhabited D] [Inhabited X] [Inhabited Msg]
  [Inhabited Leaf] (P : Iop St Wit Coins Msg Part Leaf X)

theorem eval_search (H : ∀ q, Ans St Msg Leaf D X q) (h : D) (r s f) :
    ∃ f', (P.search h r s f).eval H = PMF.pure f' ∧ (∀ j < s, f' j = f j) ∧ ∀ j, s ≤ j → j < s + r →
      (∀ i, s ≤ i → i < j → P.grind (H (.inr (.query h i))) = false) →
      f' j = H (.inr (.query h j)) := by
  induction r generalizing s f with
  | zero => exact ⟨f, rfl, fun _ _ => rfl, fun _ _ _ => by omega⟩
  | succ r ih =>
    have e : (P.search h (r + 1) s f).eval H = (if P.grind (H (.inr (.query h s))) then
        pure (Function.update f s (H (.inr (.query h s)))) else
        P.search h r (s + 1) (Function.update f s (H (.inr (.query h s))))).eval H := rfl
    rw [e]
    split_ifs with g
    · refine ⟨_, rfl, fun j hj => Function.update_of_ne hj.ne _ _, fun j h1 _ h3 => ?_⟩
      obtain rfl | h4 := h1.eq_or_lt
      · exact Function.update_self ..
      · simp [h3 s le_rfl h4] at g
    · obtain ⟨f', e1, e2, e3⟩ := ih (s + 1) (Function.update f s (H (.inr (.query h s))))
      refine ⟨f', e1, fun j hj => (e2 j (by omega)).trans (Function.update_of_ne hj.ne _ _),
        fun j h1 h2 h3 => ?_⟩
      obtain rfl | h4 := h1.eq_or_lt
      · exact (e2 _ (by omega)).trans (Function.update_self ..)
      · exact e3 j h4 (by omega) fun i hi => h3 i (by omega)

variable {t t' : P.Tape D}

theorem near_findNonce (hg : ∀ s, P.grind (at' t.2.2.2 s) = P.grind (at' t'.2.2.2 s) ∧
      P.pos (at' t.2.2.2 s) = P.pos (at' t'.2.2.2 s)) (h h' : D) (r s) :
    ((P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h r s).trace (P.ans t)).1.map
        (fun o => (o.1, P.pos o.2)) =
      ((P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h' r s).trace
        (P.ans t')).1.map fun o => (o.1, P.pos o.2) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    rw [trace_findNonce_succ, trace_findNonce_succ]
    dsimp only
    rw [(hg s).1]
    split_ifs
    · simp [(hg s).2]
    · exact ih _

theorem streams_findNonce (t : P.Tape D) (h : D) (r s) :
    ∀ e ∈ ((P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h r s).trace (P.ans t)).2,
      ∃ j < s + r, e = ⟨.inr (.query h j), at' t.2.2.2 j⟩ := by
  induction r generalizing s with
  | zero => simp [findNonce]
  | succ r ih =>
    rw [trace_findNonce_succ]
    dsimp only
    split_ifs
    · simp only [List.mem_singleton]; rintro _ rfl; exact ⟨s, by omega, rfl⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨j, h1, h2⟩ := ih _ e he; exact ⟨j, by omega, h2⟩
      · exact ⟨s, by omega, List.mem_singleton.1 he⟩

theorem streams_rounds (t : P.Tape D) (st w c) (r : ℕ) (ms : List Msg) (xs : List X) :
    ∀ e ∈ ((P.rounds romOracle st w c r (at' t.2.1 xs.length) ms xs).trace (P.ans t)).2,
      e.1.isLeft = false → ∃ i < xs.length + r, e = ⟨.inr (.chal i (at' t.2.1 i)), at' t.2.2.1 i⟩ := by
  induction r generalizing ms xs with
  | zero => simp [rounds]
  | succ r ih =>
    rw [trace_rounds_succ]
    dsimp only
    have := ih (ms ++ [P.msg st w c (xs ++ [at' t.2.2.1 xs.length])]) (xs ++ [at' t.2.2.1 xs.length])
    simp only [List.length_append, List.length_singleton] at this
    split_ifs <;> simp only [List.mem_append, List.mem_singleton]
    · rintro e ((he | rfl) | rfl) hl
      · obtain ⟨i, h1, h2⟩ := this e he hl; exact ⟨i, by omega, h2⟩
      · cases hl
      · exact ⟨_, by omega, rfl⟩
    · rintro _ rfl _; exact ⟨_, by omega, rfl⟩

theorem streams_after (t : P.Tape D) (st w c) (h₀ : D) (ds parts) :
    ∀ e ∈ ((P.afterLeaves romOracle st w c h₀ ds parts).trace (P.ans t)).2, e.1.isLeft = false →
    (∃ i < P.n, e = ⟨.inr (.chal i (at' t.2.1 i)), at' t.2.2.1 i⟩) ∨
      ∃ j < P.maxNonce, e = ⟨.inr (.query (at' t.2.1 P.n) j), at' t.2.2.2 j⟩ := by
  intro e he hl
  rw [trace_afterLeaves] at he
  have hb := (P.slots_build (St := St) (Msg := Msg) (Leaf := Leaf) ds).mem_trace (P.ans t)
  have hr := P.streams_rounds t st w c P.n [] []
  have hk := (P.trace_rounds_key t st w c P.n [] [] (by simp)).1
  simp only [List.length_nil, zero_add] at hr hk
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with ((he | he) | rfl) | he
  · generalize (Comp.trace (P.ans t) (P.rounds romOracle st w c P.n (at' t.2.1 0) [] [])).1
      = o at he hk
    rcases o with _ | ⟨h, ms, xs⟩
    · cases he
    obtain rfl : h = at' t.2.1 P.n := hk _ rfl
    rw [trace_lastSteps_log] at he
    obtain ⟨j, h1, h2⟩ := P.streams_findNonce t _ _ _ e he
    exact .inr ⟨j, by simpa using h1, h2⟩
  · exact .inl (hr e he hl)
  · cases hl
  · obtain ⟨i, h, -⟩ := hb e he
    obtain ⟨_ | (_ | _), _⟩ := e 
    · cases hl
    all_goals cases h

theorem near_after {a b xs y y'} (hg : ∀ s, P.grind (at' y s) = P.grind (at' y' s) ∧
      P.pos (at' y s) = P.pos (at' y' s)) (st w c) (h₀ : D) (ds parts) :
    let o := fun y => (P.afterLeaves romOracle st w c h₀ ds parts).trace (P.ans (a, b, xs, y))
    (o y).1 = (o y').1 ∧ (o y).2.filter (·.1.isLeft) = (o y').2.filter (·.1.isLeft) := by
  have e : ∀ q : Q St Msg Leaf D, (∀ s, slotOf q ≠ .nonce s) →
      P.ans (a, b, xs, y) q = P.ans (a, b, xs, y') q := by
    rintro ((_ | _ | _ | _ | _) | (_ | ⟨_, s⟩)) h
    all_goals first | rfl | exact absurd rfl (h s)
  simp only [trace_afterLeaves]
  rw [trace_congr (c := Merkle.build ..) (H := P.ans (a, b, xs, y')) (H' := P.ans (a, b, xs, y)) fun x hx => e _ fun s hs => by
      obtain ⟨i, h, -⟩ := (P.slots_build (St := St) (Msg := Msg) (Leaf := Leaf) ds).mem_trace _ x hx
      simp [hs] at h,
    trace_congr (c := P.rounds ..) (H := P.ans (a, b, xs, y')) (H' := P.ans (a, b, xs, y))
      fun x hx => e _ fun s hs => by
      obtain ⟨i, -, -, h | h⟩ := (P.slots_rounds st w c _ _ _ _).mem_trace _ x hx <;> simp [hs] at h]
  generalize Comp.trace _ (P.rounds _ _ _ _ _ _ _ _) = r
  generalize Comp.trace _ (Merkle.build _ _ _) = b'
  obtain ⟨_ | ⟨h, ms, zs⟩, r2⟩ := r
  · exact ⟨rfl, rfl⟩
  have nil : ∀ y, ((P.lastSteps (St := St) (Leaf := Leaf) b'.1 parts (some (h, ms, zs))).trace
      (P.ans (a, b, xs, y))).2.filter (·.1.isLeft) = [] := fun y => by
    rw [trace_lastSteps_log, List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨j, -, rfl⟩ := P.streams_findNonce _ _ _ _ x hx
    simp
  refine ⟨?_, by simp only [List.filter_append, nil]⟩
  have := P.near_findNonce (t := (a, b, xs, y)) (t' := (a, b, xs, y')) hg h h P.maxNonce 0
  simp only [lastSteps, trace_seq]
  generalize (Comp.trace (P.ans (a, b, xs, y)) (P.findNonce _ _ _ _)).1 = o at this ⊢
  generalize (Comp.trace (P.ans (a, b, xs, y')) (P.findNonce _ _ _ _)).1 = o' at this ⊢
  rcases o with _ | ⟨n, x⟩ <;> rcases o' with _ | ⟨n', x'⟩ <;> simp at this
  · rfl
  · obtain ⟨rfl, e⟩ := this
    dsimp only
    rw [e]
    cases P.pos x' <;> rfl

theorem length_after (H) (st w c) (h₀ : D) (ds parts) :
    (((P.afterLeaves romOracle st w c h₀ ds parts).trace H).2.filter (·.1.isLeft)).length
      ≤ 2 ^ P.logN + P.n := by
  let G := gradedCost (Ans St Msg Leaf D X) fun q => if q.isLeft then 1 else 0
  have hh : ∀ q, G.le (romOracle.hash q) 1 := fun q => Cost.ask _
  have hx : ∀ q, G.le (romOracle.xof q) 0 := fun q => Cost.ask _
  have hn : ∀ h r s, G.le (P.findNonce romOracle h r s) 0 := fun h r => by
    induction r with
    | zero => exact fun _ => G.pure ..
    | succ r ih =>
      refine fun s => G.bind (k := 0) (hx _) fun x => ?_
      split
      exacts [G.pure .., ih _]
  have : 1 ≤ 2 ^ P.logN := Nat.one_le_two_pow
  refine Cost.trace (p := Sum.isLeft) (G.mono (G.bind (G.build (fun _ _ _ => hh _) ..) fun _ =>
    G.bind (hh _) fun _ => G.bind (k := 0 + 0) (Final.weighted_rounds hh (fun _ _ => hx _) P ..)
      fun o => ?_) (by omega)) H
  rcases o with _ | ⟨h₁, ms, xs⟩
  · exact G.pure ..
  refine G.bind (hn ..) fun o => ?_
  rcases o with _ | ⟨nonce, x⟩
  · exact G.pure ..
  dsimp only
  split <;> exact G.pure ..

variable (vw : List X → List ℕ → List Msg × List Leaf) (st : St) (h₀ : D)

/-- The streams in the simulator's log are those at its chain values. -/
theorem streams_asm (t : P.Tape D) : ∀ e ∈ (P.asm vw st h₀ t).2, e.1.isLeft = false →
    (∃ i < P.n, e = ⟨.inr (.chal i (at' t.2.1 i)), at' t.2.2.1 i⟩) ∨
      ∃ j < P.maxNonce, e = ⟨.inr (.query (at' t.2.1 P.n) j), at' t.2.2.2 j⟩ := by
  intro e he hl
  rcases List.mem_append.1 he with he | he
  · exact (P.script _).streams_after t st () () h₀ _ _ e he hl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; cases hl

theorem near_asm {a b xs y y'} (hg : ∀ s, P.grind (at' y s) = P.grind (at' y' s) ∧
      P.pos (at' y s) = P.pos (at' y' s)) :
    (P.asm vw st h₀ (a, b, xs, y)).1 = (P.asm vw st h₀ (a, b, xs, y')).1 ∧
      (P.asm vw st h₀ (a, b, xs, y)).2.filter (·.1.isLeft) =
        (P.asm vw st h₀ (a, b, xs, y')).2.filter (·.1.isLeft) := by
  have e1 : P.tapePos (D := D) (a, b, xs, y) = P.tapePos (a, b, xs, y') := by
    have := P.near_findNonce (St := St) (t := (a, b, xs, y)) (t' := (a, b, xs, y')) hg
      default default P.maxNonce 0
    unfold tapePos
    generalize (Comp.trace _ _).1 = o at this ⊢
    generalize (Comp.trace _ _).1 = o' at this ⊢
    rcases o with _ | ⟨_, _⟩ <;> rcases o' with _ | ⟨_, _⟩ <;> simp_all
  simp only [asm, assemble, e1, show P.tapeXs (D := D) (a, b, xs, y) = P.tapeXs (a, b, xs, y') from rfl]
  generalize vw _ _ = v
  have k := (P.script v.1).near_after (a := a) (b := b) (xs := xs) hg st () () h₀
    (fun i => at' a (2 ^ P.logN + i)) fun _ => v.2.map P.part
  refine ⟨k.1, ?_⟩
  rw [List.filter_append, List.filter_append]
  exact congrArg₂ _ k.2 rfl

theorem length_asm {l} (hl : ∀ x S, P.pos x = some S → S.length ≤ l) (t : P.Tape D) :
    ((P.asm vw st h₀ t).2.filter (·.1.isLeft)).length ≤ 2 ^ P.logN + P.n + l := by
  simp only [asm, assemble]
  rw [List.filter_append, List.length_append]
  refine add_le_add ((P.script _).length_after ..) ((List.length_filter_le ..).trans ?_)
  rw [List.length_map]
  refine (List.length_zip ▸ min_le_left _ _).trans ?_
  unfold tapePos
  split
  · rename_i x _
    cases e : P.pos x with
    | none => simp
    | some S => exact hl _ _ e
  · simp

/-- Under functions `H` and `H'` that differ only in unused parts of the nonces' streams, `simL` under `H'` gives the
result of `lazySim` under `H` with only the left entries of its log kept, and the stream entries of that log are answers
of `H`. -/
theorem eval_simL {H H' : ∀ q, Ans St Msg Leaf D X q} (h₁ : ∀ q, H' (.inl q) = H (.inl q))
    (h₂ : ∀ i h, H' (.inr (.chal i h)) = H (.inr (.chal i h)))
    (h₃ : ∀ h, ∀ s < P.maxNonce, P.grind (H' (.inr (.query h s))) = P.grind (H (.inr (.query h s))) ∧
      P.pos (H' (.inr (.query h s))) = P.pos (H (.inr (.query h s)))) (tree hs) :
    ∃ r, (P.lazySim vw st tree hs).eval H = PMF.pure r ∧ (∀ e ∈ r.2, e.1.isLeft = false → e.2 = H e.1) ∧
      (P.simL vw st tree hs).eval H' = PMF.pure (r.1, r.2.filter (·.1.isLeft)) := by
  have ev : ∀ (H : ∀ q, Ans St Msg Leaf D X q) {n} (f : Fin n → XQ D),
      (forFin fun i => romOracle.xof (f i)).eval H = PMF.pure fun i => H (.inr (f i)) :=
    fun H n f => eval_forFin_pure _ _ _ fun _ => rfl
  refine ⟨P.asm vw st (H (.inl (.init st))) (tree, fun i => hs i, fun i => H (.inr (.chal i (hs i))),
    fun s => H (.inr (.query (hs P.n) s))), ?_, fun e he hl => ?_, ?_⟩
  · simp only [lazySim, Comp.eval_bind, ev, PMF.pure_bind]
    exact PMF.pure_bind ..
  · rcases P.streams_asm vw st _ _ e he hl with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · simp only [at', dif_pos hi]
      erw [dif_pos (Nat.lt_succ_of_lt hi)]
    · simp only [at', dif_pos hi]
      erw [dif_pos (Nat.lt_succ_self _)]
  · obtain ⟨f, e1, -, e3⟩ := P.eval_search H' (hs P.n) P.maxNonce 0 default
    simp only [simL, Comp.eval_bind, ev, e1, PMF.pure_bind, h₂]
    refine (PMF.pure_bind ..).trans (congrArg PMF.pure ?_)
    have m : (fun s : Fin P.maxNonce => f s) =
        P.mix (fun s => H' (.inr (.query (hs P.n) s))) fun s => f s := funext fun s => by
      simp only [mix]
      split_ifs with r
      · exact e3 s (by omega) (by simp) fun i _ hi => by
          simpa [at', hi.trans s.2] using r i hi
      · rfl
    have n := P.near_asm vw st (H (.inl (.init st))) (a := tree) (b := fun i => hs i)
      (xs := fun i => H (.inr (.chal i (hs i)))) (y := fun s => H' (.inr (.query (hs P.n) s)))
      (y' := fun s => H (.inr (.query (hs P.n) s))) fun s => by
        by_cases e : s < P.maxNonce
        · simpa [at', e] using h₃ _ s e
        · simp [at', e]
    rw [m, asm_mix, h₁]
    exact Prod.ext n.1 n.2

end Nizk.Iop
end Sylvanite
