import Pingo.Seeds.Proof.Lock
import Pingo.Seeds.Witness.Sharing

/-! # The keys of locks: the game can be played, and two rules are needed

A program names a label, sums all honest parts and tests a guess of the key. A true check gives the key, and a false one
does not. If two views share key and blind, or if key and blind read one stream, false checks give the key. -/
noncomputable section
namespace Pingo.Seeds.Witness
open Finset Function Classical Common Pingo Pingo.Seeds Lock

variable {W F α : Type} {T f : ℕ} [Field F] {π : Places T F}

/-- A scene whose check value has the pieces `p`, with all known pieces and pads zero. -/
def bare (π : Places T F) (C : Finset (Fin T)) (hC : #C ≤ f) (i : Fin T) (p : Sets T f → F) : Scene π f :=
  ⟨C, hC, i, π.point p, value p, Proof.shares_point π p, 0, 0, 0⟩

lemma bare_term (C : Finset (Fin T)) (hC : #C ≤ f) (i : Fin T) (p : Sets T f → F) : (bare π C hC i p).term = 0 := by
  simp [Scene.term, bare, part, Proof.without_zero, Proof.point_zero, Proof.pads_zero]

/-- Asks the signers of a list for their parts, and goes on with the sum. -/
def askAll (w : W) : List (Fin T) → (F → Prog (Call W π f) (fun _ => Option F) α) → Prog (Call W π f) (fun _ => Option F) α
  | [], k => k 0
  | j :: l, k => .ask (.part w j) fun a => askAll w l fun z => k (a.getD 0 + z)

/-- Tests a guess of the key. -/
def tries (w : W) (x : F) : Prog (Call W π f) (fun _ => Option F) Bool := .ask (.test w x) fun a => .ret a.isSome

/-- Names a label, sums the honest parts to `z` and tests the guess `g z`. -/
def opener (s : Scene π f) (g : F → F) : Prog (Call Unit π f) (fun _ => Option F) Bool :=
  .ask (.name () s) fun _ => askAll () s.corruptᶜ.toList fun z => tries () (g z)

lemma realOn_law (streams : PMF (Cell W T f → F)) (A : Prog (Call W π f) (fun _ => Option F) α) :
    (realOn π f streams).law A = streams.bind fun t =>
      (lawWith (fun x r => .pure (step t r x)) A ⟨fun _ => none, fun _ => ∅⟩).map fun u => u.1 := by
  refine (PMF.bind_map _ _ _).trans ?_
  congr 1
  funext t
  exact Proof.law_tape (h := fun x ω r => step ω r x) t A _

lemma askAll_real (t : Cell W T f → F) {w : W} {s : Scene π f} (l : List (Fin T)) : ∀ r : Record W π f, r.scene w = some s →
    l.Nodup → (∀ j ∈ l, j ∉ s.corrupt ∧ j ∉ r.sent w) → ∃ r' : Record W π f, r'.scene = r.scene ∧
      (∀ w' ≠ w, r'.sent w' = r.sent w') ∧ ∀ k : F → Prog (Call W π f) (fun _ => Option F) α,
        lawWith (fun x r => .pure (step t r x)) (askAll w l k) r =
          lawWith (fun x r => .pure (step t r x)) (k (l.map (s.sends t w)).sum) r' := by
  induction l with
  | nil => exact fun r _ _ _ => ⟨r, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | cons j l ih =>
    intro r hs nd h
    obtain ⟨r', a, b, c⟩ := ih (Proof.sentBy r w j) hs nd.of_cons fun i hi => ⟨(h i (.tail _ hi)).1, fun m =>
      (Proof.mem_sentBy.1 m).elim (h i (.tail _ hi)).2 fun e => (List.nodup_cons.1 nd).1 (e.2 ▸ hi)⟩
    refine ⟨r', a, fun w' e => (b w' e).trans (update_of_ne e _ _), fun k => ?_⟩
    simp only [askAll, lawWith, step, hs, Option.elim_some, if_pos (h j (.head _)), PMF.pure_bind]
    exact c _

lemma askAll_honest (hT : 2 * f + 1 ≤ T) (t : Cell W T f → F) {w : W} {s : Scene π f} {r : Record W π f}
    (hs : r.scene w = some s) (h : r.sent w = ∅) : ∃ r' : Record W π f, r'.scene = r.scene ∧
      (∀ w' ≠ w, r'.sent w' = r.sent w') ∧ ∀ k : F → Prog (Call W π f) (fun _ => Option F) α,
        lawWith (fun x r => .pure (step t r x)) (askAll w s.corruptᶜ.toList k) r = lawWith (fun x r => .pure (step t r x))
          (k (s.term + s.secret t w + value (s.blinds t w) * s.delta)) r' := by
  rw [← Proof.closing W F T f π s t w hT, ← sum_map_toList]
  exact askAll_real t _ r hs (nodup_toList _) fun j hj => ⟨mem_compl.1 (mem_toList.1 hj), by simp [h]⟩

lemma tries_real (t : Cell W T f → F) {w : W} {s : Scene π f} {r : Record W π f} (hs : r.scene w = some s) {x : F}
    (h : s.secret t w = x) : (lawWith (fun x r => .pure (step t r x)) (tries w x) r).map (fun u => u.1) = .pure true := by
  simp [tries, lawWith, step, hs, h, PMF.pure_map]

lemma name_real (t : Cell W T f → F) {w : W} (s : Scene π f) {r : Record W π f} (h : r.scene w = none) :
    ∃ r' : Record W π f, r'.scene w = some s ∧ (∀ w' ≠ w, r'.scene w' = r.scene w') ∧ r'.sent = r.sent ∧
      ∀ k : Prog (Call W π f) (fun _ => Option F) α, lawWith (fun x r => .pure (step t r x)) (.ask (.name w s) fun _ => k) r =
        lawWith (fun x r => .pure (step t r x)) k r' :=
  ⟨⟨update r.scene w (some s), r.sent⟩, update_self w (some s) r.scene, fun _ e => update_of_ne e _ _, rfl, fun k => by
    rw [lawWith, PMF.pure_bind, step, if_pos h]⟩

lemma opener_real (hT : 2 * f + 1 ≤ T) (streams : PMF (Cell Unit T f → F)) (s : Scene π f) (g : F → F)
    (h : ∀ t ∈ streams.support, s.secret t () = g (s.term + s.secret t () + value (s.blinds t ()) * s.delta)) :
    (realOn π f streams).law (opener s g) = .pure true := by
  rw [realOn_law, ← PMF.bind_const streams (.pure true)]
  refine Proof.bind_congr_support _ fun t ht => ?_
  obtain ⟨r, a₀, -, b₀, c₀⟩ := name_real (α := Bool) t (w := ()) s (r := ⟨fun _ => none, fun _ => ∅⟩) rfl
  obtain ⟨r', a, -, c⟩ := askAll_honest (α := Bool) hT t a₀ (by rw [b₀])
  rw [opener, c₀, c]
  exact tries_real t (a ▸ a₀) (h t ht)

/-- **A true check gives the key.** With `Δ = 0` the sum of the honest parts less the term is the key, on any streams. -/
theorem release_opens (hT : 2 * f + 1 ≤ T) (streams : PMF (Cell Unit T f → F)) (s : Scene π f) (h : s.delta = 0) :
    (realOn π f streams).law (opener s (· - s.term)) = .pure true :=
  opener_real hT streams s _ fun t _ => by simp [h]

/-- Names a label and tests one guess. -/
def guess (s : Scene π f) (x : F) : Prog (Call Unit π f) (fun _ => Option F) Unit :=
  .ask (.name () s) fun _ => .ask (.test () x) fun _ => .ret ()

/-- **The stop can be reached.** It is noted exactly if the guess is the key of the honest keeper. -/
theorem stop_reached (streams : PMF (Cell Unit T f → F)) (s : Scene π f) (hi : s.keeper ∉ s.corrupt) (x : F) :
    (realOn π f streams).law ((·.2.2) <$> (guess s x).serve watch (⟨fun _ => none, fun _ => ∅⟩, False)) =
      streams.map fun t => s.secret t () = x := by
  rw [realOn_law, PMF.map]
  congr 1
  funext t
  have g : ¬ s.corrupt = univ := fun e => hi (e ▸ mem_univ _)
  by_cases h : s.secret t () = x <;>
    simp [guess, Prog.serve, watch, Prog.bind, Functor.map, lawWith, step, Record.Guards, hi, h, g, PMF.pure_map]

variable [Fintype F]

/-- No key is in the book, and no named check passes. -/
def Shut (b : Book W T F) : Prop := (∀ w, b.keys w = none) ∧ ∀ w p, b.scene w = some p → ¬ p.passes

lemma askAll_sim {w : W} {c : α} (l : List (Fin T)) : ∀ (k : F → Prog (Call W π f) (fun _ => Option F) α) (b : Book W T F),
    Shut b → (∀ z b', Shut b' → (lawWith simulate (k z) b').map Prod.fst = .pure c) →
    (lawWith simulate (askAll w l k) b).map Prod.fst = .pure c := by
  induction l with
  | nil => exact fun k b hb h => h 0 b hb
  | cons j l ih =>
    intro k b hb h
    simp only [askAll, lawWith, PMF.map_bind]
    rw [← PMF.bind_const (simulate (π := π) (f := f) (.part w j) b) (.pure c)]
    refine Proof.bind_congr_support _ fun u hu => ih _ _ ?_ fun z => h _
    cases hs : b.scene w with
    | none =>
      simp only [simulate, hs, Option.elim_none, PMF.mem_support_pure_iff] at hu
      rwa [hu]
    | some p =>
      simp only [simulate, hs, Option.elim_some, if_neg (hb.2 w p hs)] at hu
      split_ifs at hu
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
        exact hb
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
        exact hb
      · rwa [(PMF.mem_support_pure_iff _ _).1 hu]

lemma tries_sim (w : W) (x : F) {b : Book W T F} (hb : Shut b) :
    (lawWith simulate (tries (π := π) (f := f) w x) b).map Prod.fst = .pure false := by
  simp [tries, lawWith, simulate, hb.1, PMF.pure_map]

lemma name_sim {c : α} (w : W) {s : Scene π f} (hi : s.keeper ∉ s.corrupt) (hΔ : s.delta ≠ 0)
    {k : Prog (Call W π f) (fun _ => Option F) α} {b : Book W T F} (hb : Shut b)
    (h : ∀ b', Shut b' → (lawWith simulate k b').map Prod.fst = .pure c) :
    (lawWith simulate (.ask (.name w s) fun _ => k) b).map Prod.fst = .pure c := by
  simp only [lawWith, simulate, PMF.pure_bind, if_neg hi]
  split_ifs
  · refine h _ ⟨fun w' => by simp [update_apply, hb.1], fun w' p e => ?_⟩
    simp only [update_apply] at e
    split_ifs at e
    · obtain rfl := Option.some.inj e
      exact hΔ
    · exact hb.2 w' p e
  · exact h b hb

lemma opener_sim {s : Scene π f} (hi : s.keeper ∉ s.corrupt) (hΔ : s.delta ≠ 0) (g : F → F) :
    (simulated Unit π f).law (opener s g) = .pure false :=
  (PMF.pure_bind _ _).trans (name_sim () hi hΔ ⟨fun _ => rfl, nofun⟩ fun b hb =>
    askAll_sim _ _ b hb fun _ _ => tries_sim _ _)

omit [Fintype F] in
lemma askAll_calls {w : W} {o : Call W π f → Bool} (l : List (Fin T)) : ∀ (k : F → Prog (Call W π f) (fun _ => Option F) α)
    (n c : ℕ), (∀ j, (o (.part w j)).toNat = c) → (∀ z, Law.Calls o (k z) n) → Law.Calls o (askAll w l k) (c * l.length + n) := by
  induction l with
  | nil => exact fun k n c _ h => by simpa [askAll] using h 0
  | cons j l ih =>
    intro k n c hc h
    refine ⟨by rw [hc, List.length_cons, mul_add]; omega, fun a => ?_⟩
    rw [hc, List.length_cons, show c * (l.length + 1) + n - c = c * l.length + n by rw [mul_add]; omega]
    exact ih _ n c hc fun z => h _

/-- **A false check keeps the key, at the largest row.** With 17 signers, eight of them corrupt, an honest keeper and `Δ ≠ 0`,
each guess that is made from the sum of the nine honest parts passes with chance at most `173 · 2⁻²⁵⁵`. -/
theorem false_score_shut (s : Scene seventeen 8) (hC : #s.corrupt = 8) (hi : s.keeper ∉ s.corrupt) (hΔ : s.delta ≠ 0)
    (g : ZMod prime → ZMod prime) : ((real Unit seventeen 8 reduced).law (opener s g) true).toReal ≤ 173 / 2 ^ 255 := by
  have len : s.corruptᶜ.toList.length = 9 := by rw [length_toList, card_compl, hC]; rfl
  have h := Proof.nearPrime Unit Bool 17 8 seventeen (opener s g) 9 1 le_rfl
    ⟨Nat.zero_le _, fun _ => by
      have := askAll_calls (π := seventeen) (f := 8) (w := ()) (o := Call.shows) s.corruptᶜ.toList (fun z => tries () (g z)) 0 1
        (fun _ => rfl) fun z => ⟨le_rfl, fun _ => trivial⟩
      rwa [len] at this⟩
    ⟨Nat.zero_le _, fun _ => by
      have := askAll_calls (π := seventeen) (f := 8) (w := ()) (o := Call.tests) s.corruptᶜ.toList (fun z => tries () (g z)) 1 0
        (fun _ => rfl) fun z => ⟨le_rfl, fun _ => trivial⟩
      rwa [len] at this⟩
  have e := (abs_le.1 ((abs_apply_sub_le _ _ true).trans h)).2
  rw [opener_sim hi hΔ, PMF.pure_apply_of_ne _ _ (by simp), ENNReal.toReal_zero, sub_zero] at e
  exact e.trans (by norm_num)

/-- **Such scenes exist**, for each check value. -/
theorem scene_exists (Δ : ZMod prime) :
    ∃ s : Scene seventeen 8, #s.corrupt = 8 ∧ s.keeper ∉ s.corrupt ∧ s.delta = Δ :=
  ⟨bare seventeen (Iio 8) (by simp) 8 (Pi.single ⟨Iio 8, by simp⟩ 1 * fun _ => Δ), by simp [bare], by simp [bare], by
    simp [bare, value, ← sum_mul]⟩

/-- The streams when the blind reads the places of the key. -/
def oneStream : Cell W T f → Cell W T f
  | (w, .inr (.inl U)) => (w, .inl U)
  | c => c

/-- **Control: key and blind from one stream let a false score pass.** With `f` corrupt signers, an honest keeper and
`Δ ∉ {0, -1}`, the sum of the honest parts over `1 + Δ` is the key, while the simulator rejects the guess. -/
theorem one_stream_opens (hT : 2 * f + 1 ≤ T) (streams : PMF (Cell Unit T f → F)) (C : Finset (Fin T)) (hC : #C = f)
    (i : Fin T) (hi : i ∉ C) (p : Sets T f → F) (h0 : value p ≠ 0) (h1 : 1 + value p ≠ 0) :
    (realOn π f (streams.map (· ∘ oneStream))).law (opener (bare π C hC.le i p) (· / (1 + value p))) = .pure true ∧
    (simulated Unit π f).law (opener (bare π C hC.le i p) (· / (1 + value p))) = .pure false := by
  refine ⟨opener_real hT _ _ _ fun t ht => ?_, opener_sim hi h0 _⟩
  obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
  have e : value ((bare π C hC.le i p).blinds (t ∘ oneStream) ()) = (bare π C hC.le i p).secret (t ∘ oneStream) () := by
    refine sum_congr rfl fun U _ => ?_
    change (if Hidden C U then t ((), .inl U) else 0) = if i ∈ U.1 then 0 else if Hidden C U then t ((), .inl U) else 0
    by_cases a : Hidden C U
    · rw [if_neg (c := i ∈ U.1) (eq_of_subset_of_card_le a (by rw [hC, U.2]) ▸ hi)]
    · simp [a]
  rw [e, bare_term, eq_div_iff h1]
  simp only [bare]
  ring

/-- The streams when all views read the key and the blind of the first. -/
def oneBlind : Cell Bool T f → Cell Bool T f
  | (_, .inl U) => (false, .inl U)
  | (_, .inr (.inl U)) => (false, .inr (.inl U))
  | c => c

/-- Names two labels, sums the honest parts under each, and solves for the key. -/
def twice (s s' : Scene π f) : Prog (Call Bool π f) (fun _ => Option F) Bool :=
  .ask (.name false s) fun _ => .ask (.name true s') fun _ => askAll false s.corruptᶜ.toList fun z =>
    askAll true s'.corruptᶜ.toList fun z' => tries false ((z * s'.delta - z' * s.delta) / (s'.delta - s.delta))

/-- **Control: one key and blind for two views give the key.** After two false checks with unlike values the two sums give the
key of an honest keeper, while the simulator rejects the guess. -/
theorem one_blind_opens (hT : 2 * f + 1 ≤ T) (streams : PMF (Cell Bool T f → F)) (C : Finset (Fin T)) (hC : #C ≤ f)
    (i : Fin T) (hi : i ∉ C) (p p' : Sets T f → F) (h0 : value p ≠ 0) (h0' : value p' ≠ 0) (h : value p ≠ value p') :
    (realOn π f (streams.map (· ∘ oneBlind))).law (twice (bare π C hC i p) (bare π C hC i p')) = .pure true ∧
    (simulated Bool π f).law (twice (bare π C hC i p) (bare π C hC i p')) = .pure false := by
  refine ⟨?_, (PMF.pure_bind _ _).trans (name_sim false hi h0 ⟨fun _ => rfl, nofun⟩ fun b hb => name_sim true hi h0' hb
    fun b hb => askAll_sim _ _ b hb fun _ b hb => askAll_sim _ _ b hb fun _ _ => tries_sim _ _)⟩
  rw [realOn_law, ← PMF.bind_const (streams.map (· ∘ oneBlind)) (.pure true)]
  refine Proof.bind_congr_support _ fun t ht => ?_
  obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
  obtain ⟨r, a, b, c, d⟩ := name_real (α := Bool) (t ∘ oneBlind) (w := false) (bare π C hC i p)
    (r := ⟨fun _ => none, fun _ => ∅⟩) rfl
  obtain ⟨r', a', b', c', d'⟩ := name_real (α := Bool) (t ∘ oneBlind) (w := true) (bare π C hC i p') (b true (by simp))
  have a₀ := (b' false (by simp)).trans a
  obtain ⟨r₁, a₁, b₁, c₁⟩ := askAll_honest (α := Bool) hT (t ∘ oneBlind) a₀ (by rw [c', c])
  obtain ⟨r₂, a₂, -, c₂⟩ := askAll_honest (α := Bool) hT (t ∘ oneBlind) (r := r₁) (a₁ ▸ a') (by rw [b₁ true (by simp), c', c])
  rw [twice, d, d', c₁, c₂]
  refine tries_real _ (a₂ ▸ a₁ ▸ a₀) ?_
  rw [bare_term, bare_term, eq_div_iff (show (bare π C hC i p').delta - (bare π C hC i p).delta ≠ 0 from sub_ne_zero.2 h.symm),
    show (bare π C hC i p').secret (t ∘ oneBlind) true = (bare π C hC i p).secret (t ∘ oneBlind) false from rfl,
    show (bare π C hC i p').blinds (t ∘ oneBlind) true = (bare π C hC i p).blinds (t ∘ oneBlind) false from rfl]
  simp only [bare]
  ring

end Pingo.Seeds.Witness
