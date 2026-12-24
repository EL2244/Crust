import Adaptive.Records.Proof.Rel
/-! # One call, in the game on records and under the simulator -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Net
open scoped ENNReal
variable {G I α S T β : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] {E : Env G RG}
abbrev Table (N : Net G RG I α) (S T : Type) := Tab (Cell.Val (N := N) (S := S) (T := T))
abbrev evR (E : Env G RG) (q : Prog (G ⊕ N.Cell S T) (Two RG Cell.Val) β) := ev E.answer Cell.law q
abbrev evI (E : Env G RG) (q : N.Code S T β) := ev (under E.answer N.frames) Cell.law q
variable {r : ℕ} {σ : N.St} {s : N.Sim S T} {A U : Table N S T} {e : E.σ} {c : ℝ≥0∞}

theorem ev_below (x : N.Ideal) (F) : evI E (below x) U (σ, e) F =
    mean (lawWith E.answer (N.frames x σ) e) fun y => F y.1.1 U (y.1.2, y.2) := by
  refine (ev_up (g := under E.answer N.frames) x F).trans ?_
  rw [under, mean_map]
theorem ev_step (x : N.Ideal) (F) : evI E (s.step x) U (σ, e) F =
    mean (lawWith E.answer (N.frames x σ) e) fun y => F (y.1.1, { s with seen := N.shown y.1.2 }) U (y.1.2, y.2) := by
  simp only [evI, Sim.step, ev_bind, ev_pure]
  refine (ev_below x _).trans (mean_congr _ fun y _ => (ev_below _ _).trans ?_)
  exact mean_lawWith_pure ..
omit [Fintype T] [Nonempty T] in
theorem later_refl (σ : N.St) : N.Later σ σ := ⟨List.prefix_rfl, fun _ => id⟩
theorem later_take (hg : N.Grows) (p q m) : ∀ y ∈ (lawWith E.answer (N.take p q m σ) e).support, N.Later σ y.1.2 :=
  lawWith_leaves (hg.2 p q m σ) e
theorem later_pub (hg : N.Grows) (x : N.Pub) : ∀ y ∈ (lawWith E.answer (N.pub x σ) e).support, N.Later σ y.1.2 := by
  intro y hy
  rcases x with x | a | ⟨p, q, m⟩ | _
  · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy; exact later_refl _
  · exact lawWith_leaves (hg.1 a σ) e y hy
  · simp only [pub] at hy; split at hy
    · obtain ⟨z, m, rfl⟩ := mem_lawWith_map.1 hy; exact later_take hg _ _ _ z m
    · rw [mem_lawWith_pure.1 hy]; exact later_refl _
  · rw [mem_lawWith_pure.1 hy]; exact later_refl _

theorem read_both (h : Rel σ s A U) {z : N.Cell S T} (bare : z.slot.Bare (N.fell σ)) (eq : A z = U z) {F F'}
    (H : ∀ v A' U', Rel σ s A' U' → F v A' e ≤ F' v U' (σ, e) + c) :
    evR E (cell z) A e F ≤ evI E (cell z) U (σ, e) F' + c := by
  rcases n : A z with _ | v
  · rw [evR, evI, ev_none n, ev_none (eq ▸ n), ← mean_add_const]
    exact mean_mono _ fun v _ => H v _ _ (h.both bare n v)
  · rw [evR, evI, ev_some n, ev_some (eq ▸ n)]; exact H v _ _ h
theorem read_step (h : Rel σ s A U) (z : N.Cell S T) (bare : z.slot.Bare (N.fell σ)) {F F'}
    (H : ∀ v A' U', Rel σ s A' U' → F v A' e ≤ F' v U' (σ, e) + c) :
    evR E (cell z) A e F ≤ evI E (s.read z) U (σ, e) F' + c := by
  rcases z with ⟨k, b⟩ | ⟨k, t⟩
  · simp only [Sim.read]
    generalize f : List.find? _ (s.wires k) = o; rcases o with _ | w
    · refine read_both h bare (h.tags k b fun w m a => ?_) H
      exact absurd (h.plain (k := k) bare a) (by simpa using List.find?_eq_none.1 f w m)
    · obtain ⟨b', a, x, -⟩ := h.made k w (List.mem_of_find?_eq_some f)
      have : b' = b := Option.some.inj ((h.plain (k := k) bare a).symm.trans (by simpa using List.find?_some f))
      subst this
      rw [evR, ev_some x]; exact (H _ _ _ h).trans_eq (congrArg (· + c) (ev_pure ..).symm)
  · simp only [Sim.read]
    generalize f : List.find? _ (s.wires k) = o; rcases o with _ | w
    · exact read_both h bare (h.pads k t fun w m => by simpa using List.find?_eq_none.1 f w m) H
    · obtain ⟨b', a, -, y⟩ := h.made k w (List.mem_of_find?_eq_some f)
      have : w.2.1 = t := by simpa using List.find?_some f
      subst this
      rw [evR, ev_some y]
      refine (H _ _ _ h).trans_eq (congrArg (· + c) ?_)
      rw [Option.elim, h.plain (k := k) bare a]; exact (ev_pure ..).symm
theorem seal_bare (h : Rel σ s A U) {k : N.Slot S} (bare : k.Bare (N.fell σ)) (b) {F F'}
    (H : ∀ v A' U', Rel σ s A' U' → F v A' e ≤ F' v U' (σ, e) + c) :
    evR E (sealBy cell k b) A e F ≤ evI E (sealBy s.read k b) U (σ, e) F' + c := by
  simp only [evR, evI, sealBy, ev_bind, ev_pure]
  exact read_step h (.tag k b) bare fun t _ _ h => read_step h (.pad k t) bare fun p _ _ h => H _ _ _ h
theorem open_bare (h : Rel σ s A U) {k : N.Slot S} (bare : k.Bare (N.fell σ)) (t b) {F F'}
    (H : ∀ v A' U', Rel σ s A' U' → F v A' e ≤ F' v U' (σ, e) + c) :
    evR E (openBy cell k t b) A e F ≤ evI E (openBy s.read k t b) U (σ, e) F' + c := by
  simp only [evR, evI, openBy, ev_bind, ev_pure]
  exact read_step h (.pad k t) bare fun p _ _ h => read_step h (.tag k (b - p)) bare fun _ _ _ h => H _ _ _ h

/-- One over the number of tags. -/
abbrev rate (T : Type) [Fintype T] : ℝ≥0∞ := (Fintype.card T : ℝ≥0∞)⁻¹
/-- The clashes that are still allowed, at that rate. -/
def spare (T : Type) [Fintype T] (r n : ℕ) : ℝ≥0∞ := (r - n : ℕ) * rate T
theorem ev_twin (i : ℕ) (l : List (ℕ × β)) (K) : ∃ o, evI E (twin i l) U (σ, e) K = K o U (σ, e) ∧
    (o = none → ∀ w ∈ l, (N.out σ)[w.1]? ≠ (N.out σ)[i]?) ∧ ∀ x, o = some x → ∃ w ∈ l, (N.out σ)[w.1]? = (N.out σ)[i]? ∧ w.2 = x := by
  induction l with
  | nil => exact ⟨none, ev_pure .., by simp, by simp⟩
  | cons w l ih =>
    obtain ⟨o, a, b, d⟩ := ih
    have step : evI E (twin i (w :: l)) U (σ, e) K =
        evI E (if (N.out σ)[w.1]? = (N.out σ)[i]? then pure (some w.2) else twin i l) U (σ, e) K :=
      (ev_bind ..).trans ((ev_below _ _).trans (by
        rw [frames, mean_lawWith_pure]
        by_cases q : (N.out σ)[w.1]? = (N.out σ)[i]? <;> simp only [q, if_true, if_false]))
    by_cases q : (N.out σ)[w.1]? = (N.out σ)[i]?
    · exact ⟨some w.2, by rw [step, if_pos q]; exact ev_pure .., by simp, by rintro _ ⟨⟩; exact ⟨w, by simp, q, rfl⟩⟩
    · exact ⟨o, by rw [step, if_neg q, a], fun n => by simpa [q] using b n,
        fun x n => let ⟨w', m, y⟩ := d x n; ⟨w', List.mem_cons_of_mem _ m, y⟩⟩
theorem seal_hidden (h : Rel σ s A U) (few : s.count ≤ r) {k : N.Slot S} (hid : ¬ k.Bare (N.fell σ)) {i b} (a : At σ k i b)
    {F : T × N.Body k.hd → N.Tally S → Table N S T → E.σ → ℝ≥0∞} {F'} (one : ∀ v u A e, F v u A e ≤ 1)
    (dead : ∀ v u A e, r < u.2 → F v u A e = 0)
    (H : ∀ v s' A' U', Rel σ s' A' U' → s'.count ≤ r → F v (tally s') A' e ≤ F' (some v, s') U' (σ, e) + (c + spare T r s'.count)) :
    evR E (sealBy cell k b) A e (fun v => F v (book (tally s) k i)) ≤ evI E (s.madeUp r i k) U (σ, e) F' + (c + spare T r s.count) := by
  have old {w} (m : w ∈ s.wires k) (a' : At σ k w.1 b) (K) : evR E (sealBy cell k b) A e K = K w.2 A e := by
    obtain ⟨b', a'', x, y⟩ := h.made k w m
    obtain rfl := a'.unique a''
    simp only [evR, sealBy, ev_bind, ev_pure]
    rw [ev_some x, ev_some y, add_sub_cancel]
  simp only [Sim.madeUp]
  generalize f : List.find? _ (s.wires k) = o; rcases o with _ | w
  swap
  · have m := List.mem_of_find?_eq_some f
    obtain rfl : w.1 = i := by simpa using List.find?_some f
    rw [old m a, book, if_pos (show w.1 ∈ (tally s).1 k from List.mem_map_of_mem m)]
    exact (H _ _ _ _ h few).trans_eq (congrArg (· + _) (ev_pure ..).symm)
  have new : ∀ w ∈ s.wires k, w.1 ≠ i := fun w m => by simpa using List.find?_eq_none.1 f w m
  by_cases room : s.count + (s.wires k).length ≤ r
  swap
  · refine le_trans (le_of_eq ((mean_congr _ fun y _ => dead _ _ _ _ ?_).trans (mean_const ..))) zero_le
    rw [book_new new (Classical.arbitrary _, 0)]; exact not_le.1 room
  have less : spare T r (s.count + (s.wires k).length) + (s.wires k).length * rate T = spare T r s.count := by
    rw [spare, spare, ← add_mul, ← Nat.cast_add]; congr 2; omega
  simp only [if_pos room, evI, ev_bind]
  obtain ⟨o, eo, o1, o2⟩ := ev_twin (E := E) (U := U) (σ := σ) (e := e) i (s.wires k) _
  rw [show ev _ _ (twin _ _) _ _ _ = _ from eo]
  rcases o with _ | x
  · have n : ∀ w ∈ s.wires k, ¬ At σ k w.1 b := fun w m a' => o1 rfl w m (a'.trans a.symm)
    simp only [evR, sealBy, ev_bind, ev_pure, Option.elim]
    rw [ev_none ((h.tags k b n).trans (h.hid (.tag k b) hid)), ev_map, ev_sample, mean_unif_prod, ← less, ← add_assoc c, ← add_assoc,
      ← mean_add_const]
    have bad : mean (unif T) (fun t => ind (t ∈ {t | t ∈ (s.wires k).map (·.2.1)})) ≤ (s.wires k).length * rate T := by
      refine (mean_unif_set _ _ ?_).trans_eq (div_eq_mul_inv ..)
      rw [show {t | t ∈ (s.wires k).map (·.2.1)} = (((s.wires k).map (·.2.1)).toFinset : Set T) by ext; simp,
        Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (List.toFinset_card_le _).trans (by simp)
    refine (mean_le_add_bad (unif T) (B := fun t => t ∈ {t | t ∈ (s.wires k).map (·.2.1)})
      (fun t => ev_le_one _ fun _ _ _ => one ..) fun t _ nt => ?_).trans (add_le_add le_rfl bad)
    have nt' : ∀ w ∈ s.wires k, w.2.1 ≠ t := fun w m x => nt (List.mem_map.2 ⟨w, m, x⟩)
    rw [ev_none ((update_of_ne (by simp) ..).trans ((h.pads k t nt').trans (h.hid (.pad k t) hid))),
      ← mean_unif_equiv (Equiv.addLeft b) fun p => F' (some (t, p), _) U (σ, e), ← mean_add_const]
    refine mean_mono _ fun p _ => ?_
    rw [book_new new (t, b + p)]
    exact H _ _ _ _ (h.fresh a n nt' p _) room
  · obtain ⟨w, m, q, rfl⟩ := o2 x rfl
    have a' : At σ k w.1 b := q.trans a
    rw [old m a', book_new new w.2, Option.elim, ev_map, ev_pure]
    exact (H _ _ _ _ (h.again a m a' _) room).trans (by gcongr; exact le_self_add.trans less.le)
/-- A record that was not made passes with the chance of a guess, and the reads of the test change nothing else. -/
theorem open_false (h : Rel σ s A U) {k : N.Slot S} (hid : ¬ k.Bare (N.fell σ)) {t : T} {x : N.Body k.hd}
    (n : ∀ w ∈ s.wires k, w.2 ≠ (t, x)) {F : Option (N.Body k.hd) → Table N S T → E.σ → ℝ≥0∞} (one : ∀ v A e, F v A e ≤ 1)
    (early : Early Cell.law fun A => F none A e) : evR E (openBy cell k t x) A e F ≤ F none A e + rate T := by
  have key (p) (A' : Table N S T) (tg : A' (.tag k (x - p)) = A (.tag k (x - p)))
      (pd : ∀ p', A (.pad k t) = some p' → p' = p) : evR E (cell (.tag k (x - p))) A' e
      (fun t' A e => F (if t' = t then some (x - p) else none) A e) ≤ F none A' e + rate T := by
    rcases v : A' (.tag k (x - p)) with _ | t'
    · rw [evR, ev_none v, show F none A' e = _ from early A' _ v]
      refine (mean_le_add_bad (unif T) (B := (· = t)) (fun _ => one ..) fun t' _ ne => by rw [if_neg ne]).trans ?_
      rw [mean_ind_eq, unif_apply]; rfl
    · rw [evR, ev_some v, if_neg]
      · exact le_self_add
      rintro rfl
      by_cases ex : ∀ w ∈ s.wires k, ¬ At σ k w.1 (x - p)
      · rw [tg, h.tags k _ ex, h.hid (.tag k _) hid] at v; cases v
      · push Not at ex
        obtain ⟨w, m, a⟩ := ex
        obtain ⟨b', a', y, z⟩ := h.made k w m
        obtain rfl := a.unique a'
        obtain rfl : w.2.1 = t' := Option.some.inj (y.symm.trans (tg.symm.trans v))
        have := pd _ z
        exact n w m (Prod.ext rfl (by rw [sub_eq_iff_eq_add] at this; simpa using this))
  simp only [evR, openBy, ev_bind, ev_pure]
  rcases v : A (.pad k t) with _ | p
  · rw [ev_none v, show F none A e = _ from early A _ v, ← mean_add_const]
    exact mean_mono _ fun p _ => key p _ (update_of_ne (by simp) ..) fun _ e => by rw [v] at e; cases e
  · rw [ev_some v]; exact key p A rfl fun _ e => by rw [v] at e; exact (Option.some.inj e).symm

/-- What a call may cost. -/
def cost : N.Real S T → ℝ≥0∞ | .open .. => rate T | _ => 0
theorem step (hg : N.Grows) (x : N.Real S T) (h : Rel σ s A U) (few : s.count ≤ r) {F F'} {c₀ : ℝ≥0∞} (one : ∀ y A e, F y A e ≤ 1)
    (early : ∀ y e, Early Cell.law fun A => F y A e) (dead : ∀ y σ u A e, r < u.2 → F (y, σ, u) A e = 0)
    (H₀ : ∀ y σ' s' A' U' e', Rel σ' s' A' U' → s'.count ≤ r →
      F (y, σ', tally s') A' e' ≤ F' (y, s') U' (σ', e') + (c₀ + spare T r s'.count)) :
    evR E (records x (σ, tally s)) A e F ≤ evI E (Sim.host r x s) U (σ, e) F' + (c₀ + spare T r s.count) + cost x := by
  have H (y σ' v A' U' e') (h' : Rel σ' ⟨v, s.wires, s.count⟩ A' U') := H₀ y σ' ⟨v, s.wires, s.count⟩ A' U' e' h' few
  dsimp only at H
  generalize hc : c₀ + spare T r s.count = c at H ⊢
  have stay (y) : F (y, σ, tally s) A e ≤ evI E (pure (y, s)) U (σ, e) F' + c + cost x :=
    ((H y _ _ _ _ _ h).trans_eq (congrArg (· + c) (ev_pure ..).symm)).trans le_self_add
  rcases x with x | ⟨i, k⟩ | ⟨p, k, t, x⟩ | z
  · have move : evR E (records (.pub x) (σ, tally s)) A e F ≤ evI E (s.step (.pub x)) U (σ, e) F' + c := by
      rw [ev_step, ← mean_add_const]
      simp only [evR, records, ev_map, ev_left]
      exact mean_mono _ fun y m => H _ _ _ _ _ _ (h.later (later_pub hg x y m))
    refine le_trans ?_ le_self_add
    rcases x with y | a | ⟨p, q, m⟩ | _
    · simp only [evR, evI, records, Sim.host, ev_map, ev_left]
      rw [show ev _ _ (below _) _ _ _ = _ from ev_below _ _, ← mean_add_const]
      simp only [frames, pub, mean_lawWith_map]
      exact mean_mono _ fun y _ => H _ _ _ _ _ _ h
    all_goals exact move
  · simp only [records, Sim.host, h.seen, at_iff_head]
    rcases pk : pick fun b => (N.out σ)[i]? = some (k.src, k.dst, ⟨k.hd, b⟩) with _ | b
    · rw [if_neg (show ¬ ∃ b, At σ k i b from fun ⟨b, a⟩ => pick_none pk b a)]; exact (ev_pure ..).trans_le (stay _)
    · have a : At σ k i b := pick_some pk
      simp only [if_pos (Exists.intro b a), evR, ev_map]
      by_cases bare : k.Bare (N.fell σ)
      · rw [if_pos bare, if_pos (show k.Bare (N.shown σ).fell from bare), evI, ev_map, h.plain bare a]
        refine le_trans (seal_bare h bare b fun v _ _ h => ?_) le_self_add
        exact H (some v) _ _ _ _ _ h
      · rw [if_neg bare, if_neg (show ¬ k.Bare (N.shown σ).fell from bare), ← hc]
        exact (seal_hidden h few bare a (F := fun v u => F (some v, σ, u)) (fun _ _ _ _ => one ..) (fun _ _ _ _ => dead _ _ _ _ _)
          fun v s' _ _ h l => H₀ _ _ _ _ _ _ h l).trans le_self_add
  · simp only [records, Sim.host, h.seen]
    by_cases own : N.owner σ p = some k.dst
    · rw [if_pos own, if_pos (show (N.shown σ).owner p = _ from own)]
      simp only [evR, ev_bind]
      split
      · next bare =>
        simp only [evI, ev_bind]
        refine (open_bare h bare t x fun v A' U' h' => ?_).trans le_self_add
        rcases v with _ | b
        · exact (ev_pure ..).trans_le ((H _ _ _ _ _ _ h').trans_eq (congrArg (· + c) (ev_pure ..).symm))
        · refine le_trans ?_ (add_le_add_left (ev_step _ _).ge c)
          simp only [ev_map, ev_left, frames, pub]
          rw [if_pos ⟨k.dst, own, bare⟩, mean_lawWith_map, ← mean_add_const]
          exact mean_mono _ fun y m => H _ _ _ _ _ _ (h'.later (later_take hg _ _ _ y m))
      · next hid =>
        generalize f : List.find? _ (s.wires k) = o; rcases o with _ | w
        · refine (open_false h hid (fun w m => by simpa using List.find?_eq_none.1 f w m) (fun v _ _ => ev_le_one _ one) ?_).trans ?_
          · simpa only [ev_pure] using early _ e
          · simp only [ev_pure, evI]; exact add_le_add_left (H _ _ _ _ _ _ h) _
        · obtain ⟨b, a, y, z⟩ := h.made k w (List.mem_of_find?_eq_some f)
          have : w.2 = (t, x) := by simpa using List.find?_some f
          rw [this] at y z
          simp only [openBy, ev_bind, ev_pure]
          rw [ev_some z, ev_some (by rw [sub_sub_cancel]; exact y), if_pos rfl, sub_sub_cancel]
          refine le_trans ?_ (le_self_add.trans' (add_le_add_left (ev_step _ _).ge c))
          unfold At at a
          simp only [ev_map, ev_left, frames, a, if_pos own, mean_lawWith_map]
          rw [← mean_add_const]
          exact mean_mono _ fun y m => H _ _ _ _ _ _ (h.later (later_take hg _ _ _ y m))
    · rw [if_neg own, if_neg (show ¬ (N.shown σ).owner p = _ from own)]; exact (ev_pure ..).trans_le (stay _)
  · simp only [records, Sim.host, h.seen]
    by_cases bare : z.slot.Bare (N.fell σ)
    · rw [if_pos bare, if_pos (show z.slot.Bare (N.shown σ).fell from bare)]
      simp only [evR, evI, ev_map]
      refine le_trans (read_step h z bare fun v _ _ h => ?_) le_self_add
      exact H (some v) _ _ _ _ _ h
    · rw [if_neg bare, if_neg (show ¬ z.slot.Bare (N.shown σ).fell from bare)]; exact (ev_pure ..).trans_le (stay _)
end Adaptive.Records
