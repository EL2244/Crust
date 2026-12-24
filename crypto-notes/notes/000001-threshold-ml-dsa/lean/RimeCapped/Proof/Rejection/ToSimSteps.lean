import RimeCapped.Proof.Rejection.ToSimBase
/-! # The simulator follows the ideal engine: calls of H, books, draws and refinements -/
noncomputable section
namespace RimeCapped.Reject.Follow
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} (κ : Choice) (A : Mat) (g : Seed → Out) (x : Pair)

abbrev Whole (ρ : Row) := Shared ρ × (ℕ → Option (Rec ρ × Hid ρ))
abbrev late (ρ : Row) := Box.answer false (knows ρ x) A
/-- From states that match, the step of the engine's host lies below that of the simulator. -/
def Follows (c : Core.Call ρ) : Prop := ∀ (u : Whole ρ) s b T (F : c.Reply × Whole ρ → ℝ≥0∞) (K : c.Reply × Sim.State ρ → Box.Player ρ Prop),
  Link A g x u s b T → (∀ r u' s' b' T', u'.1.lost ∨ Link A g x u' s' b' T' → F (r, u') ≤ worth (late A x ρ) (K (r, s')) T' b') →
  mean (step κ A g x (early A x) c u.1 (u.2 (touch c u.1))) (fun r => F (r.1, r.2.1, update u.2 (touch c u.1) r.2.2)) ≤
    worth (late A x ρ) (Sim.answer A (fun _ => image A (whole x)) c s >>= K) T b
variable {κ A g x}
theorem elim_no {β γ : Type} (a : Option β) (p : γ) (f : β → γ) : (a.filter fun _ => false).elim p f = p := by cases a <;> rfl
theorem late_refine {b : Box.State (knows ρ x)} {j ℓ arm k z} (hb : b.entries j = some ⟨ℓ, arm, k, z, none⟩) (I : Places ρ.m) :
    late A x ρ (.refine j I) b = (idealFiner k I).map fun r =>
      (r, { b with entries := update b.entries j (some ⟨ℓ, arm, k, z, some (r.map (I, ·))⟩) }) := by
  simp only [Box.answer, hb, elim_no]; rfl
theorem late_draw {b : Box.State (knows ρ x)} {ℓ arm} (h : b.books.MayDraw ℓ) (h' : ∀ v ∈ arm, Peak ρ.P v.1) :
    late A x ρ (.draw ℓ arm) b = (unif ρ.Index).map fun k => (some (some k),
      { b with books := b.books.drawn 1, entries := update b.entries b.books.att (some ⟨ℓ, arm, k, 0, none⟩) }) := by
  simp only [Box.answer, if_pos (And.intro h h'), elim_no, Functor.map_map]; rfl
theorem late_release {b : Box.State (knows ρ x)} {j ℓ c t k z I r} (hb : b.entries j = some ⟨ℓ, some (c, t), k, z, some (some (I, r))⟩) :
    late A x ρ (.release j) b = if b.books.MayAnswer ℓ then
      (onCoset 0 A (turn ρ.υ1 ρ.υ2 c (real x) - turn 1 1 c (fraction x)) I (point k + modq r + t)).map fun z =>
        (some z, { b with books := b.books.answered ℓ I c }) else .pure (none, b) := by
  simp only [Box.answer, hb, Bool.false_eq_true, if_false]; rfl
theorem early_draw (φ : ρ.Low × (early (ρ := ρ) A x).H → ℝ≥0∞) : mean (early A x).draw φ =
    mean (unif ρ.Index) fun k => mean (tossed ρ) fun b => φ (low k, (k, 0), b) :=
  (mean_bind ..).trans (congrArg _ (funext fun _ => mean_map ..))
theorem early_refine (l : ρ.Low) (I : Places ρ.m) (h : Hid ρ) (φ) :
    mean ((early A x).refine l I h) φ = mean (idealFiner h.1.1 I) fun r => φ (r.isSome, (h.1.1, r.getD 0), h.2) := mean_map ..
theorem early_shown (l : ρ.Low) (I) (h : Hid ρ) (φ) : mean ((early A x).shown l I h) φ = φ h.1.1 := mean_pure ..
theorem early_reveal (l : ρ.Low) (I) (h : Hid ρ) (φ) : mean ((early A x).reveal l I h) φ =
    mean (h.2.elim (unif Out) .pure) fun o => φ (h.1.1, h.1.2, o, (0, 0), h.2.map fun _ => 0) := mean_map ..
theorem early_flag (I : Places ρ.m) (w c) (h : Hid ρ) (φ) : mean ((early A x).flag I w c h) φ = φ (if h.2.isSome then some h else none) :=
  mean_pure ..
theorem early_release (I : Places ρ.m) (w c) (h : Hid ρ) (φ) : mean ((early A x).release I w c h) φ =
    mean (onCoset 0 A (turn ρ.υ1 ρ.υ2 c (real x) - turn 1 1 c (fraction x)) I (w + scale c (image A (whole x)))) fun z => φ z.1 := mean_map ..

theorem follows_hash (y : Bytes) : Follows κ A g x (.hash y : Core.Call ρ) := by
  intro u s b T F K L H
  simp only [step, Sim.answer, touch, mean_map, update_eq_self, bind_map_left]
  rw [mean_ro, worth_read, L.table]
  refine mean_mono _ fun o ho => H _ _ _ _ _ (.inr ?_)
  refine { L with met := congrArg (y :: ·) L.met, table := (merged_after ho).symm, seeds := fun z hz => ?_, fresh := fun z hz hz' => ?_ }
  · unfold afterRead
    rcases hw : s.written y with _ | o'
    · by_cases e : z = y
      · subst e
        have : merged s.written T z = preload g z := by simp [merged, hw, L.seeds z hz]
        rw [this, preload, if_pos hz] at ho
        rw [preload, if_pos hz, ← (PMF.mem_support_pure_iff ..).1 ho]; exact update_self ..
      · exact (update_of_ne e ..).trans (L.seeds z hz)
    · exact L.seeds z hz
  · have hz : z ≠ y ∧ z ∉ s.met := by simpa using hz
    refine ⟨?_, (L.fresh z hz.2 hz').2⟩
    unfold afterRead
    rcases s.written y with _ | o'
    · exact (update_of_ne hz.1 ..).trans (L.fresh z hz.2 hz').1
    · exact (L.fresh z hz.2 hz').1
theorem follows_deal (rest : Vec 6 Fq) : Follows κ A g x (.deal rest : Core.Call ρ) := by
  intro u s b T F K L H
  simp only [step, Sim.answer, touch, mean_pure, pure_bind, L.key, Option.isSome_map]
  split_ifs
  · exact H _ _ _ _ _ (.inr (by rwa [update_eq_self]))
  · exact H _ _ _ _ _ (.inr (by rw [update_eq_self]; exact { L with key := rfl }))
theorem follows_books : Follows κ A g x (.books : Core.Call ρ) := by
  intro u s b T F K L H
  simp only [step, Sim.answer, touch, mean_pure, bind_map_left, update_eq_self]
  rw [worth_box, ← L.books]
  exact (H _ _ _ _ _ (.inr L)).trans (Eq.ge (mean_pure' ..))
theorem follows_slot : Follows κ A g x (.slot : Core.Call ρ) := by
  intro u s b T F K L H
  simp only [step, Sim.answer, touch, mean_pure, bind_map_left, update_eq_self]
  rw [worth_box]
  refine le_trans (H _ _ s _ T (.inr ?_)) (Eq.ge (mean_pure' ..))
  rw [← L.books]
  split_ifs
  · exact { L with books := rfl }
  · exact L
theorem follows_close (ℓ : ℕ) : Follows κ A g x (.close ℓ : Core.Call ρ) := by
  intro u s b T F K L H
  simp only [step, Sim.answer, touch, mean_pure, bind_map_left, update_eq_self]
  rw [worth_box]
  refine le_trans (H _ _ s _ T (.inr ?_)) (Eq.ge (mean_pure' ..))
  rw [← L.books]
  split_ifs with c
  · exact { L with books := rfl }
  · exact { L with books := by simp [Books.closed, sdiff_singleton_eq_erase, erase_eq_of_notMem c] }

theorem follows_refine (j : ℕ) (e : Fin ρ.J) : Follows κ A g x (.refine j e : Core.Call ρ) := by
  intro u s b T F K L H
  have stay : F (false, u.1, update u.2 j (u.2 j)) ≤ worth (late A x ρ) (K (false, s)) T b := H _ _ _ _ _ (.inr (by rwa [update_eq_self]))
  have m := L.each j
  simp only [touch, Sim.answer]
  generalize u.2 j = v at m stay ⊢
  generalize hs : s.attempts j = a at m ⊢
  generalize hb : b.entries j = n at m
  cases m with
  | drawn ℓ base keys k o r z =>
    simp only [step]
    rcases places A (low k + base) keys e with _ | I
    · simp only [Option.elim_none, mean_pure, pure_bind]
      refine H _ _ _ _ _ (.inr { L with each := each_update L.each (fun i hi => update_of_ne hi ..) (fun _ _ => rfl) ?_ })
      simp only [Sim.State.stage, update_self]; exact .dropped ..
    · simp only [Option.elim_some, mean_map, bind_map_left, early_refine]
      rw [worth_box, late_refine hb, mean_map]
      refine mean_mono _ fun a _ => H _ _ _ _ _ (.inr { L with
        each := each_update L.each (fun i hi => update_of_ne hi ..) (fun i hi => update_of_ne hi ..) ?_ })
      simp only [Sim.State.stage, update_self]
      cases a
      exacts [.dropped .., .kept ..]
  | dropped _ base | kept _ base | aimed _ base | flagged _ base => cases base <;> simpa only [step, mean_pure, pure_bind] using stay
  | _ => simpa only [step, mean_pure, pure_bind] using stay

theorem hash_seed {T : Bytes → Option Out} (L : ∀ y, y.length = 48 → T y = preload g y) (o : Out) (k : Out → Box.Player ρ Prop) (b) :
    worth (late A x ρ) (Sim.hash (take 48 o) >>= k) T b = worth (late A x ρ) (k (g fun i => (take 48 o).getD i 0)) T b := by
  have e : T (take 48 o) = some (g fun i => (take 48 o).getD i 0) := by rw [L _ (length_take48 o), preload, if_pos (length_take48 o)]
  rw [worth_hashed, e, Option.elim_some, mean_pure', update_eq_self_iff.2 e.symm]
theorem follows_draw (fit : Fit ρ κ) (ℓ : ℕ) (base : Option ρ.Low) : Follows κ A g x (.draw ℓ base : Core.Call ρ) := by
  intro u s b T F K L H
  have stay : F (none, u.1, update u.2 u.1.books.att (u.2 u.1.books.att)) ≤ worth (late A x ρ) (K (none, s)) T b :=
    H _ _ _ _ _ (.inr (by rwa [update_eq_self]))
  simp only [touch, Sim.answer, step, L.key]
  rcases hk : u.1.key with _ | key
  · simpa using stay
  simp only [Option.map_some, Option.elim_some, Option.isSome_some, true_and, bind_assoc]
  rw [worth_box]
  simp only [Box.answer, mean_pure', L.books]
  split_ifs with may
  swap
  · simpa using stay
  have inner (keys : ρ.Keys) (o : Option Out) (coin) (hc : coin = if base.isSome then coined g o else none) :
      mean (unif ρ.Index) (fun k => F (some (low k, keys), { u.1 with books := u.1.books.drawn 1 }.pay (κ.a * (κ.e1 - 1)),
        update u.2 u.1.books.att (some (⟨ℓ, base, keys, low k, .drawn⟩, (k, 0), o)))) ≤
      worth (late A x ρ) (Sim.box (.draw ℓ (armed A x ρ coin)) >>= fun k => K (k.join.elim (some (0, keys), { s with lost := true }) fun k =>
        (some (low k, keys), { s with attempts := update s.attempts u.1.books.att (some ⟨base, keys, k, coin, .drawn⟩) }))) T b := by
    rw [worth_box, late_draw (L.books ▸ may), mean_map]
    · refine mean_mono _ fun k _ => H _ _ _ _ _ (.inr { L with
        books := congrArg (Books.drawn · 1) L.books
        each := each_update L.each (fun i hi => update_of_ne hi ..) (fun i hi => update_of_ne (L.books ▸ hi) ..) ?_ })
      simp only [L.books, update_self]
      subst hc
      cases base
      exacts [.blind .., .drawn ..]
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hv
      exact (fit.passes _ (of_decide_eq_true (Option.filter_eq_some_iff.1 hw).2)).2
  have hs : s.key = some (image A (whole x), key) := by rw [L.key, hk]; rfl
  simp only [← hs]
  simp only [← hk, bind_assoc, worth_sample, early_draw, mean_bind, mean_map, tossed]
  simp only [← mean_comm (unif ρ.Keys)]
  simp only [mean_comm (unif ρ.Index)]
  refine mean_mono _ fun keys _ => mean_mono _ fun c _ => ?_
  cases c
  · simp only [Bool.false_eq_true, and_false, if_false, mean_pure, pure_bind, bind_assoc]
    exact inner keys none none (by simp [coined])
  rcases hb : base.isSome with _ | _
  · simp only [Bool.false_eq_true, false_and, if_false, if_true, pure_bind, bind_assoc]
    exact mean_le _ fun o _ => inner keys o none (by simp [hb])
  · simp only [and_self, if_true, pure_bind, bind_assoc, mean_map, worth_sample, hash_seed L.seeds]
    exact mean_mono _ fun o _ => inner keys (some o) _ (by simp [hb, coined, chal])
end RimeCapped.Reject.Follow
