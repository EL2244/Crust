import RimeCapped.Keygen.Proof.Bytes
import RimeCapped.Keygen.Proof.LateSiHop
open Common Common.Hop
noncomputable section
namespace RimeCapped.Keygen.Hops.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type}
section
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (Rel : Tab V → Tab V → Prop)
def Pair (P : α → Prop) (p q : Prog Z V α) : Prop := ∀ A A' (F F' : α × Tab V → ℝ≥0∞), Rel A A' →
  (∀ a B B', P a → Rel B B' → F (a, B) ≤ F' (a, B')) → avg (lazyT ν p A) F ≤ avg (lazyT ν q A') F'
variable {ν Rel} {P : α → Prop} {P' : β → Prop}
theorem upd_ne {A : Tab V} {z y : Z} {v} (h : y ≠ z) : update A z v y = A y := update_of_ne h _ _
theorem upd_self {A : Tab V} {z : Z} {v} : update A z v z = v := update_self ..
theorem pair_pure {a : α} (h : P a) : Pair ν Rel P (pure a) (pure a) := fun A A' F F' r u => by
  rw [lazyT_pure, lazyT_pure, avg_pure, avg_pure]; exact u _ _ _ h r
theorem pair_bind {p q : Prog Z V α} {f f' : α → Prog Z V β} (h : Pair ν Rel P p q) (h' : ∀ a, P a → Pair ν Rel P' (f a) (f' a)) :
    Pair ν Rel P' (p >>= f) (q >>= f') := fun A A' F F' r u => by
  rw [lazyT_bind, lazyT_bind, avg_bind, avg_bind]
  exact h A A' (fun y => avg (lazyT ν (f y.1) y.2) F) (fun y => avg (lazyT ν (f' y.1) y.2) F') r fun a B B' pa r => h' a pa B B' F F' r u
theorem pair_tame {ok : Z → Prop} (same : ∀ A A' z, Rel A A' → ok z → A z = A' z)
    (grow : ∀ A A' z v, Rel A A' → ok z → Rel (update A z (some v)) (update A' z (some v))) {p : Prog Z V α} (h : Tame ok P p) :
    Pair ν Rel P p p := by
  induction p with
  | ret a => exact pair_pure h
  | draw p k ih =>
    intro A A' F F' r u; rw [lazyT_draw, lazyT_draw, avg_bind, avg_bind]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b (h b) A A' F F' r u) _
  | ask z k ih =>
    intro A A' F F' r u
    cases e : A z with
    | some v => rw [lazyT_ask_some _ e, lazyT_ask_some _ (same _ _ _ r h.1 ▸ e)]; exact ih v (h.2 v) A A' F F' r u
    | none =>
      rw [lazyT_ask_none _ e, lazyT_ask_none _ (same _ _ _ r h.1 ▸ e), avg_bind, avg_bind]
      exact ENNReal.tsum_le_tsum fun v => mul_le_mul_right (ih v (h.2 v) _ _ F F' (grow _ _ _ v r h.1) u) _
theorem pair_each {n : ℕ} {f f' : Fin n → Prog Z V α} (h : ∀ i, Pair ν Rel (fun _ => True) (f i) (f' i)) :
    Pair ν Rel (fun _ => True) (each n f) (each n f') := by
  induction n with
  | zero => exact pair_pure trivial
  | succ n ih => exact pair_bind (h 0) fun _ _ => pair_bind (ih fun i => h _) fun _ _ => pair_pure trivial
end
variable (C' : PieceSet G) (ld : Party G)
abbrev Shot (G : Setting) := Dig × List (Vec 6 Fq) × Dig × List Wide
def written (y : Shot G) : Face (G := G) (y.1, ld) := (y.2.2.1, fun n => Wide.xor (y.2.2.2.getD n 0) ((y.2.1.map Wide.of).getD n 0))
def Tabs : Option (Shot G) → Tab (Below T) → Tab (Below T) → Prop
  | none, A, A' => A = A' ∧ ∀ V, A (.inr (.image V ld)) = none
  | some y, A, A' => (∀ z, z ≠ .inr (.image y.1 ld) → A z = A' z) ∧ A (.inr (.image y.1 ld)) = some (written ld y)
def free : Option (Shot G) → Ora T ⊕ Cell G → Prop
  | none, z => faced z = false
  | some y, z => z ≠ .inr (.image y.1 ld)
theorem free_of (o : Option (Shot G)) {z : Ora T ⊕ Cell G} (h : faced z = false) : free ld o z := by
  cases o with
  | none => exact h
  | some y => rintro rfl; cases h
theorem pair_free (o : Option (Shot G)) {P : α → Prop} {p : Low T α} (h : Tame (free ld o) P p) :
    Pair (laws Ora.law Cell.law) (Tabs ld o) P p p := by
  refine pair_tame (fun A A' z r h => ?_) (fun A A' z v r h => ?_) h <;> cases o
  · rw [r.1]
  · exact r.1 z h
  · exact ⟨by rw [r.1], fun V => (upd_ne (by rintro rfl; cases h)).trans (r.2 V)⟩
  · refine ⟨fun y hy => ?_, (upd_ne (Ne.symm h)).trans r.2⟩
    by_cases e : y = z
    · subst e; simp
    · exact (upd_ne e).trans ((r.1 y hy).trans (upd_ne e).symm)
variable (s : Box' T)
theorem pair_read (h : s.image = none → s.si = none) (V j x) : Pair (laws Ora.law Cell.law) (Tabs ld s.image) (fun _ => True)
    (readCell ld s V j x) (read C' ld 9 s (.image V j x)) := by
  simp only [readCell, read, readImage, Nat.reduceLeDiff, ↓reduceIte, true_and, le_refl]
  cases e : s.image with
  | none => rw [if_neg (by simp [h e])]; exact pair_free ld none (tame_base rfl)
  | some y =>
    obtain ⟨V', ims, di, y⟩ := y
    dsimp only; split
    · rename_i c; obtain rfl := c.1
      split
      · rename_i c; subst c
        intro A A' F F' r u
        rw [show cell (T := T) (.image V j) = .ask (.inr (.image V j)) .ret from rfl, lazyT_ask_some _ r.2]
        exact pair_pure trivial A A' F F' r u
      · rename_i c; exact pair_free j _ (tame_cell (by simpa [free] using c))
    · exact pair_free ld _ (tame_base nofun)
def Same (s s' : Box' T × Tab (Below T)) : Prop := s.1 = s'.1 ∧ (s.1.image = none → s.1.si = none) ∧ Tabs ld s.1.image s.2 s'.2
def Keeps (s s' : Box' T) : Prop := s'.image = s.image ∧ (s'.image = none → s'.si = none)
theorem pair_refused {p q : Box' T → Act T (α × Box' T)} (h : s.image = none → s.si = none)
    (c : Pair (laws Ora.law Cell.law) (Tabs ld s.image) (fun o => ∀ r ∈ o, Keeps s r.2) (p s).run (q s).run) :
    Pair (laws Ora.law Cell.law) (Tabs ld s.image) (fun r => Keeps s r.2) (refused p s) (refused q s) := by
  unfold refused; split
  · exact pair_pure ⟨rfl, h⟩
  · refine pair_bind c fun o ho => pair_pure ?_
    cases o with
    | none => exact ⟨rfl, h⟩
    | some r => exact ho r rfl
theorem pair_act (h : s.image = none → s.si = none) (x : Op T) (hx : ¬ x matches .pub _ | .image .. | .opened _) :
    Pair (laws Ora.law Cell.law) (Tabs ld s.image) (fun r => Keeps s r.2) (refused (fun s => act C' ld 8 s x) s)
      (refused (fun s => act C' ld 9 s x) s) := by
  refine pair_refused ld s h ?_
  beta_reduce; rw [act_89 C' ld s x hx]
  refine pair_free ld _ ?_
  have a := fun hx => calm_shown (ok := free ld s.image) C' ld s (free_of ld _ rfl) x hx
  have b := fun hx => calm_off (ok := free ld s.image) C' ld s (fun z h => free_of ld _ (faced_plain h)) x hx
  cases x with
  | pub | image | opened => exact absurd rfl hx
  | guessSi | showSi => exact tame_mono (a rfl) (fun _ h => h) fun o h r e => ⟨(h r e).1, fun u => absurd ((h r e).1 ▸ u) (h r e).2⟩
  | _ => exact tame_mono (b Bool.false_ne_true) (fun _ h => h) fun o k r e => ⟨(k r e).2, fun u => (k r e).1.trans (h ((k r e).2 ▸ u))⟩
theorem pair_opened (h : s.image = none → s.si = none) (x) : Pair (laws Ora.law Cell.law) (Tabs ld s.image) (fun r => Keeps s r.2)
    (refused (fun s => openedBy ld s (readCell ld s) x) s) (refused (fun s => act C' ld 9 s (.opened x)) s) := by
  refine pair_refused ld s h ?_
  show Pair _ _ _ (openedBy ld s (readCell ld s) x).run (openedBy ld s (fun V j x => read C' ld 9 s (.image V j x)) x).run
  unfold openedBy
  have stop : Pair (V := Below T) (laws Ora.law Cell.law) (Tabs (T := T) ld s.image) (fun o : Option ((PieceSet G → Vec 6 Fq) × Box' T) => ∀ r ∈ o, Keeps s r.2)
    (pure none) (pure none) := pair_pure fun _ e => by cases e
  have step : ∀ {γ : Type} (p : Act T γ) (f f' : γ → Act T ((PieceSet G → Vec 6 Fq) × Box' T)), (p = failure ∨ ∃ a, p = pure a) →
      (∀ a, Pair (laws Ora.law Cell.law) (Tabs ld s.image) (fun o => ∀ r ∈ o, Keeps s r.2) (f a).run (f' a).run) →
      Pair (laws Ora.law Cell.law) (Tabs ld s.image) (fun o => ∀ r ∈ o, Keeps s r.2) (p >>= f).run (p >>= f').run := by
    rintro _ _ f f' (rfl | ⟨a, rfl⟩) u
    · exact stop
    · exact u a
  have g1 : ∀ {γ : Type} (o : Option γ), (got o : Act T γ) = failure ∨ ∃ a, (got o : Act T γ) = pure a :=
    fun o => by cases o; exact .inl rfl; exact .inr ⟨_, rfl⟩
  have m1 : ∀ c : Prop, (must c : Act T Unit) = failure ∨ ∃ a, (must c : Act T Unit) = pure a :=
    fun c => by unfold must; split; exact .inr ⟨_, rfl⟩; exact .inl rfl
  refine step _ _ _ (g1 _) fun y => step _ _ _ (g1 _) fun l => step _ _ _ (m1 _) fun _ => ?_
  refine pair_bind (P := fun o => o ≠ none) (pair_bind (pair_each fun j => pair_bind (P := fun _ => True) ?_ fun _ _ => pair_pure trivial)
    fun _ _ => pair_pure nofun) fun o ho => ?_
  · split
    · exact pair_pure trivial
    · exact pair_read C' ld s h _ _ _
  · cases o with
    | none => exact stop
    | some o =>
      exact step _ _ _ (m1 _) fun _ => step _ _ _ (g1 _) fun _ => step _ _ _ (m1 _) fun _ => pair_pure fun r e => by cases e; exact ⟨rfl, h⟩
theorem pair_pub (h : s.image = none → s.si = none) (z : Ora T) : Pair (laws Ora.law Cell.law) (Tabs ld s.image) (fun r => Keeps s r.2)
    (cellSi C' ld (.pub z) s) (answer C' ld 9 (.pub z) s) := by
  by_cases hz : ∃ V j x, z = .h (.image V j x)
  · obtain ⟨V, j, x, rfl⟩ := hz
    exact pair_bind (pair_read C' ld s h V j x) fun _ _ => pair_pure ⟨rfl, h⟩
  have e : cellSi C' ld (.pub z) s = answer C' ld 8 (.pub z) s ∧ ask C' ld 9 s z = ask C' ld 8 s z := by
    rcases z with x | _ | _ | _
    · cases x <;> first | exact ⟨rfl, rfl⟩ | exact absurd ⟨_, _, _, rfl⟩ hz | exact ⟨rfl, by simp only [ask, read, Nat.reduceLeDiff, false_and, true_and, le_refl]⟩
    · exact ⟨rfl, by simp only [ask, Nat.reduceLeDiff, false_and]⟩
    all_goals exact ⟨rfl, rfl⟩
  rw [e.1]
  show Pair _ _ _ ((·, s) <$> ask C' ld 8 s z) ((·, s) <$> ask C' ld 9 s z)
  rw [e.2]
  exact pair_free ld _ (tame_bind (tame_ask C' ld s (fun z h => free_of ld _ (faced_plain h)) z (free_of ld _ rfl)).1 fun _ _ => ⟨rfl, h⟩)
theorem step_image (V ims) {A A' : Tab (Below T)} (r : Same ld (s, A) (s, A')) (F F' : (Option (Dig × List Wide) × Box' T) × Tab (Below T) → ℝ≥0∞)
    (u : ∀ y s' B B', Same ld (s', B) (s', B') → F ((y, s'), B) ≤ F' ((y, s'), B')) (dead : ∀ y, y.1.2.lost ∧ ¬ y.1.2.won → F y = 0) :
    avg (lazyT (laws Ora.law Cell.law) (refused (fun s => imageCell C' ld s V ims) s) A) F ≤
      avg (lazyT (laws Ora.law Cell.law) (refused (fun s => act C' ld 9 s (.image V ims)) s) A') F' := by
  unfold refused; split
  · rw [lazyT_pure, lazyT_pure, avg_pure, avg_pure]; exact u _ _ _ _ r
  rename_i live
  have stop : ∀ x, avg (lazyT (laws Ora.law Cell.law) (pure (none, { s with lost := true }) : Low T _) A) F ≤ x := fun x => by
    rw [lazyT_pure, avg_pure, dead _ ⟨rfl, fun w => live (.inr w)⟩]; exact zero_le
  beta_reduce
  by_cases c : s.image = none ∧ ims.length = (dealtBy ld).length
  swap
  · rw [show imageCell C' ld s V ims = failure by unfold imageCell must; rw [if_neg c]; rfl]; exact stop _
  rcases (by rcases s.piece with _ | _ | _ <;> simp : (∃ E, s.piece = some (some E)) ∨ s.piece = none ∨ s.piece = some none) with ⟨E, e⟩ | e | e
  rotate_left
  · rw [show imageCell C' ld s V ims = failure by unfold imageCell must; rw [if_pos c, e]; rfl]; exact stop _
  · rw [show imageCell C' ld s V ims = failure by unfold imageCell must; rw [if_pos c, e]; rfl]; exact stop _
  rcases (by cases s.seen <;> simp : (∃ y, s.seen = some y) ∨ s.seen = none) with ⟨y, e'⟩ | e'
  swap
  · rw [show imageCell C' ld s V ims = failure by unfold imageCell must; rw [if_pos c, e, e']; rfl]; exact stop _
  rcases star_cases ld s with k | ⟨m, k⟩
  · rw [show imageCell C' ld s V ims = failure by unfold imageCell must; rw [if_pos c, e, e', k]; rfl]; exact stop _
  let t := G.image y.2.2.2 E.2
  let out (o : Dig × List Wide) : Option (Dig × List Wide) × Box' T := (some o, { s with image := some (V, ims.set ((dealtBy ld).idxOf C') t, o) })
  have a : imageCell C' ld s V ims = up (cell (.image V ld)) >>= fun o =>
      pure ((o.1, List.zipWith Wide.xor (images C' ld ims t) (List.ofFn o.2)), (out (o.1, List.zipWith Wide.xor (images C' ld ims t) (List.ofFn o.2))).2) := by
    unfold imageCell must; rw [if_pos c]
    show got s.piece >>= _ = _; conv_lhs => arg 1; rw [e]
    show got s.seen >>= _ = _; conv_lhs => arg 1; rw [e']
    show discard (starOf s ld) >>= _ = _; rw [k]; rfl
  have b : act C' ld 9 s (.image V ims) = up (sample (unif (Face (G := G) (V, ld)))) >>= fun o =>
      pure ((o.1, List.ofFn o.2), (out (o.1, List.ofFn o.2)).2) := by
    simp only [act, must, le_refl, ↓reduceIte]; rw [if_pos c]
    show got s.piece >>= _ = _; conv_lhs => arg 1; rw [e]
    show got s.seen >>= _ = _; conv_lhs => arg 1; rw [e']
    rfl
  rw [a, b]
  have tab := r.2.2
  simp only [c.1, Tabs] at tab
  let im (n : Fin (dealtBy ld).length) : Wide := (images C' ld ims t).getD n 0
  let f (o : Face (G := G) (V, ld)) : Face (G := G) (V, ld) := (o.1, fun n => Wide.xor (im n) (o.2 n))
  have len : (images C' ld ims t).length = (dealtBy ld).length := by simp [images, c.2]
  have zip : ∀ o, List.zipWith Wide.xor (images C' ld ims t) (List.ofFn o.2) = List.ofFn (f o).2 := fun o =>
    List.ext_getElem (by simp [len]) fun n h1 h2 => by simp [f, im, len, show n < (dealtBy ld).length by simpa using h2]
  show avg (lazyT _ (.ask (.inr (.image V ld)) fun o : Face (G := G) (V, ld) =>
      .ret (out (o.1, List.zipWith Wide.xor (images C' ld ims t) (List.ofFn o.2)))) A) F ≤
    avg (lazyT _ (.draw (unif (Face (G := G) (V, ld))) fun o => .ret (out (o.1, List.ofFn o.2))) A') F'
  rw [lazyT_ask_none _ (tab.2 V), lazyT_draw, ← unif_map_invol (f := f) fun o => by simp [f], PMF.bind_map, avg_bind, avg_bind]
  refine ENNReal.tsum_le_tsum fun o => mul_le_mul_right ?_ _
  simp only [Function.comp_def, lazyT_ret, avg_pure, zip]
  refine u _ _ _ _ ⟨rfl, nofun, fun z hz => ?_, ?_⟩
  · exact (upd_ne hz).trans (congrFun tab.1 z)
  · refine upd_self.trans (congrArg some (Prod.ext rfl (funext fun n => ?_)))
    show o.2 n = Wide.xor ((List.ofFn (f o).2).getD n 0) (im n)
    simp [f, Wide.xor_comm (im n)]
theorem cell_le (tl : Tools) (c : Win T) (B : Hops.Caller T) :
    (Game.on (laws Ora.law Cell.law) (V := Below T) (firstOf C' ld c) (cellSi C' ld) (lastOf C' ld c)).chance B ≤ (boxed C' ld 9 T c).chance B := by
  rw [boxed_on, ← ENNReal.ofReal_le_ofReal_iff (chance_nonneg _ _), tl.valued, tl.valued]
  simp only [Game.on, raise_lower]
  refine pair_free ld none (tame_first C' ld c) _ _ _ _ ⟨rfl, fun _ => rfl⟩ fun y A A' hy r => ?_
  refine val_le (Same ld) (fun s => s.1.lost ∧ ¬ s.1.won) (fun _ => False) (fun _ _ => PMF.coe_le_one _ _) (fun x s d r hr => ?_)
    (fun a s d => ?_) (fun _ _ h => h.elim) (fun _ _ h => h.elim) (fun a s s' r => ?_) (fun x s s' F F' r u d _ => ?_) _ _ _
    ⟨rfl, fun _ => hy.1, by rw [hy.2]; exact r⟩
  · simp only [Game.law, raise_lower, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    have : ∀ {α : Type} {P : α → Prop} (p : Low T α) A, Tame (fun _ => True) P p → ∀ y ∈ (lazyT (laws Ora.law Cell.law) p A).support, P y.1 := by
      intro α P p; induction p with
      | ret a => intro A h y hy; rw [lazyT_ret, PMF.mem_support_pure_iff] at hy; subst hy; exact h
      | draw p k ih => intro A h y hy; rw [lazyT_draw, PMF.mem_support_bind_iff] at hy; obtain ⟨b, -, hb⟩ := hy; exact ih b A (h b) y hb
      | ask z k ih =>
        intro A h y hy
        cases e : A z with
        | some v => rw [lazyT_ask_some _ e] at hy; exact ih v A (h.2 v) y hy
        | none => rw [lazyT_ask_none _ e, PMF.mem_support_bind_iff] at hy; obtain ⟨b, -, hb⟩ := hy; exact ih b _ (h.2 b) y hb
    show y.1.2.lost ∧ ¬ y.1.2.won
    rw [this _ _ (frozen_cell C' ld s.1 x (.inl d.1)) y hy]; exact d
  · simp only [Game.fin, raise_lower, last_lost C' ld s.1 c a d]
    exact PMF.pure_apply_of_ne _ _ (by simp)
  · obtain ⟨s, A⟩ := s; obtain ⟨s', A'⟩ := s'; obtain rfl : s = s' := r.1
    simp only [Game.fin, raise_lower, lazy_eq_map, ← avg_true, avg_map]
    exact pair_free ld s.image (tame_last C' ld s (fun _ => free_of ld _ rfl) c a) _ _ _ _ r.2.2 fun _ _ _ _ _ => le_rfl
  · obtain ⟨s, A⟩ := s; obtain ⟨s', A'⟩ := s'; obtain rfl : s = s' := r.1
    simp only [Game.law, raise_lower, avg_map]
    have fin : ∀ {p q : Low T (x.Reply × Box' T)}, Pair (laws Ora.law Cell.law) (Tabs ld s.image) (fun r => Keeps s r.2) p q →
        avg (lazyT (laws Ora.law Cell.law) p A) (F ∘ fun r => (r.1.1, r.1.2, r.2)) ≤
        avg (lazyT (laws Ora.law Cell.law) q A') (F' ∘ fun r => (r.1.1, r.1.2, r.2)) :=
      fun h => h _ _ _ _ r.2.2 fun a B B' k t => u a.1 (a.2, B) (a.2, B') ⟨rfl, k.2, by rw [k.1]; exact t⟩
    have a := fun hx => pair_act C' ld s r.2.1 x hx
    cases x with
    | pub z => exact fin (pair_pub C' ld s r.2.1 z)
    | opened x => exact fin (pair_opened C' ld s r.2.1 x)
    | image V ims => exact step_image C' ld s V ims r _ _ (fun y s' B B' h => u y (s', B) (s', B') h) fun y h => d _ h
    | _ => exact fin (a Bool.false_ne_true)
end RimeCapped.Keygen.Hops.Shown
namespace RimeCapped.Keygen.Hops
open Common
theorem lates (tl : Tools) : Lates := fun G T c C' ld w B v M fit hv hB => by
  have := fit.count
  refine ⟨Shown.hop_seed C' ld tl c B v M _ hv hB, ?_⟩
  have a := Shown.hop_cell C' ld tl c fit B v M hv hB
  have b := Shown.cell_le C' ld tl c B
  unfold Hop Near at *
  exact a.trans (by gcongr)
end RimeCapped.Keygen.Hops
