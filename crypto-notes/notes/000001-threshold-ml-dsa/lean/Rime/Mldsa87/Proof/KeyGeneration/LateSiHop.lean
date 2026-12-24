import Rime.Mldsa87.Proof.KeyGeneration.CountBox
import Rime.Mldsa87.Proof.KeyGeneration.LateSeedTop
import Rime.Mldsa87.Proof.KeyGeneration.LateSi
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Mldsa87.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} (C' : PieceSet G) (ld : Party G)
variable (g : Table (Below T) Seed Unit (Face (G := G))) (s : Box' T)
theorem calm_eight (x : Op T) (hx : ¬ x matches .pub _ | .image ..) : Calm (faced · = false) (fun _ => True) (act C' ld 8 s x) := by
  cases x with
  | pub | image => exact absurd rfl hx
  | guessSi | showSi => exact calm_true (calm_shown (ok := (faced · = false)) C' ld s rfl _ rfl)
  | opened x => rw [act_opened]; exact calm_true (calm_opened ld s (fun V j x => by rw [read_eight]; exact ⟨rfl, fun _ => trivial⟩) x)
  | _ => exact calm_true (calm_off C' ld s (fun z h => faced_plain h) _ Bool.false_ne_true)
theorem star_cases : starOf s ld = failure ∨ ∃ m, starOf s ld = pure m := by
  unfold starOf must; split
  · cases s.star with
    | none => exact .inl rfl
    | some ms =>
      have : ∀ o : Option (Party G × Key), (discard (got o) >>= fun _ => pure (ms ld) : Act T ℕ) = failure ∨
          ∃ m, (discard (got o) >>= fun _ => pure (ms ld) : Act T ℕ) = pure m :=
        fun o => by cases o; exact .inl rfl; exact .inr ⟨_, rfl⟩
      exact this _
  · exact .inl rfl
theorem twin_image (V ims) : Twin (pull (locSi ld) g) (early (locSi ld) g) (act C' ld 8 s (.image V ims)) (imageCell C' ld s V ims) := by
  simp only [act, imageCell, siOf, Nat.reduceLeDiff, ↓reduceIte]
  refine twin_must fun _ => twin_got fun _ _ => twin_got fun E _ => twin_got fun y _ => ?_
  have k : pull (locSi ld) g (.inl (.h (.image V ld (pull (locSi ld) g (.inr .si))))) = early (locSi ld) g (.inr (.image V ld)) := by
    unfold early; rw [show locSi ld (.inr (.image V ld)) = _ from if_pos rfl]
    unfold pull; rw [show locSi ld (.inl (.h (.image V ld _))) = _ from if_pos rfl]; rfl
  rcases star_cases ld s with e | ⟨m, e⟩ <;> rw [e]
  · rfl
  · have : ∀ f : Dig × (Fin (dealtBy ld).length → Wide) → Act T ((Dig × List Wide) × Box' T),
        (∀ a, Twin (pull (locSi ld) g) (early (locSi ld) g) (f a) (f a)) → Twin (pull (locSi ld) g) (early (locSi ld) g)
        (up (cell .si) >>= fun x => up (base (.h (.image V ld x))) >>= f) (up (cell (.image V ld)) >>= f) := fun f h => by
      show fixed _ (f (pull (locSi ld) g (.inl (.h (.image V ld (pull (locSi ld) g (.inr .si))))))).run =
        fixed _ (f (early (locSi ld) g (.inr (.image V ld)))).run
      rw [k]; exact h _
    exact this (fun o => pure ((o.1, List.zipWith Wide.xor (images C' ld ims (image y.2.2.2 E.2)) (List.ofFn o.2)), _)) fun _ => rfl
theorem early_si (x : Op T) : fixed (pull (locSi ld) g) (answer C' ld 8 x s) = fixed (early (locSi ld) g) (midSi C' ld x s) := by
  have u : ∀ z, faced z = false → pull (locSi ld) g z = early (locSi ld) g z := fun z h => (early_pull _ g (not_own ld h)).symm
  by_cases hx : x matches .pub _ | .image ..
  · cases x with
    | pub z => exact tame_fixed (tame_map (tame_ask C' ld s (fun z h => faced_plain h) z rfl).1) u
    | image V ims => exact twin_refused s (p := fun s => act C' ld 8 s (.image V ims)) (q := fun s => imageCell C' ld s V ims) (twin_image C' ld g s V ims)
    | _ => cases hx
  · have t := tame_fixed (tame_refused s (p := fun s => act C' ld 8 s x) (P := fun _ => True) (calm_eight C' ld s x hx) trivial trivial) u
    cases x <;> first | exact t | exact absurd rfl hx
def Known (s : Box' T) (t : List (Unit × Seed)) : Prop := t = (s.si.map ((), ·)).toList
variable {s} {t : List (Unit × Seed)}
theorem walk_support {Z τ : Type} {V : Z → Type} {ok : Z → Prop} {P : α → Prop} {p : Prog Z V α} (h : Tame ok P p)
    (st : (z : Z) → τ → V z × τ) (t : τ) : ∀ r ∈ (walk st p t).support, P r.1 := by
  induction p generalizing t with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) t a hb
  | ask z k ih => exact ih _ (h.2 _) _
theorem late_keeps (z : Ora T ⊕ Cell G) (hz : z ≠ .inr .si) : late (locSi ld) g z t = ((late (locSi ld) g z t).1, t) := by
  unfold late
  induction z using imagy_cases with
  | a z h => rw [loc_plain ld h]; rfl
  | c => exact absurd rfl hz
  | _ => simp only [locSi]; split_ifs <;> rfl
theorem late_image (h : Known s t) (V j x) : fixed (fun z => (late (locSi ld) g z t).1) (base (T := T) (.h (.image V j x))) =
    fixed (pull (locSi ld) g) (readCell ld s V j x) := by
  show PMF.pure (late (locSi ld) g (.inl (.h (.image V j x))) t).1 = _
  unfold readCell late
  by_cases e : j = ld
  · have e0 : locSi (T := T) ld (.inl (.h (.image V j x))) = _ := if_pos e
    rw [e0, h]
    by_cases k : s.si = some x
    · rw [if_pos ⟨e, k⟩, k]
      show _ = PMF.pure (pull (locSi ld) g (.inr (.image V j)))
      unfold pull; rw [show locSi ld (.inr (.image V j)) = _ from if_pos e]; simp [lateAt]
    · rw [if_neg fun u => k u.2]
      show _ = PMF.pure (pull (locSi ld) g (.inl (.h (.image V j x))))
      unfold pull; rw [e0]
      cases e' : s.si with
      | none => rfl
      | some y =>
        have : y ≠ x := fun u => k (u ▸ e')
        simp [lateAt, this]
  · rw [if_neg fun u => e u.1]
    show _ = PMF.pure (pull (locSi ld) g (.inl (.h (.image V j x))))
    unfold pull; rw [show locSi ld (.inl (.h (.image V j x))) = _ from if_neg e]; rfl
theorem late_twin {p q : Low T (α × Box' T)} (h : Known s t) (c : Tame (· ≠ .inr .si) (fun r => r.2.si = s.si) p)
    (e : fixed (fun z => (late (locSi ld) g z t).1) p = fixed (pull (locSi ld) g) q)
    (F : (α × Box' T) × _ → ℝ≥0∞) (F' : α × Box' T → ℝ≥0∞) (u : ∀ r s' t', Known s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (late (locSi ld) g) p t) F ≤ avg (fixed (pull (locSi ld) g) q) F' := by
  rw [walk_tame c fun z h => late_keeps ld g z h, avg_map, ← e]
  exact avg_le_avg fun y hy => u _ _ _ (by unfold Known; rw [tame_support c _ y hy]; exact h)
theorem late_same {p : Low T (α × Box' T)} (h : Known s t) (c : Tame (fun z => Side (locSi ld) z ∨ Own (locSi ld) z) (fun r => r.2.si = s.si) p)
    (F : (α × Box' T) × _ → ℝ≥0∞) (F' : α × Box' T → ℝ≥0∞) (u : ∀ r s' t', Known s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (late (locSi ld) g) p t) F ≤ avg (fixed (pull (locSi ld) g) p) F' :=
  late_twin ld g h (tame_mono c (fun z h e => by subst e; simp [Side, Own, locSi] at h) fun _ h => h)
    (tame_fixed c fun z h => by rw [late_pull _ g h]) F F' u
theorem fixed_each {g g' : (z : Ora T ⊕ Cell G) → Below T z} {n : ℕ} {f f' : Fin n → Low T α}
    (h : ∀ i, fixed g (f i) = fixed g' (f' i)) : fixed g (each n f) = fixed g' (each n f') := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [each, fixed_bind, h 0, ih fun i => h i.succ]; rfl
theorem twin_opened (h : Known s t) (x) : Twin (fun z => (late (locSi ld) g z t).1) (pull (locSi ld) g)
    (act C' ld 8 s (.opened x)) (openedBy ld s (readCell ld s) x) := by
  rw [act_opened]; unfold openedBy
  refine twin_got fun y _ => twin_got fun l _ => twin_must fun _ => twin_bind ?_ fun _ => twin_must fun _ => twin_got fun _ _ =>
    twin_must fun _ => rfl
  show fixed _ (each _ _ >>= _) = fixed _ (each _ _ >>= _)
  rw [fixed_bind, fixed_bind, fixed_each fun j => ?_]
  · rfl
  · rw [fixed_map, fixed_map]; congr 1; split
    · rfl
    · beta_reduce; rw [read_eight]; exact late_image ld g h ..
theorem late_shown (h : s.si = none) (x : Op T) (hx : x matches .guessSi _ | .showSi _) :
    (act C' ld 8 s x = failure) ∨ ∃ f : Seed → Act T (x.Value × Box' T), act C' ld 8 s x = up (cell .si) >>= f ∧
      ∀ k, f k = failure ∨ ∃ r, f k = pure r ∧ (r.2.won ∨ r.2.si = some k) := by
  have star := star_cases ld s
  cases x with
  | guessSi x =>
    simp only [act, siOf, must, Nat.reduceLeDiff, ↓reduceIte, h]
    cases s.image with
    | none => exact .inl rfl
    | some y =>
      rcases star with e | ⟨m, e⟩ <;> rw [e]
      · exact .inl rfl
      · refine .inr ⟨_, rfl, fun k => ?_⟩
        beta_reduce; split
        · exact .inr ⟨_, rfl, .inl rfl⟩
        · exact .inl rfl
  | showSi l =>
    simp only [act, siOf, must, Nat.reduceLeDiff, ↓reduceIte, h]
    cases s.image with
    | none => exact .inl rfl
    | some y =>
      rw [show ∀ f : _ → Act T (Seed × Box' T), got (some y) >>= f = f y from fun _ => rfl]
      beta_reduce; split
      · rcases star with e | ⟨m, e⟩ <;> rw [e]
        · exact .inl rfl
        · exact .inr ⟨_, rfl, fun k => .inr ⟨_, rfl, .inr rfl⟩⟩
      · exact .inl rfl
  | _ => cases hx
theorem late_show (x : Op T) (hx : x matches .guessSi _ | .showSi _) (h : Known s t) (F : (Option x.Value × Box' T) × _ → ℝ≥0∞) (F' : Option x.Value × Box' T → ℝ≥0∞)
    (u : ∀ r s' t', Known s' t' → F ((r, s'), t') ≤ F' (r, s'))
    (dead : ∀ y, y.1.2.lost ∧ ¬ y.1.2.won → F y = 0) (top : ∀ y y', y'.2.won → F y ≤ F' y') :
    avg (walk (late (locSi ld) g) (refused (fun s => act C' ld 8 s x) s) t) F ≤
      avg (fixed (pull (locSi ld) g) (refused (fun s => act C' ld 8 s x) s)) F' := by
  have stop : ∀ s' : Box' T, Known s' t → avg (walk (late (locSi ld) g) (pure (none, s') : Low T _) t) F ≤
      avg (fixed (pull (locSi ld) g) (pure (none, s'))) F' := fun s' h => by
    show avg (PMF.pure _) _ ≤ avg (PMF.pure _) _; rw [avg_pure, avg_pure]; exact u _ _ _ h
  unfold refused; split
  · exact stop s h
  rename_i live
  beta_reduce
  rcases (by cases s.si <;> simp : (∃ k, s.si = some k) ∨ s.si = none) with ⟨k, e⟩ | e
  · have : act C' ld 8 s x = failure := by
      cases x with
      | guessSi | showSi => simp only [act, must, e]; cases s.image <;> first | rfl | (simp only [reduceCtorEq, false_and, if_false]; rfl)
      | _ => cases hx
    rw [this]; exact stop _ h
  · rcases late_shown C' ld e x hx with a | ⟨f, a, b⟩ <;> rw [a]
    · exact stop _ h
    have ht : t = [] := by rw [h, e]; rfl
    subst ht
    let k : Seed := g (.inr (.name ()))
    show avg (walk _ (_ <$> (f k).run) [((), k)]) F ≤ avg (fixed _ (_ <$> (f k).run)) F'
    rcases b k with b | ⟨r, b, c⟩ <;> rw [b]
    · show avg (PMF.pure _) _ ≤ _
      rw [avg_pure, dead _ ⟨rfl, fun w => live (.inr w)⟩]; exact zero_le
    · show avg (PMF.pure ((some r.1, r.2), [((), k)])) F ≤ avg (PMF.pure (some r.1, r.2)) F'
      rw [avg_pure, avg_pure]
      exact c.elim (top _ (some r.1, r.2)) fun c => u _ _ _ (by unfold Known; rw [c]; rfl)
theorem late_off (x : Op T) (hx : ¬ x matches .pub _ | .image .. | .guessSi _ | .showSi _ | .opened _) (h : Known s t)
    (F : (Option x.Value × Box' T) × _ → ℝ≥0∞) (F' : Option x.Value × Box' T → ℝ≥0∞)
    (u : ∀ r s' t', Known s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (late (locSi ld) g) (refused (fun s => act C' ld 8 s x) s) t) F ≤
      avg (fixed (pull (locSi ld) g) (refused (fun s => act C' ld 8 s x) s)) F' :=
  late_same ld g h (tame_refused s (p := fun s => act C' ld 8 s x) (P := fun r => r.si = s.si)
    (tame_mono (calm_off C' ld s (fun z h => .inl (side_plain ld h)) x hx) (fun _ h => h) fun o h a e => (h a e).1) rfl rfl) F F' u
theorem late_pub (z : Ora T) (h : Known s t) (F : (z.Ans × Box' T) × _ → ℝ≥0∞) (F' : z.Ans × Box' T → ℝ≥0∞)
    (u : ∀ r s' t', Known s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (late (locSi ld) g) (answer C' ld 8 (.pub z) s) t) F ≤ avg (fixed (pull (locSi ld) g) (cellSi C' ld (.pub z) s)) F' := by
  by_cases hz : imagy (.inl z : Ora T ⊕ Cell G) = false
  · have := late_same ld g h (p := answer C' ld 8 (.pub z) s)
      (tame_bind (tame_ask C' ld s (fun z h => .inl (side_plain ld h)) z (.inl (side_plain ld hz))).1 fun _ _ => rfl) F F' u
    rcases z with x | _ | _ | _
    · cases x <;> first | exact this | cases hz
    all_goals exact this
  · obtain ⟨V, j, x, rfl⟩ : ∃ V j x, z = .h (.image V j x) := by
      rcases z with x | _ | _ | _
      · cases x <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd rfl hz
      all_goals exact absurd rfl hz
    refine late_twin ld g h (p := (·, s) <$> read C' ld 8 s (.image V j x)) (q := (·, s) <$> readCell ld s V j x) ?_ ?_ F F' u <;> rw [read_eight]
    · exact ⟨nofun, fun _ => rfl⟩
    · rw [fixed_map, fixed_map, late_image ld g h]
theorem late_opened (x) (h : Known s t) (F : (Option (PieceSet G → Vec 8 Fq) × Box' T) × _ → ℝ≥0∞) (F' : Option (PieceSet G → Vec 8 Fq) × Box' T → ℝ≥0∞)
    (u : ∀ r s' t', Known s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (late (locSi ld) g) (refused (fun s => act C' ld 8 s (.opened x)) s) t) F ≤
      avg (fixed (pull (locSi ld) g) (refused (fun s => openedBy ld s (readCell ld s) x) s)) F' := by
  refine late_twin ld g h (p := refused (fun s => act C' ld 8 s (.opened x)) s) (tame_refused s (p := fun s => act C' ld 8 s (.opened x)) (P := fun r => r.si = s.si) ?_ rfl rfl)
    (twin_refused s (p := fun s => act C' ld 8 s (.opened x)) (q := fun s => openedBy ld s (readCell ld s) x) (twin_opened C' ld g h x)) F F' u
  have c := calm_opened (ok := (· ≠ .inr .si)) (rd := fun V j x => read C' ld 8 s (.image V j x)) ld s
    (fun V j x => by rw [read_eight]; exact ⟨nofun, fun _ => trivial⟩) x
  rw [← act_opened] at c
  exact tame_mono c (fun _ h => h) fun o h a e => (h a e).1
theorem late_face (V ims) (h : Known s t) (F : (Option (Dig × List Wide) × Box' T) × _ → ℝ≥0∞) (F' : Option (Dig × List Wide) × Box' T → ℝ≥0∞)
    (u : ∀ r s' t', Known s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (late (locSi ld) g) (refused (fun s => imageCell C' ld s V ims) s) t) F ≤
      avg (fixed (pull (locSi ld) g) (refused (fun s => imageCell C' ld s V ims) s)) F' := by
  refine late_same ld g h (p := refused (fun s => imageCell C' ld s V ims) s) (tame_refused s (P := fun r => r.si = s.si) ?_ rfl rfl) F F' u
  have : Own (locSi (T := T) ld) (.inr (.image V ld)) := by simp [Own, locSi]
  exact calm_seq (calm_true (calm_must _)) fun _ => calm_seq (calm_true (calm_got _)) fun _ => calm_seq (calm_true (calm_got _)) fun _ =>
    calm_seq (calm_true (calm_got _)) fun _ => calm_seq (calm_discard (calm_true (calm_starOf ..))) fun _ =>
    calm_seq (calm_up ⟨.inr this, fun _ => trivial⟩) fun _ => calm_pure rfl
theorem late_si (x : Op T) (h : Known s t) (F : (x.Reply × Box' T) × _ → ℝ≥0∞) (F' : x.Reply × Box' T → ℝ≥0∞)
    (u : ∀ r s' t', Known s' t' → F ((r, s'), t') ≤ F' (r, s'))
    (dead : ∀ y, y.1.2.lost ∧ ¬ y.1.2.won → F y = 0) (top : ∀ y y', y'.2.won → F y ≤ F' y') :
    avg (walk (late (locSi ld) g) (midSi C' ld x s) t) F ≤ avg (fixed (pull (locSi ld) g) (cellSi C' ld x s)) F' := by
  have a := fun hx => late_show C' ld g x hx h
  have b := fun hx => late_off C' ld g x hx h
  cases x with
  | guessSi | showSi => exact a rfl F F' u dead top
  | pub z => exact late_pub C' ld g z h F F' u
  | opened x => exact late_opened C' ld g x h F F' u
  | image V ims => exact late_face C' ld g V ims h F F' u
  | _ => exact b Bool.false_ne_true F F' u
theorem calls_any {Z : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls c p n := by
  have : ∀ (p : Prog Z V α) n m, Law.Calls (fun _ => true) p n → n ≤ m → Law.Calls c p m := fun p => by
    induction p with
    | ret a => intros; trivial
    | draw p k ih => exact fun n m h l b hb => ih b n m (h b hb) l
    | ask z k ih =>
      intro n m h l
      have a : 1 ≤ n := h.1
      have := Bool.toNat_le (c z)
      exact ⟨by omega, fun v => ih v _ _ (h.2 v) (by show n - 1 ≤ _; omega)⟩
  exact this p n n h le_rfl
theorem hop_cell (tl : Tools) (c : Win) {w : ℕ} (fit : Fit T C' ld w) (B : Keygen.Caller T) (v : Gains) (M : ℕ) (hv : v.Bounds Op.isOra B)
    (hB : Sends Op.isOra B M) : Hop v (calls G w M) ((boxed C' ld 8 T c).chance B)
      ((Game.on (laws Ora.law Cell.law) (V := Below T) (firstOf C' ld c) (cellSi C' ld) (lastOf C' ld c)).chance B) 1 1 384 := by
  have := fit.count
  have hf := fun (P : Unit × Box' T → Prop) h => tame_mono (tame_first (ok := Side (locSi (T := T) ld)) C' ld c) (fun _ h => h) (P' := P) h
  have hl := fun a s => tame_last (ok := Side (locSi (T := T) ld)) C' ld s (fun y => side_plain ld rfl) c a
  have a := le_early (ha := answer C' ld 8) (hm := midSi C' ld) tl (fair_si ld) (fun _ => True) (hf _ fun _ _ => trivial) hl
    (fun g x s _ => ⟨early_si C' ld g s x, fun _ _ => trivial⟩) B
  have b := tabled_le (hb := cellSi C' ld) (hm := midSi C' ld) tl (fair_si ld) (fun _ s t s' => s = s' ∧ Known s t)
    (fun s => s.lost ∧ ¬ s.won) (fun s => s.won) (fun _ => hf _ fun _ h => ⟨rfl, by unfold Known; rw [h.2.1]; rfl⟩) hl (fun _ _ _ _ h => h.1)
    (fun g x s t h r hr => by rw [walk_support (frozen_mid C' ld s x (.inl h.1)) _ t r hr]; exact h) (fun a s h => last_lost C' ld s c a h)
    (fun g x s h r hr => by rw [tame_support (frozen_cell C' ld s x (.inr h)) g r hr]; exact h) (fun a s h => last_won C' ld s c a h)
    (fun g x s t F F' r u d e => late_si C' ld g x r.2 F F' (fun y s' t' h => u y s' t' ⟨rfl, h⟩) d e) B
  have k := near (loc := locSi ld) (ν := laws Ora.law Cell.law) (νY := fun _ => unif _) (hm := midSi C' ld) tl Op.isOra (work G w) M _ le_rfl
    (hf _ fun _ _ => trivial) hl (fun x s hx => by
      obtain ⟨z, rfl⟩ : ∃ z, x = .pub z := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
      refine ⟨_, rfl, ?_⟩
      have t := tame_ask (ok := fun z => (decide (Side (locSi ld) z) || isBase (locSi ld) z) = true) C' ld s
        (fun z h => by simp [side_plain ld h]) z (by
          by_cases h : imagy (.inl z : Ora T ⊕ Cell G) = false
          · simp [side_plain ld h]
          · simp only [Bool.or_eq_true, decide_eq_true_eq]; unfold Side isBase
            rcases z with x | _ | _ | _
            · cases x <;> first | exact absurd rfl h | (simp only [locSi]; split_ifs <;> simp)
            all_goals exact absurd rfl h)
      generalize ask C' ld 8 s z = p at t
      cases p with
      | ret a => trivial
      | draw p k => exact t.2.elim
      | ask y k =>
        refine ⟨t.1.1, one_pos, fun r => ?_⟩
        have := t.2.2.2 r
        cases e : k r <;> rw [e] at this <;> first | trivial | exact this.elim | exact absurd this.2.1 (by simp))
    (fun x s hx => by
      have c : Law.Calls (isBase (locSi ld)) _ _ := calls_any (answer_calls fit 8 x s)
      cases x with
      | image V ims =>
        refine tame_calls (P := fun _ => True) (tame_refused s (p := fun s => imageCell C' ld s V ims) (P := fun _ => True) ?_ trivial trivial) _
        have : isBase (locSi (T := T) ld) (.inr (.image V ld)) = false := by simp [isBase, locSi]
        exact calm_seq (calm_true (calm_must _)) fun _ => calm_seq (calm_true (calm_got _)) fun _ => calm_seq (calm_true (calm_got _)) fun _ =>
          calm_seq (calm_true (calm_got _)) fun _ => calm_seq (calm_discard (calm_true (calm_starOf ..))) fun _ =>
          calm_seq (calm_up ⟨this, fun _ => trivial⟩) fun _ => calm_pure trivial
      | _ => exact c) B v hv hB
  rw [boxed_on]
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_unique, show ((256 ^ 48 : ℕ) : ℝ) = 2 ^ 384 by
    rw [Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]] at k
  unfold Hop Near at *
  exact (Real.sqrt_le_sqrt a).trans (k.trans (by unfold calls; gcongr))
end Rime.Mldsa87.Keygen.Shown
