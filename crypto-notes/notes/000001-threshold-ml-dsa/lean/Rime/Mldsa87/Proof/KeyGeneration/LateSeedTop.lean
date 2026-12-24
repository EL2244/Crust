import Rime.Mldsa87.Proof.KeyGeneration.LateLevel
import Rime.Mldsa87.Proof.KeyGeneration.LateSeed
import Rime.Mldsa87.Proof.KeyGeneration.Plan
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} (C' : PieceSet G) (ld : Party G)
def midSeed (x : Op T) (s : Box' T) : Low T (x.Reply × Box' T) := if x.isOra then answer C' ld 7 x s else answer C' ld 8 x s
variable (g : Table (Below T) Key (Fin G.W.qRun) (Rest.Ans (G := G))) (s : Box' T)
theorem walk_call {Z τ : Type} {V : Z → Type} (st : (z : Z) → τ → V z × τ) (z : Z) (t : τ) : walk st (call z) t = .pure (st z t) := rfl
theorem calm_all (x : Op T) (hx : ¬ x.isOra) : Calm (fun z => isBase (locSeed C' ld) z = false) (fun r => Made s → Made r.2) (act C' ld 8 s x) := by
  have o : ∀ z, Side (locSeed (T := T) C' ld) z ∨ Own (locSeed C' ld) z → isBase (locSeed C' ld) z = false :=
    fun z h => h.elim (side_not_base _) fun h => by
      unfold Own at h; unfold isBase; generalize (locSeed C' ld z).1 = y at h ⊢; rcases y with _ | _ | _ | _ <;> simp_all
  cases x with
  | pub => exact absurd rfl hx
  | dealt | tries => exact tame_mono (calm_eval C' ld s _ rfl) o fun o h a e => (h a e).2
  | deal => exact tame_mono (calm_deal C' ld s _ _) (fun _ h => h.2) fun _ h => h
  | _ => exact tame_mono (calm_rest C' ld s (fun z h => side_not_base _ (side_calm C' ld h)) _ Bool.false_ne_true) (fun _ h => h) fun o h a e => (h a e).2
theorem twin_dealt (hs : Made s) (m j rest) :
    Twin (pull (locSeed C' ld) g) (early (locSeed C' ld) g) (act C' ld 7 s (.dealt m j rest)) (act C' ld 8 s (.dealt m j rest)) := by
  simp only [act, dealOf, Nat.reduceLeDiff, ↓reduceIte]
  refine twin_got fun pid _ => twin_must fun h => ?_
  cases e : s.made m with
  | none => rfl
  | some a => ?_
  have lt : m < G.W.qRun := hs m (by simp [e])
  have hh : ∀ k, Holds C' ld ld j (rest.set (slot C' ld j) k) := fun k => ⟨rfl, h.1, by simpa using h.2⟩
  have := slot_lt C' ld (⟨rfl, h⟩ : Holds C' ld ld j rest)
  show PMF.pure (some (pull (locSeed C' ld) g (.inl (.h (.dealDigest pid ld j (rest.set (slot C' ld j) (pull (locSeed C' ld) g (.inr (.deal m (.seed C')))))))), s)) =
    PMF.pure (some (early (locSeed C' ld) g (.inr (.dealt m pid j (rest.set (slot C' ld j) 0))), s))
  congr 3
  have e1 : pull (locSeed C' ld) g (.inr (.deal m (.seed C'))) = g (.inr (.name ⟨m, lt⟩)) := by
    unfold pull; rw [show locSeed C' ld (.inr (.deal m (.seed C'))) = _ from dif_pos ⟨rfl, lt⟩]; rfl
  unfold early; rw [show locSeed C' ld (.inr (.dealt m pid j _)) = _ from dif_pos lt, e1]
  unfold pull; rw [show locSeed C' ld (.inl (.h (.dealDigest pid ld j _))) = _ from if_pos (hh _)]
  exact congrArg₂ (fun k (y : List Key) => (g (.inr (.base k (.inl (pid, j, y)))) : Dig)) (by simp [this]) (List.set_set ..)
theorem twin_tries (hs : Made s) :
    Twin (pull (locSeed C' ld) g) (early (locSeed C' ld) g) (act C' ld 7 s .tries) (act C' ld 8 s .tries) := by
  have u : ∀ z, Side (locSeed C' ld) z → pull (locSeed C' ld) g z = early (locSeed C' ld) g z :=
    fun z h => (early_pull _ g (side_not_own _ h)).symm
  simp only [act, dealOf, Nat.reduceLeDiff, ↓reduceIte]
  refine twin_must fun _ => twin_pass (calm_starOf s ld) u fun m hm => twin_got fun x _ => ?_
  have lt : m < G.W.qRun := hs m hm
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 hm
  rw [e]
  suffices k : pull (locSeed C' ld) g (.inl (.h (.pieceKey (pull (locSeed C' ld) g (.inr (.deal m (.seed C')))) x.2.2.1 C'))) =
      early (locSeed C' ld) g (.inr (.pieceKey m x.2.2.1)) by
    show fixed _ (OptionT.run (triesOf C' (pull (locSeed C' ld) g (.inl (.h (.pieceKey (pull (locSeed C' ld) g
      (.inr (.deal m (.seed C')))) x.2.2.1 C')))) _ _ _ >>= _)) =
      fixed _ (OptionT.run (triesOf C' (early (locSeed C' ld) g (.inr (.pieceKey m x.2.2.1))) _ _ _ >>= _))
    rw [k]
    exact twin_bind (twin_calm (calm_triesOf (fun z h _ => side_calm C' ld h) C' ..) u) fun _ => rfl
  have e1 : pull (locSeed C' ld) g (.inr (.deal m (.seed C'))) = g (.inr (.name ⟨m, lt⟩)) := by
    unfold pull; rw [show locSeed C' ld (.inr (.deal m (.seed C'))) = _ from dif_pos ⟨rfl, lt⟩]; rfl
  unfold early; rw [show locSeed C' ld (.inr (.pieceKey m _)) = _ from dif_pos lt, e1]
  unfold pull; rw [show locSeed C' ld (.inl (.h (.pieceKey _ _ C'))) = _ from if_pos rfl]
  rfl
theorem twin_all (hs : Made s) (x : Op T) (hx : ¬ x.isOra) :
    Twin (pull (locSeed C' ld) g) (early (locSeed C' ld) g) (act C' ld 7 s x) (act C' ld 8 s x) := by
  cases x with
  | pub => exact absurd rfl hx
  | dealt => exact twin_dealt C' ld g s hs ..
  | tries => exact twin_tries C' ld g s hs
  | deal => rw [act_78 C' ld s _ (by exact Bool.false_ne_true)]; exact twin_calm (calm_deal C' ld s _ _) fun z h => (early_pull _ g h.1).symm
  | _ =>
    rw [act_78 C' ld s _ (by exact Bool.false_ne_true)]
    exact twin_calm (calm_rest C' ld s (fun z h => side_calm C' ld h) _ Bool.false_ne_true) fun z h => (early_pull _ g (side_not_own _ h)).symm
theorem early_seed (x : Op T) (hs : Made s) :
    fixed (pull (locSeed C' ld) g) (answer C' ld 7 x s) = fixed (early (locSeed C' ld) g) (midSeed C' ld x s) ∧
    ∀ r ∈ (fixed (pull (locSeed C' ld) g) (answer C' ld 7 x s)).support, Made r.2 := by
  by_cases hx : x.isOra
  · obtain ⟨z, rfl⟩ : ∃ z, x = .pub z := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    have t : Tame (fun z => ¬ Own (locSeed C' ld) z) (fun r => Made r.2) (answer C' ld 7 (.pub z) s) :=
      tame_bind (tame_mono (tame_plain (plain_ask C' ld s z)) (fun z h => by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        refine h.elim (side_not_own _) fun h => ?_
        unfold Own; unfold isBase at h; generalize (locSeed C' ld z).1 = y at h ⊢; rcases y with _ | _ | _ | _ <;> simp_all)
        fun _ h => h) fun _ _ => hs
    exact ⟨tame_fixed t fun z h => (early_pull _ g h).symm, tame_support t _⟩
  · have e := twin_refused s (p := fun s => act C' ld 7 s x) (q := fun s => act C' ld 8 s x) (twin_all C' ld g s hs x hx)
    have t := tame_refused s (p := fun s => act C' ld 8 s x) (P := fun r => Made s → Made r) (calm_all C' ld s x hx) id id
    have t' := fun r hr => tame_support t (early (locSeed C' ld) g) r hr hs
    rw [← e] at t'
    unfold midSeed; rw [if_neg hx]
    cases x <;> first | exact ⟨e, t'⟩ | exact absurd rfl hx
def Listed (s : Box' T) (t : List (Fin G.W.qRun × Key)) : Prop := Made s ∧ s.shown = t.map fun p => (p.1.val, p.2)
variable {s} {t : List (Fin G.W.qRun × Key)}
theorem named_eq (h : Listed s t) (k : Key) : named s k = (t.find? fun p => p.2 = k).map (·.1.val) := by
  unfold named; rw [h.2, List.find?_map]; simp [Function.comp_def]
theorem late_read (h : Listed s t) (z : Ora T) :
    walk (late (locSeed C' ld) g) (ask C' ld 7 s z) t = (fixed (pull (locSeed C' ld) g) (ask C' ld 8 s z)).map (·, t) := by
  have b : ∀ z, seedy (T := T) z = false → walk (late (locSeed C' ld) g) (call z) t =
      (fixed (pull (locSeed C' ld) g) (call z)).map (·, t) := fun z hz =>
    walk_tame (ok := Side (locSeed C' ld)) (P := fun _ => True) (p := call z) ⟨side_calm C' ld hz, fun _ => trivial⟩
      fun z h => late_pull _ g (.inl h) t
  have fin : ∀ {α : Type} (a : α), (PMF.pure a).map (·, t) = PMF.pure (a, t) := fun a => PMF.pure_map ..
  rcases z with x | _ | _ | _
  · cases x with
    | dealDigest pid i j x =>
      have seven : ask C' ld 7 s (.h (.dealDigest pid i j x)) = base (.h (.dealDigest pid i j x)) := by
        simp only [ask, read, Nat.reduceLeDiff, false_and, ↓reduceIte]; split <;> rfl
      rw [seven]
      by_cases hh : Holds C' ld i j x
      · have lt := slot_lt C' ld hh
        have e0 : locSeed (T := T) C' ld (.inl (.h (.dealDigest pid i j x))) = _ := if_pos hh
        refine (walk_call _ _ _).trans ?_
        unfold late; rw [e0]
        simp only [ask, read, lateAt, List.getElem?_eq_getElem lt, Option.bind_some, named_eq h, List.getD_eq_getElem _ _ lt]
        cases t.find? fun p => p.2 = x[slot C' ld j] with
        | none =>
          refine Eq.trans ?_ (fin _).symm
          unfold pull; rw [e0]
        | some p =>
          simp only [Option.map_some]; rw [if_pos ⟨le_rfl, hh⟩]
          refine Eq.trans ?_ (fin _).symm
          unfold pull; rw [show locSeed C' ld (.inr (.dealt p.1.val pid j _)) = _ from dif_pos p.1.2]
      · have e0 : locSeed (T := T) C' ld (.inl (.h (.dealDigest pid i j x))) = _ := if_neg hh
        have eight : ask C' ld 8 s (.h (.dealDigest pid i j x)) = base (.h (.dealDigest pid i j x)) := by
          simp only [ask, read]; split
          · exact if_neg fun u => hh u.2
          · rfl
        rw [eight]
        refine (walk_call _ _ _).trans (Eq.trans ?_ (fin _).symm)
        unfold late pull; rw [e0]; rfl
    | pieceKey k sid C =>
      have seven : ask C' ld 7 s (.h (.pieceKey k sid C)) = base (.h (.pieceKey k sid C)) := by
        simp only [ask, read, Nat.reduceLeDiff, false_and, ↓reduceIte]; split <;> rfl
      rw [seven]
      by_cases hh : C = C'
      · have e0 : locSeed (T := T) C' ld (.inl (.h (.pieceKey k sid C))) = _ := if_pos hh
        refine (walk_call _ _ _).trans ?_
        unfold late; rw [e0]
        simp only [ask, read, lateAt, named_eq h]
        rw [show (fun p : Fin G.W.qRun × Key => @decide (p.2 = k) (propDecidable _)) = fun p => decide (p.2 = k) from by funext; congr]
        cases t.find? fun p => p.2 = k with
        | none =>
          refine Eq.trans ?_ (fin _).symm
          unfold pull; rw [e0]
        | some p =>
          simp only [Option.map_some]; rw [if_pos ⟨le_rfl, hh⟩]
          refine Eq.trans ?_ (fin _).symm
          unfold pull; rw [show locSeed C' ld (.inr (.pieceKey p.1.val sid)) = _ from dif_pos p.1.2]
      · have e0 : locSeed (T := T) C' ld (.inl (.h (.pieceKey k sid C))) = _ := if_neg hh
        have eight : ask C' ld 8 s (.h (.pieceKey k sid C)) = base (.h (.pieceKey k sid C)) := by
          simp only [ask, read]; split
          · exact if_neg fun u => hh u.2
          · rfl
        rw [eight]
        refine (walk_call _ _ _).trans (Eq.trans ?_ (fin _).symm)
        unfold late pull; rw [e0]; rfl
    | _ =>
      simp only [ask, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and, true_and]
      repeat' first | exact b _ rfl | split
  · simp only [ask, Nat.reduceLeDiff, ↓reduceIte, false_and]; exact b _ rfl
  · exact b _ rfl
  · exact b _ rfl
theorem late_calm {p : Low T (α × Box' T)} (h : Listed s t) (c : Tame (fun z => Side (locSeed C' ld) z ∨ Own (locSeed C' ld) z)
    (fun r => Held s r.2) p) (F : (α × Box' T) × _ → ℝ≥0∞) (F' : α × Box' T → ℝ≥0∞) (u : ∀ r s' t', Listed s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (late (locSeed C' ld) g) p t) F ≤ avg (fixed (pull (locSeed C' ld) g) p) F' := by
  rw [walk_tame c fun z h => late_pull _ g h t, avg_map]
  exact avg_le_avg fun y hy => have := tame_support c _ y hy; u _ _ _ ⟨this.2 h.1, this.1.trans h.2⟩
theorem dealOf_made (s : Box' T) {m a} (e : s.made m = some a) (x) : dealOf 8 s m x = up (cell (.deal m x)) := by
  simp only [dealOf, e]; rfl
theorem act_unmade (s : Box' T) {m} (e : s.made m = none) : act C' ld 8 s (.deal m (.seed C')) = failure := by
  have : ∀ s : Box' T, s.made m = none → dealOf 8 s m (.seed C') = failure := fun s e => by simp only [dealOf, e]; rfl
  simp only [act, must, Late, ↓reduceIte, true_and]
  split
  · split
    · rw [this _ (by exact e)]; rfl
    · show (·, _) <$> dealOf 8 _ m _ = _; rw [this _ (by exact e)]; rfl
  · rfl
theorem act_show (s : Box' T) {m a} (hc : ∀ ms ∈ s.star, ∀ a, Honest a → ms a = m → a ≠ ld) (e : s.made m = some a) :
    act C' ld 8 s (.deal m (.seed C')) = if m ∉ s.shown.map (·.1) then up (cell (.deal m (.seed C'))) >>= fun k =>
      (·, { s with past := m :: s.past, shown := s.shown ++ [(m, k)] }) <$> up (cell (.deal m (.seed C')))
    else (·, { s with past := m :: s.past }) <$> up (cell (.deal m (.seed C'))) := by
  simp only [act, must, Late, ↓reduceIte, true_and]
  rw [if_pos ⟨fun h => (by cases h), fun ms a b c d _ => ⟨hc ms a b c d, fun h => by cases h⟩⟩]
  split
  · rw [dealOf_made _ (by exact e)]
    show up (cell (.deal m (.seed C'))) >>= _ = _
    congr 1; funext k
    show (·, _) <$> dealOf 8 _ m _ = _; rw [dealOf_made _ (by exact e)]
  · show (·, _) <$> dealOf 8 _ m _ = _; rw [dealOf_made _ (by exact e)]
theorem late_deal (h : Listed s t) (m x) (F : (Option x.Ans × Box' T) × _ → ℝ≥0∞) (F' : Option x.Ans × Box' T → ℝ≥0∞)
    (u : ∀ r s' t', Listed s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (late (locSeed C' ld) g) (refused (fun s => act C' ld 8 s (.deal m x)) s) t) F ≤
      avg (fixed (pull (locSeed C' ld) g) (refused (fun s => act C' ld 8 s (.deal m x)) s)) F' := by
  by_cases e : x = .seed C'
  swap
  · refine late_calm C' ld g h (tame_refused s ?_ ⟨rfl, id⟩ ⟨rfl, id⟩) F F' u
    have : Side (locSeed (T := T) C' ld) (.inr (.deal m x)) := by
      unfold Side; cases x <;> simp only [locSeed] <;> first | rfl | (rw [dif_neg fun u => e (by rw [u.1])])
    simp only [act, e, false_and, ↓reduceIte]
    refine calm_seq (calm_true (calm_must _)) fun _ => ?_
    split <;> exact calm_map (calm_seq (calm_discard (calm_true (calm_got _))) fun _ => calm_up ⟨.inl this, fun _ => trivial⟩)
      fun _ => ⟨rfl, id⟩
  subst e
  have stop : ∀ s' : Box' T, Listed s' t → avg (walk (late (locSeed C' ld) g) (pure (none, s') : Low T _) t) F ≤
      avg (fixed (pull (locSeed C' ld) g) (pure (none, s'))) F' := fun s' h => by
    show avg (PMF.pure _) _ ≤ avg (PMF.pure _) _; rw [avg_pure, avg_pure]; exact u _ _ _ h
  unfold refused; split
  · exact stop s h
  beta_reduce
  by_cases hc : ∀ ms ∈ s.star, ∀ a, Honest a → ms a = m → a ≠ ld
  swap
  · have : act C' ld 8 s (.deal m (.seed C')) = failure := by
      simp only [act, must]; rw [if_neg fun u => hc fun ms a b c d => (u.2 ms a b c d rfl).1]; rfl
    rw [this]; exact stop _ h
  cases e : s.made m with
  | none => rw [act_unmade C' ld s e]; exact stop _ h
  | some a =>
    have lt : m < G.W.qRun := h.1 m (by simp [e])
    have e0 : locSeed (T := T) C' ld (.inr (.deal m (.seed C'))) = _ := dif_pos ⟨rfl, lt⟩
    have mem : m ∈ s.shown.map (·.1) ↔ ⟨m, lt⟩ ∈ t.map (·.1) := by
      rw [h.2]; simp only [List.map_map, List.mem_map, Function.comp_def]
      exact ⟨fun ⟨p, a, b⟩ => ⟨p, a, Fin.ext b⟩, fun ⟨p, a, b⟩ => ⟨p, a, by rw [b]⟩⟩
    have e1 : pull (locSeed C' ld) g (.inr (.deal m (.seed C'))) = g (.inr (.name ⟨m, lt⟩)) := by unfold pull; rw [e0]; rfl
    have e2 : ∀ t, late (locSeed C' ld) g (.inr (.deal m (.seed C'))) t = (g (.inr (.name ⟨m, lt⟩)),
        if ⟨m, lt⟩ ∈ t.map (·.1) then t else t ++ [(⟨m, lt⟩, g (.inr (.name ⟨m, lt⟩)))]) := fun t => by
      unfold late; rw [e0]; simp only [lateAt]; congr
    rw [act_show C' ld s hc e]
    generalize late (locSeed C' ld) g = st at e2 ⊢
    generalize pull (locSeed C' ld) g = g' at e1 ⊢
    let z : Ora T ⊕ Cell G := .inr (.deal m (.seed C'))
    split
    · rename_i hm
      show avg (PMF.pure ((some (st z (st z t).2).1, { s with past := m :: s.past, shown := s.shown ++ [(m, (st z t).1)] }),
        (st z (st z t).2).2)) F ≤ avg (PMF.pure (some (g' z), { s with past := m :: s.past, shown := s.shown ++ [(m, g' z)] })) F'
      rw [avg_pure, avg_pure]
      simp only [z, e1, e2, if_neg (mt mem.2 hm)]
      exact u _ _ _ ⟨h.1, by simp [h.2]⟩
    · rename_i hm
      show avg (PMF.pure ((some (st z t).1, { s with past := m :: s.past }), (st z t).2)) F ≤
        avg (PMF.pure (some (g' z), { s with past := m :: s.past })) F'
      rw [avg_pure, avg_pure]
      simp only [z, e1, e2, if_pos (mem.1 (not_not.1 hm))]
      exact u _ _ _ h
theorem late_act (x : Op T) (hx : ¬ x.isOra) (h : Listed s t) (F : (Option x.Value × Box' T) × _ → ℝ≥0∞) (F' : Option x.Value × Box' T → ℝ≥0∞)
    (u : ∀ r s' t', Listed s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (late (locSeed C' ld) g) (refused (fun s => act C' ld 8 s x) s) t) F ≤
      avg (fixed (pull (locSeed C' ld) g) (refused (fun s => act C' ld 8 s x) s)) F' := by
  by_cases d : ∃ m y, x = .deal m y
  · obtain ⟨m, y, rfl⟩ := d; exact late_deal C' ld g h m y F F' u
  refine late_calm C' ld g h (tame_refused s (p := fun s => act C' ld 8 s x) ?_ ⟨rfl, id⟩ ⟨rfl, id⟩) F F' u
  cases x with
  | pub => exact absurd rfl hx
  | deal => exact absurd ⟨_, _, rfl⟩ d
  | dealt | tries => exact calm_eval C' ld s _ rfl
  | _ => exact calm_rest C' ld s (fun z h => .inl (side_calm C' ld h)) _ Bool.false_ne_true
theorem late_seed (x : Op T) (h : Listed s t) (F : (x.Reply × Box' T) × _ → ℝ≥0∞) (F' : x.Reply × Box' T → ℝ≥0∞)
    (u : ∀ r s' t', Listed s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (late (locSeed C' ld) g) (midSeed C' ld x s) t) F ≤ avg (fixed (pull (locSeed C' ld) g) (answer C' ld 8 x s)) F' := by
  by_cases hx : x.isOra
  · obtain ⟨z, rfl⟩ : ∃ z, x = .pub z := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    show avg (walk _ ((·, s) <$> ask C' ld 7 s z) t) F ≤ avg (fixed _ ((·, s) <$> ask C' ld 8 s z)) F'
    rw [walk_map, late_read C' ld g h, fixed_map, avg_map, avg_map, avg_map]
    exact avg_le_avg fun y _ => u _ _ _ h
  · have t := late_act C' ld g x hx h
    unfold midSeed; rw [if_neg hx]
    cases x <;> first | exact t F F' u | exact absurd rfl hx
instance : Nonempty (Box' T) := ⟨⟨0, 0, 0, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none, fun _ _ => none, [], [], [],
  none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, [], false, false⟩⟩
theorem hop_seed (tl : Tools) (c : Win) [∀ x, Countable (T.A x)] (B : Keygen.Caller T) (v : Gains) (M n : ℕ) (hv : v.Bounds Op.isOra B)
    (hB : Sends Op.isOra B M) : Hop v n ((boxed C' ld 7 T c).chance B) ((boxed C' ld 8 T c).chance B) G.W.qRun G.W.qRun 256 := by
  have hf := fun (P : Unit × Box' T → Prop) h => tame_mono (tame_first (ok := Side (locSeed (T := T) C' ld)) C' ld c) (fun _ h => h) (P' := P) h
  have hl := fun a s => tame_last (ok := Side (locSeed (T := T) C' ld)) C' ld s (fun y => side_calm C' ld rfl) c a
  have a := le_early (ha := answer C' ld 7) (hm := midSeed C' ld) tl (fair_seed C' ld) Made (hf _ fun _ h => h.2.2.2) hl
    (fun g x s => early_seed C' ld g s x) B
  have b := tabled_le (hb := answer C' ld 8) (hm := midSeed C' ld) tl (fair_seed C' ld) (fun _ s t s' => s = s' ∧ Listed s t)
    (fun _ => False) (fun _ => False) (fun _ => hf _ fun _ h => ⟨rfl, h.2.2.2, h.1⟩) hl (fun _ _ _ _ h => h.1)
    (fun _ _ _ _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ h => h.elim)
    (fun g x s t F F' r u _ _ => late_seed C' ld g x r.2 F F' fun y s' t' h => u y s' t' ⟨rfl, h⟩) B
  have k := near (loc := locSeed C' ld) (ν := laws Ora.law Cell.law) (νY := Rest.law) (hm := midSeed C' ld) tl Op.isOra 0 M n (by simp)
    (hf _ fun _ _ => trivial) hl (fun x s hx => by
      cases x <;> first | exact ⟨_, rfl, plain_ask C' ld s _⟩ | cases hx)
    (fun x s hx => by
      have t := tame_refused s (p := fun s => act C' ld 8 s x) (P := fun r => Made s → Made r) (calm_all C' ld s x hx) id id
      unfold midSeed; rw [if_neg hx]
      cases x <;> first | exact tame_calls t 0 | exact absurd rfl hx) B v hv hB
  rw [boxed_on, boxed_on]
  simp only [Fintype.card_fin, Fintype.card_fun, show ((256 ^ 32 : ℕ) : ℝ) = 2 ^ 256 by norm_num] at k
  unfold Hop Near at *
  exact (Real.sqrt_le_sqrt a).trans (k.trans (by gcongr))
end Rime.Mldsa87.Keygen.Shown
