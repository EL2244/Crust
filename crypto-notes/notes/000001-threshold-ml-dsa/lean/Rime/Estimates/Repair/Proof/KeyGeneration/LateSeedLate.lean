import Rime.Estimates.Repair.Proof.KeyGeneration.LateSeedMid
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} (C' : PieceSet G) (ld : Party G)
def Listed (s : Box' T) (t : List (Hd C' × Key)) : Prop := Made s ∧ s.shown = t.map fun p => (p.1.1.val, p.1.2.1, p.2)
def Quiet (z : Ora T ⊕ Cell G) : Prop := ∃ st ns, (locSeed (T := T) C' z).1 = .inr (.point st ns) ∧ ns.all Sum.isLeft = true ∧
  ∀ C ∈ st.places, C ∉ cover C'
def Ok (z : Ora T ⊕ Cell G) : Prop := M.Side (locSeed (T := T) C') z ∨ M.Eval Stem.places (hpos C') (locSeed C') z ∨ Quiet C' z
theorem marked_plain {t : List (Hd C' × Key)} {st : Stem G} (h : ∀ C ∈ st.places, C ∉ cover C') (x : List Key) :
    Many.marked Stem.places (hpos C') t st x = x.map .inl := by
  unfold Many.marked
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.getElem_mapIdx, List.getElem_map]
  rw [List.find?_eq_none.2 fun y _ e => ?_]
  simp only [decide_eq_true_eq] at e
  exact h _ (List.mem_of_getElem? e.2) y.1.2.2
variable (g : M.Table (Below T) Key (Hd C') (Stem.Ans (G := G)))
theorem late_ok {z : Ora T ⊕ Cell G} (h : Ok C' z) (t : List (Hd C' × Key)) :
    M.late Stem.places (hpos C') (locSeed C') g z t = (M.pull (locSeed C') g z, t) := by
  rcases h with h | h | ⟨st, ns, e, hb, hc⟩
  · exact M.late_pull Stem.places (hpos C') (locSeed C') g (.inl h) t
  · exact M.late_pull Stem.places (hpos C') (locSeed C') g (.inr h) t
  unfold M.late M.pull; generalize locSeed C' z = y at e ⊢
  obtain ⟨c, m⟩ := y; dsimp only at e; subst e
  simp only [M.lateAt, if_neg (M.bare_not Stem.places (hpos C') hb)]
  rw [marked_plain C' hc, M.filterMap_bare hb]
variable {s : Box' T} {t : List (Hd C' × Key)}
theorem find_both {β Q : Type} {p q : β → Bool} {l : List β} {φ : β → Q} {z : Q} {y : β}
    (h1 : Option.map φ (l.find? p) = some z) (h2 : l.find? q = some y) (h : ∀ b, p b = q b) : z = φ y := by
  rw [funext h, h2] at h1; exact (Option.some.inj h1).symm
theorem find_none1 {β Q : Type} {p q : β → Bool} {l : List β} {φ : β → Q} {z : Q}
    (h1 : Option.map φ (l.find? p) = some z) (h2 : l.find? q = none) (h : ∀ b, p b = q b) : False := by
  rw [funext h, h2] at h1; cases h1
theorem find_none2 {β Q : Type} {p q : β → Bool} {l : List β} {φ : β → Q} {y : β}
    (h1 : Option.map φ (l.find? p) = none) (h2 : l.find? q = some y) (h : ∀ b, p b = q b) : False := by
  rw [funext h, h2] at h1; cases h1
theorem marks_eq (h : Listed C' s t) (st : Stem G) (x : List Key) :
    marks s st x = (Many.marked Stem.places (hpos C') t st x).map (Sum.map id fun h => h.1.val) := by
  unfold marks Many.marked; rw [h.2]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < x.length := by simpa using h1
  simp only [List.getElem_mapIdx, List.getElem_map, List.find?_map]
  split
  next z e1 =>
    split
    next y e2 => have := find_both e1 e2 (fun b => by simp only [Function.comp_apply]; exact decide_eq_decide.2 Iff.rfl); subst this; rfl
    next e2 => exact (find_none1 e1 e2 (fun b => by simp only [Function.comp_apply]; exact decide_eq_decide.2 Iff.rfl)).elim
  next e1 =>
    split
    next y e2 => exact (find_none2 e1 e2 (fun b => by simp only [Function.comp_apply]; exact decide_eq_decide.2 Iff.rfl)).elim
    next e2 => rfl
theorem marked_places {st : Stem G} {x : List Key} {k : ℕ} {hh : Hd C'}
    (e : (Many.marked Stem.places (hpos C') t st x)[k]? = some (.inr hh)) : st.places[k]? = some (hpos C' hh) := by
  unfold Many.marked at e
  rw [List.getElem?_mapIdx] at e
  cases hx : x[k]? with
  | none => rw [hx] at e; cases e
  | some n =>
    rw [hx] at e; simp only [Option.map_some, Option.some.injEq] at e
    split at e
    · rename_i y hy; cases e; have := List.find?_some hy; simp only [decide_eq_true_eq] at this; exact this.2
    · cases e
theorem conv_marks (h : Listed C' s t) (st : Stem G) (x : List Key) :
    conv C' st (marks s st x) = Many.marked Stem.places (hpos C') t st x ∧ Valid C' st (marks s st x) := by
  have key : ∀ k (hk : k < (Many.marked Stem.places (hpos C') t st x).length),
      lift1 C' st k (Sum.map id (fun h : Hd C' => h.1.val) (Many.marked Stem.places (hpos C') t st x)[k]) =
        some (Many.marked Stem.places (hpos C') t st x)[k] := by
    intro k hk
    cases e : (Many.marked Stem.places (hpos C') t st x)[k] with
    | inl n => rfl
    | inr hh =>
      have e' := marked_places C' (t := t) (st := st) (x := x) (k := k) (hh := hh) (by rw [List.getElem?_eq_getElem hk, e])
      simp only [Sum.map_inr, lift1, hAt, e']
      rw [dif_pos (show (hh.1 : ℕ) < G.W.qRun ∧ hpos C' hh ∈ cover C' from ⟨hh.1.isLt, hh.2.2⟩)]
      rfl
  rw [marks_eq C' h]
  refine ⟨List.ext_getElem (by simp [conv]) fun k h1 h2 => ?_, fun k y hy => ?_⟩
  · simp only [conv, List.getElem_mapIdx, List.getElem_map, key k h2, Option.getD_some]
  · rw [List.getElem?_map] at hy
    cases e : (Many.marked Stem.places (hpos C') t st x)[k]? with
    | none => rw [e] at hy; cases hy
    | some z =>
      rw [e] at hy; simp only [Option.map_some, Option.some.injEq] at hy; subst hy
      obtain ⟨hk, hz⟩ := List.getElem?_eq_some_iff.1 e
      have := key k hk; rw [hz] at this; rw [this]; rfl
theorem marks_left {st : Stem G} {x : List Key} (hr : ¬ ∃ y ∈ marks s st x, y.isRight = true) : marks s st x = x.map .inl := by
  apply List.ext_getElem?; intro k
  rw [List.getElem?_map]
  have hr' : ∀ y, (marks s st x)[k]? = some y → y.isRight = false := fun y hy => by
    by_contra hc; exact hr ⟨y, List.mem_of_getElem? hy, by simpa using hc⟩
  cases hx : x[k]? with
  | none => unfold marks; rw [List.getElem?_mapIdx, hx]; rfl
  | some n =>
    unfold marks at hr' ⊢; rw [List.getElem?_mapIdx, hx] at hr' ⊢
    have := hr' _ rfl
    revert this; simp only [Option.map_some]; split
    · intro c; cases c
    · intro _; rfl
theorem map_back_inl {l : List (Key ⊕ Hd C')} {x : List Key} (e : l.map (Sum.map id fun h : Hd C' => h.1.val) = x.map .inl) :
    l = x.map .inl := by
  induction l generalizing x with
  | nil => cases x <;> simp_all
  | cons a l ih =>
    cases x with
    | nil => simp at e
    | cons b x =>
      simp only [List.map_cons, List.cons.injEq] at e
      obtain ⟨e1, e2⟩ := e
      rw [ih e2]; cases a <;> simp_all
theorem marked_left (h : Listed C' s t) {st : Stem G} {x : List Key} (hr : ¬ ∃ y ∈ marks s st x, y.isRight = true) :
    Many.marked Stem.places (hpos C') t st x = x.map .inl :=
  map_back_inl C' ((marks_eq C' h st x).symm.trans (marks_left hr))
theorem late_read (h : Listed C' s t) (z : Ora T) :
    walk (M.late Stem.places (hpos C') (locSeed C') g) (ask ld 7 s z) t =
      (fixed (M.pull (locSeed C') g) (ask ld 8 s z)).map (·, t) := by
  have b : ∀ z, seedy (T := T) z = false → walk (M.late Stem.places (hpos C') (locSeed C') g) (call z) t =
      (fixed (M.pull (locSeed C') g) (call z)).map (·, t) := fun z hz =>
    walk_tame (ok := M.Side (locSeed C')) (P := fun _ => True) (p := call z) ⟨side_calm C' hz, fun _ => trivial⟩
      fun z h => M.late_pull Stem.places (hpos C') (locSeed C') g (.inl h) t
  have fin : ∀ {α : Type} (a : α), (PMF.pure a).map (·, t) = PMF.pure (a, t) := fun a => PMF.pure_map ..
  rcases z with x | _ | _ | _
  · cases x with
    | dealDigest pid i j x =>
      have e7 : ask ld 7 s (.h (.dealDigest pid i j x)) = base (.h (.dealDigest pid i j x)) := by
        simp only [ask, read, readHid, Nat.reduceLeDiff, false_and, ↓reduceIte]; rfl
      rw [e7]
      show PMF.pure (M.late Stem.places (hpos C') (locSeed C') g (.inl (.h (.dealDigest pid i j x))) t) = _
      have l7 : M.late Stem.places (hpos C') (locSeed C') g (.inl (.h (.dealDigest pid i j x))) t =
          (g (.inr (.point (.dealt pid i j) (Many.marked Stem.places (hpos C') t (.dealt pid i j) x))), t) := by
        have hb : (x.map (Sum.inl : Key → Key ⊕ Hd C')).all Sum.isLeft = true := by simp
        simp only [M.late, locSeed, M.lateAt, if_neg (M.bare_not Stem.places (hpos C') hb)]; rw [filterMap_inl]; try rfl
      rw [l7]
      simp only [ask, read, readHid, Nat.reduceLeDiff, true_and]
      split
      · rename_i hr
        obtain ⟨cv, vd⟩ := conv_marks C' h (.dealt pid i j) x
        have hv : Valid C' (.dealt pid i j) (marks s (.dealt pid i j) x) ∧ (marks s (.dealt pid i j) x).any Sum.isRight = true := ⟨vd, List.any_eq_true.2 hr⟩
        show _ = (PMF.pure (M.pull (locSeed C') g (.inr (.hid (.dealt pid i j) (marks s (.dealt pid i j) x))))).map (·, t)
        rw [fin]; unfold M.pull; rw [show locSeed (T := T) C' (.inr (.hid (.dealt pid i j) (marks s (.dealt pid i j) x))) = _ from if_pos hv, cv]; rfl
      · rename_i hr
        show _ = (PMF.pure (M.pull (locSeed C') g (.inl (.h (.dealDigest pid i j x))))).map (·, t)
        rw [fin, marked_left C' h hr]; rfl
    | pieceKey k sid C =>
      have e7 : ask ld 7 s (.h (.pieceKey k sid C)) = base (.h (.pieceKey k sid C)) := by
        simp only [ask, read, readHid, Nat.reduceLeDiff, false_and, ↓reduceIte]; rfl
      rw [e7]
      show PMF.pure (M.late Stem.places (hpos C') (locSeed C') g (.inl (.h (.pieceKey k sid C))) t) = _
      have l7 : M.late Stem.places (hpos C') (locSeed C') g (.inl (.h (.pieceKey k sid C))) t =
          (g (.inr (.point (.piece sid C) (Many.marked Stem.places (hpos C') t (.piece sid C) [k]))), t) := by
        have hb : [(Sum.inl k : Key ⊕ Hd C')].all Sum.isLeft = true := rfl
        simp only [M.late, locSeed, M.lateAt, if_neg (M.bare_not Stem.places (hpos C') hb)]; rfl
      rw [l7]
      simp only [ask, read, readHid, Nat.reduceLeDiff, true_and]
      split
      · rename_i hr
        obtain ⟨cv, vd⟩ := conv_marks C' h (.piece sid C) [k]
        have hv : Valid C' (.piece sid C) (marks s (.piece sid C) [k]) ∧ (marks s (.piece sid C) [k]).any Sum.isRight = true := ⟨vd, List.any_eq_true.2 hr⟩
        show _ = (PMF.pure (M.pull (locSeed C') g (.inr (.hid (.piece sid C) (marks s (.piece sid C) [k]))))).map (·, t)
        rw [fin]; unfold M.pull; rw [show locSeed (T := T) C' (.inr (.hid (.piece sid C) (marks s (.piece sid C) [k]))) = _ from if_pos hv, cv]; rfl
      · rename_i hr
        show _ = (PMF.pure (M.pull (locSeed C') g (.inl (.h (.pieceKey k sid C))))).map (·, t)
        rw [fin, marked_left C' h hr]; rfl
    | partyKey sid a x =>
      have e7 : ask ld 7 s (.h (.partyKey sid a x)) = base (.h (.partyKey sid a x)) := by
        simp only [ask, read, readHid, Nat.reduceLeDiff, false_and, ↓reduceIte]; rfl
      rw [e7]
      show PMF.pure (M.late Stem.places (hpos C') (locSeed C') g (.inl (.h (.partyKey sid a x))) t) = _
      have l7 : M.late Stem.places (hpos C') (locSeed C') g (.inl (.h (.partyKey sid a x))) t =
          (g (.inr (.point (.key sid a) (Many.marked Stem.places (hpos C') t (.key sid a) x))), t) := by
        have hb : (x.map (Sum.inl : Key → Key ⊕ Hd C')).all Sum.isLeft = true := by simp
        simp only [M.late, locSeed, M.lateAt, if_neg (M.bare_not Stem.places (hpos C') hb)]; rw [filterMap_inl]; try rfl
      rw [l7]
      simp only [ask, read, readHid, Nat.reduceLeDiff, true_and]
      split
      · rename_i hr
        obtain ⟨cv, vd⟩ := conv_marks C' h (.key sid a) x
        have hv : Valid C' (.key sid a) (marks s (.key sid a) x) ∧ (marks s (.key sid a) x).any Sum.isRight = true := ⟨vd, List.any_eq_true.2 hr⟩
        show _ = (PMF.pure (M.pull (locSeed C') g (.inr (.hid (.key sid a) (marks s (.key sid a) x))))).map (·, t)
        rw [fin]; unfold M.pull; rw [show locSeed (T := T) C' (.inr (.hid (.key sid a) (marks s (.key sid a) x))) = _ from if_pos hv, cv]; rfl
      · rename_i hr
        show _ = (PMF.pure (M.pull (locSeed C') g (.inl (.h (.partyKey sid a x))))).map (·, t)
        rw [fin, marked_left C' h hr]; rfl
    | _ =>
      simp only [ask, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and, true_and]
      repeat' first | exact b _ rfl | split
  · simp only [ask, Nat.reduceLeDiff, ↓reduceIte, false_and]; exact b _ rfl
  · exact b _ rfl
  · exact b _ rfl
def Held (s s' : Box' T) : Prop := s'.shown = s.shown ∧ (Made s → Made s')
theorem late_calm {p : Low T (α × Box' T)} (h : Listed C' s t) (c : Tame (Ok C') (fun r => Held s r.2) p)
    (F : (α × Box' T) × _ → ℝ≥0∞) (F' : α × Box' T → ℝ≥0∞) (u : ∀ r s' t', Listed C' s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (M.late Stem.places (hpos C') (locSeed C') g) p t) F ≤ avg (fixed (M.pull (locSeed C') g) p) F' := by
  rw [walk_tame c fun z h => late_ok C' g h t, avg_map]
  exact avg_le_avg fun y hy => have := tame_support c _ y hy; u _ _ _ ⟨this.2 h.1, this.1.trans h.2⟩
theorem calm_mapM' {ok : Ora T ⊕ Cell G → Prop} {ι : Type} {f : ι → Act T α} (l : List ι) (h : ∀ i ∈ l, Calm ok (fun _ => True) (f i)) :
    Calm ok (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => exact calm_pure trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact calm_seq (h a List.mem_cons_self) fun _ => calm_seq (ih fun i hi => h i (List.mem_cons_of_mem _ hi)) fun _ => calm_pure trivial
variable (s) in
theorem calm_hid8 (hs : Made s) (st : Stem G) (m : PieceSet G → ℕ) (rest : PieceSet G → Key) :
    Calm (Ok C') (fun _ => True) (hidAt C' 8 s st m rest) := by
  simp only [hidAt, Nat.reduceLeDiff, true_and, ↓reduceIte]
  split
  · rename_i hc
    refine calm_bind (calm_must _) fun _ hm => calm_up (tame_cell ?_)
    have hmn : ∀ C ∈ st.places, C ∈ cover C' → m C < G.W.qRun := fun C h1 h2 => hs _ (hm C h1 h2)
    have ev := evals_hid C' hmn hc (rest := rest)
    refine .inr (.inl ⟨st, conv C' st (hidList C' st m rest), ?_, ev⟩)
    rw [show locSeed (T := T) C' (.inr (.hid st (hidList C' st m rest))) = _ from if_pos ⟨valid_hid C' hmn, any_hid C' hc⟩]
  · rename_i hc
    have hc' : ∀ C ∈ st.places, C ∉ cover C' := fun C h1 h2 => hc ⟨C, h1, h2⟩
    unfold seedsOf
    refine calm_seq (calm_mapM' _ fun C hC => ?_) fun v => calm_up ?_
    · rw [if_neg (hc' C hC)]; exact calm_pure trivial
    · cases st <;> exact tame_base (.inr (.inr ⟨_, _, rfl, by simp, hc'⟩))
theorem late_act (x : Op T) (hx : ¬ x.isOra) (hd : ¬ ∃ m y, x = .deal m y) (h : Listed C' s t)
    (F : (Option x.Value × Box' T) × _ → ℝ≥0∞) (F' : Option x.Value × Box' T → ℝ≥0∞)
    (u : ∀ r s' t', Listed C' s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (M.late Stem.places (hpos C') (locSeed C') g) (refused (fun s => act C' ld 8 s x) s) t) F ≤
      avg (fixed (M.pull (locSeed C') g) (refused (fun s => act C' ld 8 s x) s)) F' := by
  refine late_calm C' g h (tame_refused s (p := fun s => act C' ld 8 s x) ?_ ⟨rfl, id⟩ ⟨rfl, id⟩) F F' u
  have hk : ∀ z, seedy z = false → imagy z = false → Ok (T := T) C' z := fun z h _ => .inl (side_calm C' h)
  by_cases p : Plain x
  · exact tame_mono (calm_plain hk C' ld s x p) (fun _ h => h) fun o h a e => ⟨(h a e).1, (h a e).2.2.2⟩
  by_cases e : HidOp x
  · exact tame_mono (calm_hid hk C' ld s (calm_hid8 C' s h.1) x e) (fun _ h => h) fun o h a e => ⟨(h a e).1, (h a e).2.2.2⟩
  by_cases e' : EyeOp x
  · exact tame_mono (calm_eye C' ld s (fun z h => .inl (side_calm C' h)) x e') (fun _ h => h) fun o h a e =>
      ⟨(h a e).2, fun hs m hm => hs m (by rw [← (h a e).1]; exact hm)⟩
  cases x with
  | deal m y => exact absurd ⟨m, y, rfl⟩ hd
  | _ => first | exact absurd rfl hx | exact absurd rfl e | exact absurd rfl p | exact absurd rfl e'
variable (s) in
theorem act_unmade {m} (e : s.made m = none) (C : PieceSet G) : act C' ld 8 s (.deal m (.seed C)) = failure := by
  simp only [act, must]
  split
  · by_cases l : Late C' (.seed C)
    · simp only [if_pos l, pure_bind]; split <;> simp only [dealOf, Nat.reduceLeDiff, ↓reduceIte, e] <;> (try rfl)
    · simp only [if_neg l, pure_bind]; split <;> simp only [dealOf, Nat.reduceLeDiff, ↓reduceIte, e] <;> (try rfl)
  · rfl
variable (s) in
theorem act_new {m a} {C : PieceSet G} (hC : C ∈ cover C') (hc : ∀ ms ∈ s.star, ∀ a, Honest a → ms a ≠ m) (e : s.made m = some a)
    (hn : ∀ z ∈ s.shown, (z.1, z.2.1) ≠ (m, C)) :
    act C' ld 8 s (.deal m (.seed C)) = up (cell (.deal m (.seed C))) >>= fun k =>
      (·, { s with past := m :: s.past, shown := s.shown ++ [(m, C, k)] }) <$> up (cell (.deal m (.seed C))) := by
  have l : Late C' (.seed C) := hC
  simp only [act, must]
  rw [if_pos ⟨(fun h => by cases h), fun ms hm a ha hma _ => absurd hma (hc ms hm a ha)⟩]
  simp only [if_pos l, pure_bind]
  rw [if_pos ⟨hC, hn⟩]
  simp only [dealOf, Nat.reduceLeDiff, ↓reduceIte, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, e]
  rfl
variable (s) in
theorem act_old {m a} {C : PieceSet G} (hC : C ∈ cover C') (hc : ∀ ms ∈ s.star, ∀ a, Honest a → ms a ≠ m) (e : s.made m = some a)
    (hn : ¬ ∀ z ∈ s.shown, (z.1, z.2.1) ≠ (m, C)) :
    act C' ld 8 s (.deal m (.seed C)) = (·, { s with past := m :: s.past }) <$> up (cell (.deal m (.seed C))) := by
  have l : Late C' (.seed C) := hC
  simp only [act, must]
  rw [if_pos ⟨(fun h => by cases h), fun ms hm a ha hma _ => absurd hma (hc ms hm a ha)⟩]
  simp only [if_pos l, pure_bind]
  rw [if_neg fun u => hn u.2]
  simp only [dealOf, Nat.reduceLeDiff, ↓reduceIte, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, e]
  rfl
theorem late_deal (h : Listed C' s t) (m : ℕ) (y : Deal G) (F : (Option y.Ans × Box' T) × _ → ℝ≥0∞) (F' : Option y.Ans × Box' T → ℝ≥0∞)
    (u : ∀ r s' t', Listed C' s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (M.late Stem.places (hpos C') (locSeed C') g) (refused (fun s => act C' ld 8 s (.deal m y)) s) t) F ≤
      avg (fixed (M.pull (locSeed C') g) (refused (fun s => act C' ld 8 s (.deal m y)) s)) F' := by
  have stop : ∀ s' : Box' T, Listed C' s' t → avg (walk (M.late Stem.places (hpos C') (locSeed C') g) (pure (none, s') : Low T _) t) F ≤
      avg (fixed (M.pull (locSeed C') g) (pure (none, s'))) F' := fun s' h => by
    show avg (PMF.pure _) _ ≤ avg (PMF.pure _) _; rw [avg_pure, avg_pure]; exact u _ _ _ h
  by_cases hy : ∃ C, y = .seed C ∧ C ∈ cover C'
  swap
  · have side : ∀ m', Ok (T := T) C' (.inr (.deal m' y)) := fun m' => by
      cases y with
      | seed C =>
        left; unfold M.Side
        rw [show locSeed (T := T) C' (.inr (.deal m' (.seed C))) = _ from dif_neg fun hm => hy ⟨C, rfl, hm.2⟩]
      | _ => exact .inl rfl
    refine late_calm C' g h (tame_refused s (p := fun s => act C' ld 8 s (.deal m y)) (P := Held s) ?_ ⟨rfl, id⟩ ⟨rfl, id⟩) F F' u
    exact tame_mono (calm_deal_keep C' ld s m y side hy) (fun _ h => h) fun o h a e =>
      ⟨(h a e).2, fun hs m hm => hs m (by rw [← (h a e).1]; exact hm)⟩
  obtain ⟨C, rfl, hC⟩ := hy
  unfold refused; split
  · exact stop s h
  rename_i live
  beta_reduce
  by_cases hc : ∀ ms ∈ s.star, ∀ a, Honest a → ms a ≠ m
  swap
  · have : act C' ld 8 s (.deal m (.seed C)) = failure := by
      simp only [act, must]
      rw [if_neg fun u => hc fun ms hm a ha hma => (u.2 ms hm a ha hma hC).2 |> fun h => by cases h]; rfl
    rw [this]; exact stop _ ⟨h.1, h.2⟩
  cases e : s.made m with
  | none => rw [act_unmade C' ld s e C]; exact stop _ ⟨h.1, h.2⟩
  | some a =>
    have lt : m < G.W.qRun := h.1 m (by simp [e])
    let hd : Hd C' := (⟨m, lt⟩, ⟨C, hC⟩)
    have e0 : locSeed (T := T) C' (.inr (.deal m (.seed C))) = ⟨.inr (.name hd), id⟩ := dif_pos ⟨lt, hC⟩
    have key : ∀ p : Hd C' × Key, ((p.1.1.val, p.1.2.1) = (m, C)) ↔ p.1 = hd := fun p => by
      constructor
      · intro e; simp only [Prod.mk.injEq] at e; exact Prod.ext (Fin.ext e.1) (Subtype.ext e.2)
      · intro e; rw [e]
    have mem : (∀ z ∈ s.shown, (z.1, z.2.1) ≠ (m, C)) ↔ hd ∉ t.map (·.1) := by
      rw [h.2]
      constructor
      · intro h' hm; obtain ⟨p, hp, e⟩ := List.mem_map.1 hm; exact h' _ (List.mem_map_of_mem hp) ((key p).2 e)
      · intro h' z hz e; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz; exact h' (List.mem_map.2 ⟨p, hp, (key p).1 e⟩)
    have e1 : M.pull (locSeed C') g (.inr (.deal m (.seed C))) = g (.inr (.name hd)) := by unfold M.pull; rw [e0]; rfl
    have e2 : ∀ t, M.late Stem.places (hpos C') (locSeed C') g (.inr (.deal m (.seed C))) t =
        M.lateAt Stem.places (hpos C') g t ⟨.inr (.name hd), id⟩ := fun t => by
      unfold M.late; rw [e0]
    by_cases hm : ∀ z ∈ s.shown, (z.1, z.2.1) ≠ (m, C)
    · rw [act_new C' ld s hC hc e hm]
      have k1 := e2 t; simp only [M.lateAt, if_neg (mem.1 hm)] at k1
      have k2 := e2 (t ++ [(hd, g (.inr (.name hd)))]); simp only [M.lateAt, if_pos (show hd ∈ (t ++ [(hd, g (.inr (.name hd)))]).map (·.1) by simp)] at k2
      show avg (PMF.pure ((some (M.late Stem.places (hpos C') (locSeed C') g (.inr (.deal m (.seed C)))
          (M.late Stem.places (hpos C') (locSeed C') g (.inr (.deal m (.seed C))) t).2).1,
          { s with past := m :: s.past, shown := s.shown ++ [(m, C, (M.late Stem.places (hpos C') (locSeed C') g (.inr (.deal m (.seed C))) t).1)] }),
          (M.late Stem.places (hpos C') (locSeed C') g (.inr (.deal m (.seed C)))
            (M.late Stem.places (hpos C') (locSeed C') g (.inr (.deal m (.seed C))) t).2).2)) F ≤
        avg (PMF.pure (some (M.pull (locSeed C') g (.inr (.deal m (.seed C)))),
          { s with past := m :: s.past, shown := s.shown ++ [(m, C, M.pull (locSeed C') g (.inr (.deal m (.seed C))))] })) F'
      rw [avg_pure, avg_pure]; simp only [k1]; simp only [k2, e1]
      exact u _ _ _ ⟨h.1, by simp [h.2, hd]⟩
    · rw [act_old C' ld s hC hc e hm]
      have k1 := e2 t; simp only [M.lateAt, if_pos (not_not.1 (mt mem.2 hm))] at k1
      show avg (PMF.pure ((some (M.late Stem.places (hpos C') (locSeed C') g (.inr (.deal m (.seed C))) t).1, { s with past := m :: s.past }),
          (M.late Stem.places (hpos C') (locSeed C') g (.inr (.deal m (.seed C))) t).2)) F ≤
        avg (PMF.pure (some (M.pull (locSeed C') g (.inr (.deal m (.seed C)))), { s with past := m :: s.past })) F'
      rw [avg_pure, avg_pure]; simp only [k1, e1]
      exact u _ _ _ h
theorem late_seed (x : Op T) (h : Listed C' s t) (F : (x.Reply × Box' T) × _ → ℝ≥0∞) (F' : x.Reply × Box' T → ℝ≥0∞)
    (u : ∀ r s' t', Listed C' s' t' → F ((r, s'), t') ≤ F' (r, s')) :
    avg (walk (M.late Stem.places (hpos C') (locSeed C') g) (midSeed C' ld x s) t) F ≤
      avg (fixed (M.pull (locSeed C') g) (answer C' ld 8 x s)) F' := by
  by_cases hx : x.isOra
  · obtain ⟨z, rfl⟩ : ∃ z, x = .pub z := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    show avg (walk _ ((·, s) <$> ask ld 7 s z) t) F ≤ avg (fixed _ ((·, s) <$> ask ld 8 s z)) F'
    rw [walk_map, late_read C' ld g h, fixed_map, avg_map, avg_map, avg_map]
    exact avg_le_avg fun y _ => u _ _ _ h
  · unfold midSeed; rw [if_neg hx]
    by_cases d : ∃ m y, x = .deal m y
    · obtain ⟨m, y, rfl⟩ := d; exact late_deal C' ld g h m y F F' u
    · have t := late_act C' ld g x hx d h
      cases x <;> first | exact t F F' u | exact absurd rfl hx
end Rime.Estimates.Repair.Still.Keygen.Shown
