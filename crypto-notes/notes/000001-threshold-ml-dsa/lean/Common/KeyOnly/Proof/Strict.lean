import Common.KeyOnly.Proof.Spare
/-! # The steps for released signatures under a fixed function -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
variable {α τ : Type} {F : Signer} (C : Caps) (X : Sparing F) (χ : PMF Pair) (excused : F.State → Bytes → High → Prop)
  (A : Forger F) (g : Bytes → Out)

def wOf (f : Bytes → Out) (pk : PK) (s : Sig) : High := fun i => useHint (s.h i)
  ((pk.A.app s.z - scale (sampleInBall (f s.ct)) fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i)
theorem fixed_recompute {g} {h : Bytes → P Out} {f : Bytes → Out} (e : ∀ x, fixed (V := fun _ => Out) g (h x) = .pure (f x))
    (pk msg s) : fixed (V := fun _ => Out) g (recompute h pk msg s) = .pure (muOf f pk msg, wOf f pk s, sampleInBall (f s.ct)) := by
  simp only [recompute, fixed_bind, fixed_digest e, e, PMF.pure_bind, fixed_pure]; rfl
theorem law_reads {S : Type} {new} {h : Bytes → Prog (Below S) (Below.Ans S) Out} {f : Table → Bytes → Out}
    (e : ∀ x s, lawWith (redraw C g new) (h x) s = .pure (f s.2 x, s)) (pk msg x s) :
    lawWith (redraw C g new) (recompute h pk msg x) s = .pure ((muOf (f s.2) pk msg, wOf (f s.2) pk x, sampleInBall (f s.2 x.ct)), s) ∧
    lawWith (redraw C g new) (accepts h 55 pk msg x) s = .pure (acc (f s.2) pk msg x, s) := by
  simp only [accepts, verify, recompute, digest, Ladder.lawWith_bind, e, PMF.pure_bind, Ladder.lawWith_pure, acc, muOf]
  exact ⟨rfl, trivial⟩

/-! ## The signer's side -/
def strictWritten : P Prop := do
  let k ← sample F.key
  let ((msg, s), st, _, T) ← A.serve (writing F C k) (F.start, [], fun _ => none)
  let (_, w, _) ← recompute (read T) k.pub.pk msg s
  pure ((← accepts (read T) 55 k.pub.pk msg s) ∧ F.valid st ∧ ¬ excused st msg w)
def lastStrict (a : Bytes × Sig) (s : Key × F.State × List Bytes) : Prog (Below F.Side) (Below.Ans F.Side) Bool := do
  let r ← recompute look s.1.pub.pk a.1 a.2
  (fun b => decide (b ∧ F.valid s.2.1 ∧ ¬ excused s.2.1 a.1 r.2.1)) <$> accepts look 55 s.1.pub.pk a.1 a.2
def toRedrawStrict : Layer Unit (Two (fun _ : Bytes => Out) F.Reply) (Bytes × Sig) Unit
    (Redraw.Call.Reply (X := Bytes) (S := List High × F.Side) Out) Bool := { toRedraw F C with last := lastStrict excused }
/-- The chance that a layer with no private oracle wins under the function `g`. -/
def chanceAt {S σ : Type} (new : Bool) (first : Prog (Below S) (Below.Ans S) (Unit × σ))
    (host : (x : Bytes ⊕ F.Call) → σ → Prog (Below S) (Below.Ans S) (Two (fun _ => Out) F.Reply x × σ))
    (last : Bytes × Sig → σ → Prog (Below S) (Below.Ans S) Bool) : ℝ≥0∞ :=
  mean (lawWith (redraw C g new) (first >>= fun y => A.serve host y.2 >>= fun r => last r.1 r.2) (0, fun _ => none))
    fun r => ind (r.1 = true)
theorem run_false (k : Key) : lawWith (redraw C g false) (A.serve (relaying F C) (k, F.start, [])) (0, fun _ => none) =
    (fixed (V := fun _ => Out) g (A.serve (host F C k) (F.start, []))).map fun r => ((r.1, k, r.2), r.2.2.length, fun _ => none) := by
  refine serve_eq (g := g) (redraw C g false) (relaying F C) (host F C k) (fun s => (k, s))
    (fun s => (s.2.length, fun _ => none)) ?_ A (F.start, [])
  rintro (x | c) s
  · rw [host, relaying, Ladder.lawWith_map, law_look, fixed_map, fixed_call, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
  · rw [host, relaying, Ladder.lawWith_map, fixed_map, PMF.map_comp]
    exact (congrArg _ (serve_eq _ _ _ id _ (relay_false k.pub.pk) _ s.2)).trans (PMF.map_comp ..)
theorem run_true (k : Key) : lawWith (redraw C g true) (A.serve (relaying F C) (k, F.start, [])) (0, fun _ => none) =
    (fixed (V := fun _ => Out) g (A.serve (writing F C k) (F.start, [], fun _ => none))).map
      fun r => ((r.1, k, r.2.1, r.2.2.1), r.2.2.1.length, r.2.2.2) := by
  refine serve_eq (g := g) (redraw C g true) (relaying F C) (writing F C k)
    (fun s => (k, s.1, s.2.1)) (fun s => (s.2.1.length, s.2.2)) ?_ A (F.start, [], fun _ => none)
  rintro (x | c) s
  · rw [writing, relaying, Ladder.lawWith_map, law_look, fixed_map, fixed_read, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  · rw [writing, relaying, Ladder.lawWith_map, fixed_map, PMF.map_comp]
    exact (congrArg _ (serve_eq _ _ _ Prod.fst _ (relay_true k.pub.pk) _ s.2)).trans (PMF.map_comp ..)
theorem strict_false : chanceAt C A g false ((toRedraw F C).first ()) (toRedraw F C).host
    (lastStrict excused) = fixed (V := fun _ => Out) g (strict F C excused A) True := by
  simp only [chanceAt, strict, toRedraw, lastStrict, Ladder.lawWith_bind, Ladder.lawWith_map, Ladder.lawWith_sample,
    PMF.map_comp, PMF.bind_map, fixed_bind, fixed_sample, bind_true, mean_bind, fixed_accepts (fixed_call g),
    fixed_recompute (fixed_call g), (law_reads C g law_look ..).1, law_accepts, PMF.pure_map, PMF.pure_bind, fixed_pure,
    pure_true, comp_def, mean_pure, run_false, laid_empty]
  exact mean_congr _ fun _ _ => mean_congr _ fun _ _ => ind_congr decide_eq_true_iff
theorem strict_true : chanceAt C A g true ((toRedraw F C).first ()) (toRedraw F C).host
    (lastStrict excused) = fixed (V := fun _ => Out) g (strictWritten C excused A) True := by
  simp only [chanceAt, strictWritten, toRedraw, lastStrict, Ladder.lawWith_bind, Ladder.lawWith_map, Ladder.lawWith_sample,
    PMF.map_comp, PMF.bind_map, fixed_bind, fixed_sample, bind_true, mean_bind, fixed_accepts (fixed_read g _),
    fixed_recompute (fixed_read g _), (law_reads C g law_look ..).1, law_accepts, PMF.pure_map, PMF.pure_bind, fixed_pure,
    pure_true, comp_def, mean_pure, run_true, decide_eq_true_iff]

/-! ## The simulator's side -/
/-- A win at a point that the simulator did not write, beside the host `h`. -/
def unarmed (h : Public → (x : Bytes ⊕ F.Call) → X.Sim × List Bytes × Armed × Table →
    P (Two (fun _ => Out) F.Reply x × X.Sim × List Bytes × Armed × Table)) : P Prop := do
  let k ← sample (ideal χ)
  let r ← A.serve (h k.pub) (X.start, [], [], fun _ => none)
  let y ← recompute (read r.2.2.2.2) k.pub.pk r.1.1 r.1.2
  pure ((← accepts (read r.2.2.2.2) 55 k.pub.pk r.1.1 r.1.2) ∧ (r.1.1, y.2.1) ∉ r.2.2.2.1)
theorem fixed_unarmed (h) : fixed (V := fun _ => Out) g (unarmed X χ A h) True = mean (ideal χ) fun k =>
    mean (fixed (V := fun _ => Out) g (A.serve (h k.pub) (X.start, [], [], fun _ => none))) fun r =>
      ind (acc (laid g r.2.2.2.2) k.pub.pk r.1.1 r.1.2 ∧ (r.1.1, wOf (laid g r.2.2.2.2) k.pub.pk r.1.2) ∉ r.2.2.2.1) := by
  simp only [unarmed, fixed_bind, fixed_sample, bind_true, fixed_accepts (fixed_read g _), fixed_recompute (fixed_read g _),
    PMF.pure_bind, fixed_pure, pure_true]
def resending : (x : Bytes ⊕ F.Call) → Public × X.Sim × List Bytes × Armed × Table →
    Prog (Below X.Side) (Below.Ans X.Side) (Two (fun _ => Out) F.Reply x × Public × X.Sim × List Bytes × Armed × Table)
  | .inl x, s => (·, s) <$> lookOver s.2.2.2.2 x
  | .inr c, s => (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> (X.step s.1 c s.2.1).serve (resend C X s.1.pk) s.2.2
def toRedrawSpare : Layer Unit (Two (fun _ : Bytes => Out) F.Reply) (Bytes × Sig) Unit
    (Redraw.Call.Reply (X := Bytes) (S := List High × X.Side) Out) Bool where
  σ := Public × X.Sim × List Bytes × Armed × Table
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := (fun k => ((), k.pub, X.start, [], [], fun _ => none)) <$> sample (ideal χ)
  host := resending C X
  last a s := do
    let r ← recompute (lookOver s.2.2.2.2) s.1.pk a.1 a.2
    (fun b => decide (b ∧ (a.1, r.2.1) ∉ s.2.2.2.1)) <$> accepts (lookOver s.2.2.2.2) 55 s.1.pk a.1 a.2
theorem spare_at (new : Bool) : chanceAt C A g new ((toRedrawSpare C X χ).first ()) (toRedrawSpare C X χ).host
    (toRedrawSpare C X χ).last = mean (ideal χ) fun k =>
      mean (lawWith (redraw C g new) (A.serve (resending C X) (k.pub, X.start, [], [], fun _ => none)) (0, fun _ => none)) fun r =>
        ind (acc (laid g (merge r.1.2.2.2.2.2 r.2.2)) r.1.2.1.pk r.1.1.1 r.1.1.2 ∧
          (r.1.1.1, wOf (laid g (merge r.1.2.2.2.2.2 r.2.2)) r.1.2.1.pk r.1.1.2) ∉ r.1.2.2.2.2.1) := by
  have e (U : Table) := law_reads (S := X.Side) (new := new) C g (f := fun T => laid g (merge U T)) (law_lookOver U)
  simp only [chanceAt, toRedrawSpare, Ladder.lawWith_bind, Ladder.lawWith_map, Ladder.lawWith_sample,
    PMF.map_comp, PMF.bind_map, mean_bind, (e ..).1, (e ..).2, PMF.pure_map, PMF.pure_bind, comp_def, mean_pure,
    decide_eq_true_iff]
theorem spare_false : chanceAt C A g false ((toRedrawSpare C X χ).first ()) (toRedrawSpare C X χ).host
    (toRedrawSpare C X χ).last = fixed (V := fun _ => Out) g (unarmed X χ A (sparseHostG C X)) True := by
  rw [spare_at, fixed_unarmed]
  refine mean_congr _ fun k _ => ?_
  refine (congrArg (mean · _) (serve_eq (g := g) (redraw C g false) (resending C X) (sparseHostG C X k.pub) (fun s => (k.pub, s))
    (fun s => (s.2.1.length, fun _ => none)) ?_ A (X.start, [], [], fun _ => none))).trans ((mean_map' ..).trans ?_)
  · rintro (x | c) s
    · rw [sparseHostG, resending, Ladder.lawWith_map, law_lookOver, fixed_map, fixed_read, PMF.pure_map, PMF.pure_map,
        PMF.pure_map, merge_empty]
    · rw [sparseHostG, resending, Ladder.lawWith_map, fixed_map, PMF.map_comp]
      exact (congrArg _ (serve_eq _ _ _ id _ (resend_false X k.pub.pk) _ s.2)).trans (PMF.map_comp ..)
  · simp only [merge_empty]
theorem spare_true : chanceAt C A g true ((toRedrawSpare C X χ).first ()) (toRedrawSpare C X χ).host
    (toRedrawSpare C X χ).last = fixed (V := fun _ => Out) g (unarmed X χ A (netHost C X)) True := by
  rw [spare_at, fixed_unarmed]
  refine mean_congr _ fun k _ => ?_
  have := serve_onto (g := g) (redraw C g true) (resending C X) (netHost C X k.pub)
    (fun s t => (s.2.1, s.2.2.1, s.2.2.2.1, merge s.2.2.2.2 t.2)) (fun s t => s.1 = k.pub ∧ t.1 = s.2.2.1.length ∧ Long t.2)
    ?_ A (k.pub, X.start, [], [], fun _ => none) (0, fun _ => none) ⟨rfl, rfl, fun _ h => absurd rfl h⟩
  · obtain ⟨e, keep⟩ := this
    rw [merge_empty] at e
    rw [← e, mean_map']
    exact mean_congr _ fun r hr => by rw [(keep r hr).1]
  · rintro (x | c) s t ⟨h1, h2⟩
    · rw [netHost, resending, Ladder.lawWith_map, law_lookOver, fixed_map, fixed_read, PMF.pure_map, PMF.pure_map, PMF.pure_map]
      exact ⟨rfl, fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ ⟨h1, h2⟩⟩
    · obtain ⟨e, keep⟩ := serve_onto (g := g) (redraw C g true) (resend C X k.pub.pk) (netting C X k.pub.pk)
        (fun s t => (s.1, s.2.1, merge s.2.2 t.2)) (fun s t => t.1 = s.1.length ∧ Long t.2) (resend_true X k.pub.pk)
        (X.step k.pub c s.2.1) s.2.2 t h2
      rw [netHost, resending, Ladder.lawWith_map, fixed_map, h1, ← e, PMF.map_comp, PMF.map_comp]
      refine ⟨rfl, fun r hr => ?_⟩
      obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨rfl, keep r' hr'⟩

/-! ## From the signer to the simulator -/
def aroundStrict (pk : PK) : Prog F.Call (Shown F) (Prop × Bytes × High) :=
  (fun r => (acc (laid g r.2.2) pk r.1.1 r.1.2, r.1.1, wOf (laid g r.2.2) pk r.1.2)) <$>
    A.serve (inner g F pk) ([], fun _ => none)
variable {C X χ excused} {good : Key → Prop} {Φ : ℝ → ℝ} {κ c d : ℝ}
theorem fixed_swapStrict (close : CloseStrict C X excused good Φ) (ratio : RatioLe (.ofReal κ) F.key (ideal χ)) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (line : ∀ x, 0 ≤ x → Φ x ≤ c * x + d) : fixed (V := fun _ => Out) g (strictWritten C excused A) True ≤
    .ofReal c * .ofReal κ * fixed (V := fun _ => Out) g (unarmed X χ A (netHost C X)) True +
      (.ofReal d + F.key.toOuterMeasure {k | ¬ good k}) := by
  rw [fixed_unarmed, ← add_assoc, ← mean_ind]
  simp only [strictWritten, fixed_bind, fixed_sample, bind_true, fixed_writing, mean_map', fixed_accepts (fixed_read g _),
    fixed_recompute (fixed_read g _), PMF.pure_bind, fixed_pure, pure_true, fixed_netHost]
  refine (mean_le_add_bad _ (B := fun k => ¬ good k) (g' := fun k => .ofReal c *
      mean (lawWith (spared C X (fun ct => g (List.ofFn ct)) k.pub) (A.serve (inner g F k.pub.pk) ([], fun _ => none)) (X.start, 0, []))
        (fun b => ind (acc (laid g b.1.2.2) k.pub.pk b.1.1.1 b.1.1.2 ∧
          (b.1.1.1, wOf (laid g b.1.2.2) k.pub.pk b.1.1.2) ∉ b.2.2.2)) + .ofReal d)
    (fun _ => mean_ind_le_one ..) fun k _ hk => ?_).trans ?_
  · have h := (close (fun ct => g (List.ofFn ct)) k (aroundStrict A g k.pub.pk) (not_not.1 hk)).trans
      (line _ ENNReal.toReal_nonneg)
    rw [← mean_ind (E := fun r : (Prop × Bytes × High) × F.State × ℕ => r.1.1 ∧ F.valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2),
      ← mean_ind (E := fun r : (Prop × Bytes × High) × X.Sim × ℕ × Armed => r.1.1 ∧ r.1.2 ∉ r.2.2.2), aroundStrict,
      lawWith_map, lawWith_map, mean_map', mean_map'] at h
    refine (ENNReal.ofReal_toReal (mean_ind_ne_top _ _)).ge.trans ((ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_add (by positivity) hd, ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
  rw [mean_add_const, mean_mul, mul_assoc]
  gcongr
  exact ratio.mean_le _

/-! ## Forward -/
variable {pk : PK} {g}
def Sharp (g : Bytes → Out) (pk : PK) (s : List Bytes × Armed × Table) : Prop := ∀ x, s.2.2 x ≠ none →
  x.length = 832 ∧ (¬ Loop g pk s.1 → ∃ e ∈ s.2.1, e.1 ∈ s.1 ∧ x = muOf g pk e.1 ++ w1Encode e.2)
theorem Sharp.tidy {s} (h : Sharp g pk s) : Tidy g pk (s.1, s.2.2) := fun x hx =>
  ⟨(h x hx).1, fun n => let ⟨e, _, he, q⟩ := (h x hx).2 n; ⟨e.1, he, q ▸ List.take_left' (length_muOf ..)⟩⟩
theorem Sharp.step {s} (h : Sharp g pk s) (msg : Bytes) (l : List High) (f : Opened) :
    Sharp g pk (msg :: s.1, s.2.1 ++ f.map (fun e => (msg, e.1)), mend s.2.2 (muOf (laid g s.2.2) pk msg) l f) := by
  intro x hx
  have down (n : ¬ Loop g pk (msg :: s.1)) : ¬ Loop g pk s.1 := fun ⟨m, hm, e⟩ => n ⟨m, List.mem_cons_of_mem _ hm, e⟩
  by_cases e : ∃ w ∈ l, x = muOf (laid g s.2.2) pk msg ++ w1Encode w
  · obtain ⟨w, hw, rfl⟩ := e
    refine ⟨by rw [List.length_append, length_muOf, length_w1Encode], fun n => ⟨(msg, w), ?_, List.mem_cons_self, ?_⟩⟩
    · obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 ((mend_on f s.2.2 hw).symm ▸ hx : f.lookup w ≠ none)
      obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 ho
      exact List.mem_append_right _ (List.mem_map.2 ⟨(w, o), by simp, rfl⟩)
    · rw [h.tidy.mu (down n)]
  · push Not at e
    have hx : s.2.2 x ≠ none := mend_off f s.2.2 e ▸ hx
    exact ⟨(h x hx).1, fun n => let ⟨e, h1, h2, h3⟩ := (h x hx).2 (down n)
      ⟨e, List.mem_append_left _ h1, List.mem_cons_of_mem _ h2, h3⟩⟩
theorem forwardStrict {a : Bytes × Sig} {s} (h : Sharp g pk s) (w : acc (laid g s.2.2) pk a.1 a.2)
    (new : (a.1, wOf (laid g s.2.2) pk a.2) ∉ s.2.1) : acc g pk a.1 a.2 ∨ Clash g pk (a.1 :: s.1) ∨ Self g pk := by
  have mem {m} (hm : m ∈ a.1 :: s.1) : tr g pk ++ m ∈ points pk (tr g pk) (a.1 :: s.1) :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem hm)
  by_cases n : Loop g pk s.1
  · obtain ⟨m, hm, e⟩ := n
    by_cases same : tr g pk ++ m = pk.encode
    · exact .inr (.inr (by rw [Self, ← same, List.take_left' (length_tr g pk)]))
    · exact .inr (.inl ⟨_, mem (List.mem_cons_of_mem _ hm), _, List.mem_cons_self, e, same⟩)
  obtain ⟨⟨hz, hc⟩, hw⟩ := w
  have len : a.2.ct.length ≠ 832 := by rw [hc, length_take (by norm_num)]; norm_num
  unfold wOf at new
  rw [h.tidy.off len] at new
  rw [h.tidy.mu n, h.tidy.off len] at hc
  generalize hy : (fun i => useHint _ _ : High) = y at hc new
  by_cases free : s.2.2 (muOf g pk a.1 ++ w1Encode y) = none
  · exact .inl ⟨⟨hz, by rw [hy, ← laid_none g free]; exact hc⟩, hw⟩
  · obtain ⟨e, h1, h2, h3⟩ := (h _ free).2 n
    obtain ⟨e1, e2⟩ := commitment_inj h3
    exact .inr (.inl ⟨_, mem List.mem_cons_self, _, mem (List.mem_cons_of_mem _ h2), e1,
      fun same => new (by rw [List.append_cancel_left same, e2]; exact h1)⟩)
end Common.KeyOnly
