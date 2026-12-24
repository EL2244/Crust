import Common.KeyOnly.Statement.OneMore
import Common.KeyOnly.Proof.Top
import Common.Tools.Verify
/-! # The strong form: proof -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
variable {F : Signer} {C : Caps} {N : Notes F} {n : ℕ} {α β σ : Type} {g : Bytes → Out}

theorem fixed_mapM {f : α → P β} {f' : α → β} (h : ∀ a, fixed (V := fun _ => Out) g (f a) = .pure (f' a)) (l : List α) :
    fixed (V := fun _ => Out) g (l.mapM f) = .pure (l.map f') := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, fixed_bind, h, ih, PMF.pure_bind, fixed_pure, List.map_cons]
def marks (g : Bytes → Out) (n : ℕ) (a : PK × Bytes × List Sig) : List (Sig × High) := (a.2.2.take n).map fun s => (s, wOf g a.1 s)
theorem fixed_marked (a) : fixed (V := fun _ => Out) g (marked n call a) = .pure (marks g n a) :=
  fixed_mapM (fun s => by rw [fixed_bind, fixed_recompute (fixed_call g), PMF.pure_bind, fixed_pure]) _
theorem fixed_leaves {Q : Type} {R : Q → Type} (h : (x : Q) → σ → P (R x × σ)) {E : α → Prop} {p : Prog Q R α} (l : Leaves E p) (s) :
    ∀ r ∈ (fixed (V := fun _ => Out) g (p.serve h s)).support, E r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ l
  | draw p k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (l b) s r hr
  | ask x k ih =>
    intro r hr; rw [Prog.serve, ← bind_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr; exact ih b.1 (l b.1) b.2 r hr
/-- The host of the game, under a program that has an empty family of private oracles. -/
def under (k : Key) : (x : (Bytes ⊕ F.Call) ⊕ Empty) → F.State × List Bytes → P (Two (Calls F) Nothing x × F.State × List Bytes)
  | .inl x, s => hostAll F C k x s
theorem serve_aside (k : Key) (ν T) (p : Prog ((Bytes ⊕ F.Call) ⊕ Empty) (Two (Calls F) Nothing) α) (s) :
    (Prod.fst <$> p.serve (keeps ν) T).serve (hostAll F C k) s = p.serve (under (C := C) k) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    rcases x with x | e
    · exact congrArg (Prog.bind (hostAll F C k x s)) (funext fun r => ih r.1 r.2)
    · exact e.elim
theorem listen (pub : N.Public) (k : Key) (p : Prog (Bytes ⊕ F.Call) (Calls F) α) (s : F.State × List Bytes) :
    fixed (V := fun _ => Out) g ((p.serve (picking N n).host (N.log s.1)).serve (under (C := C) k) s) =
      (fixed (V := fun _ => Out) g (p.serve (hostAll F C k) s)).map fun r => ((r.1, N.log r.2.1), r.2) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (fun r : α × F.State × List Bytes => ((r.1, N.log r.2.1), r.2)) (a, s)).symm
  | draw p f ih => exact (congrArg p.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x f ih =>
    rcases x with x | c
    · exact ih (g x) s
    · refine (fixed_bind g (hostAll F C k (.inr c) s) _).trans (Eq.trans ?_
        (congrArg _ (fixed_bind g (hostAll F C k (.inr c) s) _).symm))
      rw [PMF.map_bind]
      refine bind_congr_support _ fun r hr => ?_
      rw [hostAll, fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      have := ih r'.1.1 (r'.1.2, r'.2)
      rwa [fixed_leaves _ (pub.2 k c s.1) _ r' hr'] at this
theorem serve_hash (k : Key) (p : P α) (s) : (p.via fun x => call (R := Two (Calls F) Nothing) (.inl (.inl x))).serve
    (under (C := C) k) s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)
theorem via_mapM {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (f : α → Prog Q R β) (l : List α) :
    (l.mapM f).via h = l.mapM fun a => (f a).via h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, ih, via_pure]
theorem via_marked {Q' : Type} {R' : Q' → Type} (h : Bytes → Prog Q' R' Out) (a) :
    (marked n (M := P) call a).via h = marked n h a := by
  simp only [marked, via_mapM, via_bind, via_recompute', via_call, via_pure]
def choice (g : Bytes → Out) (n : ℕ) (a : PK × Bytes × List Sig) (l : List (Bytes × High)) : Bytes × Sig :=
  (a.2.1, (((marks g n a).find? fun e => (a.2.1, e.2) ∉ l).map (·.1)).getD ⟨[], 0, fun _ => false⟩)
theorem fixed_pick (pub : N.Public) (k : Key) (A : ManyForger F) :
    fixed (V := fun _ => Out) g (((picking N n).run (fun _ => A) ()).serve (hostAll F C k) (F.start, [])) =
      (fixed (V := fun _ => Out) g (A.serve (hostAll F C k) (F.start, []))).map fun r => (choice g n r.1 (N.log r.2.1), r.2) := by
  refine (congrArg _ (serve_aside k _ _ _ _)).trans ?_
  have := listen (g := g) (C := C) (n := n) pub k A (F.start, [])
  rw [pub.1] at this
  refine (congrArg _ (Law.serve_bind (A.serve (picking N n).host []) _ _)).trans ((fixed_bind ..).trans ?_)
  refine (congrArg (PMF.bind · _) this).trans ((PMF.bind_map ..).trans ?_)
  refine congrArg _ (funext fun r => ?_)
  refine (congrArg _ (Law.serve_bind _ _ _)).trans ((fixed_bind ..).trans ?_)
  rw [← via_marked]
  refine (congrArg (fun p => PMF.bind (fixed g p) _) (serve_hash k (marked n call r.1) r.2)).trans ?_
  rw [fixed_map, fixed_marked, PMF.pure_map, PMF.pure_bind]; rfl
def apart (g : Bytes → Out) (n : ℕ) (a : PK × Bytes × List Sig) : Vec 5 Fq :=
  ((marks g n a ×ˢ marks g n a).find? fun e => e.1.2 = e.2.2 ∧ e.1.1.z ≠ e.2.1.z).elim 0 fun e => e.1.1.z - e.2.1.z
def Solves (A : Mat) (x : Vec 5 Fq) : Prop :=
  (x, -A.app x) ≠ 0 ∧ A.app x + -A.app x = 0 ∧ size (centred x) ≤ 1048182 ∧ size (centred (-A.app x)) ≤ 1047554
theorem same_ct {pk : PK} {m : Bytes} {s s' : Sig} (h : acc g pk m s) (h' : acc g pk m s') (e : wOf g pk s = wOf g pk s') :
    s.ct = s'.ct := h.1.2.trans ((congrArg (fun w => take 48 (g (muOf g pk m ++ w1Encode w))) e).trans h'.1.2.symm)
theorem either {pk : PK} {m : Bytes} {l : List Sig} {L : List (Bytes × High)} (ok : ∀ s ∈ l, acc g pk m s) (nd : l.Nodup)
    (len : l.length ≤ n) (more : (L.filter (·.1 = m)).length < l.length) :
    (acc g pk m (choice g n (pk, m, l) L).2 ∧ (m, wOf g pk (choice g n (pk, m, l) L).2) ∉ L) ∨ Solves pk.A (apart g n (pk, m, l)) := by
  have all : marks g n (pk, m, l) = l.map fun s => (s, wOf g pk s) := by rw [marks, List.take_of_length_le len]
  unfold choice apart
  rw [all]
  cases h : (l.map fun s => (s, wOf g pk s)).find? fun e => (m, e.2) ∉ L with
  | some e =>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
    exact .inl ⟨ok s hs, by simpa using List.find?_some h⟩
  | none =>
    right
    have old (s) (hs : s ∈ l) : (m, wOf g pk s) ∈ L := by
      simpa using List.find?_eq_none.1 h _ (List.mem_map_of_mem hs)
    cases h' : ((l.map fun s => (s, wOf g pk s)) ×ˢ (l.map fun s => (s, wOf g pk s))).find?
        fun e => e.1.2 = e.2.2 ∧ e.1.1.z ≠ e.2.1.z with
    | some e =>
      obtain ⟨e, e'⟩ := e
      obtain ⟨h1, h2⟩ := List.mem_product.1 (List.mem_of_find?_eq_some h')
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h1
      obtain ⟨s', hs', rfl⟩ := List.mem_map.1 h2
      have found := List.find?_some h'
      obtain ⟨w, z⟩ := of_decide_eq_true found
      exact two_signatures (o := g s.ct) (w.trans (by rw [same_ct (ok s hs) (ok s' hs') w]; rfl)) (ok s hs).1.1 (ok s' hs').1.1 z
    | none =>
      refine absurd more (not_lt.2 ?_)
      rw [← List.length_map (fun s => (m, wOf g pk s))]
      refine (List.subperm_of_subset (nd.map_on fun s hs s' hs' e => ?_) fun x hx => ?_).length_le
      · have w : wOf g pk s = wOf g pk s' := (Prod.mk.inj e).2
        have c := same_ct (ok s hs) (ok s' hs') w
        have z : s.z = s'.z := by
          by_contra z
          exact List.find?_eq_none.1 h' ((s, _), (s', _)) (List.mem_product.2 ⟨List.mem_map_of_mem hs, List.mem_map_of_mem hs'⟩)
            (decide_eq_true ⟨w, z⟩)
        obtain ⟨ct, z, h⟩ := s
        obtain ⟨ct', z', h'⟩ := s'
        obtain rfl : ct = ct' := c
        obtain rfl : _ = z' := z
        exact congrArg _ (funext fun i => useHint_inj (congrFun w i))
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
        exact List.mem_filter.2 ⟨old s hs, by simp⟩
def solving (C : Caps) (n : ℕ) (χ : PMF Pair) (A : ManyForger F) : P Prop := do
  let a ← sample (unif (Rho × Mat)); let (x, u) ← twin C n χ A a
  pure ((x, u) ≠ 0 ∧ a.2.app x + u = 0 ∧ size (centred x) ≤ 1048182 ∧ size (centred u) ≤ 1047554)
theorem fixed_more {χ : PMF Pair} {κ : ℝ≥0∞} (pub : N.Public) (ratio : RatioLe κ F.key (ideal χ)) (A : ManyForger F) :
    fixed (V := fun _ => Out) g (oneMore C N n A) True ≤ fixed (V := fun _ => Out) g
      (strictAll F C (fun st m w => (m, w) ∈ N.log st) ((picking N n).run (fun _ => A) ())) True +
      κ * fixed (V := fun _ => Out) g (solving C n χ A) True := by
  have e : fixed (V := fun _ => Out) g (solving C n χ A) True = mean (ideal χ) fun k =>
      mean (fixed (V := fun _ => Out) g (A.serve (hostAll F C k) (F.start, []))) fun r => ind (Solves k.1.2 (apart g n r.1)) := by
    simp only [solving, twin, fixed_bind, fixed_sample, fixed_marked, PMF.pure_bind, fixed_pure, PMF.bind_bind, bind_true, pure_true]
    show _ = mean (PMF.bind _ fun a => PMF.bind _ fun s => PMF.pure (a, s)) _
    simp only [mean_bind, mean_pure]; rfl
  refine le_trans ?_ (add_le_add_right (e ▸ ratio.mean_le _) _)
  simp only [oneMore, strictAll, fixed_bind, fixed_sample, bind_true, fixed_pick pub, KeyOnly.mean_map',
    fixed_mapM (fixed_accepts (fixed_call g) _ _), fixed_accepts (fixed_call g), fixed_recompute (fixed_call g), PMF.pure_bind,
    fixed_pure, pure_true, ← mean_add]
  refine mean_mono _ fun k _ => mean_mono _ fun r _ => le_trans (ind_mono fun ⟨h1, h2, h3, h4, h5, h6⟩ => ?_) (ind_or_le ..)
  obtain ⟨⟨pk, m, l⟩, st, _⟩ := r
  obtain rfl : pk = _ := h1
  exact (either (fun s hs => h2 _ (List.mem_map_of_mem hs)) h3 h4 h6).imp_left fun h => ⟨h.1, h5, h.2⟩
theorem calls_marked {c : (Bytes ⊕ F.Call) ⊕ Empty → Bool} {j : ℕ}
    (h : ∀ x, (call (R := Two (Calls F) Nothing) (.inl (.inl x))).Calls c j) (a l) : ((picking N n).last a l).Calls c (3 * j * n) := by
  refine Prog.Calls.bind (b := 0) ?_ fun _ => trivial
  have (l : List Sig) : (l.mapM fun s => do pure (s, (← recompute (fun x => call (R := Two (Calls F) Nothing) (.inl (.inl x)))
      a.1 a.2.1 s).2.1)).Calls c (3 * j * l.length) := by
    induction l with
    | nil => trivial
    | cons s l ih =>
      rw [List.mapM_cons]
      exact ((Prog.Calls.recompute h ..).bind fun _ => Prog.Calls.pure _ 0).bind_le (fun _ => ih.bind fun _ => Prog.Calls.pure _ 0)
        (le_of_eq (by rw [List.length_cons]; ring))
  exact (this _).mono (Nat.mul_le_mul_left _ (List.length_take_le ..))
theorem lift_two {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p p' p'' : Prog Z V Prop) (c : ℝ≥0∞)
    (h : ∀ g, fixed g p True ≤ fixed g p' True + c * fixed g p'' True) :
    lazy ν p (fun _ => none) True ≤ lazy ν p' (fun _ => none) True + c * lazy ν p'' (fun _ => none) True := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have e (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  simp only [← Whole.avg_true, lazy_eq_integral, e] at h ⊢
  refine (MeasureTheory.lintegral_mono h).trans (le_of_eq ?_)
  rw [MeasureTheory.lintegral_add_left (measurable_fixed p' _), MeasureTheory.lintegral_const_mul _ (measurable_fixed p'' _)]
theorem oneMore_le : OneMore := by
  intro F C N n χ κ A pub hκ ratio B
  refine ⟨?_, fun m sends => ?_⟩
  · have := lift_two (fun _ : Bytes => unif Out) _ _ _ _ fun g => fixed_more (g := g) (C := C) (n := n) pub ratio A
    simp only [← Ladder.law_eq_lazy] at this
    have := toReal_le_add (law_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (law_top _)) this
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ] at this
    exact this.trans (le_of_eq (congrArg _ (congrArg _ (Ladder.rom_pr _).symm)))
  · have profile : (picking N n).Profile Sum.isLeft Sum.isLeft id := by
      rintro (x | x) s h
      · exact ⟨.ask (.inl (.inl x)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
      · cases h
    have pass := Hop.Pass.passes _ _ _ _ _ _ _ _ _ _ _ _ profile
    refine ⟨pass.2.1 _ m ((Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ _ m sends).2.1 (fun _ m => m) _ ⟨fun _ => le_rfl, ?_, fun a s m => ?_⟩),
      fun v => pass.1 ⟨[]⟩ _ v _ ((Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ _ m sends).2.1 (fun _ _ => 3 * n) _
        ⟨fun _ => le_rfl, ?_, fun a s m => ?_⟩)⟩
    · rintro (x | x) s m h
      · exact absurd rfl h
      · exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun _ => le_rfl⟩
    · exact ((calls_marked (j := 0) (fun _ => Prog.Calls.call_zero rfl 0) a s).mono (by omega)).law
    · rintro (x | x) s m h
      · exact absurd rfl h
      · exact ⟨Nat.zero_le _, fun _ => le_rfl⟩
    · exact (calls_marked (j := 1) (fun _ => Prog.Calls.call_one _) a s).law
end Common.KeyOnly
