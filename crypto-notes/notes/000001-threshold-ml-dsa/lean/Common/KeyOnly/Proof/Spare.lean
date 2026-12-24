import Common.KeyOnly.Statement.Released
import Common.KeyOnly.Proof.Player
/-! # The sparing simulator on true and on fresh values -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
variable {α β σ τ υ : Type} {F : Signer} (C : Caps) (X : Sparing F) {g : Bytes → Out}

/-! ## The simulator with a test on its attempts -/
def sparseG (pk : PK) : (y : Ask X.Side) → List Bytes × Armed × Table → P (y.Ans × List Bytes × Armed × Table)
  | .ball ct, s => (·, s) <$> call (List.ofFn ct)
  | .attempt msg p, s => if C.Allow s.1.length p then do
      let mu ← digest (read s.2.2) pk msg; let z ← sample p
      let o ← z.1.mapM fun w => (w, ·) <$> call (mu ++ w1Encode w)
      let f ← (X.fix z.2 o).via fun ct => call (List.ofFn ct)
      pure (some (patch o f, z.2), msg :: s.1, s.2.1 ++ f.map (fun e => (msg, e.1)), mend s.2.2 mu z.1 f)
    else pure (none, s)
def sparseHostG (k : Public) : (x : Bytes ⊕ F.Call) → X.Sim × List Bytes × Armed × Table →
    P (Two (fun _ => Out) F.Reply x × X.Sim × List Bytes × Armed × Table)
  | .inl x, s => (·, s) <$> read s.2.2.2 x
  | .inr c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (X.step k c s.1).serve (sparseG C X k.pk) s.2
def toNmaG (A : Forger F) (k : Public) : P (Bytes × Sig) :=
  Prod.fst <$> A.serve (sparseHostG C X k) (X.start, [], [], fun _ => none)

/-! ## On fresh values, with one table -/
def netting (pk : PK) : (y : Ask X.Side) → List Bytes × Armed × Table → P (y.Ans × List Bytes × Armed × Table)
  | .ball ct, s => (·, s) <$> call (List.ofFn ct)
  | .attempt msg p, s => if C.Allow s.1.length p then do
      let mu ← digest (read s.2.2) pk msg; let z ← sample p; let y ← sample (unif (Fin z.1.length → Out))
      let o := List.ofFn fun i => (z.1[i], y i)
      let f ← (X.fix z.2 o).via fun ct => call (List.ofFn ct)
      pure (some (patch o f, z.2), msg :: s.1, s.2.1 ++ f.map (fun e => (msg, e.1)), put s.2.2 mu (patch o f))
    else pure (none, s)
def netHost (k : Public) : (x : Bytes ⊕ F.Call) → X.Sim × List Bytes × Armed × Table →
    P (Two (fun _ => Out) F.Reply x × X.Sim × List Bytes × Armed × Table)
  | .inl x, s => (·, s) <$> read s.2.2.2 x
  | .inr c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (X.step k c s.1).serve (netting C X k.pk) s.2
theorem fixed_balls (p : Prog Seed (fun _ => Out) α) : fixed (V := fun _ => Out) g (p.via fun ct => call (List.ofFn ct)) =
    fixed (fun ct => g (List.ofFn ct)) p := fixed_via g _ _ (fun _ => rfl) p
theorem spare_count (ball : Seed → Out) (n : ℕ) (y : Ask X.Side) (s : ℕ × Writes × Armed) (hs : s.1 = n + s.2.1.length) :
    ∀ r ∈ (spare C X ball y s).support, r.2.1 = n + r.2.2.1.length := by
  intro r hr
  rcases y with ct | ⟨msg, p⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hs
  · rw [spare] at hr; split_ifs at hr
    · obtain ⟨z, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨f, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      simp only [List.length_append, List.length_singleton]; omega
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hs
theorem fixed_netting (pk : PK) (s₀) (p : Prog (Ask X.Side) Ask.Ans β) (n : ℕ) (l : Writes) (a : Armed)
    (hn : n = s₀.1.length + l.length) :
    fixed (V := fun _ => Out) g (p.serve (netting C X pk) ((recorded g pk l s₀).1, a, (recorded g pk l s₀).2)) =
      (lawWith (spare C X fun ct => g (List.ofFn ct)) p (n, l, a)).map
        fun r => (r.1, (recorded g pk r.2.2.1 s₀).1, r.2.2.2, (recorded g pk r.2.2.1 s₀).2) := by
  induction p generalizing n l a with
  | ret a => simp only [Prog.serve, fixed, lawWith, PMF.pure_map]
  | draw p k ih => simp only [Prog.serve, fixed, lawWith, PMF.map_bind, ih _ n l a hn]
  | ask y k ih =>
    rw [Prog.serve, ← bind_eq, fixed_bind, lawWith, PMF.map_bind]
    rcases y with ct | ⟨msg, p⟩
    · rw [netting, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind, ih _ n l a hn]
      exact Eq.symm (by rw [spare]; exact PMF.pure_bind ..)
    · rw [netting, spare, length_recorded, ← hn]
      split_ifs
      · simp only [fixed_bind, fixed_digest (fixed_read g _), fixed_sample, fixed_pure, PMF.pure_bind, PMF.bind_bind, fixed_balls]
        show _ = PMF.bind (PMF.bind p fun z => PMF.bind _ fun y => PMF.bind _ fun f => PMF.pure _) _
        simp only [PMF.bind_bind, PMF.pure_bind]
        refine congrArg _ (funext fun z => congrArg _ (funext fun y => congrArg _ (funext fun f => ?_)))
        rw [← ih _ (n + 1) _ _ (by rw [List.length_append, List.length_singleton]; omega), recorded_append]; rfl
      · rw [fixed_pure, PMF.pure_bind, ih _ n l a hn]
        exact Eq.symm (PMF.pure_bind ..)
theorem fixed_netHost (k : Public) (A : Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) α) :
    fixed (V := fun _ => Out) g (A.serve (netHost C X k) (X.start, [], [], fun _ => none)) =
      (lawWith (spared C X (fun ct => g (List.ofFn ct)) k) (A.serve (inner g F k.pk) ([], fun _ => none)) (X.start, 0, [])).map
        fun r => (r.1.1, r.2.1, r.1.2.1, r.2.2.2, r.1.2.2) := by
  refine fixed_serve g F k.pk _ (netHost C X k) (fun t s => (t.1, s.1, t.2.2, s.2)) (fun t s => t.2.1 = s.1.length)
    (fun x t s => ?_) (fun c t s hn => ⟨?_, fun r hr => ?_⟩) A (X.start, 0, []) ([], fun _ => none) rfl
  · rw [netHost, fixed_map, fixed_read, PMF.pure_map]
  · rw [netHost, fixed_map, spared, PMF.map_comp]
    exact (congrArg _ (fixed_netting C X k.pk s (X.step k c t.1) t.2.1 [] t.2.2 hn)).trans (PMF.map_comp ..)
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [length_recorded]
    exact lawWith_keeps _ (fun s' => s'.1 = s.1.length + s'.2.1.length) (spare_count C X _ _) _ _ hn r' hr'

/-! ## One player for both -/
def lookOver {S : Type} (U : Table) (x : Bytes) : Prog (Below S) (Below.Ans S) Out := (U x).elim (look x) pure
def resend (pk : PK) : (y : Ask X.Side) → List Bytes × Armed × Table →
    Prog (Below X.Side) (Below.Ans X.Side) (y.Ans × List Bytes × Armed × Table)
  | .ball ct, s => (·, s) <$> look (List.ofFn ct)
  | .attempt msg p, s => if C.Allow s.1.length p then do
      let mu ← digest (lookOver s.2.2) pk msg
      match ← call (R := Below.Ans X.Side) (.inl (.set (named mu p))) with
      | none => pure (none, s)
      | some z => do
        let o ← (z.2.1.take C.m).mapM fun w => (w, ·) <$> look (mu ++ w1Encode w)
        let f ← (X.fix z.2.2 o).via fun ct => look (List.ofFn ct)
        pure (some (patch o f, z.2.2), msg :: s.1, s.2.1 ++ f.map (fun e => (msg, e.1)), mend s.2.2 mu z.2.1 f)
    else pure (none, s)
def merge (U T : Table) : Table := fun x => (U x).elim (T x) some
theorem laid_merge (U T : Table) : laid g (merge U T) = laid (laid g T) U := by
  funext x; unfold laid merge; cases U x <;> rfl
variable {C} {new : Bool} {S : Type}
theorem law_lookOver (U : Table) (x : Bytes) (s) :
    lawWith (redraw (S := S) C g new) (lookOver U x) s = .pure (laid g (merge U s.2) x, s) := by
  rw [laid_merge]; unfold lookOver; rw [laid]
  cases U x with
  | none => exact law_look ..
  | some o => rfl
theorem law_digestOver (U pk msg s) : lawWith (redraw (S := S) C g new) (digest (lookOver U) pk msg) s =
    .pure (muOf (laid g (merge U s.2)) pk msg, s) := by
  simp only [digest, Ladder.lawWith_bind, law_lookOver, PMF.pure_bind, Ladder.lawWith_pure, muOf]
def Long (T : Table) : Prop := ∀ x, T x ≠ none → x.length = 832
theorem Long.off {T} (h : Long T) (ct : Seed) : laid g T (List.ofFn ct) = g (List.ofFn ct) :=
  laid_none g (by_contra fun e => by simpa using h _ e)
theorem law_balls (p : Prog Seed (fun _ => Out) α) (s : ℕ × Table) (h : Long s.2) :
    lawWith (redraw (S := S) C g new) (p.via fun ct => look (List.ofFn ct)) s =
      (fixed (fun ct => g (List.ofFn ct)) p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw p k ih => simp only [Prog.via, lawWith, fixed, PMF.map_bind, ih]
  | ask x k ih => rw [Prog.via, ← bind_eq, Ladder.lawWith_bind, law_look, PMF.pure_bind, h.off, ih]; rfl
theorem Long.put {T} (h : Long T) (f pk msg o) : Long (put T (muOf f pk msg) o) := fun x hx => by
  rcases put_ne hx with hx | ⟨w, rfl⟩
  · exact h x hx
  · rw [List.length_append, length_muOf, length_w1Encode]
theorem mend_off {mu x : Bytes} {l : List High} (f : Opened) (U : Table) (h : ∀ w ∈ l, x ≠ mu ++ w1Encode w) :
    mend U mu l f x = U x := by
  induction l generalizing U with
  | nil => rfl
  | cons w l ih => exact (ih _ fun e he => h e (List.mem_cons_of_mem _ he)).trans (update_of_ne (h w List.mem_cons_self) ..)
theorem mend_on {mu : Bytes} {l : List High} (f : Opened) (U : Table) {w : High} (h : w ∈ l) :
    mend U mu l f (mu ++ w1Encode w) = f.lookup w := by
  induction l generalizing U with
  | nil => exact nomatch h
  | cons v l ih =>
    by_cases m : w ∈ l
    · exact ih _ m
    · obtain rfl := (List.mem_cons.1 h).resolve_right m
      refine (mend_off (l := l) f (update U _ (f.lookup w)) fun v hv e => m ?_).trans (update_self ..)
      rwa [w1Encode_injective (List.append_cancel_left e)]
theorem merge_mend (U T : Table) (mu : Bytes) {o : Opened} (h : (o.map Prod.fst).Nodup) (f : Opened) :
    merge (mend U mu (o.map Prod.fst) f) (put T mu o) = put (merge U T) mu (patch o f) := by
  funext x
  by_cases e : ∃ a ∈ o, x = mu ++ w1Encode a.1
  · obtain ⟨a, ha, rfl⟩ := e
    have nd : ((patch o f).map Prod.fst).Nodup := by rwa [patch, List.map_map]
    rw [merge, mend_on f U (List.mem_map_of_mem ha), put_on T h a ha,
      put_on _ nd (a.1, (f.lookup a.1).getD a.2) (List.mem_map_of_mem ha)]
    cases f.lookup a.1 <;> rfl
  · push Not at e
    rw [merge, mend_off f U fun w hw => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw; exact e a ha, put_off T e,
      put_off _ fun b hb => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb; exact e a ha]; rfl
theorem firsts (l : List High) (y : Fin l.length → Out) : (List.ofFn fun i => (l[i], y i)).map Prod.fst = l := by
  rw [List.map_ofFn]; exact List.ofFn_get l
/-- Two hosts of programs whose states correspond through a map. -/
theorem serve_onto {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (G : (y : Q') → τ → PMF (R' y × τ))
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q) → υ → P (R x × υ)) (e : σ → τ → υ) (J : σ → τ → Prop)
    (step : ∀ x s t, J s t → (lawWith G (h x s) t).map (fun r => (r.1.1, e r.1.2 r.2)) =
      fixed (V := fun _ => Out) g (h' x (e s t)) ∧ ∀ r ∈ (lawWith G (h x s) t).support, J r.1.2 r.2)
    (p : Prog Q R α) (s t) (hJ : J s t) :
    (lawWith G (p.serve h s) t).map (fun r => (r.1.1, e r.1.2 r.2)) = fixed (V := fun _ => Out) g (p.serve h' (e s t)) ∧
      ∀ r ∈ (lawWith G (p.serve h s) t).support, J r.1.2 r.2 := by
  induction p generalizing s t with
  | ret a => exact ⟨PMF.pure_map .., fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ hJ⟩
  | draw p k ih =>
    refine ⟨by simp only [Prog.serve, fixed, lawWith, PMF.map_bind, fun b => (ih b s t hJ).1], fun r hr => ?_⟩
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact (ih b s t hJ).2 r hr
  | ask x k ih =>
    rw [Prog.serve, Prog.serve, ← bind_eq, ← bind_eq, Ladder.lawWith_bind, fixed_bind, ← (step x s t hJ).1, PMF.bind_map,
      PMF.map_bind]
    refine ⟨bind_congr_support _ fun r hr => (ih _ _ _ ((step x s t hJ).2 r hr)).1, fun r hr => ?_⟩
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact (ih _ _ _ ((step x s t hJ).2 b hb)).2 r hr
theorem merge_empty (U : Table) : merge U (fun _ => none) = U := by funext x; unfold merge; cases U x <;> rfl
theorem resend_false (pk : PK) (y : Ask X.Side) (s : List Bytes × Armed × Table) :
    lawWith (redraw C g false) (resend C X pk y s) (s.1.length, fun _ => none) =
      (fixed (V := fun _ => Out) g (sparseG C X pk y s)).map fun r => ((r.1, r.2), r.2.1.length, fun _ => none) := by
  have long (n : ℕ) : Long ((n, fun _ => none) : ℕ × Table).2 := fun _ h => absurd rfl h
  rcases y with ct | ⟨msg, p⟩
  · rw [resend, sparseG, Ladder.lawWith_map, law_look, fixed_map, fixed_call, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
  · rw [resend, sparseG]; split_ifs with h
    · simp only [Ladder.lawWith_bind, law_digestOver, PMF.pure_bind, Ladder.lawWith_call, redraw, if_pos (room h _), laid_empty,
        fixed_bind, fixed_digest (fixed_read g _), fixed_sample, fixed_looks, fixed_pure, PMF.map_bind, PMF.bind_bind,
        PMF.pure_map, Bool.false_eq_true, if_false, PMF.bind_const, law_looks, Ladder.lawWith_pure, merge_empty,
        law_balls _ _ (long _), fixed_balls, PMF.bind_map]
      rw [named, PMF.bind_map]
      exact bind_congr_support _ fun z hz => by simp only [comp_apply, List.take_of_length_le (h.2.1 z hz).2]; rfl
    · rw [Ladder.lawWith_pure, fixed_pure, PMF.pure_map]
theorem resend_true (pk : PK) (y : Ask X.Side) (s : List Bytes × Armed × Table) (t : ℕ × Table)
    (hJ : t.1 = s.1.length ∧ Long t.2) :
    (lawWith (redraw C g true) (resend C X pk y s) t).map (fun r => (r.1.1, r.1.2.1, r.1.2.2.1, merge r.1.2.2.2 r.2.2)) =
      fixed (V := fun _ => Out) g (netting C X pk y (s.1, s.2.1, merge s.2.2 t.2)) ∧
    ∀ r ∈ (lawWith (redraw C g true) (resend C X pk y s) t).support, r.2.1 = r.1.2.1.length ∧ Long r.2.2 := by
  obtain ⟨n, T⟩ := t
  obtain ⟨rfl, long⟩ := hJ
  rcases y with ct | ⟨msg, p⟩
  · rw [resend, netting, Ladder.lawWith_map, law_look, fixed_map, fixed_call, PMF.pure_map, PMF.pure_map, PMF.pure_map, long.off]
    exact ⟨rfl, fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ ⟨rfl, long⟩⟩
  · rw [resend, netting]; split_ifs with h
    · set mu := muOf (laid g (merge s.2.2 T)) pk msg with hmu
      have law : lawWith (redraw C g true) (do
          let mu ← digest (lookOver s.2.2) pk msg
          match ← call (R := Below.Ans X.Side) (.inl (.set (named mu p))) with
          | none => pure (none, s)
          | some z => do
            let o ← (z.2.1.take C.m).mapM fun w => (w, ·) <$> look (mu ++ w1Encode w)
            let f ← (X.fix z.2.2 o).via fun ct => look (List.ofFn ct)
            pure (some (patch o f, z.2.2), msg :: s.1, s.2.1 ++ f.map (fun e => (msg, e.1)), mend s.2.2 mu z.2.1 f))
          (s.1.length, T) = p.bind fun z => (unif (Fin z.1.length → Out)).bind fun y =>
            (fixed (fun ct => g (List.ofFn ct)) (X.fix z.2 (List.ofFn fun i => (z.1[i], y i)))).map fun f =>
              ((some (patch (List.ofFn fun i => (z.1[i], y i)) f, z.2), msg :: s.1, s.2.1 ++ f.map (fun e => (msg, e.1)),
                mend s.2.2 mu z.1 f), s.1.length + 1, put T mu (List.ofFn fun i => (z.1[i], y i))) := by
        simp only [Ladder.lawWith_bind, law_digestOver, PMF.pure_bind, Ladder.lawWith_call, redraw, if_pos (room h _),
          PMF.bind_bind, if_true, law_looks, Ladder.lawWith_pure, ← hmu]
        rw [named, PMF.bind_map]
        refine bind_congr_support _ fun z hz => ?_
        simp only [comp_apply, List.take_of_length_le (h.2.1 z hz).2]
        rw [← unif_map_equiv (Equiv.arrowCongr (finCongr (List.length_map (as := z.1) (mu ++ w1Encode ·)).symm)
          (Equiv.refl Out)), PMF.bind_map]
        refine congrArg _ (funext fun y => ?_)
        refine (congrArg (fun T' => (lawWith (redraw C g true) ((X.fix z.2 (z.1.map fun w => (w, laid g T' (mu ++ w1Encode w)))).via
          fun ct => look (List.ofFn ct)) (s.1.length + 1, T')).bind fun r => PMF.pure ((some (patch (z.1.map fun w =>
            (w, laid g T' (mu ++ w1Encode w))) r.1, z.2), msg :: s.1, s.2.1 ++ r.1.map (fun e => (msg, e.1)),
            mend s.2.2 mu z.1 r.1), r.2)) (write_eq mu z.1 T y)).trans ?_
        simp only [read_back _ (h.2.1 z hz).1]
        rw [law_balls _ _ (long.put _ _ _ _), PMF.bind_map]; rfl
      rw [law]
      refine ⟨?_, fun r hr => ?_⟩
      · simp only [fixed_bind, fixed_digest (fixed_read g _), fixed_sample, fixed_pure, PMF.pure_bind, fixed_balls,
          PMF.map_bind, PMF.map_comp, ← hmu]
        refine bind_congr_support _ fun z hz => congrArg _ (funext fun y => congrArg (PMF.bind _) (funext fun f => congrArg PMF.pure ?_))
        have := merge_mend s.2.2 T mu (o := List.ofFn fun i => (z.1[i], y i)) (by rw [firsts]; exact (h.2.1 z hz).1) f
        rw [firsts] at this
        simp only [comp_apply, this]
      · obtain ⟨z, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact ⟨rfl, long.put _ _ _ _⟩
    · rw [Ladder.lawWith_pure, fixed_pure, PMF.pure_map]
      exact ⟨rfl, fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ ⟨rfl, long⟩⟩
end Common.KeyOnly
