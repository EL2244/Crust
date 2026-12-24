import Potluck.Threshold.SeedDefs
/-! Hop 2: each PRF query guesses a hidden seed or pair key with probability at most `2^(-2λ)`. -/
namespace Faest
open Prog hiding pure bind
namespace Thr.Seeds
open Group
variable {G : Group} {α : Type} (E : Env G)

def V (A : Prog G.Api α) (o : Outer G) (c : Mid G) (F : Outer G → Rat) : Rat :=
  X E (A.simulate (G.outer E.share E.keys) o) c fun r _ => F r.2

theorem V_unif (n) (k : Fin (n + 1) → Prog G.Api α) (o c F) : V E (.unif n k) o c F = avg fun i => V E (k i) o c F := by
  simp only [V, simulate_unif, X_unif]
theorem V_query (q : Call G) (k : G.Api.R q → Prog G.Api α) (o c F) :
    V E (.query q k) o c F = X E (G.outer E.share E.keys q o) c fun r c => V E (k r.1) r.2 c F := by
  simp only [V, simulate_query, X_bind]

noncomputable def eps (G : Group) : Rat := 1 / card G.Seed
theorem eps_nonneg : 0 ≤ eps G := by
  unfold eps; rw [← avg_ind_eq (0 : G.Seed)]; exact avg_nonneg fun _ => ind_nonneg _

/-- The right guesses at the seed of `(sid, p)`, less `eps` for every guess. -/
noncomputable def D (sid : G.Sid) (p : G.Party) (o : Outer G) : Rat :=
  lsum o.table fun e => if e.1.1 = sid ∧ e.1.2.1 = p then ind (((sid, p), e.1.2.2) ∈ o.seeds) - eps G else 0

theorem frozen {sid : G.Sid} {p : G.Party} (A : Prog G.Api α) {o : Outer G} (c)
    (h1 : sid ∈ o.live) (h2 : sid ∈ o.seen) (h3 : p ∈ o.corrupt) : V E A o c (D sid p) ≤ D sid p o := by
  generalize hd : D sid p o = d
  refine X_le_on E (all_run E (I := fun o => sid ∈ o.live ∧ sid ∈ o.seen ∧ p ∈ o.corrupt ∧ D sid p o ≤ d)
    ?_ A ⟨h1, h2, h3, hd ▸ Rat.le_refl⟩) fun _ _ h => h.2.2.2
  clear hd h1 h2 h3 o
  rintro q o o' s ⟨h1, h2, h3, h4⟩
  cases s with
  | same | mask => exact ⟨h1, h2, h3, h4⟩
  | corrupt i => exact ⟨h1, h2, List.mem_cons_of_mem _ h3, h4⟩
  | expand sid' p' κ c _ hn =>
    refine ⟨h1, h2, h3, ?_⟩
    show (if sid' = sid ∧ p' = p then ind (((sid, p), κ) ∈ o.seeds) - eps G else 0) + D sid p o ≤ d
    have := eps_nonneg (G := G)
    split
    · next h => obtain ⟨rfl, rfl⟩ := h; rw [ind_false fun h => hn ⟨h1, h3, h⟩]; grind only
    · grind only
  | pass sid' κ hs _ =>
    have hne : sid ≠ sid' := fun h => hs (h ▸ h2)
    refine ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3, ?_⟩
    simpa only [D, passed, List.mem_append, mem_drawn, hne, false_and, false_or] using h4
  | fail sid' κ l hs hl =>
    have hne : sid ≠ sid' := fun h => hs (h ▸ h2)
    refine ⟨h1, List.mem_cons_of_mem _ h2, h3, ?_⟩
    simp only [D, failed, List.mem_append, mem_drawn, hne, false_and, false_or, lsum_append]
    rw [lsum_congr (l := l) (g := fun _ => 0) fun e he => ite_eq_right fun h => hne (h.1.symm.trans (hl e he)),
      lsum_zero, Rat.zero_add]
    exact h4

/-- Seed lists that differ only in the seed of `(sid, p)`. -/
structure Fam (sid : G.Sid) (p : G.Party) (sd : G.Seed → SeedList G) : Prop where
  others : ∀ κ i, i ≠ p →
    (sd κ).filter (fun e => e.1.2 = i) = (sd 0).filter fun e => e.1.2 = i
  own : ∀ κ x, ((sid, p), x) ∈ sd κ → κ = x

theorem Fam.append {sid : G.Sid} {p sd} (h : Fam sid p sd) (cor) {sid'} (hne : sid ≠ sid') (v) :
    Fam sid p fun κ => drawn cor sid' v ++ sd κ where
  others κ i hi := by simp only [List.filter_append, h.others κ i hi]
  own κ x hx := h.own κ x ((List.mem_append.1 hx).resolve_left fun h => hne (mem_drawn.1 h).1)

theorem lsum_nonpos {β : Type} {l : List β} {f : β → Rat} (h : ∀ a, f a ≤ 0) : lsum l f ≤ 0 := by
  have := lsum_mono (l := l) (g := fun _ => 0) fun a _ => h a
  rwa [lsum_zero] at this

theorem Fam.now {sid : G.Sid} {p sd} (h : Fam sid p sd) (cor tb mt seen live) :
    avg (fun κ => D sid p ⟨cor, tb, mt, seen, sd κ, live⟩) ≤ 0 := by
  simp only [D]
  rw [avg_lsum]
  refine lsum_nonpos fun e => ?_
  split
  · have : avg (fun κ => ind (((sid, p), e.1.2.2) ∈ sd κ)) ≤ eps G :=
      avg_ind_le_of_unique fun a b ha hb => (h.own a _ ha).trans (h.own b _ hb).symm
    simp only [Rat.sub_eq_add_neg, avg_add, avg_const]; grind only
  · exact avg_le fun _ => Rat.le_refl

theorem Fam.frozen {sid : G.Sid} {p sd} (h : Fam sid p sd) (A : G.Seed → Prog G.Api α) {cor tb mt seen live c}
    (h1 : sid ∈ live) (h2 : sid ∈ seen) (h3 : p ∈ cor) :
    avg (fun κ => V E (A κ) ⟨cor, tb, mt, seen, sd κ, live⟩ c (D sid p)) ≤ 0 :=
  Rat.le_trans (avg_mono fun κ => Seeds.frozen E (A κ) c h1 h2 h3) (h.now cor tb mt seen live)

/-- Until its owner is corrupted, the run does not depend on a seed. -/
theorem hidden {sid : G.Sid} {p : G.Party} (A : Prog G.Api α) : ∀ {cor tb mt seen live c sd},
    Fam sid p sd → sid ∈ live → sid ∈ seen → avg (fun κ => V E A ⟨cor, tb, mt, seen, sd κ, live⟩ c (D sid p)) ≤ 0 := by
  induction A with
  | pure a => intro cor tb mt seen live c sd h _ _; exact h.now cor tb mt seen live
  | unif n k ih =>
    intro cor tb mt seen live c sd h h1 h2
    simp only [V_unif]; rw [avg_comm]; exact avg_le fun i => ih i h h1 h2
  | query q k ih =>
    intro cor tb mt seen live c sd h h1 h2
    by_cases h3 : p ∈ cor
    · exact h.frozen E _ h1 h2 h3
    simp only [V_query]
    cases q with
    | ro | sign | round1 | round2 =>
      simp only [outer_ro, outer_sign, outer_round1, outer_round2, X_bind, X_pure]
      exact avg_X_le E fun _ _ => ih _ h h1 h2
    | mask r ij key =>
      obtain ⟨i, j⟩ := ij
      by_cases hc : i ≤ j ∧ key = G.pairKey E.keys i j ∧ (i ∈ cor ∨ j ∈ cor)
      · have e (sd) : G.outer E.share E.keys (.mask r (i, j) key) ⟨cor, tb, mt, seen, sd, live⟩ =
            (ask (S := G.MidApi) (.mask r (if i ∈ cor then i else j) (if i ∈ cor then j else i))).bind
              fun w => .pure (w, ⟨cor, tb, mt, seen, sd, live⟩) := (outer_mask E _ _ _ _ _).trans (ite_eq_left hc)
        simp only [e, X_bind, X_pure]; exact avg_X_le E fun _ _ => ih _ h h1 h2
      · simp only [outer_mask, hc, ↓reduceIte, X_bind, X_pure]; exact avg_X_le E fun _ _ => ih _ h h1 h2
    | corrupt i =>
      by_cases hc : i ∈ cor ∨ G.f ≤ cor.length <;> simp only [outer_corrupt, hc, ↓reduceIte, X_bind, X_pure]
      · exact ih _ h h1 h2
      refine avg_X_le E fun _ c => ?_
      by_cases hi : i = p
      · exact h.frozen E _ h1 h2 (hi ▸ List.mem_cons_self)
      · refine Rat.le_trans (avg_mono fun κ => ?_)
          (ih (some ⟨E.share i, .ofFn (G.pairKey E.keys i), (sd 0).filter fun e => e.1.2 = i⟩)
            (cor := i :: cor) (tb := tb) (mt := mt) (c := c) h h1 h2)
        rw [← h.others κ i hi]; exact Rat.le_refl
    | expand sid' p' x =>
      obtain ⟨P, hP⟩ : ∃ P, ∀ κ, (sid' ∈ live ∧ p' ∈ cor ∧ ((sid', p'), x) ∈ sd κ) ↔ P := by
        refine ⟨sid' ∈ live ∧ p' ∈ cor ∧ ((sid', p'), x) ∈ sd 0,
          fun κ => and_congr_right fun _ => and_congr_right fun hc => ?_⟩
        have := congrArg (((sid', p'), x) ∈ ·) (h.others κ p' fun e => h3 (e ▸ hc))
        simpa only [List.mem_filter, decide_true, and_true, eq_iff_iff] using this
      by_cases hc : P <;> simp only [outer_expand, hP, hc, ↓reduceIte, X_bind, X_pure] <;>
        exact avg_X_le E fun _ _ => ih _ h h1 h2
    | presign sid' shares coins =>
      by_cases hc : sid' ∈ seen ∨ ¬ sid'.wellFormed <;> simp only [outer_presign, hc, ↓reduceIte, X_bind, X_pure]
      · exact ih _ h h1 h2
      refine avg_X_le E fun v c => ?_
      have h' := h.append cor (sid' := sid') (fun e => hc (.inl (e ▸ h2))) v
      split <;> simp only [X_bind, X_pure, passed, failed]
      · exact avg_X_le E fun _ _ => ih _ h' (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
      · exact avg_X_le E fun _ _ => avg_X_le E fun _ _ => ih _ h' h1 (List.mem_cons_of_mem _ h2)

theorem started {q : Call G} {o sid} (hs : Starts E q o sid) (hw : WF o) (k : G.Api.R q → Prog G.Api α) (c p) :
    V E (.query q k) o c (D sid p) ≤ 0 := by
  obtain ⟨shares, coins, rfl, h1, h2⟩ := hs
  simp only [V_query, outer_presign, h1, h2, ↓reduceIte, X_bind, X_pure, X_seeds, passed]
  rw [avg_set p]
  refine avg_le fun v => avg_X_le E fun r c => hidden E _ ⟨fun κ i hi => ?_, fun κ x hx => ?_⟩ (by simp) (by simp)
  · simp only [List.filter_append, drawn, List.filter_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    have : p.val ≠ a.val := fun e => by
      cases Fin.ext e; exact hi (of_decide_eq_true (List.mem_filter.1 ha).2).symm
    simp [this]
  · rcases List.mem_append.1 hx with hx | hx
    · simpa using (mem_drawn.1 hx).2.2.symm
    · exact absurd (.inl (hw.seeds _ _ _ hx)) h1

/-- `D`, summed over the sessions in `l`. -/
noncomputable def T (l : List G.Sid) (o : Outer G) : Rat :=
  lsum o.table fun e => if e.1.1 ∈ l then ind (((e.1.1, e.1.2.1), e.1.2.2) ∈ o.seeds) - eps G else 0

theorem T_append {l : List G.Sid} {sid} (h : sid ∉ l) :
    T (sid :: l) = fun o => T l o + lsum (List.finRange G.n) fun p => D sid p o := by
  funext o
  unfold T D
  rw [lsum_comm, ← lsum_add]
  refine lsum_congr fun e _ => ?_
  by_cases he : e.1.1 = sid
  · simp only [he, true_and, h, List.mem_cons, true_or, ↓reduceIte, Rat.zero_add]
    rw [lsum_ite_eq (List.nodup_finRange _), ite_eq_left (List.mem_finRange _)]
  · simp only [he, false_and, List.mem_cons, false_or, ↓reduceIte, lsum_zero, Rat.add_zero]

theorem future (A : Prog G.Api α) : ∀ {o c}, WF o → V E A o c (fun o => T o.live o) ≤ V E A o c (T o.live) := by
  induction A with
  | pure a => intro o c _; exact Rat.le_refl
  | unif n k ih => intro o c h; simp only [V_unif]; exact avg_mono fun i => ih i h
  | query q k ih =>
    intro o c h
    by_cases hs : ∃ sid, Starts E q o sid
    · obtain ⟨sid, hs⟩ := hs
      have h0 := lsum_nonpos (l := List.finRange G.n) (started E hs h k c)
      obtain ⟨shares, coins, rfl, h1, h2⟩ := hs
      refine Rat.le_trans (b := V E (.query _ k) o c (T (sid :: o.live))) ?_ ?_
      · simp only [V_query, outer_presign, h1, h2, ↓reduceIte, X_bind, X_pure]
        exact X_mono E fun κ _ => X_mono E fun r _ => ih r (h.passed sid κ)
      · rw [T_append fun x => h1 (.inl (h.live _ x))]
        unfold V at h0 ⊢
        rw [X_add, X_lsum]; grind only
    · simp only [V_query]
      refine X_mono_on E (all_step E q o) ?_
      rintro ⟨r, o'⟩ c (s : Step E q o o')
      have := ih r (c := c) (s.wf h)
      cases s with
      | pass sid κ _ h => exact absurd ⟨sid, h⟩ hs
      | _ => exact this

/-- The table entries outside failed sessions; all come from the adversary. -/
def cnt (o : Outer G) : Nat := o.table.countP fun e => e.1.1 ∈ o.live ∨ e.1.1 ∉ o.seen

theorem Step.cnt_le {E : Env G} {q o o'} (s : Step E q o o') (h : WF o) :
    cnt o' + o'.maskTable.length ≤ cnt o + o.maskTable.length + if q.isPrf then 1 else 0 := by
  cases s with
  | same | corrupt => exact Nat.le_add_right _ _
  | mask _ _ _ _ hq => rw [ite_eq_left hq]; exact Nat.le_refl _
  | expand sid p κ c hq => simp only [cnt, List.countP_cons, hq, ↓reduceIte]; split <;> omega
  | pass sid κ hs =>
    refine Nat.le_trans (Nat.add_le_add_right (List.countP_mono_left fun e _ he => ?_) _) (Nat.le_add_right _ _)
    have := of_decide_eq_true he
    simp only [passed] at this
    grind
  | fail sid κ l hs hl =>
    refine Nat.le_trans (Nat.add_le_add_right ?_ _) (Nat.le_add_right _ _)
    have := h.live sid
    show (l ++ o.table).countP (fun e => e.1.1 ∈ o.live ∨ e.1.1 ∉ sid :: o.seen) ≤ _
    rw [List.countP_append, List.countP_eq_zero.2 fun e he => by have := hl e he; grind, Nat.zero_add]
    exact List.countP_mono_left fun e _ => by grind

theorem all_cnt (A : Prog G.Api α) : ∀ {o n}, WF o → A.AtMost Call.isPrf n →
    All (fun r => cnt r.2 + r.2.maskTable.length ≤ cnt o + o.maskTable.length + n) (A.simulate (G.outer E.share E.keys) o) := by
  induction A with
  | pure a => intro o n _ _; exact Nat.le_add_right _ _
  | unif m k ih => intro o n h hA; exact fun i => ih i h (hA i)
  | query q k ih =>
    intro o n h hA
    obtain ⟨h1, h2⟩ := atMost_query.1 hA
    refine (all_step E q o).bind fun r s => (ih r.1 (s.wf h) (h2 r.1)).mono fun x hx => ?_
    have := s.cnt_le h
    cases hq : Call.isPrf q <;> simp [hq] at h1 hx this <;> omega

theorem bad_le (o : Outer G) : ind (Bad o) ≤ T o.live o + cnt o * eps G := by
  unfold cnt T
  rw [← lsum_ind_eq_countP, ← lsum_mul_right, ← lsum_add]
  refine Rat.le_trans (ind_exists_le _ _) (lsum_mono fun e _ => ?_)
  by_cases h : e.1.1 ∈ o.live
  · simp only [h, true_and, true_or, decide_true, ↓reduceIte, ind_true trivial]; grind only
  · rw [ind_false fun x => h x.1, ite_eq_right h, Rat.zero_add]; exact Rat.mul_nonneg (ind_nonneg _) eps_nonneg

/-! ## Pair keys -/

/-- The right guesses at the key of `ij`, less `eps` for every guess. -/
noncomputable def DK (keys : G.PairKeys) (ij : G.Party × G.Party) (o : Outer G) : Rat :=
  lsum o.maskTable fun e => if e.1.2.1 = ij then ind (IsKey keys ij e.1.2.2) - eps G else 0

theorem frozenKey {ij : G.Party × G.Party} (A : Prog G.Api α) {o : Outer G} (c) (h : ij.1 ∈ o.corrupt ∨ ij.2 ∈ o.corrupt) :
    V E A o c (DK E.keys ij) ≤ DK E.keys ij o := by
  generalize hd : DK E.keys ij o = d
  refine X_le_on E (all_run E (I := fun o => (ij.1 ∈ o.corrupt ∨ ij.2 ∈ o.corrupt) ∧ DK E.keys ij o ≤ d)
    ?_ A ⟨h, hd ▸ Rat.le_refl⟩) fun _ _ h => h.2
  clear hd h o
  rintro q o o' s ⟨h1, h2⟩
  cases s with
  | corrupt i => exact ⟨h1.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _), h2⟩
  | mask r ij' key w _ hn =>
    refine ⟨h1, ?_⟩
    show (if ij' = ij then ind (IsKey E.keys ij key) - eps G else 0) + DK E.keys ij o ≤ d
    have := eps_nonneg (G := G)
    split
    · next h => subst h; rw [ind_false fun h => hn h h1]; grind only
    · grind only
  | _ => exact ⟨h1, h2⟩

abbrev Env.rekey (keys : G.PairKeys) : Env G := { E with keys := keys }
theorem X_rekey (keys) (p : Prog G.MidApi α) (c f) : X (E.rekey keys) p c f = X E p c f := rfl

/-- Until one of the pair is corrupted, the run does not depend on its key. -/
theorem hiddenKey {ij : G.Party × G.Party} (ks : G.Seed → G.PairKeys) (own : ∀ κ, G.pairKey (ks κ) ij.1 ij.2 = κ)
    (others : ∀ κ a b, ij.1 ≠ a → ij.2 ≠ a → G.pairKey (ks κ) a b = G.pairKey E.keys a b) (A : Prog G.Api α) :
    ∀ o c, avg (fun κ => V (E.rekey (ks κ)) A o c (DK (ks κ) ij)) ≤ 0 := by
  have now (o) : avg (fun κ => DK (ks κ) ij o) ≤ 0 := by
    simp only [DK]
    rw [avg_lsum]
    refine lsum_nonpos fun e => ?_
    split
    · have : avg (fun κ => ind (IsKey (ks κ) ij e.1.2.2)) ≤ eps G :=
        avg_ind_le_of_unique fun a b ha hb => (ha.2.trans (own a)).symm.trans (hb.2.trans (own b))
      clear own others
      simp only [Rat.sub_eq_add_neg, avg_add, avg_const]; grind only
    · exact avg_le fun _ => Rat.le_refl
  have frozen (A : G.Seed → Prog G.Api α) (o : Outer G) (c) (h : ij.1 ∈ o.corrupt ∨ ij.2 ∈ o.corrupt) :
      avg (fun κ => V (E.rekey (ks κ)) (A κ) o c (DK (ks κ) ij)) ≤ 0 :=
    Rat.le_trans (avg_mono fun κ => frozenKey (E.rekey (ks κ)) (A κ) c h) (now o)
  induction A with
  | pure a => exact fun o _ => now o
  | unif n k ih => intro o c; simp only [V_unif]; rw [avg_comm]; exact avg_le fun i => ih i o c
  | query q k ih =>
    intro o c
    by_cases h : ij.1 ∈ o.corrupt ∨ ij.2 ∈ o.corrupt
    · exact frozen _ o c h
    have same (e : ∀ κ, G.outer E.share (ks κ) q o = G.outer E.share E.keys q o) :
        avg (fun κ => V (E.rekey (ks κ)) (.query q k) o c (DK (ks κ) ij)) ≤ 0 := by
      simp only [V_query, X_rekey, e]; exact avg_X_le E fun _ _ => ih _ _ _
    cases q with
    | mask r ab key =>
      obtain ⟨a, b⟩ := ab
      refine same fun κ => ?_
      have e (a b) (ha : a ∈ o.corrupt) := others κ a b (fun e => h (.inl (e ▸ ha))) fun e => h (.inr (e ▸ ha))
      rw [outer_mask E, outer_mask (E.rekey (ks κ))]
      refine ite_congr (propext (and_congr_right fun _ => and_congr_left fun hc => ?_)) (fun _ => rfl) fun _ => rfl
      have comm (keys) : G.pairKey keys a b = G.pairKey keys b a :=
        congrArg (fun p : G.Party × G.Party => keys[p.1][p.2]) (pair_comm a b)
      rcases hc with hc | hc
      · rw [e a b hc]
      · rw [comm, comm, e b a hc]
    | corrupt a =>
      by_cases hc : a ∈ o.corrupt ∨ G.f ≤ o.corrupt.length
      · exact same fun κ => (ite_eq_left hc).trans (ite_eq_left hc).symm
      by_cases ha : ij.1 = a ∨ ij.2 = a
      · simp only [V_query, fun κ => outer_corrupt (E.rekey (ks κ)), hc, ↓reduceIte, X_rekey, X_bind, X_pure]
        exact avg_X_le E fun _ c => frozen _ _ c (ha.imp (List.mem_cons.2 ∘ .inl) (List.mem_cons.2 ∘ .inl))
      · refine same fun κ => ?_
        rw [outer_corrupt E, outer_corrupt (E.rekey (ks κ)),
          show G.pairKey (E.rekey (ks κ)).keys a = G.pairKey E.keys a from
            funext fun b => others κ a b (ha ∘ .inl) (ha ∘ .inr)]
    | _ => exact same fun _ => rfl

theorem key_bound (ij : G.Party × G.Party) (A : Prog G.Api α) (o c) :
    avg (fun keys => V (E.rekey keys) A o c (DK keys ij)) ≤ 0 := by
  generalize hp : G.pair ij.1 ij.2 = p
  rw [avg_set p.1]
  refine avg_le fun keys => ?_
  rw [avg_set p.2]
  refine avg_le fun row => hiddenKey (E.rekey (keys.set p.1 row)) (fun κ => keys.set p.1 (row.set p.2 κ))
    (fun κ => by subst hp; simp [pairKey]) (fun κ a b h1 h2 => ?_) A o c
  have hne : p.1.val = (G.pair a b).1.val → p.2.val ≠ (G.pair a b).2.val := by
    have h1 := Fin.val_ne_of_ne h1; have h2 := Fin.val_ne_of_ne h2
    subst hp; unfold pair; split <;> split <;> dsimp only <;> omega
  by_cases e : p.1.val = (G.pair a b).1.val
  · simp [pairKey, e, hne e]
  · simp [pairKey, e]

theorem badKey_le (o : Outer G) :
    ind (BadKey E o) ≤ lsum Enum.elems (fun ij => DK E.keys ij o) + o.maskTable.length * eps G := by
  unfold DK
  rw [lsum_comm, ← lsum_const, ← lsum_add]
  refine Rat.le_trans (ind_exists_le _ _) (lsum_mono fun e _ => ?_)
  rw [lsum_ite_eq Enum.nodup, ite_eq_left (Enum.complete _)]; grind only

theorem bad_bound {A : Prog G.Api α} {qe : Nat} (hA : A.AtMost Call.isPrf qe) :
    avg (fun keys => V (E.rekey keys) A {} {} fun o => ind (Bad o ∨ BadKey (E.rekey keys) o)) ≤
      (qe : Rat) / 2 ^ (2 * G.C.P.lam) := by
  have key (E : Env G) : V E A {} {} (fun o => ind (Bad o ∨ BadKey E o)) ≤
      lsum Enum.elems (fun ij => V E A {} {} (DK E.keys ij)) + qe * eps G := by
    have h1 := future E A (c := {}) wf_init
    have h0 : T ([] : List G.Sid) = fun _ => 0 := by funext o; simp only [T, List.not_mem_nil, ↓reduceIte, lsum_zero]
    have h2 : V E A {} {} (fun o => ind (Bad o ∨ BadKey E o)) ≤
        V E A {} {} fun o => T o.live o + lsum Enum.elems (fun ij => DK E.keys ij o) + qe * eps G :=
      X_mono_on E (all_cnt E A wf_init hA) fun r _ h => by
        have h : cnt r.2 + r.2.maskTable.length ≤ qe := Nat.zero_add qe ▸ h
        have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) (eps_nonneg (G := G))
        rw [Rat.natCast_add, Rat.add_mul] at this
        have := bad_le r.2; have := badKey_le E r.2; have := ind_or_le (Bad r.2) (BadKey E r.2)
        clear h1 h0; dsimp only; grind only
    simp only [V, h0, X_add, X_const, X_lsum] at h1 h2 ⊢
    grind only
  have h3 : qe * eps G = (qe : Rat) / 2 ^ (2 * G.C.P.lam) := by
    simp [eps, card_bitVec, Rat.div_def]
  refine Rat.le_trans (avg_mono fun keys => key (E.rekey keys)) ?_
  rw [avg_add, avg_const, avg_lsum, h3]
  exact Rat.le_trans (Rat.add_le_add_right.2 (lsum_nonpos fun ij => key_bound E ij A _ _)) (by rw [Rat.zero_add]; exact Rat.le_refl)

end Thr.Seeds
end Faest
