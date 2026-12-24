import RangeKeys.Proof.TightBase
/-! # The last hop with all sessions as the target -/
noncomputable section
namespace RangeKeys.Tight
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type} {E : Fin G.f ↪ Party G} {g : Cells G} {u n : ℕ} {a : Rho × Mat} {κ τ : Fin G.U}

/-- The tables agree on session `κ`, and the second is as `T₀` elsewhere. -/
def Joined (κ : Fin G.U) (T₀ V T : Vecs G) : Prop := (∀ e, e.1 = κ → V e = T e) ∧ ∀ e, e.1 ≠ κ → T e = T₀ e
/-- Code of the one-signer reduction, under the one signer and under signer `j` of many. -/
theorem lower_link {j : ℕ} {ok : LowCall G → Prop} {Φ : Signs G → Slots G → Prop}
    (step : ∀ m st S T, ok (.inl m) → Φ st S → ∃ F : m.Reply × Signs G → Slots G, evAt g u a j (.inl m) (S, T) =
      (fixed (gH g) (late a m st)).map (fun r => (r.1, F r, T)) ∧ ∀ r ∈ (fixed (gH g) (late a m st)).support, Φ r.2 (F r))
    {q : RangeKeys.Lower G α} (hq : Only (Local κ) q) (hq' : Only ok q) {st S T₀ V T} (h : Φ st S) (t : Joined κ T₀ V T) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Φ r.2.1 r'.2.1 ∧ Joined κ T₀ r.2.2 r'.2.2) 1 0
      (lawWith (evR g a) q (st, V)) (lawWith (evAt g u a j) q (S, T)) := by
  induction q generalizing st S V T with
  | ret x => exact Coupled.pure ⟨rfl, h, t⟩
  | draw l k ih => exact coupled_same l fun b => ih b (hq b) (hq' b) h t
  | ask y k ih =>
    show Coupled _ _ _ ((evR g a y (st, V)).bind _) ((evAt g u a j y (S, T)).bind _)
    rcases y with m | z
    · obtain ⟨F, e, hF⟩ := step m st S T hq'.1 h
      rw [evR_signer, e, PMF.bind_map, PMF.bind_map]
      simpa using (coupled_support (Coupled.refl (fixed (gH g) (late a m st))) hF).bind fun r r' c => by
        obtain ⟨rfl, c⟩ := c; exact ih r.1 (hq.2 _) (hq'.2 _) c t
    · by_cases c : ∃ e, z = .vec e
      · obtain ⟨e, rfl⟩ := c
        rw [evR_own, evAt_own, cells_vec, cells_vec, vecDraw, vecDraw, ← t.1 e hq.1]
        cases V e with
        | some x => simp only [Option.elim, PMF.pure_map, PMF.pure_bind]; exact ih _ (hq.2 _) (hq'.2 _) h t
        | none =>
          simp only [Option.elim, PMF.map_comp, PMF.bind_map]
          refine coupled_same _ fun x => ih x (hq.2 _) (hq'.2 _) h ⟨fun e' n' => ?_, fun e' n' => ?_⟩
          · by_cases c : e' = e
            · subst c; simp
            · simp [c, t.1 e' n']
          · have c : e' ≠ e := fun c => n' (c ▸ hq.1)
            simpa [c] using t.2 e' n'
      · have s : Still (G := G) (.inr z) := by cases z <;> first | trivial | exact c ⟨_, rfl⟩
        rw [evR_still g a s, evAt_still g u a j s, PMF.pure_bind, PMF.pure_bind]; exact ih _ (hq.2 _) (hq'.2 _) h t
theorem link_plain {q : RangeKeys.Lower G α} (hq : Only (Local κ) q) (hq' : Only hashOnly q) (j st S) {T₀ V T} (t : Joined κ T₀ V T) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (r.2.1 = st ∧ r'.2.1 = S) ∧ Joined κ T₀ r.2.2 r'.2.2) 1 0
      (lawWith (evR g a) q (st, V)) (lawWith (evAt g u a j) q (S, T)) :=
  lower_link (Φ := fun x y => x = st ∧ y = S) (fun m st' S' T hm h => by
    have := hm m rfl
    cases m with
    | hash x =>
      refine ⟨fun _ => S', (evAt_still g u a j (y := .inl (.hash x)) trivial _).trans (PMF.pure_map (fun r : Out × Signs G => (r.1, S', T)) (gH g x, st')).symm, fun r hr => ?_⟩
      rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
    | _ => cases this) hq hq' ⟨rfl, rfl⟩ t
theorem link_at {q : RangeKeys.Lower G α} (hq : Only (Local κ) q) {j st} {S : Slots G} (h : S.slots j = some st) {T₀ V T}
    (t : Joined κ T₀ V T) : Coupled (fun r r' => r.1 = r'.1 ∧ r'.2.1 = ⟨update S.slots j (some r.2.1), S.next⟩ ∧
      Joined κ T₀ r.2.2 r'.2.2) 1 0 (lawWith (evR g a) q (st, V)) (lawWith (evAt g u a j) q (S, T)) :=
  lower_link (ok := fun _ => True) (Φ := fun x y => y = ⟨update S.slots j (some x), S.next⟩) (fun m st' S' T _ h => by
    subst h
    exact ⟨_, evAt_signer g u a (update_self ..) m T, fun r _ => by simp only [update_idem]⟩) hq (only_true q)
    (by rw [← h, update_eq_self]) t

/-! ## Ranks and slots -/
def Tidy (o : List (Fin G.U)) (S : Slots G) : Prop := o.Nodup ∧ S.next = o.length ∧ ∀ j < o.length, S.slots j ≠ none
def slotOf (o : List (Fin G.U)) (S : Slots G) (τ : Fin G.U) : Signs G :=
  if τ ∈ o then (S.slots (o.idxOf τ)).getD (start G) else start G
theorem Tidy.slot {o} {S : Slots G} (h : Tidy o S) (hκ : κ ∈ o) : S.slots (o.idxOf κ) = some (slotOf o S κ) := by
  obtain ⟨st, e⟩ := Option.ne_none_iff_exists'.1 (h.2.2 _ (List.idxOf_lt_length_of_mem hκ))
  rw [slotOf, if_pos hκ, e]; rfl
/-- The slot of `κ` holds `st`, and those of the other sessions are as `f` has them. -/
def Lines (κ : Fin G.U) (f : Fin G.U → Signs G) (st : Signs G) (o : List (Fin G.U)) (S : Slots G) : Prop :=
  Tidy o S ∧ slotOf o S κ = st ∧ ∀ τ, τ ≠ κ → slotOf o S τ = f τ
theorem Lines.put {f st o} {S : Slots G} (h : Lines κ f st o S) (hκ : κ ∈ o) (st') :
    Lines κ f st' o ⟨update S.slots (o.idxOf κ) (some st'), S.next⟩ := by
  refine ⟨⟨h.1.1, h.1.2.1, fun j hj => ?_⟩, by simp [slotOf, hκ], fun τ c => (h.2.2 τ c).symm ▸ ?_⟩
  · by_cases c : j = o.idxOf κ
    · simp [c]
    · simpa [c] using h.1.2.2 j hj
  · unfold slotOf; split
    · rename_i hτ
      exact congrArg (fun x : Option (Signs G) => x.getD (start G)) (update_of_ne (fun x => c ((List.idxOf_inj hτ).1 x)) ..)
    · rfl
theorem Lines.new {f st o} {S : Slots G} (h : Lines κ f st o S) (hκ : κ ∉ o) :
    Lines κ f st (o ++ [κ]) ⟨update S.slots S.next (some (start G)), S.next + 1⟩ := by
  have i : (o ++ [κ]).idxOf κ = S.next := by rw [List.idxOf_append_of_notMem hκ, h.1.2.1]; simp
  refine ⟨⟨h.1.1.append (List.nodup_singleton κ) (by simpa using hκ), by simp [h.1.2.1], fun j hj => ?_⟩, ?_,
    fun τ c => (h.2.2 τ c).symm ▸ ?_⟩
  · by_cases c : j = S.next
    · simp [c]
    · simpa [c] using h.1.2.2 j (by have := h.1.2.1; simp at hj; omega)
  · rw [← h.2.1, slotOf, slotOf, if_neg hκ, if_pos (by simp), i]; simp
  · unfold slotOf
    by_cases hτ : τ ∈ o
    · have : o.idxOf τ ≠ S.next := h.1.2.1 ▸ (List.idxOf_lt_length_of_mem hτ).ne
      rw [if_pos (by simp [hτ]), if_pos hτ, List.idxOf_append_of_mem hτ]; simp [this]
    · rw [if_neg (by simp [hτ, c]), if_neg hτ]
theorem reaches_sess (y : Need G) : reaches y = sess y := by cases y <;> rfl
/-- One need, met for session `κ` alone and met for all sessions. -/
theorem need_link {y : Need G} (hy : Here κ y) {f st o} {S : Slots G} (h : Lines κ f st o S) (hu : (ranked o y).length ≤ u) (s : Shown G)
    {T₀ V T} (t : Joined κ T₀ V T) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r'.1.2 = (ranked o y, r.1.2) ∧
      Lines κ f r.2.1 (ranked o y) r'.2.1 ∧ Joined κ T₀ r.2.2 r'.2.2) 1 0
      (lawWith (evR g a) (simulated E a.2 (some κ) y s) (st, V)) (lawWith (evM g u a) (meets E a.2 y (o, s)) (S, T)) := by
  have loc (τ') := ((near_simulated E a.2 τ' hy).run s).1
  have here {o} {S : Slots G} (h : Lines κ f st o S) (hκ : κ ∈ o) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r'.1.2 = (o, r.1.2) ∧
      Lines κ f r.2.1 o r'.2.1 ∧ Joined κ T₀ r.2.2 r'.2.2) 1 0 (lawWith (evR g a) (simulated E a.2 (some κ) y s) (st, V))
      (lawWith (evM g u a) ((fun r => (r.1, o, r.2)) <$> (simulated E a.2 (some κ) y s).via (atSigner (o.idxOf κ))) (S, T)) := by
    rw [lawWith_map, lawWith_via, ← PMF.map_id (lawWith (evR g a) _ _)]
    refine Coupled.map (coupled_weaken (link_at (loc _) (h.2.1 ▸ h.1.slot hκ) t) fun r r' c => ?_)
    exact ⟨congrArg Prod.fst c.1, by rw [← c.1]; rfl, c.2.1 ▸ h.put hκ _, c.2.2⟩
  cases e : reaches y with
  | none =>
    have r : ranked o y = o := by cases y <;> first | rfl | cases e
    rw [meets, e, r, sim_off E a.2 (some κ) y (by rw [← reaches_sess, e]; exact fun _ x => nomatch x)]
    dsimp only
    rw [lawWith_map, lawWith_via, ← PMF.map_id (lawWith (evR g a) _ _)]
    refine Coupled.map (coupled_weaken (link_plain (loc _) ((plain_none E a.2 y).run s) 0 st S t) fun r r' c => ?_)
    exact ⟨congrArg Prod.fst c.1, by rw [← c.1]; rfl, by rw [id, c.2.1.1, c.2.1.2]; exact h, c.2.2⟩
  | some κ' =>
    have ⟨k, r⟩ : κ' = κ ∧ ranked o y = if κ' ∈ o then o else o ++ [κ'] := by
      cases y <;> first | (cases e; exact ⟨hy, rfl⟩) | cases e
    subst k
    rw [meets, e]
    dsimp only
    by_cases c : κ' ∈ o
    · rw [r, if_pos c, if_pos c, pure_bind]; exact here h c
    · rw [r, if_neg c] at hu ⊢
      have lt : S.next < u := by have := h.1.2.1; simp at hu; omega
      rw [if_neg c, bind_map_left, lawWith_seq, lawWith_call, evM_move]
      simp only [lateM, Many.lateStep, if_pos lt]
      erw [Hop.fixed_pure, PMF.pure_map, PMF.pure_bind]
      exact here (h.new c) (by simp)
theorem wthen_of {Q K : Type} {R : Q → Type} [DecidableEq K] {touch : Q → Option K} {o : List K} {q : Prog Q R α} {f : α → Prog Q R β}
    (h : RankWithin touch u o (q >>= f)) : WThen touch u o q fun x o' => RankWithin touch u o' (f x) := by
  induction q generalizing o with
  | ret x => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A step in session `κ`. -/
theorem step_link {p : Step G α} (hp : Only (Here κ) p) {P : α → List (Fin G.U) → Prop} {f st o} {S : Slots G} (h : Lines κ f st o S)
    (w : WThen touchQ u o (p.via fun y => call (R := RangeKeys.Below G) (Sum.inl y)) P) (s : Shown G) {T₀ V T} (t : Joined κ T₀ V T) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r'.1.2.2 = r.1.2 ∧ P r.1.1 r'.1.2.1 ∧ Lines κ f r.2.1 r'.1.2.1 r'.2.1 ∧
      Joined κ T₀ r.2.2 r'.2.2) 1 0
      (lawWith (evR g a) (run a E (some κ) p s) (st, V)) (lawWith (evM g u a) (p.serve (meets E a.2) (o, s)) (S, T)) := by
  induction p generalizing st o S s V T with
  | ret x => exact Coupled.pure ⟨rfl, rfl, w, h, t⟩
  | draw l k ih => exact coupled_same l fun b => ih b (hp b) h (w b) s t
  | ask y k ih =>
    have w1 : (grow touchQ o (.inl y)).length ≤ u := w.1
    have w2 := w.2
    rw [grow_ranked] at w1 w2
    show Coupled _ _ _ (lawWith _ (simulated E a.2 (some κ) y s >>= fun r => run a E (some κ) (k r.1) r.2) _)
      (lawWith _ (meets E a.2 y (o, s) >>= fun r => (k r.1).serve (meets E a.2) r.2) _)
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (need_link hp.1 h w1 s t) fun r r' c => ?_
    rw [← c.1, c.2.1]
    exact ih r.1.1 (hp.2 _) c.2.2.1 (w2 _) r.1.2 c.2.2.2

/-! ## The relation for all sessions -/
def mix (τ : Fin G.U) (T T' : Vecs G) : Vecs G := fun e => if e.1 = τ then T' e else T e
def All (g : Cells G) (a : Rho × Mat) (s : RangeKeys.State G) (sh : Shown G) (T : Vecs G) (o : List (Fin G.U)) (S : Slots G)
    (T' : Vecs G) : Prop := Tidy o S ∧ ∀ τ, Rel g a τ s sh T (slotOf o S τ) (mix τ T T')
theorem next_other {s s' : RangeKeys.State G} {l} (h : Next a s κ l s') (c : τ ≠ κ) (j) : s'.proc τ j = s.proc τ j := by
  have put (p) : (s.put κ l p).proc τ j = s.proc τ j := by rw [put_proc, if_neg fun x => c x.1]
  cases h <;> first | rfl | exact put _
theorem near_run {p : Step G α} (hp : Only (Here κ) p) : Near κ (run a E none p) := by
  induction p with
  | ret x => exact .pure x
  | draw l k ih => exact ⟨fun s => ⟨fun b => ((ih b (hp b)).run s).1, fun b => ((ih b (hp b)).run s).2⟩⟩
  | ask y k ih => exact .bind (f := fun r => run a E none (k r)) (near_simulated E a.2 none hp.1) fun r => ih r (hp.2 r)
theorem all_step (hG : G.Fit E n) {s s' sh sh' T U o o' S S' T' T'' st V l} (h : All g a s sh T o S T') (x : Next a s κ l s')
    (r : Rel g a κ s' sh' U st V) (m : Marks κ sh sh') (out : ∀ e, e.1 ≠ κ → U e = T e)
    (li : Lines κ (slotOf o S) st o' S') (jo : Joined κ T' V T'') : All g a s' sh' U o' S' T'' := by
  refine ⟨li.1, fun τ => ?_⟩
  by_cases c : τ = κ
  · subst c
    have : mix τ U T'' = V := funext fun e => by
      unfold mix; split
      · exact (jo.1 e ‹_›).symm
      · exact (r.same e).resolve_right fun ⟨_, _, _, _, z, _⟩ => ‹¬ _› (congrArg Prod.fst z)
    rw [li.2.1, this]; exact r
  · have old := h.2 τ
    rw [li.2.2 τ c]
    have same (e : Label G) (z : e.1 = τ) : U e = T e ∧ mix τ U T'' e = mix τ T T' e :=
      ⟨out e (z ▸ c), by rw [mix, mix, if_pos z, if_pos z, jo.2 e (z ▸ c)]⟩
    have := old.free hG (u' := sh') (U := U) (U' := mix τ U T'')
      ⟨m.1, fun e z => (m.2 e z).imp_right fun k : e.1 = κ => ⟨.inl fun x => c (x.symm.trans k), r.honest e z⟩⟩
      ⟨fun e f => ?_, fun e f => same e (by_contra fun z => f (.inl z))⟩
    · exact this.state hG x.le r.inv (fun j => next_other x c j ▸ old.t j) (fun j => next_other x c j ▸ old.mu j)
        fun j => next_other x c j ▸ old.known j
    · by_cases z : e.1 = τ
      · rw [(same e z).1, (same e z).2]; exact (old.agree_free hG).1 e f
      · rw [mix, if_neg z]
def moveAll (E : Fin G.f ↪ Party G) (a : Rho × Mat) (k : Pairs G) := meetAll (R' := Many.Move.Reply) hashed (meets E) a.2 k
theorem evM_hashed (p : P α) (σ) : lawWith (evM g u a) (p.via hashed) σ = (fixed (gH g) p).map (·, σ) := by
  induction p with
  | ret x => exact (PMF.pure_map (·, σ) x).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show lawWith _ (atSigner 0 (.inl (.hash x)) >>= fun v => (k v).via hashed) σ = _
    rw [lawWith_seq, show lawWith (evM g u a) (atSigner 0 (.inl (.hash x))) σ = _ from evAt_still g u a 0 (y := .inl (.hash x)) trivial σ,
      PMF.pure_bind]
    exact ih _
theorem evL_lowH (p : P α) (T) : lawWith (evL g) (p.via RangeKeys.lowH) T = (fixed (gH g) p).map (·, T) := by
  rw [law_still g (fun _ _ x => evL_still g x _) (only_lowH p), fixed_via' (gl g) _ (gH g) fun _ => rfl]
theorem host_all (hG : G.Fit E n) (k : Pairs G) {s sh T o S T'} (h : All g a s sh T o S T') (x : RangeKeys.Move G)
    {P : x.Reply × RangeKeys.State G → List (Fin G.U) → Prop} (w : WThen touchQ u o (RangeKeys.host a x s) P) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r'.1.2.2 = r.1.2 ∧ P r.1.1 r'.1.2.1 ∧ All g a r.1.1.2 r.1.2 r.2 r'.1.2.1 r'.2.1 r'.2.2) 1 0
      (lawWith (evL g) ((RangeKeys.host a x s).serve (moveBy E a k none) sh) T)
      (lawWith (evM g u a) ((RangeKeys.host a x s).serve (moveAll E a k) (o, sh)) (S, T')) := by
  have one (y : Need G) (hy : Quiet y) (e : reaches y = none) {P : y.Ans × RangeKeys.State G → List (Fin G.U) → Prop}
      (w : ∀ v, P (v, s) o) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r'.1.2.2 = r.1.2 ∧ P r.1.1 r'.1.2.1 ∧
        All g a r.1.1.2 r.1.2 r.2 r'.1.2.1 r'.2.1 r'.2.2) 1 0
      (lawWith (evL g) (((·, s) <$> call (Sum.inl y) : Prog _ (RangeKeys.Below G) _).serve (moveBy E a k none) sh) T)
      (lawWith (evM g u a) (((·, s) <$> call (Sum.inl y) : Prog _ (RangeKeys.Below G) _).serve (moveAll E a k) (o, sh)) (S, T')) := by
    simp only [serve_map, serve_call, moveBy, moveAll, meetAll, meets, e, lawWith_map, lawWith_via]
    rw [law_quiet g a E (fun _ _ x => evL_still g x _) none hy,
      show lawWith (fun y t => lawWith (evM g u a) (atSigner 0 y) t) (simulated E a.2 none y sh) (S, T') = _ from
        law_quiet g a E (h := evAt g u a 0) (fun _ _ x => evAt_still g u a 0 x _) none hy sh (S, T')]
    simp only [PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, w _, h⟩
  cases x with
  | hash y => exact one (.hash y) trivial rfl w.2
  | commit e op => exact one (.commit e op) trivial rfl w.2
  | sign i m =>
    simp only [RangeKeys.host] at w ⊢; split
    · rename_i c; rw [if_pos c] at w
      simp only [serve_map, serve_call, moveBy, moveAll, meetAll, lawWith_map, evL_lowH, evM_hashed, PMF.map_comp]
      exact coupled_same _ fun _ => Coupled.pure ⟨rfl, rfl, w.2 _, h⟩
    · rename_i c; rw [if_neg c] at w; exact Coupled.pure ⟨rfl, rfl, w, h⟩
  | ask κ l x =>
    simp only [RangeKeys.host] at w ⊢; split
    · rename_i c; rw [if_pos c] at w; exact Coupled.pure ⟨rfl, rfl, w, h⟩
    · rename_i c; rw [if_neg c] at w
      have here := (act_here a s κ l x).1
      have e1 : ((act s κ l a x).via fun y => call (Sum.inl y)).serve (moveBy E a k none) sh = run a E none (act s κ l a x) sh := by
        rw [serve_via]; simp only [serve_call]; rfl
      have e2 : ((act s κ l a x).via fun y => call (Sum.inl y)).serve (moveAll E a k) (o, sh) =
          (act s κ l a x).serve (meets E a.2) (o, sh) := by rw [serve_via]; simp only [serve_call]; rfl
      rw [e1, e2]
      have left := coupled_support (coupled_support (coupled_support (act_steps (κ := κ) hG (h.2 κ) c x)
        (lawWith_leaves (P := fun r => Next a s κ l r.1.2) (leaves_serve (act_next a s κ l x) _ _) T))
        (lawWith_leaves ((near_run (a := a) (E := E) here).run sh).2 T)) (evL_outside g ((near_run here).run sh).1 T)
      have right := step_link (E := E) (g := g) (a := a) here (f := slotOf o S) ⟨h.1, rfl, fun _ _ => rfl⟩ w sh
        (T₀ := T') (V := mix κ T T') (T := T') ⟨fun e z => if_pos z, fun _ _ => rfl⟩
      refine (left.trans right).mono ?_ (by simp) (by simp)
      rintro r r' ⟨y, ⟨⟨⟨⟨e, rel⟩, nx⟩, m⟩, out⟩, b1, b2, b3, b4, b5⟩
      exact ⟨(congrArg Prod.fst e).trans b1, b2.trans (congrArg Prod.snd e).symm, e ▸ b3, all_step hG h nx rel m out b4 b5⟩
theorem serve_all (hG : G.Fit E n) (k : Pairs G) (p : Prog (RangeKeys.Move G) RangeKeys.Move.Reply α) {s sh T o S T'}
    (h : All g a s sh T o S T') (w : RankWithin touchQ u o (p.serve (RangeKeys.host a) s)) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ All g a r.1.1.2 r.1.2 r.2 r'.1.2.1 r'.2.1 r'.2.2) 1 0
      (lawWith (evL g) ((p.serve (RangeKeys.host a) s).serve (moveBy E a k none) sh) T)
      (lawWith (evM g u a) ((p.serve (RangeKeys.host a) s).serve (moveAll E a k) (o, sh)) (S, T')) := by
  induction p generalizing s sh T o S T' with
  | ret x => exact Coupled.pure ⟨rfl, h⟩
  | draw l f ih => exact coupled_same l fun b => ih b h (w b)
  | ask x f ih =>
    rw [Prog.serve, Law.serve_bind, Law.serve_bind, lawWith_bind, lawWith_bind]
    refine coupled_seq (host_all hG k h x (wthen_of w)) fun r r' c => ?_
    rw [← c.1, show r'.1.2 = (r'.1.2.1, r.1.2) from Prod.ext rfl c.2.1]
    exact ih _ c.2.2.2 c.2.2.1
theorem body_all (hG : G.Fit E n) (𝒜 : RangeKeys.Adversary G) (hN : ∀ i, Lists.Names asked (𝒜 i) u) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2.1 = r'.1.2.1 ∧ All g a r.1.2.1.2 r.1.2.2 r.2 r'.1.2.2.1 r'.2.1 r'.2.2) 1 0
      (lawWith (evL g) (simRun E none 𝒜 a) fun _ => none) (lawWith (evM g u a) (body E 𝒜 a) (noSlots G, fun _ => none)) := by
  simp only [simRun, body, middle, lawWith_seq, lawWith_map, ← via_each, evL_lowH, evM_hashed, PMF.bind_map]
  refine coupled_same _ fun k => Coupled.map (coupled_weaken (serve_all hG k _ ⟨⟨List.nodup_nil, rfl, fun _ h => nomatch h⟩, fun τ => ?_⟩
    (within_names a u _ (hN _) _)) fun r r' c => ⟨rfl, c.1, c.2⟩)
  rw [show mix τ (fun _ => none) (fun _ => none) = fun _ => none from funext fun _ => ite_self _]
  exact rel_start

/-! ## The end of the run -/
theorem short_card (f : RangeKeys.Forgery G) (mu) (s : RangeKeys.State G) (κ : Fin G.U) :
    #{y ∈ s.heldAt a f.pk mu | y.1 = κ} = #{v ∈ range G.L | ∃ l π r t,
      s.HoldsRequest κ l π v r ∧ r.mu = mu ∧ (s.proc κ l).t = some t ∧ (PK.of a t).encode = f.pk.encode} := by
  refine card_nbij' (·.2) (κ, ·) (fun y hy => ?_) (fun v hv => ?_) (fun y hy => ?_) fun _ _ => rfl
  · obtain ⟨h1, rfl⟩ := mem_filter.1 (mem_coe.1 hy)
    obtain ⟨h1, h2⟩ := mem_filter.1 h1
    exact mem_coe.2 (mem_filter.2 ⟨(mem_product.1 h1).2, h2⟩)
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hv)
    exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, h1⟩, h2⟩, rfl⟩)
  · exact Prod.ext (mem_filter.1 (mem_coe.1 hy)).2.symm rfl
theorem facts_mu (pub : Keys G) (f : RangeKeys.Forgery G) : ∀ x ∈ (fixed (gH g) (facts a pub f)).support, x.mu = dig g f.pk f.msg := by
  intro x hx
  simp only [facts, Hop.fixed_bind, fixed_eval (gH g) (noDraw_digest f.pk f.msg), Hop.fixed_pure, PMF.pure_bind,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨_, -, _, -, rfl⟩ := hx
  simp only [digest, eval_bind, eval_pure, eval_call, dig]
theorem end_all {s sh T o S T'} (h : All g a s sh T o S T') (pub : Keys G) (f : RangeKeys.Forgery G) :
    mean (fixed (gH g) (facts a pub f)) (fun x => ind (Core true a f x s)) ≤
      mean (fixed (gH g) (winsAt a (o.findIdx (Short a f (dig g f.pk f.msg) s ·), f.msg, f.sigs) S)) ind := by
  by_cases c : ∃ κ ∈ o, Short a f (dig g f.pk f.msg) s κ
  · have lt : o.findIdx (Short a f (dig g f.pk f.msg) s ·) < o.length :=
      List.findIdx_lt_length.2 (c.imp fun _ x => ⟨x.1, decide_eq_true x.2⟩)
    have sh := of_decide_eq_true (List.findIdx_getElem (w := lt))
    generalize o.findIdx (Short a f (dig g f.pk f.msg) s ·) = j at lt sh
    have e := h.1.slot (List.getElem_mem lt)
    rw [h.1.1.idxOf_getElem] at e
    refine le_trans (mean_ind_mono _ fun x hx k => ?_) ((end_le (h.2 o[j]) pub f).trans (le_of_eq ?_))
    · obtain ⟨⟨l, t, h1, h2⟩, h3⟩ := sh
      exact ⟨k.1, k.2.1, l, t, h1, h2, by rw [short_card, facts_mu pub f x hx]; exact h3⟩
    · simp only [winsAt, Many.wins, e, Option.bind_some]
  · refine (mean_le _ fun x hx => (ind_neg ?_).le).trans zero_le
    rintro ⟨-, -, κ, l, t, h1, h2, h3⟩
    refine c ⟨κ, by_contra fun z => ?_, ⟨l, t, h1, h2⟩, by rw [← short_card, ← facts_mu pub f x hx]; exact h3⟩
    have := (h.2 κ).t l t h1
    rw [slotOf, if_neg z] at this; cases this
theorem together : Together := fun G E n hG 𝒜 u hN => by
  rw [left_eq, many_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (lazy_le_of_cells fun g => ?_)
  simp only [leftRun, manyRun, mean_lawWith_sample_seq]
  refine mean_mono _ fun a _ => ?_
  simp only [mean_lawWith_seq, lawWith_via, mean_lawWith_serve, cells_onH, mean_map, mean_lawWith_pure]
  have := body_all (g := g) (a := a) hG 𝒜 hN
    (fun r => mean (fixed (gH g) (facts a r.1.1 r.1.2.1.1)) fun x => ind (Core true a r.1.2.1.1 x r.1.2.1.2))
    (fun r => mean (fixed (gH g) (winsAt a (r.1.2.2.1.findIdx (Short a r.1.2.1.1 (dig g r.1.2.1.1.pk r.1.2.1.1.msg) r.1.2.1.2 ·),
      r.1.2.1.1.msg, r.1.2.1.1.sigs) r.2.1)) ind)
    (fun _ => mean_ind_le_one _ _) fun r r' c => c.2.1 ▸ end_all c.2.2 _ _
  rw [one_mul, add_zero] at this
  refine this.trans (le_of_eq ?_)
  show _ = mean (lawWith (evM g u a) (whole E 𝒜 a) _) _
  rw [whole, mean_lawWith_seq]
  refine congrArg _ (funext fun r => ?_)
  rw [mean_lawWith_seq, show (digest hashed r.1.2.1.1.pk r.1.2.1.1.msg : Above G _) =
    (digest call r.1.2.1.1.pk r.1.2.1.1.msg : P _).via hashed from rfl, evM_hashed, fixed_eval (gH g) (noDraw_digest _ _)]
  simp only [PMF.pure_map, mean_pure, mean_lawWith_pure, digest, eval_bind, eval_pure, eval_call, dig]
  rfl
end RangeKeys.Tight
