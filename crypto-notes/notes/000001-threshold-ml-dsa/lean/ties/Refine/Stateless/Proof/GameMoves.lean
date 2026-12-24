import Refine.Stateless.Proof.GameInv
/-! # Each move of the relay, served by the model, is the code's step on bytes until a forgery -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open Refine.Nunatak (H)
open nunatak_stateless (Abort)

variable {a : Rho × Mat} {s : Pair} {J : Party} {n : Named} {M : Names} {Z : Seals} {key : Party → KeyPiece} {F : Pieces}
  {κ : Party → Party → TagKey}

/-! ## Steps 6 to 9 -/

theorem Matched.ready {N b p q} (h : Matched a s J M Z key F κ N b p q) (O : Oracles) (first : Bool) :
    readyS O J (dealtAt a s M Z key F κ) p first = let e := if first then q.s.model.E₁ else q.s.model.E₂
      if e = J then .error none else
      .ok (e, q.s, settingOf O J (dealtAt a s M Z key F κ) q.s q.err e (truthOf (dealtAt a s M Z key F κ) q.s).g) := by
  obtain ⟨l, e1, e2⟩ := h.2.2 first
  unfold readyS
  rw [e1]
  show (if (if first then q.s.model.E₁ else q.s.model.E₂) = J then _ else
    ofStep (starts (dealtAt a s M Z key F κ).K q.s (if first then q.s.model.E₁ else q.s.model.E₂) l) >>= fun g =>
      .ok (if first then q.s.model.E₁ else q.s.model.E₂, q.s, settingOf O J _ q.s p.2.2
        (if first then q.s.model.E₁ else q.s.model.E₂) (onListed _ q.s g))) =
    if (if first then q.s.model.E₁ else q.s.model.E₂) = J then _ else _
  generalize (if first then q.s.model.E₁ else q.s.model.E₂) = e at e2 ⊢
  split
  · rfl
  · obtain ⟨g, e3, e4⟩ := e2 ‹_›
    have : onListed (dealtAt a s M Z key F κ) q.s g = (truthOf (dealtAt a s M Z key F κ) q.s).g := funext fun ν => by
      unfold onListed; split
      exacts [e4 ν ‹_›, rfl]
    rw [e3, h.1, ← this]; rfl
theorem ofStep_bind {α β : Type} (x : α) (f : α → SPlay β) : ofStep (.ok x) >>= f = f x := rfl
theorem ok_bind {α β : Type} (x : α) (f : α → SPlay β) : (Except.ok x : SPlay α) >>= f = f x := rfl
theorem Matched.corrupt {N b p q} (h : Matched a s J M Z key F κ N b p q) (first : Bool) :
    CorruptS J p first ↔ (if first then q.s.model.E₁ else q.s.model.E₂) = J := by
  obtain ⟨l, e1, -⟩ := h.2.2 true
  simp only [if_true] at e1
  simp [CorruptS, e1]
variable (hM : M.Ok) (kd : Z.kd = M.kd) {N : Notes} {b : Book} {p q} (h : Matched a s J M Z key F κ N b p q)
include hM kd h
theorem six_eq : sixS (oracles M F κ) J (dealtAt a s M Z key F κ) p =
    if q.s.model.E₂ = J then .error none else .ok (settingAt a s J key F κ q q.s.model.E₂).step6 := by
  unfold sixS
  rw [h.ready]
  dsimp only
  simp only [Bool.false_eq_true, if_false]
  split
  · rfl
  · rw [← (steps_eq a s J key F κ hM kd q _).1]; rfl
theorem seven_eq (m6 : Bytes) : sevenS (oracles M F κ) J (dealtAt a s M Z key F κ) p m6 =
    if q.s.model.E₁ = J then .error none else
    ofStep ((settingAt a s J key F κ q q.s.model.E₁).step7 (heard a s J key F κ q m6)) >>= fun z => pure (z.1, q.s.model.E₁, q.s,
      settingOf (oracles M F κ) J (dealtAt a s M Z key F κ) q.s q.err q.s.model.E₁ (truthOf (dealtAt a s M Z key F κ) q.s).g, z) := by
  unfold sevenS
  rw [h.ready, six_eq hM kd h, h.corrupt]
  simp only [Bool.false_eq_true, if_false, if_true, heard]
  split
  · rfl
  · rw [← (steps_eq a s J key F κ hM kd q _).2.1]; split <;> rfl
theorem heard7_eq (m7 : Bytes) : (if CorruptS J p true then pure m7 else
    silentS ((·.1) <$> sevenS (oracles M F κ) J (dealtAt a s M Z key F κ) p []) : SPlay Bytes) =
    (heard7 a s J key F κ q m7).elim (.error none) .ok := by
  rw [h.corrupt, seven_eq hM kd h, heard7]
  simp only [if_true]
  split
  · rfl
  · cases Setting.step7 _ _ <;> rfl
theorem eight_eq (m7 : Bytes) : eightS (oracles M F κ) J (dealtAt a s M Z key F κ) p m7 =
    if q.s.model.E₂ = J then .error none else (heard7 a s J key F κ q m7).elim (.error none) fun x =>
    ofStep ((settingAt a s J key F κ q q.s.model.E₂).step8 x) >>= fun z => pure (z.1, q.s.model.E₂, q.s, z.2) := by
  unfold eightS
  rw [h.ready, heard7_eq hM kd h]
  simp only [Bool.false_eq_true, if_false]
  split
  · rfl
  · cases heard7 a s J key F κ q m7
    · rfl
    · simp only [Option.elim, ← (steps_eq a s J key F κ hM kd q _).2.2.1]; rfl
theorem nine_eq (m6 m8 : Bytes) : nineS (oracles M F κ) J (dealtAt a s M Z key F κ) p m6 m8 =
    if q.s.model.E₁ = J then .error none else
    ofStep ((settingAt a s J key F κ q q.s.model.E₁).step7 (heard a s J key F κ q m6)) >>= fun z =>
    (if q.s.model.E₂ = J then some m8 else (heard7 a s J key F κ q []).bind fun x =>
      ((settingAt a s J key F κ q q.s.model.E₂).step8 x).toOption.map (·.1)).elim (.error none) fun x =>
    ofStep ((settingAt a s J key F κ q q.s.model.E₁).step9 z.2.2 x) >>= fun u => pure (q.s.model.E₁, q.s, u) := by
  unfold nineS
  rw [seven_eq hM kd h, h.corrupt, eight_eq hM kd h]
  simp only [Bool.false_eq_true, if_false, ← (steps_eq a s J key F κ hM kd q _).2.2.2]
  split
  · rfl
  cases Setting.step7 _ _
  · rfl
  split
  · rfl
  cases heard7 a s J key F κ q []
  · rfl
  simp only [Option.elim, Option.bind_some]
  cases Setting.step8 _ _ <;> rfl
omit hM kd h

theorem sem_unplayed {α : Type} {k : ℕ} {sp : Session → Party} (f : Passed → Run α)
    (e : ∀ q ∈ N.passed[k]?, sp q.s.model = J) : semB a s J key F κ (passedAt J k sp >>= f) N b = pure ((.error none, N), b) := by
  cases o : N.passed[k]? with
  | none => simp [passedAt, o]
  | some q => simp [passedAt, o, e q o]
theorem Inv.entry {st} (I : Inv a s J M Z key F κ st N b) (k : ℕ) : (entryS st k = .error none ∧ N.passed[k]? = none) ∨
    ∃ p q, entryS st k = .ok p ∧ N.passed[k]? = some q ∧ Matched a s J M Z key F κ N b p q := by
  have l := I.passed.length_eq
  by_cases lt : k < st.passed.length
  · exact .inr ⟨_, _, by rw [entryS, List.getElem?_eq_getElem lt]; rfl, List.getElem?_eq_getElem (l ▸ lt),
      (List.forall₂_iff_get.1 I.passed).2 k lt (l ▸ lt)⟩
  · exact .inl ⟨by rw [entryS, List.getElem?_eq_none (by omega)]; rfl, List.getElem?_eq_none (by omega)⟩
variable (T : Truth s J n key F κ) {st : State} (I : Inv a s J M Z key F κ st N b)
include hM kd T I
theorem agrees_step6 (k : ℕ) : ∃ r, semB a s J key F κ (answer a (image a.2 s) J n Z (.step6 k)) N b = pure r ∧
    Agrees a s J M Z key F κ st (specPlay (oracles M F κ) J (dealtAt a s M Z key F κ) (.step6 k) st) r := by
  rcases I.entry k with ⟨e1, e2⟩ | ⟨p, q, e1, e2, h⟩ <;> simp only [specPlay, e1]
  · exact ⟨_, sem_unplayed _ (by simp [e2]), rfl, I⟩
  show ∃ r, _ ∧ Agrees _ _ _ _ _ _ _ _ _ (sixS _ _ _ p >>= _) r
  rw [six_eq hM kd h]
  split
  · exact ⟨_, sem_unplayed _ (by simpa [e2]), rfl, I⟩
  · exact ⟨_, answer_step6 T e2 h.2.1 ‹_›, rfl, I⟩
theorem agrees_step7 (k : ℕ) (m6 : Slice U8) :
    ∃ r, semB a s J key F κ (answer a (image a.2 s) J n Z (.step7 k m6)) N b = pure r ∧
    Agrees a s J M Z key F κ st (specPlay (oracles M F κ) J (dealtAt a s M Z key F κ) (.step7 k m6) st) r := by
  rcases I.entry k with ⟨e1, e2⟩ | ⟨p, q, e1, e2, h⟩ <;> simp only [specPlay, e1]
  · exact ⟨_, sem_unplayed _ (by simp [e2]), rfl, I⟩
  show ∃ r, _ ∧ Agrees _ _ _ _ _ _ _ _ _ (sevenS _ _ _ p _ >>= _) r
  rw [seven_eq hM kd h]
  split
  · exact ⟨_, sem_unplayed _ (by simpa [e2]), rfl, I⟩
  obtain ⟨b', e, g⟩ := answer_step7 (Z := Z) T e2 h.2.1 ‹_› m6
  refine ⟨_, e, ?_⟩
  revert g
  cases o : Setting.step7 _ _ <;> intro g
  · exact ⟨rfl, I.grow g.1 g.2.1 g.2.2.1⟩
  · exact ⟨rfl, I.told g (Setting.step7_plain _ o)⟩
theorem agrees_step8 (k : ℕ) (m7 : Slice U8) :
    ∃ r, semB a s J key F κ (answer a (image a.2 s) J n Z (.step8 k m7)) N b = pure r ∧
    Agrees a s J M Z key F κ st (specPlay (oracles M F κ) J (dealtAt a s M Z key F κ) (.step8 k m7) st) r := by
  rcases I.entry k with ⟨e1, e2⟩ | ⟨p, q, e1, e2, h⟩ <;> simp only [specPlay, e1]
  · exact ⟨_, sem_unplayed _ (by simp [e2]), rfl, I⟩
  show ∃ r, _ ∧ Agrees _ _ _ _ _ _ _ _ _ (eightS _ _ _ p _ >>= _) r
  rw [eight_eq hM kd h]
  split
  · exact ⟨_, sem_unplayed _ (by simpa [e2]), rfl, I⟩
  obtain ⟨b', e, g⟩ := answer_step8 (Z := Z) T e2 h.2.1 ‹_› m7
  refine ⟨_, e, ?_⟩
  revert g
  cases heard7 a s J key F κ q (bytes m7.val)
  · exact fun g => ⟨rfl, I.grow g.1 g.2.1 g.2.2.1⟩
  simp only [Option.elim, Option.bind_some]
  cases o : Setting.step8 _ _ <;> intro g
  · exact ⟨rfl, I.grow g.1 g.2.1 g.2.2.1⟩
  · exact ⟨rfl, I.told g (Setting.step8_plain _ o)⟩
theorem agrees_step9 (k : ℕ) (m6 m8 : Slice U8) :
    ∃ r, semB a s J key F κ (answer a (image a.2 s) J n Z (.step9 k m6 m8)) N b = pure r ∧
    Agrees a s J M Z key F κ st (specPlay (oracles M F κ) J (dealtAt a s M Z key F κ) (.step9 k m6 m8) st) r := by
  rcases I.entry k with ⟨e1, e2⟩ | ⟨p, q, e1, e2, h⟩ <;> simp only [specPlay, e1]
  · exact ⟨_, sem_unplayed _ (by simp [e2]), rfl, I⟩
  show ∃ r, _ ∧ Agrees _ _ _ _ _ _ _ _ _ (nineS _ _ _ p _ _ >>= _) r
  rw [nine_eq hM kd h]
  split
  · exact ⟨_, sem_unplayed _ (by simpa [e2]), rfl, I⟩
  obtain ⟨b', e, g1, g2, g3, g⟩ := answer_step9 (Z := Z) T e2 h.2.1 ‹_› m6 m8
  refine ⟨_, e, ?_⟩
  revert g
  cases Setting.step7 _ _
  · exact fun _ => ⟨rfl, I.grow g1 g2 g3⟩
  generalize (if q.s.model.E₂ = J then some (bytes m8.val) else _ : Option Bytes) = x8
  cases x8
  · exact fun _ => ⟨rfl, I.grow g1 g2 g3⟩
  simp only [Option.elim, ofStep_bind]
  cases o : Setting.step9 _ _ _ <;> intro g
  · exact ⟨rfl, I.grow g1 g2 g3⟩
  · exact ⟨rfl, I.told ⟨g1, g2, g3, g _ _ rfl (by rw [Option.map_some, o])⟩ (Setting.step9_plain _ o)⟩

/-! ## Sessions for nonces and for attempts -/

omit hM kd T I in
theorem sem_reports (t : Vec 6 Fq) (x : Listing) (fs : List Told) : ∀ (es : List Party) (N : Notes), ∃ made,
    semB a s J key F κ (es.mapM (reports a t Z x · fs)) N b =
      pure ((.ok (es.map fun e => fs.map (Z.report (muAt a t x) e.val)), { N with made := made }), b) ∧
    ∀ y ∈ made, y ∈ N.made ∨ ∃ e ∈ es, ∃ f ∈ fs, y = (e.val, muAt a t x, f)
  | [], N => ⟨N.made, rfl, fun _ => .inl⟩
  | e :: es, N => by
    obtain ⟨made, h1, h2⟩ := sem_reports t x fs es (N.told (muAt a t x) e fs)
    refine ⟨made, ?_, fun y m => ?_⟩
    · have : semB a s J key F κ (reports a t Z x e fs) N b =
        pure ((.ok (fs.map (Z.report (muAt a t x) e.val)), N.told (muAt a t x) e fs), b) := rfl
      rw [semB, sem_mapM_cons, sem_bind_ok _ _ _ this, sem_bind_ok _ _ _ h1]; rfl
    · rcases h2 y m with k | ⟨e', m', k⟩
      · rcases List.mem_append.1 k with k | k
        · obtain ⟨f, mf, rfl⟩ := List.mem_map.1 k
          exact .inr ⟨e, List.mem_cons_self, f, mf, rfl⟩
        · exact .inl k
      · exact .inr ⟨e', List.mem_cons_of_mem _ m', k⟩
omit hM kd T in
theorem agrees_nonces (O : Oracles) (rq : Slice U8) :
    ∃ r, semB a s J key F κ (answer a (image a.2 s) J n Z (.nonces rq)) N b = pure r ∧
    Agrees a s J M Z key F κ st (specPlay O J (dealtAt a s M Z key F κ) (.nonces rq) st) r := by
  cases hs : started false rq with
  | none => exact ⟨((.error none, N), b), by simp [answer, hs], by simp only [specPlay, hs]; exact ⟨rfl, I⟩⟩
  | some y =>
  obtain ⟨x, l⟩ := y
  by_cases v : x.Valid
  swap
  · exact ⟨((.error (some .Order), N), b), by simp [answer, hs, v],
      by simp only [specPlay, hs, Option.elim, ok_bind, honestS, v, if_false]; exact ⟨rfl, I⟩⟩
  let mu := muAt a (image a.2 s) x
  let V := truthAt a s key F κ mu
  let shown (ν : Index) := (x.model.items ν).map fun _ => V.g ν
  let N₁ : Notes := { N with g := fun y => if y.1 = mu then (shown y.2).getD (N.g y) else N.g y }
  let b₁ : Book := { b with
    approved := insert x.msg b.approved
    cookies := b.cookies ∪ {y | (y.1 = x.model.E₁ ∨ y.1 = x.model.E₂) ∧ y.1 ≠ J ∧ y.2.1 = label mu ∧
      ∃ ν, y.2.2 = .rounded ν ∧ (x.model.items ν).isSome} }
  have hg (i) (m : i ∈ x.listed) (d) : (shown i.1).getD d = V.g i.1 := by
    obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 ((items_isSome v i.1).2 (List.mem_map_of_mem m))
    simp only [shown, e, Option.map_some, Option.getD_some]
  have keep (mu' ν) (h : N.g (mu', ν) = (truthAt a s key F κ mu').g ν) : N₁.g (mu', ν) = (truthAt a s key F κ mu').g ν := by
    show (if mu' = mu then _ else _) = _
    split
    · subst_vars; simp only [shown]; cases x.model.items ν; exacts [h, rfl]
    · exact h
  have ea : semB a s J key F κ (need none (ask (.nonces x.model))) N b = pure ((.ok shown, N), b₁) := by
    rw [semB, sem_need, sem_pureHost, respond, if_pos v.distinct]; rfl
  obtain ⟨made, h1, h2⟩ := sem_reports (a := a) (s := s) (J := J) (Z := Z) (key := key) (F := F) (κ := κ) (b := b₁)
    (image a.2 s) x (x.listed.map fun i => .rounding i.1 (V.g i.1)) ([x.model.E₁, x.model.E₂].filter (· ≠ J)) N₁
  refine ⟨((.ok (x.listed.map fun i => V.g i.1, (([x.model.E₁, x.model.E₂].filter (· ≠ J)).map fun e =>
    (x.listed.map fun i => .rounding i.1 (V.g i.1)).map (Z.report mu e.val)).flatten), { N₁ with made := made }), b₁), ?_, ?_⟩
  · have e1 : x.listed.map (fun i => (shown i.1).getD 0) = x.listed.map fun i => V.g i.1 :=
      List.map_congr_left fun i m => hg i m 0
    have e2 : x.listed.map (fun i => Told.rounding i.1 ((shown i.1).getD 0)) = x.listed.map fun i => .rounding i.1 (V.g i.1) :=
      List.map_congr_left fun i m => by rw [hg i m]
    simp only [answer, hs, v, semB, sem_bind, sem_need, sem_pure, pure_bind, not_true, if_false] at ea ⊢
    simp only [ea, pure_bind, sem_bind, sem_modify, e1, e2]
    rw [semB] at h1
    erw [h1]; rfl
  · simp only [specPlay, hs, Option.elim, ok_bind, honestS, v, if_true]
    refine ⟨by rw [List.flatMap_def]; rfl, I.passed.imp fun _ _ m => m.mono subset_rfl keep,
      by show insert _ st.approved = insert _ b.approved; rw [I.approved], I.book, fun o mu' f m => ?_⟩
    rcases h2 _ m with k | ⟨e, me, f', mf, k⟩
    · obtain ⟨⟨e, x, y⟩, z⟩ := I.made o mu' f k
      refine ⟨⟨e, x, .inl y⟩, fun ν g e' => ?_⟩
      obtain ⟨z1, z2⟩ := z ν g e'
      exact ⟨z1, (keep _ _ (z2.trans z1)).trans z1.symm⟩
    · cases k
      obtain ⟨i, mi, rfl⟩ := List.mem_map.1 mf
      have me := List.mem_filter.1 me
      refine ⟨⟨e, rfl, .inr ⟨by simpa using me.1, by simpa using me.2, rfl, i.1, congrArg _ (ofNat_val _),
        (items_isSome v i.1).2 (List.mem_map_of_mem mi)⟩⟩, fun ν g e' => ?_⟩
      cases e'
      rw [ofNat_val]
      exact ⟨rfl, (if_pos rfl).trans (hg i mi _)⟩
omit hM kd T I in
/-- An evaluator takes its facts, unless it is J. -/
theorem sem_takes (t : Vec 6 Fq) (x : Listing) (e : Party) (l : List Offered) : ∃ N',
    semB a s J key F κ (if e ≠ J then takes a t J Z x e l else pure ()) N b = pure ((if e ≠ J then
      (ofStep (Z.needed (muAt a t x) x e l)).map fun _ => () else .ok (), N'), b) ∧
    (N'.forged = true ∨ N' = N ∧ (e ≠ J → ¬ Forges J Z N (muAt a t x) x e l)) := by
  by_cases h : e = J
  · exact ⟨N, by simp [h], .inr ⟨rfl, fun k => absurd h k⟩⟩
  rw [if_pos h, if_pos h]
  by_cases f : Forges J Z N (muAt a t x) x e l
  · refine ⟨{ N with forged := true }, ?_, .inl rfl⟩
    unfold Forges at f
    simp only [takes, semB, sem_bind, sem_get, pure_bind, if_pos f, sem_set]
    cases Z.needed _ _ _ _ <;> rfl
  · refine ⟨N, ?_, .inr ⟨rfl, fun _ => f⟩⟩
    unfold Forges at f
    simp only [takes, semB, sem_bind, sem_get, pure_bind, if_neg f, sem_pure]
    cases Z.needed _ _ _ _ <;> rfl
omit hM kd T in
theorem agrees_attempts (O : Oracles) (rq₁ rq₂ : Slice U8) (err : Errors) :
    ∃ r, semB a s J key F κ (answer a (image a.2 s) J n Z (.attempts rq₁ rq₂ err)) N b = pure r ∧ (r.1.2.forged = true ∨
    Agrees a s J M Z key F κ st (specPlay O J (dealtAt a s M Z key F κ) (.attempts rq₁ rq₂ err) st) r) := by
  cases hs : started true rq₁ with
  | none => exact ⟨((.error none, N), b), by simp [answer, hs], .inr (by simp only [specPlay, hs]; exact ⟨rfl, I⟩)⟩
  | some y =>
  obtain ⟨x, l₁⟩ := y
  cases hs' : started true rq₂ with
  | none => exact ⟨((.error none, N), b), by simp [answer, hs, hs'], .inr (by simp only [specPlay, hs, hs']; exact ⟨rfl, I⟩)⟩
  | some y =>
  obtain ⟨x', l₂⟩ := y
  by_cases ex : x' = x
  swap
  · refine ⟨((.error none, N), b), by simp [answer, hs, hs', ex], .inr ?_⟩
    simp only [specPlay, hs, hs', Option.elim, ok_bind, ne_eq, ex, not_false_eq_true, if_true]; exact ⟨rfl, I⟩
  subst ex
  by_cases v : x'.Valid
  swap
  · refine ⟨((.error (some .Order), N), b), by simp [answer, hs, hs', v], .inr ?_⟩
    simp only [specPlay, hs, hs', Option.elim, ok_bind, ne_eq, not_true, if_false, honestS, v]; exact ⟨rfl, I⟩
  let rest : Run (List (Vec 6 (ZMod 16) × (Poly → Tag))) := do
    let shown ← need none (ask (.attempts x'.model))
    modify fun N => { N with passed := N.passed ++ [⟨x', err, fun i => ((shown i).getD 0).1⟩] }
    pure (x'.listed.map fun i => (shown i).getD 0)
  let tk (e : Party) (l : List Offered) : Run Unit := if e ≠ J then takes a (image a.2 s) J Z x' e l else pure ()
  have ea : semB a s J key F κ (answer a (image a.2 s) J n Z (.attempts rq₁ rq₂ err)) N b =
      semB a s J key F κ (tk x'.model.E₁ l₁ >>= fun _ => tk x'.model.E₂ l₂ >>= fun _ => rest) N b := by
    simp only [answer, hs, hs', v, semB, sem_bind, sem_need, sem_pure, pure_bind, not_true, if_false, ne_eq, tk]
    by_cases h₁ : x'.model.E₁ = J <;> by_cases h₂ : x'.model.E₂ = J <;>
      simp only [h₁, h₂, not_true, not_false_eq_true, if_true, if_false, sem_bind, sem_pure, pure_bind, rest]
  have rr : Ret (fun x b => respond H a.2 (.of a (image a.2 s)) (image a.2 s) J (truthAt a s key F κ) (heldAt a J F κ) x b) rest :=
    (Ret.need _ (.ask _)).bind fun _ => (Ret.modify (by exact fun _ h => h)).bind fun _ => .pure _
  have rt (e l) : Ret (fun x b => respond H a.2 (.of a (image a.2 s)) (image a.2 s) J (truthAt a s key F κ) (heldAt a J F κ) x b)
    (tk e l) := .ite (ret_takes ..) (.pure _)
  have att := (started_some hs).2
  have es : specPlay O J (dealtAt a s M Z key F κ) (.attempts rq₁ rq₂ err) st =
      ((if x'.model.E₁ ≠ J then (ofStep (Z.needed (muAt a (image a.2 s) x') x' x'.model.E₁ l₁)).map fun _ => () else .ok ()) >>=
      fun _ => (if x'.model.E₂ ≠ J then (ofStep (Z.needed (muAt a (image a.2 s) x') x' x'.model.E₂ l₂)).map fun _ => ()
        else .ok ()) >>= fun _ => .ok (x'.listed.map fun i => ((truthOf (dealtAt a s M Z key F κ) x').w1 i,
          if J = x'.model.E₁ ∨ J = x'.model.E₂ then madeOf (dealtAt a s M Z key F κ) x' J (x'.model.other J) i else 0),
        { st with passed := st.passed ++ [(rq₁, rq₂, err)], approved := insert x'.msg st.approved })) := by
    have d : x'.model.E₂ ≠ x'.model.E₁ := v.distinct.2.2.symm
    simp only [specPlay, hs, hs', Option.elim, ok_bind, ne_eq, not_true, if_false, honestS, v, if_true]
    by_cases h₁ : x'.model.E₁ = J <;> by_cases h₂ : x'.model.E₂ = J <;>
      simp only [List.filter_cons, h₁, h₂, d, not_true, not_false_eq_true, if_true, if_false, decide_true, decide_false,
        List.filter_nil, List.forM, starts_whole (K := (dealtAt a s M Z key F κ).K) ⟨_, rfl⟩, v, att, Bool.false_eq_true] <;>
      cases Z.needed (muAt a (image a.2 s) x') x' x'.model.E₁ l₁ <;>
      cases Z.needed (muAt a (image a.2 s) x') x' x'.model.E₂ l₂ <;> rfl
  rw [ea, es]
  obtain ⟨N₁, e₁, c₁⟩ := sem_takes (a := a) (s := s) (J := J) (Z := Z) (key := key) (F := F) (κ := κ) (N := N) (b := b)
    (image a.2 s) x' x'.model.E₁ l₁
  generalize o₁ : (if x'.model.E₁ ≠ J then _ else _ : SPlay Unit) = r₁ at e₁ ⊢
  cases r₁ with
  | error e => exact ⟨_, sem_bind_error _ _ _ e₁, c₁.imp_right fun ⟨k, _⟩ => ⟨rfl, k ▸ I⟩⟩
  | ok _ =>
  rw [semB, sem_bind_ok _ _ _ e₁]
  rcases c₁ with c₁ | ⟨rfl, c₁⟩
  · obtain ⟨r, e, k⟩ := ((rt _ l₂).bind fun _ => rr).out N₁ b
    exact ⟨r, e, .inl (k c₁)⟩
  obtain ⟨N₂, e₂, c₂⟩ := sem_takes (a := a) (s := s) (J := J) (Z := Z) (key := key) (F := F) (κ := κ) (N := N₁) (b := b)
    (image a.2 s) x' x'.model.E₂ l₂
  generalize o₂ : (if x'.model.E₂ ≠ J then _ else _ : SPlay Unit) = r₂ at e₂ ⊢
  cases r₂ with
  | error e => exact ⟨_, sem_bind_error _ _ _ e₂, c₂.imp_right fun ⟨k, _⟩ => ⟨rfl, k ▸ I⟩⟩
  | ok _ =>
  rw [sem_bind_ok _ _ _ e₂]
  rcases c₂ with c₂ | ⟨rfl, c₂⟩
  · obtain ⟨r, e, k⟩ := rr.out N₂ b
    exact ⟨r, e, .inl (k c₂)⟩
  let mu := muAt a (image a.2 s) x'
  have good {e l u} (he : e = x'.model.E₁ ∨ e = x'.model.E₂) (o : (if e ≠ J then (ofStep (Z.needed mu x' e l)).map fun _ => ()
      else .ok () : SPlay Unit) = .ok u) (c : e ≠ J → ¬ Forges J Z N₂ mu x' e l) (h : e ≠ J) :
      (∃ gs, Z.needed mu x' e l = .ok gs) ∧ FactsHold J b.cookies (label mu) x'.model e ∧ ∀ ν ∈ (x'.listed.map (·.1)).dedup,
      (Seals.rounding l ν.val).getD 0 = (truthAt a s key F κ mu).g ν ∧ N₂.g (mu, ν) = (truthAt a s key F κ mu).g ν := by
    rw [if_pos h] at o
    cases k : Z.needed mu x' e l <;> rw [k] at o
    · cases o
    · exact ⟨⟨_, rfl⟩, facts_hold I.made v h he k (c h)⟩
  have g₁ := good (.inl rfl) o₁ c₁
  have g₂ := good (.inr rfl) o₂ c₂
  have st' : Starts H (.of a (image a.2 s)) J b x'.model := ⟨v.distinct, fun e m h => by
    rcases (by simpa using m : e = x'.model.E₁ ∨ e = x'.model.E₂) with rfl | rfl
    exacts [(g₁ h).2.1, (g₂ h).2.1]⟩
  let shown (i : Item) := if x'.model.Lists i then some ((truthAt a s key F κ mu).w1 i,
    if J = x'.model.E₁ then heldAt a J F κ mu x'.model.E₂ i else if J = x'.model.E₂ then heldAt a J F κ mu x'.model.E₁ i else 0)
    else none
  let b₁ : Book := { b with passed := insert x'.model b.passed, approved := insert x'.msg b.approved }
  have eb : semB a s J key F κ (need none (ask (.attempts x'.model))) N₂ b = pure ((.ok shown, N₂), b₁) := by
    rw [semB, sem_need, sem_pureHost, respond, if_pos st']; rfl
  refine ⟨_, sem_bind_ok _ _ _ eb, .inr ⟨congrArg _ (List.map_congr_left fun i m => ?_), ?_,
    by show insert _ st.approved = insert _ b.approved; rw [I.approved], ?_, I.made⟩⟩
  · simp only [shown, if_pos ((lists_iff v).2 m), Option.getD_some, Session.other]
    by_cases h₁ : J = x'.model.E₁
    · rw [if_pos h₁, if_pos (.inl h₁), if_pos h₁]; rfl
    · by_cases h₂ : J = x'.model.E₂
      · rw [if_neg h₁, if_pos h₂, if_pos (.inr h₂), if_neg h₁]; rfl
      · rw [if_neg h₁, if_neg h₂, if_neg (by tauto)]
  · refine List.rel_append (I.passed.imp fun _ _ m => m.mono (Set.subset_insert ..) fun _ _ => id) (.cons ⟨rfl,
      ⟨⟨v, att⟩, Set.mem_insert .., fun i m => ?_, fun i m => ?_⟩, fun first => ?_⟩ .nil)
    · simp only [shown, if_pos ((lists_iff v).2 m), Option.getD_some]; rfl
    · have m' := List.mem_dedup.2 (List.mem_map_of_mem (f := (·.1)) m)
      by_cases h₁ : x'.model.E₁ = J
      · exact ((g₂ (h₁ ▸ v.distinct.2.2.symm)).2.2 _ m').2
      · exact ((g₁ h₁).2.2 _ m').2
    · have fin {e l} (g : (∃ gs, Z.needed mu x' e.val l = .ok gs) ∧ FactsHold J b.cookies (label mu) x'.model e ∧
          ∀ ν ∈ (x'.listed.map (·.1)).dedup, (Seals.rounding l ν.val).getD 0 = (truthAt a s key F κ mu).g ν ∧
            N₂.g (mu, ν) = (truthAt a s key F κ mu).g ν) : ∃ g, starts (dealtAt a s M Z key F κ).K x' e l = .ok g ∧
          ∀ ν ∈ (x'.listed.map (·.1)).dedup, g ν = (truthOf (dealtAt a s M Z key F κ) x').g ν := by
        obtain ⟨⟨gs, k⟩, -, g⟩ := g
        refine ⟨_, ?_, fun ν m => (g ν m).1⟩
        rw [starts_whole ⟨_, rfl⟩, if_neg (not_not.2 v), if_pos att]
        exact congrArg (Except.map _) k
      cases first
      exacts [⟨l₂, hs', fun h => fin (g₂ h)⟩, ⟨l₁, hs, fun h => fin (g₁ h)⟩]
  · show insert _ b.passed = _
    rw [I.book]
    ext S
    simp only [Set.mem_insert_iff, Set.mem_setOf_eq, List.mem_append, List.mem_singleton, or_and_right, exists_or,
      exists_eq_left, hs, Option.mem_def, Option.some.injEq, exists_eq_left', or_comm]

end Refine.Stateless.Code
