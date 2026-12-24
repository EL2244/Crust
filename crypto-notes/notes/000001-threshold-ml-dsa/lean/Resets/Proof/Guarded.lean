import Resets.Proof.Replay
import Common.Tools.Calls
/-! # The bound for the guarded form -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold
open scoped ENNReal
variable {τ : Types} {O α σ : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ}

theorem serve_onOracles {S : Scheme τ O RO} (bad i) (p : Prog O RO α) (z : S.Shared) :
    (onOracles p).serve (S.link bad i) z = p.bind fun a => .ret (a, z) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem answer_step {S : Scheme τ O RO} (f) {g : Config S} {i run x}
    (c : ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)) :
    (Model.static f : Model S).answer (.step i run x) g = .draw S.coins fun c =>
      ((S.step i run x c (g.state i)).serve (S.link g.log.Corrupt i) g.shared).bind fun r =>
        .ret (some r.1.1, ⟨g.log.add (.step i run x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2⟩) := by
  simp only [Model.answer]; rw [if_pos ⟨c.1, trivial, c.2⟩]; rfl
theorem answer_refused {S : Scheme τ O RO} (f) {g : Config S} {i run x}
    (c : ¬ (¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t))) :
    (Model.static f : Model S).answer (.step i run x) g = .ret (none, g) := by
  simp only [Model.answer]; rw [if_neg fun d => c ⟨d.1, d.2.2⟩]; rfl
theorem leaves_true {Q : Type} {R : Q → Type} (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem answer_grows {S : Scheme τ O RO} (M : Model S) (x : Move S) (g : Config S) :
    Leaves (fun r => ∀ y ∈ g.log.events, y ∈ r.2.log.events) (M.answer x g) := by
  cases x with
  | oracle x => exact fun _ _ h => h
  | step i run x =>
    simp only [Model.answer]; split_ifs
    · exact fun c => Leaves.bind (p := Prog.serve _ _ _) (leaves_true _) fun _ _ _ h => List.mem_cons_of_mem _ h
    · exact fun _ h => h
  | corrupt i =>
    simp only [Model.answer]; split_ifs
    exacts [fun _ h => List.mem_cons_of_mem _ h, fun _ h => h]
  | ideal c x =>
    simp only [Model.answer]; split_ifs
    exacts [Leaves.bind (leaves_true _) fun _ _ _ h => h, fun _ h => h]

variable {h : (x : O) → σ → PMF (RO x × σ)}
theorem under_ret {Q σ' : Type} {R : Q → Type} {k : (x : Q) → σ' → Prog O RO (R x × σ')} {x s e a}
    (c : k x s = .ret a) : under h k x (s, e) = .pure (a.1, a.2, e) := by
  simp only [under, c, lawWith, PMF.pure_map]
theorem under_draw {Q σ' β : Type} {R : Q → Type} {k : (x : Q) → σ' → Prog O RO (R x × σ')} {x s e a} {l : PMF β}
    (c : k x s = .draw l fun _ => .ret a) : under h k x (s, e) = .pure (a.1, a.2, e) := by
  simp only [under, c, lawWith, PMF.bind_const, PMF.pure_map]

theorem answer_go (f) {g : Config (P.guarded U)} {i run x d a p H past X}
    (ok : ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t))
    (k : (g.state i).desk.take i run x = (d, a, .run p H past X))
    (q : U.quorum H ≤ #{j ∈ U.signers H | (j, H, X :: past) ∈ g.shared}) :
    (Model.static f : Model (P.guarded U)).answer (.step i run x) g = .draw P.coins fun c =>
      (P.next i (g.state i).store ((g.state i).mem p) (U.number H) (X i) (((g.state i).table (H, X :: past)).getD c)).bind fun r =>
        .ret (some (.ran H r.1.1, r.1.2), ⟨g.log.add (.step i run x (.ran H r.1.1) r.1.2),
          update g.state i ⟨(g.state i).store, d, update (g.state i).mem p r.2,
            update (g.state i).table (H, X :: past) (some (((g.state i).table (H, X :: past)).getD c))⟩, g.shared⟩) := by
  refine (answer_step f ok).trans ?_
  simp only [k]
  refine congrArg _ (funext fun c => ?_)
  change Prog.bind (Prog.serve _ (if U.quorum H ≤ #{j ∈ U.signers H | (j, H, X :: past) ∈ g.shared} then _ else _) _) _ = _
  rw [if_pos q, Prog.bind_eq, Prog.serve_bind, serve_onOracles]
  simp only [Prog.bind_assoc]; rfl

variable (C : Finset τ.Id) (f : Committee τ → ℕ) {E : Env O RO}
theorem agree (R : Repeats E) (x : Move (P.guarded U)) (u) (v) (T : Tied C E.answer u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tied C E.answer r.2 r'.2 ∨ ¬ Budget r.2.1.log) 1 0
      (under E.answer (Model.static f : Model (P.guarded U)).answer x u)
      (under (under E.answer (Model.static f : Model P.plain).answer) (replay C) x v) := by
  obtain ⟨g, e⟩ := u
  obtain ⟨b, gb, e₀⟩ := v
  obtain rfl : e₀ = e := T.env
  have hz : b.echoed = g.shared := T.echoed
  cases x with
  | oracle x =>
    have l : under E.answer (Model.static f : Model (P.guarded U)).answer (.oracle x) (g, e₀) = (E.answer x e₀).map fun r => (r.1, g, r.2) := by
      simp only [under, Model.answer, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    have r : under (under E.answer (Model.static f : Model P.plain).answer) (replay C) (.oracle x) (b, gb, e₀) =
        (E.answer x e₀).map fun r => (r.1, b, gb, r.2) := by
      simp only [under, replay, Model.answer, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    rw [l, r]
    refine coupled_maps _ _ _ fun r hr => .inl ⟨rfl, ?_⟩
    have := T.outside (z := g.shared) (R x e₀ r hr).2 subset_rfl fun _ _ _ y => y
    obtain ⟨_, _, _, _⟩ := b
    cases hz; exact this
  | corrupt i =>
    rw [under_ret (a := (none, g)) (by simp [Model.answer, Model.static]; rfl), under_ret (a := (none, b)) rfl]
    exact Coupled.pure (.inl ⟨rfl, T⟩)
  | ideal c x =>
    by_cases d : ∀ i ∈ c, i ∈ C
    · have d' : ∀ i ∈ c, g.log.Corrupt i := fun i hi => (T.cor i).2 (d i hi)
      rw [under_ret (a := (some (x.serve c g.shared).1, { g with shared := (x.serve c g.shared).2 }))
        (by simp only [Model.answer]; rw [if_pos d']; rfl),
        under_ret (a := (some (x.serve c g.shared).1, { b with echoed := (x.serve c g.shared).2 }))
        (by simp only [replay]; rw [if_pos d, hz]; rfl)]
      refine Coupled.pure (.inl ⟨rfl, T.outside (Keeps.refl _) ?_ fun j hj n y => ?_⟩)
      · cases x <;> cases c <;> simp [Sessions.Echo.serve]
      · cases x <;> cases c <;> simp [Sessions.Echo.serve] at y d <;> try exact y
        exact y.resolve_left fun y => hj (y.1 ▸ d)
    · have d' : ¬ ∀ i ∈ c, g.log.Corrupt i := fun y => d fun i hi => (T.cor i).1 (y i hi)
      rw [under_ret (a := (none, g)) (by simp only [Model.answer]; rw [if_neg d']; rfl),
        under_ret (a := (none, b)) (by simp only [replay]; rw [if_neg d]; rfl)]
      exact Coupled.pure (.inl ⟨rfl, T⟩)
  | step i run x =>
    by_cases d : i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun
    · have no : ¬ (¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)) := fun y => by
        have hi : i ∉ C := fun c => y.1 ((T.cor i).2 c)
        obtain ⟨μ, top, I⟩ := T.loc i hi
        obtain ⟨t, a⟩ := (I.begun run).1 (d.resolve_left hi).2
        exact y.2 (d.resolve_left hi).1 t a
      rw [under_ret (a := (none, b)) (by simp only [replay]; rw [if_pos d]; rfl),
        under_ret (a := (none, g)) (answer_refused f no)]
      exact Coupled.pure (.inl ⟨rfl, T⟩)
    have hi : i ∉ C := fun c => d (.inl c)
    obtain ⟨μ, top, I⟩ := T.loc i hi
    have hd : b.desk i = (g.state i).desk := T.desk i hi
    have ok : ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) :=
      ⟨fun c => hi ((T.cor i).1 c), fun y t a => d (.inr ⟨y, (I.begun run).2 ⟨t, a⟩⟩)⟩
    have go := answer_step f ok
    -- the cases in which neither side calls
    have quiet : ∀ {a s z beg}, (Model.static f : Model (P.guarded U)).answer (.step i run x) g = (.draw P.coins fun _ =>
          .ret (some a, ⟨g.log.add (.step i run x a.1 a.2), update g.state i s, z⟩)) →
        replay C (.step i run x) b = .ret (some a, ⟨update b.desk i s.desk, beg, z, b.sent⟩) →
        g.shared ⊆ z → (∀ j ≠ i, ∀ n, (j, n) ∈ z → (j, n) ∈ g.shared) → (∀ j ≠ i, ∀ k, (j, k) ∈ beg ↔ (j, k) ∈ b.begun) →
        Loc E.answer i (fun k => (i, k) ∈ beg) s (gb.state i) (fun n => b.sent (i, n))
          ((stepsOf g.log i).add run x a.1 a.2) (stepsOf gb.log i) z e₀ μ top →
        Coupled (fun r r' => r.1 = r'.1 ∧ Tied C E.answer r.2 r'.2 ∨ ¬ Budget r.2.1.log) 1 0
          (under E.answer (Model.static f : Model (P.guarded U)).answer (.step i run x) (g, e₀))
          (under (under E.answer (Model.static f : Model P.plain).answer) (replay C) (.step i run x) (b, gb, e₀)) := by
      intro a s z beg l r h1 h2 h3 J
      rw [under_draw l, under_ret r]
      exact Coupled.pure (.inl ⟨rfl, T.alone hi h1 h2 h3 ⟨μ, top, J⟩⟩)
    rcases take_cases i run (g.state i).desk x with ⟨t, rfl, k⟩ | ⟨o, rfl, k | ⟨p, H, k1, k⟩ | ⟨p, p', v, k1, k2, k⟩ |
      ⟨p, H, past, X, k1, k2, k⟩ | ⟨p, H, past, X, rfl, k1, rfl, k⟩⟩
    · refine quiet (a := (.done, [])) (beg := (i, run) :: b.begun) (go.trans (by simp only [k]; rfl))
        (by simp only [replay]; rw [if_neg d, hd, k, ← hz]; rfl) subset_rfl (fun _ _ _ y => y) (fun j c k => by simp [c]) ?_
      have := I.arm t fun y => d (.inr ⟨rfl, y⟩)
      simpa only [List.mem_cons, Prod.mk.injEq, true_and] using this
    · exact quiet (a := (.refused, [])) (beg := b.begun) (go.trans (by simp only [k]; rfl))
        (by simp only [replay]; rw [if_neg d, hd, k, ← hz]; rfl) subset_rfl (fun _ _ _ y => y) (fun _ _ _ => .rfl)
        (I.refused run o)
    · exact quiet (a := (.holds p (U.string H i), [])) (beg := b.begun) (go.trans (by simp only [k]; rfl))
        (by simp only [replay]; rw [if_neg d, hd, k, ← hz]; rfl) subset_rfl (fun _ _ _ y => y) (fun _ _ _ => .rfl)
        (I.put (v := ⟨H, [], none⟩) subset_rfl (fun _ y => by rw [k1] at y; cases y) (I.zero H).symm (.inl rfl)
          (fun _ y => by cases y) (.inl rfl) (fun _ _ y => .inl y) (.inl rfl))
    · obtain ⟨a1, a2, a3, -⟩ := I.proc p v k1
      exact quiet (a := (.holds p' (U.string v.head i), [])) (beg := b.begun) (go.trans (by simp only [k]; rfl))
        (by simp only [replay]; rw [if_neg d, hd, k, ← hz]; rfl) subset_rfl (fun _ _ _ y => y) (fun _ _ _ => .rfl)
        (I.put subset_rfl (fun _ y => by rw [k2] at y; cases y) a1 a2 a3 (.inl rfl) (fun _ _ y => .inl y) (.inl rfl))
    · obtain ⟨a1, a2, -, a4⟩ := I.proc p _ k1
      have J := I.put (run := run) (o := o) (a := .done) (ns := []) (p := p) (v := ⟨H, past, some X⟩)
        (z' := insert (i, H, X :: past) g.shared) (Set.subset_insert _ _)
        (fun _ y => by cases k1.symm.trans y; exact ⟨rfl, List.suffix_cons _ _⟩) a1 a2
        (fun _ y => by cases y; exact k2) (.inr a4)
        (fun _ _ y => y.symm.imp_right fun y => by cases y; exact ⟨rfl, List.suffix_rfl⟩) (.inl rfl)
      rw [update_eq_self] at J
      exact quiet (a := (.done, [])) (beg := b.begun) (go.trans (by simp only [k]; rfl))
        (by simp only [replay]; rw [if_neg d, hd, k, ← hz]; rfl) (Set.subset_insert _ _)
        (fun j c n y => y.resolve_left fun y => c (Prod.mk.inj y).1) (fun _ _ _ => .rfl) J
    obtain ⟨a1, a2, a3, a4⟩ := I.proc p _ k1
    by_cases q : U.quorum H ≤ #{j ∈ U.signers H | (j, H, X :: past) ∈ g.shared}
    swap
    · refine quiet (a := (.refused, [])) (s := g.state i) (z := g.shared) (beg := b.begun) (go.trans ?_) ?_ subset_rfl
        (fun _ _ _ y => y) (fun _ _ _ => .rfl) (I.refused _ _)
      · simp only [k]
        refine congrArg _ (funext fun c => ?_)
        change Prog.bind (Prog.serve _ (if U.quorum H ≤ #{j ∈ U.signers H | (j, H, X :: past) ∈ g.shared} then _ else _) _) _ = _
        rw [if_neg q]; rfl
      · simp only [replay]; rw [if_neg d, hd, k]
        simp only [hz]; rw [if_neg q, ← hd, update_eq_self, ← hz]; rfl
    have left := answer_go f ok k q
    rcases hs : b.sent (i, H, X :: past) with _ | y
    · -- a first run
      by_cases B : #(U.signers H) + #{j ∈ U.signers H | ¬ Good g.log j (U.string H j)} < 2 * U.quorum H
      swap
      · refine coupled_of_support _ fun r hr _ => .inr fun B' => B ?_
        simp only [under, left, lawWith, lawWith_bind, PMF.mem_support_map_iff, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hr
        obtain ⟨_, ⟨c, -, r', -, rfl⟩, rfl⟩ := hr
        refine lt_of_le_of_lt (Nat.add_le_add_left (card_le_card fun j hj => ?_) _) (B' H i _ _ _ _ List.mem_cons_self)
        rw [mem_filter] at hj ⊢
        exact ⟨hj.1, fun y => hj.2 ⟨fun c => y.1 (List.mem_cons_of_mem _ c), fun p p' r r' x x' n n' a b =>
          y.2 p p' r r' x x' n n' (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b)⟩⟩
      obtain rfl : past = top H := by
        have s1 : past <:+ top H := a2.elim (fun c => (show past = [] from c) ▸ List.nil_suffix) fun c => ((I.line _ _).1 c).2
        by_cases c : top H = []
        · rw [c] at s1 ⊢; exact List.suffix_nil.1 s1
        obtain ⟨y, c1⟩ := Option.ne_none_iff_exists'.1 ((I.line H _).2 ⟨c, List.suffix_rfl⟩)
        obtain ⟨_, _, _, -, -, -, -, c2, -⟩ := I.cache _ _ _ c1
        have n1 : ¬ X :: past <:+ top H := fun y => (I.line H _).2 ⟨by simp, y⟩ hs
        rcases List.suffix_cons_iff.1 ((T.chain (fun _ y => y) B q c2).resolve_left n1) with c3 | c3
        · exact (n1 (c3 ▸ List.suffix_rfl)).elim
        · exact s1.eq_of_length_le c3.length_le
      have plain := answer_step f (g := gb) (i := i) (run := Nat.pair (U.number H) (X i).1) (x := (X i).2)
        ⟨fun c => hi ((T.cor' i).1 c), fun y t ⟨o, n, a⟩ => by
          obtain ⟨t', e⟩ := Sum.isLeft_iff.1 y
          exact I.unbegun (a3 X rfl) (Prod.ext rfl e) a⟩
      let step := P.coins.bind fun c => (lawWith E.answer
        (P.next i (g.state i).store (μ (H, top H)) (U.number H) (X i) c) e₀).map fun r => (c, r)
      have l : under E.answer (Model.static f : Model (P.guarded U)).answer (.step i (X i).1 (.inr (.go p))) (g, e₀) = step.map fun (c, r) =>
          (some (.ran H r.1.1.1, r.1.1.2), ⟨g.log.add (.step i (X i).1 (.inr (.go p)) (.ran H r.1.1.1) r.1.1.2),
            update g.state i ⟨(g.state i).store, { (g.state i).desk with
              procs := update (g.state i).desk.procs p (some ⟨H, X :: top H, none⟩) }, update (g.state i).mem p r.1.2,
              update (g.state i).table (H, X :: top H) (some c)⟩, g.shared⟩, r.2) := by
        simp only [under, left, lawWith, lawWith_bind, show (g.state i).table (H, X :: top H) = none from I.empty _ hs,
          Option.getD_none, show (g.state i).mem p = _ from a1,
          step, PMF.map_bind, PMF.map_comp, PMF.pure_map]
        rfl
      have r : under (under E.answer (Model.static f : Model P.plain).answer) (replay C)
          (.step i (X i).1 (.inr (.go p))) (b, gb, e₀) = step.map fun (_, r) =>
          (some (.ran H r.1.1.1, r.1.1.2), ⟨update b.desk i { (g.state i).desk with
              procs := update (g.state i).desk.procs p (some ⟨H, X :: top H, none⟩) }, b.begun, b.echoed,
              update b.sent (i, H, X :: top H) (some r.1.1)⟩,
            ⟨gb.log.add (.step i (Nat.pair (U.number H) (X i).1) (X i).2 r.1.1.1 r.1.1.2),
              update gb.state i ((gb.state i).1, update (gb.state i).2 (U.number H) r.1.2), gb.shared⟩, r.2) := by
        simp only [under, replay]; rw [if_neg d, hd, k]
        simp only [hz]; rw [if_pos q, hs]
        simp only [lawWith_map, lawWith_call, under, plain, lawWith, lawWith_bind, Nat.unpair_pair,
          show (gb.state i).2 (U.number H) = _ from I.tip H, show (gb.state i).1 = _ from I.store, step, PMF.map_bind,
          PMF.map_comp, PMF.pure_map, Function.comp_def]
        refine congrArg _ (funext fun c => ?_)
        rw [serve_onOracles (S := P.plain)]
        simp only [lawWith_bind, lawWith_map, lawWith, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        rfl
      rw [l, r]
      refine coupled_maps _ _ _ fun ⟨c, r⟩ hr => .inl ⟨rfl, ?_⟩
      simp only [step, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
      obtain ⟨_, -, _, hr, ⟨⟩⟩ := hr
      refine T.stepped hi (R.keeps _ _ r hr) rfl (fun j => corrupt_add ..) hz subset_rfl (fun _ _ _ y => y) rfl
        (fun _ _ _ => .rfl) (fun j c => update_of_ne c ..)
        (fun j c n => update_of_ne (fun y => c (Prod.mk.inj y).1) ..) (fun j c => stepsOf_ne _ c ..)
        ⟨update μ (H, X :: top H) r.1.2, update top H (X :: top H), ?_⟩
      have J := I.first k1 hs q (R.keeps _ _ r hr) (R.settled (P.tossed ..) _ r hr)
      have e1 : (fun n => update b.sent (i, H, X :: top H) (some r.1.1) (i, n)) =
          update (fun n => b.sent (i, n)) (H, X :: top H) (some r.1.1) := funext fun n => by
        by_cases c : n = (H, X :: top H)
        · subst c; simp
        · rw [update_of_ne c, update_of_ne fun y => c (Prod.mk.inj y).2]
      simpa only [update_self, stepsOf_self, e1] using J
    · -- a repeat
      obtain ⟨_, _, c, b1, b2, b3, -⟩ := I.cache _ _ _ hs
      cases b1
      replace b2 : (g.state i).table (H, X :: past) = some c := b2
      replace b3 : Settled E.answer e₀ (P.next i (g.state i).store (μ (H, past)) (U.number H) (X i) c) (y, μ (H, X :: past)) := b3
      have J := I.put (run := (X i).1) (o := .go p) (a := .ran H y.1) (ns := y.2) (p := p) (v := ⟨H, X :: past, none⟩)
        subset_rfl (fun _ y => by cases k1.symm.trans y; exact ⟨rfl, List.suffix_rfl⟩) rfl (.inr (by simp [hs]))
        (fun _ y => by cases y) (.inr a4) (fun _ _ y => .inl y) (.inr ⟨H, X, past, y.1, hs, rfl⟩)
      have l : under E.answer (Model.static f : Model (P.guarded U)).answer (.step i (X i).1 (.inr (.go p))) (g, e₀) = .pure
          (some (.ran H y.1, y.2), ⟨g.log.add (.step i (X i).1 (.inr (.go p)) (.ran H y.1) y.2),
            update g.state i ⟨(g.state i).store, { (g.state i).desk with
              procs := update (g.state i).desk.procs p (some ⟨H, X :: past, none⟩) },
              update (g.state i).mem p (μ (H, X :: past)), (g.state i).table⟩, g.shared⟩, e₀) := by
        simp only [under, left, lawWith, lawWith_bind, b2, Option.getD_some, show (g.state i).mem p = _ from a1, b3.law,
          PMF.pure_bind, PMF.bind_const, PMF.pure_map]
        rw [← b2, update_eq_self]
      rw [l, under_ret (a := (some (.ran H y.1, y.2), ⟨update b.desk i _, b.begun, g.shared, b.sent⟩))
        (by simp only [replay]; rw [if_neg d, hd, k]; simp only [hz]; rw [if_pos q, hs]; rfl)]
      exact Coupled.pure (.inl ⟨rfl, T.alone hi subset_rfl (fun _ _ _ y => y) (fun _ _ _ => .rfl) ⟨μ, top, J⟩⟩)

theorem guarded_le (R : Repeats E) (A : Adversary (P.guarded U) α) (win : Goal (P.guarded U) α)
    (win' : Goal P.plain α)
    (hw : ∀ a (g : Config (P.guarded U)) (gb : Config P.plain), gb.log.pub = g.log.pub → Match g.log gb.log →
      (∀ i, (gb.state i).1 = (g.state i).store) →
      ∀ e, mean (lawWith E.answer (win a g) e) (fun r => ind r.1) ≤ mean (lawWith E.answer (win' a gb) e) fun r => ind r.1) :
    (Model.static f).adv E C (within win) A ≤ (Model.static f).adv E C win' (unguard C A) := by
  unfold Model.adv
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)) (mean_mono _ fun e _ => ?_)
  simp only [Model.game, Model.play, mean_lawWith_seq, mean_lawWith_map, unguard]
  refine mean_mono _ fun ⟨⟨pub, st⟩, e'⟩ _ => ?_
  simp only [serve_map, mean_lawWith_map, mean_lawWith_serve]
  have e1 : (fun i => Option.map (fun s : P.Store × (ℕ → P.Mem) =>
      (⟨s.1, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none⟩ : P.Machine U))
        (if i ∈ C then some (st i, fun _ => P.fresh) else none)) =
      fun i => if i ∈ C then some ⟨st i, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none⟩ else none :=
    funext fun i => by split_ifs <;> rfl
  rw [e1]
  have start : Tied (U := U) C E.answer
      (⟨⟨pub, C.toList.map .corrupt⟩, fun i => ⟨st i, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none⟩, ∅⟩, e')
      (⟨fun _ => ⟨[], fun _ => none⟩, [], ∅, fun _ => none⟩,
        ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, fun _ => P.fresh), ()⟩, e') :=
    ⟨rfl, rfl, by simp [Log.Corrupt], by simp [Log.Corrupt], rfl,
      fun i _ => ⟨by funext r x o n; simp [stepsOf], by funext r x o n; simp [stepsOf]⟩, fun _ _ => rfl, fun _ => rfl,
      fun i _ => ⟨fun _ => P.fresh, fun _ => [], by constructor <;> simp [stepsOf]⟩⟩
  have stay : ∀ x (u : Config (P.guarded U) × E.σ), ¬ Budget u.1.log →
      ∀ r ∈ (under E.answer (Model.static f : Model (P.guarded U)).answer x u).support, ¬ Budget r.2.1.log := by
    intro x u b r hr B
    simp only [under, PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr, rfl⟩ := hr
    exact b (Budget.mono (lawWith_leaves (answer_grows _ x u.1) _ r' hr) B)
  refine (coupled_run (agree C f R) stay _ start _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans
    (by rw [one_mul, add_zero])
  rintro ⟨a, g, e₁⟩ ⟨a', b, gb, e₂⟩ (⟨rfl, T⟩ | B)
  · obtain rfl : e₂ = e₁ := T.env
    refine le_trans ?_ (hw a g gb T.pub T.logs T.kept e₂)
    simp only [within, mean_lawWith_seq, mean_lawWith_pure]
    exact mean_mono _ fun _ _ => ind_mono fun y => y.1
  · simp only [within, mean_lawWith_seq, mean_lawWith_pure]
    exact (mean_le _ fun _ _ => (ind_neg fun y => B y.2).le).trans zero_le

theorem replay_calls (x : Move (P.guarded U)) (b : Books P U) :
    (replay C x b).Calls isStep (isStep x).toNat ∧ (replay C x b).Calls Move.isOracle x.isOracle.toNat := by
  have one : ∀ {β : Type} (y : Move P.plain) (k : y.Reply → β),
      (k <$> call (R := Move.Reply) y).Calls isStep 1 := fun _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩
  cases x with
  | oracle x => exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  | corrupt => exact ⟨trivial, trivial⟩
  | ideal => exact ⟨trivial, trivial⟩
  | step i run x =>
    simp only [replay]
    repeat' split
    all_goals first | exact ⟨trivial, trivial⟩ | exact ⟨one _ _, le_rfl, fun _ => trivial⟩

theorem guarded_holds : Guarded := by
  intro τ O RO P U f E C R
  refine ⟨fun A l => ?_, fun β secret A => guarded_le C f R A _ _ fun a g gb e m k s => ?_, fun α A n => ⟨fun h x => ?_, fun h x => ?_⟩⟩
  · have key : ∀ (W : Log (P.guarded U) → Forgery τ → Prop) (W' : Log P.plain → Forgery τ → Prop),
        (∀ w w' a, Match w w' → W w a → W' w' a) →
        (Model.static f).adv E C (within ((Model.static f).forged l W)) A ≤
          (Model.static f).adv E C ((Model.static f).forged l W') (unguard C A) := fun W W' hW =>
      guarded_le C f R A _ _ fun a g gb e m _ s => by
        simp only [Model.forged, Model.valid, mean_lawWith_seq, mean_lawWith_pure, e]
        exact mean_mono _ fun _ _ => ind_mono fun y => ⟨⟨y.1.1, m.protects f y.1.2⟩, hW _ _ _ m y.2⟩
    exact ⟨key _ _ fun w w' a m => m.new f fun _ _ => m.approved,
      key _ _ fun w w' a m => m.new f fun c r => (m.answered c r).1,
      key _ _ fun w w' a m x y => m.new f (fun c r => (m.released y c r).1) (x y)⟩
  · simp only [Model.recovered, mean_lawWith_pure, k]
    exact ind_mono fun y => ⟨m.protects f y.1, y.2⟩
  · exact Prog.Calls.map (by
      simpa using Prog.Calls.serve (k := 1) (fun x b => by simpa using (replay_calls C x b).1) (h _) _)
  · exact Prog.Calls.map (by
      simpa using Prog.Calls.serve (k := 1) (fun x b => by simpa using (replay_calls C x b).2) (h _) _)
end Resets
