import Resets.Proof.PadAgree
/-! # The bound for the padded form -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold Finset Keyed
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {τ : Types} {O α β : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ} {K T : Type}
  [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
  {lead : U.Head → Option P.Round} {tell : τ.Id → P.Node U → List τ.Mark} {ν : (x : O) → PMF (RO x)} {C : Finset τ.Id}
  (key : Slot τ → K) (f : Committee τ → ℕ)

theorem pad_agree (hq : ∀ H, U.quorum H ≤ #(U.signers H)) (ht : Tells tell) (x : Move (P.padded U K T lead tell)) (u) (v)
    (J : Laced ν C u v) : Coupled (fun r r' => r.1 = r'.1 ∧ Laced ν C r.2 r'.2) 1 0 (Lhs ν C key x u) (Rhs ν C key f x v) := by
  obtain ⟨⟨w, c⟩, t, X, s⟩ := u
  obtain ⟨b, g, W⟩ := v
  rcases x with (o | ⟨⟨sl, k⟩ | ⟨i, k⟩, n⟩) | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · simp only [Lhs, Rhs, under, middle, padder, Model.answer, lawWith_map, Top.call, lawWith_call, PMF.map_comp, top, host]
    have := coupled_support (back_run (ν := ν) (call o) J.tab)
    rw [onOracles, via_call, lawWith_call, lawWith_call] at this
    refine Coupled.map (this.mono (fun r r' ⟨⟨y1, y2, y3⟩, y4⟩ => ⟨y1, ?_⟩) le_rfl le_rfl)
    exact { J with tab := y2, coins := fun i hi n => (y3 _).trans (J.coins i hi n)
                   own := fun i hi => { J.own i hi with det := (J.own i hi).det.keeps (repeats_random (wide ν P U) (.inl o) W r' y4).2 } }
  · simp only [Lhs, Rhs, under, middle, padder, lawWith_map, law_fetch, Top.call, lawWith_call, PMF.map_comp, top, host]
    exact Coupled.map ((rd_retab J.table (sl, some k, n) (.inr (by simp))).mono
      (fun r r' y => ⟨y.1, J.retab y.2.1 fun _ _ _ e => by cases e⟩) le_rfl le_rfl)
  · exact ask_agree key f hq J i n k
  rotate_left
  · rw [Lhs, Rhs, under_ret (a := (none, w, c)) rfl, under_ret (a := (none, b)) rfl]; exact Coupled.pure ⟨rfl, J⟩
  · exact x.elim
  have iff : (i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun) ↔ ¬ (i ∉ C ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)) := by
    rw [show (i, run) ∈ b.begun ↔ _ from J.begun i run]
    by_cases a : i ∈ C <;> simp [a]
  by_cases d : i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun
  · rw [Lhs, Rhs, under_ret (a := (none, w, c)) (by simp only [middle]; rw [if_neg (iff.1 d)]; rfl),
      under_ret (a := (none, b)) (by simp only [padder]; rw [if_pos d]; rfl)]
    exact Coupled.pure ⟨rfl, J⟩
  have hi : i ∉ C := fun a => d (.inl a)
  have d' := not_not.1 (mt iff.2 d)
  obtain ⟨hc, hd⟩ : c i = ⟨(g.state i).store, (g.state i).desk, (g.state i).mem, {n | (i, n) ∈ b.posted}⟩ ∧
    b.desk i = (g.state i).desk := J.core i hi
  have I := J.own i hi
  have idle : ∀ {y}, x = .inr y → (c i).act (T := T) lead tell i run x = .ret ((.inl .refused, []), c i) →
      padder C key (.step i run x) b = .ret (some (.inl .refused, []), b) →
      Coupled (fun r r' => r.1 = r'.1 ∧ Laced ν C r.2 r'.2) 1 0 (Lhs ν C key (.step i run x) ((w, c), t, X, s))
        (Rhs ν C key f (.step i run x) (b, g, W)) := by
    rintro y rfl e1 e2
    rw [left_step key d', e1, Rhs, under_ret e2]
    simp only [Prog.via, lawWith, PMF.pure_map]
    exact Coupled.pure ⟨rfl, J.alone⟩
  have desk : ∀ y : Command τ ⊕ P.Order U, x = y.map id .inl → ∀ a (m : P.Sealer U) ps z,
      (c i).act (T := T) lead tell i run x = .ret ((.inl a, []), ⟨m.store, m.desk, m.mem, {n | (i, n) ∈ ps}⟩) →
      (((P.sealed U lead).step i run (y.map id .inl) () (g.state i)).serve ((P.sealed U lead).link g.log.Corrupt i) g.shared =
        .ret (((a, []), m), z)) →
      padder C key (.step i run x) b = (fun r => (r.map fun a => (.inl a.1, a.2), ⟨update b.desk i m.desk,
        if y.isLeft then (i, run) :: b.begun else b.begun, ps, b.table, b.hash, b.sent, b.pad⟩)) <$>
        call (R := Move.Reply) (Move.step (S := P.sealed U lead) i run (y.map id .inl)) →
      b.posted ⊆ ps → ps ⊆ z → (∀ j ≠ i, ∀ n, (j, n) ∈ ps → (j, n) ∈ b.posted) →
      (∀ H Y past, (i, H, Y :: past) ∈ ps → (past = [] ∨ (i, H, past) ∈ ps) ∧ ¬ Astray lead (H, Y :: past)) →
      m.vault = (g.state i).vault → Det ν i m W →
      (∀ p v, m.desk.procs p = some v → i ∈ U.signers v.head ∧ (v.full = [] ∨ (i, v.head, v.full) ∈ ps)) → (∀ H y, a ≠ .ran H y) →
      Coupled (fun r r' => r.1 = r'.1 ∧ Laced ν C r.2 r'.2) 1 0 (Lhs ν C key (.step i run x) ((w, c), t, X, s))
        (Rhs ν C key f (.step i run x) (b, g, W)) := by
    rintro y rfl a m ps z e1 e2 e3 h1 h2 h3 h4 h5 h6 h7 h8
    have go := (answer_step f (g := g) (i := i) (run := run) (x := y.map id .inl) ⟨fun a => hi ((J.cor' i).1 a),
      fun l t ⟨_, _, a⟩ => d'.2 (by cases y <;> exact l) t ((J.shown _ _ _ _ _ a).2.2.2.2 t rfl)⟩).trans
      (congrArg _ (funext fun k => congrArg (Prog.bind · _) e2))
    rw [left_step key d', e1, Rhs, under, e3, lawWith_map, lawWith_call, under_draw go]
    simp only [Prog.via, lawWith, PMF.pure_map]
    have I' := I.later (.step i run (y.map id .inl) (.inl a) []) h1 (Keeps.refl _)
    have ev : .step i run y a [] ∈ (unpadded (w.add (.step i run (y.map id .inl) (.inl a) []))).events :=
      List.mem_filterMap.2 ⟨_, List.mem_cons_self, by cases y <;> rfl⟩
    exact Coupled.pure ⟨rfl, J.stepped hi J.tab (Keeps.refl _) J.coins (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
      h1 h2 h3 h4 ⟨h6, h7, h5 ▸ I'.vault, I'.fixed, h5 ▸ I'.masked, I'.blank⟩ ⟨by simp, by simp, fun H y e => (h8 H y e).elim,
        fun p u e => by subst e; exact ⟨_, _, _, ev⟩, fun t e => by
          cases y <;> cases e; exact ⟨_, _, List.mem_cons_self⟩⟩ (by simp)⟩
  have procs : ∀ {p v ps}, b.posted ⊆ ps → (i ∈ U.signers v.head ∧ (v.full = [] ∨ (i, v.head, v.full) ∈ ps)) → ∀ p' v',
      update (g.state i).desk.procs p (some v) p' = some v' → i ∈ U.signers v'.head ∧ (v'.full = [] ∨ (i, v'.head, v'.full) ∈ ps) := by
    intro p v ps h1 h2 p' v' e
    by_cases a : p' = p
    · subst a; obtain rfl := upd_some e; exact h2
    · exact (I.proc p' v' ((update_of_ne a ..).symm.trans e)).imp_right (·.imp_right (h1 ·))
  rcases x with y | o | ⟨j, n⟩
  · obtain ⟨μ, dt⟩ := I.det
    exact desk (.inl y) rfl .done { g.state i with desk := { (g.state i).desk with armed := (run, y) :: (g.state i).desk.armed } }
      b.posted g.shared (by rw [hc]; rfl) rfl (by simp only [padder]; rw [if_neg d, hd]; rfl) subset_rfl J.posted
      (fun _ _ _ y => y) (J.chain i) rfl ⟨μ, { dt with }⟩ I.proc (fun _ _ y => by cases y)
  · rcases take_cases' i run (g.state i).desk o with k | ⟨p, H, hs, k⟩ | ⟨p, p', v, k1, k⟩ | ⟨p, H, past, Y, k1, k⟩ |
      ⟨p, H, past, Y, rfl, k1, rfl, k⟩
    · exact desk (.inr o) rfl .refused (g.state i) b.posted g.shared
        (by rw [hc]; simp only [Sessions.Padder.act, k]; rfl) (by simp only [Sum.map_inr, k]; rfl)
        (by simp only [padder]; rw [if_neg d, hd]; simp only [k, Sum.map_inr]) subset_rfl J.posted (fun _ _ _ y => y) (J.chain i) rfl
        I.det I.proc (fun _ _ y => by cases y)
    · obtain ⟨μ, dt⟩ := I.det
      exact desk (.inr o) rfl _ { g.state i with
          desk := { (g.state i).desk with procs := update (g.state i).desk.procs p (some ⟨H, [], none⟩) }
          mem := update (g.state i).mem p P.fresh } b.posted g.shared
        (by rw [hc]; simp only [Sessions.Padder.act, k]; rfl) (by simp only [Sum.map_inr, k]; rfl)
        (by simp only [padder]; rw [if_neg d, hd]; simp only [k, Sum.map_inr]) subset_rfl J.posted (fun _ _ _ y => y) (J.chain i) rfl
        ⟨μ, dt.put (v := ⟨H, [], none⟩) (dt.zero H).1.symm (.inl rfl)⟩ (procs subset_rfl ⟨hs, .inl rfl⟩) (fun _ _ y => by cases y)
    · exact desk (.inr o) rfl _ { g.state i with
          desk := { (g.state i).desk with procs := update (g.state i).desk.procs p' (some v) }
          mem := update (g.state i).mem p' ((g.state i).mem p) } b.posted g.shared
        (by rw [hc]; simp only [Sessions.Padder.act, k]; rfl) (by simp only [Sum.map_inr, k]; rfl)
        (by simp only [padder]; rw [if_neg d, hd]; simp only [k, Sum.map_inr]) subset_rfl J.posted (fun _ _ _ y => y) (J.chain i) rfl
        (I.det.put k1 ⟨rfl, rfl⟩) (procs subset_rfl (I.proc p v k1)) (fun _ _ y => by cases y)
    · by_cases a : Astray lead (H, Y :: past)
      · exact idle rfl (by rw [hc]; simp only [Sessions.Padder.act, k]; rw [if_pos a]; rfl)
          (by simp only [padder]; rw [if_neg d, hd]; simp only [k]; rw [if_pos a]; rfl)
      have dt := I.det.put (p' := p) (v' := ⟨H, past, some Y⟩) k1 ⟨rfl, rfl⟩
      rw [update_eq_self] at dt
      refine desk (.inr o) rfl .done { g.state i with
          desk := { (g.state i).desk with procs := update (g.state i).desk.procs p (some ⟨H, past, some Y⟩) } }
        (insert (i, H, Y :: past) b.posted) (insert (i, H, Y :: past) g.shared) ?_ (by simp only [Sum.map_inr, k]; rfl)
        (by simp only [padder]; rw [if_neg d, hd]; simp only [k]; rw [if_neg a]) (Set.subset_insert _ _)
        (Set.insert_subset_insert J.posted) (fun j e n y => y.resolve_left fun y => e (Prod.mk.inj y).1)
        (fun H' Y' past' y => ?_) rfl dt (procs (Set.subset_insert _ _) ⟨(I.proc p _ k1).1, .inr (Set.mem_insert _ _)⟩) (fun _ _ y => by cases y)
      · rw [hc]; simp only [Sessions.Padder.act, k]
        have : {n | (i, n) ∈ insert (i, H, Y :: past) b.posted} = insert (H, Y :: past) {n | (i, n) ∈ b.posted} := by
          ext n; simp
        rw [if_neg a, this]; rfl
      · rcases y with y | y
        · cases y; exact ⟨(I.proc p _ k1).2.imp_right (Set.mem_insert_of_mem _), a⟩
        · exact (J.chain i H' Y' past' y).imp_left (·.imp_right (Set.mem_insert_of_mem _))
    · exact go_agree key f hq ht J hi k1 k
  · by_cases q : (i, n) ∈ b.posted
    swap
    · exact idle rfl (by simp only [Sessions.Padder.act]; rw [if_neg (by rw [hc]; exact q)]; rfl)
        (by simp only [padder]; rw [if_neg d, if_neg q]; rfl)
    have e : lawWith (top C key (ro ν) (fun _ => none) 2) (reads C key (i, some j) n) (t, X, s) =
        (rd (P.val T) (place C key i j n) t).map fun r => (r.1, r.2, X, s) := by
      unfold reads place
      by_cases a : j ∈ C
      · rw [dif_neg fun y : Hid C (i, some j) => y.2 j rfl a, if_pos (.inr a), Top.call, lawWith_call]
        simp only [top, host, PMF.map_comp]; rfl
      · rw [dif_pos (show Hid C (i, some j) from ⟨hi, fun _ y => by cases y; exact a⟩), if_neg (not_or.2 ⟨hi, a⟩), Top.call,
          lawWith_call]
        simp only [top, host, PMF.map_comp]; rfl
    rw [left_step key d']
    simp only [Rhs, under, padder, Sessions.Padder.act]
    rw [if_neg d, if_pos q, if_pos (by rw [hc]; exact q)]
    simp only [via_map, via_call, need, lawWith_map, e, PMF.map_comp]
    erw [law_fetch, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((rd_retab J.table (place C key i j n) (.inl (by simp [place]))).mono (fun r r' y => ?_) le_rfl le_rfl)
    exact ⟨by simp only [comp, y.1], (J.retab y.2.1 fun j' i' n' e => by
      obtain ⟨rfl, rfl⟩ : i = j' ∧ n = n' := ⟨(Prod.mk.inj (Prod.mk.inj e).1).1, (Prod.mk.inj (Prod.mk.inj e).2).2⟩
      exact q).alone⟩

theorem padded_keeps (i run x c) (s : (P.padded U K T lead tell).State) :
    Leaves (fun r => r.2.1.store = s.1.store) ((P.padded U K T lead tell).step i run x c s) := by
  refine leaves_via _ (Leaves.map _ (leaves_via _ ?_))
  rcases x with t | o | ⟨j, n⟩ <;> simp only [Sessions.Padder.act]
  all_goals repeat' split
  all_goals first | exact rfl | exact fun _ => rfl |
    (refine leaves_after _ fun _ => leaves_after _ fun _ => leaves_after _ fun _ => ?_; exact rfl)

variable (A : Adversary (P.padded U K T lead tell) α) (V : α → τ.Pub → Prog O RO Prop)
theorem padded_real (Φ : α → Log (P.padded U K T lead tell) → Prop) (win : Goal (P.padded U K T lead tell) α)
    (r : τ.Pub × (τ.Id → P.Store))
    (hw : ∀ a g, (fun i => (g.state i).1.store) = r.2 → win a g = (· ∧ Φ a g.log) <$> onOracles (V a g.log.pub))
    (s : Tab RO) :
    mean (lawWith (three P U K T (ro ν)) (((A (r.1, fun i => if i ∈ C then
      some (⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, ∅⟩, holds K key i) else none)).serve
      (Model.static f : Model (P.padded U K T lead tell)).answer ⟨⟨r.1, C.toList.map .corrupt⟩,
        fun i => (⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, ∅⟩, holds K key i), ()⟩) >>= fun x => win x.1 x.2)
      (fun _ => none, s)) (fun x => ind x.1) ≤
    val C key (ro ν) (fun t => some (key t)) 0 (entire C key A V Φ r) (fun _ => none, fun _ => none, s) := by
  rw [kept (S := P.padded U K T lead tell) _ (fun s => s.1.store) padded_keeps _ _ fun x => hw x.1 x.2]
  simp only [val, entire, mean_lawWith_seq, mean_lawWith_serve]
  refine (Coupled.exact (padded_agree C key f) _ ⟨rfl, by simp [Log.Corrupt], fun _ => rfl, rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩ _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans (by rw [one_mul, add_zero])
  rintro ⟨a, g, t, s⟩ ⟨a', ⟨w, c⟩, t', X', s'⟩ ⟨rfl, rfl, -, -, rfl, -⟩
  simp only [mean_lawWith_map, law_three, law_raised, mean_map, le_refl]
theorem padded_ideal (hq : ∀ H, U.quorum H ≤ #(U.signers H)) (ht : Tells tell)
    (Φ : α → Log (P.padded U K T lead tell) → Prop) (win : Goal (P.sealed U lead) α)
    (Ψ : α → Log (P.sealed U lead) → Prop) (r : τ.Pub × (τ.Id → P.Store))
    (hw : ∀ a g, (fun i => (g.state i).store) = r.2 → win a g = (· ∧ Ψ a g.log) <$> onOracles (V a g.log.pub))
    (hΦ : ∀ a w w', Loose w w' → (Budget (unpadded w) → Budget (unsealed w')) → Φ a w → Ψ a w')
    {s : Tab RO} {W : Tab (P.Wide U)} (h1 : ∀ o, W (.inl o) = s o) (h2 : ∀ z, W (.inr z) = none) :
    val C key (ro ν) (fun _ => none) 2 (entire C key A V Φ r) (fun _ => none, fun _ => none, s) ≤
    mean (lawWith (ro (wide ν P U)) ((((A (r.1, fun i => if i ∈ C then
      some (⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, ∅⟩, holds K key i) else none)).serve (padder C key)
      ⟨fun _ => ⟨[], fun _ => none⟩, [], ∅, fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩).serve
      (Model.static f : Model (P.sealed U lead)).answer ⟨⟨r.1, C.toList.map .corrupt⟩,
        fun i => ⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none, ∅⟩, ∅⟩) >>= fun x => win x.1.1 x.2) W)
      fun x => ind x.1 := by
  rw [kept (S := P.sealed U lead) _ Sessions.Sealer.store sealed_keeps _ _ fun x => hw x.1.1 x.2]
  simp only [val, entire, mean_lawWith_seq, mean_lawWith_serve]
  refine (Coupled.exact (Inv := Laced ν C) (pad_agree key f hq ht) _ ?_ _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _)
    ?_).trans (by rw [one_mul, add_zero])
  · exact ⟨h1, fun _ _ _ => h2 _, fun _ _ => rfl, fun _ _ _ => rfl, rfl, by simp [Log.Corrupt], by simp [Log.Corrupt],
      fun _ _ => ⟨by simp, rfl⟩, by simp [Log.Started], subset_rfl, by simp, by simp, fun i _ =>
        ⟨⟨fun _ => P.fresh, by constructor <;> simp⟩, by simp, by simp, by simp, by simp, by simp⟩, by simp,
      by simp [Log.Noted]⟩
  rintro ⟨a, ⟨w, c⟩, t, X, s⟩ ⟨a', b, g, W⟩ ⟨rfl, J⟩
  simp only [mean_lawWith_map, law_raised, mean_map, show g.log.pub = w.pub from J.pub]
  refine (back_run (ν := ν) _ J.tab _ _ (fun _ => ind_le_one _) fun r r' y => ind_mono fun z => ?_).trans
    (by rw [one_mul, add_zero])
  exact ⟨y.1 ▸ z.1, hΦ _ _ _ J.logs J.budget z.2⟩

theorem padded_le (hq : ∀ H, U.quorum H ≤ #(U.signers H)) (ht : Tells tell) {q q' : ℕ} (hA : Bounded A q q')
    (Z : α → Log (P.padded U K T lead tell) → (τ.Id → P.Store) → Prop)
    (Z' : α → Log (P.sealed U lead) → (τ.Id → P.Store) → Prop) {win win'}
    (hw : ∀ a g, win a g = (· ∧ Z a g.log fun i => (g.state i).1.store) <$> onOracles (V a g.log.pub))
    (hw' : ∀ a g, win' a g = (· ∧ Z' a g.log fun i => (g.state i).store) <$> onOracles (V a g.log.pub))
    (hZ : ∀ a w w' s, Loose w w' → Z a w s → Z' a w' s) :
    paddedAdv C (.static f) ν (withinPads win) A ≤
      (Model.static f).adv (.random (wide ν P U)) C (withinSeals win') (unpad C A) +
        (q / Fintype.card K + q' / Fintype.card T) := by
  have h2 := fun x => (hA x).2
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  unfold paddedAdv Model.adv
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) (by positivity) ?_
  refine ((mean_pure _ _).le.trans ?_).trans (add_le_add (Eq.ge (mean_pure _ _)) le_rfl)
  refine ((mean_lawWith_map ..).trans (mean_lawWith_serve ..)).le.trans ?_
  change mean (lawWith (three P U K T (ro ν)) _ _) (fun r => ind r.1) ≤ mean (lawWith (ro (wide ν P U)) _ _) _ + _
  simp only [Model.game, Model.play, bind_assoc, pure_bind, bind_map_left]
  refine ((mean_lawWith_seq ..).le.trans ?_).trans (add_le_add (mean_lawWith_seq ..).ge le_rfl)
  erw [law_three]
  rw [mean_map, ← mean_add_const]
  refine (back_run (ν := ν) P.setup (s := fun _ => none) (W := fun _ => none) (fun _ => rfl) _ _
    (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans (by rw [one_mul, add_zero])
  rintro ⟨r, s⟩ ⟨_, W⟩ ⟨⟨⟩, y1, y2⟩
  let Φ (a : α) (w : Log (P.padded U K T lead tell)) : Prop := Z a w r.2 ∧ Budget (unpadded w)
  let Ψ (a : α) (w : Log (P.sealed U lead)) : Prop := Z' a w r.2 ∧ Budget (unsealed w)
  have e1 : ∀ key : Slot τ → K, (fun i => Option.map (fun s : P.Sealer U =>
      ((⟨s.store, ⟨[], fun _ => none⟩, fun _ => P.fresh, ∅⟩ : P.Padder U), holds K key i))
      (if i ∈ C then some ⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none, ∅⟩ else none)) =
      fun i => if i ∈ C then some (⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, ∅⟩, holds K key i) else none := fun key =>
    funext fun i => by split_ifs <;> rfl
  simp only [unpad, serve_seq, serve_sample, serve_map, e1, bind_assoc, bind_map_left, mean_lawWith_sample_seq]
  calc _ ≤ _ := mean_mono _ fun key _ => padded_real key f A V Φ _ r (fun a g e => by
          simp only [withinPads, hw, e, bind_assoc, pure_bind, map_eq_pure_bind, Φ, and_assoc]) s
    _ ≤ _ := keys_le C A V Φ r (ro ν) hA _ s
    _ ≤ mean (unif (Slot τ → K)) (fun key => val C key (ro ν) (fun _ => none) 2 (entire C key A V Φ r)
          (fun _ => none, fun _ => none, s) + q' * (Fintype.card T : ℝ≥0∞)⁻¹) + q / Fintype.card K :=
        add_le_add (mean_mono _ fun key _ => (zero_le_one _ (X' := fun _ => none) fun _ _ _ => ⟨fun _ => rfl, fun _ =>
          ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩).trans (one_le_two
          (entire_calls C key A V Φ r _ _ (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ y => by cases y) (fun _ _ _ _ => rfl)
            (fun _ _ _ => rfl) h2)
          (entire_calls C key A V Φ r (fun _ => false) _ (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ y => by cases y)
            (fun _ _ _ y => by cases y) (fun i hi _ => by simp [strays, hi]) fun _ => Prog.Calls.none _ 0) _)) le_rfl
    _ ≤ _ := by
        rw [mean_add_const, add_assoc, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos hK,
          ENNReal.ofReal_div_of_pos hT]
        simp only [ENNReal.ofReal_natCast, div_eq_mul_inv]
        rw [add_comm (_ * _) (_ * _)]
        refine add_le_add (le_trans (mean_mono _ fun key _ => ?_) (mean_lawWith_sample_seq ..).ge) le_rfl
        exact padded_ideal key f A V hq ht Φ (withinSeals win') Ψ r (fun a g e => by
          simp only [withinSeals, hw', e, bind_assoc, pure_bind, map_eq_pure_bind, Ψ, and_assoc])
          (fun a w w' m B y => ⟨hZ _ _ _ _ m y.1, B y.2⟩) y1 y2

theorem unpad_calls (o₀ : Move (P.padded U K T lead tell) → Bool) (o : Move (P.sealed U lead) → Bool)
    (h1 : ∀ x, (o (.oracle (.inl x))).toNat ≤ (o₀ (.oracle (.inl x))).toNat) (h2 : ∀ c x, o (.ideal c x) = false)
    (h3 : ∀ i r n, o (.step i r (.inr (.inr n))) = false) (h4 : ∀ i r x y, (o (.step i r y)).toNat ≤ (o₀ (.step i r x)).toNat)
    {n} (h : ∀ x, (A x).Calls o₀ n) (x) : (unpad C A x).Calls o n := by
  have ft : ∀ {Z : Type} {V : Z → Type} (μ : (z : Z) → PMF (V z)) z t, ∀ m, (fetch (R := Move.Reply) μ z t).Calls o m := fun μ z t m => by
    unfold fetch; split
    exacts [trivial, fun _ => trivial]
  have op : ∀ i H l, (openTo (lead := lead) C i H l).Calls o 0 := fun i H l => by
    induction l with
    | nil => trivial
    | cons Y l ih =>
      refine Prog.Calls.bind (a := 0) (b := 0) ih fun _ => Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ =>
        ⟨by rw [h3]; rfl, fun r => by dsimp only [Prog.bind]; split <;> trivial⟩
      induction C.toList with
      | nil => trivial
      | cons j l ih => exact ⟨by rw [h2]; rfl, fun _ => ih.mono (Nat.zero_le _)⟩
  have op' : ∀ i H l m, (openTo (lead := lead) C i H l).Calls o m := fun i H l m => (op i H l).mono (Nat.zero_le _)
  refine fun key => Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x b => ?_) (h _) _).mono (by simp))
  rw [one_mul]
  rcases x with (x | ⟨z | ⟨i, k⟩, n⟩) | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact ⟨h1 x, fun _ => trivial⟩
  · exact (ft ..).map
  · simp only [padder]; split
    · refine (Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.serve (k := 0) (o := fun _ => false) (h := tagFetch C key i n)
        (fun j t => ft (fun z => P.val T z.1) (place C key j i n) t _) (Prog.Calls.none _ 0) _) fun _ => ?_).mono (Nat.zero_le _)
      repeat' split
      all_goals first | trivial | exact (ft ..).map | exact (op ..).map | exact fun _ => trivial
    · exact (ft ..).map
  · simp only [padder]
    repeat' split
    all_goals first | trivial | exact (ft ..).map | exact ⟨h4 .., fun _ => trivial⟩ |
      exact ⟨h4 .., fun _ => (op' ..).map⟩ | exact ⟨h4 .., fun _ => (op' ..).map.map⟩ | exact ⟨h4 .., fun _ _ => trivial⟩
  · trivial
  · exact x.elim

theorem padded_holds : Padded := by
  intro τ O RO P U K T _ _ _ _ _ _ _ lead tell f ν C q q' hq ht
  obtain ⟨g1, g2, g3⟩ := sealed_holds τ O RO P U lead f ν C
  have blind : ∀ {α : Type} (A : Adversary (P.padded U K T lead tell) α), Blind C (unpad C A) := fun A =>
    unpad_calls A (fun _ => false) _ (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
      fun _ => Prog.Calls.none _ 0
  refine ⟨fun A l hA => ?_, fun β secret A hA => le_trans (padded_le f A (fun _ _ => pure True) hq ht hA
    (fun a w s => (Model.static f).Protects w false a.1 ∧ secret s a.1 a.2)
    (fun a w s => (Model.static f).Protects w false a.1 ∧ secret s a.1 a.2) (fun a g => ?_) (fun a g => ?_)
    fun a w w' s m y => ⟨m.protects f y.1, y.2⟩) (add_le_add (g2 β secret _ (blind A)) le_rfl), fun α A n =>
    ⟨fun h => (g3 _ _).2 n (unpad_calls A _ _ (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ _ => Bool.toNat_le _) h), fun h => ((g3 _ _).1 n).2 (unpad_calls A _ _ (fun _ => le_rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl) h)⟩⟩
  · have key : ∀ (W : Log (P.padded U K T lead tell) → Forgery τ → Prop) (W' : Log (P.sealed U lead) → Forgery τ → Prop),
        (∀ w w' a, Loose w w' → W w a → W' w' a) →
        paddedAdv C (.static f) ν (withinPads ((Model.static f).forged l W)) A ≤
          (Model.static f).adv (.random (wide ν P U)) C (withinSeals ((Model.static f).forged l W')) (unpad C A) +
            (q / Fintype.card K + q' / Fintype.card T) := fun W W' hW =>
      padded_le f A (fun a pub => P.verify pub a.origin.key a.msg a.sig) hq ht hA
        (fun a w _ => (Model.static f).Protects w (strictAt l) a.origin ∧ W w a)
        (fun a w _ => (Model.static f).Protects w (strictAt l) a.origin ∧ W' w a)
        (fun a g => by simp only [Model.forged, Model.valid, bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
        (fun a g => by simp only [Model.forged, Model.valid, bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
        fun a w w' _ m y => ⟨m.protects f y.1, hW _ _ _ m y.2⟩
    obtain ⟨s1, s2, s3⟩ := g1 (unpad C A) l (blind A)
    refine ⟨le_trans (key _ (fun w => (Model.static f).New w w.Approved false l) ?_) (add_le_add s1 le_rfl), fun hl =>
      ⟨le_trans (key _ (fun w => (Model.static f).New w w.Answered true l) ?_) (add_le_add s2 le_rfl),
        le_trans (key _ (fun w a => ∀ y, (Model.static f).New w (w.Released y) true l a) ?_) (add_le_add s3 le_rfl)⟩⟩
    exacts [fun w w' a m => m.new f (fun _ _ => m.approved) (.inl rfl),
      fun w w' a m => m.new f (fun c r ⟨y, e⟩ => ⟨y, m.release e⟩) (.inr hl),
      fun w w' a m x y => m.new f (fun c r => m.release) (.inr hl) (x y)]
  all_goals exact congrArg Prog.ret (true_and _).symm
end Resets
