import Seed.Proof.SessionDigestsCouple
/-! # One call: the answers agree and the states stay matched -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y]
  {c : Code w Dg} {z : w.Draws Y} {z' : Draws w Dg Y} {e : Spare w Dg Y} {L : Finset (In w Dg)} {J : Finset Dg}
  {σ : w.State} {σ' : State w Dg} {st : Dict w Dg} {rule : w.Rule} {x : Call w Dg} {real : Bool}

theorem if_congr' {a b : Prop} {i : Decidable a} {j : Decidable b} {β : Type} {u v : β} (e : a ↔ b) :
    @ite _ a i u v = @ite _ b j u v := by
  by_cases h : a
  · rw [if_pos h, if_pos (e.1 h)]
  · rw [if_neg h, if_neg (mt e.2 h)]
/-- All that one call asks of the simulator's state before it and of the final dictionary. -/
structure Ready (c : Code w Dg) (z : w.Draws Y) (z' : Draws w Dg Y) (e : Spare w Dg Y) (L : Finset (In w Dg))
    (J : Finset Dg) (rule : w.Rule) (σ : w.State) (st : Dict w Dg) (x : Call w Dg) : Prop where
  scene : Scene c z'.hash z L J σ
  agrees : Agrees c L z e z'
  tame : Tame c z'.hash z (σ, st)
  subL : (note c z'.hash st x (postOf c z'.hash st z σ x)).L ⊆ L
  subJ : (note c z'.hash st x (postOf c z'.hash st z σ x)).J ⊆ J
  ids : IdsKnown z'.hash st.L st.J L
  next : ∀ π u m y, x = .round π u → Frame.out z σ π (upX c z'.hash st.L (w.attempt π) u) = some (m, y) →
    Covers c z'.hash z L J π m
  keeps : Keeps (bared rule) σ.book
  lt : ∀ s, p.f s < p.T s

variable (rd : Ready c z z' e L J rule σ st x) (mt : Match c z'.hash L σ' σ st)
include rd
theorem Ready.run {δ} (hδ : δ ∈ named z'.hash st x) : (upRun z'.hash st.L δ = none ∧ upRun z'.hash L δ = none) ∨
    ∃ r, upRun z'.hash st.L δ = some r ∧ .run r ∈ L ∧ z'.hash (.run r) = δ := by
  have := upRun_named rd.scene rd.subL rd.subJ hδ
  rcases a : upRun z'.hash st.L δ with _ | r
  · exact .inl ⟨rfl, this ▸ a⟩
  · exact .inr ⟨r, rfl, le_below.trans rd.subL (pick_some a).1, (pick_some a).2⟩
theorem Ready.low {a} (ha : a ∈ layer c z'.hash st x (postOf c z'.hash st z σ x) 0) : a ∈ L :=
  rd.subL (layer_sub (by omega) ha)
include mt
theorem Ready.out {π u} (hx : x = .round π u) :
    out z' σ' π u = dgOut c z'.hash (w.attempt π) (Frame.out z σ π (upX c z'.hash st.L (w.attempt π) u)) := by
  subst hx
  exact out_dg rd.scene mt rd.subL rd.subJ rd.ids rd.agrees rd.tame rfl fun m y => rd.next π u m y rfl
theorem value_eq {r} {β : Type} (f : ((v : V) → F → p.Pad v) → Option β) :
    ((σ'.record r).bind fun D => f (fun v j => value σ' r D v j)) =
      (σ.record r).bind fun D => f fun v j => Frame.value σ r D v j := by
  rw [mt.record]
  rcases hD : σ.record r with _ | D
  · rfl
  · simp only [Option.map_some, Option.bind_some, value, Frame.value, value_dg rd.scene mt hD]
theorem reply_eq : reply z' σ' real (step z' σ' rule x) x = hreply c st (bared rule) real z e σ x := by
  have ag := rd.agrees
  have bk : ∀ y : w.Call, ¬ Pads y →
      σ'.book.step rule y = bare (σ.book.step (bared rule) y) := fun y hy => by rw [mt.book, bare_step hy]
  cases x with
  | hash a => exact (congrFun ag.hash a).symm
  | hashKey δ v j a κ =>
    simp only [reply, hreply, ag.hash, HidesKey, mt.named, mt.book]
    rcases rd.run (δ := δ) (mem_singleton_self _) with ⟨h1, h2⟩ | ⟨r, h1, h2, rfl⟩
    · simp [h1, (ag.other δ h2).1]
    · simp only [h1, Option.mem_def, Option.some.injEq, exists_eq_left', Option.map_some, Option.getD_some,
          Frame.reply,
        (ag.known r h2).1.key]
      exact if_congr' Iff.rfl
  | hashPad δ v j a κ =>
    simp only [reply, hreply, ag.hash]
    rcases rd.run (δ := δ) (mem_singleton_self _) with ⟨h1, h2⟩ | ⟨r, h1, h2, rfl⟩
    · simp [h1, (ag.other δ h2).2.1]
    · simp [h1, (ag.known r h2).1.pad]
  | hashStream δ i j κ =>
    simp only [reply, hreply, ag.hash, HidesStream, mt.named, mt.book]
    rcases rd.run (δ := δ) (mem_singleton_self _) with ⟨h1, h2⟩ | ⟨r, h1, h2, rfl⟩
    · simp [h1, (ag.other δ h2).2.2.1]
    · simp only [h1, Option.mem_def, Option.some.injEq, exists_eq_left', Option.map_some, Option.getD_some,
          Frame.reply,
        (ag.known r h2).1.stream, answer_iff rd.scene mt h2]
      exact if_congr' Iff.rfl
  | hashWeigh δ i hd =>
    simp only [reply, hreply, ag.hash]
    rcases rd.run (δ := δ) (mem_insert_self _ _) with ⟨h1, h2⟩ | ⟨r, h1, h2, rfl⟩
    · simp [h1, (ag.other δ h2).2.2.2.1]
    · rw [h1, (ag.known r h2).2.2]
      split_ifs with h3
      · simp only [Option.filter_some, h3, decide_true, if_true, Option.map_some, Option.getD_some]
        rw [eq_comm, upHdr_congr (h' := z'.hash) (L' := L) fun j hj => ⟨rfl, pick_stable rd.scene.clear
              (le_below.trans rd.subL)
            rd.subJ (known_named (mem_insert_of_mem (by rw [h1]; exact mem_image_of_mem _ hj)))⟩]
      · simp [Option.filter_some, h3]
  | hashSeed δ u y =>
    simp only [reply, hreply, ag.hash]
    rcases rd.run (δ := δ) (mem_singleton_self _) with ⟨h1, h2⟩ | ⟨r, h1, h2, rfl⟩
    · simp [h1, (ag.other δ h2).2.2.2.2]
    · simp [h1, (ag.known r h2).2.1]
  | corrupt => rfl
  | erase => rfl
  | fix => rfl
  | coins r i => simp only [reply, hreply, Frame.reply, mt.book, ag.coins.1, ag.coins.2]; rfl
  | memory π =>
    simp only [reply, hreply, Frame.reply, mt.book, mt.mem, ag.hash]
    by_cases a : π ∈ σ.book.exposed <;> simp [bare, a]
  | carry π => simp only [reply, hreply, Frame.reply, mt.book, mt.mem, carry_dg (z := z)]; rfl
  | standing r j => simp only [reply, hreply, Frame.reply, mt.book, kept, mt.mem, carry_dg (z := z)]; rfl
  | bared π => simp only [reply, hreply, Frame.reply, mt.book]; rfl
  | round π u =>
    simp only [reply, hreply, postOf, rd.out mt rfl, ag.hash, dgOut, Option.map_map]
    rfl
  | vote r v j a u =>
    have hr : .run r ∈ L := rd.low (mem_singleton_self _)
    simp only [reply, hreply, Frame.reply, step, Frame.step, bk (.vote r v j a u) id, derived, Frame.derived,
          (ag.known r hr).1.key]
    rfl
  | tail r v =>
    simp only [reply, hreply, Frame.reply, step, Frame.step, bk (.tail r v) id]
    exact value_eq rd mt fun f => if (r, v) ∈ (σ.book.step (bared rule) (.tail r v)).tails then some (f v 0).2 else
          none
  | testSeed r u =>
    have hr : .run r ∈ L := rd.low (mem_singleton_self _)
    simp only [reply, hreply, Frame.reply, step, Frame.step, bk (.testSeed r u) id, (ag.known r hr).2.1, ag.fresh.1]
    exact value_eq rd mt fun f => if (r, u) ∈ (σ.book.step (bared rule) (.testSeed r u)).seedTests then
      some (if real then z.seed r u (f (p.row u) 0).1 else z.freshSeed r u) else none
  | testTail r v =>
    simp only [reply, hreply, Frame.reply, step, Frame.step, bk (.testTail r v) id, ag.fresh.2]
    exact value_eq rd mt fun f => if (r, v) ∈ (σ.book.step (bared rule) (.testTail r v)).tailTests then
      some (if real then (f v 0).2 else z.freshTail r v) else none
  | tailPoint r j =>
    simp only [reply, hreply, Frame.reply, mt.record, mt.book]
    rcases hD : σ.record r with _ | D
    · rfl
    · simp only [Option.map_some, Option.bind_some, value_dg rd.scene mt hD]
      rfl

omit rd in
theorem Match.keep {st' : Dict w Dg} (a : ∀ r, .run r ∈ st'.L ↔ .run r ∈ st.L) : Match c z'.hash L σ' σ st' :=
  { mt with named := mt.named.trans (upRun_same fun r => (a r).symm) }
omit rd in
theorem Match.moved {st' : Dict w Dg} {y : w.Call} (hy : ¬ Pads y) {n}
    (hn : n = upRun z'.hash st'.L) : Match c z'.hash L { σ' with book := σ'.book.step rule y, named := n }
      { σ with book := σ.book.step (bared rule) y } st' :=
  { mt with
    book := by rw [mt.book, bare_step hy]
    named := hn
    asked := fun r hr u hu => (le_book (σ := σ) (rule := bared rule) y).asked (mt.asked r hr u hu) }
theorem step_match : Match c z'.hash L (step z' σ' rule x) (hstep c (bared rule) z e x (σ, st)).1
    (hstep c (bared rule) z e x (σ, st)).2 := by
  have runs : ∀ r, .run r ∈ (note c z'.hash st x (postOf c z'.hash st z σ x)).L ↔ _ := fun r => low_note trivial
  have still : ∀ o : Option w.Call, (∀ y ∈ o, Frame.step z σ (bared rule) y = σ) →
      (o.map (Frame.step z σ (bared rule))).getD σ = σ := fun o a => by
    cases o with
    | none => rfl
    | some y => exact a y rfl
  unfold hstep
  rw [rd.agrees.hash]
  cases x with
  | hash a =>
    cases a with
    | run r => exact { mt with named := name_eq rd.scene mt rd.subL fun r' => by simp [runs, layer, low] }
    | _ => exact mt.keep fun r => by simp [runs, layer, low]
  | hashKey δ v j a κ =>
    rw [still _ fun y hy => by obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 hy; exact step_still rfl nofun nofun]
    exact mt.keep fun r => by simp [runs, layer, low]
  | hashStream δ i j κ =>
    rw [still _ fun y hy => by obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 hy; exact step_still rfl nofun nofun]
    exact mt.keep fun r => by simp [runs, layer, low]
  | hashWeigh δ i hd =>
    rw [still _ fun y hy => by obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 hy; exact step_still rfl nofun nofun]
    exact mt.keep fun r => by simp [runs, layer, low]
  | hashSeed δ u y =>
    rw [still _ fun y hy => by obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 hy; exact step_still rfl nofun nofun]
    exact mt.keep fun r => by simp [runs, layer, low]
  | coins r i =>
    rw [still _ fun y hy => by cases hy; exact step_still rfl nofun nofun]
    exact mt.keep fun r => by simp [runs, layer, low]
  | memory π =>
    rw [still _ fun y hy => by cases hy; exact step_still rfl nofun nofun]
    exact mt.keep fun r => by simp [runs, layer, low]
  | carry π =>
    rw [still _ fun y hy => by cases hy; exact step_still rfl nofun nofun]
    exact mt.keep fun r => by simp [runs, layer, low]
  | tailPoint r j =>
    rw [still _ fun y hy => by cases hy; exact step_still rfl nofun nofun]
    exact mt.keep fun r => by simp [runs, layer, low]
  | standing r j =>
    rw [still _ fun y hy => by cases hy; exact step_still rfl nofun nofun]
    exact mt.keep fun r => by simp [runs, layer, low]
  | bared π =>
    rw [still _ fun y hy => by cases hy; exact step_still rfl nofun nofun]
    exact mt.keep fun r => by simp [runs, layer, low]
  | hashPad δ v j a κ =>
    have kp := mt.keep (st' := note c z'.hash st (.hashPad δ v j a κ) none) fun r => (runs r).trans (by simp [layer,
          low])
    rcases rd.run (δ := δ) (mem_singleton_self _) with ⟨h1, h2⟩ | ⟨r, h1, h2, rfl⟩
    · simp only [lift, h1, Option.map_none, Option.getD_none]
      refine { kp with asked := fun r hr y hy => (mem_insert.1 hy).elim (fun b => ?_) (mt.asked r hr y) }
      exact absurd (congrArg Prod.fst b) (pick_none.1 h2 r hr)
    · simp only [lift, h1, Option.map_some, Option.getD_some, step_pad rd.keeps]
      refine { kp with asked := fun r' hr y hy => (mem_insert.1 hy).elim (fun b => ?_) fun b =>
        mem_insert_of_mem (mt.asked r' hr y b) }
      obtain ⟨b1, rfl⟩ := Prod.mk.inj b
      rw [rd.scene.run_inj hr h2 b1]
      exact mem_insert_self _ _
  | corrupt a => exact mt.moved id (mt.named.trans (upRun_same fun r => by simp [runs, layer, low]))
  | erase π b => exact mt.moved id (mt.named.trans (upRun_same fun r => by simp [runs, layer, low]))
  | tail r v => exact mt.moved id (mt.named.trans (upRun_same fun r => by simp [runs, layer, low]))
  | testTail r v => exact mt.moved id (mt.named.trans (upRun_same fun r => by simp [runs, layer, low]))
  | vote r v j a u => exact mt.moved id (name_eq rd.scene mt rd.subL fun r' => by simp [runs, layer, low])
  | testSeed r u => exact mt.moved id (name_eq rd.scene mt rd.subL fun r' => by simp [runs, layer, low])
  | fix t =>
    have kp := mt.keep (st' := note c z'.hash st (.fix t) none) fun r => (runs r).trans (by simp [layer, low])
    have ht : .root t ∈ L := rd.low (mem_singleton_self _)
    rcases rd.run (δ := t.run) (mem_singleton_self _) with ⟨h1, h2⟩ | ⟨r, h1, h2, h3⟩
    · simp only [lift, h1, Option.map_none, Option.getD_none, step]
      split_ifs with h4
      swap
      · exact kp
      refine { kp with fixed := fun t' ht' => (List.mem_cons.1 ht').elim (fun b => ?_) (mt.fixed t') }
      have h5 := of_decide_eq_true (Prod.mk.inj b).2.symm
      obtain ⟨j, j1, j2⟩ := exists_mem_notMem_of_card_lt_card (h5.trans_lt ((rd.lt _).trans_le h4))
      obtain ⟨j3, j4 | ⟨ρ, -, -, j4⟩⟩ := (mem_filter.1 j1).2
      · exact absurd (mem_filter.2 ⟨j3, j4⟩) j2
      · obtain ⟨t₀, -, rfl, j5⟩ := (show_iff rd.scene mt ht).1 j4
        exact absurd rfl (pick_none.1 h2 _ j5)
    · have up : t = dgT z'.hash { t with run := r } := by rw [dgT]; simp only [h3]
      have sg : ∀ j, Signed σ' t.s j (.show (z'.hash (.root t))) ↔ Frame.Signed σ t.s j (.show { t with run := r }) :=
        fun j => by
          unfold Signed Frame.Signed
          rw [mt.book]
          refine and_congr_right fun _ => or_congr_right (exists_congr fun ρ => and_congr_right fun _ =>
            and_congr_right fun _ => (show_iff rd.scene mt ht).trans ⟨fun ⟨t₀, a, b, d⟩ => ?_, fun a => ⟨_, a, up,
                  h2⟩⟩)
          subst b
          rw [rd.scene.run_inj h2 d h3]
          exact a
      simp only [lift, h1, Option.map_some, Option.getD_some, step, Frame.step, sg, mt.book]
      split_ifs
      swap
      · exact kp
      refine { kp with book := rfl, fixed := fun t' ht' => (List.mem_cons.1 ht').elim (fun b => ?_) fun b =>
        (mt.fixed t' b).imp fun _ a => ⟨List.mem_cons_of_mem _ a.1, a.2⟩ }
      obtain ⟨rfl, b⟩ := Prod.mk.inj b
      exact ⟨_, List.mem_cons.2 (.inl (Prod.ext rfl b)), up, h2⟩
  | round π u =>
    have hR : st.R π = _ := rd.tame.run π
    simp only [layer, run_low] at runs
    simp only [lift, Option.map_some, Option.getD_some, step, Frame.step, rd.out mt rfl]
    simp only [postOf] at runs ⊢
    rcases ho : Frame.out z σ π (upX c z'.hash st.L (w.attempt π) u) with _ | ⟨m, y⟩
    · rw [ho] at runs
      refine mt.keep fun r => (runs r).trans (or_iff_left_of_imp fun a => ?_)
      change st.R π = _ at a
      rw [hR] at a
      split_ifs at a with h2
      cases a
      exact ((rd.tame.mem π).run h2).1
    · have sub := rd.subL
      simp only [postOf] at sub
      rw [ho] at runs sub
      simp only [Option.map_some, runAfter_eq hR (out_round ho)] at runs
      have lt := (round_ext (out_round ho)).2
      refine ⟨mt.book, fun ρ => ?_, congrArg (List.cons _) mt.log, fun r => ?_, ?_, mt.asked, mt.fixed⟩
      · by_cases a : ρ = π
        · subst a; simp only [dgOut, Option.map_some, Function.update_self]
        · simp only [dgOut, Option.map_some, Function.update_of_ne a, mt.mem]
      · simp only [dgOut, Option.map_some, mt.record, Option.map_eq_none_iff]
        by_cases a : m.passed ∧ r = (w.attempt π, m.joins) ∧ σ.record r = none
        · rw [if_pos a]
          refine (if_pos a).trans ?_
          rw [a.2.1]; rfl
        · rw [if_neg a]; exact if_neg a
      · change (if m.last = some .join then σ'.named else name z' σ' (w.attempt π, m.joins)) = _
        split_ifs with a
        · exact mt.named.trans (upRun_same fun r => by simp [runs, Member.rank, a, Step.rank])
        · have h2 : 2 ≤ m.rank := by
            revert lt a
            unfold Member.rank
            rcases m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [Step.rank]
          exact name_eq rd.scene mt sub fun r => by simp [runs, h2, eq_comm]
end Seed.Session.Real
