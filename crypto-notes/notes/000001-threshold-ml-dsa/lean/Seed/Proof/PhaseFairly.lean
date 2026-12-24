import Seed.Proof.PhaseFair
/-! # Fairness holds on each path -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}

variable {j : F} {m : Member F w.τ}
/-- σ' is later, and keeps the board. -/
structure Later (σ σ' : w.State) : Prop where
  le : σ.Le σ'
  late : ¬ σ'.late → ¬ σ.late
  keep : ∀ n s, (σ.board n s).isSome → σ'.board n s = σ.board n s
theorem Later.bv (h : Later σ σ') {n s} (a : (σ.board n s).isSome) : bv σ' n s = bv σ n s := by
  funext i
  unfold Game.bv
  rw [h.keep n s a]
theorem Later.some (h : Later σ σ') {n s} (a : (σ.board n s).isSome) : (σ'.board n s).isSome := h.keep n s a ▸ a
theorem FairM.mono (h : Later σ σ') (a : FairM z σ j m) : FairM z σ' j m :=
  { a with
    twice := a.twice.trans h.le.exposed
    named := fun y e => (a.named y e).trans h.le.exposed
    out := fun e => (a.out e).trans (union_subset_union_right h.le.exposed)
    held := fun t l => a.held t (h.late l)
    joined := fun t l => a.joined t (h.late l)
    why0 := fun t l => a.why0 t (h.late l)
    back := fun t l => a.back t (h.late l)
    allin := fun t l => a.allin t (h.late l)
    cur := fun t l s e d i b c => by
      have := a.cur t (h.late l) s e d i b c
      rwa [h.bv (Option.isSome_of_mem (Option.bind_eq_some_iff.1 this).choose_spec.1)]
    proc := fun t l s p => let ⟨b, c⟩ := a.proc t (h.late l) s p; ⟨h.some b, by rw [h.bv b]; exact c⟩
    why := fun t l => a.why t (h.late l)
    blamed := fun t l y e => let ⟨b, c⟩ := a.blamed t (h.late l) y e
      ⟨fun d => b ((card_le_card (union_subset_union_right h.le.corrupt)).trans d), c.trans h.le.corrupt⟩
    left := fun t l => let ⟨b, c⟩ := a.left t (h.late l)
      ⟨b.trans (union_subset_union_right h.le.corrupt),
        fun d => c ((card_le_card (union_subset_union_right h.le.corrupt)).trans d)⟩ }
theorem Why.mono (h : Later σ σ') {n} (a : Why σ n) : Why σ' n := by
  obtain ⟨a0, a | ⟨a1, a2, r, rfl, a3, a4⟩ | ⟨a1, a2⟩⟩ := a
  · exact ⟨h.some a0, .inl (by rw [h.bv a0]; exact a)⟩
  · refine ⟨h.some a0, .inr (.inl ⟨h.some a1, h.some a2, r, rfl, by rw [h.bv a0]; exact a3, ?_⟩)⟩
    unfold AllIn at a4 ⊢
    rw [h.bv a1, h.bv a2]
    exact a4
  · exact ⟨h.some a0, .inr (.inr ⟨h.some a1, by rw [h.bv a1]; exact a2⟩)⟩
/-- What holds of old posts stays, so new posts, the moved member and new boards are left to show. -/
theorem Fair.next (h : Fair z σ) (hl : Later σ σ') (hm : ∀ i, σ'.mem i = σ.mem i ∨ FairM z σ' i (σ'.mem i))
    (hb : ¬ σ'.late → ∀ n s, s ≠ .decide → σ'.board n s = σ.board n s ∨ ∀ i ∈ w.act n, i ∉ σ'.corrupt → (bv σ' n s
        i).isSome)
    (new : ∀ u ∈ σ'.log, u ∈ σ.log ∨ (¬ σ'.late → (w.base.timely → ∀ n, u.2 = (.name n, .decide none) → Why σ' n) ∧
      (∀ r y, u.2 = (.run r, .state y) → (σ'.board r.1 .deal).isSome ∧
        ∀ i ∈ w.act r.1, ∀ d, bv σ' r.1 .deal i = some (.deal d) → ∃ b, y i = some (b, (r, i, d))) ∧
      ∀ c y, u.2 = (.counted c, .gather y) → (σ'.board c.1.1 .spread).isSome ∧
        ∀ hs : F → Option (F → w.τ.SliceD), (∀ i ∉ w.act c.1.1, hs i = none) →
          (∀ i ∈ w.act c.1.1, ∃ u, hs i = some u ∧ bv σ' c.1.1 .spread i = some (.spread u)) →
            ∃ u, y = some ((c, hs), u))) : Fair z σ' := by
  refine ⟨fun i => (hm i).elim (fun e => e ▸ (h.mem i).mono hl) id, fun l n s d a i hi hc => ?_,
    fun t l i n a => (new _ a).elim (fun a => (h.voids t (hl.late l) i n a).mono hl) fun a => (a l).1 t n rfl,
    fun l i r y a => (new _ a).elim (fun a => ?_) fun a => (a l).2.1 r y rfl,
    fun l i c y a => (new _ a).elim (fun a => ?_) fun a => (a l).2.2 c y rfl⟩
  · refine (hb l n s d).elim (fun e => ?_) fun e => e i hi hc
    rw [hl.bv (e ▸ a)]
    exact h.full (hl.late l) n s d (e ▸ a) i hi fun b => hc (hl.le.corrupt b)
  · obtain ⟨b, c⟩ := h.states (hl.late l) i r y a
    exact ⟨hl.some b, by rw [hl.bv b]; exact c⟩
  · obtain ⟨b, c⟩ := h.gathers (hl.late l) i c y a
    exact ⟨hl.some b, by rw [hl.bv b]; exact c⟩

theorem fair_noted (h : Inv z σ) (hg : Good z σ j m) (hf : FairM z σ j m) (hl : Later σ σ') {X : Inbox F w.τ}
    (hX : Signs σ X) (now : ¬ σ'.late → ∀ t, m.last = some t → t ≠ .decide → ∀ i,
      bv σ' (nameOf w.plan m) t i = ((view w.plan m X).1 t i).map (·.1)) :
    FairM z σ' j (noted w.plan m X) ∧ (w.base.timely → ¬ σ'.late → ∀ t, m.last = some t → t.noted → t ≠ .decide →
      ∀ i ∈ active w.plan m, (noted w.plan m X).body t i = ((view w.plan m X).1 t i).map (·.1)) := by
  have f' := hf.mono hl
  have rk : ∀ t, m.last = some t → m.rank = t.rank := fun t hl => by rw [Member.rank, hl]; rfl
  have en : ∀ t, m.last = some t → t.noted → noted w.plan m X = note w.plan m X (context w.plan m t) t :=
    fun t a b => by simp only [noted, a, if_pos b]
  have en' : (∃ t, m.last = some t ∧ t.noted) ∨ noted w.plan m X = m := by
    unfold noted
    split
    · split_ifs
      · exact .inl ⟨_, ‹_›, ‹_›⟩
      · exact .inr rfl
    · exact .inr rfl
  have N : w.base.timely → ¬ σ'.late → ∀ t, m.last = some t → t.noted → t ≠ .decide →
      ∀ i ∈ active w.plan m, (noted w.plan m X).body t i = ((view w.plan m X).1 t i).map (·.1) :=
    fun a l t e b d i hi => by
    rw [en t e b, Member.body, note_now hi]
    cases e' : m.seen t i with
    | none => exact Option.map_map ..
    | some u => exact (f'.cur a l t e d i u.2 (by rw [Member.body, e']; rfl)).symm.trans (now l t e d i)
  have tw : (noted w.plan m X).twice ⊆ σ.exposed ∧ (noted w.plan m X).twice ⊆ active w.plan (noted w.plan m X) := by
    rcases en' with ⟨t, a, b⟩ | e
    · rw [en t a b]; exact twice_note h hg hX (hg.seenIn a b) ⟨hf.twice, hf.among⟩
    · rw [e]; exact ⟨hf.twice, hf.among⟩
  have cx : w.base.timely → ∀ s i c b, (noted w.plan m X).seen s i = some (c, b) → c = context w.plan m s :=
    fun a s i c b e => by
      rcases en' with ⟨t, a1, a2⟩ | e'
      · rw [en t a1 a2] at e
        rcases note_seen e with e | ⟨rfl, -, -, u, -, e⟩
        · exact hf.ctx a s i c b e
        · exact congrArg Prod.fst e
      · exact hf.ctx a s i c b (e' ▸ e)
  have cu : w.base.timely → ¬ σ'.late → ∀ s, m.last = some s → s ≠ .decide → ∀ i b, (noted w.plan m X).body s i = some
      b →
      bv σ' (nameOf w.plan m) s i = some b := fun a l s e d i b c => by
    rcases en' with ⟨t, a1, a2⟩ | e'
    · cases e.symm.trans a1
      obtain ⟨⟨c', b'⟩, c1, -⟩ := Option.map_eq_some_iff.1 c
      have hi := ((hg.noted hX).seen _ _ _ _ c1).2.2.1
      rw [noted_amends X] at hi
      rw [now l s e d i, ← N a l s e a2 d i hi, c]
    · exact f'.cur a l s e d i b (e' ▸ c)
  have ot : ∀ u : Step, u.rank ≠ m.rank → (noted w.plan m X).body u = m.body u := fun u a => funext fun i => by
    rw [Member.body, noted_other fun e => a (rk u e).symm]; rfl
  have br : w.base.timely → ∀ s, s = .spread ∨ s = .gather → ∀ i, ((noted w.plan m X).seen s i).isSome →
      m.values.isSome := fun a s hs i e => by
    by_cases c : m.last = some s
    · rcases hs with rfl | rfl <;> exact hg.spread' (by rw [rk _ c]; decide) (by rw [rk _ c]; decide)
    · exact hf.bare a s hs i (noted_other (X := X) c ▸ e)
  refine ⟨?_, N⟩
  have am := noted_amends (q := w.plan) (m := m) X
  rw [am] at tw cx cu ot br ⊢
  generalize (noted w.plan m X).seen = S at tw cx cu ot br ⊢
  generalize (noted w.plan m X).twice = T at tw cx cu ot br ⊢
  refine ⟨tw.1.trans hl.le.exposed, f'.named, f'.out, fun a l r => ?_, fun a l r => ?_, fun a l r r' => ?_, f'.back,
    fun a l s p => ?_, fun a l r r' v => ?_, f'.blamed, tw.2, f'.first, f'.left, cu, cx, fun a l v => ?_, br⟩
  · rw [ot .deal (by change 3 ≤ m.rank at r; change 2 ≠ _; omega)]
    exact f'.held a l r
  · rw [ot .join fun e => by rw [show _ = none from hg.fresh e.ge] at r; cases r]
    exact f'.joined a l r
  · rw [ot .join (by change 2 ≤ m.rank at r'; change 1 ≠ _; omega)]
    exact f'.why0 a l r r'
  · rw [ot s p.2.1.ne]
    exact f'.proc a l s p
  · have := f'.why a l r r' v
    change 4 ≤ m.rank at r'
    unfold AllIn at this ⊢
    rwa [ot .deal (by change 2 ≠ _; omega), ot .state (by change 3 ≠ _; omega)]
  · have := f'.allin a l v
    have r' := (hg.spread v).1
    unfold AllIn at this ⊢
    rwa [ot .deal (by change 2 ≠ _; omega), ot .state (by change 3 ≠ _; omega)]

theorem fair_move (h : Inv z σ) (hg : Good z σ j m) (f' : FairM z σ' j m) (hj : j ∉ σ.exposed)
    {x : Step → F → Option (Got F w.τ)} (hx : Heard σ m x) {n s b ps sl}
    (hm : Move w.plan (raw z) (env0 z j) m x n s b ps sl)
    (nn : w.base.timely → ¬ σ'.late → ∀ t, m.last = some t → t.noted → t ≠ .decide → ∀ i ∈ active w.plan m,
      m.body t i = (x t i).map (·.1))
    (now : ¬ σ'.late → ∀ t, m.last = some t → t ≠ .decide →
      σ'.board (nameOf w.plan m) t = some (fun i => (x t i).map (·.1)) ∧
      (∀ i ∈ active w.plan m \ σ.corrupt, (x t i).isSome) ∧ ∀ i a, x t i = some a →
        (∀ d, a.1 = .deal d → a.2.1 = d.1 j) ∧ ∀ c, a.1 = .spread c → a.2.2 = c j) :
    FairM z σ' j { n with last := some s } := by
  obtain ⟨b1, b2, -, b4, b5⟩ := hm.basic
  obtain ⟨n1, n2⟩ := hm.seen
  obtain ⟨s1, s2, s3⟩ := hm.same
  have bd : Member.body { n with last := some s } = m.body := by funext u i; rw [Member.body, Member.body, ← n1]
  have act : active w.plan n = active w.plan m := by unfold active; rw [b2]
  have nm : nameOf w.plan n = nameOf w.plan m := by unfold nameOf; rw [b1, b2]
  have rk : ∀ t, m.last = some t → m.rank = t.rank := fun t hl => by rw [Member.rank, hl]; rfl
  have run : m.last ≠ some .join → runOf w.plan n = runOf w.plan m := fun a => by
    unfold runOf frameOf; rw [nm, act, s2 a]
  have held : w.base.timely → ¬ σ'.late → ∀ i d, m.last ≠ some .join ∨ s ≠ .deal →
      (m.body .deal i = some (.deal d) ↔ n.held i = some d) := fun t l i d c0 => by
    by_cases c : m.last = some .deal
    · obtain ⟨rfl, -⟩ := hm.ofDeal c t
      refine ⟨fun a => ?_, fun a => ?_⟩
      · obtain ⟨⟨c', b'⟩, a1, -⟩ := Option.map_eq_some_iff.1 a
        have hi := (hg.seen _ _ _ _ a1).2.2.1
        obtain ⟨u, e1, e2⟩ := Option.map_eq_some_iff.1 ((nn t l _ c rfl nofun i hi).symm.trans a)
        obtain ⟨r, e3, e4, -⟩ := receive_of' (H := raw z) (e := env0 z j) hi e1 e2
        exact Option.map_eq_some_iff.2 ⟨r, e3, e4⟩
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 a
        obtain ⟨hi, u, v, e, -⟩ := receive_eq hr
        exact (nn t l _ c rfl nofun i hi).trans (by rw [e]; rfl)
    · rw [(s1 c).1]
      by_cases r : 3 ≤ m.rank
      · exact f'.held t l r i d
      · rw [(hg.fresh' (.inr (by omega))).1]
        refine ⟨fun a => ?_, nofun⟩
        obtain ⟨⟨c', b'⟩, a1, -⟩ := Option.map_eq_some_iff.1 a
        have := (hg.seen _ _ _ _ a1).2.1
        cases e : m.last with
        | none => rw [Member.rank, e] at this; cases this
        | some u =>
          rw [rk _ e] at this r
          cases u <;> first | exact absurd e c | exact absurd this (by decide) | exact absurd (by decide) r
  have back : w.base.timely → ¬ σ'.late → ∀ i d, n.held i = some d → n.shares i = acc z (runOf w.plan n) i j d :=
    fun t l i d a => by
    by_cases c : m.last = some .deal
    · obtain ⟨rfl, -⟩ := hm.ofDeal c t
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 a
      obtain ⟨hi, u, v, e, -⟩ := receive_eq hr
      obtain ⟨r', e1, -, e2⟩ := receive_of (H := raw z) (e := env0 z j) hi e
      cases (show some r = some r' from hr.symm.trans e1)
      exact (congrArg (·.bind (·.2.1)) hr).trans
        (acc_receive (m := m) e1 (e2 (((now l _ c nofun).2.2 i _ e).1 _ rfl))).symm
    · rw [(s1 c).1] at a
      by_cases c' : m.last = some .join
      · rw [(hg.fresh' (.inr (by rw [rk _ c']; decide))).1] at a; cases a
      · rw [(s1 c).2, run c']; exact f'.back t l i d a
  refine ⟨n2 ▸ f'.twice, fun y e => f'.named y (b5 ▸ e), fun t => b2 ▸ f'.out t, fun t l r i d => ?_,
    fun t l a i hi => ?_, fun t l a r => ?_, back, fun t l u p => ?_, fun t l a r v all => ?_,
    fun t l y e => f'.blamed t l y (b5 ▸ e), ?_, b2 ▸ f'.first,
    fun t l => by change n.out ⊆ _ ∧ (_ → n.batch.val ≤ #(n.out \ _)); rw [b1, b2]; exact f'.left t l,
    fun t l u e _ i c a => ?_, fun t u i c v a => ?_, fun t l v => ?_, fun t u hu i a => ?_⟩
  · rw [bd]
    exact held t l i d (.inr fun e => by subst e; exact absurd r (show ¬ 3 ≤ 2 by decide))
  · rw [bd]
    by_cases c : m.last = some .join
    · rcases hm.ofJoin c t with ⟨rfl, -⟩ | ⟨rfl, e, -⟩
      · rw [show n.joins = none from hg.fresh (by rw [rk _ c]; decide)] at a; cases a
      · obtain ⟨ek, hk⟩ := Option.ne_none_iff_exists'.1 (e i hi)
        obtain ⟨-, u, e1⟩ := joinsIn_eq hk
        refine (nn t l _ c rfl nofun i hi).trans ?_
        change _ = (joinsIn w.plan m _ i).map _
        rw [e1, hk]; rfl
    · change _ = ((runOf w.plan n).2 i).map _
      rw [run c]
      exact f'.joined t l (s2 c ▸ a) i (act ▸ hi)
  · rw [bd]
    change ∃ i ∈ active w.plan n, _
    rw [act]
    by_cases c : m.last = some .join
    · rcases hm.ofJoin c t with ⟨-, i, hi, e⟩ | ⟨rfl, -⟩
      · refine ⟨i, hi, fun ek a => ?_⟩
        obtain ⟨⟨u, v⟩, e1, rfl⟩ := Option.map_eq_some_iff.1 ((nn t l _ c rfl nofun i hi).symm.trans a)
        unfold joinsIn at e
        rw [if_pos hi, e1] at e
        cases e
      · cases a
    · refine f'.why0 t l (s2 c ▸ a) ?_
      cases e : m.last with
      | none => rw [hm.ofNone e] at r; exact absurd r (show ¬ 2 ≤ 1 by decide)
      | some u => rw [rk _ e]; cases u <;> first | decide | exact absurd e c
  · rw [bd]
    change (σ'.board (nameOf w.plan n) u).isSome ∧ ∀ i ∈ active w.plan n, _ = bv σ' (nameOf w.plan n) u i
    rw [nm, act]
    rcases hm.proc t hg.ranks p with e | ⟨p', e⟩
    · have : u.noted := by have := p.1; cases u <;> first | rfl | exact absurd this (by decide)
      have d : u ≠ .decide := by rintro rfl; exact absurd p.1 (by decide)
      exact ⟨by rw [(now l u e d).1]; rfl, fun i hi => by rw [nn t l u e this d i hi, bv, (now l u e d).1]; rfl⟩
    · exact f'.proc t l u p'
  · rw [bd] at all
    by_cases c : m.last = some .state
    · rcases hm.ofState c t with e | ⟨rfl, e⟩
      · rw [show n.values = none from v] at e; cases e
      refine e fun i hi => ?_
      obtain ⟨d, e1, e2⟩ := all i hi
      have hd : n.held i = some d := (held t l i d (.inl (by rw [c]; nofun))).1 e1
      have key : ∀ l ∈ active w.plan n, ∃ y a, x .state l = some (.state y, a) ∧
          y i = some (true, (runOf w.plan n, i, d)) := fun l' hl => by
        obtain ⟨y, e3, e4⟩ := e2 l' hl
        obtain ⟨u, e5, e6⟩ := Option.map_eq_some_iff.1 ((nn t l _ c rfl nofun l' hl).symm.trans e3)
        exact ⟨y, u.2, by rw [e5, ← e6], e4⟩
      refine ⟨?_, d, hd, key⟩
      obtain ⟨y, u, e3, e4⟩ := key j (hg.joins a).2
      obtain ⟨d', k1, -, k2, -⟩ := (h.log _ _ _ ((hx _ _ _ e3).2.resolve_left hj)).2.2 i _ _ e4
      cases k1
      rw [f'.back t l i d hd]
      exact k2.symm
    · have c1 : m.last ≠ some .join := fun c => by
        rcases hm.ofJoin c t with ⟨rfl, -⟩ | ⟨-, -, e⟩
        · rw [show n.joins = none from hg.fresh (by rw [rk _ c]; decide)] at a
          cases a
        · rw [e] at r; exact absurd r (show ¬ 4 ≤ 2 by decide)
      have c2 : m.last ≠ some .deal := fun c => by
        rw [(hm.ofDeal c t).2] at r; exact absurd r (show ¬ 4 ≤ 3 by decide)
      have hj' : m.joins.isSome := s2 c1 ▸ a
      refine f'.why t l hj' ?_ (s3 c ▸ v) (run c1 ▸ all)
      cases e : m.last with
      | none => rw [hg.fresh (by rw [Member.rank, e]; decide)] at hj'; cases hj'
      | some u => rw [rk _ e]; cases u <;> first | decide | exact absurd e c | exact absurd e c1 | exact absurd e c2
  · change n.twice ⊆ active w.plan n
    rw [act, n2]
    exact f'.among
  · cases e
    rw [bd] at a
    obtain ⟨⟨c', b'⟩, a1, -⟩ := Option.map_eq_some_iff.1 a
    exact absurd (hg.seen _ _ _ _ a1).2.1 (not_le.2 b4)
  · change n.seen u i = _ at a
    rw [n1] at a
    have := (f'.ctx t u i c v a).trans (hm.context (hg.seen _ _ _ _ a).2.1).symm
    revert this
    cases u <;> exact id
  · rw [bd]
    by_cases c : m.last = some .state
    · have all : AllSaid w.plan m x := by
        have no : ¬ m.values.isSome := fun a => absurd (hg.spread a).1 (by rw [rk _ c]; decide)
        cases hm
        case spread => assumption
        case deal => simp_all
        all_goals first | exact absurd v no | simp_all
      change AllIn (runOf w.plan n) _
      rw [run (by rw [c]; nofun)]
      intro i hi
      obtain ⟨-, d, hd, key⟩ := all i hi
      refine ⟨d, (f'.held t l (by rw [rk _ c]; decide) i d).2 hd, fun l' hl' => ?_⟩
      obtain ⟨y, a, e1, e2⟩ := key l' hl'
      exact ⟨y, (nn t l _ c rfl nofun l' hl').trans (by rw [e1]; rfl), e2⟩
    · have v' : m.values.isSome := s3 c ▸ v
      have r := (hg.spread v').1
      change AllIn (runOf w.plan n) _
      rw [run fun e => by rw [rk _ e] at r; exact absurd r (by decide)]
      exact f'.allin t l v'
  · change (n.seen u i).isSome at a
    have v := f'.bare t u hu i (n1 ▸ a)
    change n.values.isSome
    rw [hm.keeps.2.1 v (hg.spread v).1]
    exact v

theorem Fair.round (hw : w.Ok N B η) (h : Inv z σ) (hF : Fair z σ) {x : Inbox F w.τ} {m' o}
    (ho : out z σ j x = some (m', o)) (hle : σ.Le σ') (e1 : σ'.mem = Function.update σ.mem j m')
    (e2 : σ'.log = (o.map fun y => (j, y.1, y.2.1)).toList ++ σ.log) (e3 : ¬ σ'.late → ¬ σ.late ∧ Timely σ j x)
    (e6 : ¬ σ'.late → ¬ Jammed σ j x)
    (e4 : ∀ n s, σ'.board n s = if n = nameOf w.plan (σ.mem j) ∧ (σ.mem j).last = some s then σ.board n s <|>
      some fun i => (heard σ j x s i).map (·.1) else σ.board n s)
    (e5 : σ'.corrupt = σ.corrupt) : Fair z σ' := by
  have hl : Later σ σ' := ⟨hle, fun a => (e3 a).1, fun n s a => by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 a
    rw [e4, hu]
    split_ifs <;> rfl⟩
  have now : ¬ σ'.late → ∀ t, (σ.mem j).last = some t → t ≠ .decide →
      σ'.board (nameOf w.plan (σ.mem j)) t = some (fun i => (heard σ j x t i).map (·.1)) ∧
      (∀ i ∈ active w.plan (σ.mem j) \ σ.corrupt, (heard σ j x t i).isSome) ∧
      ∀ i a, heard σ j x t i = some a →
        (∀ d, a.1 = .deal d → a.2.1 = d.1 j) ∧ ∀ c, a.1 = .spread c → a.2.2 = c j := fun l t ht d => by
    obtain ⟨a1, a2, a3, -⟩ := (e3 l).2 t ht d
    refine ⟨?_, a2, a3⟩
    rw [e4, if_pos ⟨rfl, ht⟩]
    cases e : σ.board (nameOf w.plan (σ.mem j)) t with
    | none => rfl
    | some u => exact congrArg some (a1 u e)
  have nowv : ¬ σ'.late → ∀ t, (σ.mem j).last = some t → t ≠ .decide → ∀ i,
      bv σ' (nameOf w.plan (σ.mem j)) t i = (heard σ j x t i).map (·.1) := fun l t ht d i => by
    rw [bv, (now l t ht d).1]; rfl
  obtain ⟨-, -, hj, hr⟩ := out_cases h.shift ho
  have hj' : j ∉ σ.exposed := fun a => hj (h.exposed.2.1 a)
  have hx := Inv.heard (σ := σ) (j := j) x
  have hX := signs_filtered (σ := σ) x
  have hg := h.good j
  have hf := hF.mem j
  have mem : FairM z σ' j m' → ∀ i, σ'.mem i = σ.mem i ∨ FairM z σ' i (σ'.mem i) := fun a i => by
    by_cases e : i = j
    · rw [e, e1, Function.update_self]; exact .inr a
    · rw [e1, Function.update_of_ne e]; exact .inl rfl
  have hb : ¬ σ'.late → ∀ n s, s ≠ .decide →
      σ'.board n s = σ.board n s ∨ ∀ i ∈ w.act n, i ∉ σ'.corrupt → (bv σ' n s i).isSome := fun l n s d => by
      by_cases c : n = nameOf w.plan (σ.mem j) ∧ (σ.mem j).last = some s
      · refine .inr fun i hi hc => ?_
        rw [c.1, nowv l s c.2 d, Option.isSome_map]
        exact (now l s c.2 d).2.1 i (mem_sdiff.2 ⟨by rw [c.1] at hi; exact hi, e5 ▸ hc⟩)
      · exact .inl (by rw [e4, if_neg c])
  obtain ⟨fN, nN⟩ := fair_noted h hg hf hl hX nowv
  rcases round_cases hr with ⟨hl', rfl, rfl, -⟩ | ⟨rfl, hW⟩ | ⟨n, s, b, ps, sl, hm, rfl, rfl⟩
  · obtain ⟨J, -, am⟩ := catchUp_keeps (σ.mem j) (filtered σ x)
    have gc := hg.catchUp hX hl'
    have tw := twice_catchUp h hg hX hl' ⟨hf.twice, hf.among⟩
    have act : active w.plan (catchUp w.plan (σ.mem j) (filtered σ x)) = active w.plan (σ.mem j) := by rw [am]; rfl
    have nmd : (verdictOf w.plan (raw z) (σ.mem j) (filtered σ x)).1 ⊆ σ.exposed := named_sub h gc tw.1
      (fun i hi => by_contra fun c => by
        obtain ⟨-, u, hu, v, hv, ne⟩ := memf hi
        obtain ⟨k1, k2⟩ := hX.1 _ _ _ _ hu
        obtain ⟨k3, k4⟩ := hX.2 _ _ _ _ hv
        exact ne (h.once i _ _ _ _ (k2.resolve_left c) (k4.resolve_left c) (k1.trans k3.symm) rfl).2)
      fun i hi s e => (hx.seed h hi e).trans (by rw [am]; rfl)
    have k5 : (verdictOf w.plan (raw z) (σ.mem j) (filtered σ x)).1 ∪
        (verdictOf w.plan (raw z) (σ.mem j) (filtered σ x)).2.1 ⊆ active w.plan (σ.mem j) :=
      act ▸ replay_active tw.2 _ (act ▸ fun _ a => (memf a).1)
    have k6 : (verdictOf w.plan (raw z) (σ.mem j) (filtered σ x)).2.2 ⊆
        (verdictOf w.plan (raw z) (σ.mem j) (filtered σ x)).2.1 := absent_sub _ _
    have ok : w.base.timely → ¬ σ'.late →
        (#(w.first ∪ σ.corrupt) ≤ f → verdictOf w.plan (raw z) (σ.mem j) (filtered σ x) ≠ (∅, ∅, ∅)) ∧
        (verdictOf w.plan (raw z) (σ.mem j) (filtered σ x)).2.1 ⊆ σ.corrupt := fun t l => by
      refine blamed_ok hw h hF t (e3 l).1 gc hf (catchUp_timely t _ _).1 (catchUp_timely t _ _).2.1
        (catchUp_timely t _ _).2.2 (by rw [am]; exact hl') _ (fun i hi => ?_)
        fun i i' s s' a b k k' => by_contra fun c => e6 l ⟨hl', i, i', s, a, s', b, k, k', c⟩
      · rw [act] at hi
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((now l _ hl' nofun).2.1 i hi)
        change (seedsIn w.plan (σ.mem j) (heard σ j x) i).isSome
        unfold seedsIn
        rw [if_pos (mem_sdiff.1 hi).1, hu]
        obtain ⟨u, v⟩ := u
        cases u <;> rfl
    generalize verdictOf w.plan (raw z) (σ.mem j) (filtered σ x) = y at *
    have ne : w.base.timely → ¬ σ'.late → #(w.first ∪ σ.corrupt) ≤ f → (y.1, y.2.1) ≠ (∅, ∅) :=
      fun t l d e => (ok t l).1 d (by
      obtain ⟨y1, y2, y3⟩ := y
      cases e
      rw [show y3 = ∅ from subset_empty.1 k6]
      rfl)
    refine hF.next hl (mem ⟨empty_subset _, fun y e => ?_, fun t => ?_, fun _ _ => nofun, fun _ _ => nofun,
      fun _ _ _ => nofun, fun _ _ => nofun, fun _ _ s p => absurd p.2.1 (Nat.not_lt_zero _), fun _ _ => nofun,
      fun t l y e => ?_, empty_subset _, hf.first.trans (subset_union_left.trans subset_union_left), fun t l => ?_,
      fun _ _ => nofun, fun _ => nofun, fun _ _ => nofun, fun _ _ _ => nofun⟩) hb fun u a => .inl (e2 ▸ a :)
    · cases e; exact nmd.trans hle.exposed
    · unfold Phase.next
      dsimp only
      rw [if_neg (show ¬ w.plan.timely = true from t), union_empty]
      exact union_subset ((hf.mono hl).out t) ((nmd.trans hle.exposed).trans subset_union_right)
    · cases e
      rw [e5]
      exact ⟨ne t l, (ok t l).2⟩
    · obtain ⟨k3, k4⟩ := hf.left t (e3 l).1
      unfold Phase.next
      dsimp only
      rw [if_pos (show w.plan.timely = true from t), e5]
      refine ⟨union_subset (union_subset k3 ((nmd.trans h.exposed.2.1).trans subset_union_right))
        ((ok t l).2.trans subset_union_right), fun few => ?_⟩
      replace k4 := k4 few
      obtain ⟨a, ha⟩ : (y.1 ∪ y.2.1).Nonempty := nonempty_iff_ne_empty.2 fun e =>
        ne t l few (Prod.ext (union_eq_empty.1 e).1 (union_eq_empty.1 e).2)
      have na : a ∉ (σ.mem j).out := (mem_sdiff.1 (k5 ha)).2
      refine ((Fin.val_add _ _).le.trans (Nat.mod_le _ _)).trans ((Nat.succ_le_succ k4).trans (card_lt_card
        (ssubset_iff_of_subset (sdiff_subset_sdiff (subset_union_left.trans subset_union_left) Subset.rfl) |>.2
          ⟨a, mem_sdiff.2 ⟨?_, fun b => na (hf.first b)⟩, fun b => na (mem_sdiff.1 b).1⟩)))
      rw [union_assoc]
      exact mem_union_right _ ha
  · refine hF.next hl (mem ?_) hb fun u a => .inl (e2 ▸ a :)
    rcases hW with ⟨hl', t, rfl⟩ | ⟨t, hl', ht, rfl | ⟨u, -, -, rfl⟩⟩
    · obtain ⟨J, -, am⟩ := catchUp_keeps (σ.mem j) (filtered σ x)
      have tw := twice_catchUp h hg hX hl' ⟨hf.twice, hf.among⟩
      have f' := hf.mono hl
      refine ⟨tw.1.trans hle.exposed, by rw [am]; exact f'.named, by rw [am]; exact f'.out, (absurd · t), (absurd · t),
        (absurd · t), (absurd · t), (absurd · t), (absurd · t), (absurd · t), tw.2, by rw [am]; exact f'.first,
        (absurd · t), (absurd · t), (absurd · t), (absurd · t), (absurd · t)⟩
    · exact fN
    · refine { fN with ctx := fun a s i c b e => ?_ }
      have r := ((hg.noted hX).seen s i c b e).2.2.2.2
      have := fN.ctx a s i c b e
      revert this r
      cases s <;> first | exact fun _ => id | exact fun r => r.elim
  have am := noted_amends (q := w.plan) (m := σ.mem j) (filtered σ x)
  replace hg := hg.noted hX
  replace hx := hx.amend am
  rw [am] at hm hg hx fN nN
  generalize (noted w.plan (σ.mem j) (filtered σ x)).seen = S at hm hg hx fN nN
  generalize (noted w.plan (σ.mem j) (filtered σ x)).twice = T at hm hg hx fN nN
  change Move _ _ _ _ (heard σ j x) _ _ _ _ _ at hm
  have hn := fair_move h hg fN hj' hx hm nN now
  refine hF.next hl (mem hn) hb fun u a => ?_
  rw [e2] at a
  rcases List.mem_append.1 a with a | a
  swap
  · exact .inl a
  obtain rfl : u = (j, context w.plan n s, b) := by simpa using a
  obtain ⟨b1, b2, b3, b4, -⟩ := hm.basic
  have nm : nameOf w.plan n = nameOf w.plan (σ.mem j) := by unfold nameOf; rw [b1, b2]
  have rk : ∀ t, (σ.mem j).last = some t → Member.rank { σ.mem j with seen := S, twice := T } = t.rank :=
    fun t hl => by rw [Member.rank, show Member.last { σ.mem j with seen := S, twice := T } = _ from hl]; rfl
  refine .inr fun l => ⟨fun t nn e0 => ?_, fun r y e0 => ?_, fun c y e0 => ?_⟩ <;> obtain ⟨e, rfl⟩ := Prod.mk.inj e0 <;>
    obtain rfl : _ = s := b3
  · obtain rfl : nameOf w.plan n = nn := Ctx.name.inj e
    have pj := hn.proc t l .join ⟨by decide, show 1 < 6 by decide, nofun, nofun⟩
    refine ⟨pj.1, ?_⟩
    rcases hm.toVoid with ⟨c, -⟩ | ⟨c, v⟩ | ⟨c, v⟩
    · rcases hm.ofJoin c t with ⟨e, -⟩ | ⟨-, -, e⟩
      · obtain ⟨i, hi, a⟩ := hn.why0 t l (by rw [e]; exact hg.fresh (by rw [rk _ c]; decide)) (show 2 ≤ 6 by decide)
        exact .inl ⟨i, hi, fun ek c => a ek ((pj.2 i hi).trans c)⟩
      · cases e
    · have hj2 : n.joins.isSome := (hm.same.2.1 (by rw [c]; nofun)).symm ▸ hg.dealt (by rw [rk _ c]; decide)
        (by rw [rk _ c]; decide)
      have v0 : n.values = none := v.trans (Option.not_isSome_iff_eq_none.1 fun a => by
        have := (hg.spread a).1; rw [rk _ c] at this; exact absurd this (by decide))
      have pd := hn.proc t l .deal ⟨by decide, show 2 < 6 by decide, fun _ => hj2, nofun⟩
      have ps := hn.proc t l .state ⟨by decide, show 3 < 6 by decide, fun _ => hj2, nofun⟩
      refine .inr (.inl ⟨pd.1, ps.1, runOf w.plan n, rfl, ⟨fun i hi => ?_, fun i hi => (pj.2 i hi).symm.trans
        (hn.joined t l hj2 i hi)⟩, fun all => hn.why t l hj2 (show 4 ≤ 6 by decide) v0 fun i hi => ?_⟩)
      · have := (hg.joins (hg.dealt (by rw [rk _ c]; decide) (by rw [rk _ c]; decide))).1.2.2.1 i
          (show i ∉ w.act (nameOf w.plan (σ.mem j)) from nm ▸ hi)
        have e : Ctx.run (runOf w.plan n) = .run (runOf w.plan (σ.mem j)) :=
          hm.context (t := .deal) (by rw [rk _ c]; decide)
        rw [Ctx.run.inj e]
        exact this
      · obtain ⟨d, b1, b2⟩ := all i hi
        exact ⟨d, (pd.2 i hi).trans b1, fun l hl => let ⟨y, c1, c2⟩ := b2 l hl; ⟨y, (ps.2 l hl).trans c1, c2⟩⟩
    · rw [nm]
      refine .inr (.inr ⟨by rw [(now l _ c nofun).1]; rfl, Eq.trans (congrArg _ (funext fun i => ?_)) v⟩)
      unfold resOf resultsIn
      rw [nowv l _ c nofun]
      refine if_congr Iff.rfl ?_ rfl
      rcases heard σ j x .gather i with _ | ⟨u, _⟩
      · rfl
      · cases u <;> first | rfl | (rename_i u; rcases u with _ | ⟨_, _⟩ <;> rfl)
  · obtain ⟨c, rfl⟩ := hm.toState
    obtain rfl : runOf w.plan (σ.mem j) = r :=
      Ctx.run.inj ((hm.context (t := .deal) (by rw [rk _ c])).symm.trans e)
    refine ⟨by rw [show (runOf w.plan (σ.mem j)).1 = nameOf w.plan (σ.mem j) from rfl, (now l _ c nofun).1]; rfl,
      fun i hi d a => ?_⟩
    obtain ⟨u, e5, e6⟩ := Option.map_eq_some_iff.1 ((nowv l _ c nofun i).symm.trans a)
    obtain ⟨r, k1, rfl, k2⟩ := receive_of' (q := w.plan) (m := { σ.mem j with seen := S, twice := T }) (H := raw z)
        (e := env0 z j) hi e5 e6
    refine ⟨r.2.1.isSome, ?_⟩
    unfold statement
    rw [k1]
    exact if_pos (k2 (((now l _ c nofun).2.2 i u e5).1 _ e6))
  · obtain ⟨c', rfl⟩ := hm.toGather
    obtain rfl : countedOf w.plan (σ.mem j) = c :=
      Ctx.counted.inj ((hm.context (t := .spread) (by rw [rk _ c'])).symm.trans e)
    refine ⟨by rw [show (countedOf w.plan (σ.mem j)).1.1 = nameOf w.plan (σ.mem j) from rfl, (now l _ c' nofun).1]; rfl,
      fun hs a1 a2 => ?_⟩
    have key : ∀ i ∈ active w.plan (σ.mem j), ∃ u a c, hs i = some u ∧
        heard σ j x .spread i = some (.spread u, a, c) ∧ c = u j := fun i hi => by
      obtain ⟨u, k1, k2⟩ := a2 i hi
      obtain ⟨v, e5, e6⟩ := Option.map_eq_some_iff.1 ((nowv l _ c' nofun i).symm.trans k2)
      exact ⟨u, v.2.1, v.2.2, k1, by rw [e5, ← e6], ((now l _ c' nofun).2.2 i v e5).2 _ e6⟩
    rw [if_pos (show AllCame w.plan (env0 z j) { σ.mem j with seen := S, twice := T } (heard σ j x) from fun i hi =>
      let ⟨u, a, c, _, k2, k3⟩ := key i hi; ⟨u, a, c, k2, .inl k3⟩),
      show headsIn w.plan { σ.mem j with seen := S, twice := T } (heard σ j x) = hs from funext fun i => ?_]
    · exact ⟨_, rfl⟩
    unfold headsIn
    split_ifs with hi
    · obtain ⟨u, a, c, k1, k2, -⟩ := key i hi
      rw [k1, k2]
    · exact (a1 i hi).symm

theorem Fair.record (hw : w.Ok N B η) (h : Inv z σ) (hF : Fair z σ) (j : F) (x : Inbox F w.τ) :
    Fair z (record z σ j x) := by
  unfold Game.record
  split
  · exact hF
  · exact hF.round hw h ‹_› ⟨Subset.rfl, Subset.rfl, List.subset_append_right _ _, List.Subset.refl _⟩ rfl rfl
      (by simp +contextual) (by simp +contextual) (fun _ _ => rfl) rfl
theorem fair_after (hw : w.Ok N B η) : Fair z (after true z xs) := by
  induction xs with
  | nil =>
    have no : ∀ {u}, u ∉ (after true z []).log := fun a => List.not_mem_nil a
    refine ⟨fun j => ?_, fun _ _ _ _ => nofun, fun _ _ _ _ a => (no a).elim, fun _ _ _ _ a => (no a).elim,
      fun _ _ _ _ a => (no a).elim⟩
    change FairM z _ j { out := w.first }
    exact ⟨empty_subset _, nofun, fun _ => subset_union_left, fun _ _ => nofun, fun _ _ => nofun, fun _ _ _ => nofun,
      fun _ _ => nofun, fun _ _ s p => absurd p.2.1 (Nat.not_lt_zero _), fun _ _ => nofun, fun _ _ => nofun,
      empty_subset _, Subset.rfl, fun _ _ => ⟨subset_union_left, fun _ => Nat.zero_le _⟩, fun _ _ => nofun, fun _ =>
          nofun,
      fun _ _ => nofun, fun _ _ _ => nofun⟩
  | cons x xs ih =>
    have h : Inv z (after true z xs) := inv_after hw
    have hle := le_step (z := z) (σ := after true z xs) true x
    rw [after_cons]
    generalize after true z xs = σ at ih h hle
    have same : ∀ σ' : w.State, σ.Le σ' → σ'.mem = σ.mem → σ'.log = σ.log → σ'.board = σ.board → σ'.late = σ.late →
        Fair z σ' := fun σ' a e1 e2 e3 e4 => ih.next ⟨a, e4 ▸ id, fun _ _ _ => by rw [e3]⟩
          (fun i => .inl (congrFun e1 i)) (fun _ _ _ _ => .inl (by rw [e3])) fun u b => .inl (e2 ▸ b)
    cases x
    case round j x =>
      simp only [step]
      rcases before_cases (z := z) (σ := σ) j x with ⟨e, -⟩ | ⟨m, o, s, ho, a, e⟩ <;> rw [e]
      · exact ih.record hw h j x
      · have := ih.record hw h j x
        have ho' : out z { σ with secret := some s } j x = some (m, o) := ho
        unfold record at this ⊢
        rw [ho] at this
        rw [ho']
        exact this.next ⟨⟨Subset.rfl, Subset.rfl, List.Subset.refl _, List.Subset.refl _⟩, id, fun _ _ _ => rfl⟩
          (fun _ => .inl rfl) (fun _ _ _ _ => .inl rfl) fun _ b => .inl b
    all_goals
      refine same _ hle ?_ ?_ ?_ ?_ <;> simp only [step, clean_none h.shift.2] <;> (try split_ifs) <;> rfl

theorem not_twoUses (hw : w.Ok N B η) (h : Inv z σ) : ¬ TwoUses σ := by
  rintro ⟨j, hj, i, a⟩
  obtain ⟨y, hy, q⟩ := (h.good j).gone hj
  rcases a with ⟨hi, a⟩ | a | ⟨X, s, a⟩
  · obtain ⟨y', hy', q'⟩ := (h.good i).gone hi
    refine a ?_
    unfold context
    rw [Option.mem_def.1 hy, Option.mem_def.1 hy']
    exact congrArg (Ctx.go (τ := w.τ)) (quorum_go hw h q' q).2
  · exact absurd (quorum_last hw h q i) (not_le.2 a)
  · cases (quorum_one hw h q (h.log _ _ _ a).2 rfl).2

end Seed.Phase.Game
