import Seed.Proof.PhaseStep
/-! # The invariant holds on each path, and a batch has one use -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}

theorem Inv.frame (h : Inv z σ) (hle : σ.Le σ') (e1 : σ'.mem = σ.mem) (e2 : σ'.log = σ.log) (e3 : σ'.secret = σ.secret)
    (e4 : σ'.exposed ⊆ w.base.committee ∧ σ'.exposed ⊆ σ'.corrupt ∧ #σ'.exposed ≤ w.limit)
    (e5 : σ'.shift.poly = 0 ∧ σ'.shift.tail = none) : Inv z σ' :=
  ⟨e4, fun j c b a => (h.log j c b (e2 ▸ a)).mono hle fun _ => congrFun e1 j, fun j => e1 ▸ (h.good j).mono hle,
    by rw [e1, e2]; exact h.place, by rw [e2]; exact h.once, by rw [e1, e2]; exact h.shown, by rw [e1, e3]; exact
        h.secret,
    e5, by rw [e1, e2]; exact fun j r d a i b => (h.opens j r d a i b).imp_right (.imp_left (hle.exposed ·)),
    by rw [e1, e2]; exact h.framed⟩
theorem nameIn_context (m : Member F w.τ) (s : Step) :
    w.nameIn (context w.plan m s) = if s = .show then none else some (nameOf w.plan m) := by
  cases s <;> first | exact (if_pos rfl).symm | exact (if_neg nofun).symm
theorem Said.show_iff {j : F} {c : Ctx w.τ} {b : Body F w.τ} (h : Said z σ j c b) : c = .sid ↔ b.step = .show := by
  cases c <;> cases b <;> simp only [Said] at h <;> simp [Body.step]
theorem nameIn_none {c : Ctx w.τ} (h : w.nameIn c = none) : c = .sid := by
  cases c <;> first | rfl | cases h

/-- In the real world a round changes the secret only when its member is the first to follow T goes. -/
theorem before_cases (j : F) (x : Inbox F w.τ) :
    (before z σ true j x = σ ∧ ∀ m o, out z σ j x = some (m, o) → m.went → σ.secret ≠ none) ∨
      ∃ m o s, out z σ j x = some (m, o) ∧ m.went ∧ before z σ true j x = { σ with secret := some s } := by
  unfold before
  split
  · rename_i m o ho
    split_ifs with c
    · refine .inr ⟨m, o, ?_⟩
      unfold goOn
      rw [if_pos (rfl : true = true)]
      split_ifs <;> exact ⟨_, ho, c.1, rfl⟩
    · exact .inl ⟨rfl, fun m' o' e a b => by rw [ho] at e; cases e; exact c ⟨a, b⟩⟩
  · exact .inl ⟨rfl, fun m o e => by simp_all⟩

theorem Inv.heard {j : F} (x : Inbox F w.τ) : Heard σ (σ.mem j) (heard σ j x) := fun _ _ _ e => heard_sig e
theorem Heard.mono (hle : σ.Le σ') {m x} (h : Heard σ m x) : Heard σ' m x :=
  fun s i a e => ⟨(h s i a e).1, (h s i a e).2.mono hle⟩

/-- A round's new state and post keep the invariant, but for the secret. -/
theorem Inv.round (hw : w.Ok N B η) (h : Inv z σ) {j : F} {x : Inbox F w.τ} {m' o} (ho : out z σ j x = some (m', o))
    (hle : σ.Le σ') (e1 : σ'.mem = Function.update σ.mem j m')
    (e2 : σ'.log = (o.map fun y => (j, y.1, y.2.1)).toList ++ σ.log) (e3 : σ'.secret = none ↔ σ.secret = none ∧ ¬
        m'.went)
    (e4 : σ'.exposed = σ.exposed ∧ σ'.corrupt = σ.corrupt ∧ σ'.shift = σ.shift) : Inv z σ' := by
  obtain ⟨-, -, hj, hr⟩ := out_cases h.shift ho
  have hj' : j ∉ σ.exposed := fun a => hj (h.exposed.2.1 a)
  have me : σ'.mem j = m' := by rw [e1, Function.update_self]
  have other : ∀ i ≠ j, σ'.mem i = σ.mem i := fun i a => by rw [e1, Function.update_of_ne a]
  have hg := h.good j
  have ex : σ'.exposed ⊆ w.base.committee ∧ σ'.exposed ⊆ σ'.corrupt ∧ #σ'.exposed ≤ w.limit := by
    rw [e4.1, e4.2.1]; exact h.exposed
  have sh : σ'.shift.poly = 0 ∧ σ'.shift.tail = none := by rw [e4.2.2]; exact h.shift
  have sec : ((σ.mem j).went → m'.went) → (σ'.secret = none ↔ ∀ i, ¬ (σ'.mem i).went) := fun a => by
    rw [e3, h.secret]
    refine ⟨fun ⟨b, c⟩ i => ?_, fun b => ⟨fun i c => ?_, me ▸ b j⟩⟩ <;> by_cases e : i = j
    · rwa [e, me]
    · rw [other i e]; exact b i
    · exact b j (me ▸ a (e ▸ c))
    · exact b i (by rwa [other i e])
  have opens : ∀ i r d, (i, Ctx.run r, Body.deal d) ∈ σ.log → ∀ l, r.2 l = some (w.keyOf r.1 l) →
      w.Opens r i l (w.seed r.1 i) (w.seed r.1 l) ∨
        (l ∈ σ'.exposed ∧ (runOf w.plan (σ'.mem l) = r → (σ'.mem l).held i = none)) := fun i r d a l b =>
    (h.opens i r d a l b).imp_right fun ⟨c1, c2⟩ => ⟨hle.exposed c1, by rwa [other l fun e => hj' (e ▸ c1)]⟩
  rcases round_cases hr with ⟨hl, rfl, rfl, -⟩ | ⟨rfl, hW⟩ | ⟨n, s, b, ps, sl, hm, rfl, rfl⟩
  · -- The replay: the member turns to the next batch.
    have e2 : σ'.log = σ.log := e2
    have rk : (σ.mem j).rank = 11 := by rw [Member.rank, hl]; rfl
    have hb : (σ.mem j).batch < (σ.mem j).batch + 1 := by
      have := (hg.act (by omega)).1
      exact Fin.lt_add_one_iff.2 (Fin.lt_def.2 (by rw [Fin.val_last]; exact Nat.lt_succ_of_le this))
    have old : ∀ i b, (i, Ctx.sid, b) ∈ σ.log → i ≠ j := fun i b a e => by
      have := h.shown i b a
      rw [e, hl] at this
      cases this
    refine ⟨ex, fun i c b a => (h.log i c b (e2 ▸ a)).mono hle fun e => other i (old i b (e ▸ e2 ▸ a)), fun i => ?_,
      fun i c b a nm hn => ?_, by rw [e2]; exact h.once, fun i b a => ?_, sec fun a => ?_, sh,
      by rw [e2]; exact opens, fun i c b a u hu e => ?_⟩
    · by_cases e : i = j
      · rw [e, me]
        refine ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, by simp [next, Member.rank], nofun, nofun,
            nofun,
          nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun c hc => ?_, nofun, nofun, nofun, nofun⟩
        have hc' : c ≤ (σ.mem j).batch := by
          have a : c.val < ((σ.mem j).batch + 1).val := hc
          rw [Fin.val_add_one_of_lt (Fin.lt_add_one_iff.1 hb)] at a
          exact Fin.le_def.2 (by omega)
        rcases hc'.lt_or_eq with a | rfl
        · exact (hg.mono hle).left c a
        · exact ⟨_, hle.log (hg.posted hl)⟩
      · rw [other i e]; exact (h.good i).mono hle
    · have := h.place i c b (e2 ▸ a) nm hn
      by_cases e : i = j
      · rw [e, me]
        rw [e] at this
        exact .inl (this.elim (·.trans hb) fun a => a.1 ▸ hb)
      · rwa [other i e]
    · rw [other i (old i b (e2 ▸ a))]; exact h.shown i b (e2 ▸ a)
    · have := (hg.went.1 a).2; omega
    · replace a : (i, c, b) ∈ σ.log := e2 ▸ a
      by_cases e' : i = j
      · subst e'
        rw [me] at e
        exact absurd (((h.place i c b a u hu).elim le_of_lt fun p => p.1.le).trans_lt hb) (e ▸ lt_irrefl _)
      · rw [other i e'] at e ⊢
        exact h.framed i c b a u hu e
  · -- A wait: the member posts nothing.
    have e2 : σ'.log = σ.log := e2
    obtain ⟨J, u, k1, k2, k3, am⟩ := Waits.keeps hW
    have same : m'.batch = (σ.mem j).batch ∧ m'.last = (σ.mem j).last ∧ m'.went = (σ.mem j).went ∧
        m'.values = (σ.mem j).values ∧ m'.joins = J := by rw [am]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have live : (σ.mem j).last ≠ some .show := by
      rcases hW with ⟨hl, -⟩ | ⟨t, hl, ht, -⟩ <;> rw [hl] <;> rintro ⟨⟩
      cases ht
    have old : ∀ i b, (i, Ctx.sid, b) ∈ σ.log → i ≠ j := fun i b a e => live (e ▸ h.shown i b a)
    have jn : (σ.mem j).joins.isSome → m'.joins.isSome := fun a => by rw [same.2.2.2.2, k1 a]; exact a
    refine ⟨ex, fun i c b a => (h.log i c b (e2 ▸ a)).mono hle fun e => other i (old i b (e ▸ e2 ▸ a)), fun i => ?_,
      fun i c b a nm hn => ?_, by rw [e2]; exact h.once, fun i b a => ?_, sec fun a => same.2.2.1 ▸ a, sh,
      by rw [e2]; exact opens, fun i c b a u hu e => ?_⟩
    · by_cases e : i = j
      · rw [e, me]
        exact good_waits hw (hg.mono hle) ((signs_filtered x).mono hle) hW
      · rw [other i e]; exact (h.good i).mono hle
    · replace a : (i, c, b) ∈ σ.log := e2 ▸ a
      have := h.place i c b a nm hn
      by_cases e : i = j
      · subst e
        rw [me]
        have rk : m'.rank = (σ.mem i).rank := by rw [Member.rank, same.2.1]; rfl
        refine this.imp (same.1 ▸ id) fun ⟨p1, p2, p3, p4, p5⟩ => ⟨same.1 ▸ p1, ?_, rk ▸ p3, fun q => jn (p4 q),
          fun q => same.2.2.2.1 ▸ p5 q⟩
        have fr := h.framed i c b a nm hn p1
        rw [p2, am]
        cases hs : b.step <;> rw [hs] at fr p3 <;> first
          | rfl
          | (rw [k1 (fr nofun nofun nofun)]; first | rfl | (rw [k3 (lt_of_lt_of_le (by decide) p3)]; rfl))
      · rwa [other i e]
    · rw [other i (old i b (e2 ▸ a))]; exact h.shown i b (e2 ▸ a)
    · replace a : (i, c, b) ∈ σ.log := e2 ▸ a
      by_cases e' : i = j
      · subst e'
        rw [me] at e ⊢
        exact fun a1 a2 a3 => jn (h.framed i c b a u hu (e.trans same.1) a1 a2 a3)
      · rw [other i e'] at e ⊢
        exact h.framed i c b a u hu e
  · have am := noted_amends (q := w.plan) (m := σ.mem j) (filtered σ x)
    have hg := hg.noted (signs_filtered x)
    have hx := (Inv.heard (σ := σ) (j := j) x).amend am
    rw [am] at hm hg hx
    generalize (noted w.plan (σ.mem j) (filtered σ x)).seen = S at hm hg hx
    generalize (noted w.plan (σ.mem j) (filtered σ x)).twice = T at hm hg hx
    change Move _ _ _ _ (Game.heard σ j x) _ _ _ _ _ at hm
    have mem : ∀ {u}, u ∈ σ'.log ↔ u = (j, context w.plan n s, b) ∨ u ∈ σ.log := by
      intro u; rw [e2]; simp
    obtain ⟨b1, b2, b3, b4, -⟩ := hm.basic
    change n.batch = (σ.mem j).batch at b1
    change n.out = (σ.mem j).out at b2
    change (σ.mem j).rank < _ at b4
    have hown : ∀ d a, Game.heard σ j x .deal j = some (.deal d, a) →
        d = tdeal z (runOf w.plan (σ.mem j)) j (w.seed (nameOf w.plan (σ.mem j)) j) :=
      fun d a e => (h.log _ _ _ ((hx _ _ _ e).2.resolve_left hj')).2.2
    have hn := good_move hw (hg.mono hle) (hx.mono hle) hown hm (mem.2 (.inl rfl))
    have hs := said_move hw (hg.mono hle) (hx.mono hle) hown hm hn me
    have old : ∀ i b, (i, Ctx.sid, b) ∈ σ.log → i ≠ j := fun i b a e => hm.live (e ▸ h.shown i b a)
    have nm : nameOf w.plan n = nameOf w.plan (σ.mem j) := by unfold nameOf; rw [b1, b2]
    have fresh : ∀ c' b', (j, c', b') ∈ σ.log → b'.step = s →
        (w.nameIn c').map (·.1) ≠ (w.nameIn (context w.plan n s)).map (·.1) := fun c' b' a e1 e2 => by
      cases hc : w.nameIn c' with
      | none => exact old j b' (nameIn_none hc ▸ a) rfl
      | some u =>
        rw [hc, nameIn_context, nm] at e2
        split_ifs at e2
        · cases e2
        have e2 : u.1 = (σ.mem j).batch := Option.some.inj e2
        rcases h.place j c' b' a u hc with p | p
        · exact p.ne e2
        · have := p.2.2.1; rw [e1] at this; omega
    refine ⟨ex, fun i c b a => ?_, fun i => ?_, fun i c b a u hu => ?_, fun i c b c' b' a a' e e' => ?_, fun i b a =>
        ?_,
      sec hm.went, sh, fun i c d a => ?_, fun i c b a u hu e => ?_⟩
    · rcases mem.1 a with e | a
      · cases e; exact hs
      · exact (h.log i c b a).mono hle fun e => other i (old i b (e ▸ a))
    · by_cases e : i = j
      · rw [e, me]; exact hn
      · rw [other i e]; exact (h.good i).mono hle
    · rcases mem.1 a with e | a
      · cases e
        rw [me, b3]
        rw [nameIn_context] at hu
        split_ifs at hu
        · cases hu
        cases hu
        exact .inr ⟨rfl, by cases s <;> rfl, le_rfl, hm.keeps.2.2.1, hm.keeps.2.2.2⟩
      · have := h.place i c b a u hu
        by_cases e : i = j
        · subst e
          rw [me]
          refine this.imp (b1 ▸ id) fun ⟨p1, p2, p3, p4, p5⟩ => ⟨b1 ▸ p1, ?_, p3.trans b4.le, fun q => ?_, fun q => ?_⟩
          · rw [p2]
            have := (hm.context p3).symm
            revert this
            cases b.step <;> exact id
          · exact (hm.keeps.1 (p4 q) (by rw [q] at p3; exact p3)).symm ▸ p4 q
          · exact (hm.keeps.2.1 (p5 q) (by rw [q] at p3; exact p3)).symm ▸ p5 q
        · rwa [other i e]
    · rcases mem.1 a with p | a <;> rcases mem.1 a' with p' | a'
      · cases p; cases p'; exact ⟨rfl, rfl⟩
      · cases p; exact absurd e'.symm (fresh c' b' a' (e.symm.trans b3))
      · cases p'; exact absurd e' (fresh c b a (e.trans b3))
      · exact h.once i c b c' b' a a' e e'
    · rcases mem.1 a with p | a
      · rw [show i = j from congrArg (·.1) p, me]
        exact congrArg some (b3.symm.trans (hs.show_iff.1 (congrArg (·.2.1) p).symm))
      · rw [other i (old i b a)]; exact h.shown i b a
    · rcases mem.1 a with p | a
      · simp only [Prod.mk.injEq] at p
        obtain ⟨rfl, pc, rfl⟩ := p
        obtain rfl : s = .deal := b3.symm
        cases hm with
        | deal n' hl h1 h2 hn =>
          subst hn
          cases pc
          intro i' hi'
          by_cases ex' : i' ∈ σ.exposed
          · refine .inr ⟨hle.exposed ex', ?_⟩
            rw [other i' fun e => hj' (e ▸ ex')]
            intro e
            cases hd : (σ.mem i').held i with
            | none => rfl
            | some d' =>
              have := ((h.good i').held i d' hd).2.1.resolve_left hj'
              rw [e] at this
              exact absurd rfl (fresh _ _ this rfl)
          refine .inl ?_
          by_contra no
          exact out_fail ho ⟨hl, h1, h2, i', ex', hi', no⟩
      · exact opens i c d a
    · have keep : (σ.mem j).joins.isSome → n.joins.isSome := fun a => by
        rw [hm.keeps.1 a (by by_contra c; rw [hg.fresh (by omega)] at a; cases a)]; exact a
      rcases mem.1 a with p | a
      · cases p
        rw [me, b3]
        intro a1 a2 a3
        have r := hn.ranks
        by_cases d : s.rank ≤ 5
        · exact r.dealt (by revert a1; cases s <;> simp [Member.rank, Step.rank]) d
        · obtain ⟨y, hy, -⟩ := hn.gone (hn.went.2 (by revert a2 a3 d; cases s <;> simp [Member.rank, Step.rank]))
          exact (hn.spread (hn.squares y hy).1).2
      · by_cases e' : i = j
        · subst e'
          rw [me] at e ⊢
          exact fun a1 a2 a3 => keep (h.framed i c b a u hu (e.trans b1) a1 a2 a3)
        · rw [other i e'] at e ⊢
          exact h.framed i c b a u hu e

theorem Inv.step (hw : w.Ok N B η) (h : Inv z σ) (x : w.Call) : Inv z (step z σ true x) := by
  have hle := le_step (z := z) (σ := σ) true x
  cases x
  case corrupt j =>
    simp only [Game.step, clean_none h.shift.2] at hle ⊢
    split_ifs at hle ⊢ with c1 c2
    · exact h.frame hle rfl rfl rfl ⟨h.exposed.1, h.exposed.2.1.trans (subset_insert _ _), h.exposed.2.2⟩ h.shift
    · exact h.frame hle rfl rfl rfl ⟨insert_subset c2.1 h.exposed.1, insert_subset_insert _ h.exposed.2.1,
        (card_insert_le _ _).trans c2.2⟩ h.shift
    · exact h
  case erase j => exact h.frame hle rfl rfl rfl h.exposed h.shift
  case fix t =>
    simp only [Game.step] at hle ⊢
    split_ifs at hle ⊢
    · exact h.frame hle rfl rfl rfl h.exposed h.shift
    · exact h
  case round j x =>
    simp only [Game.step] at hle ⊢
    rcases before_cases (z := z) (σ := σ) j x with ⟨e, a⟩ | ⟨m, o, s, ho, a, e⟩ <;> rw [e] at hle ⊢ <;>
      unfold record at hle ⊢
    · split at hle
      · exact h
      · rename_i m o ho
        exact h.round hw ho hle rfl rfl ⟨fun b => ⟨b, fun c => a m o ho c b⟩, fun b => b.1⟩ ⟨rfl, rfl, rfl⟩
    · have ho' : out z { σ with secret := some s } j x = some (m, o) := ho
      rw [ho'] at hle ⊢
      exact h.round hw ho hle rfl rfl ⟨nofun, fun b => absurd a b.2⟩ ⟨rfl, rfl, rfl⟩
  all_goals exact h

theorem inv_after (hw : w.Ok N B η) : Inv z (after true z xs) := by
  induction xs with
  | nil =>
    have no : ∀ {u}, u ∉ (after true z []).log := fun a => List.not_mem_nil a
    refine ⟨⟨empty_subset _, empty_subset _, Nat.zero_le _⟩, fun _ _ _ a => (no a).elim, fun j => ?_,
      fun _ _ _ a => (no a).elim, fun _ _ _ _ _ a => (no a).elim, fun _ _ a => (no a).elim,
      ⟨fun _ _ => Bool.false_ne_true, fun _ => rfl⟩, ⟨rfl, rfl⟩, fun _ _ _ a => (no a).elim,
      fun _ _ _ a => (no a).elim⟩
    change Good z _ j { out := w.first }
    exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, by simp [Member.rank], nofun, nofun, nofun,
      nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun b hb => absurd hb (Fin.not_lt_zero b), nofun, nofun, nofun,
      nofun⟩
  | cons x xs ih => exact ih.step hw x

/-- Two sets of T parties share an unexposed one. -/
theorem meet (hw : w.Ok N B η) (h : Inv z σ) {J J' : Finset F} (h1 : J ⊆ w.base.committee) (h2 : J' ⊆ w.base.committee)
    (h3 : w.base.T ≤ #J) (h4 : w.base.T ≤ #J') : ∃ i ∈ J, i ∈ J' ∧ i ∉ σ.exposed := by
  obtain ⟨-, -, s, -, l, -⟩ := hw.sizes
  have a := card_union_add_card_inter J J'
  have b := card_le_card (union_subset h1 h2)
  have c := h.exposed.2.2
  obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (show #σ.exposed < #(J ∩ J') by omega)
  exact ⟨i, (mem_inter.1 hi).1, (mem_inter.1 hi).2, hi'⟩
/-- T goes in a batch leave no room for T other decisions in it. -/
theorem quorum_one (hw : w.Ok N B η) (h : Inv z σ) {n n' : w.τ.Name} {g : w.τ.Go} {o : Option w.τ.Go}
    (h1 : Quorum σ n (some g)) (h2 : Quorum σ n' o) (e : n.1 = n'.1) : n = n' ∧ o = some g := by
  obtain ⟨J, a1, a2, a3⟩ := h1
  obtain ⟨J', b1, b2, b3⟩ := h2
  obtain ⟨i, hi, hi', hx⟩ := meet hw h (a1.trans sdiff_subset) (b1.trans sdiff_subset) a2 b2
  obtain ⟨e1, e2⟩ := h.once i _ _ _ _ ((a3 i hi).resolve_left hx) ((b3 i hi').resolve_left hx) rfl (congrArg some e)
  cases e1; cases e2
  exact ⟨rfl, rfl⟩
/-- No party passes a batch with T goes. -/
theorem quorum_last (hw : w.Ok N B η) (h : Inv z σ) {n : w.τ.Name} {g : w.τ.Go} (h1 : Quorum σ n (some g)) (j : F) :
    (σ.mem j).batch ≤ n.1 := by
  refine not_lt.1 fun a => ?_
  obtain ⟨X, hX⟩ := (h.good j).left _ a
  cases (quorum_one hw h h1 (h.log _ _ _ hX).2 rfl).2
theorem Quorum.signer (hw : w.Ok N B η) (h : Inv z σ) {n : w.τ.Name} {o : Option w.τ.Go} (h1 : Quorum σ n o) :
    ∃ i ∈ w.act n, i ∉ σ.exposed ∧ (i, .name n, .decide o) ∈ σ.log := by
  obtain ⟨J, a1, a2, a3⟩ := h1
  obtain ⟨i, hi, -, hx⟩ := meet hw h (a1.trans sdiff_subset) (a1.trans sdiff_subset) a2 a2
  exact ⟨i, a1 hi, hx, (a3 i hi).resolve_left hx⟩
theorem quorum_go (hw : w.Ok N B η) (h : Inv z σ) {n n' : w.τ.Name} {g g' : w.τ.Go} (h1 : Quorum σ n (some g))
    (h2 : Quorum σ n' (some g')) : n = n' ∧ g = g' := by
  have le : ∀ {n n' g g'}, Quorum σ n (some g) → Quorum σ n' (some g') → n'.1 ≤ n.1 := fun {n n' g g'} a b => by
    obtain ⟨i, -, -, hi⟩ := b.signer hw h
    exact ((h.place i _ _ hi n' rfl).elim le_of_lt fun p => p.1.le).trans (quorum_last hw h a i)
  obtain ⟨e1, e2⟩ := quorum_one hw h h1 h2 (le_antisymm (le h2 h1) (le h1 h2))
  exact ⟨e1, (Option.some.inj e2).symm⟩
/-- What T goes say: an unexposed party signed. -/
theorem Quorum.said (hw : w.Ok N B η) (h : Inv z σ) {n : w.τ.Name} {g : w.τ.Go} (h1 : Quorum σ n (some g)) :
    g.1.1.1 = n ∧ AllGood σ g.1 ∧ SquaresOk σ g := by
  obtain ⟨i, -, -, hi⟩ := h1.signer hw h
  exact h.log _ _ _ hi g rfl
theorem card_act (hw : w.Ok N B η) {n : w.τ.Name} (hn : #n.2 ≤ f) : 2 * f < #(w.act n) := by
  have a := le_card_sdiff n.2 w.base.committee
  have b := hw.sizes.1
  unfold act
  omega
/-- A run has one set of posts on which all said good. -/
theorem AllGood.unique (hw : w.Ok N B η) (h : Inv z σ) {c c' : w.τ.Counted} (h1 : AllGood σ c) (h2 : AllGood σ c')
    (e : c.1.1 = c'.1.1) : c = c' := by
  have a := card_act hw h1.1.2.1
  have b := h.exposed.2.2.trans hw.sizes.2.2.2.2.1
  obtain ⟨i, hi, hx⟩ := exists_mem_notMem_of_card_lt_card (show #σ.exposed < #(w.act c.1.1) by omega)
  have key : ∀ l ∈ w.act c.1.1, c.1 = c'.1 ∧ c.2 l = c'.2 l := fun l hl => by
    obtain ⟨d, p1, p2⟩ := h1.2.2 l hl
    obtain ⟨d', q1, q2⟩ := h2.2.2 l (e ▸ hl)
    obtain ⟨y, p2, p3⟩ := (p2 i hi).resolve_left hx
    obtain ⟨y', q2, q3⟩ := (q2 i (e ▸ hi)).resolve_left hx
    obtain ⟨e1, e2⟩ := h.once i _ _ _ _ p2 q2 rfl (congrArg (fun n : w.τ.Name => some n.1) e)
    cases e2
    rw [p1, q1]
    exact ⟨Ctx.run.inj e1, congrArg (fun u => some u.2) (Option.some.inj (p3.symm.trans q3))⟩
  refine Prod.ext (key i hi).1 (funext fun l => ?_)
  by_cases hl : l ∈ w.act c.1.1
  · exact (key l hl).2
  · rw [h1.2.1 l hl, h2.2.1 l (e ▸ hl)]
end Seed.Phase.Game
