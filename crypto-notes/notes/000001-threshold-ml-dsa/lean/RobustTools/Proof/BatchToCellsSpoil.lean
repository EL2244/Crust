import RobustTools.Proof.BatchToCellsActs
/-! Rounds and outputs keep what holds of the box. -/
noncomputable section
namespace RobustTools.Proof.Batch.Boxed
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open Cells (Agree Local)
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {T T₀ : Tape G} {v : G.View} {L : G.Live}
  {B : Bx G} {sim : E.Sim} {real : G.Real} {aux : Aux G} {tb : Tb₁ E} {rid : G.Dg} {P : G.Program} {i j : G.H} {n : ℕ} {V : Set G.View}
  {α : Type} {x : Hy E} {s : LowB E}

theorem Pre.after (h : Pre X M T₀ V sim s) : After X M V sim s := fun _ => ⟨h.kept.mono h.grows, fun v hv => (h.named v hv).mono h.grows⟩
theorem of_joining {c} (e : mirrors real i n = .joining c) : ∃ L, real.runs i n = .joining L ∧ c = copy L := by
  simp only [mirrors] at e
  cases q : real.runs i n <;> rw [q] at e <;> cases e
  exact ⟨_, rfl, rfl⟩
theorem of_live {c} (e : mirrors real i n = .live c) : ∃ L, real.runs i n = .live L ∧ c = copy L := by
  simp only [mirrors] at e
  cases q : real.runs i n <;> rw [q] at e <;> cases e
  exact ⟨_, rfl, rfl⟩
theorem mem_read {k S φ r} (hl : Local (split G) S φ) (hr : r ∈ ends X M (boxM (.read rid S k φ)) s) :
    r.1 = φ (s.2.2.table rid) ∧ r.2.1 = s.1 ∧ r.2.2.1 = s.2.1 ∧ Reads s.2.2 r.2.2.2 rid S fun t => φ t = φ (s.2.2.table rid) := by
  rw [ends, below_box, Cells.box, PMF.pure_map, PMF.mem_support_pure_iff] at hr
  subst hr
  exact ⟨rfl, rfl, rfl, reads_one hl _ _⟩
/-- A read of a spoiled name, or one that adds no test. -/
theorem Pre.read (h : Pre X M T₀ V sim s) {k S φ r} (hl : Local (split G) S φ) (al : Along X T₀.tab rid S)
    (q : sim.world rid ≠ none ∨ ∀ t t', φ t = φ t') (hr : r ∈ ends X M (boxM (.read rid S k φ)) s) : Pre X M T₀ V sim r.2 := by
  obtain ⟨-, a, b, c⟩ := mem_read hl hr
  exact ⟨b ▸ h.grows, a ▸ h.sane, a ▸ h.kept.quiet h.sane.tidy c al (q.imp id fun q t => q _ _), a ▸ h.copies, h.named⟩
theorem delta_local : Local (split G) {v.rid} (deltaOf sim P v) := fun a b e => by
  have (w : G.Table × G.Cars × G.Track) : testedOn (E := E) P v (a.mix w.1, w.2.1) = testedOn (E := E) P v (b.mix w.1, w.2.1) := by
    funext c d
    unfold testedOn
    rw [values_local P w.2.1 (agree_mix (k := w.1) e fun _ _ => rfl)]
  simp only [deltaOf, this]
theorem Pre.delta (h : Pre X M T₀ V sim s) (al : Along X T₀.tab v.rid {v.rid}) {r} (hr : r ∈ ends X M (deltaB sim P v) s) : Pre X M T₀ V sim r.2 := by
  refine h.read (k := .blinds) (φ := deltaOf sim P v) delta_local al ?_ hr
  by_cases q : sim.world v.rid = none
  exacts [.inr fun _ _ => by simp only [deltaOf, q, Option.map_none], .inl q]
theorem After.less {V'} (h : After X M V' sim s) (e : V ⊆ V') : After X M V sim s := fun k => ⟨(h k).1, fun v hv => (h k).2 v (e hv)⟩

variable (fine : Fine E X M)
include fine

omit fine in
/-- A run of a spoiled batch has spoken. -/
theorem post_late (h : Pre X M T₀ V sim ((real, aux), (T, tb), B)) (e : sim.runs i n = some L) {o L' T₁ B' tbl} (g : Grows T.tab T₁.tab)
    (vr : v.rid = L.view.rid) (nv : Leads X T₁.tab L.req.prog L.view.rid v) (sp : Spoke E T₁.tab B B' L.view.rid { L with view := v } tbl i o L') :
    After X M (insert v V) { sim with runs := put sim.runs i n (some L') } ((real, aux), (T₁, tb), B') := fun sane => by
  have gr := h.grows.trans g
  have k := h.kept.mono gr
  obtain ⟨⟨y, a, b, -⟩, w⟩ := k.lives i n L e
  have nl : NamedL X T₁.tab { L with view := v } := ⟨y, a, vr ▸ b, vr ▸ nv⟩
  have : Kept X T₁.tab sim real aux B' ∧ NamedL X T₁.tab L' ∧ L'.view.rid = L.view.rid := by
    unfold Spoke at sp
    split_ifs at sp
    · obtain ⟨m, z, -, rfl, -, rd⟩ := sp
      exact ⟨k.quiet sane.tidy rd (vr ▸ nl.named.both) (.inl w), nl, vr⟩
    · obtain ⟨-, rfl, rfl⟩ := sp
      exact ⟨k, nl, vr⟩
  obtain ⟨k', c, d⟩ := this
  refine ⟨{ k' with lives := fun j m L₁ q => ?_, logs := fun rid a b => ⟨(k'.logs rid a b).said, (k'.logs rid a b).verdict, (k'.logs rid a b).log⟩ },
    fun u hu => hu.elim (· ▸ nl.named) fun c => (h.named u c).mono gr⟩
  dsimp only at q
  rw [put_is] at q
  split_ifs at q
  exacts [Option.some.inj q ▸ ⟨c, d ▸ w⟩, k'.lives j m L₁ q]

theorem good_go (h : Good X M V x s) {r} (hr : r ∈ ends X M ((coreB X M).go i n x) s) (ok : ¬ r.1.2.bad) : Good X M V r.1.2 r.2 := by
  obtain ⟨T₀, h⟩ := h
  obtain ⟨⟨real, aux⟩, ⟨T, tb⟩, B⟩ := s
  simp only [coreB, hyb] at hr
  split at hr
  · rename_i L e
    obtain ⟨y, hy, -, -, k⟩ := done_ends hr ok
    rw [ends, mem_lawWith_map, below_owned] at hy
    obtain ⟨_, hw, rfl⟩ := hy
    obtain ⟨w, hw', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    obtain ⟨a, b⟩ := mem_speaksP (cellwise_tableB _ _ _) hw'
    obtain ⟨⟨_, -, -, c⟩, -⟩ := h.kept.lives i n L e
    exact k V ((post_late h e a rfl (c.mono (h.grows.trans a)) b).less (Set.subset_insert _ _))
  · rename_i e
    obtain ⟨y, hy, odd, -, k⟩ := done_ends hr ok
    simp only [e] at hy
    split at hy
    · cases ‹none = some _›
    · rename_i c _ e'
      obtain ⟨L, eL, rfl⟩ := of_joining (real := real) (h.copies ▸ e')
      split_ifs at hy
      · obtain rfl := mem_lawWith_pure.1 hy; exact (odd trivial).elim
      obtain ⟨o, ho, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      rw [below_up] at ho
      simp only [plusB, eL] at ho
      split_ifs at ho
      · simp only [lawWith_map, deep_owned, PMF.map_comp, PMF.mem_support_map_iff] at ho
        obtain ⟨w, hw, rfl⟩ := ho
        obtain ⟨a, b⟩ := mem_speaksP (cellwise_real _ _) hw
        have el : living (real.runs i n) = some L := by rw [eL]; rfl
        have vw : w.1.2.view = L.view := by
          unfold Spoke at b
          split_ifs at b
          · obtain ⟨_, _, -, b, -⟩ := b; rw [b]
          · rw [b.2.1]
        dsimp only [Function.comp_apply] at hz
        rw [vw] at hz
        exact k V ((post_said fine h el a rfl ((h.sane.namedL el).named.mono (h.grows.trans a)) b hz).less (Set.subset_insert _ _))
      · rw [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at ho
        exact (odd (by rw [ho])).elim
    · obtain rfl := mem_lawWith_pure.1 hy; exact (odd trivial).elim

theorem good_reply (h : Good X M V x s) {e r} (hr : r ∈ ends X M ((coreB X M).reply i n e x) s) (ok : ¬ r.1.2.bad) :
    Good X M (V ∪ {v | ∃ o, r.1.1 = some (v, o)}) r.1.2 r.2 := by
  obtain ⟨T₀, h⟩ := h
  obtain ⟨⟨real, aux⟩, ⟨T, tb⟩, B⟩ := s
  have sub {v o a} (q : a = some (v, o)) : V ∪ {w | ∃ o', a = some (w, (o' : Option G.Msg))} ⊆ insert v V := fun w hw =>
    hw.elim .inr fun ⟨_, c⟩ => .inl (by rw [q] at c; cases c; rfl)
  have sub' {a : Option (G.View × Option G.Msg)} (q : a = none) : V ∪ {w | ∃ o', a = some (w, o')} ⊆ V := fun w hw =>
    hw.elim id fun ⟨_, c⟩ => by rw [q] at c; cases c
  simp only [coreB, hyb] at hr
  split at hr
  · rename_i L eL
    obtain ⟨y, hy, odd, ans, k⟩ := done_ends hr ok
    rw [ends, mem_lawWith_map, below_owned] at hy
    obtain ⟨_, hw, rfl⟩ := hy
    obtain ⟨w, hw', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    obtain ⟨⟨_, -, -, c⟩, -⟩ := h.kept.lives i n L eL
    obtain ⟨a, ⟨b, b'⟩ | ⟨v, o, b, sp, ld⟩⟩ := mem_hearsP (cellwise_tableB _ _ _) hw'
    · refine k _ (After.less (fun sane => ?_) (sub' (ans.trans (congrArg Prod.fst b))))
      have : put x.sim.runs i n (some w.1.2) = x.sim.runs := by
        funext j m; rw [put_is, b]; split_ifs with q
        exacts [by rw [q.1, q.2, eL], rfl]
      dsimp only
      rw [this, b']
      exact ⟨h.kept.mono (h.grows.trans a), fun v hv => (h.named v hv).mono (h.grows.trans a)⟩
    · obtain ⟨l₁, l₂⟩ := ld _ h.grows c (not_not.1 odd)
      exact k _ ((post_late h eL a l₂ l₁ sp).less (sub (ans.trans b)))
  · rename_i eN
    obtain ⟨y, hy, odd, ans, k⟩ := done_ends hr ok
    simp only [eN] at hy
    split at hy
    · cases ‹none = some _›
    · rename_i c _ e'
      obtain ⟨L, eL, rfl⟩ := of_live (real := real) (h.copies ▸ e')
      split_ifs at hy
      · obtain rfl := mem_lawWith_pure.1 hy; exact (odd trivial).elim
      obtain ⟨o, ho, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      have el : living (real.runs i n) = some L := by rw [eL]; rfl
      have still {T₁ : Tape G} (a : Grows T.tab T₁.tab) (q : o = (none, (real, aux), (T₁, tb), B)) : Good X M (V ∪ {v | ∃ o, r.1.1 = some (v, o)}) r.1.2 r.2 := by
        subst q
        obtain rfl := mem_lawWith_pure.1 hz
        exact k _ (After.less (Pre.after (T₀ := T₀) { h with grows := h.grows.trans a }) (sub' ans))
      rw [below_up] at ho
      simp only [plusB, eL] at ho
      split_ifs at ho with c
      · simp only [lawWith_map, deep_owned, PMF.map_comp, PMF.mem_support_map_iff] at ho
        obtain ⟨w, hw, rfl⟩ := ho
        obtain ⟨x₀, p₁, p₂, p₃⟩ := h.sane.namedL el
        obtain ⟨a, ⟨b, b'⟩ | ⟨v, o, b, sp, ld⟩⟩ := mem_hearsP (cellwise_real _ _) hw
        · refine still a ?_
          have : put real.runs i n (.live L) = real.runs := by
            funext j m; rw [put_is]; split_ifs with q
            exacts [by rw [q.1, q.2, eL], rfl]
          simp only [Function.comp_apply, b, b', this]
        · obtain ⟨l₁, l₂⟩ := ld _ h.grows p₃ c.2
          dsimp only [Function.comp_apply] at hz ans
          rw [b] at hz ans
          exact k _ ((post_said fine h el a l₂ ⟨x₀, _, p₁, l₂ ▸ h.grows.trans a _ _ p₂, l₂ ▸ l₁⟩ sp hz).less (sub ans))
      · rw [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at ho
        exact still (.refl _) ho
    · obtain rfl := mem_lawWith_pure.1 hy; exact (odd trivial).elim

theorem good_finish (h : Good X M V x s) {r} (hr : r ∈ ends X M ((coreB X M).finish i n x) s) (ok : ¬ r.1.bad) : Good X M V r.1 r.2 := by
  obtain ⟨T₀, h⟩ := h
  obtain ⟨⟨real, aux⟩, ⟨T, tb⟩, B⟩ := s
  simp only [coreB, hyb] at hr
  obtain ⟨r', hr', rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨y, hy, odd, -, k⟩ := done_ends hr' ok
  refine k V ?_
  split at hy
  · rename_i c e'
    obtain ⟨L, eL, rfl⟩ := of_live (real := real) (h.copies ▸ e')
    split_ifs at hy
    · obtain ⟨o, ho, rfl⟩ := mem_lawWith_map.1 hy
      have el : living (real.runs i n) = some L := by rw [eL]; rfl
      rw [below_up] at ho
      simp only [plusB, eL] at ho
      split_ifs at ho with c d
      · simp only [lawWith_map, boxD, lawWith_call, deep, Lock.beside, Cells.box, PMF.pure_map, PMF.mem_support_pure_iff] at ho
        subst ho
        intro sane
        have k := h.kept.mono h.grows
        have rd := reads_one (E := E) (k := .result) (S := {L.view.rid}) (φ := fun t => L.result ((plugR real t).table L.req.prog) i)
          (fun a b e => by simp only [Live.result, Live.world, (agree_at (cellwise_real real _ _ _ _ e) rfl).1]) B L.view.rid
        have fr := k.reads sane.tidy rd ((h.sane.namedL el).named.mono h.grows).first
        refine ⟨{ k with fair := fr.1, owned := fr.2, las := ⟨k.las.1, fun j m L' q => ?_⟩, logs := fun rid w p => ?_ },
          fun v hv => (h.named v hv).mono h.grows⟩
        · dsimp only at q
          rw [put_is] at q
          split_ifs at q
          exacts [(nomatch q), k.las.2 j m L' q]
        · have q : rid ≠ L.view.rid := by rintro rfl; exact p i n _ (by dsimp only; rw [put_is, if_pos ⟨rfl, rfl⟩])
          refine (k.logs rid w (noPass_put (by rw [eL]; nofun) rfl p)).frame (fun _ c _ => c) (fun _ c _ => c) rfl rfl (fun j C c => ?_)
            fun t => by rw [rd.other _ q]
          simp only [St, put_is]
          refine exists₂_congr fun m L' => and_congr_left fun b => ?_
          split_ifs with d
          · refine iff_of_false nofun fun a => q ?_
            rw [d.1, d.2, el] at a
            rw [← c, ← b, ← Option.some.inj a]; rfl
          · rfl
      · obtain ⟨y₀, p, -⟩ := h.sane.namedL el
        refine (d ⟨not_not.1 odd, fun q a => ((fine.robust _ _ p).2.2.1 q ?_).elim⟩).elim
        unfold Program.target at a
        split at a
        exacts [⟨_, _, _, ‹_›⟩, nomatch a]
      · rw [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at ho
        subst ho
        exact h.after
    · obtain rfl := mem_lawWith_pure.1 hy; exact (odd trivial).elim
  · obtain rfl := mem_lawWith_pure.1 hy; exact (odd trivial).elim

end RobustTools.Proof.Batch.Boxed
