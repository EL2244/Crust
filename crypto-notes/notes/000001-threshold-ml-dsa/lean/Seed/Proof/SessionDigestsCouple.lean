import Seed.Proof.SessionDigestsOut
/-! # Outside Collide, each call on digests is answered as the simulator answers it -/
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
  {σ : w.State} {σ' : State w Dg} {st : Dict w Dg} {π ρ : Pr} {r : w.τ.Run} {h : In w Dg → Dg}
  {rule : w.Rule} {x : Call w Dg} {o : Option (Post p w.τ)}

/-! ## True values -/
theorem truth_dg (sc : Scene c h z L J σ) (mt : Match c h L σ' σ st) {D : w.Record} (hD : σ.record r = some D) :
    truth σ' r (dgRec c h r.1 D) = Frame.truth σ r D := by
  obtain ⟨π, rfl, -, rfl⟩ := sc.inv.record r D hD
  · funext i y
    unfold truth Frame.truth dgRec
    rcases hd : (σ.mem π).counted i with _ | d
    · simp only [hd]; rfl
    obtain ⟨v, hv⟩ := ((sc.inv.good π).counted i d hd).1
    simp only [hd, Option.map_some, Option.getD_some]
    congr 1
    unfold family Frame.family
    have : ∀ ρ u, (w.attempt ρ, (σ'.mem ρ).joins) = σ.run π → ((σ'.mem ρ).held i =
        some (dgD c h (w.attempt π) d, some u) ↔ (σ.mem ρ).held i = some (d, some u)) := fun ρ u a => by
      have es : w.attempt ρ = w.attempt π := congrArg Prod.fst a
      rw [mt.mem, es]
      refine ⟨fun b => ?_, fun b => by simp only [dgM, b]; rfl⟩
      obtain ⟨⟨d', u'⟩, b1, b2⟩ := Option.map_eq_some_iff.1 b
      obtain ⟨b3, rfl⟩ := Prod.mk.inj b2
      rw [b1, sc.held_inj hv b1 es.symm b3.symm]
    refine congrArg _ (funext fun l => ?_)
    unfold heldAt Frame.heldAt
    refine congrArg _ (funext fun ρ => ?_)
    have ej : (σ'.mem ρ).joins = (σ.mem ρ).joins := by rw [mt.mem]; rfl
    rw [← ej]
    split_ifs with a
    · refine Option.ext fun u => ?_
      have f1 : ∀ {β : Type} (o : Option (β × Option p.Row)) (b : β),
          (o.bind fun x => if x.1 = b then x.2 else none) = some u ↔ o = some (b, some u) := fun o b => by
        rcases o with _ | ⟨b', v⟩
        · simp
        · by_cases e : b' = b <;> simp [e]
      convert this ρ u a.1 using 1 <;> convert f1 _ _ <;> rfl
    · rfl
theorem dom_dg {D : w.Record} : dom (p := p) r.1 (dgRec c h r.1 D).1 = dom (p := p) r.1 D.1 :=
  dom_map _ _ fun _ => dgD c h r.1
theorem value_dg (sc : Scene c h z L J σ) (mt : Match c h L σ' σ st) {D : w.Record} (hD : σ.record r = some D) :
    column σ' r (dgRec c h r.1 D) = Frame.column σ r D := by
  unfold column Frame.column
  rw [truth_dg sc mt hD, dom_dg]

/-! ## The book -/
/-- The rule, read on the book without the calls of H(pad; ·). -/
def bared (rule : w.Rule) : w.Rule := fun b => rule (bare b)
def Keeps (rule : w.Rule) (b : w.Book) : Prop :=
  (∀ y ∈ b.seedTests, rule b y.1 (p.row y.2) false) ∧ ∀ y ∈ b.tailTests, rule b y.1 y.2 true
theorem keeps_after {zs : List w.Call} : Keeps rule (Frame.after rule z zs).book := by
  rw [book_after]
  induction zs with
  | nil => exact ⟨nofun, nofun⟩
  | cons y zs ih =>
    change Keeps rule (Book.step rule _ y)
    unfold Book.step
    split_ifs with a
    · exact a
    · exact ih
def Pads : w.Call → Prop | .hashPad .. => True | _ => False
theorem bare_step {b : w.Book} {y : w.Call} (hy : ¬ Pads y) :
    (bare b).step rule y = bare (b.step (bared rule) y) := by
  have : (bare b).move y = bare (b.move y) := by
    cases y with
    | hashPad => exact absurd trivial hy
    | tail r v => by_cases a : (r, v) ∈ b.tailTests <;> simp [Book.move, bare, a]
    | testTail r v => by_cases a : (r, v) ∈ b.tails <;> simp [Book.move, bare, a]
    | _ => rfl
  unfold Book.step
  rw [this]
  by_cases a : Keeps (bared rule) (b.move y)
  · exact (if_pos a).trans (congrArg bare (if_pos a).symm)
  · exact (if_neg a).trans (congrArg bare (if_neg a).symm)
theorem step_pad (hk : Keeps (bared rule) σ.book) {v j a κ} : Frame.step z σ (bared rule) (.hashPad r v j a κ) =
    { σ with book := { σ.book with asked := insert (r, v, j, a, κ) σ.book.asked } } :=
  congrArg (fun b => { σ with book := b }) (if_pos hk)
theorem step_still {y : w.Call} (h1 : σ.book.move y = σ.book) (h2 : ∀ π u, y ≠ .round π u) (h3 : ∀ t, y ≠ .fix t) :
    Frame.step z σ rule y = σ := by
  cases y with
  | round => exact absurd rfl (h2 _ _)
  | fix => exact absurd rfl (h3 _)
  | _ => simp only [Frame.step, Book.step_of_move h1]

/-! ## Runs and parts come from the first layer -/
def Low : In w Dg → Prop | .run _ => True | .part _ => True | _ => False
theorem low_note {a : In w Dg} (ha : Low a) : a ∈ (note c h st x o).L ↔ a ∈ st.L ∨ a ∈ layer c h st x o 0 := by
  refine mem_union.trans (or_congr_right ⟨fun b => ?_, fun b => mem_biUnion.2 ⟨0, by simp, b⟩⟩)
  obtain ⟨n, -, b⟩ := mem_biUnion.1 b
  rcases n with _ | _ | n
  · exact b
  · exfalso
    cases x with
    | round π y =>
      rcases mem_union.1 b with b | b
      · cases hr : runAfter (st.R π) o with
        | none => simp [hr] at b
        | some r =>
          rw [hr] at b
          obtain ⟨i, -, b⟩ := mem_biUnion.1 b
          split at b
          · rw [mem_singleton.1 b] at ha; exact ha
          · cases b
      · split at b
        · rw [mem_singleton.1 b] at ha; exact ha
        · cases b
    | _ => cases b
  · exfalso
    cases x with
    | round π y =>
      change a ∈ ctxIn c h n o at b
      unfold ctxIn at b
      split at b
      · rw [mem_singleton.1 b] at ha; exact ha
      · rw [mem_singleton.1 b] at ha; exact ha
      · obtain ⟨j, -, b⟩ := mem_biUnion.1 b
        obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toFinset.1 b)
        exact ha
      · rw [mem_singleton.1 b] at ha; exact ha
      · cases b
    | _ => cases b
theorem run_low {ρ' : Option w.τ.Run} {u y} : .run r ∈ low ρ' u (.round π y : Call w Dg) ↔ ρ' = some r := by
  simp only [low, mem_union, mem_biUnion]
  refine ⟨?_, fun a => .inr (by rw [a]; exact mem_insert_self _ _)⟩
  rintro (⟨j, -, a | a⟩ | a)
  · revert a; cases y j <;> simp
  · revert a; cases u <;> simp
  · cases ρ' with
    | none => cases a
    | some r' =>
      rcases mem_insert.1 a with a | a
      · cases a; rfl
      · obtain ⟨i, -, a⟩ := mem_biUnion.1 a
        split at a
        · simp [Option.bind_eq_some_iff] at a
        · cases a

variable (sc : Scene c z'.hash z L J σ) (mt : Match c z'.hash L σ' σ st) (ag : Agrees c L z e z')
  (hL : (note c z'.hash st x (postOf c z'.hash st z σ x)).L ⊆ L) (hJ : (note c z'.hash st x o).J ⊆ J)
include sc hL hJ in
theorem upRun_named {δ} (hδ : δ ∈ named z'.hash st x) : upRun z'.hash st.L δ = upRun z'.hash L δ :=
  pick_stable sc.clear (le_below.trans hL) hJ (known_named hδ)
theorem upRun_same {L₁ L₂ : Finset (In w Dg)} (a : ∀ r, .run r ∈ L₁ ↔ .run r ∈ L₂) : upRun h L₁ = upRun h L₂ :=
  funext fun _ => pick_congr fun r => and_congr_left fun _ => a r
include sc mt in
theorem name_eq {L₁ : Finset (In w Dg)} (h1 : L₁ ⊆ L) (a : ∀ r', .run r' ∈ L₁ ↔ .run r' ∈ st.L ∨ r' = r) :
    name z' σ' r = upRun z'.hash L₁ := by
  have inj := sc.clear.1.mono h1
  funext δ
  rw [name, mt.named]
  split_ifs with b
  · rw [← b.2]; exact (pick_eq inj (fun _ _ => In.run.inj) ((a r).2 (.inr rfl))).symm
  · rcases e : upRun z'.hash st.L δ with _ | r'
    · exact (pick_none.2 fun r' hr' e' => ((a r').1 hr').elim (fun t => pick_none.1 e r' t e')
        fun t => b ⟨e, t ▸ e'⟩).symm
    · rw [← (pick_some e).2]; exact (pick_eq inj (fun _ _ => In.run.inj) ((a r').2 (.inl (pick_some e).1))).symm
include sc mt in
theorem answer_iff (hr : .run r ∈ L) {y} : (π, .run (z'.hash (.run r)), .answer y) ∈ σ'.log ↔
    (π, .run r, .answer y) ∈ σ.log := by
  rw [mt.log, List.mem_map]
  refine ⟨fun ⟨⟨ρ, u, b⟩, h1, h2⟩ => ?_, fun h1 => ⟨_, h1, rfl⟩⟩
  obtain ⟨rfl, h3, h4⟩ : ρ = π ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using h2
  cases b <;> cases h4
  obtain ⟨h5, rfl, -⟩ := sc.inv.log _ _ _ h1
  rw [← sc.run_inj ((sc.mem ρ).run (le_trans (by decide) h5)).1 hr (Ctx.run.inj h3)]
  exact h1
include sc mt in
theorem show_iff {t : Tab w Dg} (ht : .root t ∈ L) {s} : (ρ, .sid s, .show (z'.hash (.root t))) ∈ σ'.log ↔
    ∃ t₀, (ρ, .sid s, .show t₀) ∈ σ.log ∧ t = dgT z'.hash t₀ ∧ .run t₀.run ∈ L := by
  rw [mt.log, List.mem_map]
  refine ⟨fun ⟨⟨ρ', u, b⟩, h1, h2⟩ => ?_, fun ⟨t₀, h1, h2, _⟩ => ⟨_, h1, by rw [h2]; rfl⟩⟩
  obtain ⟨rfl, h3, h4⟩ : ρ' = ρ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using h2
  cases b with
  | «show» t₀ =>
    obtain ⟨-, rfl, h5⟩ := sc.inv.log _ _ _ h1
    cases h3
    exact ⟨t₀, h1, (In.root.inj (sc.clear.1 ((sc.mem ρ').table t₀ h5) ht (Body.show.inj h4))).symm, (sc.table h5).2.2⟩
  | _ => cases h4
end Seed.Session.Real
