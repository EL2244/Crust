import LargeTables.Proof.Engine.Shift.Defs
import LargeTables.Proof.Engine.Move.GivenStep
import LargeTables.Proof.Engine.Tests.Lists

/-! # Given wires -/
noncomputable section
namespace LargeTables.Engine.Move
open Finset Function Classical Common LargeTables.Setting Tests
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z s s' : Pub G} {τ : Log G} {η : ℝ} {ω : Omega G} {fake moved : Bool}

variable (C C') in
/-- The peeks at outputs have answers that the mode can give. -/
def Answered (fake : Bool) (ω : Omega G) (τ : Log G) : Prop := ∀ e ∈ τ, match e.1 with
  | .first .. | .result .. => answer C C' fake false ω e.1 e.2 ≠ 0
  | _ => True
theorem answered_of_weight (h : (world C C' fake moved).weight ω τ ≠ 0) : Answered C C' fake ω τ := fun e he => by
  have := factor_ne h he
  obtain ⟨q, r⟩ := e
  cases q <;> first | trivial | exact this
theorem Answered.mono {τ' : Log G} (h : Answered C C' fake ω τ') (le : ∀ e ∈ τ, e ∈ τ') : Answered C C' fake ω τ := fun e he => h e (le e he)
/-- Each result is what was made for its party. -/
def Results (τ : Log G) : Prop := ∀ j p S made r, ⟨.result j p S made, r⟩ ∈ τ → r = (made.map (· j)).getD fun _ _ => none
/-- Past runs, their fakes and the first passes on names read the given values of the public state, and each result is what was made for its party. -/
structure Givens (C' : Finset G.H) (z : Pub G) (τ : Log G) : Prop where
  given : ∀ rid j p, z.past rid j = some p → ∀ ρ x, p.L.given ρ x = z.given p.L.prog ρ x j
  fake : ∀ rid j p, z.past rid j = some p → ∀ ρ x, p.fake ρ x = (G.kind ρ).fill (p.L.prog.shape ρ x).used C' 0 (z.given p.L.prog ρ x) j
  first : ∀ Pr S y m, ⟨.first Pr S y, m⟩ ∈ τ → y = z.given Pr
  results : Results τ
/-- All that the program reads of the store and of outputs stands. -/
def Settled (s : Pub G) (Pr : G.Program) : Prop := ∀ ρ x, match Pr.role ρ x with
  | .stored l => G.storedAt ρ l = (Pr.shape ρ x).used → (s.store ρ l).isSome
  | .carried _ g _ _ => (s.made g).isSome
  | _ => True
theorem Settled.later {Pr : G.Program} (h : Settled s Pr) (k : Later s s') : s'.given Pr = s.given Pr ∧ Settled s' Pr := by
  refine ⟨funext fun ρ => funext fun x => funext fun j => ?_, fun ρ x => ?_⟩
  · have := h ρ x
    simp only [Pub.given, Program.given]
    split
    · rename_i l e
      rw [e] at this
      split_ifs with c
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (this c); rw [hy, k.store _ _ _ hy]
      · rfl
    · rename_i e
      rw [e] at this
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 this
      simp only [Pub.outs, hm, k.made _ _ hm]
    · rfl
  · have := h ρ x
    split <;> rename_i e
    · rw [e] at this
      exact fun c => let ⟨y, hy⟩ := Option.isSome_iff_exists.1 (this c); by rw [k.store _ _ _ hy]; rfl
    · rw [e] at this
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 this
      rw [k.made _ _ hm]; rfl
    · trivial
structure Held (C' : Finset G.H) (s : Pub G) (τ : Log G) : Prop where
  memory : ∀ i g, (s.memory i g = fun _ _ => none) ∨ ((s.made g).isSome ∧ s.memory i g = s.outs i g)
  runs : ∀ j n p a, s.runs j n = some (p, a) → Settled s p.L.prog ∧ (∀ ρ x, p.L.given ρ x = s.given p.L.prog ρ x j) ∧
    ∀ ρ x, p.fake ρ x = (G.kind ρ).fill (p.L.prog.shape ρ x).used C' 0 (s.given p.L.prog ρ x) j
  first : ∀ Pr S y m, ⟨.first Pr S y, m⟩ ∈ τ → Settled s Pr ∧ y = s.given Pr
theorem held (reach : Reach C C' X z τ) : Results τ → Held C' z τ := by
  refine Reach.steps (I := fun z τ => Results τ → Held C' z τ) (fun _ => ⟨fun _ _ => .inl rfl, by simp, by simp⟩) (fun s τ c r s' τ' _ ih st res => ?_) reach
  have H := ih fun j p S made r h => res j p S made r (st.prefix.subset h)
  have k := st.grows
  have o := outline st
  have old (i g) (e : s'.memory i g = s.memory i g) : (s'.memory i g = fun _ _ => none) ∨ ((s'.made g).isSome ∧ s'.memory i g = s'.outs i g) := by
    rcases H.memory i g with a | ⟨a, b⟩
    · exact .inl (e.trans a)
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 a
      exact .inr ⟨by rw [k.made _ _ hm]; rfl, by rw [e, b]; simp only [Pub.outs, hm, k.made _ _ hm]⟩
  refine ⟨fun i g => ?_, fun j n p' a' h => ?_, fun Pr S y m h => ?_⟩
  · rcases o.memory with e | ⟨i', p, S, r, he, e⟩
    · exact old i g (by rw [e])
    by_cases c : i = i' ∧ g = p.L.now
    · obtain ⟨rfl, rfl⟩ := c
      have := res _ _ _ _ _ he
      rw [e, update_self, update_self, this]
      cases x : s'.made p.L.now with
      | none => exact .inl rfl
      | some m => exact .inr ⟨rfl, by simp only [Pub.outs, x]⟩
    · refine old i g ?_
      rw [e]
      by_cases c' : i = i'
      · subst c'; rw [update_self, update_of_ne fun x => c ⟨rfl, x⟩]
      · rw [update_of_ne c']
  · rcases o.runs j n p' a' h with ⟨p, a, hp, e₁, e₂, e₃⟩ | ⟨y, rid, priv, rfl, some⟩
    · obtain ⟨a₁, a₂, a₃⟩ := H.runs j n p a hp
      rw [e₁, e₂, e₃, (a₁.later k).1]
      exact ⟨(a₁.later k).2, a₂, a₃⟩
    · have key (ρ : G.Rg) (x : G.Wire ρ) : (match y.prog.role ρ x with
          | .stored l => G.storedAt ρ l = (y.prog.shape ρ x).used → (s.store ρ l).isSome
          | .carried _ g _ _ => (s.made g).isSome
          | _ => True) ∧ y.prog.given j s.store (s.memory j) ρ x = y.prog.given j s.store (s.outs j) ρ x := by
        have := some ρ x
        simp only [Program.given] at this ⊢
        generalize y.prog.role ρ x = u at this ⊢
        cases u with
        | stored l => exact ⟨fun c => by simpa [c] using this, rfl⟩
        | carried ρ' g x' m =>
          rcases H.memory j g with a | ⟨a, b⟩
          · simp [a] at this
          · exact ⟨a, by simp only [b]⟩
        | _ => exact ⟨trivial, rfl⟩
      have st : Settled s y.prog := fun ρ x => (key ρ x).1
      show Settled s' y.prog ∧ (∀ ρ x, _ = s'.given y.prog ρ x j) ∧ ∀ ρ x, _ = (G.kind ρ).fill (y.prog.shape ρ x).used C' 0 (s'.given y.prog ρ x) j
      rw [(st.later k).1]
      exact ⟨(st.later k).2, fun ρ x => congrArg (·.getD 0) (key ρ x).2, fun _ _ => rfl⟩
  · rcases o.firsts Pr S y m h with h | ⟨j, n, p, a, hp, rfl, rfl⟩
    · obtain ⟨a, b⟩ := H.first Pr S y m h
      exact ⟨(a.later k).2, b.trans (a.later k).1.symm⟩
    · have a := (H.runs j n p a hp).1
      exact ⟨(a.later k).2, (a.later k).1.symm⟩
/-- A name with a first pass has its peek. -/
theorem first_peek (reach : Reach C C' X z τ) : ∀ rid, z.first rid ≠ none → ∃ Pr S y m j p S' made r, ⟨.first Pr S y, m⟩ ∈ τ ∧ ⟨.result j p S' made, r⟩ ∈ τ ∧
    S'.runs = S.runs ∧ p.L.rid = rid := by
  refine Reach.steps (I := fun z τ => ∀ rid, z.first rid ≠ none → ∃ Pr S y m j p S' made r, ⟨.first Pr S y, m⟩ ∈ τ ∧ ⟨.result j p S' made, r⟩ ∈ τ ∧
    S'.runs = S.runs ∧ p.L.rid = rid) (fun _ h => absurd rfl h) (fun s τ c r s' τ' _ ih st rid h => ?_) reach
  rcases (outline st).first rid h with h | h
  · obtain ⟨Pr, S, y, m, j, p, S', made, r, a, b, e⟩ := ih rid h
    exact ⟨Pr, S, y, m, j, p, S', made, r, st.prefix.subset a, st.prefix.subset b, e⟩
  · exact h
/-- With real values a result is what the first pass has made. -/
theorem result_real (g : Given G C C' X η) (reach : Reach C C' X z τ) (F : Facts C X z τ) (K : Kept C z τ) (ans : Answered C C' false ω τ) {j p S r}
    (he : ⟨.result j p S (z.made p.L.now), r⟩ ∈ τ) (tk : p.L.taken = p.L.levels + 4) (f : z.first p.L.rid ≠ none) :
    r = ((z.made p.L.now).map (· j)).getD fun _ _ => none := by
  obtain ⟨Pr, S₀, y, m, j₁, p₁, S₁, made₁, r₁, h₀, h₁, same, rid₁⟩ := first_peek reach _ f
  obtain ⟨j₀, p₀, own₀, rfl, tk₀, B₀, -, made⟩ := F.firsts _ S₀ y m h₀
  obtain ⟨own, B, -⟩ := F.peeks _ he j p S rfl
  obtain ⟨own₁, -⟩ := F.peeks _ h₁ j₁ p₁ S₁ rfl
  have rid₀ : p₀.L.rid = p.L.rid := by
    obtain ⟨q, a, -, e, -⟩ := B₀ j₁ p₁ (same ▸ own₁)
    obtain ⟨_, _, -, -, -, x⟩ := past_ok F a
    rw [← rid₁, e, upto_rid, x]
  rw [rid₀] at B₀
  obtain ⟨q, hq, le, eq, -⟩ := B j p own
  obtain ⟨q₀, hq₀, le₀, eq₀, -⟩ := B₀ j₀ p₀ own₀
  obtain ⟨_, _, -, -, ok, -⟩ := past_ok F hq
  obtain ⟨_, _, -, -, ok₀, -⟩ := past_ok F hq₀
  have one := F.one _ j j₀ q q₀ hq hq₀
  have pp : p.L.prog = q.L.prog := by rw [eq]; rfl
  have pp₀ : p₀.L.prog = q.L.prog := by rw [eq₀]; exact one.symm
  have lv : p.L.levels = q.L.prog.depth + 1 + q.L.prog.height := by simp only [Live.levels, pp]
  have lv₀ : p₀.L.levels = q.L.prog.depth + 1 + q.L.prog.height := by simp only [Live.levels, pp₀]
  have four : pubs q.L.prog (q.L.prog.depth + 1 + q.L.prog.height + 4) = q.L.prog.height + 3 := by unfold pubs; split_ifs <;> omega
  have others₀ := (K.tight _ h₀ j₀ p₀ own₀).2.2 (by omega)
  have now : p₀.L.now = p.L.now := by
    rw [eq, eq₀, upto_now, upto_now, tk, tk₀, lv, lv₀, ← one, four]
    by_cases c : j = j₀
    · subst c; cases (Option.mem_def.1 hq).symm.trans hq₀; rfl
    obtain ⟨u, a, b, d⟩ := others₀ j ok.honest c
    obtain ⟨q', a', le', eq', -⟩ := B₀ j u a
    cases (Option.mem_def.1 hq).symm.trans a'
    rw [pp₀] at d
    rw [le_digest (p := p₀) ⟨le₀, eq₀⟩ (by rw [pp₀, tk₀, lv₀, four]), ← d,
      le_digest (p := u) ⟨le', eq'⟩ (by rw [eq', upto_prog, upto_taken]; exact (pubs_three _).ge.trans (Tests.pubs_mono _ (lv₀ ▸ b)))]
  have full₀ : Tests.Full C S₀ q.L.prog.depth := fun l hl => by
    by_cases c : l = j₀
    · exact ⟨p₀, c ▸ own₀, by omega⟩
    · obtain ⟨u, a, b, -⟩ := others₀ l hl c; exact ⟨u, a, by omega⟩
  have a₀ := pure_ne (ans _ h₀)
  have a₁ := pure_ne (ans _ he)
  simp only [Bool.false_eq_true, if_false] at a₀ a₁
  rw [← now, made, a₀, a₁]
  funext ρ x
  simp only [Option.map_some, Option.getD_some, Live.outs, pp, pp₀, Snap.vectors]
  rw [Ring.extend_mem _ (mem_compl.2 ok.honest), points_eq g F hq B₀ full₀ false ω.1 ok.honest, snap_points F hq hq, table_eq F he rfl hq]
  have := upto_points (C' := C') q (good_of g F hq) (k := p.L.taken) (by omega) false ((z.snap q).table C C' ω.1) j
  rw [← eq] at this
  simp only [Past.as, Bool.false_eq_true, if_false] at this
  rw [this]
theorem results (hF : StepFacts) (g : Given G C C' X η) (reach : Reach C C' X z τ) (good : z.Good) (ans : Answered C C' fake ω τ) : Results τ := by
  cases fake
  swap
  · exact fun j p S made r h => by simpa using pure_ne (ans _ h)
  induction reach with
  | start => simp [Results]
  | @step s τ c r τ' w path ih =>
    have st := step_of_path path
    have reach := Reach.step c w path
    intro j p S made r' h
    rcases (outline st).results j p S made r' h with h | ⟨rfl, tk, f⟩
    · exact ih (st.grows.good good) (ans.mono fun _ he => st.prefix.subset he) j p S made r' h
    · exact result_real g reach (hF G C C' X η g _ _ reach good.1) (stepKept hF G C C' X η g _ _ reach good) ans h tk f
theorem givens (hF : StepFacts) (g : Given G C C' X η) (reach : Reach C C' X z τ) (good : z.Good) (ans : Answered C C' fake ω τ) : Givens C' z τ :=
  have R := results hF g reach good ans
  have H := held reach R
  ⟨fun _ j p h => let ⟨n, a, _, e⟩ := past_run h; (H.runs j n p a e).2.1, fun _ j p h => let ⟨n, a, _, e⟩ := past_run h; (H.runs j n p a e).2.2,
    fun Pr S y m h => (H.first Pr S y m h).2, R⟩
theorem store_fits (reach : Reach C C' X z τ) : ∀ ρ l y, z.store ρ l = some y → (G.kind ρ).Fits univ (G.f + #(G.storedAt ρ l) - 1) y :=
  Reach.steps (I := fun z _ => ∀ ρ l y, z.store ρ l = some y → (G.kind ρ).Fits univ (G.f + #(G.storedAt ρ l) - 1) y) (by simp)
    (fun _ _ _ _ _ _ _ ih st ρ l y h => ((outline st).store ρ l y h).elim (ih ρ l y) id) reach
theorem made_peek (reach : Reach C C' X z τ) : ∀ g m, z.made g = some m → ∃ Pr S y, ⟨.first Pr S y, some m⟩ ∈ τ :=
  Reach.steps (I := fun z τ => ∀ g m, z.made g = some m → ∃ Pr S y, ⟨.first Pr S y, some m⟩ ∈ τ) (by simp)
    (fun _ _ _ _ _ _ _ ih st g m h => ((outline st).made g m h).elim (fun h => let ⟨Pr, S, y, a⟩ := ih g m h; ⟨Pr, S, y, st.prefix.subset a⟩) id) reach
theorem fits_congr {ρ : G.Rg} {S : Finset G.H} {d : ℕ} {y y' : G.H → G.P ρ} (h : (G.kind ρ).Fits S d y) (e : ∀ l ∈ S, y' l = y l) : (G.kind ρ).Fits S d y' :=
  let ⟨f, a, b⟩ := h; ⟨f, a, fun l hl => (b l hl).trans (e l hl).symm⟩
/-- The wires of a program fit their degrees, if given wires and all wires with slices do. -/
theorem prog_fits {Pr : G.Program} (good : Pr.Good) {S : Finset G.H} {y : G.H → G.Pts} {d : G.H → G.Drafts} {a : G.H → (ρ : G.Rg) → G.Wire ρ → G.P ρ}
    {sl : G.H → G.Pts} (e : ∀ l ∈ S, y l = Pr.points l (d l) (a l) (sl l)) (fit : Pr.FitsOn S y) {ρ : G.Rg} (x : G.Wire ρ)
    (giv : ¬ Pr.output ρ x → (G.kind ρ).Fits S ((Pr.shape ρ x).deg G.f) (a · ρ x)) : (G.kind ρ).Fits S ((Pr.shape ρ x).deg G.f) (y · ρ (.prog x)) := by
  have w := (good.wires ρ x).2.2
  have two := good.depth
  cases r : Pr.role ρ x with
  | idle => exact fits_congr (Ring.Has.zero _ S _).fits fun l hl => by simp only [e l hl, Program.points, r]
  | stored | carried => rw [r] at w; exact fits_congr (giv w) fun l hl => by simp only [e l hl, Program.points, r]
  | known m =>
    rw [r] at w
    refine fits_congr (((G.kind ρ).has_known m S).mono ?_).fits fun l hl => by simp only [e l hl, Program.points, r]
    simp only [Ring.Shape.deg, w.1, card_univ]; omega
  | drawn | chosen => exact fit ρ (.prog x) (by simp [Program.slice, r]) nofun
  | kept n => rw [r] at w; exact fit ρ (.prog x) (by simp only [Program.slice, r]; omega) nofun
  | parity ρ' l h =>
    rw [r] at w
    replace w : (Pr.shape ρ x).used = univ ∧ Pr.liftRound l ≠ 0 := w
    cases h
    obtain ⟨m₁, h₁⟩ := Ring.fits_iff.1 (fit ρ' (.seed l) (by simp [Program.slice, Program.isSome_of_liftRound w.2]) nofun)
    obtain ⟨m₂, h₂⟩ := Ring.fits_iff.1 (fit ρ' (.root l) w.2 nofun)
    refine fits_congr ((((h₁.mono (Ring.Shape.deg_le ..)).add (h₂.mono (Ring.Shape.deg_le ..))).red (G.down ρ' l)).mono ?_).fits fun j hj => by
      simp only [e j hj, Program.points, r]
    simp only [Ring.Shape.deg, w.1, card_univ, le_refl]
/-- The points in a snapshot, where all honest parties run one program. -/
theorem snap_eq {S : Snap G} {Pr : G.Program} (all : ∀ l ∉ C, ∃ q, S.runs l = some q ∧ q.L.prog = Pr) (t : G.Table) :
    ∃ (q : G.H → Past G) (d : G.H → G.Drafts) (sl : G.H → G.Pts), ∀ l ∈ Cᶜ, S.runs l = some (q l) ∧
      S.points C C' fake t l = Pr.points l (d l) ((q l).as C' fake l).given (sl l) := by
  by_cases ne : Cᶜ = ∅
  · exact ⟨fun _ => ⟨{ prog := Pr, rid := Classical.arbitrary _, priv := 0, given := 0 }, 0, []⟩, 0, 0, by simp [ne]⟩
  obtain ⟨l₀, h₀⟩ := nonempty_iff_ne_empty.2 ne
  haveI : Nonempty (Past G) := ⟨(all l₀ (mem_compl.1 h₀)).choose⟩
  choose! q hq using all
  refine ⟨q, fun l => ((q l).as C' fake l).drafts (S.table C C' t) l, fun l => ((q l).as C' fake l).slices, fun l hl => ⟨(hq l (mem_compl.1 hl)).1, ?_⟩⟩
  simp only [Snap.points, (hq l (mem_compl.1 hl)).1, Option.map_some, Option.getD_some, Live.points, ← (hq l (mem_compl.1 hl)).2]
  cases fake <;> rfl
theorem given_fits (hF : StepFacts) (g : Given G C C' X η) (reach : Reach C C' X z τ) (good : z.Good) (sound : Sound C C' false ω τ)
    (ans : Answered C C' false ω τ) (Pr : G.Program) (ρ : G.Rg) (x : G.Wire ρ) : (G.kind ρ).Fits univ ((Pr.shape ρ x).deg G.f) (z.given Pr ρ x) := by
  have F := hF G C C' X η g z τ reach good.1
  have zero {y : G.H → G.P ρ} (h : ∀ l, y l = 0) : (G.kind ρ).Fits univ ((Pr.shape ρ x).deg G.f) y := fits_congr (Ring.Has.zero _ _ _).fits fun l _ => h l
  cases r : Pr.role ρ x with
  | stored l =>
    by_cases c : G.storedAt ρ l = (Pr.shape ρ x).used
    · cases e : z.store ρ l with
      | none => exact zero fun j => by simp [Pub.given, Program.given, r, e]
      | some y => exact fits_congr (by simpa only [c, Ring.Shape.deg] using store_fits reach ρ l y e) fun j _ => by simp [Pub.given, Program.given, r, e, c]
    · exact zero fun j => by simp [Pub.given, Program.given, r, c]
  | carried ρ' g' x' map =>
    cases e : z.made g' with
    | none => exact zero fun j => by simp [Pub.given, Program.given, r, Pub.outs, e]
    | some m =>
      obtain ⟨P₀, S, y, he⟩ := made_peek reach g' m e
      have a := pure_ne (ans _ he)
      simp only [Bool.false_eq_true, if_false, Option.some.injEq] at a
      by_cases c : P₀.output ρ' x' ∧ (P₀.shape ρ' x').used = (Pr.shape ρ x).used
      swap
      · refine zero fun j => ?_
        by_cases o : P₀.output ρ' x'
        · simp [Pub.given, Program.given, r, Pub.outs, e, a, o, not_and.1 c o]
        · simp [Pub.given, Program.given, r, Pub.outs, e, a, o]
      obtain ⟨j₀, p₀, own₀, rfl, -, B, -⟩ := F.firsts _ S y _ he
      obtain ⟨q₀, hq₀, -, eq₀, -⟩ := B j₀ p₀ own₀
      have pp : p₀.L.prog = q₀.L.prog := by rw [eq₀]; rfl
      obtain ⟨fit, -, all⟩ := sound _ he
      obtain ⟨q, d, sl, hq⟩ := snap_eq (C' := C') (fake := false) (S := S) (Pr := p₀.L.prog) (fun l hl => by
        obtain ⟨u, a, -⟩ := all l hl
        obtain ⟨u', a', -, eq, -⟩ := B l u a
        exact ⟨u, a, by rw [eq, upto_prog, pp]; exact (F.one _ j₀ l q₀ u' hq₀ a').symm⟩) ω.1
      obtain ⟨m₀, h₀⟩ := Ring.fits_iff.1 (prog_fits (pp ▸ good_of g F hq₀) (fun l hl => (hq l hl).2) fit x' fun n => absurd c.1 n)
      have lt : (p₀.L.prog.shape ρ' x').deg G.f < #Cᶜ := (Ring.Shape.deg_le ..).trans_lt (honest_lt g)
      have := ((h₀.extended lt univ).moved map).fits
      simp only [Ring.Shape.deg, c.2] at this
      exact fits_congr this fun j _ => by simp [Pub.given, Program.given, r, Pub.outs, e, a, c.1, c.2, Snap.vectors, Ring.extend]
  | _ => exact zero fun j => by simp [Pub.given, Program.given, r]
theorem checked_fit (hF : StepFacts) (g : Given G C C' X η) (reach : Reach C C' X z τ) (good : z.Good) (sound : Sound C C' fake ω τ)
    (ans : Answered C C' fake ω τ) {rid j p} (hp : z.past rid j = some p) (all : ∀ l ∉ C, (z.past rid l).isSome)
    (fit : (z.last rid p.L.prog).Fits C C' fake ω p.L.prog) :
    Fit p.L.prog.Checked Cᶜ ((z.last rid p.L.prog).points C C' fake ω.1) ((z.last rid p.L.prog).values C C' fake ω.1) := by
  have F := hF G C C' X η g z τ reach good.1
  have gv := givens hF g reach good ans
  have one {l u} (a : z.past rid l = some u) : u.L.prog = p.L.prog := (F.one _ j l p u hp a).symm
  obtain ⟨q, d, sl, hq⟩ := snap_eq (C' := C') (fake := fake) (S := z.last rid p.L.prog) (Pr := p.L.prog)
    (fun l hl => let ⟨u, a⟩ := Option.isSome_iff_exists.1 (all l hl); ⟨u, a, one a⟩) ω.1
  refine Fit.through (fun ρ x hx => ?_) (honest_lt g)
  have up {d y} (h : (G.kind ρ).Fits Cᶜ d y) (le : d ≤ G.f') : (G.kind ρ).Fits Cᶜ G.f' y := let ⟨f, a, b⟩ := h; ⟨f, a.trans le, b⟩
  cases x with
  | prog x =>
    refine up (prog_fits (good_of g F hp) (fun l hl => (hq l hl).2) fit x fun _ => ?_) (Ring.Shape.deg_le ..)
    cases fake
    · obtain ⟨f, a, b⟩ := given_fits hF g reach good sound ans p.L.prog ρ x
      exact ⟨f, a, fun l hl => (b l (mem_univ l)).trans (by rw [← one (hq l hl).1]; exact (gv.given rid l _ (hq l hl).1 ρ x).symm)⟩
    · obtain ⟨m, -, h⟩ := (G.kind ρ).has_fill (p.L.prog.shape ρ x).used C' 0 (z.given p.L.prog ρ x) Cᶜ
      rw [g.card] at h
      exact fits_congr h.fits fun l hl => by rw [← one (hq l hl).1]; exact gv.fake rid l _ (hq l hl).1 ρ x
  | _ => exact up (fit ρ _ hx.1.1 hx.2) (Ring.Shape.deg_le ..)

end LargeTables.Engine.Move
