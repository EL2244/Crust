import ExactSeeds.Robust.Witness.ProgressControlManyPlay
import ExactSeeds.Robust.Witness.ProgressJoined
/-! # Control: progress fails if all holders are faulty

The written coordinator is played in the game on points against a written program for all `3f + 1` holders. For `f = 0` these are `f + 1` holders.
For larger `f` no run with honest holders beside `f + 1` faulty ones is played. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Engine Many

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}
/-- The ends on which `Progress` puts its bound: the number of reports is off, or a report is not on its job or is not fair. -/
def Many.Unfair (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (next : List G.Report → G.Job ρ) (runs : ℕ) : Set (Ends ρ (List G.Report)) :=
  {y | ¬ (y.1.length = runs ∧ ∀ i (p : i < y.1.length),
    y.1[i].req.O = (next (y.1.take i)).O ∧ y.1[i].req.msg = (next (y.1.take i)).msg ∧ y.1[i].Fair H a s y.2.2.1 y.2.2.2)}
/-- Control, played in the game on points. All holders are faulty and online. They send one fixed message in each round, commit to the entry zero
and reveal it, so that both checks pass, and send nothing at Release. Then for each hash, matrix and key the one attempt of the coordinator
ends with no signature after Release, so its report is unfair with chance 1. -/
theorem all_faulty_unfair (H : Bytes → Out) (E : Rho → Mat) (cap : ℕ) (a : Rho × Mat) (s : Pair) (known : G.Streams) (key : G.H → G.Wires)
    (next : List G.Report → G.Job ρ) (j₀ : G.H) (V : Γ.Valid) (most : 0 < G.most) (all : G.corrupt = univ) (hO : (next []).O = univ) :
    let law := (World.plain H E).env.law (G.onPoints ρ _ cap a s (beside H E (stallers ρ j₀) (chair H E (a, image a.2 s) known key next 1)))
    (∀ y ∈ law.support, ∃ x, y.1 = [x] ∧ x.fate = .failed) ∧ law.toOuterMeasure (Unfair H a s next 1) = 1 := by
  intro law
  have k : ∀ y ∈ law.support, ∃ x, y.1 = [x] ∧ x.fate = .failed := fun y m =>
    let ⟨_, _, r⟩ := link _ _ cap a s m
    chair_fails V most all hO r
  refine ⟨k, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun y m ⟨_, f⟩ => ?_⟩
  obtain ⟨x, e, fate⟩ := k y m
  have := (f 0 (by simp [e])).2.2.2
  simp only [e, List.getElem_cons_zero, fate] at this
theorem Many.stallers_calls (j₀ : G.H) (q x) : ((stallers ρ j₀).act q x).Calls (fun _ => true) (Γ.N + 1) := by
  have sp (k) (g : G.Dg) : (speak ρ k g).Calls (fun _ => true) Γ.N := by
    unfold speak
    split_ifs
    · trivial
    · trivial
    · refine Prog.Calls.mono (Prog.Calls.bind (b := 0) (Prog.Calls.each (a := 1) fun _ => .call_one _) fun _ => ?_) (by simp)
      trivial
  unfold stallers
  dsimp only
  split
  · split <;> trivial
  · refine Prog.Calls.mono ((Prog.Calls.call_one _).bind fun _ => (sp _ _).bind (b := 0) fun _ => ?_) (by omega)
    trivial
  · refine Prog.Calls.mono ((Prog.Calls.call_one _).bind fun _ => (sp _ _).bind (b := 0) fun _ => ?_) (by omega)
    trivial
  · trivial
/-- Control and contrast, at the design's test slots and sizes with `f ≤ 12`, for each admitted message and short key. One engine with all holders faulty meets
all other premises of `Progress`, the program keeps to counts whose terms are below `2^-119`, and the report is unfair with chance 1. The contrast is
`progress`: under its premises this chance is at most the terms. The run is played, and no account is asked in it. -/
theorem needs_few_faulty (H : Bytes → Out) (E : Rho → Mat) (Γ : Profile) (ρ : Rule) (z : ρ.Z) (a : Rho × Mat) (s : Pair) (msg : Bytes)
    (V : Γ.Valid) (slots : Γ.σ = design) (few : Γ.f ≤ 12) (admits : Γ.admits msg) (short : size s.1 ≤ 4 ∧ size s.2 ≤ 4) :
    ∃ (G : Engine Γ) (next : List G.Report → G.Job ρ) (A : G.Cheaters ρ) (n : Counts) (h k : ℕ), G.corrupt = univ ∧ G.Sized ∧ G.Valid ∧
      0 < G.most ∧ (∀ T, G.Serves (G.levels T .one + G.levels T .audit + 20)) ∧
      (∀ l, 2 * Γ.f + 1 ≤ #(next l).O ∧ Γ.admits (next l).msg ∧ ∀ g p, 0 ≤ (next l).named g p ∧ (next l).named g p ≤ Γ.f * 1023) ∧
      G.slack n (h + k * (Γ.N + G.depth + 4)) < 1 / 2 ^ 119 ∧ ∀ known key,
        let B := beside H E A (chair H E (a, image a.2 s) known key next 1)
        Counted B n h k ∧ ((World.plain H E).env.law (G.onPoints ρ _ 1 a s B)).toOuterMeasure (Unfair H a s next 1) = 1 := by
  let X : Recipe Γ :=
    { m := 8, deg := dvd_rfl, fit := by have := V.holders; omega, most := 1, deep := 5, cap := 2 ^ 13, span := 2 ^ 20
      blocks := Witness.blocks, levels := Witness.levels }
  have good : X.Good := fun mode c hc => by
    rw [slots]
    dsimp only [X]
    cases c
    · rw [Shares.Witness.products_two]; cases mode <;> decide
    · rw [Shares.Witness.products_short]; cases mode <;> decide
    · exact absurd rfl hc
  obtain ⟨U, -⟩ := X.fits ∅ V good (by simp)
  have sz := X.sized univ U (by decide : 1 ≤ 2 ^ 16)
  let G := Proof.Caps.cut X univ U
  have sz' : G.Sized := ⟨sz.two, sz.short, sz.long, sz.dg, sz.salt, sz.most⟩
  have valid := Proof.Caps.cut_valid X univ U good
  have dp : G.depth ≤ 64 := (Proof.Caps.depth_eq X univ U rfl).trans_le (by decide)
  have N := V.holders
  let j₀ : G.H := ⟨0, by omega⟩
  let next (_ : List G.Report) : G.Job ρ := ⟨univ, msg, 0, Classical.arbitrary _, z, z, 0, 0, 0, 0⟩
  obtain ⟨hk, hh, hq⟩ := chair_sizes Γ.N G.depth 1 (Γ.N + 1) (by omega) dp (by norm_num) (by omega)
  refine ⟨G, next, stallers ρ j₀, _, _, _, rfl, sz', valid, one_pos,
    fun _ => Proof.Caps.serves (G := G) valid slots few rfl rfl rfl rfl (fun _ => rfl) _,
    fun _ => ⟨by simp [next]; omega, admits, fun _ _ => ⟨le_rfl, by positivity⟩⟩, ?_, fun known key =>
      ⟨chair_counts H E Γ G ρ _ known key next 1 _ (Γ.N + 1) V (fun _ mode => (by cases mode <;> decide : Witness.levels mode ≤ 5))
        (fun n => length_cuts (min_le_right n X.span)) (stallers_calls j₀),
      (all_faulty_unfair H E 1 a s known key next j₀ V one_pos rfl rfl).2⟩⟩
  exact slack_size Γ G _ _ V sz' ⟨hh, hh, hh, hh, hk, hk.trans (by norm_num), hk, hk, hk, hk⟩ (by positivity) (by exact_mod_cast hq)
/-- Contrast: under the premises of `Progress`, with at most `f` faulty holders, the same program makes a report unfair with chance at most the terms. -/
theorem few_faulty_fair (H : Bytes → Out) (E : Rho → Mat) (cap : ℕ) (a : Rho × Mat) (s : Pair) (known : G.Streams) (key : G.H → G.Wires)
    (next : List G.Report → G.Job ρ) (runs : ℕ) (j₀ : G.H) (n : Counts) (h k : ℕ) (able : G.Able cap s next runs) :
    let B := beside H E (stallers ρ j₀) (chair H E (a, image a.2 s) known key next runs)
    Counted B n h k → (((World.plain H E).env.law (G.onPoints ρ _ cap a s B)).toOuterMeasure (Unfair H a s next runs)).toReal ≤
      G.slack n (h + k * (Γ.N + G.depth + 4)) :=
  progress H E Γ G ρ cap a s known key next runs _ n h k able
end ExactSeeds.Robust.Witness
