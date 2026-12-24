import LargeTables.Proof.Engine.Move.Calm
import LargeTables.Proof.Engine.Move.Given

/-! # The move of Blind changes no mass off Stuck -/
noncomputable section
namespace LargeTables.Engine.Move
open Finset Function Classical Common LargeTables.Setting Tests Program SeedEngine
open scoped ENNReal TensorProduct
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ} {fake : Bool}

def bump (R : Finset G.Rg) (a : G.Ver) : G.Sent → G.Sent | .blind b => .blind fun ρ => if ρ ∈ R then b ρ + a ρ else b ρ | m => m
variable (C C' fake) in
/-- The world in which the message that completes Blind is moved by the second part of the hidden value. -/
def byHand : Peeks.World (Peek.Ans (G := G)) (Omega G) := ⟨unif _, fun ω => fun
  | .send j p S => let m := (p.as C' fake j).message (S.table C C' ω.1) j
      pure (if S.Completes C j p then bump p.L.prog.rings (ω.2 p.L.rid) m else m)
  | x => answer C C' fake false ω x⟩
variable (C C' z τ fake) in
/-- A value for each ring in use on each name at which Blind completes, from the values, the last state and the state at Blind. -/
def onClosers (t : G.Table) (f : (rid : G.Dg) → (ρ : G.Rg) → G.Slotted → Past G → Past G → G.Λ ρ) (rid : G.Dg) : G.Ver := fun ρ =>
  (closer C τ rid).elim 0 fun a => if ρ ∈ a.2.L.prog.rings then f rid ρ ((z.last rid a.2.L.prog).values C C' fake t) ((z.past rid a.1).getD a.2) a.2 else 0
variable (C C' z τ fake) in
def lift (t : G.Table) : (G.Dg → Moves G) →+ G.Dg → G.Ver := AddMonoidHom.mk' (fun x => onClosers C C' z τ fake t fun rid ρ w p q =>
    q.L.prog.slope ρ p.L.seen w (blindAt w ρ) (q.L.opened ρ) fun s => (G.kind ρ).join (x rid ρ s)) fun x y => by
  funext rid ρ
  simp only [onClosers, Pi.add_apply]
  cases closer C τ rid with
  | none => simp
  | some a =>
    simp only [Option.elim_some]; split_ifs
    · rw [← slope_add]; congr 1; funext s; exact Kind.join_add ..
    · simp
variable (C C' z τ fake) in
def scale (t : G.Table) : (G.Dg → G.Ver) →+ G.Dg → G.Ver := AddMonoidHom.mk' (fun r => onClosers C C' z τ fake t fun rid ρ w _ q =>
    r rid ρ * gen (q.L.prog.star w q.L.seen q.L.opened ρ)) fun x y => by
  funext rid ρ
  simp only [onClosers, Pi.add_apply]
  cases closer C τ rid with
  | none => simp
  | some a => simp only [Option.elim_some]; split_ifs <;> simp [add_mul]
variable (C C' z τ fake) in
def rest (t : G.Table) : G.Dg → G.Ver := onClosers C C' z τ fake t fun _ ρ w _ q =>
  blindValue w ρ * q.L.prog.error w q.L.seen ρ (q.L.prog.blocks ρ).length - q.L.prog.blindSum w q.L.seen q.L.opened ρ
theorem snap_last (F : Facts C X z τ) {rid j p} (hp : z.past rid j = some p) : z.snap p = z.last rid p.L.prog := by
  obtain ⟨_, _, -, -, -, r⟩ := past_ok F hp; rw [← r]; rfl
theorem mem_onClosers {A : Type} {t : G.Table} [Nonempty A] {f} {g : A → (rid : G.Dg) → (ρ : G.Rg) → G.Slotted → Past G → Past G → G.Λ ρ}
    {B : G.Rg → Type} [∀ ρ, Nonempty (B ρ)] (mk : (G.Dg → (ρ : G.Rg) → B ρ) → A) (g' : (ρ : G.Rg) → B ρ → G.Slotted → Past G → Past G → G.Λ ρ)
    (e : ∀ b rid ρ, g (mk b) rid ρ = g' ρ (b rid ρ)) (h : ∀ rid a, Closer C τ rid a → ∀ ρ ∈ a.2.L.prog.rings, ∃ b, g' ρ b ((z.last rid a.2.L.prog).values C C' fake t)
      ((z.past rid a.1).getD a.2) a.2 = f rid ρ ((z.last rid a.2.L.prog).values C C' fake t) ((z.past rid a.1).getD a.2) a.2) :
    ∃ x, onClosers C C' z τ fake t (g x) = onClosers C C' z τ fake t f := by
  have key (rid : G.Dg) (ρ : G.Rg) : ∃ b, onClosers C C' z τ fake t (fun _ ρ' => if h : ρ = ρ' then h ▸ g' ρ b else 0) rid ρ = onClosers C C' z τ fake t f rid ρ := by
    simp only [onClosers]
    cases c : closer C τ rid with
    | none => exact ⟨Classical.arbitrary _, rfl⟩
    | some a =>
      simp only [Option.elim_some, dif_pos]; split_ifs with hρ
      exacts [h rid a (closer_spec c) ρ hρ, ⟨Classical.arbitrary _, rfl⟩]
  choose b hb using key
  exact ⟨mk b, funext₂ fun rid ρ => by rw [← hb]; simp only [onClosers, e, dif_pos]⟩
namespace Scene
variable (h : Scene C C' X z τ η)
include h
theorem weight_moved (t : G.Table) (r : G.Dg → G.Ver) : (world C C' fake true).weight (t, r) τ =
    (byHand C C' fake).weight (t, rest C C' z τ fake t + scale C C' z τ fake t r) τ := by
  refine Peeks.World.weight_congr _ _ _ _ fun e he => congrFun (congrArg _ ?_) _
  obtain ⟨q, a⟩ := e
  cases q with
  | send j p S =>
    simp only [world, byHand, answer, message, true_and]
    split_ifs with c
    · obtain ⟨p', hp', pp, B, full, -⟩ := h.closing he c
      have cl := h.closer_eq (a := (j, p)) ⟨S, a, he, rfl, c⟩
      cases (p.as C' fake j).message (S.table C C' t) j <;> try rfl
      simp only [bump, values_eq h.given h.facts hp' B full, snap_last h.facts hp', ← pp]
      congr 2; funext ρ; split_ifs with hρ
      · simp only [Pi.add_apply, rest, scale, AddMonoidHom.mk'_apply, onClosers, cl, Option.elim_some, if_pos hρ, offset]; ring
      · rfl
    · rfl
  | _ => rfl
variable (hF : StepFacts) {ω : Omega G} (sound : Sound C C' fake ω τ) (x : G.Dg → Moves G) (r : G.Dg → G.Ver)
omit sound in
/-- All answers stay but those that complete Blind. -/
theorem stay {e} (he : e ∈ τ) (plain : ∀ j p S, e.1 = .send j p S → ¬ S.Completes C j p) (r') :
    answer C C' fake false (ω.1 + sweep C C' z τ fake x ω.1, r) e.1 = answer C C' fake false (ω.1, r') e.1 := by
  obtain ⟨l, q, own, B, who⟩ := entry_name h.facts he
  cases c : closer C τ q.L.rid with
  | none =>
    rw [answer_apart (ω := (ω.1, r)) h.facts (h.meets_none x ω.1 c) fake false rfl own rfl B who]
    cases e.1 <;> rfl
  | some a =>
    have cl := closer_spec c
    refine (h.ready cl _).answer_stay (h.hidden ..) (h.meets_some x _ cl) (due_of_test h.reach) he B (fun j p S w => (who j p S w).1) (fun _ _ _ _ _ _ _ _ => rfl)
      (fun p S ex tk => ?_) _ _
    obtain ⟨p', hp', e', -⟩ := h.last cl
    obtain ⟨S', m', he', r', c'⟩ := cl
    obtain ⟨o, rr⟩ := who a.1 p S (by rw [ex]; rfl)
    rw [ex] at B
    obtain ⟨i, hi, x₁⟩ := List.getElem_of_mem he
    obtain ⟨i', hi', x₂⟩ := List.getElem_of_mem he'
    have := h.facts.once ⟨i, hi⟩ ⟨i', hi'⟩ a.1 p S a.2 S' (rr.trans r'.symm) (by rw [tk, e', (levels_eq h.facts hp' B o).1]; rfl)
      (.inl ⟨by simp only [Fin.getElem_fin, x₁, ex], by simp only [Fin.getElem_fin, x₂]⟩)
    cases this
    exact plain _ _ _ (by rw [← x₁, x₂]) c'
include hF sound
theorem weight_swept (ans : Answered C C' fake ω τ) : (world C C' fake false).weight (ω.1 + sweep C C' z τ fake x ω.1, r) τ =
    (byHand C C' fake).weight (ω.1, lift C C' z τ fake ω.1 x) τ := by
  refine Peeks.World.weight_congr _ _ _ _ fun e he => congrFun (congrArg _ ?_) _
  by_cases plain : ∀ j p S, e.1 = .send j p S → ¬ S.Completes C j p
  · refine (h.stay x r he plain (lift C C' z τ fake ω.1 x)).trans ?_
    obtain ⟨q, a⟩ := e
    cases q with
    | send j p S => simp only [byHand, answer, message, plain j p S rfl, and_false, if_false]
    | _ => rfl
  push Not at plain
  obtain ⟨j, p, S, ex, c⟩ := plain
  obtain ⟨q, a⟩ := e
  cases ex
  have cl : Closer C τ p.L.rid (j, p) := ⟨S, a, he, rfl, c⟩
  obtain ⟨p', hp', e', le, full'⟩ := h.last cl
  obtain ⟨p'', hp'', pp, B, full, -⟩ := h.closing he c
  cases hp'.symm.trans hp''
  have rd := h.ready cl (x p.L.rid)
  have sh := rd.shifted (h.hidden (fake := fake) x ω.1) (h.meets_some x ω.1 cl)
  dsimp only at hp' e' rd sh
  have own := (h.facts.peeks _ he j p S rfl).1
  obtain ⟨m, m₁, m₂⟩ := sh.closing hp' (pp ▸ full')
  have all : ∀ l ∉ C, (z.past p.L.rid l).isSome := let ⟨_, a⟩ := full'; fun l hl => let ⟨p₁, b, _⟩ := a l hl; Option.isSome_iff_exists.2 ⟨p₁, b⟩
  have fit : (z.last p.L.rid p'.L.prog).Fits C C' fake ω p'.L.prog := fun ρ w a b => by
    obtain ⟨f, hf, e⟩ := sound _ he c ρ w (pp ▸ a) b
    exact ⟨f, pp ▸ hf, fun l hl => (e l hl).trans (by simp only [points_eq h.given h.facts hp' B full fake ω.1 (mem_compl.1 hl), snap_last h.facts hp'])⟩
  have chk := checked_fit hF h.given h.reach h.good sound ans hp' all fit
  rw [← pp] at chk
  rw [← e'] at m₁ m₂
  simp only [world, byHand, answer, message, Bool.false_eq_true, false_and, if_false, if_pos c, rd.table_last B own, m₁, m₂, bump]
  congr 2; funext ρ; split_ifs with hρ
  swap
  · rfl
  have lv : p'.L.levels = p.L.prog.depth + 1 + p.L.prog.height := by simp only [Live.levels, pp]
  have hl := length_le_height hρ
  have op : p.L.opened = p'.L.opened := by
    rw [e']; simp only [Live.opened, upto_prog, upto_seen, Live.levels, pubs_two, List.getElem?_take, Nat.lt_add_one, if_true]
  rw [sh.closing_sum hp' (pp ▸ full') chk hρ, p.L.prog.blindSum_aside _ _ slid_aside (fun _ _ => rd.slid_blind ..) (fun _ _ => rd.slid_y ..) _ fun i hi n hn =>
    sh.level hp' (by omega) ?_ chk hρ hn]
  · simp only [rd.slid_last, rd.slid_x, Kind.glue_zero, sub_zero, lift, AddMonoidHom.mk'_apply, onClosers, h.closer_eq cl, Option.elim_some, if_pos hρ, hp',
      Option.getD_some, op, changeX]
  · obtain ⟨g, a⟩ := full'
    obtain ⟨_, _, -, -, ok, -⟩ := past_ok h.facts hp'
    obtain ⟨q₀, b₀, -, d₀⟩ := a j ok.honest
    cases hp'.symm.trans b₀
    refine ⟨p'.digest (i + 1), fun l hl => ?_⟩
    obtain ⟨q, b, k, d⟩ := a l hl
    exact ⟨q, b, by omega, ((same_view h.facts hp' b le k (pubs_two _).ge (h.facts.one _ _ _ _ _ hp' b) (d.trans d₀.symm)).2 _ (by rw [← pp]; omega)).symm⟩
omit hF sound in
/-- Off Stuck both moves have one distribution. -/
theorem law (free : ¬ Stuck C C' fake ω τ) (φ : (G.Dg → G.Ver) → ℝ≥0∞) : mean (unif (G.Dg → Moves G)) (fun x => φ (lift C C' z τ fake ω.1 x)) =
    mean (unif (G.Dg → G.Ver)) fun r => φ (rest C C' z τ fake ω.1 + scale C C' z τ fake ω.1 r) := by
  have key {rid a} (c : Closer C τ rid a) {ρ} (hρ : ρ ∈ a.2.L.prog.rings) : let w := (z.last rid a.2.L.prog).values C C' fake ω.1; let v := ((z.past rid a.1).getD a.2).L.seen
      (∀ ξ, a.2.L.prog.slope ρ v w (blindAt w ρ) (a.2.L.opened ρ) ξ ∈ a.2.L.prog.star w a.2.L.seen a.2.L.opened ρ) ∧
      ∃ ξ, a.2.L.prog.slope ρ v w (blindAt w ρ) (a.2.L.opened ρ) ξ = gen (a.2.L.prog.star w a.2.L.seen a.2.L.opened ρ) := by
    obtain ⟨p', hp', e', le, -⟩ := h.last c
    obtain ⟨S, m, he, rfl, c⟩ := c
    obtain ⟨p'', hp'', pp, B, full, -⟩ := h.closing he c
    cases hp'.symm.trans hp''
    have run := runs_of h.given h.facts hp' (k := p'.L.taken) (by omega) le_rfl (pp ▸ hρ)
    rw [← (le_self h.facts hp').2, ← pp] at run
    have hl := length_le_height hρ
    have fold : ∀ y, ∀ i ≤ (a.2.L.prog.blocks ρ).length, a.2.L.prog.folded ρ y p'.L.seen i = a.2.L.prog.folded ρ y a.2.L.seen i := fun y i hi => by
      have : a.2.L.seen = p'.L.seen.take (a.2.L.prog.height + 2) := by rw [pp, e', upto_seen, Live.levels, pubs_two]
      rw [this, folded_take _ _ _ _ i (by omega)]
    simp only [hp', Option.getD_some]
    refine ⟨fun ξ => ?_, by_contra fun n => free ⟨_, he, c, ρ, hρ, ?_⟩⟩
    · have := slope_mem run ((z.last a.2.L.rid a.2.L.prog).values C C' fake ω.1) a.2.L.opened ξ
      simpa only [Program.star, show ∀ w, a.2.L.prog.delta w p'.L.seen a.2.L.opened ρ = a.2.L.prog.delta w a.2.L.seen a.2.L.opened ρ from
        fun w => funext fun s => by simp only [delta, final, fold _ _ le_rfl]] using this
    · simp only [values_eq h.given h.facts hp' B full, snap_last h.facts hp', ← pp]
      exact (stuck_congr fold _).2 _ _ _ rfl ((a.2.L.prog.stuck_iff _ _ run.inj run.top ..).2 fun ξ e => n ⟨ξ, e⟩)
  have into {f} (hf : ∀ rid a, Closer C τ rid a → ∀ ρ ∈ a.2.L.prog.rings, let w := (z.last rid a.2.L.prog).values C C' fake ω.1
      f rid ρ w ((z.past rid a.1).getD a.2) a.2 ∈ a.2.L.prog.star w a.2.L.seen a.2.L.opened ρ) : onClosers C C' z τ fake ω.1 f ∈ (scale C C' z τ fake ω.1).range :=
    AddMonoidHom.mem_range.2 <| mem_onClosers (g := fun r rid ρ w _ q => r rid ρ * gen (q.L.prog.star w q.L.seen q.L.opened ρ)) (B := G.Λ) id (fun ρ b w _ q => b * gen (q.L.prog.star w q.L.seen q.L.opened ρ)) (fun _ _ _ => rfl) fun rid a c ρ hρ =>
      Ideal.mem_span_singleton'.1 (by rw [span_gen]; exact hf rid a c ρ hρ)
  refine mean_range _ _ (le_antisymm ?_ ?_) (into fun rid a c ρ hρ => ?_) φ
  · rintro _ ⟨x, rfl⟩
    exact into (f := fun rid ρ w p q => q.L.prog.slope ρ p.L.seen w (blindAt w ρ) (q.L.opened ρ) fun s => (G.kind ρ).join (x rid ρ s))
      fun rid a c ρ hρ => (key c hρ).1 _
  · rintro _ ⟨r, rfl⟩
    refine AddMonoidHom.mem_range.2 <| mem_onClosers (C := C) (C' := C') (z := z) (τ := τ) (fake := fake) (t := ω.1)
      (f := fun rid ρ w _ q => r rid ρ * gen (q.L.prog.star w q.L.seen q.L.opened ρ)) (g := fun (x : G.Dg → Moves G) rid ρ w p q =>
      q.L.prog.slope ρ p.L.seen w (blindAt w ρ) (q.L.opened ρ) fun s => (G.kind ρ).join (x rid ρ s)) (B := fun ρ => G.σ → Fin (G.kind ρ).ℓ → G.P ρ) id (fun ρ b w p q =>
      q.L.prog.slope ρ p.L.seen w (blindAt w ρ) (q.L.opened ρ) fun s => (G.kind ρ).join (b s)) (fun _ _ _ => rfl) fun rid a c ρ hρ => ?_
    obtain ⟨ξ, e⟩ := (key c hρ).2
    exact ⟨fun s => (G.kind ρ).unjoin ((r rid ρ • ξ) s), by
      rw [← e, ← slope_smul]; congr 1; funext s; exact Kind.join_unjoin ..⟩
  · intro w
    rw [← neg_sub]; exact neg_mem (a.2.L.prog.blindSum_mem _ _ _)
end Scene

theorem stepMove (hF : StepFacts) : StepMove := by
  intro G C C' X η g fake z τ reach good
  have h : Scene C C' X z τ η := ⟨g, reach, good, hF G C C' X η g z τ reach good.1, stepKept hF G C C' X η g z τ reach good, prior hF g reach good⟩
  let φ (ω : Omega G) := ind (Sound C C' fake ω τ ∧ ¬ Stuck C C' fake ω τ)
  have key (ω : Omega G) : mean (unif (G.Dg → Moves G)) (fun x => (world C C' fake false).weight (ω.1 + sweep C C' z τ fake x ω.1, ω.2) τ *
      φ (ω.1 + sweep C C' z τ fake x ω.1, ω.2)) = mean (unif (G.Dg → G.Ver)) fun r => (world C C' fake true).weight (ω.1, r) τ * φ (ω.1, r) := by
    simp only [φ, h.sound_iff, h.stuck_iff, show ∀ r, Sound C C' fake (ω.1, r) τ = Sound C C' fake ω τ from fun _ => rfl,
      show ∀ r, Stuck C C' fake (ω.1, r) τ = Stuck C C' fake ω τ from fun _ => rfl, mean_mul_const]
    by_cases c : Sound C C' fake ω τ ∧ ¬ Stuck C C' fake ω τ
    swap
    · rw [ind_neg c, mul_zero, mul_zero]
    congr 1
    by_cases ans : Answered C C' fake ω τ
    · simp only [h.weight_swept hF c.1 _ _ ans, h.weight_moved]
      exact h.law c.2 fun a => (byHand C C' fake).weight (ω.1, a) τ
    · have a₁ (r) : (world C C' fake true).weight (ω.1, r) τ = 0 := by_contra fun n => ans fun e he => by
        have := answered_of_weight n e he
        obtain ⟨q, a⟩ := e
        cases q <;> exact this
      have a₂ (x) : (world C C' fake false).weight (ω.1 + sweep C C' z τ fake x ω.1, ω.2) τ = 0 := by_contra fun n => ans fun e he => by
        have := answered_of_weight n e he
        have s := h.stay (fake := fake) (ω := ω) x ω.2 he
        obtain ⟨q, a⟩ := e
        cases q
        case first => dsimp only at this s ⊢; rwa [s nofun ω.2] at this
        case result => dsimp only at this s ⊢; rwa [s nofun ω.2] at this
        all_goals trivial
      simp only [a₁, a₂, mean_const]
  calc _ = mean (unif (G.Dg → Moves G)) fun _ => mean (unif (Omega G)) fun ω => (world C C' fake false).weight ω τ * φ ω := (mean_const ..).symm
    _ = mean (unif (G.Dg → Moves G)) fun x => mean (unif (Omega G)) fun ω => (world C C' fake false).weight (ω.1 + sweep C C' z τ fake x ω.1, ω.2) τ *
        φ (ω.1 + sweep C C' z τ fake x ω.1, ω.2) :=
      congrArg _ (funext fun x => (mean_inj (h.sweep_inj (fake := fake) x) fun ω => (world C C' fake false).weight ω τ * φ ω).symm)
    _ = mean (unif (Omega G)) fun ω => mean (unif (G.Dg → G.Ver)) fun r => (world C C' fake true).weight (ω.1, r) τ * φ (ω.1, r) := by
      rw [mean_comm]; simp only [key]
    _ = _ := by
      simp only [Peeks.World.mass, world, mean_unif_prod, mean_const]; rfl

end LargeTables.Engine.Move
