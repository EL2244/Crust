import ExactSeeds.SlotBatch.Witness.PlayedMadeGave
import ExactSeeds.SlotBatch.Witness.PlayedMadeLaw
import SeedEngine.Setup.Witness.Passes
/-! # The chance that the coordinator makes no key, on the engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Keygen
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Real Run put engine inTurn)
open SeedEngine.Proof.Honest (rh rh_eq inTurn_support)
open SeedEngine.Proof.Game (Tb)
open SeedEngine.Setup.Witness.Passing (renamed sends_eq rounds_eq)
open Prep.Key.Design (program)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {H : Bytes → Out} {C : Finset G.H} {E : Rho → Mat} {k : ℕ} {p : S.E.Plan}
/-- Verdict on a run other than the first. -/
def elsewhere : S.E.Call → Bool
  | .verdict _ n _ => n ≠ 1
  | c => apartFrom c
theorem upTo_first (none₁ : ∀ s l, p.lasting s l = none) (none₂ : ∀ x, p.prog.target x = none) : (upTo S.X p).Calls elsewhere 0 := by
  have turn {ι γ : Type} [Fintype ι] {f : ι → Prog S.E.Call (Call.Ans S.E) γ} (h : ∀ i, (f i).Calls elsewhere 0) :
      (inTurn f).Calls elsewhere 0 := .map (.each (a := 0) fun _ => h _)
  have ask {γ : Type} {z : γ} {f} (h : ∀ i, (f i).Calls elsewhere 0) : (p.ask z f).Calls elsewhere 0 := turn fun _ => .ite (h _) trivial
  have hash {γ : Type} (q : Prog S.E.Hash (Hash.Ans S.E) γ) : (SeedEngine.Setting.hashing q).Calls elsewhere 0 :=
    (Prog.Calls.via (o := fun _ => false) (o' := elsewhere) (k := 0) (m := 0) (g := fun z => call (Call.hash z))
      (fun _ => .call_zero rfl _) (.none q 0)).mono le_rfl
  have sends {ν v f y} (h : ∀ i, (f i).Calls elsewhere 0) : (p.sends S.X ν v f y).Calls elsewhere 0 :=
    turn fun _ => .ite (h _) (.ite (hash _).map trivial)
  have rounds (ν n v o a) : (p.rounds S.X ν n v o a).Calls elsewhere 0 := by
    induction n generalizing v o a with
    | zero => trivial
    | succ n ih =>
      refine (hash _).bind (b := 0) fun y => ?_
      cases y
      exacts [trivial, (sends fun _ => .call_zero rfl _).bind (b := 0) fun _ => ih ..]
  have seq {α β : Type} {q : Prog S.E.Call (Call.Ans S.E) α} {f : α → Prog S.E.Call (Call.Ans S.E) β} (h : q.Calls elsewhere 0)
      (k : ∀ x, (f x).Calls elsewhere 0) : (q >>= f).Calls elsewhere 0 := h.bind k
  have one (c : S.E.Call) (h : elsewhere c = false) : (call (R := Call.Ans S.E) c).Calls elsewhere 0 := .call_zero h _
  unfold upTo
  refine seq (one _ rfl) fun _ => seq (turn fun l => by rw [none₁]; trivial) fun _ => ?_
  refine seq (ask fun j => one (.draw j) rfl) fun d => seq (one _ rfl) fun rid => ?_
  refine seq (ask fun j => one (.start j _ _) rfl) fun b => ?_
  refine seq (sends fun j => one (.join j _ _ _) rfl) fun o => seq (rounds ..) fun y => ?_
  split
  · trivial
  · exact seq (ask fun _ => turn fun x => by rw [none₂]; trivial) fun _ => seq (ask fun j => one (.verdict j _ _) rfl) fun _ => trivial
/-- Only first runs have passed, with their names in the addresses. -/
def One (s : S.E.Real) : Prop := Fresh s ∧ ∀ j n rid o, s.runs j n = .passed rid o → n = 1 ∧ Tagged rid o
theorem one_stays {α : Type} (q : Prog S.E.Call (Call.Ans S.E) α) (hq : q.Calls elsewhere 0) {u : S.E.Real × Tb S.E} (h : One u.1) :
    ∀ r ∈ (lawWith (rh S.X) q u).support, One r.2.1 := by
  induction q generalizing u with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l f ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hq b) h r hr
  | ask c f ih =>
    intro r hr
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have l := of_leaves (engine_later h.1 c) hz
    refine ih z.1 ((hq.2 z.1).mono (Nat.sub_le ..)) ⟨l.1.fresh, fun j n rid o e => ?_⟩ r hr
    obtain k | ⟨⟨v, rfl⟩, t⟩ := l.2 j n rid o e
    exacts [h.2 _ _ _ _ k, ⟨by simpa [elsewhere] using hq.1, t⟩]
variable (C p) in
/-- The first runs hold a key. -/
def Ended (z : (S.E.Dg × S.E.Replies × Bool) × S.E.Real × Tb S.E) : Prop :=
  Fine C z.1.1 z.1.2.1 (pointsOn p z.1.1 z.1.2.1) fun j => (z.2.1.runs j 1).result
theorem gave {μ m} {z : (S.E.Dg × S.E.Replies × Bool) × S.E.Real × Tb S.E} (sync : Sync μ m z.2.1) (kept : Kept m z.2.1) (one : One z.2.1)
    (h : Ended C p z) : Gave C ((z.1.1, (S.K.decode z.1.2.1).rho, (S.K.decode z.1.2.1).t.getD 0), pointsOn p z.1.1 z.1.2.1) m fun _ => none := by
  obtain ⟨s, named, s₁, s₂, im, hon, bad⟩ := h
  refine ⟨rfl, s, named, s₁, s₂, im, fun i hi => ?_, bad⟩
  obtain ⟨o, res, dec, tag, pts⟩ := hon i hi
  have t := sync.tracks (S.holder i) 1
  dsimp only at res ⊢
  cases c : z.2.1.runs (S.holder i) 1 <;> rw [c] at res t <;> try cases res
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 t.2
  rw [S.holder.symm_apply_apply] at hy
  obtain ⟨n, o', e, -, rfl⟩ := kept.keys _ _ _ hy
  obtain rfl := (one.2 _ _ _ _ e).1
  obtain ⟨name, rfl⟩ := Run.passed.inj (c.symm.trans e)
  rw [← pts, ← dec, ← tag _ (one.2 _ _ _ _ c).2, name]
  exact hy
theorem ended_le (f : S.Fits E C k) (fits : p.Fits S.X) (some₁ : ∃ r x, p.prog.out r x ≠ none) (sizes : S.K.c = 6308 ∧ S.K.g = 630) :
    mean (unif S.E.Table) (fun hid => mean (lawWith (rh S.X) (upTo S.X p) (Real.first hid, fun _ => none)) fun z => ind (¬ Ended C p z)) ≤
      p.prog.nodeChance + 1 / 2 ^ 69 := by
  have parse := fits.parse p.salt fun _ _ => rfl
  obtain ⟨-, get, sh, sep, targets, -⟩ := f.programs _ _ parse
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 get
  have hp : p.prog = program y := (S.π.ok _ _ hy).1.symm
  have good : p.prog.Good y.matching S.X := hp ▸ Prep.Proof.keyMatched _ f.design _ y (hp ▸ sh) (hp ▸ sep)
  have refusal : p.refusal S.X ≤ 1 / 2 ^ 69 := (Prep.Key.Honest.refusal_le (π := S.π) f.design (hp ▸ sh)
    (hp ▸ Prep.Proof.keyComputed _ _ f.design _ _ get sh) hp).trans (by
      obtain ⟨hc, hg⟩ := sizes
      generalize S.K.c = c at hc
      generalize S.K.g = g at hg
      subst hc hg
      exact ExactSeeds.Prep.Key.Honest.short)
  refine le_trans ?_ (add_le_add_right refusal _)
  rw [SeedEngine.Setting.Plan.refusal, add_comm, ← mean_add_const]
  refine mean_mono _ fun hid _ => le_trans ?_ (add_le_add_right (ExactSeeds.Joined.Witness.Exactly.passes_exact f.design.setting good fits hid) _)
  refine le_trans ?_ (mean_add (lawWith (rh S.X) (p.run S.X) (Real.first hid, fun _ => none)) _ _).le
  rw [run_eq]
  refine le_trans (mean_mono _ fun z _ => le_mean _ fun r hr => ?_) (mean_lawWith_seq ..).ge
  have res : r.1.1 = z.1.1 ∧ r.1.2.1 = z.1.2.1 ∧ ∀ j, p.Honest j → ∀ o, r.1.2.2 j = some o → (z.2.1.runs j 1).result = some o := by
    split_ifs at hr
    · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
      refine ⟨rfl, rfl, fun j hj o e => ((inTurn_support _ (· = z.2) (fun _ _ => True) (fun j b _ => p.Honest j → b = (z.2.1.runs j 1).result)
        (fun j s hs _ r hr => ?_) rfl (fun _ => trivial) x hx).2 _ hj).symm.trans e⟩
      subst hs
      split_ifs at hr with c
      · rw [lawWith_call, rh_eq] at hr
        simp only [engine, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
        subst hr
        exact ⟨rfl, fun _ => rfl, fun _ _ => ⟨id, fun _ => id⟩⟩
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨rfl, fun k => absurd k c, fun _ _ => ⟨id, fun _ => id⟩⟩
    · obtain rfl := mem_lawWith_pure.1 hr
      exact ⟨rfl, rfl, fun _ _ _ => nofun⟩
  by_cases no : p.Refused ((hid.mix p.known).src r.1.1) r.1.2.1
  · exact (ind_le_one _).trans (le_add_right (ind_pos no).ge)
  refine le_add_left (ind_mono fun n ex => n ?_)
  obtain ⟨s, named, s₁, s₂, im, hon, bad⟩ := fine_of_exact f fits some₁ (ex.resolve_right no) no
  rw [res.1, res.2.1] at hon bad
  rw [res.2.1] at im
  refine ⟨s, named, s₁, s₂, im, fun i hi => ?_, bad⟩
  obtain ⟨o, e, rest⟩ := hon i hi
  exact ⟨o, res.2.2 _ ⟨targets ▸ mem_univ _, by rw [f.sets.2.1]; exact fun c => hi ((mem_map' _).1 c)⟩ o e, rest⟩

/-! ## Known MACs are not read if nobody is corrupt -/
/-- The state with the MACs `j₀` in each known table. -/
def swap (j₀ : S.E.Dg → S.E.H → S.E.H → S.E.Mac) (s : S.E.Real) : S.E.Real := { s with known := s.known.map fun κ P => { κ P with join := j₀ } }
theorem swap_engine (hon : S.E.corrupt = ∅) (j₀) (c : S.E.Call) {s : S.E.Real} (h : s.known.isSome) :
    (fun r => (r.1, swap j₀ r.2)) <$> engine S.X c s = engine S.X c (swap j₀ s) := by
  obtain ⟨κ, e⟩ := Option.isSome_iff_exists.1 h
  have t : (swap j₀ s).table = s.table := funext fun P => by
    have quiet (a : Sym2 S.E.H) : SeedEngine.Setting.Quiet a := fun j _ => hon ▸ notMem_empty j
    simp only [Real.table, swap, e, Option.map_some, Option.getD_some, SeedEngine.Setting.Table.mix, quiet, if_true]
  have k : (swap j₀ s).known.isSome = s.known.isSome := Option.isSome_map
  have r : (swap j₀ s).runs = s.runs ∧ (swap j₀ s).salt = s.salt ∧ (swap j₀ s).memory = s.memory ∧ (swap j₀ s).stood = s.stood ∧
    (swap j₀ s).joined = s.joined := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have fin {α β : Type} (q : Prog S.E.Hash (Hash.Ans S.E) α) (f : α → β × S.E.Real) :
      (fun r => (r.1, swap j₀ r.2)) <$> (q >>= fun a => pure (f a)) = q >>= fun a => pure ((f a).1, swap j₀ (f a).2) := by
    simp only [_root_.map_bind, map_pure]
  cases c <;> simp only [engine, t, k, r]
  case hash => simp only [Functor.map_map]
  case fix => simp only [swap, e, map_pure, Option.map_some, Option.getD_some]
  case draw => split_ifs; exacts [by simp only [Functor.map_map]; rfl, rfl]
  case start x _ =>
    cases S.X.parse x
    · rfl
    · dsimp only; split_ifs; exacts [fin .., rfl]
  case join i n _ _ =>
    cases s.runs i n <;> try rfl
    dsimp only; split_ifs; exacts [fin .., rfl]
  case reply i n _ _ =>
    cases s.runs i n <;> try rfl
    dsimp only; split_ifs
    · simp only [_root_.map_bind]
      refine bind_congr fun o => ?_
      cases o
      exacts [rfl, fin ..]
    · rfl
  case aside i n _ _ => cases s.runs i n <;> rfl
  case verdict i n _ =>
    cases s.runs i n <;> try rfl
    dsimp only; split_ifs <;> rfl
  all_goals rfl
theorem mean_swap (hon : S.E.corrupt = ∅) (j₀) {α : Type} (q : Prog S.E.Call (Call.Ans S.E) α) {u : S.E.Real × Tb S.E} (h : u.1.known.isSome)
    (ψ : α × S.E.Real × Tb S.E → ℝ≥0∞) :
    mean (lawWith (rh S.X) q u) (fun r => ψ (r.1, swap j₀ r.2.1, r.2.2)) = mean (lawWith (rh S.X) q (swap j₀ u.1, u.2)) ψ := by
  induction q generalizing u with
  | ret a => exact (mean_pure ..).trans (mean_pure ..).symm
  | draw l f ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b h).trans (mean_bind ..).symm)
  | ask c f ih =>
    refine (mean_bind ..).trans (Eq.trans ?_ (mean_bind ..).symm)
    rw [rh_eq, rh_eq, ← swap_engine hon j₀ c h, lawWith_map, mean_map, mean_map, mean_map]
    refine mean_congr _ fun r hr => ih r.1.1 (u := (r.1.2, r.2)) ?_
    exact lawWith_leaves (P := fun y : _ × S.E.Real => y.2.known.isSome)
      (SeedEngine.Keyed.Proof.Ends.mono (SeedEngine.Keyed.Proof.stepped_engine c u.1) fun _ ⟨_, e⟩ => e.known h) _ r hr
theorem upTo_eq {E : SeedEngine.Setting} [E.Chosen] {X : E.Profile} {p : E.Plan} (hon : E.corrupt = ∅) (k : E.Table)
    (e : k.join = p.known.join) : ∃ f, upTo X p = .ask (.fix fun _ => p.known) f ∧ upTo X (renamed p k) = .ask (.fix fun _ => k) f := by
  refine ⟨_, rfl, congrArg (Prog.ask (R := Call.Ans E) (.fix fun _ => k)) (funext fun _ => ?_)⟩
  refine bind_congr (m := Prog E.Call (Call.Ans E)) fun _ => bind_congr (m := Prog E.Call (Call.Ans E)) fun d =>
    bind_congr (m := Prog E.Call (Call.Ans E)) fun rid => bind_congr (m := Prog E.Call (Call.Ans E)) fun b =>
    bind_congr (m := Prog E.Call (Call.Ans E)) fun _ => ?_
  refine congrArg₂ bind ?_ (funext fun o => congrArg₂ bind (rounds_eq hon p k ..) rfl)
  rw [show (renamed p k).known.join = p.known.join from e]
  exact sends_eq hon p k ..
end ExactSeeds.SlotBatch.Joined.Witness.Keygen
