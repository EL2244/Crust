import ExactSeeds.SlotSpecified.Witness.SignsPlan
import ExactSeeds.SlotSpecified.Witness.SignsKept
/-! # Key generation passes and gives true points of a short key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Real Run Has)
open SeedEngine.Specified.Witness
open SeedEngine.Keyed (answering)
open SeedEngine.Keyed.Proof (Inv dressed)
open SeedEngine.Proof.Honest (run_span)
open Joined.Witness.Keygen (Kept One Tagged Sync true_of_shares)
open Joined.Proof.Keys (truePoints)
open ExactSeeds.Prep.Key (Generates)
open Prep.Key.Design (program)
open Prep.Key.Honest (follows_mono inView_eq)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {E : Rho → Mat} {k : ℕ} {p : S.E.Plan}
/-- A pass gives true points of a short key. -/
theorem true_of_passed (f : S.Fits E ∅ k) (fits : p.Fits S.X) (some₁ : ∃ r x, p.prog.out r x ≠ none) {t rid a out} (pass : p.Passed t rid a out)
    (no : ¬ p.Refused t a) : ∃ (s : Pair) (named : G.H → G.Wires), let A := S.K.expandA (S.K.decode a).rho
      size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ (S.K.decode a).t.getD 0 = image A s ∧
      ∀ i, ∃ o, out (S.holder i) = some o ∧ S.K.decode o.shown = S.K.decode a ∧ (∀ r, Tagged r o → r = rid) ∧
        (S.spread fun s x => (o.held s x).elim 0 (·.point)) = truePoints (S.J A) A s named i := by
  have parse := fits.parse p.salt fun _ _ => rfl
  obtain ⟨-, get, sh, -, targets, -⟩ := f.programs _ _ parse
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 get
  have hp : p.prog = program y := (S.π.ok _ _ hy).1.symm
  have hg : Generates S.π.link S.K.reading S.K.expandA p.prog := Prep.Proof.keyComputed _ _ f.design _ _ get sh
  obtain ⟨ξ, κ, built⟩ := Prep.Key.Honest.exists_built hg t
  obtain ⟨fl, run, d, Y₀, shares, res⟩ := pass
  have view : p.prog.inView a = a := hp ▸ inView_eq y a
  have late : p.prog.depth ≤ p.prog.span := SeedEngine.Setting.Program.depth_le_span _
  have gap : p.prog.Linked → p.prog.gap (p.hand t) (p.prog.inView a) = 0 := fun l =>
    not_not.1 fun n => no (.inr ⟨follows_mono fl late, l, n⟩)
  have tests (r) (one : 1 ≤ r) (le : r ≤ p.prog.depth) : p.prog.test r (p.prog.pub (p.prog.before (r + 1) a)) :=
    not_not.1 fun n => no (.inl ⟨r, one, le, follows_mono fl (le.trans late), n⟩)
  rw [← run] at shares res
  rw [view] at gap run shares res
  have w := (hg.values (p.hand t) p.priv a p.prog.span (ExactSeeds.Proof.KeyBatch.least S.K.expandA ξ) κ
    (Prep.Key.Honest.values ..) rfl (ExactSeeds.Proof.KeyBatch.least_true S.K.expandA ξ) built).2 late
  rw [← run] at w
  obtain ⟨full, outs⟩ := w.2 (w.1.1 gap)
  have key : (ExactSeeds.Proof.KeyBatch.least S.K.expandA ξ).key = some _ := if_pos (full.1 tests)
  obtain ⟨s, s₁, s₂, e, image'⟩ := ExactSeeds.Proof.keyHands _ _ _ (ExactSeeds.Proof.KeyBatch.least_true S.K.expandA ξ) _ key
  obtain ⟨rho, shown, wires⟩ := outs _ key
  have dec : S.K.decode (p.prog.pub a) = S.K.decode a := by rw [hp]; rfl
  let Y : S.E.Outs := fun r x j => ((p.prog.out r x).map fun _ => Y₀ r x j).getD 0
  have gives (r x u) (o : p.prog.out r x = some u) : u.wire.slot = x.2 ∧ u.tag ≠ none := by
    obtain ⟨-, w, -, rfl⟩ := Prep.Proof.keyOut_some (t := x.2) (hp ▸ o)
    exact ⟨rfl, nofun⟩
  have true := true_of_shares f (S.K.expandA (S.K.decode a).rho) s parse Y fun r x hw => by
    obtain ⟨u, o⟩ := Option.ne_none_iff_exists'.1 hw
    have := shares r x _ o
    have val := wires r x _ o
    rw [e] at val
    rw [← val, ← (gives r x u o).1, show Y r x = Y₀ r x from
      funext fun j => by simp only [Y, show p.prog.out r x = some u from o, Option.map_some, Option.getD_some]]
    exact this
  refine ⟨s, fun l => S.spread fun r x => Y r x (S.holder l), s₁, s₂, ?_, fun i => ?_⟩
  · rw [← dec, show (S.K.decode (p.prog.pub a)).rho = _ from rho]
    exact Option.some.inj (shown.trans image')
  · have hon : S.holder i ∉ S.E.corrupt := by rw [f.sets.2.1]; exact fun c => notMem_empty i ((mem_map' _).1 c)
    refine ⟨_, res _ ⟨targets ▸ mem_univ _, hon⟩, ?_, fun r t => ?_, Eq.trans ?_ (true i)⟩
    · show S.K.decode (p.prog.showing _ a _) = _
      rw [← dec, hp, Prep.Key.Honest.showing_eq]
    · obtain ⟨r', x, o⟩ := some₁
      obtain ⟨u, o⟩ := Option.ne_none_iff_exists'.1 o
      obtain ⟨b, tag⟩ := Option.ne_none_iff_exists'.1 (gives r' x u o).2
      exact (t r' x _ _ (congrArg (Option.map _) o) (congrArg (Option.map _) tag)).symm
    · refine congrArg S.spread (funext fun r => funext fun x => ?_)
      simp only [Y]
      cases p.prog.out r x <;> rfl

theorem copied_calls (c : S.E.Call) (u) : (copied (S := S) ∅ c u).Calls (fun _ => true) (2 * true.toNat) := by
  have hosts (x : S.Calls) (s : S.Memory × Unit) : (host (call (R := Call.Ans S.E)) ∅ idle x s).Calls (fun _ => true) (2 * true.toNat) := by
    rcases x with _ | x
    · exact .map ((Prog.Calls.call_one _).mono (by decide))
    obtain ⟨m, w⟩ := s
    cases x <;> simp only [host]
    case under kid x =>
      refine .ite (.map ?_) trivial
      rcases x with (_ | _) | _
      exacts [.map fun _ => trivial, .map fun _ => trivial, trivial]
    case verdict =>
      split
      · exact .bind (a := 1) (b := 1) (.call_one _) fun _ => .bind (b := 0) (.call_one _) fun a => by cases a <;> trivial
      · trivial
    case join | round => split <;> first | trivial | exact .map ((Prog.Calls.call_one _).mono (by decide))
    all_goals exact .map ((Prog.Calls.call_one _).mono (by decide))
  exact .map ((Prog.Calls.serve (o := fun _ => true) hosts (mirror_one _ c u.1) _).mono (by decide))
theorem stepOn_chain (v : Z.top.short.Streams) (z c x) : (stepOn v z c x).Calls rawChain (1 * true.toNat) := by
  have hh (w : Z.Y₀.Raw) : (call (R := Z.Y₀.Ans) w).Calls rawChain (rawChain w).toNat := .call _
  cases c
  case fix => trivial
  case draw => exact (salted_chain hh ..).mono zero_le_one
  case hash => exact .map (expand_chain _)
  all_goals exact step_chain (under := fun _ l => pure (v l)) hh (fun _ _ => trivial) ..

theorem makes : Makes := by
  intro Γ G S Z p wrap t η k v z r f steady some₁
  obtain ⟨y, ey, good⟩ := r.order
  have out (j : S.E.H) : j ∉ S.E.corrupt := r.honest ▸ notMem_empty j
  unfold madeLaw
  generalize Classical.arbitrary S.E.Table = t₀
  let x₀ : S.E.Real := { Real.first t₀ with known := some fun _ => t₀ }
  let q := (untilVerdict S.X p wrap).serve (copied ∅) (copy₀ S, ⟨0, fun _ => [], fun _ _ => none⟩)
  let bad (a : ((S.E.Dg × S.E.Replies × Bool) × Joined.Witness.Keygen.Mirror S × S.Memory) × S.E.Real) : Prop :=
    ¬ Gave (keyOf p a.1.2.1 a.1.1.2.1, a.1.2.2)
  let h₀ : (x : Empty) → Unit → PMF (Unit × Unit) := fun x => x.elim
  have e₀ := random_aside Z.Y₀.law h₀ (q.serve (stepOn v z) x₀) () fun a => ind (bad a)
  rw [Env.mean_law] at e₀
  refine (mean_map _ _ _).trans_le (le_trans (le_of_eq ?_) (e₀.trans_le ?_))
  · refine Eq.symm ((mean_pure _ _).trans ?_)
    exact mean_lawWith_serve (ro Z.Y₀.law) (stepOn v z) q x₀ (fun _ => none) fun a => ind (bad a.1)
  refine fails_le _ h₀ _ () bad _ rawChain (hits_rare r.enough (r.fits.parse p.salt fun _ _ => rfl) good.shape.fair) ?_
    (by have := one_le_calls (p := p); omega) fun g hg w hr => not_not.2 ?_
  · refine code_chain (hash := fun z => call (R := Two (fun _ : Empty => Unit) Z.Y₀.Ans) (.inr z)) (fun w => .call _) ?_
    exact (Prog.Calls.serve (o := fun _ => true) (stepOn_chain v z)
      (Prog.Calls.serve (o := fun _ => true) (k := 2) copied_calls (untilVerdict_count good.shape _) _) _).mono (by simp)
  let K (w : Z.Y₀.Raw) (u : Unit) : PMF (Z.Y₀.Ans w × Unit) := .pure (g w, u)
  have hr' : w ∈ (lawWith K (q.serve (stepOn v z) x₀) ()).support := by
    rw [lawWith_via, lawWith_via] at hr
    have : (fun w u => lawWith (fun c u => lawWith h₀ (answering g c) u)
        (call (R := Two (fun _ : Empty => Unit) Z.Y₀.Ans) (.inr w)) u) = K :=
      funext fun w => funext fun u => (lawWith_call ..).trans rfl
    rwa [this] at hr
  rw [lawWith_serve, PMF.mem_support_map_iff] at hr'
  obtain ⟨u, hu, rfl⟩ := hr'
  have still (w : Z.Y₀.Raw) : lawWith K (call w) () = .pure (g w, ()) := lawWith_call ..
  have he (c x) (hx : Inv S.X x ∧ x.known.isSome) : under K (stepOn v z) c (x, ()) =
      (parties' (S := Z.top) S.X (filling Z.fill₀) g v z c x).map fun r => (r.1, r.2, ()) := by
    have st := step_still (X := S.X) (I := filling Z.fill₀) (S := Z.top) v still (under := fun _ l => pure (v l))
      (fun _ _ _ _ => rfl) c hx
    have lifts {q} {l : PMF (c.Ans × S.E.Real)} (k : lawWith K q () = l.map (·, ())) :
        (lawWith K q ()).map (fun r => (r.1.1, r.1.2, r.2)) = l.map fun r => (r.1, r.2, ()) := by rw [k, PMF.map_comp]; rfl
    cases c
    case fix => exact lifts (PMF.pure_map (·, ()) ((), x)).symm
    case draw i => exact lifts (salted_still still ..)
    case hash w =>
      refine lifts ((lawWith_map ..).trans ?_)
      have := code_still still (Z.Y₀.expand w)
      rw [via_self] at this
      rw [this, fixed_of (expand_pure g w), PMF.pure_map, PMF.pure_map]
      exact (PMF.pure_map (·, ()) (SeedEngine.Specified.Witness.typed g w, x)).symm
    all_goals exact lifts st
  have i₀ : Inv S.X x₀ := (Inv.first t₀).dressed t₀ fun _ => rfl
  have A := acts_of (H := under K (stepOn v z)) g v good.shape z (fun x => (x, ())) (·.1) (fun _ => rfl) he
  have L := like_of (Z := Z) (fun _ => rfl) r.one he A
  have F := follows_of (Z := Z) (fun _ => rfl) r.one he A
  have j₀ : ∃ x, (Inv S.X x ∧ x.known.isSome) ∧ (x₀, ()) = (x, ()) := ⟨_, ⟨i₀, rfl⟩, rfl⟩
  obtain ⟨path, -, sync⟩ := path_back (μ := copy₀ S) (m := ⟨0, fun _ => [], fun _ _ => none⟩) L _ (untilVerdict_only r.lasting (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ => rfl) j₀
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩ u hu
  have kept := kept_path L F ∅ _ j₀ ⟨fun _ _ h => absurd rfl h, fun _ => rfl, fun _ _ h => absurd h List.not_mem_nil,
    fun _ _ _ h => absurd h (Option.some_ne_none _).symm⟩ u hu
  have one := one_path L F _ (until_first r.lasting) j₀ ⟨fun _ _ h => absurd rfl h, fun _ _ _ _ h => nomatch h⟩ _ path
  have src (rid) : (values g v p.prog).table.src rid = t := funext fun U => steady () (Classical.arbitrary _) rid U (book g)
  obtain ⟨rid, res, pass, held⟩ := untilVerdict_all (t := (values g v p.prog).table) r.honest A r.ok good r.fits r.wraps
    (fun r d e => hg (.inr (.chain r d e))) (fun rid a => src rid ▸ (r.good a).1) j₀ rfl (u.1.1, u.2) path
  rw [src] at pass
  obtain ⟨s, named, s₁, s₂, im, all⟩ := true_of_passed f r.fits some₁ pass (r.good _).1
  obtain ⟨-, -, -, -, targets, -⟩ := f.programs _ _ (r.fits.parse p.salt fun _ _ => rfl)
  have each (i : G.H) : u.1.2.1.name (S.holder i) 1 = u.1.1.1 ∧ u.1.2.2.keys i (u.1.1.1, (S.K.decode u.1.1.2.1).rho,
      (S.K.decode u.1.1.2.1).t.getD 0) = some (truePoints (S.J (S.K.expandA (S.K.decode u.1.1.2.1).rho))
        (S.K.expandA (S.K.decode u.1.1.2.1).rho) s named i) := by
    obtain ⟨o, got, dec, tag, pts⟩ := all i
    have t' := sync.tracks (S.holder i) 1
    rw [held _ ⟨targets ▸ mem_univ _, out _⟩] at got
    dsimp only at got t'
    cases c : (dressed u.2.1 (values g v p.prog).table (some fun _ => (values g v p.prog).table)).runs (S.holder i) 1 <;>
      rw [c] at got t' <;> try cases got
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 t'.2
    rw [S.holder.symm_apply_apply] at hy
    obtain ⟨n, o', e, -, rfl⟩ := kept.keys _ _ _ hy
    obtain rfl := (one.2 _ _ _ _ e).1
    obtain ⟨name, rfl⟩ := Run.passed.inj (c.symm.trans e)
    have same := tag _ (one.2 _ _ _ _ c).2
    refine ⟨name.symm.trans same, ?_⟩
    rw [← pts, ← dec, ← same, name]
    exact hy
  have lead := (each (S.holder.symm p.lead)).1
  rw [S.holder.apply_symm_apply] at lead
  refine ⟨s, named, s₁, s₂, im, fun i => ?_⟩
  show u.1.2.2.keys i (u.1.2.1.name p.lead 1, _, _) = _
  rw [lead]
  exact (each i).2
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
