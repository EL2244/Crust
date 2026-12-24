import Nunatak.Engine.Proof.Hosts.KeepSeeds
/-! # The seed invariants along the real engine

`RState.SeedJ` gathers four parts of the invariant of the real engine that read the seeds the hook holds: the seeds that the
state refers to are drawn (`Held`), the runs' old roundings, the kept roundings and the done runs' openings are true. A seed
that is held stays as it is, so these parts hold whatever other seeds the hook draws (`SeedJ.grow`). -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts Nunatak.Engine.Coin

section SeedJ
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)

/-- The parts of the invariant that read the seeds: held seeds, true old roundings, true kept roundings and true openings of
done runs. -/
structure RState.SeedJ (A : Mat) (z : RState F M) (st : RandState F M) : Prop where
  held : z.Held c st
  gold : z.GOldTrue (st.view c Fpr keys)
  kept : z.KeptTrue (st.view c Fpr keys)
  done : z.DoneTrue A (st.view c Fpr keys)

theorem RandState.Held.grow {roles sd} {st st' : RandState F M} (h : st.Held c roles sd) (g : Grow st st') : st'.Held c roles sd :=
  fun K hK => by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (h K hK)
    rw [g _ _ e]; rfl

theorem SeedView.of_grow {st st' : RandState F M} (g : Grow st st') {roles : Roles} {sd : Sid} (h : st.Held c roles sd)
    (K : Piece) : (st'.view c Fpr keys).of roles K sd = (st.view c Fpr keys).of roles K sd :=
  view_grow c Fpr keys g (h K)

theorem SeedView.at_grow {st st' : RandState F M} (g : Grow st st') {rq : Request} {sd : Sid}
    (h : st.Held c rq.plan.roles sd) (ho : ∀ o ∈ rq.plan.old, st.Held c rq.plan.roles o.1) :
    (st'.view c Fpr keys).at rq sd = (st.view c Fpr keys).at rq sd := by
  funext K s'
  unfold SeedView.at
  split_ifs with hs
  · obtain ⟨o, ho', e⟩ := List.mem_map.1 hs.1
    rw [← e]; exact view_grow c Fpr keys g (ho o ho' K)
  · exact view_grow c Fpr keys g (h K)

/-- The old names of each run's plan are held: the run kept them, and kept names are held. -/
theorem RState.Held.old {c'} {z : RState F M} {st : RandState F M} (h : z.Held c st) (hz : z.Good c') {r : Run F M}
    (hr : r ∈ z.runs) : ∀ o ∈ r.plan.old, st.Held c r.plan.roles o.1 := fun o ho => by
  obtain ⟨g, hg⟩ := hz.taken r hr o ho
  exact h.2.1 _ hg
theorem Plan.oldAt_old {p : Plan} {j : ℕ} (h1 : p.fresh ≤ j) (h2 : j < p.nonces) :
    ∃ x ∈ p.old, p.oldAt j = some x := by
  unfold Plan.oldAt Plan.nonces at *
  rw [if_neg (by omega)]
  have hl : j - p.fresh < p.old.length := by omega
  exact ⟨p.old[j - p.fresh], List.getElem_mem hl, List.getElem?_eq_getElem hl⟩

/-- The piece of an old nonce reads the seed at the old nonce's name alone. -/
theorem noncePiece_old {seed seed' : Sid → Seed F M} {s s' : Sid} {p : Plan} {j : ℕ} (h1 : p.fresh ≤ j)
    (h2 : j < p.nonces) (hs : ∀ o ∈ p.old, seed o.1 = seed' o.1) : noncePiece seed s p j = noncePiece seed' s' p j := by
  obtain ⟨x, hx, e⟩ := Plan.oldAt_old h1 h2
  unfold noncePiece; rw [e]; dsimp only; rw [hs x hx]

/-- **The seed invariants stay as the hook draws more seeds.** -/
theorem RState.SeedJ.grow {A : Mat} {z : RState F M} {st st' : RandState F M} (h : z.SeedJ c Fpr keys A st)
    (hz : z.Good c) (g : Grow st st') : z.SeedJ c Fpr keys A st' := by
  obtain ⟨⟨h1, h2, h3⟩, hg, hk, hd⟩ := h
  have hH : z.Held c st := ⟨h1, h2, h3⟩
  refine ⟨⟨fun r hr sd hs => ⟨(h1 r hr sd hs).1.grow c g, fun o ho => ((h1 r hr sd hs).2 o ho).grow c g⟩,
    fun e he => (h2 e he).grow c g, fun x hx => (h3 x hx).imp fun rq h => ⟨h.1, h.2.grow c g⟩⟩, ?_, ?_, ?_⟩
  · intro r hr
    refine ⟨fun j hj1 hj2 => ?_, (hg r hr).2⟩
    rw [(hg r hr).1 j hj1 hj2]
    congr 1; funext K
    exact noncePiece_old hj1 hj2 fun o ho => (SeedView.of_grow c Fpr keys g (hH.old c hz hr o ho) K).symm
  · intro e he
    rw [hk e he]
    congr 1; funext K
    rw [SeedView.of_grow c Fpr keys g (h2 e he) K]
  · intro r hr hdn rq sd hrq hsd
    have hplan := (Run.request_some hrq).1
    have e := SeedView.at_grow c Fpr keys g (rq := rq) (sd := sd) (hplan ▸ (h1 r hr sd hsd).1)
      (fun o ho => hplan ▸ hH.old c hz hr o (hplan ▸ ho))
    simp only [e]
    exact hd r hr hdn rq sd hrq hsd
theorem Inputs.gFresh_congr (I : Inputs F M) {st st' : RunState F M} (h1 : st.mine = st'.mine) (h2 : st.theirs = st'.theirs) :
    I.gFresh st = I.gFresh st' := by
  obtain ⟨p, m, t, f⟩ := st; obtain ⟨p', m', t', f'⟩ := st'
  simp only at h1 h2; subst h1 h2; rfl
theorem Inputs.w1Hat_congr (I : Inputs F M) {st st' : RunState F M} (h1 : st.mine = st'.mine) (h2 : st.theirs = st'.theirs) :
    I.w1Hat st = I.w1Hat st' := by
  obtain ⟨p, m, t, f⟩ := st; obtain ⟨p', m', t', f'⟩ := st'
  simp only at h1 h2; subst h1 h2; rfl

/-- What the seed invariants read of a run. -/
def Run.seedShape (r : Run F M) :=
  (r.party, r.me, r.plan, r.own, r.other, r.sid, r.gOld, r.done, if r.done then some (r.st.mine, r.st.theirs) else none)

/-- Runs with the same seed shapes, the same kept nonces and index, and no fewer names, keep the seed invariants. -/
theorem RState.SeedJ.of_shape {A : Mat} {z z' : RState F M} {st : RandState F M} (h : z.SeedJ c Fpr keys A st)
    (hr : z'.runs.map Run.seedShape = z.runs.map Run.seedShape) (hk : z'.kept = z.kept) (hi : z'.index = z.index)
    (hn : z.names ⊆ z'.names) : z'.SeedJ c Fpr keys A st := by
  have back : ∀ y ∈ z'.runs, ∃ x ∈ z.runs, x.seedShape = y.seedShape := fun y hy => by
    have : y.seedShape ∈ z.runs.map Run.seedShape := hr ▸ List.mem_map_of_mem hy
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this; exact ⟨x, hx, e⟩
  obtain ⟨⟨h1, h2, h3⟩, hg, hkt, hd⟩ := h
  refine ⟨⟨fun y hy sd hs => ?_, fun e he => h2 e (by rwa [hk] at he),
    fun x hx => (h3 x (by rwa [hi] at hx)).imp fun rq h => ⟨hn h.1, h.2⟩⟩, fun y hy => ?_,
    fun e he => hkt e (by rwa [hk] at he), fun y hy hdn rq sd hrq hsd => ?_⟩
  · obtain ⟨x, hx, e⟩ := back y hy
    simp only [Run.seedShape, Prod.mk.injEq] at e
    rw [← e.2.2.1]; exact h1 x hx sd (e.2.2.2.2.2.1 ▸ hs)
  · obtain ⟨x, hx, e⟩ := back y hy
    simp only [Run.seedShape, Prod.mk.injEq] at e
    rw [← e.2.2.1, ← e.2.2.2.2.2.2.1]; exact hg x hx
  · obtain ⟨x, hx, e⟩ := back y hy
    have er : x.request = y.request := by
      simp only [Run.seedShape, Prod.mk.injEq] at e
      simp only [Run.request, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1]
    simp only [Run.seedShape, Prod.mk.injEq] at e
    obtain ⟨-, e2, -, -, -, e6, e7, e8, e9⟩ := e
    have hdx : x.done = true := e8 ▸ hdn
    rw [hdx, hdn] at e9; simp only [if_true, ite_true, Option.some.injEq, Prod.mk.injEq] at e9
    have := hd x hx hdx rq sd (er ▸ hrq) (e6 ▸ hsd)
    dsimp only at this ⊢
    have ei : Run.inputs F M A y rq sd ((st.view c Fpr keys).at rq sd) = Run.inputs F M A x rq sd ((st.view c Fpr keys).at rq sd) := by
      simp only [Run.inputs, e2, e7]
    rw [ei, Inputs.gFresh_congr _ e9.1.symm e9.2.symm, Inputs.w1Hat_congr _ e9.1.symm e9.2.symm]
    exact this
theorem toCap_fin (x : Fin cap) : toCap x.val = x := Fin.ext (by simp [toCap, Nat.mod_eq_of_lt x.isLt])

/-- **A party's kept roundings of a plan that it takes are true.** -/
theorem gOf_true {c'} {z : RState F M} {st : RandState F M} (hz : z.Good c') (hkt : z.KeptTrue (st.view c Fpr keys))
    {p : Party} {plan : Plan} (htk : ∀ o ∈ plan.old, ∃ g, (p, o.1, o.2.val, plan.roles, g) ∈ z.kept) {j : ℕ}
    (hj1 : plan.fresh ≤ j) (hj2 : j < plan.nonces) :
    z.gOf p plan j = Nunatak.gOf fun K => noncePiece ((st.view c Fpr keys).of plan.roles K) 0 plan j := by
  obtain ⟨x, hx, ex⟩ := Plan.oldAt_old hj1 hj2
  obtain ⟨g0, hg0⟩ := htk x hx
  unfold RState.gOf; rw [ex]; dsimp only
  have hne : z.kept.find? (fun k => decide (k.1 = p ∧ k.2.1 = x.1 ∧ k.2.2.1 = x.2.val)) ≠ none := by
    rw [Ne, List.find?_eq_none]; intro h'; exact h' _ hg0 (by simp)
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hne
  have hp := List.find?_some he
  simp only [decide_eq_true_eq] at hp
  have hmem := List.mem_of_find?_eq_some he
  rw [he]; simp only [Option.map_some, Option.getD_some]
  -- the found entry has the plan's roles: both entries name the same batch
  obtain ⟨rq₁, n₁, r₁, -⟩ := hz.kept e hmem
  obtain ⟨rq₂, n₂, r₂, -⟩ := hz.kept _ hg0
  have := hz.names.one _ n₁ _ n₂ (by simp [hp.2.1]); simp only at this; subst this
  have hroles : e.2.2.2.1 = plan.roles := r₁.trans r₂.symm
  rw [hkt e hmem, hroles, hp.2.1]
  congr 1; funext K
  unfold noncePiece; rw [ex]; dsimp only
  have : toCap e.2.2.1 = x.2 := by rw [hp.2.2]; exact toCap_fin x.2
  rw [this]

/-- **A new run keeps the seed invariants**: it took its plan, its old roundings are what its party kept, it is not done, and
if it has a name, the seeds of its name and old names are held. -/
theorem RState.SeedJ.addRun {c'} {A : Mat} {z : RState F M} {st : RandState F M} (h : z.SeedJ c Fpr keys A st)
    (hz : z.Good c') (nr : Run F M) (htk : ∀ o ∈ nr.plan.old, ∃ g, (nr.party, o.1, o.2.val, nr.plan.roles, g) ∈ z.kept)
    (hg : nr.gOld = z.gOf nr.party nr.plan) (hd : nr.done = false)
    (hh : ∀ sd, nr.sid = some sd → st.Held c nr.plan.roles sd ∧ ∀ o ∈ nr.plan.old, st.Held c nr.plan.roles o.1) :
    ({ z with runs := z.runs ++ [nr] } : RState F M).SeedJ c Fpr keys A st := by
  obtain ⟨⟨h1, h2, h3⟩, hgt, hkt, hdt⟩ := h
  have mem : ∀ y ∈ z.runs ++ [nr], y ∈ z.runs ∨ y = nr := fun y hy => by simpa using hy
  refine ⟨⟨fun y hy sd hs => ?_, h2, h3⟩, fun y hy => ?_, hkt, fun y hy hdn => ?_⟩
  · rcases mem y hy with hy | rfl
    · exact h1 y hy sd hs
    · exact hh sd hs
  · rcases mem y hy with hy | rfl
    · exact hgt y hy
    · refine ⟨fun j hj1 hj2 => ?_, fun j hj => ?_⟩
      · rw [hg]; exact gOf_true c Fpr keys hz hkt htk hj1 hj2
      · rw [hg]; unfold RState.gOf Plan.oldAt
        rw [if_neg (by unfold Plan.nonces at hj; omega), List.getElem?_eq_none (by unfold Plan.nonces at hj; omega)]
  · rcases mem y hy with hy | rfl
    · exact hdt y hy hdn
    · simp [hd] at hdn
/-- **A run that gets its name keeps the seed invariants**, if the seeds of its name and old names are held. -/
theorem RState.SeedJ.nameRun {c'} {A : Mat} {z : RState F M} {st : RandState F M} (h : z.SeedJ c Fpr keys A st)
    (hz : z.Good c') {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r) (hsd0 : r.sid = none) (n₂ : B32) (sd : Sid)
    (hh : st.Held c r.plan.roles sd ∧ ∀ o ∈ r.plan.old, st.Held c r.plan.roles o.1) :
    (z.setRun i { r with other := some n₂, sid := some sd }).SeedJ c Fpr keys A st := by
  have hr : r ∈ z.runs := List.mem_of_getElem? hi
  have hd0 : r.done = false := (hz.noPart r hr (hz.noName r hr hsd0).1).2.2
  obtain ⟨⟨h1, h2, h3⟩, hgt, hkt, hdt⟩ := h
  have mem : ∀ y ∈ (z.setRun i { r with other := some n₂, sid := some sd }).runs, y ∈ z.runs ∨
      y = { r with other := some n₂, sid := some sd } := fun y hy => by
    rcases List.mem_or_eq_of_mem_set hy with h | h
    · exact .inl h
    · exact .inr h
  refine ⟨⟨fun y hy sd' hs => ?_, h2, h3⟩, fun y hy => ?_, hkt, fun y hy hdn => ?_⟩
  · rcases mem y hy with hy | rfl
    · exact h1 y hy sd' hs
    · simp only [Option.some.injEq] at hs; subst hs; exact hh
  · rcases mem y hy with hy | rfl
    · exact hgt y hy
    · exact hgt r hr
  · rcases mem y hy with hy | rfl
    · exact hdt y hy hdn
    · simp [hd0] at hdn
/-- **A delivered run keeps the seed invariants**: with its openings true, its fresh nonces kept with their roundings from the
openings, and its batch joined with any indices. -/
theorem RState.SeedJ.deliver {c'} {A : Mat} {z : RState F M} {st : RandState F M} (h : z.SeedJ c Fpr keys A st)
    (hz : z.Good c') {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r) {rq : Request} {sd : Sid}
    (hrq : r.request = some rq) (hsd : r.sid = some sd) (st1 : RunState F M)
    (hround : (∀ k : Fin cap, k.val < rq.plan.fresh →
        (Run.inputs F M A r rq sd ((st.view c Fpr keys).at rq sd)).gFresh st1 k =
          Nunatak.gOf fun K => ((st.view c Fpr keys).at rq sd K sd).nonce k) ∧
      (∀ t : Fin cap, t.val < rq.plan.attempts.length →
        (Run.inputs F M A r rq sd ((st.view c Fpr keys).at rq sd)).w1Hat st1 t =
          w1Of (x's A (fun K => noncePiece ((st.view c Fpr keys).at rq sd K) sd rq.plan (rq.plan.placeOf t))
            (fun K => maskImage A (((st.view c Fpr keys).at rq sd K sd).attempt t))
            (fun K => dither'Of (((st.view c Fpr keys).at rq sd K sd).attempt t))) +
          ((st.view c Fpr keys).at rq sd 0 sd).eta t + ((st.view c Fpr keys).at rq sd 1 sd).eta t)) :
    let I := Run.inputs F M A r rq sd ((st.view c Fpr keys).at rq sd)
    let z4 := (z.setRun i (r.took st1)).keepAt (r.took st1) sd fun k => I.gFresh st1 (toCap k)
    z4.SeedJ c Fpr keys A st ∧ ∀ idx, (z4.join rq sd idx).SeedJ c Fpr keys A st := by
  intro I z4
  have hr : r ∈ z.runs := List.mem_of_getElem? hi
  have hplan := (Run.request_some hrq).1
  obtain ⟨⟨h1, h2, h3⟩, hgt, hkt, hdt⟩ := h
  have mem : ∀ y ∈ z4.runs, y ∈ z.runs ∨ y = r.took st1 := fun y hy => by
    rcases List.mem_or_eq_of_mem_set hy with h | h
    · exact .inl h
    · exact .inr h
  have hat : ∀ K, (st.view c Fpr keys).at rq sd K sd = (st.view c Fpr keys).of r.plan.roles K sd := fun K => by
    simp [SeedView.at, SeedView.of, hplan]
  have held : z4.Held c st := by
    refine ⟨fun y hy sd' hs => ?_, fun e he => ?_, fun x hx => ?_⟩
    · rcases mem y hy with hy | rfl
      · exact h1 y hy sd' hs
      · exact h1 r hr sd' hs
    · rcases List.mem_append.1 he with he | he
      · exact h2 e he
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
        exact (h1 r hr sd hsd).1
    · exact h3 x hx
  have gold : z4.GOldTrue (st.view c Fpr keys) := fun y hy => by
    rcases mem y hy with hy | rfl
    · exact hgt y hy
    · exact hgt r hr
  have kept : z4.KeptTrue (st.view c Fpr keys) := fun e he => by
    rcases List.mem_append.1 he with he | he
    · exact hkt e he
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
      have hk' : k < rq.plan.fresh := by rw [hplan]; exact List.mem_range.1 hk
      have hv : (toCap k).val = k := Fin.ext_iff.1 rfl |>.trans (by simp [toCap, Nat.mod_eq_of_lt (lt_of_lt_of_le hk'
        (hplan ▸ (hz.honest r hr).2.2.1))])
      show I.gFresh st1 (toCap k) = _
      rw [hround.1 (toCap k) (by rw [hv]; exact hk')]
      congr 1; funext K; rw [hat K]; rfl
  have done : z4.DoneTrue A (st.view c Fpr keys) := fun y hy hdn rq' sd' hrq' hsd' => by
    rcases mem y hy with hy | rfl
    · exact hdt y hy hdn rq' sd' hrq' hsd'
    · have e1 : rq' = rq := by rw [show (r.took st1).request = r.request from rfl, hrq] at hrq'; cases hrq'; rfl
      have e2 : sd' = sd := by rw [show (r.took st1).sid = r.sid from rfl, hsd] at hsd'; cases hsd'; rfl
      subst e1 e2
      exact hround
  refine ⟨⟨held, gold, kept, done⟩, fun idx => ⟨⟨held.1, held.2.1, fun x hx => ?_⟩, gold, kept, done⟩⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact held.2.2 x hx
  · obtain ⟨rq₀, e₀, n₀⟩ := hz.names.runs r hr sd hsd
    rw [hrq] at e₀; cases e₀
    have : x.1.1 = sd := by
      obtain ⟨j, hj, ex⟩ := List.mem_iff_getElem.1 hx
      rw [← ex, List.getElem_zipWith]
    rw [this]
    exact ⟨rq, n₀, hplan ▸ (h1 r hr sd hsd).1⟩
/-- **The second signer's dealt halves are the honest dealer's**, at the plan's items, for each run that holds its part. -/
def RState.DealtIn (A : Mat) (v : SeedView F M) (z : RState F M) : Prop :=
  ∀ r ∈ z.runs, ∀ rq sd P, r.request = some rq → r.sid = some sd → r.st.part = some P → ¬ c.At rq.plan.roles 0 →
    r.me = 1 → ∀ (side : Side) (k : Fin cap), k.val < rq.plan.items side →
      Inputs.dealtIn P side k = dealtHalves A rq sd (v.at rq sd 0) (v.at rq sd 1) side k
end SeedJ
end Nunatak.Engine
