import Moulin.JFaceA
import Lang.Eval
/-! The forms of the public successor, and what it keeps. -/
namespace Threshold.Moulin
open E2E E2E.RO Fields MM Spec Classical
variable {o : Ops} {U : Setup} {P : SP} {π : Pub} {e : Entry} {inp msg : Bytes} {x : Nxt}

def Ready (U : Setup) (π : Pub) : Prop := ∃ cs, π.cs = some cs ∧ π.hd.kind = .batch ∧ cs.length = (U.par π.hd).k + 9
structure PInv (U : Setup) (π : Pub) : Prop where
  task : π.hd.kind ≠ .keygen → π.hd.kh.isSome ∧ π.name.isSome
  fresh : π.rid = none → π.cs = none ∧ π.round = 1 ∧ π.tr = []
  run : π.rid.isSome → π.cs = none → π.round = π.tr.length + 2 ∧
    π.tr.length ≤ (U.par π.hd).stop π.i ∧ ((U.par π.hd).keeps π.i → π.tr.length < (U.par π.hd).stop π.i)
  post : ∀ cs, π.cs = some cs → (U.par π.hd).keeps π.i ∧ (U.par π.hd).stop π.i ≤ cs.length ∧
    (π.round = cs.length + 2 ∨ π.hd.kind = .batch ∧ cs.length = (U.par π.hd).k + 9 ∧ π.round = cs.length + 1) ∧
    (π.hd.kind = .batch → cs.length ≤ (U.par π.hd).k + 9) ∧ (π.hd.kind = .keygen → cs.length ≤ 26) ∧
    (π.hd.kind = .reshare ∨ π.hd.kind = .keygen ∧ cs.length = 26 → π.key.isSome)
  idle : ¬ Ready U π → π.unused = [] ∧ π.ph = []
  spent : ∀ φ ∈ π.ph, Shape φ.I ∧ ∀ a ∈ φ.I, a ∉ π.unused
theorem pinv (h : SInv U P) : PInv U (pub P) where
  task := h.task.1
  fresh e := ⟨(h.fresh e).2.1, (h.fresh e).2.2, by simp only [pub, (h.fresh e).1, RunSt.init, List.map_nil]⟩
  run a b := by have := (h.run a).2 b; simpa only [pub, List.length_map] using this
  post := h.post
  idle a := ⟨(h.idle a).1, congrArg (List.map blankPh) (h.idle a).2⟩
  spent φ m := by obtain ⟨ψ, z, rfl⟩ := List.mem_map.1 m; exact h.spent ψ z

inductive Nx (U : Setup) (π : Pub) (inp msg : Bytes) : Entry → Nxt → Prop
  | first rid rc th (h : π.rid = none) :
    Nx U π inp msg .first ({ π with rid := some rid, rc := rc, th := th, round := 2, tr := [] }, .msg none, none)
  | run c th (hr : π.rid.isSome) (hc : π.cs = none) (hs : π.tr.length < (U.par π.hd).stop π.i)
      (hn : ¬ (π.tr.length + 1 = (U.par π.hd).stop π.i ∧ (U.par π.hd).keeps π.i)) :
    Nx U π inp msg .step ({ π with th := th, tr := π.tr ++ [c], round := π.round + 1 }, .sealed, none)
  | pass c th (hr : π.rid.isSome) (hc : π.cs = none) (hp : π.tr.length + 1 = (U.par π.hd).stop π.i ∧ (U.par π.hd).keeps π.i)
      (hk : π.hd.kind ≠ .reshare) :
    Nx U π inp msg .step ({ π with th := th, tr := π.tr ++ [c], cs := some (π.tr ++ [c]), round := π.round + 1 }, .sealed, none)
  | moved c th (hr : π.rid.isSome) (hc : π.cs = none) (hp : π.tr.length + 1 = (U.par π.hd).stop π.i ∧ (U.par π.hd).keeps π.i)
      (hk : π.hd.kind = .reshare) : Nx U π inp msg .step
    ({ π with th := th, tr := π.tr ++ [c], cs := some (π.tr ++ [c]), round := π.round + 1, key := π.hd.kh }, .sealed, π.hd.kh)
  | post cs c th (hr : π.rid.isSome) (hc : π.cs = some cs)
      (h : π.hd.kind = .keygen ∧ cs.length < 25 ∨ π.hd.kind = .batch ∧ cs.length = (U.par π.hd).k + 7) :
    Nx U π inp msg .step ({ π with th := th, cs := some (cs ++ [c]), round := π.round + 1 }, .sealed, none)
  | write cs c th k (hr : π.rid.isSome) (hc : π.cs = some cs) (hk : π.hd.kind = .keygen) (h : cs.length = 25) :
    Nx U π inp msg .step ({ π with th := th, cs := some (cs ++ [c]), round := π.round + 1, key := some k }, .sealed, some k)
  | ready cs c th st un wh (hr : π.rid.isSome) (hc : π.cs = some cs) (hk : π.hd.kind = .batch) (h : cs.length = (U.par π.hd).k + 8) :
    Nx U π inp msg .step ({ π with th := th, cs := some (cs ++ [c]), st := st, unused := un, wh := wh }, .quiet, none)
  | report (hr : π.rid.isSome) : Nx U π inp msg .step (π, .report, none)
  | begin (φ : RPhase) (hr : π.rid.isSome) (h : Ready U π) (hm : (inp.take 32).length = 32) (hu : ∀ t ∈ codesOf (inp.drop 32), t ∈ π.unused)
      (hφ : φ.I = codesOf (inp.drop 32) ∧ φ.r = 1 ∧ φ.over = false) (hs : Shape (codesOf (inp.drop 32))) :
    Nx U π inp msg .begin ({ π with unused := π.unused.filter (· ∉ codesOf (inp.drop 32)), ph := π.ph ++ [φ] }, .sealed, none)
  | assist (φ : RPhase) (hr : π.rid.isSome) (h : Ready U π) (hm : (inp.take 32).length = 32) (hu : ∀ t ∈ codesOf (inp.drop 32), t ∈ π.unused)
      (hφ : φ.I = codesOf (inp.drop 32) ∧ φ.r = 1 ∧ φ.over = false) (hs : Shape (codesOf (inp.drop 32))) (ha : π.i ∉ inMask (inp.take 32) 16) :
    Nx U π inp msg .assist ({ π with unused := π.unused.filter (· ∉ codesOf (inp.drop 32)), ph := π.ph ++ [φ] }, .sealed, none)
  | go (φ : RPhase) t (hφ : openAt π.ph (inp.headD 255) = some (φ, t)) :
    Nx U π inp msg .phase ({ π with ph := π.ph.set t { φ with r := φ.r + 1 } }, .loud, none)
  | ends (φ : RPhase) t (hφ : openAt π.ph (inp.headD 255) = some (φ, t)) :
    Nx U π inp msg .free ({ π with ph := π.ph.set t { φ with over := true } }, .quiet, none)
  | free (φ : RPhase) t j (hφ : openAt π.ph (inp.headD 255) = some (φ, t)) : Nx U π inp msg .free ({ π with
      ph := π.ph.set t { φ with over := true }, unused := returns (π.ph.flatMap (·.I)) π.unused φ.I j }, .msg none, none)
  | close (hr : π.rid.isSome) (hc : π.cs = none) (h : π.tr.length < (U.par π.hd).k + 6) : Nx U π inp msg .close (π, .sealed, none)
  | handed (hr : π.rid.isSome) : Nx U π inp msg .handed (π, .quiet, none)

theorem stop_keygen {R : Par} (h : R.kind = .keygen) (i : Place) : R.stop i = 22 := by
  have n : ¬ R.pk := fun c => by rw [c.1] at h; cases h
  unfold Par.stop Par.k Par.lens
  rw [if_neg (by rw [h]; decide), if_neg (fun c => n c.1), if_neg n, if_neg (by rw [h]; decide), List.length_map]
  rfl
theorem stop_batch {R : Par} {i : Place} (h : R.kind ≠ .reshare) (hk : R.keeps i) : R.stop i = R.k + 7 := by
  unfold Par.stop; rw [if_neg h, if_neg hk.2]
theorem stop_move {R : Par} {i : Place} (h : R.kind = .reshare) : (R.keeps i → R.stop i = 5) ∧ (¬ R.keeps i → R.stop i = 4) := by
  unfold Par.stop Par.keeps
  rw [if_pos h]
  refine ⟨fun k => if_neg (k.1.resolve_left (not_not.2 h)), fun k => if_pos (not_not.1 fun c => k ⟨.inr c, fun d => ?_⟩)⟩
  have := d.1.1; rw [h] at this; cases this
theorem plan_some {pl : Plan} (h : stepPlan U π.sp = some pl) : π.rid.isSome ∧ (π.cs = none → π.tr.length < (U.par π.hd).stop π.i) ∧
    ∀ cs, π.cs = some cs → π.hd.kind = .batch → cs.length = (U.par π.hd).k + 7 ∨ cs.length = (U.par π.hd).k + 8 := by
  unfold stepPlan at h
  simp only [Pub.sp, List.length_map] at h
  cases hr : π.rid with
  | none => rw [hr] at h; cases h
  | some rid =>
    refine ⟨rfl, fun c => Nat.lt_of_not_le fun z => ?_, fun cs c k => not_not.1 fun z => ?_⟩
    · simp only [hr, c] at h; rw [if_pos (.inr z)] at h; cases h
    · simp only [hr, c, k] at h; rw [if_neg (by omega), if_neg (by omega)] at h; cases h
theorem evalH_bind {α β : Type} [Inhabited α] [Inhabited β] (H : Bytes → Y) {T : Skel.Prog Bytes Y α} (h : NoCoin T) (f : α → Skel.Prog Bytes Y β) :
    evalH H (T.bind f) = evalH H (f (evalH H T)) := by
  induction T with
  | ret a => rfl
  | ask x k ih => exact ih _ (h _)
  | coin d k ih => exact h.elim
theorem noCoin_pick : ∀ l : List Bytes, NoCoin (askAll l)
  | [] => trivial
  | _ :: l => fun _ => (noCoin_pick l).bind fun _ => trivial
theorem noCoin_pickSeed (E : Env) (A : Mat) (μ : Y) (ψ : List FP) : ∀ l, NoCoin (pickSeed E A μ ψ l)
  | [] => trivial
  | _ :: l => fun _ => (noCoin_pick _).bind fun _ => (noCoin_pickSeed E A μ ψ l).bind fun _ => trivial
theorem length_pickSeed (H : Bytes → Y) (E : Env) (A : Mat) (μ : Y) (ψ : List FP) : ∀ l, (evalH H (pickSeed E A μ ψ l)).length = l.length
  | [] => rfl
  | x :: l => by
    rw [pickSeed, evalH_bind H (show NoCoin (askH _) from fun _ => trivial), evalH_bind H (noCoin_pick _), Skel.Prog.map, evalH_bind H (noCoin_pickSeed E A μ ψ l)]
    exact congrArg (· + 1) (length_pickSeed H E A μ ψ l)
theorem length_mapM {α : Type} : ∀ {l : List (Option α)} {r : List α}, l.mapM id = some r → r.length = l.length
  | [], _, h => by cases h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact congrArg (· + 1) (length_mapM h2)
theorem length_flatP {α : Type} : ∀ l : List (α × α), (flatP l).length = 2 * l.length
  | [] => rfl
  | _ :: l => by
    have := length_flatP l
    simp only [flatP, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at this ⊢
    omega
theorem length_picks {H : Bytes → Y} {E : Env} {A : Mat} {R : Par} {cs wh μ ψ I L} (h : evalH H (picksOf E A R cs wh μ ψ I) = some L) :
    L.length = 2 * (nonces I).length := by
  rw [picksOf, Skel.Prog.map, evalH_bind H (noCoin_pickSeed ..)] at h
  obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [length_flatP, length_mapM h1, length_pickSeed, List.length_zipIdx, List.length_map]
attribute [local irreducible] valV readLong evalH pubH picksOf inMask in
theorem next_cases (hI : PInv U π) (h : next o U π e inp msg = some x) : Nx U π inp msg e x := by
  unfold next at h
  cases e <;> dsimp only at h <;> try cases h
  case first =>
    split at h <;> cases h
    next c => exact .first _ _ _ (Option.not_isSome_iff_eq_none.1 c)
  case step =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨pl, hp, -⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨hr, h1, h2⟩ := plan_some hp
    unfold stepNext
    split
    · next hc =>
      unfold runNext
      dsimp only
      split
      · next c => split; exact .moved _ _ hr hc c ‹_›; exact .pass _ _ hr hc c ‹_›
      · next c => exact .run _ _ hr hc (h1 hc) c
    · next cs hc =>
      split
      · next hk =>
        have := (hI.post cs hc).2.1
        rw [stop_keygen hk] at this
        unfold keyNext
        dsimp only
        split; exact .report hr
        split; exact .post _ _ _ hr hc (.inl ⟨hk, by omega⟩)
        split; exact .post _ _ _ hr hc (.inl ⟨hk, by omega⟩)
        split; exact .post _ _ _ hr hc (.inl ⟨hk, by omega⟩)
        exact .write _ _ _ _ hr hc hk (by omega)
      · next hk =>
        unfold batchNext
        dsimp only
        split
        · next c => exact .post _ _ _ hr hc (.inr ⟨hk, c⟩)
        · next c => exact .ready _ _ _ _ _ _ hr hc hk ((h2 cs hc hk).resolve_left c)
      · exact .report hr
  case begin =>
    split at h
    · next rid cs k hr hc _ =>
      split at h <;> cases h
      next c => exact .begin _ (by rw [hr]; rfl) ⟨cs, hc, c.2.2.2.1, c.2.2.2.2.1⟩ c.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.1 ⟨rfl, rfl, rfl⟩ c.2.2.2.2.2.1
    · cases h
  case assist =>
    split at h
    · next rid cs k hr hc _ =>
      split at h <;> cases h
      next c =>
        exact .assist _ (by rw [hr]; rfl) ⟨cs, hc, c.2.2.2.1, c.2.2.2.2.1⟩ c.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.1 ⟨rfl, rfl, rfl⟩ c.2.2.2.2.2.1
          fun m => absurd (c.2.2.1.2 m) (by decide)
    · cases h
  case phase =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .go y.1 y.2 hy
  case free =>
    split at h
    · next y _ hφ _ =>
      split at h
      · split at h
        · cases h; exact .ends y.1 y.2 hφ
        split at h <;> cases h
        exact .free y.1 y.2 _ hφ
      · cases h
    · cases h
  case close =>
    split at h <;> cases h
    next c => exact .close c.1 c.2.1 c.2.2.2.2
  case handed =>
    split at h <;> cases h
    next c => exact .handed c

theorem ready_of_phase (hI : PInv U π) {p : Nat} {y : RPhase × Nat} (h : openAt π.ph p = some y) : Ready U π ∧ π.rid.isSome := by
  have r : Ready U π := not_not.1 fun c => by rw [(hI.idle c).2] at h; cases h
  obtain ⟨cs, hc, -⟩ := id r
  refine ⟨r, ?_⟩
  cases e : π.rid with
  | none => rw [(hI.fresh e).1] at hc; cases hc
  | some _ => rfl
/-- What stays, and what only grows. -/
theorem Nx.keeps (hI : PInv U π) (h : Nx U π inp msg e x) : (x.1.p = π.p ∧ x.1.hd = π.hd ∧ x.1.name = π.name ∧ x.1.i = π.i ∧
    x.1.nonce = π.nonce ∧ x.1.keyed = π.keyed) ∧ x.1.rid.isSome ∧ (e ≠ .first → x.1.rid = π.rid) ∧ (π.rid.isSome → e ≠ .first) ∧
    (π.cs.isSome → x.1.cs.isSome) ∧ π.round ≤ x.1.round ∧ (x.2.1 = .sealed → e ≠ .close → e ≠ .begin ∧ e ≠ .assist → x.1.round = π.round + 1) := by
  have s : π.p = π.p ∧ π.hd = π.hd ∧ π.name = π.name ∧ π.i = π.i ∧ π.nonce = π.nonce ∧ π.keyed = π.keyed := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases h with
  | first rid rc th h =>
    exact ⟨s, rfl, fun c => absurd rfl c, fun c => (by rw [h] at c; cases c), id, by rw [(hI.fresh h).2.1]; exact Nat.le_succ 1, nofun⟩
  | run _ _ hr => exact ⟨s, hr, fun _ => rfl, fun _ => nofun, id, Nat.le_succ _, fun _ _ _ => rfl⟩
  | pass _ _ hr | moved _ _ hr | post _ _ _ hr | write _ _ _ _ hr =>
    exact ⟨s, hr, fun _ => rfl, fun _ => nofun, fun _ => rfl, Nat.le_succ _, fun _ _ _ => rfl⟩
  | ready _ _ _ _ _ _ hr => exact ⟨s, hr, fun _ => rfl, fun _ => nofun, fun _ => rfl, Nat.le_refl _, nofun⟩
  | report hr | handed hr => exact ⟨s, hr, fun _ => rfl, fun _ => nofun, id, Nat.le_refl _, nofun⟩
  | begin _ hr => exact ⟨s, hr, fun _ => rfl, fun _ => nofun, id, Nat.le_refl _, fun _ _ c => absurd rfl c.1⟩
  | assist _ hr => exact ⟨s, hr, fun _ => rfl, fun _ => nofun, id, Nat.le_refl _, fun _ _ c => absurd rfl c.2⟩
  | go _ _ hφ | ends _ _ hφ | free _ _ _ hφ =>
    exact ⟨s, (ready_of_phase hI hφ).2, fun _ => rfl, fun _ => nofun, id, Nat.le_refl _, nofun⟩
  | close hr => exact ⟨s, hr, fun _ => rfl, fun _ => nofun, id, Nat.le_refl _, fun _ c => absurd rfl c⟩
end Threshold.Moulin
