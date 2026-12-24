import Gyre.Party.Many.Proof.SeedExact
/-! # What a move on given draws does to the processes -/
noncomputable section
namespace Gyre.Party.Many.Seeds
open Common Classical Finset Member Gyre.Party.Seeds
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open scoped ENNReal
variable {p : Setup} {κ : Fixed} {K : ℕ} {g : Table} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {dec : Decoder} {wide : Bool}
  {ids : Fin p.N → Seed} {v : Vault K} {s : Drawn.State p} {f f' : ℕ → Seed32}

theorem reseed_get (n : ℕ) : (reseed f s).procs[n]? = (s.procs[n]?).map (sow (f n)) := by simp [reseed]
theorem reseed_reseed : reseed f (reseed f' s) = reseed f s := by simp [reseed, List.mapIdx_mapIdx, Function.comp_def]
theorem reseed_set {a b : Drawn.State p} (h : reseed 0 a = reseed 0 b) (n) {x y : Pr p} (e : sow 0 x = sow 0 y) :
    (a.procs.set n x).mapIdx (fun n => sow ((0 : ℕ → Seed32) n)) = (b.procs.set n y).mapIdx fun n => sow ((0 : ℕ → Seed32) n) := by
  have : _ = _ := congrArg State.procs h
  simp only [reseed] at this; simp only [List.mapIdx_set, this]; exact congrArg _ e
/-- The moves that read and change no process. -/
def Still : Move p → Prop | .join .. | .deliver .. | .approve .. => False | _ => True
theorem apply_still {x : Move p} (hx : Still x) (d) (P) : apply κ K g H E Ends dec wide ids v x { s with procs := P } d =
    ((apply κ K g H E Ends dec wide ids v x s d).1, { (apply κ K g H E Ends dec wide ids v x s d).2 with procs := P }) := by
  have e1 : State.slot { s with procs := P } = s.slot := rfl
  have e2 : State.held { s with procs := P } = s.held := rfl
  have e3 : State.stored { s with procs := P } = s.stored := rfl
  have e4 : State.had { s with procs := P } = s.had := rfl
  cases x <;> first | exact hx.elim | simp only [apply, e1, e2, e3, e4]
  case link => split <;> rfl
  case endorse => split <;> rfl
  case erase => cases s.stored _ _ _ <;> rfl
  case receive =>
    cases s.slot _ _; rfl
    simp only [Option.elim_some]; split; swap; rfl
    cases receive _ _ _ _ _ _ _ _ <;> rfl
theorem still_procs {x : Move p} (hx : Still x) (d) : (apply κ K g H E Ends dec wide ids v x s d).2.procs = s.procs := (congrArg (·.2.procs) (apply_still hx d s.procs) :)
theorem apply_reseed (x d) : reseed 0 (apply κ K g H E Ends dec wide ids v x (reseed f s) d).2 = reseed 0 (apply κ K g H E Ends dec wide ids v x s d).2 ∧
    ((∀ n y, s.procs[n]? = some y → ¬ Waits y.member.1 → f n = y.member.2.seed) →
      (apply κ K g H E Ends dec wide ids v x (reseed f s) d).1 = (apply κ K g H E Ends dec wide ids v x s d).1) := by
  have rr : reseed 0 (reseed f s) = reseed 0 s := reseed_reseed
  have ln : (reseed f s).procs.length = s.procs.length := by simp [reseed]
  have mk {l l' : List (Pr p)} {a b c d e} (o : l = l') : (⟨a, l, b, c, d, e⟩ : Drawn.State p) = ⟨a, l', b, c, d, e⟩ := o ▸ rfl
  by_cases hx : Still x
  · rw [show reseed f s = { s with procs := (reseed f s).procs } from rfl, apply_still hx]
    exact ⟨mk ((congrArg State.procs rr).trans (by simp only [reseed, still_procs hx])), fun _ => rfl⟩
  cases x <;> first | exact (hx trivial).elim | skip
  case join j c job =>
    simp only [apply, ln]; rw [show (reseed f s).slot = s.slot from rfl, show (reseed f s).held = s.held from rfl,
      show taskOf wide (reseed f s) = taskOf wide s from rfl]
    cases s.slot j _ with
    | none => exact ⟨rr, fun _ => rfl⟩
    | some c =>
      dsimp only [Option.elim]; split
      · cases join _ _ _ _ _ _ _ <;> exact ⟨by simp [reseed, List.mapIdx_mapIdx, Function.comp_def, List.mapIdx_append], fun _ => rfl⟩
      · exact ⟨rr, fun _ => rfl⟩
  case deliver n b =>
    simp only [apply, reseed_get]; rw [show Shut (reseed f s) b = Shut s b from rfl]; split; exact ⟨rr, fun _ => rfl⟩
    cases hy : s.procs[n]? with
    | none => exact ⟨rr, fun _ => rfl⟩
    | some y =>
      dsimp only [Option.elim, Option.map]; split <;> rename_i c
      · exact ⟨mk (reseed_set rr n rfl), fun _ => rfl⟩
      · exact ⟨mk (reseed_set rr n rfl), fun h => by rw [h n y hy c]; rfl⟩
  case approve n ctx m =>
    simp only [apply, reseed_get]; split; exact ⟨rr, fun _ => rfl⟩
    cases s.procs[n]? with
    | none => exact ⟨rr, fun _ => rfl⟩
    | some y =>
      obtain ⟨j, a, c, job, x, w⟩ := y
      cases job with
      | keygen | reshare => exact ⟨rr, fun _ => rfl⟩
      | sign name =>
        dsimp only [Option.map, Option.elim]; rw [show (reseed f s).stored = s.stored from rfl]
        cases s.stored _ j name with
        | none => exact ⟨rr, fun _ => rfl⟩
        | some h => exact ⟨mk (reseed_set rr n rfl), fun _ => rfl⟩
/-- How a process goes on: its party, record and number stay, and after dealing so do its batch and its wallet. -/
structure Goes (y z : Pr p) : Prop where
  (party : z.party = y.party) (record : z.record = y.record) (me : z.member.1.me = y.member.1.me) (fine : Fine z)
  (shown : Shown y.member.1 → Shown z.member.1)
  (dealt : ¬ Waits y.member.1 → ¬ Waits z.member.1 ∧ z.member.1.batch = y.member.1.batch ∧ z.member.2 = y.member.2)
theorem Goes.refl {y : Pr p} (h : Fine y) : Goes y y := ⟨rfl, rfl, rfl, h, id, fun h => ⟨h, rfl, rfl⟩⟩
theorem own_step {x : Member} (f : Fit x) (c a) (w : Wallet p) (R me b) : let O := Drawn.oracles κ K ids g v c a w R
    let y := x.step O H E Ends (some me) b; let y' := (ers x).step O H E Ends (some me) b
    y'.2 = ers y.2 ∧ Last y.2 y.1 y'.1 ∧ After (base κ g) (drawnS κ K g ids v c a w R) x b y.2 :=
  step_rel (O := base κ g) (S := drawnS κ K g ids v c a w R) (S' := drawnS κ K g ids v c a w R) (id := me) (id' := me) f
    ⟨digest_len κ g, fun _ _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩ b (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
theorem Fit.take {y : Member} (f : Fit y) (held) : Fit (y.takeShare held).2 := ⟨fun h => ⟨{ (f.dealt h).1 with }, (f.dealt h).2⟩⟩
theorem Fit.approve {y : Member} (f : Fit y) (O c m) : Fit (y.approve O c m) := ⟨fun h => ⟨{ (f.dealt h).1 with }, (f.dealt h).2⟩⟩
theorem join_fine {O me j a c job held v y w} (F : Formed p c) (h : join O me (taskOf wide s a c job) (Many.place κ ids j c) [] held v = some y) :
    Fine (⟨j, a, c, job, y.1, w⟩ : Pr p) ∧ Waits y.1 ∧ y.1.calls = 0 := by
  obtain ⟨b1, b2, b3, -, b4, -, b5, -, b6⟩ := join_some h
  rw [taskOf, task_who] at b1 b2 b3
  exact ⟨⟨⟨fun h => absurd b6 (h _)⟩, b1, b2, b4 ▸ all_le b2 b3,
    by simp only [Committee.all, upTo, List.mem_range'_1] at b3; dsimp only; omega, F.2.2.2.2.2.2.2.1⟩, ⟨_, b6⟩, b5⟩
/-- The effect of a move on the list of processes. -/
theorem apply_effect (x d) (fit : ∀ y ∈ s.procs, Fine y) : let s' := (apply κ K g H E Ends dec wide ids v x s d).2
    (s'.procs = s.procs ∧ ∀ n b y, x = .deliver n b → s.procs[n]? = some y → Shut s b) ∨
    (∃ j c job y, x = .join j c job ∧ s'.procs = s.procs ++ [y] ∧ Fine y ∧ Waits y.member.1 ∧ y.member.1.calls = 0) ∨
    (∃ n c m y z, x = .approve n c m ∧ s.procs[n]? = some y ∧ s'.procs = s.procs.set n z ∧ Goes y z ∧ z.member.1.calls = y.member.1.calls ∧
      z.member.1.phase = y.member.1.phase) ∨
    ∃ n b y z, x = .deliver n b ∧ ¬ Shut s b ∧ s.procs[n]? = some y ∧ s'.procs = s.procs.set n z ∧
      (Goes y z ∧ z.member.1.calls = (y.member.1.calls + 1) % 2 ^ 64) ∧ (Waits y.member.1 → match opens (base κ g) y.member.1 b with
        | some B => ¬ Waits z.member.1 ∧ z.member.1.batch = B ∧ z.member.2.seed = d .session ∧
          (∀ l, z.member.2.keys l = d (.key l) ∧ z.member.2.coins l = d (.coin l))
        | none => Waits z.member.1) ∧ (¬ Waits y.member.1 → opens (base κ g) y.member.1 b = none) := by
  by_cases hx : Still x
  · exact .inl ⟨still_procs hx d, by rintro _ _ _ rfl; exact hx.elim⟩
  cases x <;> first | exact (hx trivial).elim | skip
  case join j c job =>
    simp only [apply]
    cases s.slot j _ with
    | none => exact .inl ⟨rfl, by simp⟩
    | some a =>
      dsimp only [Option.elim]; split
      swap; exact .inl ⟨rfl, by simp⟩
      rename_i hi
      cases hy : join _ _ _ _ _ _ _ with
      | none => exact .inl ⟨rfl, by simp⟩
      | some y => exact .inr (.inl ⟨j, c, job, _, rfl, rfl, join_fine hi.2.1 hy⟩)
  case approve n ctx m =>
    simp only [apply]; split; exact .inl ⟨rfl, by simp⟩
    cases hy : s.procs[n]? with
    | none => exact .inl ⟨rfl, by simp⟩
    | some y =>
      dsimp only [Option.elim]; split
      swap; exact .inl ⟨rfl, by simp⟩
      cases s.stored _ _ _ with
      | none => exact .inl ⟨rfl, by simp⟩
      | some h =>
        have f := fit _ (List.mem_of_getElem? hy)
        exact .inr (.inr (.inl ⟨n, ctx, m, _, _, rfl, hy, rfl, ⟨rfl, rfl, rfl, { f with fit := f.fit.approve .. }, id,
          fun h => ⟨h, rfl, rfl⟩⟩, rfl, rfl⟩))
  case deliver n b =>
    simp only [apply]; split <;> rename_i hb
    · exact .inl ⟨rfl, fun _ _ _ e _ => by cases e; exact hb⟩
    cases hy : s.procs[n]? with
    | none => exact .inl ⟨rfl, fun _ _ _ e h => by cases e; simp [hy] at h⟩
    | some y =>
      dsimp only [Option.elim]
      generalize hw : (if Waits y.member.1 then { y.member.2 with keys := fun l => d (.key l), coins := fun l => d (.coin l), seed := d .session }
        else y.member.2) = w
      have f := fit _ (List.mem_of_getElem? hy)
      obtain ⟨-, -, f1, -, f2, -, fm, -, f3, f4⟩ := own_step (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (ids := ids) (v := v) f.fit y.record y.slot w
        (fun y => d (.sign y)) (mine κ ids y.party) b
      generalize y.member.1.step _ H E Ends _ b = A at *
      have on (h : ¬ Waits y.member.1) : opens (base κ g) y.member.1 b = none := by unfold opens; split; exact absurd ⟨_, ‹_›⟩ h; rfl
      refine .inr (.inr (.inr ⟨n, b, y, _, rfl, hb, hy, rfl, ?_, fun ⟨bs, hp⟩ => ?_, on⟩))
      · refine ⟨⟨rfl, rfl, fm, { f with fit := f1.take none, me := fm.le.trans f.me }, f3, fun h => ?_⟩, f2⟩
        rw [if_neg h] at hw; revert f4; split
        · exact absurd ⟨_, ‹_›⟩ h
        · exact absurd ⟨_, ‹_›⟩ h
        · exact fun f4 => ⟨not_waits.2 f4.1, f4.2.1, hw.symm⟩
      · rw [if_pos ⟨bs, hp⟩] at hw; subst hw; rw [hp] at f4; revert f4
        cases opens (base κ g) y.member.1 b with
        | none => exact fun f4 => ⟨bs, f4.1⟩
        | some B => exact fun f4 => ⟨not_waits.2 f4.1, f4.2.1, rfl, fun _ => ⟨rfl, rfl⟩⟩
/-- The count of calls of the process that this move feeds does not wrap. -/
def Room (x : Move p) (s : Drawn.State p) : Prop := ∀ n b y, x = .deliver n b → s.procs[n]? = some y → y.member.1.calls + 1 < 2 ^ 64
end Gyre.Party.Many.Seeds
