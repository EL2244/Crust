import Gyre.Party.Proof.SeedExact
import Gyre.Party.Proof.AlgebraLists
/-! # What a move on given draws does to the processes -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Finset Member
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
variable {p : Setup} {κ : Fixed} {g : Table} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {wide : Bool} {ids : Fin p.N → Seed}
  {s : Drawn.State p} {f f' : ℕ → Seed32}

theorem reseed_get (n : ℕ) : (reseed f s).procs[n]? = (s.procs[n]?).map fun x => { x with wallet.seed := f n } := by simp [reseed]
theorem reseed_reseed : reseed f (reseed f' s) = reseed f s := by simp [reseed, List.mapIdx_mapIdx, Function.comp_def]
theorem reseed_set {a b : Drawn.State p} (h : reseed 0 a = reseed 0 b) (n) {x y : Drawn.Proc p} (e : ({ x with wallet.seed := 0 } : Drawn.Proc p) = { y with wallet.seed := 0 }) :
    (a.procs.set n x).mapIdx (fun n x => ({ x with wallet.seed := (0 : ℕ → Seed32) n } : Drawn.Proc p)) =
      (b.procs.set n y).mapIdx fun n x => { x with wallet.seed := (0 : ℕ → Seed32) n } := by
  have : _ = _ := congrArg Drawn.State.procs h
  simp only [reseed] at this; simp only [List.mapIdx_set, this]; exact congrArg _ e
theorem apply_reseed (x d) : reseed 0 (apply κ g H E Ends wide ids x (reseed f s) d).2 = reseed 0 (apply κ g H E Ends wide ids x s d).2 ∧
    ((∀ n y, s.procs[n]? = some y → ¬ Waits y.member → f n = y.wallet.seed) →
      (apply κ g H E Ends wide ids x (reseed f s) d).1 = (apply κ g H E Ends wide ids x s d).1) := by
  have rr : reseed 0 (reseed f s) = reseed 0 s := reseed_reseed
  have pr := congrArg Drawn.State.procs rr
  have ln : (reseed f s).procs.length = s.procs.length := by simp [reseed]
  cases x with
  | hash => exact ⟨rr, fun _ => rfl⟩
  | link => simp only [apply]; rw [show (reseed f s).linked = s.linked from rfl]; split <;> exact ⟨by simp [reseed, List.mapIdx_mapIdx, Function.comp_def], fun _ => rfl⟩
  | record c =>
    simp only [apply]; rw [show Records κ ids (reseed f s) c = Records κ ids s c from rfl]
    split <;> exact ⟨by simp [reseed, List.mapIdx_mapIdx, Function.comp_def], fun _ => rfl⟩
  | join i job =>
    simp only [apply, ln]; rw [show (reseed f s).record = s.record from rfl, show heldBy (reseed f s) i job = heldBy s i job by cases job <;> rfl,
      show (reseed f s).vault = s.vault from rfl]
    cases s.record with
    | none => exact ⟨rr, fun _ => rfl⟩
    | some c =>
      dsimp only [Option.elim]; split
      · cases join _ _ _ _ _ _ _ <;> exact ⟨by simp [reseed, List.mapIdx_mapIdx, Function.comp_def, List.mapIdx_append], fun _ => rfl⟩
      · exact ⟨rr, fun _ => rfl⟩
  | deliver n b =>
    simp only [apply, reseed_get]; split; exact ⟨rr, fun _ => rfl⟩
    cases hy : s.procs[n]? with
    | none => exact ⟨rr, fun _ => rfl⟩
    | some y =>
      dsimp only [Option.elim, Option.map]; split <;> rename_i c
      · exact ⟨congrArg (fun l => ({ linked := _, record := _, procs := l, disk := _, approved := _, vault := _ } : Drawn.State p)) (reseed_set rr n rfl), fun _ => rfl⟩
      · exact ⟨congrArg (fun l => ({ linked := _, record := _, procs := l, disk := _, approved := _, vault := _ } : Drawn.State p)) (reseed_set rr n rfl),
          fun h => by rw [h n y hy c]; rfl⟩
  | approve n ctx m =>
    simp only [apply, reseed_get]; split; exact ⟨rr, fun _ => rfl⟩
    cases s.procs[n]? with
    | none => exact ⟨rr, fun _ => rfl⟩
    | some y =>
      obtain ⟨i, job, x, w⟩ := y
      cases job with
      | keygen => exact ⟨rr, fun _ => rfl⟩
      | sign name =>
        dsimp only [Option.map]; rw [show (reseed f s).stored i name = s.stored i name from rfl]
        cases s.stored i name with
        | none => exact ⟨rr, fun _ => rfl⟩
        | some h => exact ⟨congrArg (fun l => ({ linked := _, record := _, procs := l, disk := _, approved := _, vault := _ } : Drawn.State p))
            (reseed_set rr n rfl), fun _ => rfl⟩
  | endorse i name m =>
    simp only [apply]; rw [show (reseed f s).stored i name = s.stored i name from rfl]; split; exact ⟨rr, fun _ => rfl⟩
    cases s.stored i name <;> exact ⟨by simp [reseed, List.mapIdx_mapIdx, Function.comp_def], fun _ => rfl⟩
/-- How a process goes on: its party stays, and after dealing so do its batch and its wallet. -/
structure Goes (y z : Drawn.Proc p) : Prop where
  (party : z.party = y.party) (fit : Fit z.member) (calls : y.member.calls ≤ z.member.calls) (shown : Shown y.member → Shown z.member)
  (dealt : ¬ Waits y.member → ¬ Waits z.member ∧ z.member.batch = y.member.batch ∧ z.wallet = y.wallet)
theorem not_waits {x : Member} : ¬ Waits x ↔ ∀ b, x.phase ≠ .hello b := not_exists
/-- The effect of a move on the list of processes. -/
theorem apply_effect (x d) (fit : ∀ y ∈ s.procs, Fit y.member) : let s' := (apply κ g H E Ends wide ids x s d).2
    (s.record ≠ none → s'.record ≠ none) ∧ (∀ z ∈ s'.disk, z ∈ s.disk ∨ ∃ y ∈ s.procs, z.1 = y.party) ∧
    ((s'.procs = s.procs ∧ ∀ n b y, x = .deliver n b → s.procs[n]? = some y → 2 ^ 62 ≤ b.length) ∨
    (∃ i job y, x = .join i job ∧ s.record ≠ none ∧ Honest p i ∧ s.procs.length < p.procs ∧ s'.procs = s.procs ++ [y] ∧ y.party = i ∧ Fit y.member ∧ Waits y.member ∧ y.member.calls = 0) ∨
    (∃ n c m y z, x = .approve n c m ∧ s.procs[n]? = some y ∧ s'.procs = s.procs.set n z ∧ Goes y z ∧ z.member.calls = y.member.calls ∧
      z.member.phase = y.member.phase) ∨
    ∃ n b y z, x = .deliver n b ∧ ¬ 2 ^ 62 ≤ b.length ∧ s.procs[n]? = some y ∧ s'.procs = s.procs.set n z ∧
      (y.member.calls + 1 < 2 ^ 64 → Goes y z ∧ z.member.calls = y.member.calls + 1) ∧ (Waits y.member → match opens (base κ g) y.member b with
        | some B => ¬ Waits z.member ∧ z.member.batch = B ∧ z.wallet.seed = d .session ∧ (∀ l, z.wallet.keys l = d (.key l) ∧ z.wallet.coins l = d (.coin l))
        | none => Waits z.member) ∧ (¬ Waits y.member → opens (base κ g) y.member b = none)) := by
  have same : (s.record ≠ none → s.record ≠ none) ∧ (∀ z ∈ s.disk, z ∈ s.disk ∨ ∃ y ∈ s.procs, z.1 = y.party) := ⟨id, fun _ => .inl⟩
  cases x with
  | hash => exact ⟨id, same.2, .inl ⟨rfl, by simp⟩⟩
  | link => simp only [apply]; split <;> exact ⟨id, same.2, .inl ⟨rfl, by simp⟩⟩
  | record => simp only [apply]; split; exact ⟨by simp, same.2, .inl ⟨rfl, by simp⟩⟩; exact ⟨id, same.2, .inl ⟨rfl, by simp⟩⟩
  | endorse i name => simp only [apply]; split; exact ⟨id, same.2, .inl ⟨rfl, by simp⟩⟩; cases s.stored i name <;> exact ⟨id, same.2, .inl ⟨rfl, by simp⟩⟩
  | join i job =>
    simp only [apply]
    cases hc : s.record with
    | none => exact ⟨by simp, same.2, .inl ⟨rfl, by simp⟩⟩
    | some c =>
      dsimp only [Option.elim]; split <;> rename_i h
      swap; exact ⟨by simp [hc], same.2, .inl ⟨rfl, by simp⟩⟩
      cases hy : join _ _ _ _ _ _ _ with
      | none => exact ⟨by simp [hc], same.2, .inl ⟨rfl, by simp⟩⟩
      | some y =>
        unfold join at hy; dsimp only at hy; obtain ⟨-, hy⟩ := Option.ite_none_right_eq_some.1 hy; cases hy
        exact ⟨by simp, same.2, .inr (.inl ⟨i, job, _, rfl, by simp, h.1, h.2, rfl, rfl,
          ⟨by cases job <;> simp [Job.task], fun h => absurd rfl (h _)⟩, ⟨_, rfl⟩, rfl⟩)⟩
  | approve n ctx m =>
    simp only [apply]; split; exact ⟨id, same.2, .inl ⟨rfl, by simp⟩⟩
    split
    swap; exact ⟨id, same.2, .inl ⟨rfl, by simp⟩⟩
    rename_i i name B w x wal hy
    cases s.stored i name with
    | none => exact ⟨id, same.2, .inl ⟨rfl, by simp⟩⟩
    | some h =>
      have f := fit _ (List.mem_of_getElem? hy)
      exact ⟨id, same.2, .inr (.inr (.inl ⟨n, ctx, m, _, _, rfl, hy, rfl, ⟨rfl, ⟨f.kind, fun h => ⟨{ (f.dealt h).1 with }, (f.dealt h).2⟩⟩, le_rfl, id,
        fun h => ⟨h, rfl, rfl⟩⟩, rfl, rfl⟩))⟩
  | deliver n b =>
    simp only [apply]; split <;> rename_i hb
    · exact ⟨id, same.2, .inl ⟨rfl, fun _ _ _ e _ => by cases e; exact hb⟩⟩
    cases hy : s.procs[n]? with
    | none => exact ⟨id, same.2, .inl ⟨rfl, fun _ _ _ e h => by cases e; simp [hy] at h⟩⟩
    | some y =>
      dsimp only [Option.elim]
      generalize hw : (if Waits y.member then { y.wallet with keys := fun l => d (.key l), coins := fun l => d (.coin l), seed := d .session } else y.wallet) = w
      have f := fit _ (List.mem_of_getElem? hy)
      obtain ⟨-, -, f1, -, f2, -, -, -, f3, f4⟩ := step_rel (O := base κ g) (S := drawnS κ g y.member.task.who s.vault y.party w fun y => d (.sign y))
        (S' := drawnS κ g y.member.task.who s.vault y.party w fun y => d (.sign y)) (H := H) (E := E) (Ends := Ends) (id := mine κ ids y.party)
        (id' := mine κ ids y.party) f ⟨f.kind, digest_len κ g, fun _ _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩ b (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
      rw [drawn_put]
      generalize y.member.step _ H E Ends _ b = A at *
      have on (h : ¬ Waits y.member) : opens (base κ g) y.member b = none := by unfold opens; split; exact absurd ⟨_, ‹_›⟩ h; rfl
      refine ⟨id, fun z hz => (List.mem_append.1 hz).imp id fun h => ?_, .inr (.inr (.inr ⟨n, b, y, _, rfl, hb, hy, rfl, fun c => ?_, fun ⟨bs, hp⟩ => ?_, on⟩))⟩
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact ⟨y, List.mem_of_getElem? hy, rfl⟩
      · rw [Nat.mod_eq_of_lt c] at f2
        refine ⟨⟨rfl, ⟨f1.kind, fun h => ⟨{ (f1.dealt h).1 with }, (f1.dealt h).2⟩⟩, f2.ge.trans' (Nat.le_succ _), f3, fun h => ?_⟩, f2⟩
        rw [if_neg h] at hw; revert f4; split
        · exact absurd ⟨_, ‹_›⟩ h
        · exact absurd ⟨_, ‹_›⟩ h
        · exact fun f4 => ⟨not_waits.2 f4.1, f4.2.1, hw.symm⟩
      · rw [if_pos ⟨bs, hp⟩] at hw; subst hw; rw [hp] at f4; revert f4
        cases opens (base κ g) y.member b with
        | none => exact fun f4 => ⟨bs, f4.1⟩
        | some B => exact fun f4 => ⟨not_waits.2 f4.1, f4.2.1, rfl, fun _ => ⟨rfl, rfl⟩⟩
end Gyre.Party.Seeds
