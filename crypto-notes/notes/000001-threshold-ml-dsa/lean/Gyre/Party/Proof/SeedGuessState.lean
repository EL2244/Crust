import Gyre.Party.Proof.SeedGuessBase
/-! # Guess: how a move changes the right side, and where its reply reads a secret -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
variable {p : Setup} {κ : Fixed} {g : Table} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {wide : Bool} {ids : Fin p.N → Seed}

def Kept (x : Proc p) : Prop := Fit x.member ∧ ers x.member = x.member ∧ x.party ≤ 128
def Later (x y : Proc p) : Prop := y.party = x.party ∧ (¬ Waits x.member → ¬ Waits y.member ∧ y.member.batch = x.member.batch) ∧
  (Shown x.member → Shown y.member)
def secretsOf (O : Oracles) : Keyed :=
  ⟨O.linkKemSeed, O.linkCoins, O.batchSeed, O.nonce, O.spareSeed, O.hedgeSeed, O.signCoins, O.sessionSeed, O.dealtKey, O.spareCoins, O.hedge⟩
theorem waits_not {x : Member} : ¬ Waits x ↔ ∀ b, x.phase ≠ .hello b := not_exists
theorem Shown.dealt {x : Member} (h : Shown x) : ¬ Waits x := fun ⟨_, e⟩ => by obtain ⟨_, e', -⟩ := h; rw [e] at e'; cases e'
theorem drawn_step {x : Member} (f : Fit x) (e : ers x = x) (c v i) (w : Wallet p) (R me b) :
    let y := x.step (Drawn.oracles κ g c v i w R) H E Ends (some me) b
    ers y.2 = y.2 ∧ Fit y.2 ∧ (y.1 = pure (6 :: zeros 32) → Shown y.2) ∧ (Shown x → Shown y.2) ∧ (¬ Waits x → ¬ Waits y.2 ∧ y.2.batch = x.batch) := by
  have := step_rel (O := Party.oracles κ g) (S := secretsOf (Drawn.oracles κ g c v i w R)) (S' := secretsOf (Drawn.oracles κ g c v i w R))
    (H := H) (E := E) (Ends := Ends) (id := me) (id' := me) f
    ⟨f.kind, fun _ _ => List.length_ofFn, fun _ _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩ b (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
  rw [e] at this
  obtain ⟨a1, a2, a3, -, -, -, -, -, a4, a5⟩ := this
  refine ⟨a1.symm, a3, a2.2, a4, fun h => ?_⟩
  split at a5
  · exact absurd ⟨_, ‹_›⟩ h
  · exact absurd ⟨_, ‹_›⟩ h
  · exact ⟨waits_not.2 a5.1, a5.2.1⟩
theorem kept_take {y : Member} (f : Fit y) (e : ers y = y) (held) : Fit (y.takeShare held).2 ∧ ers (y.takeShare held).2 = (y.takeShare held).2 :=
  ⟨⟨f.kind, fun h => let ⟨a, b⟩ := f.dealt h; ⟨{ a with }, b⟩⟩, congrArg (fun z : Member => { z with stored := none }) e⟩
theorem join_kept {c v i R me task j held y} {w : Wallet p} (h : join (Drawn.oracles κ g c v i w R) me task j [] held [] = some y) :
    y.1.task = task ∧ ers y.1 = y.1 ∧ y.1.phase = .hello [] := by
  unfold join at h; obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  obtain rfl := Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
/-- A move leaves the processes, adds a waiting one, or changes one. -/
theorem apply_procs (hN : p.N ≤ 128) (x : Move) {s : Drawn.State p} (K : ∀ (n : ℕ) y, s.procs[n]? = some y → Kept y) (e : Draw p) :
    let s' := (apply κ g H E Ends wide ids x s e).2
    s'.procs = s.procs ∨ (∃ y, s'.procs = s.procs ++ [y] ∧ Kept y ∧ Waits y.member) ∨
      ∃ n y y', s.procs[n]? = some y ∧ s'.procs = s.procs.set n y' ∧ Kept y' ∧ Later y y' ∧
        (Waits y.member → Waits y'.member ∨ ∃ b, x = .deliver n b) := by
  cases x with
  | hash => exact .inl rfl
  | link => simp only [apply]; split <;> exact .inl rfl
  | record => simp only [apply]; split <;> exact .inl rfl
  | endorse i name m => simp only [apply]; split; exact .inl rfl; cases s.stored i name <;> exact .inl rfl
  | join i job =>
    simp only [apply]
    cases s.record with
    | none => exact .inl rfl
    | some c =>
      dsimp only [Option.elim]; split
      swap; exact .inl rfl
      rename_i h; split
      · rename_i y e'
        obtain ⟨a1, a2, a3⟩ := join_kept e'
        refine .inr (.inl ⟨_, rfl, ⟨⟨by rw [a1]; cases job <;> simp [Job.task], fun h => absurd a3 (h _)⟩, a2, ?_⟩, _, a3⟩)
        obtain ⟨⟨j, -, rfl⟩, -⟩ := h; have := j.2; dsimp only; omega
      · exact .inl rfl
  | deliver n b =>
    simp only [apply]; split; exact .inl rfl
    cases h : s.procs[n]? with
    | none => exact .inl rfl
    | some y =>
      obtain ⟨k1, k2, k3⟩ := K n y h
      obtain ⟨a1, a2, -, a4, a5⟩ := drawn_step (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) k1 k2 y.member.task.who s.vault y.party
        (if Waits y.member then { y.wallet with keys := fun l => e (.key l), coins := fun l => e (.coin l), seed := e .session } else y.wallet)
        (fun y => e (.sign y)) (mine κ ids y.party) b
      exact .inr (.inr ⟨n, y, _, h, rfl, ⟨(kept_take a2 a1 none).1, (kept_take a2 a1 none).2, k3⟩, ⟨rfl, a5, a4⟩, fun _ => .inr ⟨b, rfl⟩⟩)
  | approve n ctx m =>
    simp only [apply]; split; exact .inl rfl
    split
    · rename_i i name B w y wal h
      cases s.stored i name with
      | none => exact .inl rfl
      | some _ =>
        obtain ⟨k1, k2, k3⟩ := K n _ h
        exact .inr (.inr ⟨n, _, _, h, rfl, ⟨⟨k1.kind, fun h => let ⟨a, b⟩ := k1.dealt h; ⟨{ a with }, b⟩⟩,
          congrArg (fun z : Member => z.approve _ ctx m) k2, k3⟩, ⟨rfl, fun h => ⟨h, rfl⟩, id⟩, .inl⟩)
    · exact .inl rfl
def mend (e c : Draw p) : Draw p := fun | .batch u => c (.batch u) | .hedgeSeed u => c (.hedgeSeed u) | .hedge u => c (.hedge u) | .session => c .session | j => e j
def Slot.hid {n : ℕ} : Slot n → Prop | .batch _ | .hedgeSeed _ | .hedge _ | .session => True | _ => False
theorem mend_eq {e e' : Draw p} (h : ∀ j, ¬ j.hid → e' j = e j) : e' = mend e e' := by
  funext j; cases j <;> first | rfl | exact h _ id
def wal (w : Wallet p) (u : Prop) (ks cs : Fin p.N → Seed32) : Wallet p := if u then ⟨w.spare, w.nonce, ks, cs, 0⟩ else { w with seed := 0 }
theorem wal_seed (w : Wallet p) (σ u ks cs) : wal { w with seed := σ } u ks cs = wal w u ks cs := rfl
theorem oracles_seed (c v i) (w : Wallet p) (σ R) : Drawn.oracles κ g c v i { w with seed := σ } R = Drawn.oracles κ g c v i w R := rfl
theorem apply_deliver {n b} {s : Drawn.State p} {y} (hb : ¬ 2 ^ 62 ≤ b.length) (hy : s.procs[n]? = some y) (e : Draw p) :
    apply κ g H E Ends wide ids (.deliver n b) s e =
      let w := wal y.wallet (Waits y.member) (fun l => e (.key l)) fun l => e (.coin l)
      let σ := if Waits y.member then e .session else y.wallet.seed
      let Y := y.member.step (Drawn.oracles κ g y.member.task.who s.vault y.party w fun y => e (.sign y)) H E Ends (some (mine κ ids y.party)) b
      let z := Y.2.takeShare ((s.disk.find? (·.1 = y.party)).map (·.2))
      (z.1.elim (patch (List.ofFn σ) Y.1) (pure ·.2),
        { s with procs := s.procs.set n ⟨y.party, y.job, z.2, { w with seed := σ }⟩, disk := s.disk ++ z.1.toList.map (y.party, ·.1) }) := by
  have : (if Waits y.member then { y.wallet with keys := fun l => e (.key l), coins := fun l => e (.coin l), seed := e .session } else y.wallet) =
      { wal y.wallet (Waits y.member) (fun l => e (.key l)) fun l => e (.coin l) with seed := if Waits y.member then e .session else y.wallet.seed } := by
    unfold wal; split <;> rfl
  simp only [apply, if_neg hb, hy, Option.elim, this, oracles_seed]
theorem state_eq (x : Move) (s : Drawn.State p) (e c : Draw p) :
    reseed 0 (apply κ g H E Ends wide ids x s (mend e c)).2 = reseed 0 (apply κ g H E Ends wide ids x s e).2 := by
  cases x
  case deliver n b =>
    by_cases hb : 2 ^ 62 ≤ b.length
    · simp only [apply, if_pos hb]
    cases hy : s.procs[n]? with
    | none => simp only [apply, if_neg hb, hy, Option.elim]
    | some y => simp only [apply_deliver hb hy, mend, reseed, List.mapIdx_set]
  all_goals simp only [apply, mend]
theorem reseed_at (f) (s : Drawn.State p) (n : ℕ) : (reseed f s).procs[n]? = (s.procs[n]?).map fun x => { x with wallet.seed := f n } := by
  simp [reseed, List.getElem?_mapIdx]
theorem reply_eq (x : Move) {s : Drawn.State p} (K : ∀ (n : ℕ) y, s.procs[n]? = some y → Kept y) (e c c' : Draw p) (f f' : ℕ → Seed32)
    (h : ∀ n b y, x = .deliver n b → s.procs[n]? = some y → (∃ y' ∈ (apply κ g H E Ends wide ids x s e).2.procs[n]?, Shown y'.member) →
      if Waits y.member then c .session = c' .session else f n = f' n) :
    (apply κ g H E Ends wide ids x (reseed f s) (mend e c)).1 = (apply κ g H E Ends wide ids x (reseed f' s) (mend e c')).1 := by
  cases x with
  | hash => rfl
  | link i pu =>
    simp only [apply, mend, show ∀ f, (reseed f s).linked = s.linked from fun _ => rfl]
    by_cases q : Honest p i ∧ i ∉ s.linked ∧ pu.length < 2 ^ 62 <;> simp only [q, if_true, if_false, and_self, not_false_eq_true] <;> rfl
  | record c => simp only [apply, mend]; show (if Records κ ids s c then _ else _ : _ × _).1 = (if Records κ ids s c then _ else _ : _ × _).1; split <;> rfl
  | endorse i name m =>
    simp only [apply, mend]; split; rfl
    show ((s.stored i name).elim _ _ : _ × _).1 = ((s.stored i name).elim _ _ : _ × _).1; cases s.stored i name <;> rfl
  | join i job =>
    simp only [apply, show ∀ f, (reseed f s).record = s.record from fun _ => rfl, show ∀ f, (reseed f s).vault = s.vault from fun _ => rfl,
      show ∀ f, heldBy (reseed f s) i job = heldBy s i job from fun _ => by cases job <;> rfl,
      show ∀ f, (reseed f s).procs.length = s.procs.length from fun _ => by simp [reseed]]
    cases s.record with
    | none => rfl
    | some c =>
      simp only [mend, Option.elim_some]; split
      · generalize join _ _ _ _ _ _ _ = o; cases o <;> rfl
      · rfl
  | approve n ctx m =>
    simp only [apply, reseed_at]; split; rfl
    cases s.procs[n]? with
    | none => rfl
    | some y =>
      obtain ⟨i, job, y, w⟩ := y
      cases job with
      | keygen => rfl
      | sign name => show ((s.stored i name).elim _ _ : _ × _).1 = ((s.stored i name).elim _ _ : _ × _).1; cases s.stored i name <;> rfl
  | deliver n b =>
    by_cases hb : 2 ^ 62 ≤ b.length
    · simp only [apply, if_pos hb]
    cases hy : s.procs[n]? with
    | none => simp only [apply, if_neg hb, reseed_at, hy, Option.elim, Option.map_none]
    | some y =>
      obtain ⟨k1, k2, k3⟩ := K n y hy
      have lt := (List.getElem?_eq_some_iff.1 hy).1
      have h := h n b y rfl hy
      have r (f : ℕ → Seed32) : (reseed f s).procs[n]? = some { y with wallet.seed := f n } := by rw [reseed_at, hy]; rfl
      have d := (drawn_step (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) k1 k2 y.member.task.who s.vault y.party
        (wal y.wallet (Waits y.member) (fun l => e (.key l)) fun l => e (.coin l)) (fun y => e (.sign y)) (mine κ ids y.party) b).2.2.1
      simp only [apply_deliver hb hy, List.getElem?_set_self lt, Option.mem_def, Option.some.injEq, exists_eq_left'] at h
      simp only [apply_deliver hb (r _), mend, wal_seed, show ∀ f, (reseed f s).vault = s.vault from fun _ => rfl,
        show ∀ f, (reseed f s).disk = s.disk from fun _ => rfl]
      generalize Member.step _ _ _ _ _ _ _ = Y at h d ⊢
      refine congrArg (Option.elim _ · _) ?_
      unfold patch; split
      · have := h (d ‹_›); split <;> rename_i w <;> simp only [w, if_true, if_false] at this <;> rw [this]
      · rfl
end Gyre.Party.Seeds
