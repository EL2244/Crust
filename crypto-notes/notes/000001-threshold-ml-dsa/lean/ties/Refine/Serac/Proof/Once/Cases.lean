import Refine.Serac.Statement.Party
noncomputable section
namespace Refine.Serac.Signing
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open serac.party (Party Approval)
open Refine.NunatakCores (Ident out need)
open seed_engine (Abort)
open Common (Bytes)

variable {P : Party} {A : Approval} {secrets : ℕ → Bytes → ℕ → Secrets} {σ σ' : State} {i : ℕ} {a : Opened Flying} {x : Flying} {b : Bytes}
theorem need_ok {p : Prop} {e : Abort} {u : Unit} (h : need p e = .ok u) : p := by
  by_contra c
  simp [need, c] at h
theorem bind_ok {α β : Type} {x : Except Abort α} {f : α → Except Abort β} {y : β} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem orElse_ok {α : Type} {e : Abort} {o : Option α} {y : α} (h : orElse e o = .ok y) : o = some y := by
  cases o <;> cases h
  rfl
theorem takeKit_ok {x' : Flying} (e : takeKit P σ i a x b = .ok (x', σ')) : ∃ k κ, σ.mem.kits[k]? = some κ ∧ κ.2.signers.val = a.signers ∧
    σ' = { σ with mem.kits := out σ.mem.kits k } ∧ x'.message = x.message ∧ x'.sent = x.sent ∧ x'.waits = x.waits ∧ x'.kit = some κ := by
  unfold takeKit at e
  obtain ⟨-, -, e⟩ := bind_ok e
  obtain ⟨k, -, e⟩ := bind_ok e
  obtain ⟨κ, e1, e⟩ := bind_ok e
  split at e
  · obtain ⟨_, e2, e⟩ := bind_ok e
    cases e
    exact ⟨k, κ, orElse_ok e1, (need_ok e2).1, rfl, rfl, rfl, rfl, rfl⟩
  · cases e
theorem stage_some {r} (e : stage P σ i a x = some (r, σ')) :
    (σ' = σ ∧ (∀ y, r ≠ .ok y) ∨ ∃ h m, σ.mem.spend i x.sent = some (h, m) ∧ σ' = { σ with mem := m }) ∧
    ∀ y, r = .ok y → y.2.message = x.message ∧ y.2.sent = x.sent ∧ y.2.waits = x.waits ∧ y.2.kit = x.kit := by
  unfold stage at e
  dsimp only at e
  split at e
  · rename_i c
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    have : ∃ s y, r = .ok (s, y) ∧ σ' = { σ with mem := ‹Memory Flying› } ∧
        y.message = x.message ∧ y.sent = x.sent ∧ y.waits = x.waits ∧ y.kit = x.kit := by
      split at e <;> obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e <;> split at e <;> obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e <;>
        cases e <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s, y, rfl, rfl, d⟩ := this
    exact ⟨.inr ⟨_, _, c, rfl⟩, fun _ u => by cases u; exact d⟩
  · cases e
    exact ⟨.inr ⟨_, _, ‹_›, rfl⟩, nofun⟩
  · cases e
    exact ⟨.inl ⟨rfl, nofun⟩, nofun⟩
theorem release_some {r} (e : release P secrets σ i a x = some (r, σ')) :
    σ' = σ ∧ (∀ y, r = .ok y → x.sent ≠ stages P.share.group.profile + 1) ∨ x.sent = stages P.share.group.profile + 1 ∧
      ∃ h m, σ.mem.spend i 0 = some (h, m) ∧ σ' = { σ with mem := m, releases := σ.releases + 1 } := by
  unfold release at e
  split at e
  · cases e
    exact .inl ⟨rfl, nofun⟩
  split at e
  · split at e
    · cases e
      exact .inl ⟨rfl, nofun⟩
    · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact .inr ⟨‹_›, _, _, ‹_›, rfl⟩
  · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact .inl ⟨rfl, fun _ _ => ‹_›⟩

/-- Next takes the kit or not, spends an item or not, and closes the attempt or lets it fly on. -/
def Advanced (P : Party) (σ : State) (i : ℕ) (a : Opened Flying) (x : Flying) (good : Prop) (σ' : State) : Prop :=
  let n := x.sent + 1
  let last := stages P.share.group.profile
  ∃ (σ1 σ2 : State) (κ : Option (Ident × items.Kit)),
    (σ1 = σ ∧ (good → n ≠ last) ∧ κ = x.kit ∨
      n = last ∧ ∃ k, ∃ y ∈ κ, σ.mem.kits[k]? = some y ∧ y.2.signers.val = a.signers ∧ σ1 = { σ with mem.kits := out σ.mem.kits k }) ∧
    (σ2 = σ1 ∧ (good → last + 1 < n) ∨ n ≤ last + 1 ∧ ∃ h m, σ1.mem.spend i (n % (last + 1)) = some (h, m) ∧
      σ2 = { σ1 with mem := m, releases := σ1.releases + if n = last + 1 then 1 else 0 }) ∧
    (σ' = close σ2 i ∨ n ≠ lastStep P.share.group.profile ∧
      ∃ x', σ' = fly σ2 i x' ∧ x'.message = x.message ∧ x'.sent = n ∧ x'.waits = true ∧ x'.kit = κ)
theorem advance_some {r} (e : advance P secrets σ i a x b = some (r, σ')) : Advanced P σ i a x (∃ y, r = .ok y) σ' := by
  unfold advance at e
  dsimp only at e
  split at e
  · rename_i c
    obtain ⟨⟨s, σ2⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
    refine ⟨σ, σ2, x.kit, .inl ⟨rfl, fun _ => c.ne', rfl⟩, ?_, ?_⟩
    · rcases release_some e1 with ⟨d, u⟩ | ⟨d, h, m, u, v⟩
      · refine .inl ⟨d, fun ⟨y, g⟩ => ?_⟩
        cases s with
        | error _ => cases e; cases g
        | ok z => have := u z rfl; dsimp only at this; omega
      · dsimp only at d
        exact .inr ⟨d.le, h, m, by rwa [d, Nat.mod_self], by rw [v, if_pos d]⟩
    · cases s with
      | error _ => cases e; exact .inl rfl
      | ok z =>
        cases e
        split
        exacts [.inl rfl, .inr ⟨‹_›, _, rfl, rfl, rfl, rfl, rfl⟩]
  rename_i c
  have early : x.sent + 1 ≠ lastStep P.share.group.profile := by unfold lastStep; split <;> omega
  split at e
  · cases e
    exact ⟨σ, σ, x.kit, .inl ⟨rfl, nofun, rfl⟩, .inl ⟨rfl, nofun⟩, .inl rfl⟩
  rename_i x1 σ1 t
  have k : (x1.message = x.message ∧ x1.sent = x.sent + 1 ∧ x1.waits = true) ∧
      (σ1 = σ ∧ x.sent + 1 ≠ stages P.share.group.profile ∧ x1.kit = x.kit ∨ x.sent + 1 = stages P.share.group.profile ∧ ∃ k, ∃ y ∈ x1.kit,
        σ.mem.kits[k]? = some y ∧ y.2.signers.val = a.signers ∧ σ1 = { σ with mem.kits := out σ.mem.kits k }) := by
    split at t
    · obtain ⟨k, κ, h1, h2, h3, h4, h5, h6, h7⟩ := takeKit_ok t
      exact ⟨⟨h4, h5, h6⟩, .inr ⟨‹_›, k, κ, h7, h1, h2, h3⟩⟩
    · cases t
      exact ⟨⟨rfl, rfl, rfl⟩, .inl ⟨rfl, ‹_›, rfl⟩⟩
  obtain ⟨⟨s, σ2⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨u, v⟩ := stage_some e1
  refine ⟨σ1, σ2, x1.kit, k.2.imp_left fun d => ⟨d.1, fun _ => d.2.1, d.2.2⟩, ?_, ?_⟩
  · rcases u with ⟨d, u⟩ | ⟨h, m, d, u⟩
    · refine .inl ⟨d, fun ⟨y, g⟩ => ?_⟩
      cases s with
      | error _ => cases e; cases g
      | ok z => exact (u z rfl).elim
    · exact .inr ⟨by omega, h, m, by rwa [Nat.mod_eq_of_lt (by omega), ← k.1.2.1], by rw [u, if_neg (by omega)]; rfl⟩
  · cases s with
    | error _ => cases e; exact .inl rfl
    | ok z =>
      cases e
      obtain ⟨h1, h2, h3, h4⟩ := v z rfl
      exact .inr ⟨early, _, rfl, h1.trans k.1.1, h2.trans k.1.2.1, h3.trans k.1.2.2, h4⟩

/-- The entry sends nothing. -/
def Quiet (r : Except Abort (ℕ × Bytes)) : Prop := ∀ len more, r = .ok (len, more) → more = []
theorem reply_cases {r} (e : reply P σ i x b = (r, σ')) : Quiet r ∧ (σ' = σ ∨ σ' = close σ i ∨
    (∀ y, r ≠ .ok y) ∧ σ' = { σ with mem := {}, failed := true } ∨ ∃ x', σ' = fly σ i x' ∧ x'.message = x.message ∧ x'.sent = x.sent ∧ x'.kit = x.kit) := by
  unfold reply at e
  dsimp only at e
  repeat' split at e
  all_goals cases e
  all_goals refine ⟨fun _ _ c => by cases c <;> rfl, ?_⟩
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inl ⟨nofun, rfl⟩))
    | exact .inr (.inr (.inr ⟨_, rfl, rfl, rfl, rfl⟩))
/-- All that an entry can do. -/
theorem entry_cases {r} (e : entry P A secrets σ b = some (r, σ')) :
    Quiet r ∧ (σ' = σ ∨ (∃ i, σ' = close σ i) ∨ (∀ y, r ≠ .ok y) ∧ σ' = { σ with mem := {}, failed := true } ∨
      ∃ i a x x', σ.mem.attempts[i]? = some a ∧ a.flight = some x ∧ σ' = fly σ i x' ∧ x'.message = x.message ∧ x'.sent = x.sent ∧ x'.kit = x.kit) ∨
    ∃ i a, σ.mem.attempts[i]? = some a ∧ a.signers = A.signers.val ∧
      ((b.getD 0 0).val = 0 ∧ a.flight = none ∧ (∃ x', σ' = fly σ i x' ∧ x'.message = bytes A.message.val ∧ x'.sent = 0 ∧ x'.waits = true) ∨
        ∃ x, a.flight = some x ∧ x.message = bytes A.message.val ∧ x.waits = false ∧ Advanced P σ i a x (∃ y, r = .ok y) σ') := by
  unfold entry at e
  dsimp only at e
  split at e
  · cases e
    exact .inl ⟨nofun, .inl rfl⟩
  split at e
  · cases e
    exact .inl ⟨fun _ _ c => by split at c <;> cases c; rfl, .inl rfl⟩
  rename_i i a c
  obtain ⟨i', -, c⟩ := Option.bind_eq_some_iff.1 c
  obtain ⟨a', ha, c⟩ := Option.map_eq_some_iff.1 c
  cases c
  split at e
  · cases e
    exact .inl ⟨fun _ _ c => by cases c; rfl, .inr (.inl ⟨_, rfl⟩)⟩
  split at e
  · cases e
    exact .inl ⟨nofun, .inl rfl⟩
  have s : a.signers = A.signers.val := not_not.1 ‹_›
  split at e
  · have e := Option.some.inj e
    unfold start at e
    dsimp only at e
    split at e <;> cases e
    · exact .inl ⟨nofun, .inl rfl⟩
    · exact .inr ⟨i, a, ha, s, .inl ⟨‹_›, Option.not_isSome_iff_eq_none.1 ‹_›, _, rfl, rfl, rfl, rfl⟩⟩
  split at e
  · cases e
    exact .inl ⟨nofun, .inl rfl⟩
  rename_i x c
  obtain ⟨hx, c⟩ := Option.filter_eq_some_iff.1 c
  have c := of_decide_eq_true c
  split at e
  · obtain ⟨q, d⟩ := reply_cases (Option.some.inj e)
    exact .inl ⟨q, d.imp_right (.imp (⟨i, ·⟩) (.imp_right fun ⟨x', d⟩ => ⟨i, a, x, x', ha, hx, d⟩))⟩
  · exact .inr ⟨i, a, ha, s, .inr ⟨x, hx, c.1, by simpa using mt c.2.1 ‹_›, advance_some e⟩⟩

end Refine.Serac.Signing
