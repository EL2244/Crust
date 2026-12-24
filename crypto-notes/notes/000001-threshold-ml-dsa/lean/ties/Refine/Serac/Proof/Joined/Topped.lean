import Refine.Serac.Statement.Joined
import Refine.Serac.Proof.Once
import Refine.Serac.Proof.Party.Pass
/-! # w₁ stays that of the reply to the top -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Signing
open serac.party (Party Approval)
open Common (Bytes)
variable {p : profile.Profile} {P : Party} {A : Approval} {secrets : ℕ → Bytes → ℕ → Secrets} {σ σ' : State} {i : ℕ} {a : Opened Flying}
  {x : Flying} {b : Bytes}

def Wired (p : profile.Profile) (s : Shown) : Prop := s.w1 = (afterTop p s s.top).w1
theorem take_wired {s s' : Shown} {step t} (e : take p s step b = .ok (s', t)) (h : step ≠ 0 → Wired p s) : Wired p s' := by
  unfold take at e
  split at e
  · cases e
  split at e
  · cases c : tops p s.parts b <;> rw [c] at e <;> cases e
    simp only [Wired, afterTop]
  have h := h ‹_›
  dsimp only at e
  cases c : unpackQ (NunatakCores.block p.cores) (b.take ((NunatakCores.block p.cores * 23 + 7) / 8)) with
  | none => rw [c] at e; cases e
  | some sums =>
    rw [c] at e
    split at e
    · cases d : unpackP 1 (b.drop ((NunatakCores.block p.cores * 23 + 7) / 8)) <;> rw [d] at e <;> cases e
      exact h
    · cases e; exact h
theorem topped_sub {m m' : Memory Flying} (t : Topped p m) (s : m'.attempts ⊆ m.attempts) : Topped p m' := fun a h => t a (s h)
theorem topped_close (t : Topped p σ.mem) : Topped p (close σ i).mem := topped_sub t (close_sub _ _).attempts
theorem topped_fly (t : Topped p σ.mem) (h : 0 < x.sent ∨ x.waits = false → Wired p x.view) : Topped p (fly σ i x).mem := fun y hy => by
  cases ha : σ.mem.attempts[i]? with
  | none => exact t y (by rwa [fly, List.modify_eq_self (by simpa using ha)] at hy)
  | some a =>
    rcases Once.mem_fly ha hy with rfl | ⟨k, -, c⟩
    · rintro _ ⟨⟩; exact h
    · exact t y (List.mem_of_getElem? c)
theorem spend_topped {m m' : Memory Flying} {part h} (e : m.spend i part = some (h, m')) (t : Topped p m) : Topped p m' := by
  obtain ⟨_, _, -, -, -, -, -, rfl⟩ := Memory.spend_some e
  exact t
theorem stage_view {r} (e : stage P σ i a x = some (r, σ')) : ∀ y, r = .ok y → y.2.view = x.view := by
  unfold stage at e
  dsimp only at e
  split at e
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e <;> obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e <;> split at e <;> obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e <;>
      cases e <;> rintro _ ⟨⟩ <;> rfl
  all_goals cases e; nofun
theorem takeKit_view {x'} (e : takeKit P σ i a x b = .ok (x', σ')) : x'.view = x.view ∧ σ'.mem.attempts = σ.mem.attempts := by
  unfold takeKit at e
  iterate 3 obtain ⟨_, -, e⟩ := bind_ok e
  split at e
  · obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    exact ⟨rfl, rfl⟩
  · cases e
theorem advance_topped {r} (t : Topped p σ.mem) (h : Wired p x.view) (e : advance P secrets σ i a x b = some (r, σ')) : Topped p σ'.mem := by
  unfold advance at e
  dsimp only at e
  split at e
  · obtain ⟨⟨s, σ2⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
    have t2 : Topped p σ2.mem := by
      rcases release_some e1 with ⟨rfl, -⟩ | ⟨-, _, _, u, rfl⟩
      exacts [t, spend_topped u t]
    cases s <;> cases e
    · exact topped_close t2
    · split
      exacts [topped_close t2, topped_fly t2 fun _ => h]
  split at e
  · cases e; exact topped_close t
  rename_i x1 σ1 k
  have k : x1.view = x.view ∧ σ1.mem.attempts = σ.mem.attempts := by
    split at k
    · have := takeKit_view k; exact this
    · cases k; exact ⟨rfl, rfl⟩
  obtain ⟨⟨s, σ2⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
  have t1 : Topped p σ1.mem := topped_sub t (k.2 ▸ fun _ u => u)
  have t2 : Topped p σ2.mem := by
    rcases (stage_some e1).1 with ⟨rfl, -⟩ | ⟨_, _, u, rfl⟩
    exacts [t1, spend_topped u t1]
  cases s <;> cases e
  · exact topped_close t2
  · exact topped_fly t2 fun _ => by rw [stage_view e1 _ rfl, k.1]; exact h
theorem reply_topped {r} (t : Topped P.share.group.profile σ.mem) (h : 0 < x.sent → Wired P.share.group.profile x.view)
    (e : reply P σ i x b = (r, σ')) : Topped P.share.group.profile σ'.mem := by
  unfold reply at e
  dsimp only at e
  repeat' split at e
  all_goals cases e
  all_goals first
    | exact t
    | exact topped_close t
    | exact topped_fly t fun _ => h (by omega)
    | exact topped_fly t fun _ => take_wired ‹_› fun c => h (by omega)
    | nofun
theorem entry_topped {r} (t : Topped P.share.group.profile σ.mem) (e : entry P A secrets σ b = some (r, σ')) :
    Topped P.share.group.profile σ'.mem := by
  unfold entry at e
  dsimp only at e
  split at e
  · cases e; exact t
  split at e
  · cases e; exact t
  rename_i i a c
  obtain ⟨i', -, c⟩ := Option.bind_eq_some_iff.1 c
  obtain ⟨a', ha, c⟩ := Option.map_eq_some_iff.1 c
  cases c
  split at e
  · cases e; exact topped_close t
  split at e
  · cases e; exact t
  split at e
  · have e := Option.some.inj e
    unfold Signing.start at e
    dsimp only at e
    split at e <;> cases e
    exacts [t, topped_fly t (by simp)]
  split at e
  · cases e; exact t
  rename_i x c
  obtain ⟨hx, c⟩ := Option.filter_eq_some_iff.1 c
  have c := of_decide_eq_true c
  have w := t a (List.mem_of_getElem? ha) x hx
  split at e
  · exact reply_topped t (fun u => w (.inl u)) (Option.some.inj e)
  · exact advance_topped t (w (.inr (by simpa using mt c.2.1 ‹_›))) e
theorem entries_topped : ∀ n (σ : State) b sent {r σ'}, Topped P.share.group.profile σ.mem → entries P A secrets n σ b sent = some (r, σ') →
    Topped P.share.group.profile σ'.mem
  | n, σ, [], _, _, _, t, e => by rw [entries] at e; cases e; exact t
  | 0, σ, _ :: _, _, _, _, t, e => by
    rw [entries] at e
    · cases e; exact topped_sub t (closeFlights_sub _).attempts
    · nofun
  | n + 1, σ, _ :: _, _, _, _, t, e => by
    rw [entries] at e
    · obtain ⟨⟨r, s⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
      cases r with
      | ok y => exact entries_topped n s _ _ (entry_topped t e1) e
      | error _ => cases e; exact topped_sub (entry_topped t e1) (closeFlights_sub _).attempts
    · nofun
theorem signs_topped {r} (t : Topped P.share.group.profile (memory flying P.pool)) (e : signs P A secrets b = some (r, σ)) :
    Topped P.share.group.profile σ.mem := by
  unfold signs at e
  dsimp only at e
  split at e
  · exact entries_topped _ _ _ _ t e
  · cases e; exact topped_sub t (closeFlights_sub _).attempts
/-- m' holds attempts of m, and ready ones. -/
def Older (m m' : Memory pool.Flight) : Prop := ∀ a ∈ m'.attempts, a ∈ m.attempts ∨ a.flight = none
theorem Sub.older {m m'} (s : Sub m m') : Older m m' := fun _ h => .inl (s.attempts h)
theorem topped_older {l l' : pool.Pool} (o : Older (memory id l) (memory id l')) (t : Topped p (memory flying l)) : Topped p (memory flying l') := by
  rw [memory_eq_map] at t ⊢
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  rcases o a ha with h | h
  · exact t _ (List.mem_map_of_mem h)
  · simp [h]
theorem pass_older (m : Memory pool.Flight) (names S made) : Older m (m.pass names S made) := fun a h => by
  rcases List.mem_append.1 ((pass_sub m names S made).attempts h) with h | h
  · exact .inl h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact .inr rfl
theorem holdNonces_older {S pool g l y} (e : holdNonces P S pool g l = some y) : Older (memory id P.pool) y.2 := by
  unfold holdNonces at e
  dsimp only at e
  split at e
  · cases e; exact fun _ => .inl
  split at e
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact fun _ => .inl
  · cases e; exact fun _ => .inl
theorem holdKits_older {S g l β y} (e : holdKits P S g l β = some y) : Older (memory id P.pool) y.2 := by
  unfold holdKits at e
  dsimp only at e
  split at e <;> split at e
  · cases e; exact fun _ => .inl
  · cases e; exact fun _ => .inl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact fun _ => .inl
  · cases e; exact fun _ => .inl

end Refine.Serac.Proof.Joined
