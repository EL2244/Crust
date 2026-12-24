import Refine.GlazeLevers.Statement.Rules
import Refine.GlazeLasting.Proof.Rules
/-! # What one step of a block does, read off the text -/
noncomputable section
namespace Refine.GlazeLevers.Sign.Rules
open Rust Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign (Taken Run readCall keep after orElse)
open GlazeLasting.Sign.Rules (sure_ok draw_ok pure_ok throw_ok need_ok orElse_ok test_ok keep_ok keep_error after_cases set_true)
open glaze_lasting.error (Abort)
open Common (Bytes)
open Glaze (Hash)
open GlazeJoined (Setting Key)

export GlazeLasting.Sign.Rules (bind_ok)
variable {H : Hash} {O : GlazeSamples.Prover.Fns} {C : Check.Fns} {Γ : Setting} {κ : Key} {p q : Pool} {m u : Bytes} {l : Loaded}
theorem block_lt {b} (h : p.block m = .ok b) : b < p.state.length := by
  simp only [Pool.block, test_ok, need_ok, pure, Except.pure, Except.ok.injEq, exists_const] at h
  obtain ⟨a, ⟨c, d⟩, rfl⟩ := h
  exact d
/-- The step on a request m for a block of rank i changes nothing, or puts a later phase there. It may take a group. -/
def Did (Γ : Setting) (i : ℕ) (m : Bytes) (p : Pool) (r : Except Abort Bytes) (q : Pool) : Prop :=
  ((∃ e, r = .error e) ∧ q = p) ∨ ∃ b x, p.block m = .ok b ∧ p.state[b]!.rank = i ∧ i < Phase.rank x ∧ q.state = p.state.set b x ∧
    if i = 3 then ∃ y ∈ readCall Γ m, p.called[y.group]? = some false ∧ q.called = p.called.set y.group true else q.called = p.called

theorem commit_did {r} (h : p.commit H Γ κ m u = some (r, q)) : Did Γ 0 m p r q := by
  rcases r with e | out
  · exact .inl ⟨⟨e, rfl⟩, keep_error h⟩
  simp only [Pool.commit, keep_ok, bind_ok, sure_ok] at h
  obtain ⟨_, -, _, -, b, hb, _, -, h⟩ := h
  split at h
  · rename_i e
    simp only [bind_ok, draw_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, -, rfl⟩ := h
    exact .inr ⟨b, _, hb, by rw [e]; rfl, by simp [Phase.rank], rfl, rfl⟩
  · exact (throw_ok.1 h).elim
theorem reveal_did {r M} (h : p.reveal H Γ m M = some (r, q)) : Did Γ 1 m p r q := by
  rcases r with e | out
  · exact .inl ⟨⟨e, rfl⟩, keep_error h⟩
  simp only [Pool.reveal, keep_ok, bind_ok, sure_ok] at h
  obtain ⟨_, -, b, hb, _, -, h⟩ := h
  split at h
  · rename_i e
    obtain ⟨-, rfl⟩ := Prod.mk.inj (pure_ok.1 h)
    exact .inr ⟨b, _, hb, by rw [e]; rfl, by simp [Phase.rank], rfl, rfl⟩
  · exact (throw_ok.1 h).elim
theorem score_did {r} (h : p.score H Γ κ m u = some (r, q)) : Did Γ 2 m p r q := by
  rcases after_cases h with ⟨e, rfl, rfl⟩ | ⟨⟨b, x, seed, bd⟩, ht, h⟩
  · exact .inl ⟨⟨e, rfl⟩, rfl⟩
  simp only [test_ok] at ht
  obtain ⟨_, -, b', hb, _, -, ht⟩ := ht
  split at ht
  · rename_i e
    obtain ⟨rfl, -⟩ : b' = b ∧ _ := by simpa [pure, Except.pure] using ht
    rcases r with e' | out
    · obtain rfl := keep_error h
      exact .inr ⟨_, .spent, hb, by rw [e]; rfl, by simp [Phase.rank], rfl, rfl⟩
    · simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at h
      obtain ⟨_, -, -, rfl⟩ := h
      exact .inr ⟨_, _, hb, by rw [e]; rfl, by simp [Phase.rank], rfl, rfl⟩
  · cases ht
theorem take_ok {b t} (h : p.take H Γ κ m u = .ok (b, t, q)) : p.block m = .ok b ∧ p.state[b]!.rank = 3 ∧ q.state = p.state.set b .spent ∧
    ∃ y ∈ readCall Γ m, p.called[y.group]? = some false ∧ q.called = p.called.set y.group true := by
  simp only [Pool.take, test_ok, need_ok, orElse_ok] at h
  obtain ⟨_, -, b', hb, y, hy, _, ⟨-, -, free⟩, h⟩ := h
  split at h
  · rename_i e
    obtain ⟨rfl, -, rfl⟩ : b' = b ∧ _ ∧ _ := by simpa [pure, Except.pure] using h
    exact ⟨hb, by rw [e]; rfl, rfl, y, hy, free, rfl⟩
  · cases h
theorem prove_did {r} (h : p.prove H O Γ κ l m u = some (r, q)) : Did Γ 3 m p r q := by
  rcases after_cases h with ⟨e, rfl, rfl⟩ | ⟨⟨b, t, q₀⟩, ht, h⟩
  · exact .inl ⟨⟨e, rfl⟩, rfl⟩
  obtain ⟨hb, e, s, c⟩ := take_ok ht
  rcases r with e' | out
  · obtain rfl := keep_error h
    exact .inr ⟨_, .spent, hb, e, by simp [Phase.rank], s, c⟩
  · simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨x, -, _, -, _, -, -, rfl⟩ := h
    exact .inr ⟨_, .proved x.1, hb, e, by simp [Phase.rank], by simp [Pool.put, Pool.wipe, s], c⟩
theorem weighing_ok {b c links sums vw y} (h : (p.weighing H C Γ l b c links sums vw).run = some (.ok y)) : y.2.2.state = p.state ∧ y.2.2.called = p.called := by
  simp only [Pool.weighing, bind_ok, pure_ok] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  exact ⟨rfl, rfl⟩
theorem weigh_did {r} (h : p.weigh H C Γ l m = some (r, q)) : Did Γ 4 m p r q := by
  rcases after_cases h with ⟨e, rfl, rfl⟩ | ⟨⟨b, c⟩, ht, h⟩
  · exact .inl ⟨⟨e, rfl⟩, rfl⟩
  simp only [test_ok] at ht
  obtain ⟨b', hb, ht⟩ := ht
  split at ht
  · rename_i e
    obtain ⟨rfl, -⟩ : b' = b ∧ _ := by simpa [pure, Except.pure] using ht
    rcases r with e' | out
    · obtain rfl := keep_error h
      exact .inr ⟨_, .spent, hb, by rw [e]; rfl, by simp [Phase.rank], rfl, rfl⟩
    · simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at h
      obtain ⟨_, -, _, -, y, hy, -, rfl⟩ := h
      obtain ⟨s, c⟩ := weighing_ok hy
      refine .inr ⟨_, .weighed ?_ ?_, hb, by rw [e]; rfl, by simp [Phase.rank], ?_, c⟩
      rotate_left 2
      simp only [Pool.put, s, List.set_set]; rfl
  · cases ht

end Refine.GlazeLevers.Sign.Rules
