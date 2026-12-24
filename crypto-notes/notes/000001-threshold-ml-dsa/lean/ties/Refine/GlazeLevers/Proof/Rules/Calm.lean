import Refine.GlazeLevers.Proof.Rules.Moves
/-! # A step of a block sets no verdict and starts no session -/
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

variable {H : Hash} {O : GlazeSamples.Prover.Fns} {C : Check.Fns} {Γ : Setting} {κ : Key} {p q : Pool} {m u : Bytes} {l : Loaded} {r : Except Abort Bytes}
def Calm (p q : Pool) : Prop := q.waiting = p.waiting ∧ q.run.load = p.run.load ∧ (p.run.session = none → q.run.session = none)
theorem Calm.rfl : Calm p p := ⟨.refl _, .refl _, id⟩
theorem commit_calm (h : p.commit H Γ κ m u = some (r, q)) : Calm p q := by
  rcases r with e | out
  · obtain rfl := keep_error h; exact .rfl
  simp only [Pool.commit, keep_ok, bind_ok, sure_ok] at h
  obtain ⟨_, -, _, -, b, hb, _, -, h⟩ := h
  split at h
  · simp only [bind_ok, draw_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, id⟩
  · exact (throw_ok.1 h).elim
theorem reveal_calm {M} (h : p.reveal H Γ m M = some (r, q)) : Calm p q := by
  rcases r with e | out
  · obtain rfl := keep_error h; exact .rfl
  simp only [Pool.reveal, keep_ok, bind_ok, sure_ok] at h
  obtain ⟨_, -, b, hb, _, -, h⟩ := h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (pure_ok.1 h)
    exact ⟨rfl, rfl, id⟩
  · exact (throw_ok.1 h).elim
theorem score_calm (h : p.score H Γ κ m u = some (r, q)) : Calm p q := by
  rcases after_cases h with ⟨e, rfl, rfl⟩ | ⟨⟨b, x, seed, bd⟩, -, h⟩
  · exact .rfl
  rcases r with e' | out
  · obtain rfl := keep_error h; exact ⟨rfl, rfl, id⟩
  · simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, id⟩
theorem take_run {d t q₀} (ht : p.take H Γ κ m u = .ok (d, t, q₀)) : q₀.run = p.run ∧ q₀.waiting = p.waiting := by
  simp only [Pool.take, test_ok] at ht
  obtain ⟨_, -, _, -, _, -, _, -, ht⟩ := ht
  split at ht
  · obtain ⟨-, -, rfl⟩ : _ ∧ _ ∧ _ = q₀ := by simpa [pure, Except.pure] using ht
    exact ⟨rfl, rfl⟩
  · cases ht
theorem prove_calm (h : p.prove H O Γ κ l m u = some (r, q)) : Calm p q := by
  rcases after_cases h with ⟨e, rfl, rfl⟩ | ⟨⟨b, t, q₀⟩, ht, h⟩
  · exact .rfl
  obtain ⟨e1, e2⟩ := take_run ht
  rcases r with e' | out
  · obtain rfl := keep_error h; exact ⟨e2, e1 ▸ rfl, e1 ▸ id⟩
  · simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨x, -, _, -, _, -, -, rfl⟩ := h
    exact ⟨e2, e1 ▸ rfl, e1 ▸ id⟩
theorem weighing_calm {b c links sums vw y} (h : (p.weighing H C Γ l b c links sums vw).run = some (.ok y)) : Calm p y.2.2 := by
  simp only [Pool.weighing, bind_ok, pure_ok, sure_ok, orElse_ok] at h
  obtain ⟨_, -, _, -, _, e, _, -, rfl⟩ := h
  exact ⟨rfl, rfl, fun n => by rw [n] at e; cases e⟩
theorem weigh_calm (h : p.weigh H C Γ l m = some (r, q)) : Calm p q := by
  rcases after_cases h with ⟨e, rfl, rfl⟩ | ⟨⟨b, c⟩, -, h⟩
  · exact .rfl
  rcases r with e' | out
  · obtain rfl := keep_error h; exact ⟨rfl, rfl, id⟩
  · simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, y, hy, -, rfl⟩ := h
    have := weighing_calm hy
    exact ⟨this.1, this.2.1, this.2.2⟩

/-! ## The phases before and after a step that passes -/
variable {out : Bytes} {b : ℕ}
theorem at_put {x : List Phase} {y} (h : b < x.length) : (x.set b y)[b]! = y := by simp [h]
theorem commit_moves (h : p.commit H Γ κ m u = some (.ok out, q)) (hb : p.block m = .ok b) : (Call.commit m u).Moves p.state[b]! q.state[b]! := by
  simp only [Pool.commit, keep_ok, bind_ok, sure_ok, hb, Except.ok.injEq, exists_eq_left'] at h
  obtain ⟨_, -, _, -, _, -, h⟩ := h
  split at h
  · rename_i e
    simp only [bind_ok, draw_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, -, rfl⟩ := h
    rw [e, Pool.put, at_put (block_lt hb)]; trivial
  · exact (throw_ok.1 h).elim
theorem reveal_moves {g set M} (h : p.reveal H Γ m M = some (.ok out, q)) (hb : p.block m = .ok b) : (Call.reveal m g set M).Moves p.state[b]! q.state[b]! := by
  simp only [Pool.reveal, keep_ok, bind_ok, sure_ok, hb, Except.ok.injEq, exists_eq_left'] at h
  obtain ⟨_, -, _, -, h⟩ := h
  split at h
  · rename_i e
    obtain ⟨-, rfl⟩ := Prod.mk.inj (pure_ok.1 h)
    rw [e, Pool.put, at_put (block_lt hb)]; trivial
  · exact (throw_ok.1 h).elim
theorem score_moves (h : p.score H Γ κ m u = some (.ok out, q)) (hb : p.block m = .ok b) : (Call.score m u).Moves p.state[b]! q.state[b]! := by
  rcases after_cases h with ⟨_, a, -⟩ | ⟨⟨d, x, seed, bd⟩, ht, h⟩
  · cases a
  simp only [test_ok, hb, Except.ok.injEq, exists_eq_left'] at ht
  obtain ⟨_, -, _, -, ht⟩ := ht
  split at ht
  · rename_i e
    obtain ⟨rfl, -⟩ : b = d ∧ _ := by simpa [pure, Except.pure] using ht
    simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h
    rw [e, Pool.put, at_put (block_lt hb)]; trivial
  · cases ht
theorem scored_of {x : Phase} (h : x.rank = 3) : ∃ a b c d, x = .scored a b c d := by cases x <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h
theorem prove_moves (h : p.prove H O Γ κ l m u = some (.ok out, q)) (hb : p.block m = .ok b) : (Call.prove m u).Moves p.state[b]! q.state[b]! := by
  rcases after_cases h with ⟨_, a, -⟩ | ⟨⟨d, t, q₀⟩, ht, h⟩
  · cases a
  obtain ⟨hd, e, s, -⟩ := take_ok ht
  obtain rfl := Except.ok.inj (hb.symm.trans hd)
  obtain ⟨_, _, _, _, e⟩ := scored_of e
  simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at h
  obtain ⟨x, -, _, -, _, -, -, rfl⟩ := h
  rw [e, Pool.put, at_put (by simpa [Pool.wipe, s] using block_lt hb)]; trivial
theorem weigh_moves (h : p.weigh H C Γ l m = some (.ok out, q)) (hb : p.block m = .ok b) : (Call.weigh m).Moves p.state[b]! q.state[b]! := by
  rcases after_cases h with ⟨_, a, -⟩ | ⟨⟨d, c⟩, ht, h⟩
  · cases a
  simp only [test_ok, hb, Except.ok.injEq, exists_eq_left'] at ht
  split at ht
  · rename_i e
    obtain ⟨rfl, -⟩ : b = d ∧ _ := by simpa [pure, Except.pure] using ht
    simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, y, hy, -, rfl⟩ := h
    rw [e, Pool.put, at_put (by simpa [(weighing_ok hy).1, Pool.put] using block_lt hb)]; trivial
  · cases ht

/-! ## Refusals past the first tests -/
variable {e : Abort} (hb : p.block m = .ok b)
include hb
theorem score_spends (h : p.score H Γ κ m u = some (.error e, q)) (t : (Call.score m u).Takes H Γ κ p b) : q.state = p.state.set b .spent := by
  obtain ⟨t1, t2, _, _, _, t3⟩ := t
  simp only [Pool.score, need, if_pos t1, hb, if_pos t2, t3, bind, Except.bind, pure, Except.pure, after] at h
  rw [keep_error h]; rfl
theorem taken_spends {f : ℕ × Taken × Pool → Run (Bytes × Pool)} {y} (t : p.take H Γ κ m u = .ok y) (h : after p (p.take H Γ κ m u) (fun y => keep (y.2.2.wipe y.1) (f y)) = some (.error e, q)) :
    q.state = p.state.set b .spent ∧ ∃ y ∈ readCall Γ m, q.called[y.group]? = some true := by
  obtain ⟨d, x, q₀⟩ := y
  rw [t] at h
  obtain ⟨hd, -, s, y, hy, free, cl⟩ := take_ok t
  obtain rfl := Except.ok.inj (hb.symm.trans hd)
  rw [keep_error h]
  exact ⟨s, y, hy, by rw [show (q₀.wipe b).called = _ from cl, List.getElem?_set_self (List.getElem?_eq_some_iff.1 free).1]⟩
theorem weigh_spends (h : p.weigh H C Γ l m = some (.error e, q)) (t : (Call.weigh m).Takes H Γ κ p b) : q.state = p.state.set b .spent := by
  obtain ⟨_, t⟩ := t
  simp only [Pool.weigh, hb, t, bind, Except.bind, pure, Except.pure, after] at h
  rw [keep_error h]; rfl

end Refine.GlazeLevers.Sign.Rules
