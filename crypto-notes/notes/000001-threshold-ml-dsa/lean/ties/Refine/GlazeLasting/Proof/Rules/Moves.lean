import Refine.GlazeLasting.Statement.Rules
/-! # What one step of a block does, read off the text -/
noncomputable section
namespace Refine.GlazeLasting.Sign.Rules
open Rust Classical
open glaze_lasting.error (Abort)
open Common (Bytes)
open Glaze (Hash)
open GlazeJoined (Setting Key)

section
variable {α β σ : Type}
theorem bind_ok {x : Run α} {f : α → Run β} {v} : (x >>= f).run = some (.ok v) ↔ ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.ok v) := by
  show ExceptT.bind x f = _ ↔ _
  unfold ExceptT.bind ExceptT.mk ExceptT.run ExceptT.bindCont
  rcases x with _ | e | a <;> simp
  exact fun h => nomatch h
theorem sure_ok {x : Except Abort α} {a} : (liftM x : Run α).run = some (.ok a) ↔ x = .ok a := by
  show some x = _ ↔ _; simp
theorem draw_ok {x : Option α} {a} : (liftM x : Run α).run = some (.ok a) ↔ x = some a := by
  show Option.map Except.ok x = _ ↔ _
  cases x <;> simp
theorem pure_ok {a b : α} : (pure a : Run α).run = some (.ok b) ↔ a = b := by
  show some (Except.ok a) = _ ↔ _; simp
theorem throw_ok {e : Abort} {b : α} : (throw e : Run α).run = some (.ok b) ↔ False := by
  show some (Except.error e) = _ ↔ _; simp
theorem need_ok {p : Prop} {e u} : need p e = .ok u ↔ p := by unfold need; split_ifs <;> simp [*]
theorem orElse_ok {x : Option α} {e a} : orElse x e = .ok a ↔ x = some a := by cases x <;> simp [orElse]
theorem test_ok {x : Except Abort α} {f : α → Except Abort β} {v} : x >>= f = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp [Bind.bind, Except.bind]
theorem keep_ok {s : σ} {x : Run (Bytes × σ)} {r s'} : keep s x = some (.ok r, s') ↔ x.run = some (.ok (r, s')) := by
  unfold keep; rcases x.run with _ | e | ⟨a, b⟩ <;> simp
theorem keep_error {s : σ} {x : Run (Bytes × σ)} {e s'} (h : keep s x = some (.error e, s')) : s' = s := by
  unfold keep at h; rcases hx : x.run with _ | e | ⟨a, b⟩ <;> rw [hx] at h <;> simp at h; exact h.2.symm
theorem after_cases {s : σ} {x : Except Abort α} {f : α → Step σ} {r s'} (h : after s x f = some (r, s')) :
    (∃ e, r = .error e ∧ s' = s) ∨ ∃ a, x = .ok a ∧ f a = some (r, s') := by
  cases x with
  | ok a => exact .inr ⟨a, rfl, h⟩
  | error e => obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj h); exact .inl ⟨e, a.symm, b.symm⟩
theorem each_ok {l : List α} {f : α → Run Unit} (h : (l.forM f).run = some (.ok ())) : ∀ x ∈ l, (f x).run = some (.ok ()) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨_, h1, h2⟩ := bind_ok.1 (show (f a >>= fun _ => l.forM f).run = _ from h)
    exact List.forall_mem_cons.2 ⟨h1, ih h2⟩
end

variable {H : Hash} {O : Relation.Fns} {C : Check.Fns} {Γ : Setting} {κ : Key} {p q : Pool O.Part} {m u : Bytes} {l : Loaded}
theorem block_lt {b} (h : p.block m = .ok b) : b < p.state.length := by
  simp only [Pool.block, test_ok, need_ok, pure, Except.pure, Except.ok.injEq, exists_const] at h
  obtain ⟨a, ⟨c, d⟩, rfl⟩ := h
  exact d
/-- The step on a request m for a block of rank i changes nothing, or puts a later phase there. It may take a group. -/
def Did (Γ : Setting) (i : ℕ) (m : Bytes) (p : Pool O.Part) (r : Except Abort Bytes) (q : Pool O.Part) : Prop :=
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
theorem prove_did {r} (h : p.prove H Γ κ m u = some (r, q)) : Did Γ 3 m p r q := by
  rcases after_cases h with ⟨e, rfl, rfl⟩ | ⟨⟨b, t, q₀⟩, ht, h⟩
  · exact .inl ⟨⟨e, rfl⟩, rfl⟩
  obtain ⟨hb, e, s, c⟩ := take_ok ht
  rcases r with e' | out
  · obtain rfl := keep_error h
    exact .inr ⟨_, .spent, hb, e, by simp [Phase.rank], s, c⟩
  · simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨x, -, _, -, _, -, _, -, -, rfl⟩ := h
    exact .inr ⟨_, .proved x.1, hb, e, by simp [Phase.rank], by simp [Pool.put, Pool.wipe, s], c⟩
theorem fix_did {r} (h : p.fix H Γ κ m u = some (r, q)) : Did Γ 3 m p r q := by
  rcases after_cases h with ⟨e, rfl, rfl⟩ | ⟨⟨b, t, q₀⟩, ht, h⟩
  · exact .inl ⟨⟨e, rfl⟩, rfl⟩
  obtain ⟨hb, e, s, c⟩ := take_ok ht
  rcases r with e' | out
  · obtain rfl := keep_error h
    exact .inr ⟨_, .spent, hb, e, by simp [Phase.rank], s, c⟩
  · simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨x, -, _, -, _, -, _, -, _, -, -, rfl⟩ := h
    refine .inr ⟨_, .fixed ?_, hb, e, by simp [Phase.rank], ?_, c⟩
    rotate_left
    simp only [Pool.put, Pool.wipe, s, List.set_set]; rfl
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
theorem call_did {r} (h : p.call H m = some (r, q)) : Did Γ 4 m p r q := by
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
      obtain ⟨_, -, _, -, _, -, -, rfl⟩ := h
      exact .inr ⟨_, _, hb, by rw [e]; rfl, by simp [Phase.rank], rfl, rfl⟩
  · cases ht
theorem open_did {r} (h : p.open H C Γ l m = some (r, q)) : Did Γ 5 m p r q := by
  rcases after_cases h with ⟨e, rfl, rfl⟩ | ⟨⟨b, c, c'⟩, ht, h⟩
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
      obtain ⟨_, -, _, -, _, -, y, hy, -, rfl⟩ := h
      obtain ⟨s, c⟩ := weighing_ok hy
      refine .inr ⟨_, .weighed ?_ ?_, hb, by rw [e]; rfl, by simp [Phase.rank], ?_, c⟩
      rotate_left 2
      simp only [Pool.put, s, List.set_set]; rfl
  · cases ht

end Refine.GlazeLasting.Sign.Rules
