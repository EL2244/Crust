import Refine.LargeEngine.Statement.Binds
/-! # The chain fixes what a party has seen -/
noncomputable section
namespace Refine.LargeEngine.Binding
open Aeneas Aeneas.Std Rust large_engine Classical Refine.SeedEngine
open Common (Bytes)

theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : le n a = le n b) : a = b := by
  have := congrArg number h
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem value_length (x : Hashed) : x.value.length = 64 := by simp [Hashed.value, digest, Mldsa.read]
theorem head_mem (v : Trail) : v.input ∈ v.inputs := by cases v <;> simp [Trail.inputs]
theorem binds : Binds := by
  intro v
  induction v with
  | start p q =>
    intro v' h h' e
    by_cases z : (Trail.start p q).input = v'.input
    · left
      cases v' with
      | start p' q' =>
        obtain ⟨a, b⟩ := List.append_inj (Prod.ext_iff.1 z).2 (Eq.trans h (Eq.symm h'))
        rw [a, b]
      | round => simp [Trail.input] at z
    · exact .inr ⟨_, head_mem _, _, head_mem _, z, e⟩
  | round u r t ih =>
    intro v' h h' e
    by_cases z : (Trail.round u r t).input = v'.input
    · cases v' with
      | round u' r' t' =>
        have z := (Prod.ext_iff.1 z).2
        simp only [Trail.input] at z
        obtain ⟨z1, a3⟩ := List.append_inj z (by simp [value_length])
        obtain ⟨a1, a2⟩ := List.append_inj z1 (by simp)
        rcases ih u' h.1 h'.1 a2 with rfl | ⟨x, hx, y, hy, q⟩
        · left; rw [le_inj (n := 2) (by simpa using h.2) (by simpa using h'.2) a1, a3]
        · exact .inr ⟨x, by simp [Trail.inputs, hx], y, by simp [Trail.inputs, hy], q⟩
      | start => simp [Trail.input] at z
    · exact .inr ⟨_, head_mem _, _, head_mem _, z, e⟩

section
variable {α β : Type}
theorem bind_ok {x : Try α} {f : α → Try β} {r} (h : (x >>= f).run = some (.ok r)) : ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.ok r) := by
  rw [ExceptT.run_bind] at h
  rcases e : x.run with _ | a | a <;> rw [e] at h
  · simp at h
  · simp [pure] at h
  · exact ⟨a, rfl, h⟩
theorem need_ok {c : Prop} {e u} (h : (need c e).run = some (.ok u)) : c := by
  by_contra z
  simp [need, ExceptT.run, z] at h
theorem pure_ok {a r : α} (h : (pure a : Try α).run = some (.ok r)) : r = a := by
  simpa [pure, ExceptT.pure, ExceptT.run, ExceptT.mk, eq_comm] using h
end

theorem send_view {s : Party} {k fresh y} (h : s.send k fresh = some y) : y.2.view = s.view := by
  unfold Party.send at h
  dsimp only at h
  split at h <;> first | (cases h; rfl) | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl)
theorem take_view {s x : Party} {k b} (h : (s.take k b).run = some (.ok x)) :
    x.view = if stage s.plan s.round = .Last then s.view else chained s.round s.view (s.shownOf b) := by
  unfold Party.take at h
  unfold Party.shownOf
  dsimp only at h ⊢
  generalize stage s.plan s.round = σ at h ⊢
  cases σ <;> split at h <;> dsimp only at h <;>
    (repeat (first | (rw [pure_ok h]; first | rfl | simp [Party.moved]) | (obtain ⟨_, -, h⟩ := bind_ok h) | cases h))

theorem tracked : Tracked := by
  refine ⟨fun k P q salt given chosen fresh y h => ⟨value_length ("large-engine/plan", _), ?_⟩, fun s v k b fresh y hv hd hr h => ?_⟩
  · unfold Party.start at h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    rw [pure_ok h]; rfl
  · unfold Party.step at h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨x, h1, h⟩ := bind_ok h
    obtain ⟨z, h2, h3⟩ := Option.map_eq_some_iff.1 h
    cases h3
    have e₀ := send_view h2
    have e := (show y.2.view = x.view from e₀).trans (take_view h1)
    split <;> rename_i c
    · rwa [if_pos c] at e
    · rw [if_neg c, hd] at e
      exact ⟨⟨hv, hr⟩, e⟩

theorem ends_inj {t t' : points.Terms} {a a' b b'} (h : ends t a b = ends t' a' b') : numberAt t a = numberAt t' a' ∧ numberAt t b = numberAt t' b' := by
  have lt (t : points.Terms) (j : ℕ) : numberAt t j < 256 ^ 1 := by unfold numberAt; scalar_tac
  obtain ⟨x, y⟩ := List.append_inj h (by simp)
  exact ⟨le_inj (lt _ _) (lt _ _) x, le_inj (lt _ _) (lt _ _) y⟩
theorem labels : Labels := by
  intro t t' g g' x x' u u' a a' b b' hg hg' Same
  have len (t : points.Terms) (a b : ℕ) : (ends t a b).length = 2 := by simp [ends]
  refine ⟨fun k => ⟨rfl, rfl, rfl⟩, rfl, fun l l' h => ?_, fun l l' h => ?_, fun h => ?_, fun l l' h => ?_⟩
  · obtain ⟨h1, e3⟩ := List.append_inj h (by simp [len])
    obtain ⟨e1, e2⟩ := List.append_inj h1 (by simp)
    exact ⟨le_inj (n := 1) (by simpa using l) (by simpa using l') e1, e3, ends_inj e2⟩
  · obtain ⟨h1, e3⟩ := List.append_inj h (by simp [hg, hg'])
    obtain ⟨e1, e2⟩ := List.append_inj h1 (by simp)
    exact ⟨le_inj (n := 2) (by simpa using l) (by simpa using l') e1, e2, ends_inj e3⟩
  · obtain ⟨h1, e3⟩ := List.append_inj h (by simp [hg, hg', len])
    obtain ⟨e1, e2⟩ := List.append_inj h1 (hg.trans hg'.symm)
    exact ⟨e3, e1, ends_inj e2⟩
  · obtain ⟨e1, e2⟩ := List.append_inj h (by simp)
    exact ⟨le_inj (n := 1) (by simpa using l) (by simpa using l') e1, e2⟩

theorem named_holds : Named := ⟨binds, tracked, labels⟩

end Refine.LargeEngine.Binding
