import Graupel.Resets.Proof.MemoryPads
/-! # The rules keep the invariants of their memory -/
noncomputable section
namespace Graupel.Resets.Wide
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (opened_up handle_eq)
variable {E : Evaluator} {P : Setting E} {m m' : Memory E}

theorem Grows.owns (w : Grows m m') {h} (o : m.Owns h) : m'.Owns h :=
  o.imp (fun ⟨x, y, a, b⟩ => ⟨x, y, w.slot _ _ a, b⟩) fun ⟨j, B, a, u, b, c⟩ => ⟨j, B, a, u, w.at' b, c⟩
/-- An attempt whose handle was in use before the step had its data before the step. -/
theorem owns_back (S : Slots P m') (C : Chain P m') (w : Grows m m') {j B a u} (e : m'.at' j B a = some u)
    (o : m.Owns u.2.1) : m.at' j B a = some u := by
  rcases o with ⟨x, y, -, b⟩ | ⟨k, B', a', u', b, d⟩
  · exact absurd rfl (at'_kind e b)
  · obtain ⟨rfl, rfl, rfl⟩ := handle_inj S C (w.at' b) e d
    exact b.trans ((w.at' b).symm.trans e)
theorem Good.step (G : Good P m) (s : Step P m m') : Good P m' := by
  have w := G.grows s; have S := Slots.step G s; have C := Chain.step G s
  refine ⟨S, C, Padded.step G s, ?_⟩
  have g := G.seals
  have of (h : Handle) (opener : ∀ h', (m'.opener h').isSome → (m.opener h').isSome ∨ h' = h ∧ m'.Owns h ∧ (h.1 = none → m'.opened h))
      (opened : ∀ h', m'.opened h' → m.opened h' ∨ h' = h ∧ (m'.opener h).isSome ∧
        ∀ j B a u, m'.at' j B a = some u → u.2.1 = h → (m'.settled (B, a)).isSome) : Opened m' :=
    ⟨fun h' o => (opened h' o).elim (fun c => w.opener.isSome (g.opened _ c)) fun c => c.1 ▸ c.2.1,
      fun h' o => (opener h' o).elim (fun c => w.owns (g.owns _ c)) fun c => c.1 ▸ c.2.1,
      fun h' k o => (opener h' o).elim (fun c => w.opened _ (g.coin _ k c)) fun c => c.1 ▸ c.2.2 (c.1 ▸ k),
      fun e o => (opened _ o).elim (fun c => w.settled.isSome (g.w (owns_back S C w e (g.owns _ (g.opened _ c))) c))
        fun c => c.2.2 _ _ _ _ e c.1⟩
  have up {h h' : Handle} (o : update m.opened h true h' = true) : m.opened h' ∨ h' = h := by
    by_cases c : h' = h; exacts [.inr c, .inl (by rwa [update_of_ne c] at o)]
  cases s with
  | @reveal x y L h o e q =>
    exact of h (fun _ u => (upd_isSome.1 u).symm.imp_right (⟨·, .inl ⟨x, y, e, q⟩, fun _ => update_self ..⟩))
      fun _ u => (up u).imp_right (⟨·, upd_isSome.2 (.inl rfl), fun _ _ _ _ b d => absurd d (at'_kind b q)⟩)
  | @«unseal» j W a u h c o e _ l =>
    refine of h (fun _ v => (upd_isSome.1 v).symm.imp_right (⟨·, .inr ⟨_, _, _, _, e, rfl⟩, fun _ => update_self ..⟩))
      fun _ v => (up v).imp_right (⟨·, upd_isSome.2 (.inl rfl), fun _ _ _ _ b d => ?_⟩)
    obtain ⟨rfl, rfl, rfl⟩ := at'_inj G (m := m) b e d; exact Option.isSome_of_mem l
  | @fetch z u h c r e =>
    exact of h (fun _ v => (upd_isSome.1 v).symm.imp_right (⟨·, .inr ⟨_, _, _, _, e, rfl⟩, fun d => absurd d (at'_w e)⟩)) fun _ => .inl
  | @steer z u h c r p _ e =>
    exact of h (fun _ v => (upd_isSome.1 v).symm.imp_right (⟨·, .inr ⟨_, _, _, _, e, rfl⟩, fun d => absurd d (at'_w e)⟩)) fun _ => .inl
  | _ => exact of (none, ⟨0, by decide⟩) (fun _ => .inl) fun _ => .inl
theorem good_start : Good P (.start : Memory E) :=
  ⟨⟨nofun, zero_le, nofun, nofun, nofun, zero_le, nofun, nofun, nofun, nofun, nofun, le_rfl, nofun, nofun⟩,
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩,
    ⟨nofun, rfl, fun _ => rfl, fun _ _ => rfl, nofun, nofun, nofun, nofun, nofun, nofun, fun _ _ h => (nomatch h.1),
      zero_le, [], .nil, rfl, fun _ => ⟨nofun, nofun⟩⟩, ⟨nofun, nofun, fun _ _ => nofun, nofun⟩⟩
end Graupel.Resets.Wide
