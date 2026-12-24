import MoulinCores.Proof.Flat.Mid

/-! # The invariant holds along a run -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {N : Counts} {key : Key}

theorem enter_shape {s : Seen p} {law : Name → PMF Pair} {V : Vault p} {a j R u r}
    (hr : r ∈ (midAnswer key s law (.enter a j R u) V).support) : ∃ y, r.2 = { V with tries := update V.tries a { V.tries a with
      entered := insert j (V.tries a).entered, noise := y, terms := (V.tries a).terms + r.1 } } ∧
      (insert j (V.tries a).entered ≠ (V.tries a).plan.honest → y = (V.tries a).noise) := by
  simp only [midAnswer, flatAnswer] at hr
  split_ifs at hr with c
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨_, rfl, fun h => absurd c h⟩
  · simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨d, -, rfl⟩ := hr
    exact ⟨_, rfl, fun _ => rfl⟩

theorem centre_enter {s : Seen p} {V V' : Vault p} {a j R u r} (hj : j ∉ s.entered a) (hV : V'.nonces = V.nonces) :
    centre (s.note (.enter a j R u) r) V' a =
      centre s V a + fun i => q * ((s.plan a).split.share (V.nonces (s.plan a).nonce).x j i).val / 2 ^ 17 + u i := by
  funext i
  have e : (s.note (.enter a j R u) r).plan a = s.plan a := rfl
  simp only [centre, e, hV, Pi.add_apply]
  simp only [Seen.note, update_self, sum_insert hj, Pi.add_apply]
  ring

theorem Mid.Inv.keeps (ok : p.Ok) {u : Mid p} (i : u.Inv) (x : Ask p) {r} (hr : r ∈ (mid N key x u).support) : r.2.Inv := by
  obtain ⟨⟨s, V⟩, law⟩ := u
  simp only [mid, carry] at hr
  split_ifs at hr with al
  swap
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact i
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  have o := i.orderly.note x al r.1
  rcases x.kinds with h | ⟨a, π, rfl⟩ | ⟨a, j, R, u, rfl⟩
  · obtain ⟨e1, -, e3⟩ := quiet_eqs (key := key) h s law V
    rw [e1] at hr
    obtain ⟨t, n, k1, k2, k3⟩ := quiet h al hr
    have pl (a) : (s.note x r.1).plan a = s.plan a := by simp only [Seen.plan, k1]
    refine ⟨o, fun a => ((t a).1.trans (i.plan a)).trans (pl a).symm, fun a => ((t a).2.1.trans (i.entered a)).trans (k2 ▸ rfl),
      fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩ <;> simp only [k1, k2, pl, e3] at h1 h2 ⊢
    · have c : centre (s.note x r.1) r.2 a = centre s V a := by
        funext l
        simp only [centre, pl, k2, k3, n _ (i.orderly.sized a _ (Seen.plans_eq h1)).1]
      exact c ▸ ⟨(t a).2.2.trans (i.pending a h1 h2).1, (i.pending a h1 h2).2⟩
    · exact i.complete a h1 h2
  · simp only [midAnswer, flatAnswer, Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨U, -, rfl⟩ := hr
    obtain ⟨f1, f2⟩ := i.orderly.fresh a al.1
    have pa : (s.note (.start a π) ()).plan a = π := by simp [Seen.note, Seen.plan]
    have pl (b) (c : b ≠ a) : (s.note (.start a π) ()).plan b = s.plan b := by simp [Seen.note, Seen.plan, c]
    have ps (b) (c : b ≠ a) : (s.note (.start a π) ()).plans b = s.plans b := by simp [Seen.note, c]
    have en : (s.note (.start a π) ()).entered = s.entered := rfl
    refine ⟨o, fun b => ?_, fun b => ?_, fun b h1 h2 => ?_, fun b h1 h2 => ?_⟩ <;> by_cases c : b = a
    · subst c; simp only [update_self, pa]
    · simp only [update_of_ne c, pl b c]; exact i.plan b
    · subst c; simp only [update_self, en]; exact f1.symm
    · simp only [update_of_ne c]; exact i.entered b
    · subst c
      simp only [update_self, lawAfter, en]
      refine ⟨trivial, .inl ⟨by rw [show s.entered b = ∅ from f1, card_empty], rfl, funext fun l => ?_⟩⟩
      have m : (s.note (.start b π) ()).moves = s.moves := rfl
      simp only [centre, en, m, show s.entered b = ∅ from f1, show s.moves b = 0 from f2, sum_empty, zero_add]
    · simp only [update_of_ne c, lawAfter, en, pl b c, ps b c] at h1 h2 ⊢
      have e : centre (s.note (.start a π) ()) { V with tries := update V.tries a { plan := π, dither := U } } b = centre s V b := by
        funext l; simp only [centre, pl b c]; rfl
      exact e ▸ i.pending b h1 h2
    · subst c
      have := al.2.2.2.2.1
      simp only [en, pa] at h2
      rw [← h2, show s.entered b = ∅ from f1, card_empty] at this
      exact absurd p.sure_pos (by omega)
    · simp only [update_of_ne c, lawAfter, en, pl b c, ps b c] at h1 h2 ⊢
      exact i.complete b h1 h2
  · obtain ⟨y, e, hy⟩ := enter_shape hr
    have pl (b) : (s.note (.enter a j R u) r.1).plan b = s.plan b := rfl
    have ps : (s.note (.enter a j R u) r.1).plans = s.plans := rfl
    have ea : (s.note (.enter a j R u) r.1).entered a = insert j (s.entered a) := by simp [Seen.note]
    have en (b) (c : b ≠ a) : (s.note (.enter a j R u) r.1).entered b = s.entered b := by simp [Seen.note, c]
    have vp := i.plan a
    have ve := i.entered a
    dsimp only at vp ve
    refine ⟨o, fun b => ?_, fun b => ?_, fun b h1 h2 => ?_, fun b h1 h2 => ?_⟩ <;> by_cases c : b = a <;> dsimp only at *
    · subst c; simp only [e, update_self]; exact vp
    · simp only [e, update_of_ne c]; exact i.plan b
    · subst c; simp only [e, update_self, ea, ve]
    · simp only [e, update_of_ne c, en b c]; exact i.entered b
    · subst c
      have pe := i.pending b h1 fun c => al.2 (c ▸ al.1)
      rw [ea, pl] at h2
      rw [ve, vp] at hy
      refine ⟨by simp only [e, update_self]; exact (hy h2).trans pe.1, .inr ⟨by rw [ea]; exact card_pos.2 (insert_nonempty _ _), ?_⟩⟩
      rw [centre_enter (V := V) al.2 (by rw [e]), ea, card_insert_of_notMem al.2]
      simp only [lawAfter, update_self, ve, vp, if_neg h2, noise_eq]
      exact pe.2.step ok.dev_ge.1 ok.dev_ge.2 _
    · rw [en b c, pl] at h2
      have e' : centre (s.note (.enter a j R u) r.1) r.2 b = centre s V b := by
        funext l; simp only [centre, pl, en b c, e]; simp [Seen.note, c]
      simp only [lawAfter, update_of_ne c, en b c, e']
      simp only [e, update_of_ne c]
      exact i.pending b h1 h2
    · subst c
      rw [ea, pl] at h2
      simp only [lawAfter, update_self, ve, vp, if_pos h2]
      exact ⟨_, rfl, modq_wrap _ _⟩
    · rw [en b c, pl] at h2
      simp only [lawAfter, update_of_ne c]
      exact i.complete b h1 h2

end MoulinCores
