import Glaze.Game.Proof.Keys.NamesInv
import MoulinUnaided.Proof.EngineWire.MidMove
/-! # Names: the list of nonces keeps the invariant -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.PoolNames
open Common Common.Channels Moulin.Engine Classical Finset Function
open Glaze.Game.OnWire (limits desk)
variable {G : Setup} {F : Face G} {Φ : Suite G} {s : Crs G} {ρ : Rules G}

/-- One commitment of a run. -/
theorem wp_vow (n : Name G) (e : Echo) (i : Moulin.Engine.Party G) (u : Base Φ) (p : Pending u.2) :
    Wp (lowly s ρ) (if i ∈ e.pieces n.1 then (fun y => [y.1.val, (Φ.enc.symm y.2).val]) <$> prim (F := F) (Γ := Φ) (.toss (.commit (n, e) i))
      else pure [0, 0]) u fun y u' => u'.1 = u.1 ∧ Calm (fun _ => False) (· = ((n, e), i)) u.2 u'.2 ∧ (∃ a b, y = [a, b]) ∧
        (i ∈ e.pieces n.1 → u.2.vowed ((n, e), i) = none → i ∈ Φ.plan.late (n, e) →
          ∃ c, u'.2.vowed ((n, e), i) = some (c, none) ∧ y = [c.1.val, (Φ.enc.symm c.2).val]) := by
  split_ifs with q
  · exact .map (wp_toss.mono fun _ _ h => ⟨h.1, (calm_commit p h.2).1, ⟨_, _, rfl⟩, fun _ a b => ⟨_, (calm_commit (ex := fun _ => False) p h.2).2 a b, rfl⟩⟩)
  · exact .pure ⟨rfl, .refl p, ⟨_, _, rfl⟩, fun c => absurd c q⟩
theorem Inv.begin {N : ℕ → Option (Nonces G)} {L : ℕ → List ℕ} {l : List (Moulin.Engine.Run G)} {z z' : Tosses.State Φ.plan} {b : Notice G}
    {a : Moulin.Engine.Run G} {c : ℕ} {ns x} (hG : G.Ok) (I : Inv s ρ N L l z b) (e : l[c]? = some a) (n : N c = none) (own : ns a.party = .inl c)
    (h : Calm (fun _ => False) (fun y => ∃ e, y = (((a.dg.1, ns), e), a.party)) z z')
    (v : a.Leads → ∃ y, z'.vowed (third Φ a.dg.1 ns, a.party) = some (y, none) ∧ Φ.entry x .three = y) :
    Inv s ρ (update N c (some ns)) (update L c x) l z' (b.1, update b.2 c ns) := by
  refine ⟨fun c' a' e' => ?_, I.len, I.cap, fun c' le => ?_, h.pending, fun t ns' e' i w => ?_⟩
  · have R := I.runs c' a' e'
    by_cases q : c' = c
    · subst q
      cases e.symm.trans e'
      have nil : a.dg.2 = [] := by_contra fun ne => by obtain ⟨_, w, -⟩ := R.named ne; rw [n] at w; cases w
      refine ⟨R.ok, R.batch, fun ne => absurd nil ne, fun ns' w => ?_, R.view, fun lead => ?_⟩
      · rw [update_self] at w; cases w; exact ⟨own, update_self ..⟩
      · rw [update_self, update_self]
        have st := R.stand lead
        rw [n] at st
        rcases st with ⟨e, k, h1, h2, h3, h4, h5, -⟩ | ⟨_, _, _, _, -, -, h3, -⟩ | ⟨_, _, _, _, _, -, -, h3, -⟩ | ⟨h1, h2⟩
        · refine .early e k h1 h2 h3 h4 h5 fun ns' w => ?_
          cases w
          rw [nil]; exact v lead
        · cases h3
        · cases h3
        · exact .over h1 fun k => ⟨h.valid (h2 k).1, (h2 k).2⟩
    · refine ⟨R.ok, R.batch, by rw [update_of_ne q]; exact R.named, fun ns' w => ?_, R.view, fun lead => ?_⟩
      · rw [update_of_ne q] at w
        exact ⟨(R.nonce ns' w).1, (update_of_ne q ..).trans (R.nonce ns' w).2⟩
      · rw [update_of_ne q, update_of_ne q]
        exact (R.stand lead).calm hG R.ok lead h fun _ _ => id
  · exact (update_of_ne (fun q => by subst q; exact absurd (List.getElem?_eq_some_iff.1 e).1 (not_lt.2 le)) ..).trans (I.fresh c' le)
  · rcases h.new _ w with w | ⟨_, w⟩
    · obtain ⟨c', a', h1, h2, h3, h4⟩ := I.vowed t ns' e' i w
      exact ⟨c', a', h1, h2, h3, (update_of_ne (fun q => by rw [q, n] at h4; cases h4) ..).trans h4⟩
    · cases w
      exact ⟨c, a, e, rfl, rfl, update_self ..⟩
theorem moves_begin (hG : G.Ok) (c ns) : Moves (F := F) (Φ := Φ) s ρ (.begin c ns) := fun D u b I => by
  refine Wp.bind (p := op .look) (wp_look.mono ?_)
  rintro _ u' ⟨rfl, e⟩
  subst u'
  have stay : Wp (lowly s ρ) (pure (none, D) : Code F Φ _) u (After' (F := F) s ρ (.begin c ns) u b) := .pure ⟨I, fun _ => id, fun _ _ => id, trivial⟩
  rw [List.getElem?_map]
  rcases r₀ : u.1.runs[c]? with _ | a
  · exact stay
  dsimp only [Option.map]
  split_ifs with h
  swap
  · exact stay
  have new (e) : u.2.vowed (((a.dg.1, ns), e), a.party) = none := by_contra fun w => by
    obtain ⟨c', a', h1, h2, -, h4⟩ := I.vowed _ _ _ _ w
    obtain rfl : c' = c := Sum.inl.inj ((h2 ▸ ((I.runs c' a' h1).nonce ns h4).1).symm.trans h.2.1)
    rw [h.1] at h4; cases h4
  rw [bind_map_left]
  simp only [List.mapM_cons, List.mapM_nil]
  refine .bind (.bind ((wp_vow (a.dg.1, ns) .one a.party u I.pending).mono ?_))
  rintro _ u₁ ⟨e₁, c₁, ⟨_, _, rfl⟩, -⟩
  refine .bind (.bind ((wp_vow (a.dg.1, ns) .two a.party u₁ c₁.pending).mono ?_))
  rintro _ u₂ ⟨e₂, c₂, ⟨_, _, rfl⟩, -⟩
  refine .bind (.bind ((wp_vow (a.dg.1, ns) .three a.party u₂ c₂.pending).mono ?_))
  rintro y₃ u₃ ⟨e₃, c₃, ⟨_, _, k₃⟩, v₃⟩
  refine .bind (.bind ((wp_vow (a.dg.1, ns) .four a.party u₃ c₃.pending).mono ?_))
  rintro _ u₄ ⟨e₄, c₄, ⟨_, _, rfl⟩, -⟩
  have up {e} {z z' : Tosses.State Φ.plan} (k : Calm (fun _ => False) (· = (((a.dg.1, ns), e), a.party)) z z') :
      Calm (fun _ => False) (fun y => ∃ e, y = (((a.dg.1, ns), e), a.party)) z z' := k.mono (fun _ => id) fun _ q => ⟨e, q⟩
  have all := (((up c₁).trans (up c₂)).trans (up c₃)).trans (up c₄)
  have same : u₄.1 = u.1 := e₄.trans (e₃.trans (e₂.trans e₁))
  refine ⟨?_, fun _ => all.valid, fun _ _ => same ▸ id, trivial⟩
  rw [same]
  refine I.begin hG r₀ h.1 h.2.1 all fun lead => ?_
  have late := late_third (Φ := Φ) hG (I.runs c a r₀).ok lead ns
  obtain ⟨y, w, rfl⟩ := v₃ (mem_sdiff.1 (head_mem lead)).1 (by_contra fun w => by
    rcases c₂.new _ w with w | w
    · rcases c₁.new _ w with w | w
      exacts [w (new _), nomatch w]
    · cases w) (by erw [late]; exact mem_singleton_self _)
  exact ⟨y, (c₄.stable _ _ late (by erw [w]; nofun) False.elim).1.trans w, entry_pair _ _ _ rfl rfl⟩

end MoulinUnaided.EngineWire.PoolNames
