import Model.AR.FiA
import Model.AR.Twin
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P Q Q' : RProc K} {rid : Y}
  {ns ns' : Id → Y} {cts cts' : Id → K.CT}

theorem Core.fst {u ρ} (h : Core c s x P u ρ) (hr : P.round = 2) : ∃ ns cts, Fst c s x P ρ.rid ns cts := by
  have st := h.static
  have sh := h.shape
  cases h with
  | @first P₀ ns cts _ _ th _ _ _ _ _ _ _ ku _ _ _ _ _ _ e =>
    subst e
    exact ⟨ns, cts, st, rfl, th, ku.seen, ku.hrid, ku.rcpt, ku.len, ku.own, ku.hth, ku.new, fun _ _ => rfl, ku.rk_places, ku.rks⟩
  | storedK a _ _ _ _ _ _ _ e | storedR a _ _ _ _ _ _ e =>
    subst e; rcases a.shape with q | q | q <;> simp only [next] at hr <;> first | omega | (have := q.1; unfold lastRound at this; split at this <;> omega)
  | _ => rcases sh with q | q | q <;> first | cases q.2.1 | omega
structure Bk (c : Cx) (s : RWorld K) (x : SB K) (Q P : RProc K) (rid : Y) (ns : Id → Y) (cts : Id → K.CT) : Prop where
  fst : Fst c s x P rid ns cts
  eq : Q = { eraseP P with sk := Q.sk }
  core : ∃ u ρ, Core c s x P u ρ ∧ ρ.rid = rid ∧ P.round = 2
theorem two_bk (T : ∀ Q ∈ σ.two, ∃ P u ρ, Core c s x P u ρ ∧ P.round = 2 ∧ Q = { eraseP P with sk := Q.sk }) (h : Two σ Q rid) :
    ∃ P ns cts, Bk c s x Q P rid ns cts := by
  obtain ⟨P, u, ρ, a, b, e⟩ := T Q h.1
  obtain ⟨ns, cts, f⟩ := a.fst b
  have : ρ.rid = rid := by have q := h.2; rw [e] at q; exact Option.some.inj (f.hrid.symm.trans q)
  exact ⟨P, ns, cts, this ▸ f, e, u, ρ, a, this, b⟩
theorem Bk.eqs (h : Bk c s x Q P rid ns cts) : Q.hd = P.hd ∧ Q.name = P.name ∧ Q.i = P.i ∧ Q.p = P.p ∧ Q.pk = P.pk ∧ Q.rk = P.rk ∧
    Q.rid = P.rid := by rw [h.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Bk.trueKey (h : Bk c s x Q P rid ns cts) {r j} : TrueKey c.U x Q r j ↔ TrueKey c.U x P r j := by rw [h.eq]; exact Iff.rfl

theorem stored_ne (I : Inv0 c cur s x σ z) (st : Static c s x P) {j : Id} (hj : j ∈ others c.U P)
    (hk : j ∉ keyPlaces (c.U.par P.hd) P.i) (hc : (c.U.par P.hd).C j = false) (h : Fst c s x Q rid ns cts) (e1 : Q.hd = P.hd)
    {j' : Id} (hj' : j' ∈ keyPlaces (c.U.par Q.hd) Q.i) (hc' : (c.U.par Q.hd).C j' = false) : x.1.name (Q.pk j') ≠ x.1.name (P.pk j) := by
  intro e
  have so := I.sound
  have pl := fi_others.1 hj
  have kr : P.hd.kind = .reshare := by
    cases k : P.hd.kind with
    | keygen =>
      have k' : (c.U.par P.hd).kind = .keygen := k
      refine absurd ?_ hk
      unfold keyPlaces; rw [k']
      have := pl.1; unfold Par.places at this; rw [st.ok.N_nil (by rw [k']; decide) (fun p => by have := p.1; rw [k'] at this; cases this), List.append_nil] at this
      exact List.mem_filter.2 ⟨this, by simpa using pl.2⟩
    | batch => rw [e1] at hj'; unfold keyPlaces at hj'; rw [show (c.U.par P.hd).kind = .batch from k] at hj'; cases hj'
    | reshare => rfl
  have k' : (c.U.par P.hd).kind = .reshare := kr
  have oS : P.i ∈ (c.U.par P.hd).S ∧ j ∈ (c.U.par P.hd).S := by
    unfold keyPlaces at hk; rw [k'] at hk; dsimp only at hk; split at hk
    · rename_i o; exact ⟨o, (List.mem_append.1 pl.1).resolve_right hk⟩
    · exact absurd hj hk
  have il := st.ok.S_old _ oS.1
  have pp : P.p = (P.hd.desc, ⟨P.i.val, il⟩) := by rw [st.party]; unfold partyAt; rw [dif_pos il]
  obtain ⟨d, d1, _, _, _, _, d5⟩ := (twIte.1 st.load).1 ⟨by rw [kr]; decide, il⟩
  obtain ⟨P₀, ρ, _, a1, a2, a3, ⟨Q₀, b1, _, b3, _, b5, b6, _, b8, _⟩, a5, _, _, _, _, a6, _⟩ := (I.disk _ d d1).resolve_left fun q => by
    have := st.slot.2; rw [show _ = true from q.1] at this; cases this
  have sy := I.says a1
  obtain ⟨P₁, ns₁, cts₁, bk⟩ := two_bk I.two (⟨b1, b6.trans sy.rid.1⟩ : Two σ Q₀ ρ.rid)
  obtain ⟨g1, _, g3, _, g5, _⟩ := bk.eqs
  obtain ⟨j0, h0, rfl⟩ := List.mem_map.1 oS.2
  have lt : j0.val < (c.U.com P.hd.desc).N := st.admit.2.1 j0 ((W_pre _).subset h0)
  have bad : (c.U.com P.hd.desc).bad j0 = false := (show (c.U.par P.hd).C (oldId j0) = _ from dif_pos j0.isLt).symm.trans hc
  have nj : j0 ≠ P.p.2 := fun q => pl.2 (by rw [q, pp]; rfl)
  have ne : P.hd.desc ≠ P.hd.newDesc := fun q => by
    have := st.admit.2.2.2; rw [kr] at this; have := this.2.1; rw [q] at this; exact Nat.lt_irrefl _ this
  obtain ⟨_, _, _, cx, _, ⟨tk, t1, t2⟩, _, _, _, t3⟩ := h.shape I.base.sof hj' hc'
  rw [e1, kr, if_neg (by decide)] at t2
  have s0 := sy.static
  have mem : j0 ∈ (c.U.com P.hd.desc).parties := List.mem_filter.2 ⟨List.mem_finRange _, by simpa using lt⟩
  rcases a1.shape with q | q | ⟨_, _, nb, _, no, _⟩
  · omega
  · exact q.2.2.1 a2
  have fin : ∀ j₁ ∈ keyPlaces (c.U.par P₀.hd) P₀.i, (c.U.par P₀.hd).C j₁ = false → d.pk (oldId j0) = P₀.pk j₁ →
      P₀.hd.kind = .keygen ∨ P₀.hd.newDesc = P.hd.desc → False := fun j₁ m1 m2 m3 m4 => by
    rw [← b3, ← b5, g1, g3] at m1; rw [← b3, g1] at m2
    obtain ⟨_, _, _, cx', _, ⟨tk', u1, u2⟩, _, _, _, u3⟩ := bk.fst.shape I.base.sof m1 m2
    rw [d5 _ hk, m3, ← b8, g5, u3, t3] at e
    injection e with _ _ _ _ ec
    rw [t2, u2] at ec
    rw [← b3, g1] at m4
    rcases m4 with m4 | m4
    · rw [if_pos m4] at ec; cases ec
    · split at ec
      · cases ec
      · cases ec
        have := (PCall.task.inj (t1.inj so u1)).1
        exact ne (by rw [← m4, ← this, e1])
  cases k0 : P₀.hd.kind with
  | batch => exact nb k0
  | keygen =>
    have ad := s0.admit.2.2.2; rw [k0] at ad
    have ed : P₀.hd.desc = P.hd.desc := by rw [← ad.1, a5, pp]
    have ei := s0.idx; rw [k0, if_neg (fun q => by cases q.1), a5] at ei
    refine fin (oldId j0) ?_ ?_ (by rw [a6, k0]; rfl) (.inl k0)
    · unfold keyPlaces; rw [show (c.U.par P₀.hd).kind = .keygen from k0]
      refine List.mem_filter.2 ⟨List.mem_map_of_mem (by rw [W_all (by rw [k0]; decide), ad.2.1, ed]; exact mem), ?_⟩
      rw [ei]; simpa using fun q => nj (Fin.ext (congrArg (fun t : Id => t.val) q))
    · rw [← bad, ← ed]; exact dif_pos j0.isLt
  | reshare =>
    have big : ¬ P₀.i.val < 128 := fun q => no ⟨by rw [k0]; decide, q⟩
    have ei := s0.idx
    have en : P₀.p.1 = P₀.hd.newDesc := byContradiction fun q => by
      rw [if_neg fun w => q w.2] at ei; rw [ei] at big; exact big P₀.p.2.isLt
    rw [if_pos ⟨k0, en⟩, a5] at ei
    have ed : P₀.hd.newDesc = P.hd.desc := by rw [← en, a5, pp]
    have ea : oldId j0 + 128 = newId j0 := Fin.ext (by have := j0.isLt; simp [oldId, newId, Fin.add_def]; omega)
    refine fin (newId j0) ?_ ?_ (by rw [a6, k0, ← ea]; rfl) (.inr ed)
    · unfold keyPlaces; rw [show (c.U.par P₀.hd).kind = .reshare from k0]; dsimp only
      rw [if_neg fun q => big (s0.ok.S_old _ q)]
      refine List.mem_filter.2 ⟨List.mem_append_right _ ?_, ?_⟩
      · show _ ∈ ite _ _ _; rw [if_pos k0, ed]; exact List.mem_map_of_mem mem
      · rw [ei]; simpa using fun q => nj (Fin.ext (by have := congrArg (fun t : Id => t.val) q; simpa [newId] using this))
    · have q : ¬ (newId j0).val < 128 := by simp [newId]
      have w : (c.U.par P₀.hd).C (newId j0) = (c.U.com P₀.hd.newDesc).bad ⟨(newId j0).val - 128, by have := (newId j0).isLt; omega⟩ := dif_neg q
      have v : (⟨(newId j0).val - 128, by have := (newId j0).isLt; omega⟩ : Fin 128) = j0 := Fin.ext (by simp [newId])
      rw [w, v, ed]; exact bad

theorem shared_true (I : Inv0 c cur s x σ z) (h : Two σ Q rid) (h' : Two σ Q' rid) (hj : Q'.i ∈ others c.U Q)
    (e : x.1.name (Q.pk Q'.i) = x.1.name (Q'.pk Q.i)) : (rid, x.1.name (Q.pk Q'.i)) ∉ σ.alts := by
  obtain ⟨P, ns, cts, b⟩ := two_bk I.two h; obtain ⟨P', ns', cts', b'⟩ := two_bk I.two h'
  obtain ⟨e1, _, e3, _, e5, _⟩ := b.eqs; obtain ⟨f1, _, f3, _, f5, _⟩ := b'.eqs
  have eh := (b.fst.same I.sound b'.fst).1
  have hc : (c.U.par Q.hd).C Q'.i = false := by rw [e1, f3, ← eh]; exact b'.fst.st.hon
  intro m
  obtain ⟨k, nt⟩ := (I.alts.2.2 Q rid h _ hj hc).1 m
  rw [e1, e3, f3] at k; rw [e1, f3] at hc; rw [e5, f5, e3, f3] at e; rw [b.trueKey, f3] at nt
  have ne := (fi_others.1 (fi_key_others b.fst.st.ok k)).2
  rcases b.fst.one_key I.base.sof b'.fst k hc (by rw [eh]; exact fi_key_symm b.fst.st.ok b.fst.st.place k ne) (by rw [eh]; exact b.fst.st.hon)
    e.symm with q | q
  · exact ne q.1
  · exact nt q

end E2E.AR
