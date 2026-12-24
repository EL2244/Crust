import Refine.MoulinHelped.Join.Tie
open Common MoulinHelped
/-! # A win on the code is the event of the game -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop}
  {Signs : Phases G} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {u : Fin 2 → Fin 64 → Fin 256}

theorem fixed_ev {Q α : Type} {R : Q → Type} (g : (q : Q) → R q) {p : Prog Q R α} (hp : NoDraw p) :
    Common.fixed g p = PMF.pure (Tables.valueOf g p) := by
  induction hp with
  | ret a => rfl
  | ask q k _ ih => exact ih _
theorem pure_inj' {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  have : a ∈ (PMF.pure b).support := h ▸ (PMF.mem_support_pure_iff a a).2 rfl
  exact (PMF.mem_support_pure_iff b a).1 this
theorem digest_noDraw (pk : PK) (m : Bytes) : NoDraw (digest MoulinHelped.hash pk m) :=
  (NoDraw.call' _).bind fun _ => (NoDraw.call' _).bind fun _ => .ret _
theorem verify_noDraw (pk : PK) (m : Bytes) (σ : Sig) : NoDraw (verify MoulinHelped.hash pk m σ) := by
  unfold verify recompute
  exact ((digest_noDraw pk m).bind fun _ => (NoDraw.call' _).bind fun _ => .ret _).bind fun _ => (NoDraw.call' _).bind fun _ => .ret _

/-- A stored share has one reading. -/
theorem ShareIs.unique {sh j key key' y y' x x'} (h : ShareIs (G := G) X sh j key y x) (h' : ShareIs (G := G) X sh j key' y' x') :
    key.committee = key'.committee ∧ key.rho = key'.rho ∧ key.t = key'.t ∧ x.share = x'.share := by
  refine ⟨h.home.symm.trans h'.home, h.shared.2.2.1.1.symm.trans h'.shared.2.2.1.1, ?_, ?_⟩
  · have := h.shared.2.2.2.1.symm.trans h'.shared.2.2.2.1
    exact funext fun i => ZMod.val_injective _ (congrFun (List.ofFn_injective this) i)
  · rw [h.rest, h'.rest]
    have p := List.map_inj_left.1 (h.modP.symm.trans h'.modP)
    have q := List.map_inj_left.1 (h.modQ.symm.trans h'.modQ)
    funext i
    simp only [MoulinMajority.cut]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs with c <;> try rfl
    exacts [ZMod.val_injective _ (p i (List.mem_range.2 c)), ZMod.val_injective _ (q i (List.mem_range.2 c))]
theorem ShareIs.renumber {sh j key y x} (h : ShareIs (G := G) X sh j key y x) {key' : KeyInfo} (a : key'.committee = key.committee)
    (b : key'.rho = key.rho) (c : key'.t = key.t) : ShareIs (G := G) X sh j key' y x := by
  obtain ⟨_, _, _, _, _⟩ := key; obtain ⟨_, _, _, _, _⟩ := key'
  cases a; cases b; cases c
  exact ⟨h.shared, h.key', h.home, h.index, h.modP, h.modQ, h.rest, h.keys, h.sized⟩
variable (T : Tied k X Ready Signs n w t s)
include T
/-- The records at the place of a share. -/
theorem Tied.at {i : ℕ} {x} (h : w.shares[i]? = some x) : ∃ y v, s.1.1.stored[i]? = some y ∧ s.1.2.2.2.stored[i]? = some v ∧
    (x, y, v) ∈ w.shares.zip (s.1.1.stored.zip s.1.2.2.2.stored) := by
  have hi := (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨y, hy⟩ : ∃ y, s.1.1.stored[i]? = some y := ⟨_, List.getElem?_eq_getElem (T.lengths.1 ▸ hi)⟩
  obtain ⟨v, hv⟩ : ∃ v, s.1.2.2.2.stored[i]? = some v := ⟨_, List.getElem?_eq_getElem (T.lengths.2 ▸ hi)⟩
  exact ⟨y, v, hy, hv, List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, h, hy, hv])⟩
/-- The share at the place of a record. -/
theorem Tied.of_rec {i : ℕ} {v} (h : s.1.2.2.2.stored[i]? = some v) : ∃ x y, w.shares[i]? = some x ∧
    (x, y, v) ∈ w.shares.zip (s.1.1.stored.zip s.1.2.2.2.stored) := by
  have hi := (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨x, hx⟩ : ∃ x, w.shares[i]? = some x := ⟨_, List.getElem?_eq_getElem (T.lengths.2 ▸ hi)⟩
  obtain ⟨y, v', -, hv, m⟩ := T.at hx
  cases h.symm.trans hv
  exact ⟨x, y, hx, m⟩
theorem Tied.reads {x y v key sh} (m : (x, y, v) ∈ w.shares.zip (s.1.1.stored.zip s.1.2.2.2.stored)) (r : World.Reads X x key sh) :
    key.committee = v.2.1.committee ∧ key.rho = v.2.1.rho ∧ key.t = v.2.1.t ∧ sh = v.2.2 := by
  obtain ⟨_, _, h, rfl⟩ := r
  obtain ⟨_, _, _, -, h', e, -⟩ := (T.stores _ m).reads
  exact (h.unique h').imp_right (.imp_right (.imp_right (·.trans e)))
theorem Tied.reading {x y v} (m : (x, y, v) ∈ w.shares.zip (s.1.1.stored.zip s.1.2.2.2.stored)) : World.Reads X x v.2.1 v.2.2 :=
  let ⟨d, _, z, _, h, e, _⟩ := (T.stores _ m).reads; ⟨d, z, h, e⟩

theorem tied_won (b : Bool) (a : Win) (h : w.Won X b a) : Tables.valueOf X.ora (adversaryWins b a s.1.2.2.2) = true := by
  rcases a with ⟨no, m, σ⟩ | ⟨no, z⟩ | ⟨no, z⟩ | ⟨no, z⟩ <;> obtain ⟨x, hx, key, sh, r, h⟩ := h <;>
    obtain ⟨y, ⟨j, key', sh'⟩, -, hv, mem⟩ := T.at hx <;> obtain ⟨-, e1, e2, e3⟩ := T.reads mem r <;> dsimp only at e1 e2 e3
  · have pk : key.pk (X.ora (.a key.rho)) = key'.pk (X.ora (.a key'.rho)) := by unfold KeyInfo.pk; rw [e1, e2]
    obtain ⟨ok, none⟩ := h
    dsimp only at ok none
    rw [pk, fixed_ev _ (verify_noDraw ..)] at ok
    simp only [adversaryWins, hv, Option.elim, ev_bind, ev_pure', decide_eq_true_eq]
    refine ⟨(pure_inj' ok).mpr trivial, fun y hy hof hs => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨hl, hi'⟩ := List.getElem?_eq_some_iff.1 hi
    have hl' : i < w.signed.length := T.started.length_eq ▸ hl
    obtain ⟨s1, s2, s3, -, z, hz, kz, ⟨yz, vz, mz, rfl⟩, s4, s5⟩ :=
      (show Started X w s (w.signed.get ⟨i, hl'⟩) y from hi' ▸ (List.forall₂_iff_get.1 T.started).2 i hl' hl)
    have := none _ (List.get_mem _ ⟨i, hl'⟩) z hz (by
      obtain ⟨I, hI, o⟩ := (T.stores _ mz).origin
      obtain ⟨I', hI', o'⟩ := (T.stores _ mem).origin
      dsimp only at hI hI' o o'
      rw [← s4, hof] at hI
      cases Option.some.inj (hI.symm.trans hI')
      exact o.symm.trans o') fun j hj => by
        obtain ⟨r, hr, ne, er⟩ := s3
        have : (∀ r ∈ y.2.1.past.head?, r.request.1 = []) ∨ ∃ e ∈ w.signed, e.1.party = j ∧ OpensOn y.2.1 e.2 := by
          rcases hs j (s2 ▸ hj) with ⟨τ, hτ, rfl, e⟩ | u
          · exact e ▸ T.tags τ hτ
          · obtain ⟨⟨_, _⟩, u, ⟨⟩⟩ := List.mem_map.1 u
            exact T.extra.marks _ u
        rcases this with d | ⟨e', he', p, r', hr', -, er'⟩
        · exact absurd (d r hr) ne
        · cases Option.some.inj (hr.symm.trans hr')
          exact ⟨e', he', p, er'.trans er.symm⟩
    cases b
    · exact s1 ▸ this
    · have := this vz.2.1 vz.2.2 (T.reading mz)
      rw [fixed_ev _ (digest_noDraw ..), fixed_ev _ (digest_noDraw ..), pk, ← s1, ← s5] at this
      exact fun e => this (congrArg PMF.pure e)
  · simp only [adversaryWins, hv, Option.elim, ev_map', decide_eq_true_eq]
    rw [e1, e2] at h; exact h
  · exact decide_eq_true ⟨_, hv, e3 ▸ h⟩
  · exact decide_eq_true ⟨_, hv, e3 ▸ h⟩

omit T in
theorem ev_mapM {α β : Type} (f : α → Box.X β) : ∀ l : List α, Tables.valueOf X.ora (l.mapM f) = l.map fun a => Tables.valueOf X.ora (f a)
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, ev_bind, ev_bind, ev_mapM f l]; rfl
theorem tied_broken (h : w.Broken X ()) : Tables.valueOf X.ora (inconsistent () s.1.2.2.2) = true := by
  obtain ⟨root, h⟩ := h
  simp only [inconsistent, ev_bind, ev_pure', ev_mapM, decide_eq_true_eq]
  by_contra c
  push Not at c
  obtain ⟨z, hz⟩ := c ((s.1.2.2.2.stored.reverse[root]?).elim 0 (·.2.1.keyNo))
  refine h ⟨z, fun i hi x hx hr => ?_⟩
  obtain ⟨v, hv, rep⟩ := T.reported i hi
  have li := (List.getElem?_eq_some_iff.1 hv).1
  rw [List.length_reverse] at li
  rw [Option.mem_def, List.getElem?_reverse li] at hv
  rw [Option.mem_def, List.getElem?_reverse (T.lengths.2 ▸ li), ← T.lengths.2] at hx
  obtain ⟨y, v', -, hv', mem⟩ := T.at hx
  cases hv.symm.trans hv'
  obtain ⟨v₀, h₀, o⟩ := (T.stores _ mem).root
  obtain ⟨a1, a2, a3, cc, a4, a6, a5⟩ := hz (v.2.1, X.ora (.a v.2.1.rho)) (List.mem_map.2 ⟨_, rep, by rw [ev_map']; rfl⟩)
    (by dsimp only at h₀ o ⊢; rw [← hr, h₀]; exact o.symm)
  have S := T.stores _ mem
  refine ⟨v.2.1, v.2.2, T.reading mem, a1, a2, a3, cc, a4, a6, ?_, fun j hj => ?_⟩
  · obtain ⟨_, _, _, -, sh, -⟩ := S.reads
    have own := a5 x.party (mem_sdiff.2 ⟨sh.home ▸ mem_filter.2 ⟨mem_univ _, rfl⟩, S.party.2.2.2⟩)
    have mv : v ∈ s.1.2.2.2.stored := List.mem_of_getElem? hv
    by_contra ne
    obtain ⟨i₁, h₁, e₁⟩ := List.getElem_of_mem mv
    obtain ⟨i₂, h₂, e₂⟩ := List.getElem_of_mem own
    have P := List.pairwise_iff_getElem.1 T.single
    rcases lt_trichotomy i₁ i₂ with lt | rfl | lt
    · exact P i₁ i₂ h₁ h₂ lt (by rw [e₁, e₂]; exact S.party.2.1) (by rw [e₁, e₂])
    · exact ne (congrArg (·.2.2) (e₁.symm.trans e₂))
    · exact P i₂ i₁ h₂ h₁ lt (by rw [e₁, e₂]; exact S.party.2.1.symm) (by rw [e₁, e₂])
  · obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 (a5 j hj)
    obtain ⟨x', y', hx', mem'⟩ := T.of_rec hi'
    obtain ⟨I, b1, b2⟩ := S.madeBy
    obtain ⟨I', b1', b2'⟩ := (T.stores _ mem').madeBy
    cases Option.some.inj (b1.symm.trans b1')
    exact ⟨x', List.mem_of_getElem? hx', (T.stores _ mem').party.2.1.symm, b2'.symm.trans b2, T.reading mem'⟩
end Refine.Helped
