import Model.AB.TrA
/-! Forms of the target, and stored keys. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

variable {c : Cx} {h : VHA} {s : S1} {σ : SE} {z : c.Z} {τ : Tb} (A : At c h s σ z τ)
attribute [local irreducible] tab
open PB.Tr (tab_len tab_getD vadd_p vadd_q short_true longQ_true ext_getD)
theorem kindOf_key {m : Nat} (e : Kind.keygen = kindOf m) : m = 0 := by
  unfold kindOf at e; split at e
  · assumption
  · cases e
theorem stored_key (k : FKey) (w : Nat → Int) {a : Sec} (ha : ∀ n, n < 5504 → a.p n = 0) (d : Vec) :
    (stored .keygen (a.add (hidK k w)) d).sec = kap k (shiftOf a.q d) := by
  unfold stored; rw [if_pos rfl]
  refine PB.Tr.Sec.ext' (fun n => ?_) fun n => ?_
  · show (tab 3968 _).getD n 0 = (hk k).p n + 0
    rw [tab_getD]; split
    · rename_i l; show a.p n + (if n < 3968 then _ else _) = _; rw [ha n (by omega), if_pos l]; grind
    · rename_i l; rw [PB.Alg.hk_p_out k l]; grind
  · show (tab 1792 _).getD n 0 = (if n < 1792 then _ else _) + (if n < 1792 then (if n < 3840 then _ else _) else _)
    rw [tab_getD]; split
    · show a.q n + (if n < 3840 then _ else _) + _ = _; rw [if_pos (by omega), if_pos (by omega)]; grind
    · grind
include A
theorem At.target {n i cs} {r : VS} (hn : n ∈ σ.lin) (e : s.runs[n]? = some r) (k : r.1.R.kind = .keygen) (x : r.1.cs.isSome)
    (p : (flat h).Passed n i cs) : σ.ix n = some 0 ∧ Shr c.k σ z 0 r ∧ s.v.out n i = tru c.k z 0 i := by
  have nr : r.1.R.kind ≠ .reshare := by rw [k]; decide
  have nb : r.1.R.kind ≠ .batch := by rw [k]; decide
  have := (A.r.has n hn r e).2.1 x
  rw [if_neg nb] at this
  obtain ⟨m, ix⟩ := Option.isSome_iff_exists.1 this
  obtain ⟨-, ⟨r', e', sh⟩, -⟩ := A.r.ix n m ix
  rw [e] at e'; cases e'
  obtain rfl := kindOf_key (k.symm.trans sh.kind)
  obtain ⟨-, l, -, o⟩ := A.out e nr p
  have := sh.O i l
  rw [upS, if_neg nr] at this
  exact ⟨ix, sh, by rw [o, outV, if_neg nr, ((A.base.run n r e).low i).2.2 nb, PB.Ra.add_zero', this]⟩
/-- A form on the line: the target, or a batch. -/
theorem At.where {n i w} (hn : n ∈ σ.lin) (hw : WL c (flat h) n i w) : ∃ r, s.runs[n]? = some r ∧ i ∈ r.1.R.S ∧ match w with
    | .seed | .tz .. | .tee _ => σ.ix n = some 0 ∧ Shr c.k σ z 0 r ∧ s.v.out n i = tru c.k z 0 i
    | _ => ∃ b c0 B V, σ.blk n = some b ∧ Bat c.E c.k σ z n b r c0 B V := by
  obtain ⟨g', R', r, cs, -, e, ws, -, ps, lf, -, mem, x⟩ := A.elim hw
  have kd : r.1.R.kind = R'.kind := by rw [ws.1]; rfl
  have k := PB.Tr.kind_of_legal lf
  have bt : R'.kind = .batch → ∃ b c0 B V, σ.blk n = some b ∧ Bat c.E c.k σ z n b r c0 B V := fun y => by
    have := (A.r.has n hn r e).2.1 (by rw [x]; rfl)
    rw [if_pos (kd.trans y)] at this
    obtain ⟨b, bk⟩ := Option.isSome_iff_exists.1 this
    obtain ⟨-, ⟨r', c0, B, V, e', hB⟩, -⟩ := A.r.blk n b bk
    rw [e] at e'; cases e'; exact ⟨b, c0, B, V, bk, hB⟩
  refine ⟨r, e, mem, ?_⟩
  cases w <;> first | exact bt k | exact A.target hn e (kd.trans k) (by rw [x]; rfl) ps
/-- Entries of the target. -/
theorem At.fitK {n : Nat} {r : VS} (e : s.runs[n]? = some r) (sh : Shr c.k σ z 0 r) : ∃ (a : Sec) (w0 : Nat → Int),
    FitS r.1.R.f olds (tru c.k z 0) (a.add (hidK c.k w0)) ∧ (∀ n, n < 5504 → a.p n = 0) ∧ a.p 5504 = 1 ∧ a.p 5505 = 1 ∧
    (∀ n, n < 12 → a.p (5506 + n) = (c.k.sd n : FP)) ∧ a.q = σ.vq ∧ ∀ (H : List Id) w (v : Id → Vec), (∀ i ∈ H, (flat h).Formed n i w (v i)) →
      w.flat → (∀ o x y, form c.E o x w = form c.E o y w) → ∀ u, let y := vadd (form c.E a .zero w) (form c.E (hidK c.k w0) .zero w)
      Fit ptP r.1.R.f H (fun i => (v i).p.getD u 0) (y.p.getD u 0) ∧ Fit ptQ r.1.R.f H (fun i => (v i).q.getD u 0) (y.q.getD u 0) := by
  obtain ⟨a, fa, a1, a2, a3, a4, a5⟩ := sh.key rfl
  refine ⟨a, _, fa, a1, a2, a3, a4, a5, fun H w v f hf nk u => ?_⟩
  have nr : r.1.R.kind ≠ .reshare := by rw [sh.kind]; decide
  have := A.fits e (PB.Tr.FitS.congr fa fun i hi => by have := sh.O i (by simpa [olds] using hi); rwa [upS, if_neg nr] at this)
    (PB.Tr.fitS_nil _ _) f hf (fun _ _ _ o => nk o _ _) u
  rwa [nk _ _ (Sec.zero.add .zero), PB.form_add _ _ _ _ _ _ hf] at this
theorem At.rho {n i ρ d} (hn : n ∈ σ.lin) (hw : WL c (flat h) n i (.tz ρ d)) : ρ = c.k.rho := by
  obtain ⟨r', e', -, -, sh, -⟩ := A.where hn hw
  obtain ⟨g', R', r, cs, le, e, ws, hR, -, ⟨-, ⟨v, sd, al, op, rfl⟩, -⟩, -⟩ := A.elim hw
  rw [e] at e'; cases e'
  obtain ⟨a, w0, -, -, -, -, a4, -, ft⟩ := A.fitK e sh
  have ef : r'.1.R.f = R'.f := by rw [ws.1]; rfl
  obtain ⟨l, x⟩ := short_true hR (fun u => ef ▸ (ft _ .seed v (fun i hi => le.formed (al i hi)) rfl (fun _ _ _ => rfl) u).1) op
  unfold FKey.rho
  congr 1
  refine ext_getD 0 (by rw [l, tab_len]) fun u hu => ?_
  rw [l] at hu
  rw [x u hu, PB.hid_seed, vadd_p (by rw [(PB.form_len c.E a .zero .seed nofun).1]; exact hu) (by rw [tab_len]; exact hu)]
  have : (form c.E a .zero .seed).p = tab 12 fun n => a.p (5506 + n) := rfl
  rw [this, tab_getD, tab_getD, tab_getD, if_pos hu, if_pos hu, if_pos hu, a4 u hu]; grind
theorem At.tz {n i ρ d} (hn : n ∈ σ.lin) (hw : WL c (flat h) n i (.tz ρ d)) :
    ρ = c.k.rho ∧ ∀ n' ∈ σ.lin, ∀ i' ρ' d' v, (flat h).Formed n' i' (.tz ρ' d') v → d' = d := by
  refine ⟨A.rho hn hw, fun n' hn' i' ρ' d' v f => ?_⟩
  obtain ⟨_, -, -, ix, -⟩ := A.where hn hw
  obtain ⟨_, -, -, ix', -⟩ := A.where hn' (.inr ⟨v, f⟩)
  obtain rfl := (A.r.ix n 0 ix).2.2 n' ix'
  rcases hw with ⟨-, -, -, R1, cs1, -, -, -, -, u⟩ | ⟨v0, f0⟩
  · exact u i' ρ' d' v f
  · exact A.hs.tz1 _ _ _ _ _ _ _ _ _ f0 f
theorem At.tee {n i V} (hn : n ∈ σ.lin) (hw : Legal c.E (flat h) c.cap (.form n i (.tee V))) :
    TieOk (.tie V) ∧ ∀ n' ∈ σ.lin, ∀ i' V' v, (flat h).Formed n' i' (.tee V') v → V' = V := by
  obtain ⟨_, -, -, ix, -⟩ := A.where hn (.inl hw)
  obtain ⟨-, -, -, R, cs, -, -, -, tk, u⟩ := hw
  refine ⟨tk, fun n' hn' i' V' v f => ?_⟩
  obtain ⟨_, -, -, ix', -⟩ := A.where hn' (.inr ⟨v, f⟩)
  obtain rfl := (A.r.ix n 0 ix).2.2 n' ix'
  exact u i' V' v f
theorem At.store {n i p k' d m} {r : VS} (e : s.runs[n]? = some r) (ix : σ.ix n = some m) (l : Legal c.E (flat h) c.cap (.store n i p k' d)) :
    ∃ x, σ.e = some x ∧ k' = c.k.key c.E x ∧ c.k.pass = true ∧ FitS (deg r.1.R) olds (sto c.k z (m, d)) (kap c.k x) := by
  obtain ⟨hn, ⟨r', e', sh⟩, -⟩ := A.r.ix n m ix
  rw [e] at e'; cases e'
  obtain ⟨-, -, -, R, cs, pr, ps, -, ls⟩ := l
  rw [A.par e] at pr; cases pr
  have hR := A.hs.ok _ _ (A.par e)
  unfold LegalStore at ls
  by_cases k : r.1.R.kind = .keygen
  · rw [if_pos k] at ls
    obtain rfl := kindOf_key (k.symm.trans sh.kind)
    obtain ⟨e1, e2, tt, V, al1, op1, al2, op2, kt⟩ := ls
    obtain ⟨i0, hi0⟩ := PB.Tr.hon_ne hR
    obtain ⟨ρ, one⟩ := A.tz hn (.inr ⟨_, al1 i0 hi0⟩)
    obtain ⟨a, w0, fa, a1, b0, b1, -, vq, ft⟩ := A.fitK e sh
    have ex : σ.e = some (shiftOf a.q d) := by
      cases x : σ.e with
      | none => exact absurd (al1 i0 hi0) (A.f.ten x n hn _ _ _ _)
      | some y => obtain ⟨n', hn', _, _, _, _, f, rfl⟩ := A.f.tes y x; rw [one n' hn' _ _ _ _ f, vq]
    rw [ρ] at al1 kt
    obtain ⟨l, v⟩ := longQ_true hR (fun u => (ft _ _ e1 al1 rfl (fun _ _ _ => rfl) u).2) op1
    have mv := PB.move_key c.E (c.E.xa c.k.rho) a .zero c.k.rho rfl c.k.s d d l fun u hu => by
      rw [v u hu, PB.hid_tz, vadd_q (by rw [(PB.form_len c.E a .zero (.tz c.k.rho d) (fun _ _ _ e => by cases e)).2]; exact hu)
        (by unfold tOf; rw [tab_len]; exact hu)]
    obtain ⟨-, v2⟩ := short_true hR (fun u => (ft _ _ e2 al2 rfl (fun _ _ _ => rfl) u).1) op2
    have tp : (form c.E a .zero (.tee V)).p = tab 2 (fun n => a.p (5504 + n)) ++ tab 86 fun l => rowV V a.p l + a.p (5518 + l) := rfl
    have bit : ∀ u, u < 2 → testSum c.k.s u = 1 := fun u hu => by
      have := v2 u hu
      rw [PB.hid_tee, vadd_p (by rw [(PB.form_len c.E a .zero (.tee V) (fun _ _ _ e => by cases e)).1]; show u < 88; omega)
        (by simp only [List.length_append, tab_len]; simp; omega), tp, List.getD_eq_getElem?_getD (l := tab 2 _ ++ _),
        List.getElem?_append_left (by rw [tab_len]; exact hu), ← List.getD_eq_getElem?_getD, tab_getD, if_pos hu] at this
      generalize testSum c.k.s = F at this ⊢
      match u, hu with
      | 0, _ => simp only [Nat.add_zero, b0] at this ⊢; simp at this; grind
      | 1, _ => simp only [b1] at this ⊢; simp at this; grind
    refine ⟨_, ex, ?_, decide_eq_true ((PB.sums_iff c.short).1 ⟨bit 0 (by omega), bit 1 (by omega)⟩), ?_⟩
    · obtain ⟨ρ', t'⟩ := k'
      simp only at ρ kt
      rw [ρ, kt, mv]; rfl
    · rw [deg, if_neg (by rw [k]; decide), ← stored_key c.k w0 a1]; exact PB.stored_fit _ fa d
  · rw [if_neg k] at ls
    obtain ⟨kr, rfl, m', d', pa⟩ := ls
    obtain ⟨m2, rm, k2, x, p2, ix2, em, -, -, -, ex, -, kk, -⟩ := A.loads hn e k
    obtain ⟨_, p0, j0, -, s0⟩ := id p2
    obtain ⟨_, -, -, pass, -⟩ := A.r.key _ _ _ _ _ _ _ ix2 em s0
    have ro := A.base.run n r e
    obtain ⟨nf, -, ar⟩ := A.r.has n hn r e
    obtain ⟨y, ey, κ, -⟩ := ar (ro.md.2 kr sh.cs)
    rw [ex] at ey; cases ey
    have ft := ((ro.pass i cs ps).2.2.resolve_left nf).2
    rw [if_pos kr, κ] at ft
    refine ⟨x, ex, by rw [← kk]; exact (A.hs.par1 _ _ _ _ _ _ _ pa p2).2.1, pass, ?_⟩
    rw [deg, if_pos kr]
    refine PB.Tr.FitS.move ft.2 fun j hj => ?_
    have l : j.val < 128 := by simpa [olds] using hj
    have v : (j + 128 : Id).val = j.val + 128 := by rw [Fin.val_add]; show (j.val + 128) % 256 = _; omega
    have o := sh.O j l
    rw [upS, if_pos kr] at o
    exact ⟨j + 128, by simp [news', v], by omega, by rw [o, ← kr, sh.kind]; rfl⟩

end E2E.AB
