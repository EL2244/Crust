import Model.AB.Kit
/-! Loaded shares and entries on the line are true shares. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

variable {c : Cx} {h : VHA} {s : S1} {σ : SE} {z : c.Z} {τ : Tb} (A : At c h s σ z τ)
def WL (c : Cx) (g : VH) (n : Nat) (i : Id) (w : What) : Prop := Legal c.E g c.cap (.form n i w) ∨ ∃ v, g.Formed n i w v
include A
theorem At.par {n : Nat} {r} (e : s.runs[n]? = some r) : (flat h).pars[n]? = some r.1.R := by
  rw [← A.base.pars, List.getElem?_map, e]; rfl
theorem At.run {n : Nat} {R} (e : (flat h).pars[n]? = some R) : ∃ r, s.runs[n]? = some r ∧ r.1.R = R := by
  rw [← A.base.pars, List.getElem?_map] at e; exact Option.map_eq_some_iff.1 e
theorem At.late {n} (hn : n ∈ σ.lin) : c.j < s.nk := by
  obtain ⟨n0, e, -⟩ := (A.r.lin n).1 hn
  rw [A.base.nk]; exact (List.getElem?_eq_some_iff.1 e).1
theorem At.kre {n} (hn : n ∈ σ.lin) : z.1.h.kr.e = σ.e := by
  have := A.f.kr; rw [if_neg (by have := A.late hn; omega)] at this
  obtain ⟨w, e⟩ := this; rw [e]
/-- A disk of the line holds the stored share of its place. -/
theorem At.disk {m m' i p k' d} {r : VS} (e : s.runs[m]? = some r) (ix : σ.ix m = some m') (st : (flat h).Stored m i p k' d) :
    (down r.1.R i).val < 128 ∧ Stores r.1.R i ∧ upS r.1.R (down r.1.R i) = i ∧
      s.v.disk p = stored (kindOf m') (tru c.k z m' (down r.1.R i)) d := by
  obtain ⟨hm, ⟨r', e', sh⟩, -⟩ := A.r.ix m m' ix
  rw [e] at e'; cases e'
  obtain ⟨R, cs, pr, ps, nb⟩ := A.hs.sto _ _ _ _ _ st
  rw [A.par e] at pr; cases pr
  have ro := A.base.run m r e
  have ok := A.hs.ok _ _ (A.par e)
  have mem := (ro.pass i cs ps).1
  rw [(ro.store i p k' d st).resolve_left (A.r.has m hm r e).1, ← sh.kind]
  have o := sh.O (down r.1.R i)
  unfold down upS outV Stores at *
  by_cases k : r.1.R.kind = .reshare
  · simp only [k, if_true] at mem o ⊢
    have l := (ok.N_ok k).2.2.1 i mem
    have h2 := i.isLt
    have v : (i - 128 : Id).val = i.val - 128 := Fin.sub_val_of_le (by exact l)
    have u : i - 128 + 128 = i := Fin.ext (by rw [Fin.val_add, v]; show (i.val - 128 + 128) % 256 = _; omega)
    rw [u] at o
    exact ⟨by omega, by simp [l], u, by rw [o (by omega)]⟩
  · simp only [k, if_false] at mem o ⊢
    have l := ok.S_old i mem
    exact ⟨l, by simp; omega, trivial, by rw [(ro.low i).2.2 nb, PB.Ra.add_zero', o l]⟩
/-- A run of the line that loads: its parent, the shift, the family of loaded shares, and the set. -/
theorem At.loads {n : Nat} {r} (hn : n ∈ σ.lin) (e : s.runs[n]? = some r) (nk : r.1.R.kind ≠ .keygen) :
    ∃ m rm k' x, (flat h).Parent n m k' (σ.par n).2 ∧ σ.ix m = some (σ.par n).1 ∧ s.runs[m]? = some rm ∧ Shr c.k σ z (σ.par n).1 rm ∧
      Follows r.1.R rm.1.R ∧ deg rm.1.R = r.1.R.f ∧ σ.e = some x ∧ z.1.h.kr.e = some x ∧ k' = c.k.key c.E x ∧
      FitS r.1.R.f olds (sto c.k z (σ.par n)) (kap c.k x) ∧ (∀ i, i ∈ σ.C (σ.par n).1 ↔ i ∈ r.1.R.cOld) ∧
      ∀ i ∈ r.1.R.S, ∀ src, (flat h).Joined n i src → (s.v.key n i).sec = sto c.k z (σ.par n) i := by
  obtain ⟨n0, -, rt⟩ := (A.r.lin n).1 hn
  obtain ⟨m, k', d, pa, -⟩ := A.hs.root_has rt (A.par e) nk
  obtain ⟨ix, rfl⟩ := A.r.par n hn m k' d pa
  obtain ⟨-, ⟨rm, em, sh⟩, -⟩ := A.r.ix m _ ix
  have fo := (A.hs.fol _ _ _ _ _ _ pa (A.par e) (A.par em)).2
  obtain ⟨i0, p0, j0, -, s0⟩ := id pa
  obtain ⟨x, ex, kk, -, ft⟩ := A.r.key m _ rm j0 p0 k' _ ix em s0
  have dg : deg rm.1.R = r.1.R.f := fo.2.1.symm
  refine ⟨m, rm, k', x, pa, ix, em, sh, fo, dg, ex, (A.kre hn).trans ex, kk, dg ▸ ft, fun i => ?_, fun i hi src j => ?_⟩
  · rw [sh.C.2.2, PB.Tr.mem_cOld]
    exact and_congr_right fun l => by rw [fo.2.2.2 i l]; rfl
  · obtain ⟨R, pr, -, sr⟩ := A.hs.src _ _ _ j
    rw [A.par e] at pr; cases pr
    rw [if_neg (by simp [nk, hi])] at sr
    obtain ⟨p, m2, j2, k2, d2, R', rfl, s2, p2, dn⟩ := sr
    obtain ⟨rfl, rfl, rfl⟩ := A.hs.par1 _ _ _ _ _ _ _ pa ⟨i, p, j2, j, s2⟩
    rw [A.par em] at p2; cases p2
    rw [A.base.key n i _ j, ← dn]
    show (s.v.disk p).sec = _
    rw [(A.disk em ix s2).2.2.2]; rfl
/-- The rule of a form held on an older history with an older set. -/
theorem At.elim {n i w} (hw : WL c (flat h) n i w) : ∃ g' R' r cs, Le g' (flat h) ∧ s.runs[n]? = some r ∧ Was R' r.1.R ∧ R'.Ok ∧
    (flat h).Passed n i cs ∧ LegalForm c.E g' R' n i cs w ∧ r.1.R.kind ≠ .reshare ∧ i ∈ r.1.R.S ∧ r.1.cs = some (cs.take (r.1.R.k + 6)) := by
  have : ∃ g' R' R cs, Le g' (flat h) ∧ (flat h).pars[n]? = some R ∧ Was R' R ∧ R'.Ok ∧ (flat h).Passed n i cs ∧
      LegalForm c.E g' R' n i cs w := by
    rcases hw with ⟨-, -, -, R, cs, x, y, u⟩ | ⟨v, f⟩
    · exact ⟨_, R, R, cs, .refl _, x, .refl _, A.hs.ok _ _ x, y, u⟩
    · exact A.hs.formed _ _ _ _ f
  obtain ⟨g', R', R, cs, le, pr, ws, ok, ps, lf⟩ := this
  obtain ⟨r, e, rfl⟩ := A.run pr
  have nr : r.1.R.kind ≠ .reshare := fun x => by
    have y : R'.kind = .reshare := by rw [ws.1] at x; exact x
    have := PB.Tr.kind_of_legal lf; cases w <;> simp [y] at this
  have ro := A.base.run n r e
  obtain ⟨mem, -, x⟩ := ro.pass i cs ps
  rw [if_neg nr, ro.md.1 nr] at *
  exact ⟨g', R', r, cs, le, e, ws, ok, ps, lf, nr, mem, (x.resolve_left nofun).2⟩
theorem At.out {n i cs} {r : VS} (e : s.runs[n]? = some r) (nr : r.1.R.kind ≠ .reshare) (p : (flat h).Passed n i cs) :
    i ∈ r.1.R.S ∧ i.val < 128 ∧ (∃ src, (flat h).Joined n i src) ∧ s.v.out n i = outV r i := by
  have ro := A.base.run n r e
  obtain ⟨mem, j, x⟩ := ro.pass i cs p
  rw [if_neg nr] at mem; rw [ro.md.1 nr] at x
  exact ⟨mem, (A.hs.ok _ _ (A.par e)).S_old i mem, j, (x.resolve_left nofun).1⟩
/-- Entries fit the form on the secrets of the two families. -/
theorem At.fits {n : Nat} {r : VS} (e : s.runs[n]? = some r) {a ka : Sec} {K : Id → Sec} (fo : FitS r.1.R.f olds r.2.O a)
    (fk : FitS r.1.R.f olds K ka) {H : List Id} {w} {v : Id → Vec} (f : ∀ i ∈ H, (flat h).Formed n i w (v i)) (hf : w.flat)
    (key : ∀ i ∈ r.1.R.S, (∃ src, (flat h).Joined n i src) → ∀ o, form c.E o (s.v.key n i).sec w = form c.E o (K i) w) (u : Nat) :
    Fit ptP r.1.R.f H (fun i => (v i).p.getD u 0) ((form c.E a ka w).p.getD u 0) ∧
      Fit ptQ r.1.R.f H (fun i => (v i).q.getD u 0) ((form c.E a ka w).q.getD u 0) := by
  have one : ∀ i ∈ H, i ∈ olds ∧ v i = form c.E (r.2.O i) (K i) w := fun i hi => by
    obtain ⟨g', R', r', cs, -, e', -, ok, ps, lf, nr, -⟩ := A.elim (.inr ⟨_, f i hi⟩)
    rw [e] at e'; cases e'
    obtain ⟨mem, l, j, o⟩ := A.out e nr ps
    have lw := (A.base.run n r e).low i
    refine ⟨by simp [olds, l], ?_⟩
    rw [A.base.form _ _ _ _ (f i hi), o, key i mem j, outV, if_neg nr]
    exact PB.form_low c.E _ (fun m hm => by show _ + _ = _; rw [lw.1 m hm]; grind)
      (funext fun m => by show _ + _ = _; rw [lw.2.1 m]; grind) w hf (PB.low_of_legal ok lf)
  obtain ⟨⟨g1, a1, a2, a3⟩, g2, b1, b2, b3⟩ := PB.form_fit c.E fo fk w hf u
  exact ⟨⟨g1, a1, fun i hi => by rw [← a2 i (one i hi).1]; simp only [(one i hi).2], a3⟩,
    g2, b1, fun i hi => by rw [← b2 i (one i hi).1]; simp only [(one i hi).2], b3⟩
variable {n b : Nat} {r : VS} {c0 B V} (e : s.runs[n]? = some r) (bk : σ.blk n = some b) (hB : Bat c.E c.k σ z n b r c0 B V)
include e bk hB
theorem At.entry {i cs} (p : (flat h).Passed n i cs) : s.v.out n i = V.out c.k B i ∧ (s.v.key n i).sec = V.key c.k i ∧
    (r.1.R.C i = false → i ∈ B.H ∧ i ∉ z.1.C (σ.par n).1) := by
  obtain ⟨mem, l, ⟨src, j⟩, o⟩ := A.out e (by rw [hB.kind]; decide) p
  obtain ⟨m, rm, k', x, -, -, -, sh, -, -, -, -, -, -, cc, ky⟩ := A.loads (A.r.blk n b bk).1 e (by rw [hB.kind]; decide)
  obtain ⟨V0, -, eV⟩ := hB.rd
  refine ⟨by rw [o, (hB.out i l).1], by rw [ky i mem src j, eV, AW.key_full]; rfl, fun x => ⟨hB.dim.2.2.2 i (PB.Tr.mem_hon.2 ⟨mem, x⟩), ?_⟩⟩
  rw [← sh.C.1, cc, PB.Tr.mem_cOld, x]; simp
end E2E.AB
