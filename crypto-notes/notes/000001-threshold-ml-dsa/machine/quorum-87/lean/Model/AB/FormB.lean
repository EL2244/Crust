import Model.AB.FormA
/-! Jobs of a batch of the line. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast
open E2E.PB.Rf (Sure Ext Kept kept_sub covers_mono formed_cases at_some at_none same_msg rows_snd flatP_len map_some_inj)
namespace Fm
attribute [local irreducible] pickPts FKey.key FKey.kr Env.chal muProg pickSeed PB.hidK hidB hk tab look
  bytesOf FKey.rho liveOf HBat.w HBat.v Par.kits wsOf StH.at Views.out Views.key shut zShare keyOf partOf Views.opens
variable {c : Cx} {h : VHA} {s : S1} {σ : SE} {z : c.Z} {τ : Tb} (A : At c h s σ z τ)
variable {n b : Nat} {r : VS} {c0 B V} (e : s.runs[n]? = some r) (bk : σ.blk n = some b) (hB : Bat c.E c.k σ z n b r c0 B V) {i : Id}
/-- funS does the job for w as the vault forms it. -/
def Does (c : Cx) (h : VHA) (s : S1) (σ : SE) (z : c.Z) (τ : Tb) (n b : Nat) (B : HBat) (V : Views) (i : Id) (w : What) : Prop :=
  ∀ M sh, z.1.h.kr.e = some sh → ∀ v, v = form c.E (V.out c.k B i) (V.key c.k i) w →
    Sure (work c.E c.k sh z.1.h b B V i w.job) τ fun y τ' => y.1 = .vec v ∧
      Link c.E c.k c.j ((.q (.form n i w) M, .a (.vec v)) :: h, s) (σ, ({ z.1 with h := y.2 }, z.2)) τ'
theorem cov_of {p v w} (bk : σ.blk n = some b) (k : CovK σ.e σ.tied w) (a : Covers [n] p n b v w) : Cov σ σ.e σ.tied p n v w :=
  fun _ => ⟨k, fun _ q => Option.some.inj (bk.symm.trans q) ▸ a⟩
include A e bk hB
theorem picks0 {st I L} (hw : WL c (flat h) n i (.v st I L)) :
    st = (tab 3840 fun m => (B.d.sh m : FP)) ∧ ∃ sh φ u, ∃ o : List (Sig.NP Int × Sig.NP Int), ∃ tr μ, z.1.h.kr.e = some sh ∧
      z.1.h.at b I = some (φ, u) ∧ (look τ (c.k.key c.E sh).pk = some tr ∧ look τ (bytesOf tr ++ φ.M) = some μ) ∧
      SeedT c.E τ (c.E.xa c.k.rho) μ (psiOf B I) ((nonces I).map fun a m => B.w c.E c.k a m + V.kn a m) (o.map some) ∧
      L = V.rows I (flatP o) ∧ L.length = 2 * (nonces I).length ∧ L.map (·.2.2) = flatP o := by
  obtain ⟨hst, i', M, v', tr, μ, x, o, ke, hf, htr, hμ, hs, hL⟩ := A.v e bk hB hw
  obtain ⟨sp, -, hdis, -⟩ := A.psi e bk hB (.inr ⟨v', hf⟩)
  have LL := PhL.self A
  obtain ⟨-, has⟩ := LL.cov n b bk i' _ v' hf
  obtain ⟨φ, u, q, -⟩ := LL.has has
  obtain ⟨c1, c2, rfl⟩ := at_some q
  obtain ⟨i2, v2, f2⟩ := (LL.phAt A bk (List.mem_of_getElem? c1) c2).1
  have eM : φ.M = M := same_msg sp (hdis i2 _ _ v2 f2)
  have lo : o.length = (nonces φ.I).length := by have := hs.1; rwa [List.length_map, List.length_map] at this
  have d : L.map (·.2.2) = flatP o := by rw [hL, rows_snd]
  refine ⟨hst, x, φ, u, o, tr, μ, ke, q, ⟨htr, eM ▸ hμ⟩, hs, hL, ?_, d⟩
  rw [← lo, ← flatP_len, ← d, List.length_map]
theorem picks {st I L φ u ys} (hw : WL c (flat h) n i (.v st I L)) (q : z.1.h.at b I = some (φ, u)) (d : φ.y = some ys) :
    ys = L.map (·.2.2) := by
  obtain ⟨c1, c2, rfl⟩ := at_some q
  obtain ⟨i', st', L', v', f, e2⟩ := ((PhL.self A).phAt A bk (List.mem_of_getElem? c1) c2).2 _ d
  obtain ⟨-, x1, φ1, u1, o1, t1, μ1, k1, d1, ⟨a1, b1⟩, s1, -, -, z1⟩ := picks0 A e bk hB hw
  obtain ⟨-, x2, φ2, u2, o2, t2, μ2, k2, d2, ⟨a2, b2⟩, s2, -, -, z2⟩ := picks0 A e bk hB (.inr ⟨v', f⟩)
  cases Option.some.inj (k1.symm.trans k2)
  cases Option.some.inj (d1.symm.trans d2)
  cases Option.some.inj (a1.symm.trans a2)
  cases Option.some.inj (b1.symm.trans b2)
  have eo : o1 = o2 := map_some_inj (PB.Rf.SeedT.unique s1 s2)
  exact e2.trans (z2.trans (eo ▸ z1.symm))
theorem picked {I} (t : Tested ((flat h).Formed n) I) : ∃ o, (z.1.h.at b I).bind (·.1.y) = some o ∧
    o.length = 2 * (nonces I).length ∧ ∀ i st L v, (flat h).Formed n i (.v st I L) v → L = V.rows I o := by
  obtain ⟨i, st, L, v, f⟩ := t
  obtain ⟨-, -, φ, u, o, -, -, -, q, -, -, -, l, -⟩ := picks0 A e bk hB (.inr ⟨v, f⟩)
  obtain ⟨φ', u', q', d⟩ := (PhL.self A).has (A.f.cov n b bk i _ v f)
  cases Option.some.inj (q.symm.trans q')
  obtain ⟨ys, d⟩ := Option.ne_none_iff_exists'.1 d
  refine ⟨ys, by rw [q, Option.bind_some, d], by rw [picks A e bk hB (.inr ⟨v, f⟩) q d, List.length_map, l], fun i' st' L' v' f' => ?_⟩
  obtain ⟨-, -, _, _, o', -, -, -, -, -, -, a, -, x⟩ := picks0 A e bk hB (.inr ⟨v', f'⟩)
  rw [picks A e bk hB (.inr ⟨v', f'⟩) q d, x]; exact a

theorem does_psi {I M} (hl : Legal c.E (flat h) c.cap (.form n i (.psi I M))) : Does c h s σ z τ n b B V i (.psi I M) := by
  intro M0 sh ke v ev
  obtain ⟨sp, hp, hdis, hret⟩ := A.psi e bk hB (.inl hl)
  have L1 := PhL.next A (.form n i (.psi I M), .vec v)
  simp only [What.job, work]
  cases q : z.1.h.at b I with
  | some y =>
    obtain ⟨φ, u⟩ := y
    obtain ⟨c1, c2, rfl⟩ := at_some q
    obtain ⟨i2, v2, f2⟩ := ((PhL.self A).phAt A bk (List.mem_of_getElem? c1) c2).1
    dsimp only
    rw [if_pos (same_msg sp (hdis i2 _ _ v2 f2))]
    exact Sure.ret ⟨congrArg AH.vec ev.symm, link_form A (Ext.refl τ) ⟨rfl, rfl⟩ L1
      (cov_of bk trivial ⟨List.mem_cons_self, φ, List.mem_of_getElem? c1, c2, rfl, trivial⟩)⟩
  | none =>
    have new := at_none q
    have test : Shape I ∧ phNo I < min nPh (V.vt.length / 3) ∧
        (∀ φ ∈ z.1.h.phs, φ.b = b → ∀ c ∈ I, c ∉ φ.I) ∧ ∀ c ∈ I.dropLast, 32 ≤ c → (b, c) ∈ z.1.h.ret := by
      refine ⟨sp, hp, fun φ m d => ?_, fun x m l => ?_⟩
      · obtain ⟨i', v', f⟩ := ((PhL.self A).phAt A bk m d).1
        exact (hdis i' _ _ v' f).resolve_left fun u => new φ m d u.1
      · obtain ⟨i', I', l', y, f, u⟩ := hret x m l
        exact L1.cov n b bk i' _ _ f rfl x u
    dsimp only
    rw [if_neg (not_not_intro test)]
    exact Sure.ret ⟨congrArg AH.vec ev.symm, link_form A (Ext.refl τ) ⟨rfl, rfl⟩ (L1.push bk new ⟨i, v, List.mem_cons_self⟩)
      (cov_of bk trivial ⟨List.mem_cons_self, _, List.mem_append_right _ List.mem_cons_self, rfl, rfl, trivial⟩)⟩
theorem does_v {st I L} (hl : Legal c.E (flat h) c.cap (.form n i (.v st I L))) : Does c h s σ z τ n b B V i (.v st I L) := by
  intro M0 sh ke v ev
  obtain ⟨hst, sh', φ, u, o, tr, μ, ke', q, ⟨t1, m1⟩, s1, hL, -, ec⟩ := picks0 A e bk hB (.inl hl)
  cases Option.some.inj (ke.symm.trans ke')
  obtain ⟨c1, c2, rfl⟩ := at_some q
  have L1 := PhL.next A (.form n i (.v st φ.I L), .vec v)
  have ev' : v = form c.E (V.out c.k B i) (V.key c.k i) (.v (tab 3840 fun m => (B.d.sh m : FP)) φ.I (V.rows φ.I (flatP o))) := by
    rw [← hst, ← hL]; exact ev
  simp only [What.job, work, q]
  refine (PB.Rf.sure_mu _ φ.M τ).bind fun μ' τ1 ⟨e1, tr', t2, m2⟩ => (PB.Rf.sure_seed c.E _ μ' _ _ τ1).bind fun o' τ2 ⟨e2, s2⟩ => ?_
  cases Option.some.inj (t2.symm.trans (e1 _ _ t1))
  cases Option.some.inj (m2.symm.trans (e1 _ _ m1))
  have eo : o' = o.map some := PB.Rf.SeedT.unique s2 (PB.Rf.SeedT.ext (e1.trans e2) s1)
  rw [eo, PB.Rf.mapM_some, Option.map_some, ec, if_neg (not_not_intro rfl)]
  have p := L1.phAt A bk (List.mem_of_getElem? c1) c2
  exact Sure.ret ⟨congrArg AH.vec ev'.symm, link_form A (e1.trans e2) ⟨rfl, rfl⟩ (L1.set (y := flatP o) c1 (c2 ▸ bk)
    ⟨p.1, fun y u => by cases u; exact ⟨i, st, L, v, List.mem_cons_self, ec.symm⟩⟩)
    (cov_of bk trivial ⟨_, List.mem_set (List.getElem?_eq_some_iff.1 c1).1 _, c2, rfl, nofun⟩)⟩
theorem does_key {I l y} (hl : Legal c.E (flat h) c.cap (.form n i (.key I l y))) : Does c h s σ z τ n b B V i (.key I l y) := by
  intro M0 sh ke v ev
  obtain ⟨lt, t⟩ := A.gate e bk hB (.inl hl)
  obtain ⟨o, q, -⟩ := picked A e bk hB t
  have L1 := PhL.next A (.form n i (.key I l y), .vec v)
  simp only [What.job, work, q, lt, if_true]
  refine Sure.ret ⟨congrArg AH.vec ev.symm, ?_⟩
  dsimp only
  split
  · exact link_form A (p := { z.1.h with ret := (back I l).map (b, ·) ++ z.1.h.ret }) (Ext.refl τ) ⟨rfl, rfl⟩
      ⟨L1.phs, L1.one, fun n' b' a i' w v' f => covers_mono (L1.cov n' b' a i' w v' f) (fun _ m => m) (kept_sub fun _ m => m)
        fun _ m => List.mem_append_right _ m, L1.msgs⟩
      (cov_of bk trivial fun _ x m => List.mem_append_left _ (List.mem_map_of_mem m))
  · next u =>
    have d : v = .nil := ev.trans (if_neg u)
    exact link_form A (Ext.refl τ) ⟨rfl, rfl⟩ L1 (cov_of bk trivial fun x => by rw [d] at x; cases x)
attribute [local irreducible] form
theorem does_row {G I L} (hl : Legal c.E (flat h) c.cap (.form n i (.row G I L))) : Does c h s σ z τ n b B V i (.row G I L) := by
  intro M0 sh ke v ev
  obtain ⟨rfl, t, tr⟩ := A.row e bk hB (.inl hl)
  obtain ⟨o, q, -, all⟩ := picked A e bk hB t
  simp only [What.job, work, q, if_true]
  rw [← tr o all]
  exact Sure.ret ⟨congrArg AH.vec ev.symm, link_form A (Ext.refl τ) ⟨rfl, rfl⟩ (PhL.next A _) (cov_of bk trivial trivial)⟩
theorem does_chk {G I l ys} (hl : Legal c.E (flat h) c.cap (.form n i (.chk G I l ys))) : Does c h s σ z τ n b B V i (.chk G I l ys) := by
  intro M0 sh ke v ev
  obtain ⟨rfl, lt, t⟩ := A.chk e bk hB (.inl hl)
  obtain ⟨o, q, -⟩ := picked A e bk hB t
  simp only [What.job, work, q, lt, if_true]
  exact Sure.ret ⟨congrArg AH.vec ev.symm, link_form A (Ext.refl τ) ⟨rfl, rfl⟩ (PhL.next A _) (cov_of bk trivial trivial)⟩
theorem encResp_eq {I y} (hl : ShutOk ((flat h).Formed n) i I y) (sh) :
    work c.E c.k sh z.1.h b B V i (y.job I) = (shut (V.out c.k B i) (V.key c.k i) I y).map fun x => (.bytes x, z.1.h) := by
  cases y with
  | encResp l x =>
    obtain ⟨st, L, v, a, t, f, d⟩ := hl
    obtain ⟨o, c1, ln, all⟩ := picked A e bk hB ⟨_, _, _, _, f⟩
    have hy : o[l]? = some x := by rw [← rows_snd V I o, ← all _ _ _ _ f, List.getElem?_map, d]; rfl
    have lt : l < 2 * (nonces I).length := ln ▸ (List.getElem?_eq_some_iff.1 hy).1
    have gd : o.getD l 0 = x := by rw [List.getD_eq_getElem?_getD, hy]; rfl
    simp only [Shut.job, work, c1, lt, if_true, gd]
  | part G L l =>
    obtain ⟨-, p0, p1, v, f⟩ := hl
    obtain ⟨rfl, t, tr⟩ := A.row e bk hB (.inr ⟨v, f⟩)
    obtain ⟨o, c1, -, all⟩ := picked A e bk hB t
    rw [tr o all]
    simp only [Shut.job, work, c1, p0, p1, and_self, if_true]
end Fm

end E2E.AB
