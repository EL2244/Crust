import Model.AB.FixA
/-! The first pass of the target. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ rawAt setU setT ltAt)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT draws

theorem zero_key {R : Par} (h : R.kind = .keygen) (cs u j) : zeroS R cs u j = AW.zeroAt R.f R.cOld (AW.mskS true) (rawOf u) j := by
  refine PB.Alg.sec_ext (fun n => ?_) fun n => ?_
  · by_cases c : offP R cs n
    · exact (if_pos c).trans (if_neg (by simp only [offP, if_pos h] at c; simp [AW.mskS]; omega)).symm
    · exact (if_neg c).trans (if_pos (by simp only [offP, if_pos h] at c; simp [AW.mskS]; omega)).symm
  · by_cases c : offQ R n
    · exact (if_pos c).trans (if_neg (by simp only [offQ, if_pos h] at c; simp [AW.mskS]; omega)).symm
    · exact (if_neg c).trans (if_pos (by simp only [offQ, if_pos h] at c; simp [AW.mskS]; omega)).symm
theorem vis_add (b : LR) (cs) (x y z : Sec) (j : Id) : (b.vis cs (x.add y) j).add z = ((b.vis cs x j).add z).add (y.at b.R.cOld j) :=
  PB.Alg.sec_ext (fun n => by simp only [LR.vis, Sec.add, Sec.sub, Sec.at]; grind) fun n => by simp only [LR.vis, Sec.add, Sec.sub, Sec.at]; grind
theorem vis_fit {b : LR} {cs} (l : b.R.cOld.length ≤ b.R.f) (h : FitS b.R.f olds (b.ext cs) (b.a0 cs)) (y : Sec) (m c) :
    FitS b.R.f olds (fun j => (b.vis cs y j).add (AW.zeroAt b.R.f b.R.cOld m c j)) y := by
  have := PB.Tr.FitS.add (PB.Tr.FitS.add h (PB.Tr.fitS_at l olds (y.sub (b.a0 cs)))) (zeroAt_fit l m c olds)
  rwa [show ((b.a0 cs).add (y.sub (b.a0 cs))).add .zero = y from PB.Alg.sec_ext (fun n => by simp only [Sec.add, Sec.sub, Sec.zero]; grind)
    fun n => by simp only [Sec.add, Sec.sub, Sec.zero]; grind] at this
theorem root_bare {g : VH} {m n : Nat} (q : g.Root m n) (u : ∀ i p k d, ¬ g.Stored n i p k d) : m = n := by
  induction q with
  | self => rfl
  | step p _ ih => obtain ⟨_, _, _, _, st⟩ := p; exact absurd (ih u ▸ st) (u _ _ _ _)
theorem shr_key {N : Nat} {k : FKey} {σ : SE} {z : ZF N} {b : LR} {y : HR} {c1 w u ld lt} (ok : b.R.Ok) (kg : b.R.kind = .keygen)
    (fit : FitS b.R.f olds (b.ext c1) (b.a0 c1))
    (h1 : z.1.shs[0]? = some ⟨b.R.f, b.R.cOld, AW.mskS true, b.vis c1 (visK (b.a0 c1) b.w0 (xOf k w) k.sd).1, 0⟩)
    (h2 : rawAt z.2.1 (false, 0) = rawOf u) (h3 : z.1.h.kr.w = some w) (h4 : σ.C 0 = b.R.cOld ∧ z.1.C 0 = b.R.cOld)
    (h5 : σ.sh 0 = b.vis c1 (visK (b.a0 c1) b.w0 (xOf k w) k.sd).1 ∧ σ.vq = (visK (b.a0 c1) b.w0 (xOf k w) k.sd).1.q) :
    Shr k σ z 0 (fixed (b, y) c1 (newK (b.a0 c1) b.w0 ⟨k.s, k.sd, w⟩, ld, lt) u) := by
  have nr : b.R.kind ≠ .reshare := by rw [kg]; nofun
  have v := (PB.visK_add k (b.a0 c1) b.w0 w).1
  have t : ∀ l, tru k z 0 l = (b.vis c1 (newK (b.a0 c1) b.w0 ⟨k.s, k.sd, w⟩) l).add (AW.zeroAt b.R.f b.R.cOld (AW.mskS true) (rawOf u) l) :=
    fun l => by rw [tru_at h1, ← v, vis_add, ← h2, AW.hidS, if_pos rfl, h3]; rfl
  have o := PB.Tr.visK_ok k (b.a0 c1) b.w0 (xOf k w)
  have up : ∀ l, upS b.R l = l := fun l => if_neg nr
  refine ⟨kg, rfl, ⟨_, h1, (if_neg nr).symm⟩, fun l _ => ?_, ⟨h4.1.trans h4.2.symm, h4.1 ▸ cOld_nodup b.R, fun l => ?_⟩, fun l m => ?_,
    fun _ => ⟨_, ?_, o.1, o.2.1, o.2.2.1, o.2.2.2.1, h5.2.symm⟩⟩
  · rw [t, ← zero_key kg c1]; exact congrArg (fun j => (b.vis c1 _ j).add (zeroS b.R c1 u j)) (up l)
  · rw [h4.1]; exact mem_cOld.trans (by show _ ↔ _ ∧ b.R.C (upS b.R l) = true; rw [up])
  · rw [tru_at h1, vis_old _ _ _ _ (h4.1 ▸ m), h5.1]
  · rw [h3, Option.getD_some, v, funext t]; exact vis_fit ok.S_cor fit ..
variable {c : Cx} {h : VHA} {s : S1} {σ : SE} {z : c.Z} {τ : Tb}
theorem link_key (A : At c h s σ z τ) {n : Nat} {r r' : VS} (e : s.runs[n]? = some r) (cs0 : r.1.cs = none) (kg : r.1.R.kind = .keygen)
    (nk : s.nk = c.j) (md : r'.1.md = r.1.md) {y' : HR} {vq C sh w F D u i rp M o o' cs f}
    (new : Shr c.k { σ with vq := vq, C := C, sh := sh } ({ z.1 with h := { z.1.h with kr := { w := some w } }, shs := [F], C := D }, u, z.2.2) 0 r') :
    Link c.E c.k c.j ((.q (.reply n i rp) M, .a (.out (.pass o' cs f))) :: h, ⟨{ s.v with out := upd2 s.v.out n i o }, s.runs.set n r', s.nk + 1⟩)
      (SE.put { σ with
          c := { σ.c with nk := σ.c.nk + 1 }, sd := c.k.sd, vq := vq, lin := n :: σ.lin, ns := 0 + 1, ix := E2E.upd σ.ix n (some 0), C := C, sh := sh }
        n (r'.1, y'), ({ z.1 with h := { z.1.h with kr := { w := some w } }, shs := [F], C := D }, u, z.2.2)) τ := by
  have L := A.r; have H := A.hs
  have m0 : r.1.md = none := (A.base.run n r e).md.1 (by rw [kg]; nofun)
  obtain ⟨u1, u2, u3⟩ := A.unpassed e cs0 (by rw [m0]; nofun)
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have no : ∀ m, m ∉ σ.lin := fun m q => by have := A.late q; omega
  have one : ∀ {m}, m ∈ n :: σ.lin → m = n := fun q => (List.mem_cons.1 q).resolve_right (no _)
  have ix : ∀ {m x}, E2E.upd σ.ix n (some 0) m = some x → m = n ∧ x = 0 := fun q => (upd_some q).resolve_right fun v => no _ (L.ix _ _ v.2).1
  have en : σ.e = none := Option.eq_none_iff_forall_ne_some.2 fun x q => let ⟨m, a, _⟩ := A.f.tes x q; no m a
  have tn : σ.tied = false := Bool.eq_false_iff.2 fun q => by have := A.f.tie; rw [if_pos q] at this; exact let ⟨m, a, _⟩ := this; no m a
  have pn := A.par e
  have fs : (VH.firsts ((.reply n i rp, .out (.pass o' cs f)) :: flat h) .keygen)[c.j]? = some n := by
    rw [H.firsts_new rfl (by rw [pn, ← kg]; rfl) fun q => let ⟨_, _, a⟩ := (PB.mem_firsts.1 q).1; u1 _ _ a, ← nk, A.base.nk]; simp
  refine ⟨⟨⟨?_, congrArg (· + 1) L.blind.2.1, L.blind.2.2⟩, fun m hm => ?_, L.disk, fun m => ⟨fun q => ⟨n, fs, ?_⟩, fun ⟨n0, a, b⟩ => ?_⟩,
    fun p q => iff_of_false (fun a => ?_) fun ⟨m, l, k', a, b, _⟩ => u2 _ _ _ _ ((ix b).1 ▸ stored_reply.1 a), fun m hm m' k' d q => ?_,
    fun m x q => ?_, fun m x q => absurd (L.blk m x q).1 (no m), fun m hm x hx => ?_,
    fun m x y l p k' d h1 _ h3 => absurd ((ix h1).1 ▸ stored_reply.1 h3) (u2 _ _ _ _), fun _ => rfl,
    ⟨rfl, L.len.2.1, ?_, iff_of_false nofun (show ¬ s.nk + 1 ≤ c.j by omega)⟩, L.rd, Nat.le_trans L.bsum (H.blocks_le _)⟩, ?_⟩
  · show (σ.c.runs.set n _).map _ = (s.runs.set n r').map _
    rw [List.map_set, List.map_set, L.blind.1]
  · have q : n ≠ m := fun w => hm (List.mem_cons.2 (.inl w.symm))
    show (σ.c.runs.set n _)[m]? = (s.runs.set n r')[m]? ∧ σ.c.v.out m = upd2 s.v.out n i o m ∧ σ.c.v.key m = s.v.key m
    rw [List.getElem?_set_ne q, List.getElem?_set_ne q, upd2, E2E.upd, if_neg q.symm]; exact L.off m (no m)
  · rw [one q]; exact (Le.cons _ _).root (.self pn kg)
  · cases fs.symm.trans a
    exact List.mem_cons.2 (.inl (root_bare (H.root_cons (q := .reply n i rp) nofun nofun (List.getElem?_eq_some_iff.1 pn).1 b) u2))
  · obtain ⟨m, _, _, _, b, _⟩ := (L.own p q).1 a
    exact no m (L.ix _ _ b).1
  · have w := H.parent_cons (q := .reply n i rp) nofun nofun q
    rw [one hm] at w
    obtain ⟨_, _, _, _, st⟩ := id w
    obtain ⟨R', _, a, _⟩ := H.sto _ _ _ _ _ st
    exact absurd kg (H.fol _ _ _ _ _ _ w pn a).1
  · obtain ⟨rfl, rfl⟩ := ix q
    exact ⟨List.mem_cons_self, ⟨r', List.getElem?_set_self lt, new.set ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩⟩, fun _ b => (ix b).1⟩
  · obtain rfl := one hm
    cases (List.getElem?_set_self lt).symm.trans hx
    rw [md, m0]
    refine ⟨nofun, fun _ => ?_, nofun⟩
    rw [if_neg (by rw [new.kind]; nofun)]
    show (E2E.upd σ.ix m (some 0) m).isSome
    rw [E2E.upd, if_pos rfl]; rfl
  · have := count_new e cs0 new.cs; have := L.len.2.2.1
    show 0 + 1 + σ.nb ≤ (s.runs.set n r').countP _
    omega
  · exact A.f.frame (PB.Rf.Ext.refl τ) (fun _ _ _ _ => formed_reply) (fun x m => (List.mem_cons.1 m).elim (fun w => w ▸ id) (A.f.live x))
      (fun x y m => .inl ((List.mem_cons.1 m).resolve_left nofun)) ⟨rfl, rfl, rfl, .inl en⟩ ⟨rfl, rfl, rfl, rfl⟩
      ((if_neg (show ¬ s.nk + 1 ≤ c.j by omega)).mpr ⟨w, by rw [en, tn]⟩)
      ⟨fun m q => List.mem_cons_of_mem _ q, fun m q => .inr (one q ▸ u3)⟩ ⟨fun _ _ q => q, fun _ _ q => .inl q⟩
theorem fix_keygen (c : Cx) : StFix c .keygen := by
  intro h s σ z τ M f f' n b0 b y y' i rp o cs f0 A _ K e eb kg cs0 _ nk
  have nn := fun P => exF_nonneg (E := c.E) (k := c.k) (n := c.cap.blk) (β := VA × SE) P z τ fun r z' τ' => K.nn (.a r.1, (r.2, z')) τ'
  have eR : b.R = b0.R := by rw [eb]
  have ok : b.R.Ok := eR ▸ A.hs.ok n _ (A.par e)
  have c0 : b0.cs = none := by rw [eb] at cs0; exact cs0
  have nr : b.R.kind ≠ .reshare := by rw [kg]; nofun
  simp only [if_true] at nk ⊢
  have ns : σ.ns = 0 := A.r.len.2.2.2.2 (Nat.le_of_eq nk)
  have sh : z.1.shs = [] := List.eq_nil_of_length_eq_zero (A.r.len.1.trans ns)
  have kr : z.1.h.kr = {} := (if_pos (Nat.le_of_eq nk)).mp A.f.kr
  have room : 0 < c.cap.run := Nat.lt_of_le_of_lt (Nat.zero_le _) (A.fresh e c0).2.2
  unfold passV; dsimp only
  split
  · rw [E_zero_dist]; exact nn _
  rw [cs0]; dsimp only
  split
  case isFalse => rw [E_map, E_zero_dist]; exact nn _
  rename_i fit
  generalize cs.take (b.R.k + 6) = c1 at fit ⊢
  unfold SE.fix; rw [kg]; dsimp only
  rw [exF_ask]
  simp only [funZ, AW.funS, AW.funG, kr, FKey.kr, Option.isSome_none, Bool.false_eq_true, if_false, PB.ex_map, PB.ex_coin, PB.ex_ret, E_map, E_bind,
    lawK, PB.kept]
  refine E_mono _ fun w => ?_
  rw [SE.share, exF_ask]
  simp only [funZ, AW.funS, AW.funG, sh, ns, List.length_nil, List.nil_append, PB.ex_map, PB.ex_coin, decide_true]
  refine E_mono _ fun u => ?_
  rw [if_neg (not_not_intro ⟨rfl, room, ok.f_le, ok.S_cor, fun x m => (mem_cOld.1 m).1⟩), PB.ex_ret, exF_ret]
  have v := PB.visK_add c.k (b.a0 c1) b.w0 w
  have ld : (visK (b.a0 c1) b.w0 (fun n => if n < 3840 then c.k.s n - w n else 0) c.k.sd).2.1 = leadK (b.a0 c1) b.w0 ⟨c.k.s, c.k.sd, w⟩ :=
    congrArg (·.1) v.2
  rw [ld, if_neg (show ¬ (b.fixK ..).R.kind = .reshare from nr)]
  exact K.le _ _ _ _ (link_key A (r' := fixed (b, y) c1 _ u) e c0 (eR ▸ kg) nk (by rw [eb]; rfl)
    (shr_key ok kg fit rfl (raw_set room ..) rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))

end E2E.AB
