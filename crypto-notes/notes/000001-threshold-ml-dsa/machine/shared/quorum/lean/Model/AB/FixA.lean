import Model.AB.ActDef
import Model.AB.Frame
/-! What the first passes share. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ rawAt setU setT ltAt)
attribute [local instance] Semiring.natCast Ring.intCast

section
variable {N : Nat} {E : Env} {k : FKey} {σ σ' : SE} {z z' : ZF N} {r : VS}
theorem raw_set {x : Bool × Nat} (h : x.2 < N) (u : Us N) (v : Raw) : rawAt (setU u x v) x = rawOf v := funext fun t => by
  unfold rawAt rawOf setU
  by_cases c : t < 63
  · rw [dif_pos ⟨h, c⟩, dif_pos c, if_pos rfl]
  · rw [dif_neg fun q => c q.2, dif_neg c]
theorem raw_ne {x y : Bool × Nat} (h : y ≠ x) (u : Us N) (v : Raw) : rawAt (setU u x v) y = rawAt u y := funext fun t => by
  unfold rawAt setU; split <;> rfl
theorem lt_set {b : Nat} (h : b < N) (l : Lt N) (t) : ltAt (setT l b t) b = t := by unfold ltAt ofFin setT; rw [dif_pos h, if_pos rfl]
theorem ell_perm {F : Type} [Field F] (pt : Id → F) {C D : List Id} (h : C.Perm D) : ell pt C = ell pt D := funext fun _ => lprod_perm h _
theorem mem_cOld {R : Par} {c : Id} : c ∈ R.cOld ↔ c.val < 128 ∧ R.C c = true := by simp [Par.cOld, Par.cor, and_comm]
theorem cOld_nodup (R : Par) : R.cOld.Nodup := ((List.nodup_finRange 256).sublist List.filter_sublist).sublist List.filter_sublist
theorem zeroAt_fit {f : Nat} {C : List Id} (h : C.length ≤ f) (m c) (L : List Id) : FitS f L (AW.zeroAt f C m c) .zero := by
  refine ⟨fun n => ?_, fun n => ?_⟩ <;> simp only [AW.zeroAt, Sec.zero] <;> split
  · exact ⟨_, AW.zero1_poly ptP h _, fun _ _ => rfl, by simp only [AW.zero1]; grind⟩
  · exact Fit.const ..
  · exact ⟨_, AW.zero1_poly ptQ h _, fun _ _ => rfl, by simp only [AW.zero1]; grind⟩
  · exact Fit.const ..
/-- On the first set a family reveals its visible part. -/
theorem vis_old (F : AW.Fam) (u : Us N) (x) (y : Sec) {c : Id} (h : c ∈ F.C0) : (F.vis u x c).add (y.at F.C0 c) = F.a c := by
  refine PB.Alg.sec_ext (fun n => ?_) fun n => ?_
  · simp only [AW.Fam.vis, Sec.add, Sec.at, AW.zeroAt, AW.zero1, ell_pt ptP h]; grind
  · simp only [AW.Fam.vis, Sec.add, Sec.at, AW.zeroAt, AW.zero1, ell_pt ptQ h]; grind
theorem tru_at {m F} (h : z.1.shs[m]? = some F) (c : Id) :
    tru k z m c = (F.vis z.2.1 (false, m) c).add ((AW.hidS k z.1 m).at F.C0 c) := by simp only [tru, StS.tru, h]
/-- z' holds the families of z. -/
structure Grows (z z' : ZF N) : Prop where
  shs : ∀ (m : Nat) F, z.1.shs[m]? = some F → z'.1.shs[m]? = some F ∧ rawAt z'.2.1 (false, m) = rawAt z.2.1 (false, m) ∧ z'.1.C m = z.1.C m
  bats : ∀ (b : Nat) B, z.1.h.bats[b]? = some B → z'.1.h.bats[b]? = some B
  rd : ∀ b x, z.1.rd b = some x → z'.1.rd b = some x ∧ rawAt z'.2.1 (true, b) = rawAt z.2.1 (true, b)
  kr : z'.1.h.kr = z.1.h.kr
theorem Grows.tru (G : Grows z z') {m F} (h : z.1.shs[m]? = some F) : tru k z' m = tru k z m := funext fun c => by
  rw [tru_at h, tru_at (G.shs m F h).1]; simp only [AW.Fam.vis, AW.hidS, (G.shs m F h).2.1, G.kr]
theorem Grows.sto (G : Grows z z') {x : Nat × Vec} {F} (h : z.1.shs[x.1]? = some F) : sto k z' x = sto k z x := funext fun c => by
  unfold AB.sto; rw [G.tru h]
theorem Shr.grow {m} (a : Shr k σ z m r) (G : Grows z z') (c : σ'.C m = σ.C m ∧ σ'.sh m = σ.sh m ∧ σ'.vq = σ.vq) : Shr k σ' z' m r := by
  obtain ⟨F, f1, f2⟩ := a.fam
  have t := G.tru (k := k) f1
  exact ⟨a.kind, a.cs, ⟨F, (G.shs m F f1).1, f2⟩, t ▸ a.O, by rw [c.1, (G.shs m F f1).2.2]; exact a.C, by rw [c.1, c.2.1, t]; exact a.sh,
    fun q => by subst q; rw [t, G.kr, c.2.2]; exact a.key rfl⟩
theorem Bat.grow {n b c0 B V F} (a : Bat E k σ z n b r c0 B V) (G : Grows z z') (c : σ'.par n = σ.par n) (h : z.1.shs[(σ.par n).1]? = some F) :
    Bat E k σ' z' n b r c0 B V := by
  obtain ⟨V0, v1, v2⟩ := a.rd
  refine ⟨a.kind, a.cs, G.bats b B a.bat, ⟨V0, c ▸ (G.rd b _ v1).1, v2.trans ?_⟩, a.dim, a.pub, a.out, a.fit⟩
  have t : z'.1.tru k z'.2.1 (σ.par n).1 = z.1.tru k z.2.1 (σ.par n).1 := G.tru h
  unfold StS.full AW.Fam.vis; rw [c, t, (G.rd b _ v1).2]
theorem count_new {l : List VS} {n : Nat} {r' : VS} (e : l[n]? = some r) (h : r.1.cs = none) (h' : r'.1.cs.isSome) :
    (l.set n r').countP (·.1.cs.isSome) = l.countP (·.1.cs.isSome) + 1 := by
  induction l generalizing n with
  | nil => cases e
  | cons a l ih =>
    cases n with
    | zero => cases e; simp [h, h']
    | succ n => have := ih (n := n) e; simp only [List.set_cons_succ, List.countP_cons]; omega
theorem upd_some {β : Type} {g : Nat → Option β} {n m : Nat} {x y : β} (h : E2E.upd g n (some x) m = some y) : (m = n ∧ y = x) ∨ (m ≠ n ∧ g m = some y) := by
  unfold E2E.upd at h; split at h
  · exact .inl ⟨‹_›, (Option.some.inj h).symm⟩
  · exact .inr ⟨‹_›, h⟩
theorem stored_reply {g : VH} {n i y a m l p k' d} : VH.Stored ((.reply n i y, a) :: g) m l p k' d ↔ g.Stored m l p k' d := by simp [VH.Stored]
theorem formed_reply {g : VH} {n i y a m l w v} : VH.Formed ((.reply n i y, a) :: g) m l w v ↔ g.Formed m l w v := by simp [VH.Formed]
end
variable {c : Cx} {h : VHA} {s : S1} {σ : SE} {z : c.Z} {τ : Tb} (A : At c h s σ z τ) {n : Nat} {r : VS} (e : s.runs[n]? = some r)
  (cs0 : r.1.cs = none) (md : r.1.md ≠ some false)
include A e cs0
/-- A run before its first pass has no family, and there is room for one. -/
theorem At.fresh : σ.ix n = none ∧ σ.blk n = none ∧ σ.ns + σ.nb < c.cap.run := by
  refine ⟨Option.eq_none_iff_forall_ne_some.2 fun m q => ?_, Option.eq_none_iff_forall_ne_some.2 fun m q => ?_, ?_⟩
  · obtain ⟨-, ⟨y, y1, y2⟩, -⟩ := A.r.ix n m q
    cases e.symm.trans y1; have := y2.cs; rw [cs0] at this; cases this
  · obtain ⟨-, ⟨y, _, _, _, y1, y2⟩, -⟩ := A.r.blk n m q
    cases e.symm.trans y1; have := y2.cs; rw [cs0] at this; cases this
  · have a := count_new (r' := ({ r.1 with cs := some [] }, r.2)) e cs0 rfl
    have b := List.countP_le_length (p := fun x : VS => x.1.cs.isSome) (l := s.runs.set n ({ r.1 with cs := some [] }, r.2))
    have d := congrArg List.length A.base.pars
    have := A.hs.len; have := A.r.len.2.2.1
    rw [List.length_set] at b; rw [List.length_map] at d; omega
include md
theorem At.unpassed : (∀ i cs, ¬ (flat h).Passed n i cs) ∧ (∀ i p k d, ¬ (flat h).Stored n i p k d) ∧ ∀ i w v, ¬ (flat h).Formed n i w v := by
  have a : ∀ i cs, ¬ (flat h).Passed n i cs := fun i cs p => by
    have := (((A.base.run n r e).pass i cs p).2.2.resolve_left md).2
    rw [cs0] at this; split at this
    · cases this.1
    · cases this
  exact ⟨a, fun i p k d x => let ⟨_, _, _, y, _⟩ := A.hs.sto n i p k d x; a _ _ y,
    fun i w v x => let ⟨_, _, _, _, _, _, _, _, y, _⟩ := A.hs.formed n i w v x; a _ _ y⟩
omit md
/-- **The link after the first pass of a run that loads.** -/
theorem At.fix (hn : n ∈ σ.lin) (nk : r.1.R.kind ≠ .keygen) {r' : VS} {y' : HR} {σ' : SE} {z' : c.Z} {i rp M o o' cs f}
    (same : r'.1.R = r.1.R ∧ r'.1.cs.isSome ∧ r'.1.md = r.1.md ∧ r'.2.κ = r.2.κ ∧ r'.2.K = r.2.K) (G : Grows z z')
    (hz : z'.1.tie = z.1.tie ∧ z'.1.h.phs = z.1.h.phs ∧ z'.1.h.ret = z.1.h.ret ∧ z'.1.h.msgs = z.1.h.msgs)
    (hσ : σ' = { σ with ns := σ'.ns, nb := σ'.nb, ix := σ'.ix, blk := σ'.blk, C := σ'.C, sh := σ'.sh })
    (old : ∀ m, m < σ.ns → σ'.C m = σ.C m ∧ σ'.sh m = σ.sh m)
    (new : (σ'.ix = E2E.upd σ.ix n (some σ.ns) ∧ σ'.blk = σ.blk ∧ σ'.ns = σ.ns + 1 ∧ σ'.nb = σ.nb ∧ Shr c.k σ' z' σ.ns r') ∨
      (σ'.ix = σ.ix ∧ σ'.blk = E2E.upd σ.blk n (some σ.nb) ∧ σ'.ns = σ.ns ∧ σ'.nb = σ.nb + 1 ∧ ∃ c0 B V, Bat c.E c.k σ' z' n σ.nb r' c0 B V))
    (len : z'.1.shs.length = σ'.ns ∧ z'.1.h.bats.length = σ'.nb) (rd : ∀ b, z'.1.rd b ≠ none ↔ b < σ'.nb)
    (bsum : (z'.1.h.bats.map (·.K / 4)).sum ≤ VH.blocks ((.reply n i rp, .out (.pass o' cs f)) :: flat h)) :
    Link c.E c.k c.j ((.q (.reply n i rp) M, .a (.out (.pass o' cs f))) :: h, ⟨{ s.v with out := upd2 s.v.out n i o }, s.runs.set n r', s.nk⟩)
      (σ'.put n (r'.1, y'), z') τ := by
  have L := A.r; have H := A.hs
  obtain ⟨f1, f2, -⟩ := A.fresh e cs0
  obtain ⟨-, u2, u3⟩ := A.unpassed e cs0 (L.has n hn r e).1
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have ec : σ'.c = σ.c := by rw [hσ]
  have el : σ'.lin = σ.lin := by rw [hσ]
  have li : ∀ {m}, m ∈ σ'.lin ↔ m ∈ σ.lin := by intro m; rw [el]
  have eo : σ'.own = σ.own := by rw [hσ]
  have ep : σ'.par = σ.par := by rw [hσ]
  have ee : σ'.e = σ.e := by rw [hσ]
  have ev : σ'.vq = σ.vq := by rw [hσ]
  have ixo : ∀ m, m ≠ n → σ'.ix m = σ.ix m := fun m q => by rcases new with a | a <;> rw [a.1]; exact if_neg q
  have bko : ∀ m, m ≠ n → σ'.blk m = σ.blk m := fun m q => by rcases new with a | a <;> rw [a.2.1]; exact if_neg q
  have fam : ∀ {m x}, σ.ix m = some x → x < σ.ns ∧ ∃ F, z.1.shs[x]? = some F := fun {m x} q =>
    let ⟨_, ⟨_, _, y⟩, _⟩ := L.ix m x q; let ⟨F, a, _⟩ := y.fam; ⟨L.len.1 ▸ (List.getElem?_eq_some_iff.1 a).1, F, a⟩
  have ld : ∀ {m y}, m ∈ σ.lin → s.runs[m]? = some y → y.1.R.kind ≠ .keygen → ∃ F, z.1.shs[(σ.par m).1]? = some F := fun a b d =>
    let ⟨_, _, _, _, _, q, _⟩ := A.loads a b d; (fam q).2
  have arm : ∀ {m y}, m ∈ σ.lin → s.runs[m]? = some y → y.1.md = some true →
      ∃ x, σ'.e = some x ∧ y.2.κ = kap c.k x ∧ ∀ l : Id, l.val < 128 → y.2.K l = sto c.k z' (σ'.par m) l := fun {m y} a b d => by
    obtain ⟨F, q⟩ := ld a b fun w => by have := (A.base.run m y b).md.1 (by rw [w]; nofun); rw [this] at d; cases d
    rw [ee, ep, G.sto q]; exact (L.has m a y b).2.2 d
  have fs : VH.firsts ((.reply n i rp, .out (.pass o' cs f)) :: flat h) .keygen = (flat h).firsts .keygen := H.firsts_same fun m q w => by
    cases q; rw [A.par e] at w; exact absurd (Option.some.inj w) nk
  have pos : σ.ns ≠ 0 := fun q => Nat.not_le.2 (A.late hn) (L.len.2.2.2.1 q)
  refine ⟨⟨⟨?_, (congrArg (·.nk) ec).trans L.blind.2.1, (congrArg (·.v.kinds) ec).trans L.blind.2.2⟩, fun m hm => ?_, 
    fun p q => (congrArg (·.v.disk p) ec).trans (L.disk p ((congrFun eo p).symm.trans q)), fun m => ?_, fun p q => ?_,
    fun m hm m' k' d q => ?_, fun m x q => ?_, fun m x q => ?_, fun m hm x hx => ?_, fun m x y l p k' d h1 h2 h3 => ?_,
    by rw [hσ]; exact L.sd, ⟨len.1, len.2, ?_, ?_⟩, rd, bsum⟩, ?_⟩
  · show (σ'.c.runs.set n _).map _ = (s.runs.set n r').map _
    rw [List.map_set, List.map_set, ec, L.blind.1]
  · replace hm : m ∉ σ.lin := mt li.2 hm
    have q : n ≠ m := fun w => hm (w ▸ hn)
    show (σ'.c.runs.set n _)[m]? = (s.runs.set n r')[m]? ∧ σ'.c.v.out m = upd2 s.v.out n i o m ∧ σ'.c.v.key m = s.v.key m
    rw [List.getElem?_set_ne q, List.getElem?_set_ne q, ec, upd2, E2E.upd, if_neg q.symm]; exact L.off m hm
  · show m ∈ σ'.lin ↔ ∃ n0, (VH.firsts (_ :: flat h) .keygen)[c.j]? = some n0 ∧ VH.Root (_ :: flat h) m n0
    rw [el, fs, L.lin]
    exact exists_congr fun n0 => and_congr_right fun a =>
      ⟨(Le.cons _ _).root, H.root_cons (q := .reply n i rp) nofun nofun (H.firsts_lt (List.mem_of_getElem? a))⟩
  · show σ'.own p = some q ↔ ∃ m l k', VH.Stored (_ :: flat h) m l p k' q.1.2 ∧ σ'.ix m = some q.1.1 ∧ _
    simp only [eo, stored_reply, L.own]
    exact exists_congr fun m => exists_congr fun l => exists_congr fun k' => and_congr_right fun a => by rw [ixo m fun w => u2 _ _ _ _ (w ▸ a)]
  · have w := H.parent_cons (q := .reply n i rp) nofun nofun q
    have := L.par m (li.1 hm) m' k' d w
    show σ'.ix m' = some (σ'.par m).1 ∧ (σ'.par m).2 = d
    rw [ep, ixo m' fun x => by rw [x, f1] at this; cases this.1]; exact this
  · replace q : σ'.ix m = some x := q
    by_cases w : m = n
    · subst w
      rcases new with a | a
      · rw [a.1, E2E.upd, if_pos rfl] at q; cases q
        refine ⟨li.2 hn, ⟨r', List.getElem?_set_self lt, a.2.2.2.2.set ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩⟩, fun m' b => byContradiction fun d => ?_⟩
        exact Nat.lt_irrefl _ (fam ((ixo m' d).symm.trans b)).1
      · rw [a.1, f1] at q; cases q
    · rw [ixo m w] at q
      obtain ⟨a, ⟨y, y1, y2⟩, d⟩ := L.ix m x q
      have t := old x (fam q).1
      refine ⟨li.2 a, ⟨y, (List.getElem?_set_ne (Ne.symm w)).trans y1, y2.grow G ⟨t.1, t.2, ev⟩⟩, fun m' b => ?_⟩
      replace b : σ'.ix m' = some x := b
      rcases new with a | a <;> rw [a.1] at b
      · exact (upd_some b).elim (fun v => absurd (fam q).1 (v.2 ▸ Nat.lt_irrefl _)) fun v => d m' v.2
      · exact d m' b
  · replace q : σ'.blk m = some x := q
    have bl : ∀ {m x}, σ.blk m = some x → x < σ.nb := fun {m x} q =>
      let ⟨_, ⟨_, _, _, _, _, y⟩, _⟩ := L.blk m x q; L.len.2.1 ▸ (List.getElem?_eq_some_iff.1 y.bat).1
    by_cases w : m = n
    · subst w
      rcases new with a | ⟨_, a, _, _, c0, B, V, b⟩
      · rw [a.2.1, f2] at q; cases q
      · rw [a, E2E.upd, if_pos rfl] at q; cases q
        refine ⟨li.2 hn, ⟨r', c0, B, V, List.getElem?_set_self lt, b.set ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl⟩, fun m' b => byContradiction fun d => ?_⟩
        exact Nat.lt_irrefl _ (bl ((bko m' d).symm.trans b))
    · rw [bko m w] at q
      obtain ⟨a, ⟨y, c0, B, V, y1, y2⟩, d⟩ := L.blk m x q
      obtain ⟨F, t⟩ := ld a y1 (by rw [y2.kind]; nofun)
      refine ⟨li.2 a, ⟨y, c0, B, V, (List.getElem?_set_ne (Ne.symm w)).trans y1, y2.grow G (congrFun ep m) t⟩, fun m' b => ?_⟩
      replace b : σ'.blk m' = some x := b
      rcases new with a | a <;> rw [a.2.1] at b
      · exact d m' b
      · exact (upd_some b).elim (fun v => absurd (bl q) (v.2 ▸ Nat.lt_irrefl _)) fun v => d m' v.2
  · replace hm := li.1 hm
    show _ ∧ (_ → if _ then (σ'.blk m).isSome = true else (σ'.ix m).isSome = true) ∧ _
    rcases get_set e hx with ⟨rfl, rfl⟩ | ⟨w, q⟩
    · refine ⟨same.2.2.1 ▸ (L.has m hm r e).1, fun _ => ?_, by rw [same.2.2.1, same.2.2.2.1, same.2.2.2.2]; exact arm hm e⟩
      rcases new with a | ⟨_, a, _, _, c0, B, V, b⟩
      · rw [if_neg (by rw [a.2.2.2.2.kind]; unfold kindOf; split <;> nofun), a.1, E2E.upd, if_pos rfl]; rfl
      · rw [if_pos b.kind, a, E2E.upd, if_pos rfl]; rfl
    · exact ⟨(L.has m hm x q).1, by rw [ixo m w, bko m w]; exact (L.has m hm x q).2.1, arm hm q⟩
  · have h3 := stored_reply.1 h3
    have w : m ≠ n := fun w => u2 _ _ _ _ (w ▸ h3)
    have h1 : σ.ix m = some x := (ixo m w).symm.trans h1
    obtain ⟨F, t⟩ := (fam h1).2
    show ∃ v, σ'.e = some v ∧ _
    rw [ee, G.sto (x := (x, d)) t]
    exact L.key m x y l p k' d h1 ((List.getElem?_set_ne (Ne.symm w)).symm.trans h2) h3
  · have := count_new e cs0 same.2.1; have := L.len.2.2.1
    show σ'.ns + σ'.nb ≤ (s.runs.set n r').countP _
    rcases new with a | a <;> omega
  · refine iff_of_false (show σ'.ns ≠ 0 from ?_) (Nat.not_le.2 (A.late hn))
    rcases new with a | a <;> omega
  · refine A.f.frame (PB.Rf.Ext.refl τ) (fun _ _ _ _ => formed_reply) (fun x m => (List.mem_cons.1 m).elim (fun w => w ▸ id) (A.f.live x))
      (fun x y m => .inl ((List.mem_cons.1 m).resolve_left nofun)) ⟨by rw [hσ]; rfl, ee, by rw [hσ]; rfl, .inr ev⟩ hz (G.kr ▸ A.f.kr)
      ⟨fun m q => li.2 q, fun m q => .inl (li.1 q)⟩ ⟨fun m b q => (bko m fun w => by rw [w, f2] at q; cases q).trans q, fun m b q => ?_⟩
    by_cases w : m = n
    · exact .inr (w ▸ u3)
    · exact .inl ((bko m w).symm.trans q)

end E2E.AB
