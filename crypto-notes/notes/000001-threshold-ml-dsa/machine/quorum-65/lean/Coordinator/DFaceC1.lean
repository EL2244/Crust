import Coordinator.DTru
import Honest.FChalIx
import Honest.FGen
/-! What an active holder reads of the batch. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {b : Bat} {i : Place}

theorem fc_n {I : List Nat} (h : Shape I) : 1 ≤ (nonces I).length ∧ (nonces I).length ≤ 3 := by
  obtain ⟨-, s2, s3, -⟩ := h
  unfold nonces; rw [List.length_map, List.length_dropLast]; omega
theorem sok_of {req M pub yp : Bytes} (h : Reads s req M pub yp) : SOk s := by
  obtain ⟨num, N, c, -, f1, f2, n1, sr, lt, nd, -⟩ := h.pub
  have no := Hon.fo_nodup sr
  have lo : ∀ i ∈ s.S, i.val < 128 := fun i hi => by have := lt i hi; omega
  have ln : (s.S.map (·.val)).length ≤ (List.range 128).length :=
    (nodup_map_of_injOn _ no fun _ _ _ _ e => Fin.ext e).length_le_of_subset fun a m => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m; exact List.mem_range.2 (lo j hj)
  rw [List.length_map, List.length_range] at ln
  have sh := h.req.2.2.1
  refine ⟨no, placePt_distinct (by decide) no (.inl lo), placePt_distinct (by decide) no (.inl lo), lo, ⟨f1, f2, by omega, ln⟩,
    (fc_n sh).1, (fc_n sh).2, fun g hg => ?_⟩
  unfold back
  rw [List.drop_eq_nil_of_le (by rw [List.length_dropLast]; have := sh.2.2.1; omega)]; rfl
theorem fc_picks {A : Mat} {μ : Y} {ψ : List FP} {L : List (Sig.NP Int × Sig.NP Int)}
    (h : (evalH o.H (pickSeed o.E A μ ψ (tab s.n s.w).zipIdx)).mapM id = some L) : L.length = s.n ∧ ∀ g, g < 2 * s.n →
      (flatP L).getD g 0 ∈ ((pickPts A μ (wShift A (s.w (g / 2)) (o.H (gPt ψ (g / 2))))).map o.H).map o.E.chal := by
  rw [(Hon.lb_seed o.H ..).2] at h
  have e := Hon.lb_mapM h
  have hl : L.length = s.n := by
    have := congrArg List.length e
    simp only [List.length_map, List.length_zipIdx, PB.Alg.tab_len] at this; exact this.symm
  refine ⟨hl, fun g hg => ?_⟩
  obtain ⟨p, hp, hv⟩ := (Hon.lb_flat (0 : Sig.NP Int) L).2 g (by omega)
  have hj : g / 2 < s.n := by omega
  have e' := congrArg (·[g / 2]?) e
  simp only [List.getElem?_map, List.getElem?_zipIdx, hp, tab, List.getElem?_range hj, Option.map_some, Nat.zero_add,
    Option.some.injEq] at e'
  have t := Hon.lb_sel e'
  rcases hv with v | v <;> rw [v]
  · exact t.1
  · exact t.2
theorem cs_len : (b.cs o s).length = 2 * s.n := by
  unfold Bat.cs
  split
  · next L e => rw [(Hon.lb_flat (0 : Sig.NP Int) L).1, (fc_picks e).1]
  · exact List.length_replicate
/-- The points of the selection read w below 1,536 only. -/
theorem fc_pts (A : Mat) (μ y : Y) {w w' : Nat → Fq} (h : ∀ m, m < 1536 → w m = w' m) :
    pickPts A μ (wShift A w y) = pickPts A μ (wShift A w' y) := by
  have e : ∀ k i, i < 6 → ∀ j, j < 256 → Sig.Assemble.pk A (wShift A w y) k i j = Sig.Assemble.pk A (wShift A w' y) k i j := fun k i hi j hj => by
    unfold Sig.Assemble.pk wShift; rw [h _ (by omega)]
  have sc : Sig.Assemble.score A (wShift A w y) = Sig.Assemble.score A (wShift A w' y) := funext fun k => by
    unfold Sig.Assemble.score
    exact Sig.sumTo_congr fun i hi => Sig.sumTo_congr fun j hj => by rw [e k i hi j hj]
  unfold pickPts best32
  rw [sc]
  refine List.map_congr_left fun k _ => congrArg _ (Sig.Encode.w1Encode_congr fun i j hi hj => ?_)
  unfold Sig.Assemble.w1Of; rw [e k i hi j hj]
theorem fc_par (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) : HasSlot o U s b i (proc P b i) ∧ b.hd.kh = some s.k ∧
    s.S = (U.par b.hd).S ∧ s.f = (U.par b.hd).f ∧ s.T = (U.com b.hd.desc).t ∧ s.need = (U.com b.hd.desc).need s.S.length ∧
    Truth (U.par b.hd) b.x b.d b.live b.a b.ka b.fam b.kf := B.par i h.1 _ h.2.1 h.2.2.1 h.2.2.2.1
theorem fc_shape (B : Base o U s hon P b) : Shape s.I ∧ phNo s.I < 24 := let ⟨_, _, _, _, _, _, r⟩ := B.sheet; ⟨r.req.2.2.1, r.req.2.2.2.1⟩
theorem fc_ok (B : Base o U s hon P b) : SOk s := let ⟨_, _, _, _, _, _, r⟩ := B.sheet; sok_of r
theorem fc_valid {Q : SP} (h : HasSlot o U s b i Q) {cs} (c : Q.cs = some cs) : (U.par b.hd).valid cs = (List.range 80).filter b.live :=
  List.filter_congr fun t _ => (h.cs cs c).1 t
/-- What an active holder reads of the batch, and the values at 0. -/
theorem act_facts (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) : let Q := proc P b i; let R := U.par b.hd
    HasSlot o U s b i Q ∧ R.Ok ∧ b.hd.kind = .batch ∧ b.hd.kh = some s.k ∧ s.S = R.S ∧ s.f = R.f ∧ s.partySlotAt i = R.partySlot i ∧ mates U Q.hd Q.i = s.peers i ∧
    (∀ φ : RPhase, φ.I = s.I → φ.over = false → ∀ un sk, phaseAt { Q with unused := un, psk := sk, phases := Q.phases ++ [φ] } (phNo s.I) = some (φ, Q.phases.length)) ∧
    ∃ cs, Q.cs = some cs ∧ cs.length = R.k + 9 ∧ R.kits cs s.I = b.kits s ∧
      ∀ ψ, evalH o.H (picksOf o.E (o.E.xa s.k.ρ) R cs Q.wh (s.mu o) ψ s.I) =
        ((evalH o.H (pickSeed o.E (o.E.xa s.k.ρ) (s.mu o) ψ (tab s.n s.w).zipIdx)).mapM id).map flatP := by
  intro Q R
  obtain ⟨st, kh, eS, ef, -⟩ := fc_par B h
  obtain ⟨-, -, -, ⟨-, kb, cs, c1, c2⟩, -, un, -⟩ := h
  have eh : Q.hd = b.hd := st.me.1
  obtain ⟨⟨-, s2, -, s4, -⟩, -⟩ := fc_shape B
  have ok : (U.par Q.hd).Ok := st.inv.ok
  have c2 : cs.length = (U.par Q.hd).k + 9 := c2
  rw [eh] at ok c2
  refine ⟨st, ok, eh ▸ kb, kh, eS, ef, by unfold Sheet.partySlotAt Par.partySlot; rw [eS, ef], ?_, fun φ hφ ho u k => ?_, cs, c1, c2, ?_, fun ψ => ?_⟩
  · unfold mates Sheet.peers; rw [eh, eS, show Q.i = i from st.me.2.1]
  · show List.find? _ (Q.phases ++ [φ]).zipIdx = _
    rw [List.zipIdx_append, List.find?_append, List.find?_eq_none.2 fun y hy c => ?_]
    · simp [hφ, ho]
    · obtain ⟨⟨-, t2, -, t4, -⟩, t⟩ := st.inv.spent _ (List.fst_mem_of_mem_zipIdx hy)
      have e := (of_decide_eq_true c).1
      have e' : y.1.I.getLastD 0 = s.I.getLastD 0 := by unfold phNo at e; omega
      exact t _ (Hon.last_mem t2) (e' ▸ un _ (Hon.last_mem s2))
  · unfold Par.kits Bat.kits; rw [fc_valid st c1]; rfl
  · rw [picksOf, Skel.Prog.map, Hon.lb_bind o.H (Hon.lb_seed o.H ..).1, (Hon.lb_seed o.H ..).2, (Hon.lb_seed o.H ..).2]
    refine congrArg (fun l : List (Option (Sig.NP Int × Sig.NP Int)) => (l.mapM id).map flatP) (List.ext_getElem? fun j => ?_)
    by_cases hj : j < (nonces s.I).length
    · have en : (nonces s.I).getD j 0 = (nonces s.I)[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      have e := fun y => fc_pts (o.E.xa s.k.ρ) (s.mu o) y ((st.cs cs c1).2.2 j hj)
      rw [en] at e
      simp only [List.getElem?_map, List.getElem?_zipIdx, tab, Sheet.n, List.getElem?_range hj, List.getElem?_eq_getElem hj, Option.map_some]
      exact congrArg some (congrArg (fun l => selOf o.E l (l.map o.H)) (e _))
    · rw [List.getElem?_eq_none (by simp only [List.length_map, List.length_zipIdx]; omega),
        List.getElem?_eq_none (by simp only [List.length_map, List.length_zipIdx, PB.Alg.tab_len, Sheet.n]; omega)]
theorem fc_get (I ts : List Nat) (L : List (Sig.NP Int)) {g : Nat} (hg : g < L.length) :
    (withKits I ts L)[g]? = some ((nonces I).getD (g / 2) 0, 2 * ts.getD (g / 2) 0 + g % 2, L.getD g 0) := by
  unfold withKits
  rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hg, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD (l := L),
    List.getElem?_eq_getElem hg]
  simp
theorem rows_len : (b.rows o s).length = 2 * s.n := by unfold Bat.rows withKits; rw [List.length_map, List.length_zipIdx, cs_len]
/-- The rows name nonces below 32 and sides of kits that are not empty. -/
theorem fc_rows (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) : b.opens o s = (b.rows o s).map (fun z => (z.2.1, Hon.vOf b.x b.d z)) ∧
    ∀ z ∈ b.rows o s, z.1 < 32 ∧ z.2.1 < 160 ∧ b.live (z.2.1 / 2) = true := by
  have st := (fc_par B h).1
  obtain ⟨-, -, -, ⟨-, -, cs, c1, -⟩, -, un, -⟩ := h
  have sh := (fc_shape B).1
  have n3 : s.n ≤ 3 := (fc_n sh).2
  have c : phNo s.I < ((U.par b.hd).valid cs).length / 3 :=
    Nat.lt_of_lt_of_le ((st.cs cs c1).2.1 _ (un _ (Hon.last_mem sh.2.1)) sh.2.2.2.1) (Nat.min_le_right ..)
  rw [fc_valid st c1] at c
  have t1 : (b.kits s).length = s.n := by unfold Bat.kits; rw [List.length_take, List.length_drop]; omega
  have lc : (b.cs o s).length = 2 * s.n := cs_len
  have len : (b.rows o s).length = 2 * s.n := rows_len
  refine ⟨?_, fun z hz => ?_⟩
  · have e : (b.rows o s).map (·.2.1) = sides (b.kits s) := List.ext_getElem? fun g => by
      by_cases hg : g < (b.cs o s).length
      · rw [List.getElem?_map, Bat.rows, fc_get _ _ _ hg, Hon.sides_get _ _ (by omega)]; rfl
      · rw [List.getElem?_eq_none (by rw [List.length_map]; omega), List.getElem?_eq_none (by rw [Hon.sides_len]; omega)]
    rw [Bat.opens, ← e, List.zip_map']
  · obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hz
    have hl : g < (b.cs o s).length := by have := (List.getElem?_eq_some_iff.1 hg).1; omega
    rw [Bat.rows, fc_get _ _ _ hl] at hg
    obtain rfl := Option.some.inj hg
    have hm : (b.kits s).getD (g / 2) 0 ∈ b.kits s := by
      have : g / 2 < (b.kits s).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; exact List.getElem_mem this
    have a := List.mem_filter.1 (List.mem_of_mem_drop (List.mem_of_mem_take hm))
    have a1 := List.mem_range.1 a.1
    refine ⟨PB.Alg.getD_lt (fun y hy => ?_) (by decide) _, ?_, ?_⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy; exact Nat.mod_lt _ (by decide)
    · show 2 * _ + g % 2 < 160; omega
    · show b.live ((2 * _ + g % 2) / 2) = true
      rw [show ∀ u, (2 * u + g % 2) / 2 = u from fun u => by omega]; exact a.2
end Threshold.Moulin.Out
