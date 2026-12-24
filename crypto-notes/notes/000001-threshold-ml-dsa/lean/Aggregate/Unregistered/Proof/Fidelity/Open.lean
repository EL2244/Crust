import Aggregate.Circuit.Proof.Fidelity.Open
import Aggregate.Unregistered.Statement.Fidelity.Open
open Aggregate.Iop.Inner

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Finset hiding val

namespace Aggregate.Iop.Fidelity.Opening.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.InnerGame hiding openingQ
open Aggregate.Iop.InnerGame.Any (openingQ)
open Aggregate.Iop.Fidelity.Walk hiding rounds val
open Aggregate.Iop.Fidelity.Top (Tied Vals IsClaim IsPoint PcsClaim)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R}

variable (φ) in
theorem spec_alignment (H : RoundClaims X σ) (u h : Lc R) (pr pc ps s : List (Lc R))
    (cs : List (PcsClaim R)) (g : Inner.Group) :
    Spec X σ (alignment X.O u h pr pc ps s cs) fun _ => ∀ cl : Fin 7 → Inner.Claim E4,
      List.Forall₂ (Top.IsClaim φ σ g) cs (List.ofFn cl) → pr.length = g.logMsg →
      pc.length = g.kappa → ps.length = 6 →
      Walk.val φ σ h = (∑ t : Fin 7, Walk.val φ σ u ^ (t : ℕ) * eqPt g.logMsg (cl t).prow (vals φ σ pr) *
        Open.ext g.kappa (cl t).wcol (vals φ σ pc) * Open.ext 6 (cl t).wbit (vals φ σ ps)) *
        ∑ b : Fin 64, eqv 6 (vals φ σ ps) b * vals φ σ s b := by
  refine spec_flush.bind fun _ => (spec_low φ ps).bind fun ls => spec_flush.bind fun _ =>
    (spec_low φ pc).bind fun lc => spec_flush.bind fun _ => (spec_fold φ H s ps ls).bind fun f =>
    (V.eachAt _ _ cs fun c _ => spec_tables φ H pc ps lc ls c).bind fun a0 =>
    (spec_factors φ pr _ a0).bind fun a1 => (spec_factors φ pc _ a1).bind fun a2 =>
    (spec_factors φ ps _ a2).bind fun a3 => (spec_need _).bind fun _ =>
    (spec_batch φ u _).bind fun w => (V.assertMul φ w f h).mono
      fun _ _ hm hw hn h3 h2 h1 h0 hf _ hlc _ hls _ cl hcl hr hc hs => ?_
  obtain ⟨l7, hat⟩ := List.forall₂_iff_get.1 hcl
  rw [List.length_ofFn] at l7
  simp only [List.length_map, l7] at h1 h2 h3
  obtain ⟨l1, h1⟩ := h1 (h0.1.trans l7)
  obtain ⟨l2, h2⟩ := h2 l1
  obtain ⟨l3, h3⟩ := h3 l2
  rw [← hm, hw, hf.2 hls, hs, Open.ext, List.length_map, l3,
    ← Fin.sum_univ_eq_sum_range (fun t => Walk.val φ σ u ^ t * vals φ σ (a3.map fun x => x.getD []) t) 7]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    have ht := t.2
    have tc : t.1 < cs.length := by omega
    obtain ⟨w1, w2, w3, _⟩ : Top.IsClaim φ σ g cs[t.1] (cl t) := by
      have := hat t tc (by rw [List.length_ofFn]; exact ht)
      rwa [List.get_ofFn] at this
    have e3 : vals φ σ (a3.map fun x => x.getD []) t = ov φ σ (a3.getD t none) := by
      rw [V.vals_map φ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega : t.1 < a3.length)]
      have := List.all_eq_true.1 hn a3[t.1] (List.getElem_mem _)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this
      rw [hx]; rfl
    have gm : ∀ F : PcsClaim R → Option (List (Lc R)), (cs.map F).getD t none = F cs[t.1] :=
      fun F => by rw [List.getD_eq_getElem _ _ (by simpa using tc), List.getElem_map]
    rw [e3, h3 t ht, h2 t ht, h1 t ht, gm, gm, gm,
      List.getD_eq_getElem _ _ (by omega : t.1 < a0.length), h0.2 t tc (by omega) hlc hls,
      ← weighs_ext φ X w1 hc, ← weighs_ext φ X w2 hs, eqPt_congr w3.2 fun _ _ => rfl]
    have ep : asPoint φ σ pr (some cs[t.1].pRow) = eqPt g.logMsg
        (fun i => Walk.val φ σ (cs[t.1].pRow.getD i [])) (vals φ σ pr) := by rw [← hr]; rfl
    rw [ep]; ring

noncomputable def second {Row : Type} (g : Inner.Group) (c : Open.Code) (ids : Finset ℕ) (f : Row → Row → ℕ → K)
    (cs : Fin 7 → Inner.Claim E4) (u : E4) : Prot (RunQ Row × E4) :=
  Open.rounds 0 (6 + g.kappa + g.logMsg) (∑ t : Fin 7, u ^ (t : ℕ) * (cs t).val) 0 0
    fun h pt _ => send (Fin 64 → E4) fun sl₁ =>
    check (h = (∑ t : Fin 7, u ^ (t : ℕ) * eqPt g.logMsg (cs t).prow (drop (6 + g.kappa) pt) *
      Open.ext g.kappa (cs t).wcol (drop 6 pt) * Open.ext 6 (cs t).wbit pt) *
        ∑ b : Fin 64, eqv 6 pt b * sl₁ b) <|
    switchQ c g.kappa ids 2 3 f (drop (6 + g.kappa) pt) (drop 6 pt) sl₁

theorem t_reduce1 (T : Tied X φ lb) (H : Steps X σ) (HR : RoundClaims X σ) (S : Sched)
    (hu : ∀ i < 64, (S.unfrob i).length = 64 ∧ ∀ z : Fin 64, X.wd ((S.unfrob i).getD z 0) ^ 2 ^ i = Fields.β z)
    (hk : 0 < S.g1.kappa) (cs : List (PcsClaim R)) (g : Inner.Group) (g1 : g.kappa = S.g1.kappa)
    (g2 : g.logMsg = S.g1.logMsg) :
    SpecT X σ (reduce1 X.O S cs) fun m r m' =>
      r.rho.length = S.g1.logMsg + S.g1.kappa ∧ r.col.length = S.g1.kappa ∧
      ∀ (Row : Type) (c : Open.Code) ids (f : Row → Row → ℕ → K) (cl : Fin 7 → Inner.Claim E4),
        c.n = g.logMsg → List.Forall₂ (IsClaim φ σ g) cs (List.ofFn cl) →
        ∃ G, Runs X (second g c ids f cl (look X φ m)) (.more 4 :: roundSteps X φ (6 + g.kappa + g.logMsg) ++
          listed 64 (vec 64) :: switchSteps X φ g.kappa) m (G, look X φ m') m' ∧
          GrpIs φ σ G r c g.kappa ids 2 3 f := by
  refine monoT (bindT (liftT (spec_need _)) fun _ => bindT (t_chal H) fun u =>
    bindT (liftT (spec_batch φ u _)) fun _ => bindT (t_plain (φ := φ) H HR _ _) fun pr =>
    bindT (t_plain (φ := φ) H HR _ _) fun pc => bindT (t_plain (φ := φ) H HR _ _) fun ps =>
    bindT (t_readList T H 64) fun s => bindT (liftT (spec_alignment φ HR u _ _ _ _ s cs g)) fun _ =>
      t_switch (φ := φ) H HR S hu _ hk pr.2 pc.2 s) ?_
  rintro - m r m' ⟨_, _, ⟨-, rfl⟩, u, m₁, hd, h0, _, ⟨hh, rfl⟩, pr, m₂, hr, pc, m₃, hc, ps, m₄, hs, s, m₅, hl,
    _, _, ⟨ha, rfl⟩, e1, e2, h⟩
  have lr := hr.length
  have lc := hc.length
  have ls := hs.length
  refine ⟨by rw [e1, List.length_append, lr, lc], e2, fun Row c ids f cl hn hcl => ?_⟩
  rw [← g1, ← g2] at *
  have all := hr.append (hc.append hs)
  set pt := shift 0 (vals φ σ (ps.2 ++ pc.2 ++ pr.2)) with hpt
  have p0 : ∀ b < 6, pt b = vals φ σ ps.2 b := fun b hb => by
    simp [hpt, shift, V.vals_append, ls, hb]
  have p1 : ∀ b < g.kappa, drop 6 pt b = vals φ σ pc.2 b := fun b hb => by
    simp [hpt, drop, shift, V.vals_append, ls, lc, hb]
  have p2 : ∀ b, drop (6 + g.kappa) pt b = vals φ σ pr.2 b := fun b => by
    simp [hpt, drop, shift, V.vals_append, ls, lc, add_assoc]
  obtain ⟨G, hG, hI⟩ := h Row c ids 2 3 f (drop (6 + g.kappa) pt) (drop 6 pt) (fun z => vals φ σ s z) hl.1
    (lr.trans hn.symm) (fun i _ => p2 i) p1 fun _ => rfl
  obtain ⟨eu, ws, hw⟩ := look_eq (φ := φ) hd
  refine ⟨G, .more hw ?_, hI⟩
  have len : cs.length = 7 := by simpa using hcl.length_eq
  have e0 : ∑ t : Fin 7, Walk.val φ σ u ^ (t : ℕ) * (cl t).val = Walk.val φ σ h0 := by
    rw [hh, List.length_map, len, Finset.sum_range]
    refine sum_congr rfl fun t _ => ?_
    have ht : (t : ℕ) < cs.length := by rw [len]; exact t.2
    have := (List.forall₂_iff_get.1 hcl).2 t ht (by simp)
    rw [V.vals_map φ _ _ _ ht]
    exact congrArg _ (by simpa only [List.get_eq_getElem, List.getElem_ofFn] using this.2.2.2)
  rw [second, eu, e0]
  refine all.runs (by omega) 0 (hl.runs fun w hw => ?_)
  rw [show vec 64 w = fun z : Fin 64 => vals φ σ s z from funext fun z => hw z z.2]
  refine Runs.check ?_ hG
  rw [ha cl hcl lr lc ls]
  refine congrArg₂ (· * ·) (sum_congr rfl fun t _ => ?_) (sum_congr rfl fun b _ => ?_)
  · rw [← hpt, ext_point _ p0, ext_point _ p1, eqPt_congr (fun _ _ => rfl) fun k _ => p2 k]
  · rw [← hpt, V.eqv_congr p0]

theorem open_follows : OpenFollowsStmt := by
  intro R _ _ _ X lb φ S P ids₂ ids₃ H F Row T _ wd e4 out pc cl
  obtain ⟨aa, ma, ab, mb, hl⟩ := F.two_levels
  obtain ⟨k0, m0, -, q0⟩ := F.g0
  obtain ⟨k1, m1, -, q1⟩ := F.g1
  simp only [steps, List.append_assoc, List.cons_append]
  rw [openingQ, hl, ← k0, ← k1]
  refine .more _ (.msg _ _ fun _ => fq_check _ (fq_switch H fun r hr => .more _ ?_))
  have := fun h pt x k hk => fq_rounds (Row := Row) (T := T) (U := RunQ Row × E4) (ss := listed 64 (vec 64) ::
    (switchSteps X φ P.g₁.kappa ++ (commitSteps X φ 4 S.a S.g0.logMsg S.g0.queries ++
      (.more 4 :: commitSteps X φ 5 S.b (S.g1.logMsg + 1) (S.a.queries + S.g1.queries) ++
        listed (2 ^ S.last) id :: drawnSteps X φ S.b.queries S.last)))) H 0
    (fun G => boundariesQ wd e4 P.pow out 0 [⟨S.a.fold, S.a.rate, S.a.queries, aa, ma⟩,
      ⟨S.b.fold, S.b.rate, S.b.queries, ab, mb⟩] r.1 (some G.1) G.2) k hk
    (6 + P.g₁.kappa + P.g₁.logMsg) h pt x
  rw [show 6 + P.g₁.kappa + S.g1.logMsg = 6 + P.g₁.kappa + P.g₁.logMsg by rw [m1]]
  refine this _ _ _ _ fun _ _ _ => .msg _ _ fun _ => fq_check _ (fq_switch H fun g hg => ?_)
  exact fq_boundaries H S F.ok wd e4 P.pow out aa ma ab mb r.1 g.1 g.2
    (by rw [hr]; exact ⟨m0, q0⟩) (by rw [hg]; exact ⟨m1, q1⟩)

theorem open_rows : OpenRowsStmt := by
  intro R _ _ X lb φ σ S P ids₂ ids₃ salt c1 c2 c3 c cs T hS F
  obtain ⟨H, J, -⟩ := rows_force K R X σ
  obtain ⟨HR, HP, HI, HQ⟩ := path_all.1 K R X lb σ T.laws hS
  obtain ⟨aa, ma, ab, mb, hlv⟩ := F.two_levels
  obtain ⟨n1, n2, n3, n4, -⟩ := Sched.ok_facts F.ok
  obtain ⟨l₁, l₂, l₃, o0, o1, i1, i2, i3, hd, hu⟩ := F.columns
  obtain ⟨⟨κ0, m0, r0, a0⟩, ⟨κ1, m1, r1, a1⟩, ids₀, ids₁, q0, q1, mp0, mp1, levels, pow⟩ := P
  obtain ⟨rfl, rfl, rfl, rfl⟩ := F.g0
  obtain ⟨rfl, rfl, rfl, rfl⟩ := F.g1
  obtain ⟨w0, w1, w2, p0, p1, p2⟩ := F.pow
  dsimp only at hlv hu w0 w1 w2 i1
  subst hlv hu
  have eA : S.g0.logMsg - S.a.fold = S.g1.logMsg := by omega
  have nl : S.last + S.b.fold = S.g1.logMsg + 1 := by unfold Sched.last; omega
  have pl : 0 < S.last := by unfold Sched.last; omega
  let k0 : Open.Code := ⟨S.g0.logMsg, S.g0.rate, S.g0.queries, a0, mp0⟩
  let k1 : Open.Code := ⟨S.g1.logMsg, S.g1.rate, S.g1.queries, a1, mp1⟩
  let kA : Open.Code := ⟨S.g0.logMsg - S.a.fold, S.a.rate, S.a.queries, aa, ma⟩
  let kB : Open.Code := ⟨S.g0.logMsg - S.a.fold + 1 - S.b.fold, S.b.rate, S.b.queries, ab, mb⟩
  have eB : kB.n = S.last := by simp only [kB, eA, Sched.last]
  refine monoT (bindT (liftT (bindM (spec_need _) fun _ => bindM (spec_need _) fun _ => spec_flush)) fun _ =>
    bindT (t_reduce0 T H HR S F.unfrob F.kappas.1 _ _ _ _) fun g0 => bindT (liftT spec_flush) fun _ =>
    bindT (t_reduce1 T H HR S F.unfrob F.kappas.2 cs ⟨_, _, S.g1.rate, a1⟩ rfl rfl) fun g1 =>
    bindT (t_tape T H J S p0 p1 p2) fun t => liftT (spec_closing T HR HP HI HQ salt S c1 c2 c3 g0 g1 t o0 o1
      i1 i2 i3 F.basis k0 k1 kA kB ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨eA, rfl, rfl⟩ ⟨eB, rfl, rfl⟩
      F.sets.1 F.sets.2.1 F.sets.2.2.1 F.sets.2.2.2 n3 nl n2 F.kappas.1 F.kappas.2 pl)) ?_
  rintro - m r m' ⟨_, _, ⟨⟨_, -, _, hc, -⟩, rfl⟩, g0, m₁, ⟨lr0, lc0, h0⟩, _, _, ⟨-, rfl⟩, g1, m₂,
    ⟨lr1, lc1, h1⟩, t, _, ⟨m₃, m₄, m₅, m₆, b0, bz, b1, bf, b2⟩, hcl, rfl⟩
  have d0 := b0.2.choose_spec.2.1
  have d1 := b1.2.choose_spec.2.1
  have hcl := hcl lc0 lr0 lc1 lr1 d0 d1 b2.1
  obtain ⟨⟨cA, cB⟩, ⟨s0, sA, s2, s3, sB⟩, -⟩ := id hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  constructor
  · simp only [Out.opened, List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp_apply]
    rintro o ((((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩)
    · exact ⟨by simp [Opn.read, Qv.opn], by simp [Opn.read, Qv.opn], s0 v hv hc.1.1⟩
    · exact ⟨by simp [Opn.read, Qv.opn], by simp [Opn.read, Qv.opn], sA v hv (by rw [cA, b0.1, eA]; rfl)⟩
    · exact ⟨by simp [Opn.read, Qv.opn], by simp [Opn.read, Qv.opn], s2 v hv hc.1.2⟩
    · exact ⟨by simp [Opn.read, Qv.opn], by simp [Opn.read, Qv.opn], s3 v hv hc.2⟩
    · exact ⟨by simp [Opn.read, Qv.opn], by simp [Opn.read, Qv.opn], sB v hv (by rw [cB, b1.1]; rfl)⟩
  intro Row T' _ wd e out pc cl ⟨⟨pcol, ec, vc⟩, ⟨pbit, eb, vb⟩, vr, vv⟩ hcs hsh
  rw [ec, eb] at h0
  obtain ⟨G0, R0, hG0⟩ := h0 Row k0 ids₀
    (fun r _ => column wd ids₀ r) pc rfl vc.2 vb.2 vr.2 vv
  obtain ⟨G1, R1, hG1⟩ := h1 Row k1 (ids₂ ∪ ids₃)
    (fun r₂ r₃ col => if col ∈ ids₂ then column wd ids₂ r₂ col else column wd ids₃ r₃ col) cl rfl hcs
  have := boundaries_run out hd (lA := ⟨S.a.fold, S.a.rate, S.a.queries, aa, ma⟩)
    (lB := ⟨S.b.fold, S.b.rate, S.b.queries, ab, mb⟩) (pow := pow) (look X φ m₂) hG0 hG1
    (by dsimp only [k0, k1]; omega) eA.symm rfl rfl n1 n2 pl eB (w0 ▸ b0) bz (w1 ▸ b1) bf (w2 ▸ b2) hcl hsh
  refine (Runs.after R0 (Runs.after R1 this)).congr rfl ?_ rfl rfl rfl
  simp only [steps, commitSteps, List.append_assoc, List.cons_append]
  rfl

theorem open_joint : OpenJointStmt := by
  intro R _ _ X lb φ σ Q Y S c Z salt T hS hY F ⟨z1, z2, z3, z4⟩ c1 main c2 c3 cs
  rw [hY]
  refine monoT (open_rows R X lb φ σ S _ _ _ salt c1 c2 c3 main cs T hS F) ?_
  rintro - m r m' ⟨h1, h2⟩ caps - -
  refine ⟨fun o ho => ?_, fun a cl Row _ wd e out ha hc he hh =>
    h2 Row _ wd e out a cl ha hc ⟨he 4 le_rfl, he 5 (by decide), hh⟩⟩
  obtain ⟨a, b, l, n, -, p⟩ := h1 o ho
  have ec : caps o.tree = ([[], c1, c2, c3, r.capA, r.capB].getD o.tree []).map (vk σ) := by
    generalize o.tree = i at a b
    interval_cases i <;> rfl
  refine ⟨a, _, z4 _ a b, ec ▸ l, n, ?_⟩
  have h0 : o.tree ≠ 0 := by omega
  rw [← T.word _ (z1 ▸ ((Sched.ok_facts F.ok).2.2.2.2.trans (by norm_num))), ← z1, List.reverse_replicate, ec]
  simp only [Ran.Any.Class.doms, Ran.entries, if_neg h0, ← z2, ← z3, l, Nat.mul_div_cancel_left _ (show 0 < 7 by decide)]
  exact p

end Aggregate.Iop.Fidelity.Opening.Any
