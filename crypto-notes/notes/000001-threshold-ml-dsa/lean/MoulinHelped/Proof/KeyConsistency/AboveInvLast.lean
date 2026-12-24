import Moulin.Proof.Chain.OneKey
import Moulin.Proof.Signer.Whole.AlgRead
import MoulinMajority.Proof.AlgFit
import MoulinHelped.Proof.KeyConsistency.AboveInv
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {z : Upst G}

theorem keyNo_mono {no no' : ℕ} (h : no ≤ no') : z.keyNo no ≤ z.keyNo no' := by
  unfold Upst.keyNo; exact (List.take_prefix_take_left h).sublist.countP_le
theorem keyNo_succ {no : ℕ} {I : SessionId G} {v : Party G → OutputShares} (h : z.1.committed[no]? = some (I, v))
    (hm : I.1 matches .keygen _) : z.keyNo (no + 1) = z.keyNo no + 1 := by
  unfold Upst.keyNo
  rw [List.take_add_one, h, Option.toList_some, List.countP_append, List.countP_singleton]
  exact congrArg _ (if_pos hm)
theorem keyNo_lt {no no' : ℕ} {I : SessionId G} {v : Party G → OutputShares} (h : z.1.committed[no]? = some (I, v)) (hm : I.1 matches .keygen _)
    (hlt : no < no') : z.keyNo no < z.keyNo no' := by
  have := keyNo_mono (z := z) (show no + 1 ≤ no' by omega)
  rw [keyNo_succ h hm] at this
  omega
theorem keyNo_inj {no no' : ℕ} {I I' : SessionId G} {v v' : Party G → OutputShares} (h : z.1.committed[no]? = some (I, v))
    (h' : z.1.committed[no']? = some (I', v')) (hm : I.1 matches .keygen _) (hm' : I'.1 matches .keygen _)
    (e : z.keyNo no = z.keyNo no') : no = no' := by
  rcases Nat.lt_trichotomy no no' with l | l | l
  · exact absurd e (keyNo_lt h hm l).ne
  · exact l
  · exact absurd e (keyNo_lt h' hm' l).ne'

private theorem keyShare_curve (f : ℕ) (c1 c2 : ℕ → Vals) (r : Vals) (e : ℕ) (o : OutputShares) (h1 : o .key = curve f c1 e)
    (h2 : o .tieMask = curve f c2 e) : keyShare o r = curve f (fun n => cut (2944, 1280) fun k =>
      ((c1 n k).1, (c2 n k).2 + if n = 0 then (((r k).1.valMinAbs : ℤ) : Fq) + (r k).2 else 0)) e := by
  funext k
  simp only [keyShare, h1, h2, cut, curve, Finset.sum_apply, Pi.smul_apply]
  ext
  · split_ifs <;> simp [Prod.fst_sum, smul_eq_mul]
  · split_ifs with hk hk'
    · simp only [Prod.snd_sum, smul_eq_mul, Prod.snd_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, if_true, pow_zero, Prod.snd_one, one_mul]
      ring
    · simp [Prod.snd_sum, smul_eq_mul]
    · omega
    · simp [Prod.snd_sum, smul_eq_mul]
theorem tzPoints_congr (A : Mat) {o o' : OutputShares} (h1 : o .key = o' .key) (h2 : o .quotient = o' .quotient) :
    publicVectorShares A o = publicVectorShares A o' := by simp only [publicVectorShares, h1, h2]

structure MakeAt (z : Upst G) (g : Oracles) (key : KeyInfo) (no : ℕ) (I : SessionId G) (d : Transcript G) : Prop where
  pass : ∃ v, z.1.committed[no]? = some (I, v)
  task : I.1 = .keygen key.committee
  num : key.runNo = no
  of : key.keyNo = z.keyNo no
  tag : z.2.1.firstTag I = some d
  rid : d.sid = some I
  rho : key.rho = rhoOf fun c => (z.1.tots d .seedCoin c).1
  T : key.t = reduced (fun c => (publicVectorShares (g (.a (rhoOf fun c => (z.1.tots d .seedCoin c).1))) (z.1.tots d) c).1)
  bits : ((z.1.tots d) .testBits 0).1 = 1 ∧ ((z.1.tots d) .testBits 1).1 = 1
  range : ∀ c < 1536, (publicVectorShares (g (.a (rhoOf fun c => (z.1.tots d .seedCoin c).1))) (z.1.tots d) c).1.val < 2 ^ 20 * q
  test : Test26 (g (.tie I.2.2 fun c => (z.1.tots d .seedCoin c).1)) ((d.past.headD {}).sum)
    (movedOf (fun k => (z.1.tots d .key k).1.valMinAbs) (fun l => (z.1.tots d .tieMask l).1) (fun k => (z.1.tots d .tieMask k).2)
      fun l => (z.1.tots d .tieMask (1280 + l)).2)
theorem makeAt_of {j : Party G} {key : KeyInfo} {y : Vals} (h : z.MakeRec g j key y) :
    ∃ no I d, MakeAt z g key no I d ∧ y = keyTagged ((d.past.headD {}).sum) (z.1.keepAt d j) := by
  obtain ⟨no, I, v, d, hp, hI, hno, hof, hft, hrid, rest⟩ := h
  dsimp only at rest
  obtain ⟨hrho, hb0, hb1, hrange, hT, h26, hy⟩ := rest
  exact ⟨no, I, d, ⟨⟨v, hp⟩, hI, hno, hof, hft, hrid, hrho, hT, ⟨hb0, hb1⟩, hrange, h26⟩, hy⟩
theorem makeAt_unique {key key' : KeyInfo} {no no' : ℕ} {I I' : SessionId G} {d d' : Transcript G} (h : MakeAt z g key no I d)
    (h' : MakeAt z g key' no' I' d') (e : key.keyNo = key'.keyNo) : key = key' ∧ no = no' ∧ I = I' ∧ d = d' := by
  obtain ⟨v, hp⟩ := h.pass; obtain ⟨v', hp'⟩ := h'.pass
  have hm : I.1 matches .keygen _ := by rw [h.task]
  have hm' : I'.1 matches .keygen _ := by rw [h'.task]
  have eno : no = no' := keyNo_inj hp hp' hm hm' (h.of ▸ h'.of ▸ e)
  subst eno
  rw [hp] at hp'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hp')
  have ed : d = d' := Option.some.inj (h.tag.symm.trans h'.tag)
  subst ed
  refine ⟨?_, rfl, rfl, rfl⟩
  have eh : key.committee = key'.committee := by injection h.task.symm.trans h'.task
  cases key; cases key'
  simp only [KeyInfo.mk.injEq]
  exact ⟨h.num.trans h'.num.symm, e, eh, h.rho.trans h'.rho.symm, h.T.trans h'.T.symm⟩

private theorem honest_card (ok : G.Ok) {ρ : ℕ} (hne : (G.members ρ).Nonempty) : G.f ρ + 1 ≤ #(G.members ρ \ G.corrupt) := by
  obtain ⟨-, h⟩ := ok
  obtain ⟨-, hc, hr⟩ := h ρ
  rcases hr with hr | ⟨-, hl, -⟩
  · exact absurd hr hne.ne_empty
  have e := Finset.card_sdiff_add_card_inter (G.members ρ) G.corrupt
  have h2 : 2 * G.f ρ + 1 ≤ #(G.members ρ) := le_trans (le_max_right _ _) hl
  omega
theorem rec_same (rf : z.RecsFacts g) {key1 : KeyInfo} {no : ℕ} {I : SessionId G} {d : Transcript G} (h : MakeAt z g key1 no I d)
    {j : Party G} {key : KeyInfo} {y : Vals} (hj : (j, key, y) ∈ z.2.1.stored) (e : key.keyNo = key1.keyNo) :
    key.rho = key1.rho ∧ key.t = key1.t ∧ G.params key.committee = G.params key1.committee := by
  rcases (rf.recs _ hj).2 with hm | ⟨-, j0, key0, y0, -, hm0, e0, r0, t0, c0⟩
  · obtain ⟨_, _, _, h', -⟩ := makeAt_of hm
    obtain ⟨rfl, -⟩ := makeAt_unique h' h e
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, _, h', -⟩ := makeAt_of hm0
    obtain ⟨rfl, -⟩ := makeAt_unique h' h (e0.trans e)
    exact ⟨r0.symm, t0.symm, c0.symm⟩
theorem anchor (rf : z.RecsFacts g) {x0 : Party G × KeyInfo} (hx0 : x0 ∈ z.2.1.reports) :
    ∃ j1 key1 y1 no I d, (j1, key1, y1) ∈ z.2.1.stored ∧ MakeAt z g key1 no I d ∧ key1.keyNo = x0.2.keyNo ∧
      y1 = keyTagged ((d.past.headD {}).sum) (z.1.keepAt d j1) := by
  obtain ⟨hin, hall⟩ := rf.reports _ hx0
  obtain ⟨y0, hy0⟩ := hall _ hin
  rcases (rf.recs _ hy0).2 with hm | ⟨-, j0, key0, y0', hm0', hm0, e0, -, -, -⟩
  · obtain ⟨no, I, d, h, hy⟩ := makeAt_of hm
    exact ⟨_, _, _, no, I, d, hy0, h, rfl, hy⟩
  · obtain ⟨no, I, d, h, hy⟩ := makeAt_of hm0
    exact ⟨j0, key0, y0', no, I, d, hm0', h, e0, hy⟩

theorem Fast.Key.shift_cut (r : Vals) (o o' : OutputShares) :
    cut (2944, 1280) (keyTagged r o - keyWithMasks o + keyWithMasks o') = keyShare o' r := by
  funext k
  simp only [keyTagged, keyWithMasks, keyShare, cut, cat, skip, ofQ, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
  ext <;> split_ifs <;> first | omega | ring

theorem runs_value (ok : G.Ok) (cl : z.Clauses g) (rf : z.RecsFacts g) {j1 : Party G} {key1 : KeyInfo} {y1 : Vals} {no : ℕ}
    {I : SessionId G} {d : Transcript G} (hx : (j1, key1, y1) ∈ z.2.1.stored) (h : MakeAt z g key1 no I d)
    (hy : y1 = keyTagged ((d.past.headD {}).sum) (z.1.keepAt d j1)) {u : Vals} (ha : z.2.1.Anchored key1.keyNo u) :
    u = cut (2944, 1280) fun k => ((z.1.tots d .key k).1, (z.1.tots d .tieMask k).2 +
      ((((d.past.headD {}).sum k).1.valMinAbs : ℤ) : Fq) + ((d.past.headD {}).sum k).2) := by
  obtain ⟨v', hp⟩ := h.pass
  obtain ⟨hj1, hruns⟩ := rf.runs _ hx no I v' d hp h.task h.num h.tag
  have hon : j1 ∈ G.members key1.committee \ G.corrupt := Finset.mem_sdiff.2 ⟨hj1, (rf.recs _ hx).1⟩
  obtain ⟨a, ha', has, hano, hat, hak⟩ := hruns j1 hon
  obtain ⟨c, hc0, hc⟩ := ha _ hx rfl a ha' (hano.trans h.num.symm) has (by rw [hat])
  have hm : I.1 matches .keygen _ := by rw [h.task]
  obtain ⟨c1, e1, f1⟩ := cl.fit no I v' hp hm d h.rid .key (by simp)
  obtain ⟨c2, e2, f2⟩ := cl.fit no I v' hp hm d h.rid .tieMask (by simp)
  have old : I.1.parties = G.members key1.committee := by rw [h.task]; rfl
  have hf : I.1.f = G.f key1.committee := by rw [h.task]; rfl
  rw [old, hf] at f1 f2
  have inj : Set.InjOn G.point ((G.members key1.committee \ G.corrupt : Finset (Party G)) : Set (Party G)) :=
    ((ok.2 key1.committee).1.injOn).mono (fun j hj => (Finset.mem_sdiff.1 (Finset.mem_coe.1 hj)).1)
  have le : ∀ j ∈ G.members key1.committee \ G.corrupt, G.point j ≤ 128 := fun j _ => (ok.1 j).2
  have := curve_unique inj le (honest_card ok ⟨j1, hj1⟩) (c := c) (c' := fun n => cut (2944, 1280) fun k =>
      ((c1 n k).1, (c2 n k).2 + if n = 0 then ((((d.past.headD {}).sum k).1.valMinAbs : ℤ) : Fq) + ((d.past.headD {}).sum k).2 else 0))
    (fun j hj => by
      obtain ⟨b, hb, hbs, hbno, hbt, hbk⟩ := hruns j hj
      have hcb := hc b hb (hbno.trans h.num.symm) (by rw [hbt])
      dsimp only at hcb
      rw [hbs, hy, hak, hbk, Fast.Key.shift_cut] at hcb
      rw [← hcb]
      exact keyShare_curve _ _ _ _ _ _ (f1 j hj) (f2 j hj)) 0 (Nat.zero_le _)
  rw [← hc0, this, ← e1, ← e2]
  simp [add_assoc]

theorem value_plain {c : Moulin.Proof.Class} {x : OutputShares} {r : Vals} {s : Pair} (hs : s ∈ keyLaw.support)
    (hk : x .key = cut (2944, 0) (keyAndGram c.row s))
    (w : ∀ k : Fin 1280, (x .tieMask k).2 + ((r k).1.valMinAbs : Fq) + (r k).2 = (((x .key k).1.valMinAbs : ℤ) : Fq)) :
    (cut (2944, 1280) fun k => ((x .key k).1, (x .tieMask k).2 + (((r k).1.valMinAbs : ℤ) : Fq) + (r k).2)) = keyAndGram c.row s := by
  have hr := OneKey.key_range s hs
  funext k
  ext
  · simp only [cut, hk, keyAndGram]
    split_ifs <;> simp
  · simp only [cut]
    split_ifs with h1
    · have e := w ⟨k, h1⟩
      simp only at e
      rw [e, hk]
      have hk' : k < 2816 := by omega
      have hk2 : k < 2944 := by omega
      have sm : |nth s.1 k| ≤ 15 := by
        unfold nth; rw [dif_pos h1]; exact ((size_le_iff_abs.1 hr.1) _).trans (by norm_num)
      simp [cut, keyAndGram, flat, h1, hk', hk2, Up.Alg.valMinAbs_small sm]
    · simp [keyAndGram, cut, h1]

theorem famLast (test : KeyTest) (recsB : WellRecs) (ok : G.Ok) : FamLast g (Upst.Inv (G := G) g) := by
  rintro z ⟨-, -, hl⟩ ⟨nl, ⟨of, hb⟩, hsplit⟩
  have cl : z.Clauses g := hl.resolve_left (by simpa using nl)
  have rf := recsB G g z ok cl
  by_contra hf
  push Not at hf
  apply hb
  by_cases hr : ∃ x ∈ z.2.1.reports, x.2.keyNo = of
  swap
  · exact ⟨0, fun x hx ho => absurd ⟨x, hx, ho⟩ hr⟩
  obtain ⟨x0, hx0, ho0⟩ := hr
  obtain ⟨j1, key1, y1, no, I, d, hx1, h, hof1, hy1⟩ := anchor rf hx0
  obtain ⟨v', hp⟩ := h.pass
  obtain ⟨s, hs, qm, hkey, hqm, hbits⟩ := cl.tots no I v' hp key1.committee h.task d h.rid
  have whole : ∀ k : Fin 1280, (z.1.tots d .tieMask k).2 + (((d.past.headD {}).sum k).1.valMinAbs : Fq) +
      ((d.past.headD {}).sum k).2 = (((z.1.tots d .key k).1.valMinAbs : ℤ) : Fq) := by
    by_contra hw
    push Not at hw
    exact hf (z.keyNo no) ⟨no, I, v', d, hp, rfl, by rw [h.task], h.tag, hw, h.test⟩
  obtain ⟨v, hvt, hva, hv⟩ : ∃ v, Tagged v ∧ z.2.1.Anchored of (cut (2944, 1280) v) ∧
      ∀ y ∈ z.2.1.stored, y.2.1.keyNo = of → z.2.1.Agrees y.2.1 v := by
    by_contra hn; exact hsplit ⟨of, hn⟩
  have ev := runs_value ok cl rf hx1 h hy1 (u := cut (2944, 1280) v) (by rw [hof1, ho0]; exact hva)
  rw [value_plain hs hkey whole] at ev
  set ω : Omega := fun c => (z.1.tots d .seedCoin c).1
  obtain ⟨hrange, himage, hpass⟩ := test (G.params key1.committee) (g (.a (rhoOf ω))) s qm hs
  have etz : publicVectorShares (g (.a (rhoOf ω))) (z.1.tots d) = tzOf (G.params key1.committee) (g (.a (rhoOf ω))) s qm :=
    tzPoints_congr _ hkey hqm
  have hbits' : bits (G.params key1.committee).row s = (true, true) := by
    have b0 := h.bits.1; have b1 := h.bits.2
    rw [hbits] at b0 b1
    simp [ofP, nth] at b0 b1
    have one : ∀ b : Bool, ((b.toNat : ℕ) : Moulin.Fp) = 1 → b = true := by
      intro b hb; cases b
      · simp at hb
      · rfl
    exact Prod.ext (one _ b0) (one _ b1)
  refine ⟨s, fun x hx hox => ?_⟩
  obtain ⟨hin, hall⟩ := rf.reports _ hx
  obtain ⟨y, hy⟩ := hall _ hin
  obtain ⟨er, eT, ec⟩ := rec_same rf h hy (hox.trans (hof1.trans ho0).symm)
  obtain ⟨c, hc0, hcy⟩ := hv _ hy hox
  refine ⟨hrange, ?_, ?_, c, ?_, ?_, fun j hj => ?_⟩
  · rw [ec]; exact hpass hbits'
  · rw [er, eT, h.T, h.rho, etz]
    exact himage fun k hk => by rw [← etz]; exact h.range k hk
  · rw [hc0, ev, ec]
  · rw [hc0]; exact hvt
  · obtain ⟨yj, hyj⟩ := hall j hj
    rw [hcy j hj yj hyj] at hyj
    exact hyj
end MoulinHelped
