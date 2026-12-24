import Honest.FBatA
/-! An honest batch. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
open E2E.PB.Alg (tab_len tab_congr)

theorem batch_ok (eng : TrueP) : Batch := by
  intro o U C y k x snd hk kh nm R s kept hw few
  obtain ⟨sh, kt, tt, F, fit, fs⟩ := kept
  have ok : R.Ok := snd.1.1
  have hk' : R.kind = .batch := hk
  have pk := (fb_k ok hk').1
  have k10 := (fb_k ok hk').2.1
  have K32 := (fb_k ok hk').2.2
  have kp : ∀ i, keyPlaces R i = [] := fun i => by unfold keyPlaces; rw [hk']
  have old : ∀ i ∈ R.places, (C.start o U i).2.pk = (F i).pk := fun i hi => by
    show ((C.file i).map (·.pk)).getD _ = _
    rw [(fs i hi).1]; rfl
  have g : C.Good o U := ⟨snd, fun h => (by rw [hk] at h; cases h), fun i hi j hj ne _ => (by
    rw [old i hi, old j hj]; exact ((fs i hi).2.2.2.2 j hj ne).1), fun ⟨i, _, z, hz, _⟩ => by
    rw [start_cts', show keyPlaces (U.par C.hd) _ = [] from kp _] at hz; cases hz⟩
  have sub : ∀ i ∈ R.S, i ∈ R.places := fun i hi => List.mem_append_left _ hi
  have key : ∀ i ∈ R.S, C.key o U i = (F i).share := fun i hi => by
    have m := start_me g (sub i hi)
    show (if (C.start o U i).2.i ∈ R.S then ((C.file i).map (·.share)).getD .nil else .nil) = _
    rw [m, if_pos hi, (fs i (sub i hi)).1]; rfl
  obtain ⟨dn, d, ⟨fa, sup, av, rnd⟩, drawn⟩ := done_batch eng g hk hw few
  have i17 : inner R = 17 := (inner_vals ok).2.1 hk'
  have nr : ¬ R.kind = .reshare := by rw [hk']; decide
  have gS : grp R = R.S := by unfold grp; rw [if_neg nr]
  obtain ⟨P, hP⟩ := dn.pick
  have dcs := dn.cs; have drid := dn.rid; have dh := dn.h
  rw [show inner (U.par C.hd) = 17 from i17] at hP dcs drid dh
  rw [show grp (U.par C.hd) = R.S from gS] at hP
  let σ := shr R (C.mat o) (C.om o U) (C.key o U) (C.side o U)
  let a := val R (C.mat o) (C.om o U) (C.key o U) (C.side o U)
  have out : ∀ i ∈ R.S, (P i).out = (σ i).add (R.priv (vw (C.om o U) i) i) := fun i hi => by
    rw [(hP i hi).2.2.1]
    have st : R.stop i = 17 := by unfold Par.stop; rw [if_neg nr, if_neg fun z => z.2 hi, k10]
    show R.out _ _ _ = (shr R _ _ _ _ i).add _
    unfold shr Par.out; rw [st]; simp only [hk']; rfl
  have lo : ∀ i ∈ R.S, (∀ n, n < pv → (P i).out.p n = (σ i).p n) ∧ (P i).out.q = (σ i).q := fun i hi => by
    rw [out i hi]
    have z := PB.priv_low R (vw (C.om o U) i) i
    refine ⟨fun n hn => ?_, funext fun n => ?_⟩
    · show _ + _ = _
      rw [z.1 n hn]; grind
    · show _ + _ = _
      rw [z.2 n]; grind
  have kf : FitS R.f R.S (fun i => (P i).share.sec) (keySec x) :=
    ⟨fun n => ((fit.1 n).subset sub).congr fun i hi => by simp only [(hP i hi).1.share, key i hi],
     fun n => ((fit.2 n).subset sub).congr fun i hi => by simp only [(hP i hi).1.share, key i hi]⟩
  have ρ : rhoAt C.hd.kh = k.ρ := by rw [kh]; rfl
  let v := form o.E a (keySec x) (.load (rhoAt C.hd.kh) 32)
  have hl : (session o U C 18).rs.cs.length = 17 := by rw [dcs]; exact cs_len _ _ _ _ _ 17
  obtain ⟨c1, c2, c3, Q⟩ := fb_load g hk (P := P) hl drid (v := v) (PB.form_len _ _ _ _ fun _ _ _ h => by cases h)
    (fun i hi => ⟨(hP i hi).1, (hP i hi).2.1, _, (hP i hi).2.2.2.2⟩)
    (fitVec_congr (fitVec_form o.E fa kf _ rfl) fun i hi => PB.form_low o.E _ (lo i hi).1 (lo i hi).2 _ rfl trivial)
  have cs : s.rs.cs = (C.play o U 17).cs := c1.trans dcs
  have yp : ypub R s.rs.cs s.rs.h = ypub R (C.play o U 17).cs (C.play o U 17).h := by
    rw [cs, show s.rs.h = strips (C.play o U 17).h from c2.trans dh, ypub_strips]
  rw [show (U.par C.hd).K = 32 from K32] at sup av
  refine ⟨d, a, v.q, ⟨⟨snd.1, hk, kh⟩, ⟨sh, kt, tt, ⟨fun n => (kf.1 n).congr fun i hi => ?_, fun n => (kf.2 n).congr fun i hi => ?_⟩⟩,
    ⟨sup, fun n _ => by rw [cs]; exact av n⟩, ⟨fun n hn => (fa.1 n).congr fun i hi => ?_, fun n => (fa.2 n).congr fun i hi => ?_⟩,
    fun i hi j hj ne p n hp hn => ?_, fun c m hc hm => ?_, fun c hc n hn => ?_, fun i hi => ?_, fun i hi => ?_⟩,
    fun i hi => by rw [show s.rs.cs = _ from c1]; exact (Q i hi).2.2.2.2.2.2.1, by rw [cs]; exact drawn, c3, fun i hi => ?_⟩
  · exact congrArg (·.sec.p n) ((Q i hi).1.share.trans (hP i hi).1.share.symm)
  · exact congrArg (·.sec.q n) ((Q i hi).1.share.trans (hP i hi).1.share.symm)
  · exact (congrArg (·.p n) (Q i hi).2.2.1).trans ((lo i hi).1 n hn)
  · exact (congrArg (·.q n) (Q i hi).2.2.1).trans (congrFun (lo i hi).2 n)
  · have z : ∀ l ∈ R.S, ∀ u, (s.P l).out.p (pd + u) = privAt (vw (C.om o U) l).s.p R.S l (pd + u) := fun l hl u => by
      refine (congrArg (·.p (pd + u)) ((Q l hl).2.2.1.trans (out l hl))).trans ?_
      have z : (σ l).p (pd + u) = 0 := by
        show (shr R _ _ _ _ l).p _ = 0
        unfold shr; simp only [hk']; unfold Par.outP; simp only []
        rw [if_neg (by unfold pd; omega), if_pos (by unfold pd xb; omega), if_neg (by
          unfold Par.inX; rw [decide_eq_true_eq]; unfold pd xb nPh; omega)]
      show (σ l).p _ + (R.priv _ l).p _ = _
      rw [z]; unfold Par.priv; simp only []
      rw [if_pos hk']
      exact Lean.Grind.AddCommMonoid.zero_add _
    unfold ownAt farAt
    exact (z i hi _).trans ((fb_rows (reads_p (C.om o U) i) (reads_p (C.om o U) j) ⟨hi, ok.S_old i hi⟩ ⟨hj, ok.S_old j hj⟩ ne hp hn).trans (z j hj _).symm)
  · unfold wFull
    have w : wpub (o.E.xa k.ρ) R (C.play o U 17).cs c m =
        (abar (C.mat o) (polyQ (ypub R (C.play o U 17).cs (C.play o U 17).h c) 0) (m / 256)).coeff (m % 256) :=
      fb_wpub R (C.mat o) (C.om o U) (C.key o U) (C.side o U) pk K32 _ hc hm
    rw [yp, cs, w,
      show v.q = _ from fb_lq _ _ _ _, fb_flat 2048 _ 0 hm 32 c hc, ρ, show C.mat o = o.E.xa k.ρ by unfold Crew.mat; rw [ρ]]
    exact fb_abar (o.E.xa k.ρ) a.q (ypub R (C.play o U 17).cs (C.play o U 17).h c) (3840 * c) (m / 256) (m % 256)
  · obtain ⟨X, δ, e1, e2⟩ := rnd c hc n hn
    refine ⟨X, δ, e1, ?_⟩
    rw [yp, cs]
    refine e2.trans (congrArg (· + _) (lsum_congr fun i hi => ?_))
    have hi' : i ∈ R.S := by unfold Par.D at hi; rw [if_neg nr] at hi; exact List.mem_of_mem_take hi
    have w : (s.P i).ω = C.blocks o U i := (Q i hi').2.2.2.1.trans ((hP i hi').2.2.2.1 hk)
    rw [w]; unfold Par.dither; rw [vw_blk]; rfl
  · obtain ⟨b, -, -, -, -, -, b7, b8⟩ := Q i hi
    have ph : (s.P i).phases = [] := b.phases
    refine ⟨fun c hc => ⟨by rw [ph]; exact List.not_mem_nil, fun c4 => ?_⟩, fun φ m => absurd (ph ▸ m) List.not_mem_nil,
      by rw [ph, show (s.P i).psk = [] from b8]; rfl⟩
    rw [show (s.P i).unused = _ from b7, ← show s.rs.cs = _ from c1] at hc
    rcases List.mem_append.1 hc with h | h
    · have : c < R.K := List.mem_range.1 h
      omega
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      have : z < R.nph s.rs.cs := List.mem_range.1 hz
      show 1024 + z - 1024 < R.nph s.rs.cs
      omega
  · obtain ⟨b, b2, -, -, b5, b6, -⟩ := Q i hi
    refine ⟨b.hd, b.me, b.alive, by rw [b.rid]; rfl, by rw [b.name, nm]; rfl, b.th, by rw [show s.rs.cs = _ from c1]; exact b2,
      by rw [show s.rs.cs = _ from c1]; exact hl, b6, b5.trans ((fb_lp _ _ _ _).trans (tab_congr fun n hn => ?_)), fun j hj ne => ?_⟩
    · show (keySec x).p n - a.p n = _
      rw [show a.p n = _ from av n]
      simp only [keySec, newB, if_pos hn]
    · rw [b.pk, (Q j hj).1.pk]
      refine ⟨pk_symm g (sub i hi) (sub j hj) ne, ?_⟩
      rw [pk_old g (sub i hi) (by rw [show keyPlaces (U.par C.hd) i = [] from kp i]; exact List.not_mem_nil), old i (sub i hi)]
      exact ((fs i (sub i hi)).2.2.2.2 j (sub j hj) ne).2
  · have hi' : i ∈ R.S := by unfold Par.D at hi; rw [if_neg nr] at hi; exact List.mem_of_mem_take hi
    refine ((Q i hi').2.2.2.1.trans ((hP i hi').2.2.2.1 hk)).trans ?_
    obtain ⟨_, t, -, e, -⟩ := first_res g (sub i hi')
    have np : nPairs R = 40 := by
      unfold nPairs; rw [if_pos pk]; unfold Index.Task.Kc Index.Task.Ka; rw [R.task.K_eq]; rfl
    have sd : C.seeds o U i = (List.range 40).map fun c => derive o (C.start o U i).2.sv (.seed (session o U C 1).rs.th i c) := by
      unfold Crew.seeds; rw [e]; show List.map _ (if _ then _ else _) = _
      rw [if_pos ⟨hk, hi⟩, show nPairs (U.par C.hd) = 40 from np]
    unfold Crew.blocks Crew.dithers
    rw [hk, sd]
    refine congrArg omOf (List.ext_getElem (by simp [tab]) fun n h1 h2 => ?_)
    simp [tab]
end
end Threshold.Moulin.Hon
