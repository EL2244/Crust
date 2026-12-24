import Moulin.JCallF
/-! A reply before the outputs. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {L : Lim} {Ω : Pt → Big} {E : Env} {U : Setup} {b b' : BK} {P Q : SP} {H : Hs} {s : RWorld K} {h : Nat} {e : Entry} {inp msg : Bytes}
  {rid : Y}

theorem v_newOm (hB : Box U b (lift P H) P) (rid th : Y) (r : Nat) (wd : Word) :
    Val L Ω (RO.newOm (lift P H) rid th r wd) b (Spec.newOm (opsOf Ω E) P rid th r wd) := by
  unfold RO.newOm Spec.newOm
  by_cases c : P.hd.kind = Kind.keygen ∧ r = 21
  · rw [if_pos (by exact c), if_pos c]
    exact (y_derive (E := E) hB.sv _).bind fun _ _ _ a => (v_eval (E := E) a.1 _).mapv
  rw [if_neg (by exact c), if_neg c]
  cases wd with
  | salt x =>
    dsimp only
    by_cases d : P.hd.kind = Kind.batch ∧ r = 0
    · rw [if_pos (by exact d), if_pos d, ← hB.seeds.1, ← zipIdx_val _ _ fun k c => (opsOf Ω E).ro (.key k (.dither rid x P.i c))]
      exact (Yields.eachv _ fun c hc _ g => v_eval (E := E) ((At.of_lt (hB.seeds.2 _ (List.fst_mem_of_mem_zipIdx hc))).ext g.ext) _).mapv
    · rw [if_neg (by exact d), if_neg d]; exact .ret rfl
  | _ => exact .ret rfl
theorem v_innerWord (R : Par) (rid : Y) (r : Nat) (wd : Word) :
    Val L Ω (RO.innerWord R (lift P H) rid r wd) b (Spec.innerWord (opsOf Ω E) R P rid r wd) := by
  cases wd with
  | salt x =>
    unfold RO.innerWord Spec.innerWord
    dsimp only
    by_cases d : P.hd.kind = Kind.batch ∧ r = 1
    · rw [if_pos (by exact d), if_pos d]; exact (v_ro (E := E) _).mapv
    · rw [if_neg (by exact d), if_neg d]; exact .ret rfl
  | _ => exact .ret rfl
theorem v_runChecks (hk : Keyed U b P H) (r : Nat) (x : RReply) :
    Val L Ω (RO.runChecks (U.par P.hd) (lift P H) r x) b (Spec.runChecks (opsOf Ω E) (U.par P.hd) P r x) := by
  unfold RO.runChecks Spec.runChecks
  rcases c : (U.par P.hd).lst r with _ | ⟨_ | nm, snd, rcv, len⟩
  · exact .ret rfl
  · exact .ret rfl
  · dsimp only
    by_cases d : P.i ∈ rcv
    · rw [if_pos (by exact d), if_pos d]
      refine v_checks hk _ _ ?_ _ _
      rcases (SK.F.lst_cases c).1 with a | a <;> rw [a]
      · exact List.Subset.refl _
      · exact S_sub' _
    · rw [if_neg (by exact d), if_neg d]; exact .ret rfl
theorem seeds_send {R : Par} {v : View} {key : Vec} {i : Place} {tr : List Reply} (h : (R.send v key i tr).seeds ≠ []) :
    R.kind = .batch ∧ i ∈ R.D := by
  unfold Par.send at h
  split at h
  · unfold Par.sendR at h
    dsimp only at h
    repeat' split at h
    all_goals exact absurd rfl h
  split at h
  · next c =>
    unfold Par.sendP at h
    dsimp only at h
    split at h
    · exact absurd rfl h
    split at h
    · exact ⟨c.1, Classical.not_not.1 fun d => h (if_neg fun z => d z.2)⟩
    repeat' split at h
    all_goals exact absurd rfl h
  · unfold Par.sendKB at h
    dsimp only at h
    split at h
    · exact absurd rfl h
    split at h
    · exact absurd rfl h
    split at h
    · exact Classical.not_not.1 fun d => h (if_neg fun z => d ⟨z.1, z.2.2⟩)
    repeat' split at h
    all_goals exact absurd rfl h
theorem audOf_lt {R : Par} {cs : List Common} {c : Nat} (h : c ∈ audOf R cs) : c < nPairs R := by
  unfold audOf at h
  unfold nPairs
  split at h
  · next d =>
    rw [if_pos d]
    unfold Par.pDraw at h
    split at h
    · split at h
      · next z => exact z.2.2.1 c h
      · cases h
    · cases h
  · next d =>
    rw [if_neg d]
    unfold Par.draw at h
    split at h
    · split at h
      · next z => exact z.2.2.1 c h
      · cases h
    · cases h
theorem does_run (hI : SInv U P) (h0 : P.cs = none) (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hr : P.rid = some rid)
    (he : e ≠ .close ∧ e ≠ .begin ∧ e ≠ .assist) (hA : Approved s P) (c2 : s.blocks + 8 ≤ 8 * L.n) (c3 : P.hd.kind = .keygen → s.kgs.length < L.g)
    (x : RReply) (sum : Bytes) (rc : List Y) :
    Does L Ω (rrun U L.cap E s h (lift P H) rid x sum rc) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.run (opsOf Ω E) U P rid x sum rc) := by
  have hs : P.rid.isSome := by rw [hr]; rfl
  have r2 := ((hI.run hs).2 h0).1
  refine does_ite Iff.rfl (fun _ => does_still hp hB hA) fun _ => does_receive hB (by omega) hA x sum rc fun c th b1 g1 =>
    does_ite Iff.rfl (fun _ => does_refuse (hB.grow g1.ext) hA none) fun _ =>
    does_bind (v_newOm (E := E) (hB.grow g1.ext) _ _ _ _) fun b2 g2 => does_bind (v_innerWord (E := E) _ _ _ _) fun b3 g3 =>
    does_bind (v_runChecks (E := E) ((hB.keyed hs).grow ((g1.trans g2).trans g3)) _ _) fun b4 g4 => ?_
  have B := hB.grow (((g1.trans g2).trans g3).trans g4).ext
  dsimp only [lift, RO.innerCom, Spec.innerCom]
  generalize Spec.newOm (opsOf Ω E) P rid th _ c.word = ω
  have st := SK.F.step_reply (alone (U.par P.hd) P.i) ω P.t P.i ⟨Spec.innerCom P (P.t.tr P.i).length c
    (Spec.innerWord (opsOf Ω E) (U.par P.hd) P rid (P.t.tr P.i).length c.word),
    { x.x.prv with ok := Spec.runChecks (opsOf Ω E) (U.par P.hd) P (P.t.tr P.i).length x }⟩
  dsimp only [Spec.innerCom] at st
  generalize Par.step _ _ _ _ = y at st ⊢
  obtain ⟨y1, y2⟩ := y
  have kin : ∀ th ω t cs z, Kin P { P with th := th, ω := ω, t := t, cs := cs, out := z } := fun _ _ _ _ _ =>
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  cases y1 with
  | msg m =>
    obtain ⟨J, v, key, tr, -, m1, m2⟩ := st.1 m rfl
    dsimp only at m2 ⊢
    have k := kin th ω y2 P.cs P.out
    refine does_bind (v_mkTags (E := E) (P := P) th _ fun z hz => ?_) fun b5 g5 => ?_
    · obtain ⟨t, t1, rfl⟩ := List.mem_map.1 hz
      rw [m2, List.length_append, Nat.add_sub_cancel, List.take_left] at t1
      have := (SK.F.newTags_spec _ J P.i tr m).2 t t1
      exact B.keyed hs _ this.1 this.2
    have B' := B.grow g5.ext
    have sd : m.seeds ≠ [] → ∀ c ∈ audOf (U.par P.hd) ((y2.tr P.i).map Reply.com), c < H.seeds.length := fun d c hc => by
      have := seeds_send (m1 ▸ d)
      rw [← List.length_map b5.1.val, show H.seeds.map b5.1.val = P.seeds from B'.seeds.1, hI.seeds hs, if_pos (by exact this)]
      exact audOf_lt hc
    refine does_emit (H := H) (k.box B') k.who hr he (k.appr hA) _ (fun z hz => ?_) ?_ none ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
      ⟨Nat.le_add_right .., Nat.le_add_right ..⟩
    · unfold audited at hz
      split at hz
      · cases hz
      · next d =>
        obtain ⟨c, c1, rfl⟩ := List.mem_map.1 hz
        have := sd d c c1
        exact B'.seeds.2 _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; exact List.getElem_mem this)
    · unfold audited
      split
      · rfl
      · next d =>
        rw [List.map_map]
        refine List.map_congr_left fun c c1 => ?_
        have := sd d c c1
        rw [← show H.seeds.map b5.1.val = P.seeds from B'.seeds.1]
        simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem this, Option.map_some,
          Option.getD_some]
  | pass z cs first => exact does_passed (H := H) hI (st.2 z cs first rfl).1 (kin th P.ω y2 (some cs) z) B hr he hA h0 rfl c2 c3 cs first
  | complaint j => exact does_ret (mv_put (P := P) rfl rfl ((kin P.th P.ω y2 P.cs P.out).box B) hA rfl)
  | quiet => exact does_quiet (P := P) ((kin P.th P.ω y2 P.cs P.out).box B) hA rfl
  | disclose v => exact does_quiet (P := P) ((kin P.th P.ω y2 P.cs P.out).box B) hA rfl
end Threshold.Moulin
