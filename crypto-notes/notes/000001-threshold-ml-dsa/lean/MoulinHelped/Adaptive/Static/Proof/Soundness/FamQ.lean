-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.FamQ`.
import MoulinHelped.Adaptive.Static.Proof.Soundness.FamFirst
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {aim : Aim G} {W W' w : World G} {d : Transcript G} {I : SessionId G}

def Stop.SpikedBy (ρ : Task G → Plan) (W W' : World G) (d : Transcript G) (y : Vals) : Prop :=
  (∀ j ∈ d.task.dealtTo false, j ∉ G.corrupt → W'.points ρ d false j = W.points ρ d false j + vanishing (d.task.land false) j • y) ∧
  ∀ j ∈ d.task.parties \ G.corrupt, W'.points ρ d true j = W.points ρ d true j
theorem Stop.dealt_spikedBy (hG : G.Ok) (ht : d.task.Ok) (hn : d.task.receivers = ∅)
    (hcard : G.f (d.task.land false) + 1 ≤ #(d.task.core false)) {y : Vals} (h : Stop.SpikedBy ρ W W' d y) :
    W'.dealt ρ d false = W.dealt ρ d false + y := by
  simp only [World.dealt]
  calc through G.point (d.task.core false) (W'.points ρ d false) 0
      = through G.point (d.task.core false) (W.points ρ d false + fun j => vanishing (d.task.land false) j • y) 0 :=
        Finset.sum_congr rfl fun j hj => by rw [h.1 j (Stop.mem_seats_of_core hj).1 (Stop.mem_seats_of_core hj).2]; rfl
    _ = _ := by rw [Stop.through_add, Stop.through_Z_zero hG (Stop.core_sub_land ht hn) hcard]
theorem Stop.err_true_spikedBy (hn : d.task.receivers = ∅) {y : Vals} (h : Stop.SpikedBy ρ W W' d y) {j : Party G}
    (hj : j ∈ d.task.dealtTo true) (hC : j ∉ G.corrupt) : W'.err ρ d true j = W.err ρ d true j := by
  have hjo : j ∈ d.task.parties \ G.corrupt := Finset.mem_sdiff.2 ⟨Stop.mem_old_of_seats hn hj, hC⟩
  show W'.points ρ d true j - through G.point (d.task.core true) (W'.points ρ d true) (G.point j) =
    W.points ρ d true j - through G.point (d.task.core true) (W.points ρ d true) (G.point j)
  have e : through G.point (d.task.core true) (W'.points ρ d true) (G.point j) =
      through G.point (d.task.core true) (W.points ρ d true) (G.point j) :=
    Finset.sum_congr rfl fun i hi => by rw [h.2 i (Stop.mem_old_of_core hn hi)]
  rw [e, h.2 j hjo]
theorem Stop.badQ_spikedBy (hn : d.task.receivers = ∅) {y : Vals} (h : Stop.SpikedBy ρ W W' d y) : W'.badQ ρ d = W.badQ ρ d := by
  have hf : W'.FitQ ρ d ↔ W.FitQ ρ d := by
    simp only [World.FitQ]
    exact forall₂_congr fun j hj => forall_congr' fun hc => by rw [Stop.err_true_spikedBy hn h hj hc]
  have hr : W'.rootsQ ρ d = W.rootsQ ρ d := by
    ext r
    simp only [World.rootsQ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall₂_congr fun j hj => forall_congr' fun hc => by rw [Stop.err_true_spikedBy hn h hj hc]
  exact if_congr hf rfl hr
theorem Stop.coinQ_spikedBy (hG : G.Ok) (ht : d.task.Ok) (hn : d.task.receivers = ∅)
    (hcard : G.f (d.task.land false) + 1 ≤ #(d.task.core false)) {δ : Kq}
    (h : Stop.SpikedBy ρ W W' d (cut ((ρ d.task).count d.task false) (Stop.spike (ρ d.task) 3 (0, δ)))) :
    W'.coinQ ρ d = W.coinQ ρ d + δ := by
  have hc8 : ((ρ d.task).count d.task false).2 = 16 := by rw [Stop.count_of_new ht hn]; rfl
  have e := Stop.dealt_spikedBy hG ht hn hcard h
  have hv : (fun c : Fin 16 => (W'.dealt ρ d false c).2) = (fun c : Fin 16 => (W.dealt ρ d false c).2) + coordsq δ := by
    funext c
    have hc := c.2
    rw [e]
    simp [cut, hc8, hc, Stop.spike, narrow, Moulin.Engine.nth]
  show coordsq.symm (fun c : Fin 16 => (W'.dealt ρ d false c).2) = coordsq.symm (fun c : Fin 16 => (W.dealt ρ d false c).2) + δ
  rw [hv, map_add, coordsq.symm_apply_apply]
theorem Stop.spikedBy_bump (hd : d.sid = some I) (hdt : d.task = I.1) (hn : I.1.receivers = ∅) (hF : (ρ I.1).Fits I.1)
    (hdead : ¬ w.DeadAt I) {T : Table G} (hT : w.tables.lookup I = some T)
    (hmates : ∀ j ∈ d.task.parties \ G.corrupt, ∃ b, w.peerRun d j = some b) {shift : Vals →ₗ[Twin] Table G}
    (hs : Stop.ShiftOk I.1 false shift) (x : Vals) :
    Stop.SpikedBy ρ w (w.bump I (shift x)) d (cut ((ρ d.task).count d.task false) x) := by
  have hs' : Stop.ShiftOk d.task false shift := hdt ▸ hs
  have hF' : (ρ d.task).Fits d.task := hdt ▸ hF
  have hn' : d.task.receivers = ∅ := hdt ▸ hn
  have hsub : d.task.dealers.toFinset ⊆ d.task.parties := fun j hj =>
    Stop.mem_old_of_seats hn' (b := false) (by simpa [Task.dealtTo] using hj)
  have hsub' : (d.task.dealtTo false).toFinset ⊆ d.task.parties := fun j hj =>
    Stop.mem_old_of_seats hn' (List.mem_toFinset.1 hj)
  have key := hs'.2 (w.sessionView ρ d) rfl hF' (Stop.keyed_crew hd hn' hdead hsub hsub') T x
  constructor
  · intro j hj hC
    obtain ⟨b, hb⟩ := hmates j (Finset.mem_sdiff.2 ⟨Stop.mem_old_of_seats hn' hj, hC⟩)
    simp only [World.points]
    rw [Stop.holds_crew_bump (ρ := ρ) hd hT _ hb, Stop.holds_crew (ρ := ρ) hd hT hb]
    exact (key.1 j hC).2 hj
  · intro j hj
    obtain ⟨b, hb⟩ := hmates j hj
    simp only [World.points]
    rw [Stop.holds_crew_bump (ρ := ρ) hd hT _ hb, Stop.holds_crew (ρ := ρ) hd hT hb]
    have off : ∀ u, u ≠ Use.point false → u ≠ Use.deal false → ∀ i k, (shift x) i k u = 0 :=
      fun u h1 h2 i k => hs'.1 _ i k u h1 h2
    refine Stop.points_congr_keys (fun k => ?_) (fun k => ?_) (fun k => ?_) rfl
    · exact (Stop.holds_keys_off _ T _ (off _ (by simp) (by simp)) j k).1
    · exact (Stop.holds_keys_off _ T _ (off _ (by simp) (by simp)) j k).2
    · exact (Stop.holds_keys_off _ T _ (off _ (by simp) (by simp)) j k).2
theorem Stop.replyFirstQ_of (keeps : Keeps) : Stop.ReplyFirstQ := by
  intro G ρ U aim I shift hG hρ hI hk0 hs hn w s c r p a hw hc hr hd hco
  obtain ⟨⟨f, hf⟩, hdl, ⟨l, γ⟩, hy, hpl⟩ := hco
  have hK := keeps G ρ hG hρ
  have ha : a ∈ w.runs := List.mem_of_getElem? hc
  have hrun := hw.1.runs c a hc
  have hhon : a.party ∉ G.corrupt := (Finset.mem_sdiff.1 hrun.task.2).2
  have ht : I.1 = a.transcript.task := Stop.task_of_rid (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hr
  rcases I with ⟨It, In, Id⟩
  simp only at ht
  subst ht
  have hk1 : a.transcript.task.slots = 0 := hk0
  obtain ⟨⟨o, l', γ'⟩, hy0, he⟩ : ∃ y0, (ρ a.transcript.task).trace ⟨a.transcript.task, r :: a.transcript.past⟩ = some y0 ∧ y0.2 = (l, γ) := by
    simpa [Stop.heard, hk1, Option.mem_def, Option.map_eq_some_iff] using hy
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have h3 : 3 ≤ (r :: a.transcript.past).length := by
    unfold Plan.trace at hy0
    split_ifs at hy0 with h
    exact h
  have h2 : 2 ≤ a.transcript.past.length := by simp only [List.length_cons] at h3; omega
  have hOk : a.transcript.task.Ok := hrun.task.1
  have hF : (ρ a.transcript.task).Fits a.transcript.task := hρ _ hOk hk1
  have hcard := Stop.card_core_false hG hOk hn
  refine .inr (.inr ⟨w.coinQ ρ ⟨a.transcript.task, r :: a.transcript.past⟩, w.badQ ρ ⟨a.transcript.task, r :: a.transcript.past⟩,
    Stop.card_badQ (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hF hOk hn, fun δ z hz hns => ?_⟩)
  have hW := hw.2.1 δ
  have hm := hK.2.2 U _ _ (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) 3 (0, δ))), s) z hz
  have hz' : z.2.1.Sane ρ := hK.2.1 _ _ _ hW hm
  have g := grows_move hG hρ hW hm
  obtain ⟨⟨b, hb, hbd, hbs, -, -, -⟩, hoth, -⟩ := Stop.reply_run keeps hG hρ hW hc h2 hf hz
  have hne : a.transcript.past ≠ [] := by intro e; simp [e] at h2
  have hrid : a.transcript.sid = some (a.transcript.task, In, Id) := (Stop.rid_append [r] hne).symm.trans hr
  have hL : z.2.1.Lister ρ (a.transcript.task, In, Id) 3 b := ⟨hn, List.mem_of_getElem? hb, by rw [hbd]; exact hr,
    hbs ▸ hdl, hbs ▸ hhon, (l', γ'), by simp only [Stop.heard, hbd]; exact hy, hpl⟩
  have hbad : z.2.1.BadAt ρ 3 b := by
    by_contra hnb
    exact hns (.inr ⟨b, hL, hnb⟩)
  obtain ⟨y', hy', hin⟩ := hbad
  have hy'e : y' = (l', γ') := by
    simp only [Stop.heard, hbd, hk1, if_true, hy0, Option.map_some, Option.mem_def, Option.some.injEq] at hy'
    exact hy'.symm
  subst hy'e
  rw [if_neg (lt_irrefl 3), hbd, if_neg (not_not.2 hk1)] at hin
  have hmw : ∀ j ∈ a.transcript.task.parties \ G.corrupt, ∃ m, (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) 3 (0, δ)))).peerRun
      ⟨a.transcript.task, r :: a.transcript.past⟩ j = some m ∧ 2 ≤ m.transcript.past.length := by
    intro j hj
    obtain ⟨m, hmz, hm2, -⟩ := Stop.mates_of_lister hG hρ hz' hL j hj
    obtain ⟨hmm, hms, hmr, hme⟩ := mate_spec hmz
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmm
    by_cases hic : i = c
    · subst hic
      rw [hb] at hi
      cases hi
      refine ⟨a, mate_eq hW.toTidy ha (hbs.symm.trans hms) (by rw [hrid]; rfl) ?_, h2⟩
      rw [hrid, ← hr]
    · have hiW : (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) 3 (0, δ)))).runs[i]? = some m := (hoth i hic) ▸ hi
      refine ⟨m, mate_eq hW.toTidy (List.mem_of_getElem? hiW) hms hmr ?_, hm2⟩
      rw [hme, hbd]
  have hsame : Stop.SamePoints ρ (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) 3 (0, δ)))) z.2.1
      ⟨a.transcript.task, r :: a.transcript.past⟩ ⟨a.transcript.task, r :: a.transcript.past⟩ := ⟨rfl, fun bb j hj => by
    obtain ⟨m, hmj, hm2⟩ := hmw j hj
    simp only [World.points]
    rw [Stop.holds_grow hW.toTidy hz'.toTidy g hmj hm2 fun e => absurd (mate_task hmj ▸ hk1) e]⟩
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hw.2.2.1
  have hsp : Stop.SpikedBy ρ w (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) 3 (0, δ)))) ⟨a.transcript.task, r :: a.transcript.past⟩
      (cut ((ρ a.transcript.task).count a.transcript.task false) (Stop.spike (ρ a.transcript.task) 3 (0, δ))) :=
    Stop.spikedBy_bump (ρ := ρ) (w := w) (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hr rfl hn (hρ _ hI hk0) hd hT
      (fun j hj => let ⟨m, hm, _⟩ := hmw j hj; ⟨m, hm⟩) hs (Stop.spike (ρ a.transcript.task) 3 (0, δ))
  have e1 : z.2.1.coinQ ρ ⟨a.transcript.task, r :: a.transcript.past⟩ =
      (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) 3 (0, δ)))).coinQ ρ ⟨a.transcript.task, r :: a.transcript.past⟩ :=
    Stop.coinQ_same (d := ⟨a.transcript.task, r :: a.transcript.past⟩) (d' := ⟨a.transcript.task, r :: a.transcript.past⟩) hn hsame
  have e2 : z.2.1.badQ ρ ⟨a.transcript.task, r :: a.transcript.past⟩ =
      (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) 3 (0, δ)))).badQ ρ ⟨a.transcript.task, r :: a.transcript.past⟩ :=
    Stop.badQ_same (d := ⟨a.transcript.task, r :: a.transcript.past⟩) (d' := ⟨a.transcript.task, r :: a.transcript.past⟩) hn hsame
  have e3 : (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) 3 (0, δ)))).coinQ ρ ⟨a.transcript.task, r :: a.transcript.past⟩ =
      w.coinQ ρ ⟨a.transcript.task, r :: a.transcript.past⟩ + δ :=
    Stop.coinQ_spikedBy (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hG hOk hn hcard hsp
  have e4 : (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) 3 (0, δ)))).badQ ρ ⟨a.transcript.task, r :: a.transcript.past⟩ =
      w.badQ ρ ⟨a.transcript.task, r :: a.transcript.past⟩ :=
    Stop.badQ_spikedBy (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hn hsp
  rw [e1, e2, e3, e4] at hin
  exact hin
end MoulinHelped.Adaptive
