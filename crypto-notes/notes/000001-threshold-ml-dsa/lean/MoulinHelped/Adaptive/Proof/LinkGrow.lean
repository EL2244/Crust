import MoulinHelped.Adaptive.Proof.LinkHandLaw
import MoulinHelped.Adaptive.Proof.LinkLiftBase
/-! # A first commit extends the family on the game's side -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First
open MoulinHelped.Adaptive.Tags (Elt Barred gained)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w₀ w w' : World G} {ds : List (Due G)} {h : Held G} {Φ : Fam G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}
  {C : Crowd G} {ε : Elt × Elt → Party G → OutputShares} {v : Party G → OutputShares} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}

theorem Stuck.mono (b : ∀ d i j, w.Parted d i j → w'.Parted d i j) (h : Stuck w C) : Stuck w' C := let ⟨j, hj, x⟩ := h; ⟨j, hj, barred_mono b x⟩
theorem Bumps.mono (b : ∀ d i j, w.Parted d i j → w'.Parted d i j) (h : Bumps w C ε) : Bumps w' C ε :=
  ⟨h.old, h.first, fun v => (h.test v).imp fun _ x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.imp_left (Stuck.mono b)⟩⟩
omit [Bad] in
theorem fit_none (r : Elt) : fitSum (5960, 2704) r (cat (5912, 2608) 0 0) = 0 := by rw [cat_zero, ← fitSumL_apply, map_zero]
theorem bumps_stuck (st : Stuck w C) : Bumps w C 0 :=
  ⟨fun _ j _ => Tags.fill_zero .., fun _ j _ => by rw [Pi.zero_apply, Pi.zero_apply, Tags.fill_zero, add_zero],
    fun _ => ⟨0, fun j _ => by rw [Pi.zero_apply, Pi.zero_apply, Tags.fill_zero, smul_zero]; exact ⟨rfl, rfl⟩, fun _ _ => element_zero _, fit_none _, .inl st⟩⟩
/-- The family with the change ε for session number no. -/
abbrev Fam.put (Φ : Fam G) (no : ℕ) (ε : Elt × Elt → Party G → OutputShares) : Fam G := ⟨Φ.shut, update Φ.Γ no ε⟩
omit [Bad] in
theorem pre_put {no n : ℕ} (e : n ≠ no) (u : Noise G) : (Φ.put no ε).pre u n = Φ.pre u n := by simp only [Fam.pre, update_of_ne e]
variable (hG : G.Ok) (W : Well w₀ g h.s ds) (M : Members g w₀ ds Φ h) (buf : ∀ e ∈ h.buf, e.runNo < ds.length) (ps : w₀.Passing h.s.takes w a κ I)
include W M buf ps in
theorem member_put (u : Noise G) : (Φ.put w.committed.length ε).member u (w.with I v, h) =
    ((Fam.world w Φ u).with I (v + ε (nth u w.committed.length)), Fam.held w Φ u h) := by
  have len : ds.length = w.committed.length := ps.grows.passed ▸ W.owes.length
  have opn : (Φ.put w.committed.length ε).pre u w.committed.length = ε (nth u w.committed.length) := by
    rw [Fam.pre_open fun c => (len ▸ M.shut.1 _ c).false]; exact congrFun (update_self ..) _
  refine Prod.ext ?_ ?_
  · refine congrArg (fun p => { w with committed := p }) ?_
    show (w.committed ++ [(I, v)]).mapIdx _ = w.committed.mapIdx _ ++ _
    rw [List.mapIdx_concat]
    refine congrArg₂ _ (List.ext_getElem? fun n => ?_) (congrArg (fun x => [(I, v + x)]) opn)
    simp only [List.getElem?_mapIdx]
    rcases e : w.committed[n]? with _ | y
    · rfl
    · exact congrArg (fun x => some (y.1, y.2 + x)) (pre_put (List.getElem?_eq_some_iff.1 e).1.ne u)
  · show Fam.held _ _ u h = _
    have r : h.s.runs.map (Fam.gap (w.with I v) (Φ.put w.committed.length ε) u).run = h.s.runs.map (Fam.gap w Φ u).run := List.map_congr_left fun b hb => by
      obtain ⟨C, hC, -⟩ := W.tidy.runs b hb
      have lt := (List.getElem?_eq_some_iff.1 hC).1
      rw [crowds_length, len] at lt
      have t : Tags.taskAt (w.with I v) b.own.1 = Tags.taskAt w b.own.1 := by rw [Tags.taskAt, Tags.taskAt, World.with, List.getElem?_append_left lt]
      simp only [Tags.Gap.run, Fam.gap, t, pre_put lt.ne]
    have b : h.buf.map ((Φ.put w.committed.length ε).entry u) = h.buf.map (Φ.entry u) := List.map_congr_left fun e he => by
      rw [Fam.entry, pre_put (len ▸ buf e he).ne]; rfl
    rw [Fam.held, Fam.held, Fam.state_eq, Fam.state_eq, r, b]
include hG W M buf ps in
theorem members_put (look : w₀.committed.lookup I = none) (sd : w.Sound Task.plan a.transcript) {y : Party G → Vals}
    (adds : ∀ x, ∃ aim π, v + ε x = w.added a κ aim π + fun j => Pi.single .wideMask (y j)) (base : ε 0 = 0)
    (zero : ¬ a.transcript.task matches .reshare .. → ε = 0)
    (bump : a.transcript.task matches .reshare .. → Bumps w ((w.due a κ h.s).plain w.committed.length (w.of w.committed.length) v) ε) :
    Members g (w.with I v) (ds ++ [w.due a κ h.s]) (Φ.put w.committed.length ε) h := by
  have hp := ps.grows.passed
  have len : ds.length = w.committed.length := hp ▸ W.owes.length
  have cs := (crowds_with (I := I) (v := v) (D := w.due a κ h.s) len).trans (congrArg (· ++ _) (crowds_congr hp))
  have ct : ((w.due a κ h.s).crowd w.committed.length (w.of w.committed.length) v).t matches .reshare .. ↔ a.transcript.task matches .reshare .. := by
    rw [show ((w.due a κ h.s).crowd w.committed.length (w.of w.committed.length) v).t = a.transcript.task.afterCommit from Transcript.after_t _]
    rcases a.transcript.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl
  have sane : ∀ v, (w.with I v).Sane Task.plan := by simpa only [look, Option.isSome_none, Bool.false_eq_true, if_false] using ps.sane
  have owes : w.Owes ds := by unfold World.Owes; rw [hp]; exact W.owes.imp fun _ _ h => ⟨h.1, ps.grows.pays _ h.2⟩
  obtain ⟨-, lt, -⟩ := firsts_holds G w ds a κ I h.s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
  have R : Well (w.with I v) g h.s (ds ++ [w.due a κ h.s]) := by
    obtain ⟨aim, π, e⟩ := adds 0
    have := ((kept_holds G g hG).2 _ _ _ W).2.1 w a κ I ps
    rw [look, if_neg (by simp)] at this
    rw [base, add_zero] at e
    exact e ▸ (this sd aim π y).well
  refine ⟨fun u => ?_, fun n => ?_, fun n hn => ?_, ⟨fun n c => ?_, by rw [List.length_append, len]; exact lt⟩, fun C hC hb op => ?_, M.ghosts⟩
  · obtain ⟨aim, π, e⟩ := adds (nth u w.committed.length)
    have m := member_put (ε := ε) (v := v) W M buf ps u
    have := ((kept_holds G g hG).2 _ _ _ (M.well u)).2.1 (Fam.world w Φ u) a κ I (by rw [Fam.takes]; exact Fam.passing ps)
    rw [Fam.lookup, look, if_neg (by simp)] at this
    replace this := (this sd aim π y).well
    rw [Fam.due, ← Fam.held_congr hp] at this
    rw [show Fam.world (w.with I v) _ u = _ from congrArg Prod.fst m, show Fam.held (w.with I v) _ u h = _ from congrArg Prod.snd m, e]
    exact this
  · by_cases e : n = w.committed.length
    · rw [e]; exact (congrFun (update_self ..) _).trans base
    · exact (congrFun (update_of_ne e ..) _).trans (M.base n)
  · rw [cs] at hn
    by_cases e : n = w.committed.length
    · rw [e]
      refine (update_self ..).trans (zero fun c => hn _ ?_ (ct.2 c))
      rw [e]
      exact (congrArg (_[·]?) (len.symm.trans crowds_length.symm)).trans List.getElem?_concat_length
    · exact (update_of_ne e ..).trans (M.zero n fun C hC => hn C ((List.getElem?_append_left (List.getElem?_eq_some_iff.1 hC).1).trans hC))
  · rw [List.length_append]; exact (M.shut.1 n c).trans_le (Nat.le_add_right ..)
  · rw [cs] at hC
    rcases List.mem_append.1 hC with hC | hC
    · have ne : C.no ≠ w.committed.length := by
        have := (List.getElem?_eq_some_iff.1 (crowd_at hC)).1
        rw [crowds_length, len] at this; exact this.ne
      obtain ⟨B, q⟩ := M.bumps C hC hb op
      rw [show (Φ.put w.committed.length ε).Γ C.no = Φ.Γ C.no from update_of_ne ne ..]
      exact ⟨B.mono ps.grows.parted, q.imp_left (Stuck.mono ps.grows.parted)⟩
    · obtain rfl := List.mem_singleton.1 hC
      have rs := ct.1 hb
      refine ⟨?_, .inr fun j d tg u => absurd u (quiet_of W R (crowd_mem W hp v) len.symm j d tg)⟩
      have pl : a.transcript.task.slots = 0 := by
        rcases e : a.transcript.task with _ | _ | _ <;> rw [e] at rs
        · cases rs
        · cases rs
        · rfl
      rw [crowd_plain pl]
      show Bumps _ _ (update Φ.Γ w.committed.length ε w.committed.length)
      rw [update_self]
      exact Bumps.mono (w := w) (fun _ _ _ => id) (bump rs)
/-- The change that moves the multiplier and its mask by each pair, where no new party is barred. -/
theorem bumps_open (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) {s : State G} (hr : (w.due a κ s).base.sid = a.transcript.sid)
    (ns : ¬ ∃ j ∈ G.members ρ \ G.corrupt, Barred (w.due a κ s).base w j) : ∃ ε : OutputShares → Elt × Elt → Party G → OutputShares,
    (∀ x (F : (Party G → OutputShares) → ℝ≥0∞), avg (w.handed a κ) (fun y => avg (unif (Table G)) fun π => F (w.added a κ y π)) =
      avg (w.handed a κ) fun y => avg (unif (Table G)) fun π => F (w.added a κ y π + ε y x)) ∧
    ∀ y π, (∀ x, ∃ aim π', w.added a κ y π + ε y x = w.added a κ aim π') ∧ ε y 0 = 0 ∧
      ∀ no of, Bumps w ((w.due a κ s).plain no of (w.added a κ y π)) (ε y) := by
  choose σ c law H using fun x => shear (co := 0) hG ok ht hr ns (X := 0) (map_zero (cutL _)) (fun _ => 0) x fun _ _ _ => rfl
  have old : a.transcript.task.parties = S := by rw [ht]; rfl
  have new : a.transcript.task.receivers = G.members ρ := by rw [ht]; rfl
  have ld : Tags.land a.transcript.task = ρ := by rw [ht]; rfl
  obtain ⟨ε, e0, e1⟩ : ∃ ε : OutputShares → Elt × Elt → Party G → OutputShares, (∀ y, ε y 0 = 0) ∧
      ∀ y x, x ≠ 0 → ε y x = gained w a.transcript (Pi.single .keyMask (cat (5912, 2608) 0 (σ x y))) (c x y) :=
    ⟨fun y x => if x = 0 then 0 else _, fun _ => if_pos rfl, fun _ _ z => if_neg z⟩
  refine ⟨ε, fun x F => ?_, fun y π => ⟨fun x => ?_, e0 y, fun no of => ⟨fun x j hj => ?_, fun x j hj => ?_, fun x => ?_⟩⟩⟩
  · rcases eq_or_ne x 0 with rfl | z
    · simp only [e0, add_zero]
    · simp only [e1 _ x z, ← Tags.added_add]; exact law x fun y π => F (w.added a κ y π)
  · rcases eq_or_ne x 0 with rfl | z
    exacts [⟨_, _, by rw [e0, add_zero]⟩, ⟨_, _, by rw [e1 y x z, ← Tags.added_add]⟩]
  · show fill a.transcript.task j 0 _ = 0
    replace hj : j ∈ S := old ▸ (mem_sdiff.1 hj).1
    rcases eq_or_ne x 0 with rfl | z
    · rw [e0]; exact Tags.fill_zero ..
    · have e : cut (5912, 2608) (if a.transcript.task.IsLeader j then cat (5912, 2608) 0 (σ x y) else 0) = 0 := by
        split_ifs
        exacts [(cut_cat ..).trans (map_zero (cutL _)), map_zero (cutL _)]
      rw [e1 y x z, (fill_gained ht _ _ _ j).2 hj, World.pads_old _ (new ▸ disjoint_left.1 (hand_seats ok ht).2 hj), show a.transcript.task.holders = S by rw [ht]; rfl,
        (H x y).1, Tags.padOn_none, zero_sub, ← cutL_apply, map_neg, cutL_apply, e, neg_zero, Pi.single_zero, Pi.single_zero, add_zero]
  · show handSum a.transcript.task j (Tags.land a.transcript.task) (_ + fill a.transcript.task j 0 _) = handSum a.transcript.task j (Tags.land a.transcript.task) _
    rw [ld]
    rcases eq_or_ne x 0 with rfl | z
    · rw [e0, Pi.zero_apply, Tags.fill_zero, add_zero]
    · rw [e1 y x z]; exact ((H x y).2 π no of 0).first j (new ▸ hj)
  · show ∃ τ, (∀ j ∈ a.transcript.task.receivers \ G.corrupt, fill a.transcript.task j 0 _ .tagTest = vanishing (Tags.land a.transcript.task) j • τ ∧
      fill a.transcript.task j 0 _ .keyMask = 0) ∧ _
    rw [ld, new]
    by_cases z : x = 0
    · refine ⟨0, fun j _ => ?_, fun _ _ => element_zero _, fit_none _, .inr ?_⟩
      · rw [z, e0, Pi.zero_apply, Tags.fill_zero, smul_zero]; exact ⟨rfl, rfl⟩
      · simp only [z, element_zero, Prod.fst_zero, Prod.snd_zero, add_zero, sub_self, implies_true, and_self]
    · have K := (H x y).2 π no of 0
      obtain ⟨p0, p1, p3, p4, p7⟩ := K.parts
      refine ⟨σ x y, fun j hj => ?_, fun e he => ?_, K.row, .inr ⟨p3, p4, fun f => (K.prod f).2⟩⟩
      · rw [e1 y x z]; exact ⟨(K.test j hj).1, (K.test j hj).2.trans (smul_zero _)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        exacts [p0, p1, K.calm p1, p7]
include hG W M buf ps in
theorem grows_at (look : w₀.committed.lookup I = none) (sd : w.Sound Task.plan a.transcript)
    (F : Noise G → (Party G → OutputShares) → ℝ≥0∞) (H : (Party G → OutputShares) → ℝ≥0∞)
    (le : ∀ v ε, Members g (w.with I v) (ds ++ [w.due a κ h.s]) (Φ.put w.committed.length ε) h →
      (∀ u, (Φ.put w.committed.length ε).member u (w.with I v, h) = ((Fam.world w Φ u).with I (v + ε (nth u w.committed.length)), Fam.held w Φ u h)) →
      avg (unif (Noise G)) (fun u => F u (v + ε (nth u w.committed.length))) ≤ H v) :
    avg (unif (Noise G)) (fun u => midMean w a κ (F u)) ≤ midMean w a κ H := by
  obtain ⟨ok, rid, -⟩ := first_facts firsts_holds hG W ps look
  by_cases op : ∃ S key ρ, a.transcript.task = .reshare S key ρ ∧ ¬ ∃ j ∈ G.members ρ \ G.corrupt, Barred (w.due a κ h.s).base w j
  · obtain ⟨S, key, ρ, ht, ns⟩ := op
    obtain ⟨ε, law, K⟩ := bumps_open hG ok ht (rid.trans ps.run.2.2.symm) ns
    simp only [mid_hand ht]
    rw [congrArg (avg _) (funext fun u => law (nth u w.committed.length) (F u)), Up.mean_comm]
    refine Up.mean_mono _ fun y _ => (Up.mean_comm ..).trans_le (Up.mean_mono _ fun π _ => ?_)
    obtain ⟨k1, k2, k3⟩ := K y π
    refine le _ _ (members_put (y := 0) hG W M buf ps look sd (fun x => ?_) k2 (fun c => absurd (by rw [ht]) c) fun _ => k3 _ _) (member_put W M buf ps)
    obtain ⟨aim, π', e⟩ := k1 x
    exact ⟨aim, π', e.trans (by simp only [Pi.zero_apply, Pi.single_zero]; exact (add_zero _).symm)⟩
  · unfold midMean
    refine (Up.mean_comm ..).trans_le (Up.mean_mono _ fun y _ => (Up.mean_comm ..).trans_le (Up.mean_mono _ fun π _ =>
      (Up.mean_comm ..).trans_le (Up.mean_mono _ fun n _ => ?_)))
    have := le _ 0 (members_put hG W M buf ps look sd (fun _ => ⟨y, π, add_zero (w.added a κ y π + midOwn a.transcript.task n)⟩) rfl (fun _ => rfl) fun c => ?_)
      (member_put W M buf ps)
    · simpa only [Pi.zero_apply, add_zero] using this
    · rcases e : a.transcript.task with _ | _ | ⟨S, key, ρ⟩
      · rw [e] at c; cases c
      · rw [e] at c; cases c
      · have st := not_not.1 fun c => op ⟨S, key, ρ, e, c⟩
        rw [show G.members ρ = a.transcript.task.receivers by rw [e]; rfl] at st
        exact bumps_stuck st
theorem grows : Grows := fun _ _ _ _ _ _ _ _ _ _ hG W M buf ps look sd F H le => grows_at hG W M buf ps look sd F H le
end MoulinHelped.Adaptive.Link
