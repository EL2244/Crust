-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagEnter`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBlindBase
import MoulinHelped.Adaptive.Static.Proof.Fast.TagStep
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open scoped ENNReal
variable {G : Setup} {β : Type} {g : Oracles} {s : State G} {Γ : Ghost G} {w : World G} {ds : List (Due G)} {C : Crowd G}
  {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {Δ : Gap G} {dr} {wide : Bool → X Vals} {pad : Pad G}

def keyOfGap (Δ : Gap G) (t : Task G) (j : Party G) : Vals := match t with
  | .batch _ k _ | .reshare _ k _ => vanishing k.committee j • Δ.recs k.keyNo | _ => 0
theorem share_lift (t : Task G) (j : Party G) (hj : j ∈ t.parties ∪ t.receivers) (h : (s.share t j).isSome) : fill t j (((lift Δ dr s).share t j).getD 0) =
    fun o => fill t j ((s.share t j).getD 0) o + fill t j (keyOfGap Δ t j) 0 := by
  funext o
  rw [← fill_add, add_zero]
  have key (k : KeyInfo) (h : (s.stored.find? fun x => x.1 = j ∧ x.2.1 = k).isSome) :
      (((lift Δ dr s).stored.find? fun x => x.1 = j ∧ x.2.1 = k).map (·.2.2)).getD 0 =
        ((s.stored.find? fun x => x.1 = j ∧ x.2.1 = k).map (·.2.2)).getD 0 + vanishing k.committee j • Δ.recs k.keyNo := by
    show (((s.stored.map _).find? _).map _).getD 0 = _
    rw [List.find?_map]
    show ((Option.map _ (s.stored.find? fun x => x.1 = j ∧ x.2.1 = k)).map _).getD 0 = _
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    have := List.find?_some hx
    simp only [decide_eq_true_eq] at this
    simp only [hx, Option.map_some, Option.getD_some, this.1, this.2]
  cases t with
  | keygen => rfl
  | batch S k K =>
    have c : j ∈ (Task.batch S k K : Task G).parties := (mem_union.1 hj).resolve_right (notMem_empty _)
    simp only [State.share, if_pos c] at h ⊢; rw [key k (Option.isSome_map ▸ h)]; rfl
  | reshare S k ρ =>
    by_cases c : j ∈ (Task.reshare S k ρ : Task G).parties
    · simp only [State.share, if_pos c] at h ⊢; rw [key k (Option.isSome_map ▸ h)]; rfl
    · funext x; cases x <;> simp only [fill, show j ∉ S from c, decide_false]
theorem enter_lift (tag : Bool) (e : Entry G) (o : OutputShares) (run : ∀ u, Entry.run { e with out := o } (lift Δ dr s) u = Δ.run (e.run s u))
    (bl : ∀ u, Blind g Δ (e.run s u) e.flow) (st : UpTag.Still g (lift Δ dr s) e.runNo e.flow) :
    fixed g (State.enter (hooksOf wide tag pad) { e with out := o } (lift Δ dr s)) = (fixed g (e.draw (plainHooks wide pad))).map fun u =>
      let y := (s.add (e.run s u)).ends g s.runs.length (e.run s u) e.flow; (y.1, lift Δ dr y.2) := by
  rw [enter_eq, fixed_bind]
  refine congrArg₂ PMF.bind (by cases tag <;> rfl) (funext fun u => ?_)
  rw [settle_any tag (add_get ..) st, run, show (lift Δ dr s).runs.length = s.runs.length from List.length_map ..]
  refine congrArg PMF.pure (Eq.trans ?_ (ends_lift g Δ dr _ (add_get ..) (bl u)))
  simp only [State.add, lift, Gap.state, List.map_append, List.map_cons, List.map_nil]; rfl
theorem entry_world (enters : Enters) (hG : G.Ok) {w : World G} (sane : w.Sane Task.plan) (owes : w.Owes ds) (run : a ∈ w.runs ∧ a.result = some κ ∧ a.transcript.sid = some I)
    (Δ : Gap G) : (Δ.world w).entryAt I a κ = { w.entryAt I a κ with out := (w.entryAt I a κ).out + Δ.pre (w.entryAt I a κ).runNo a.party } := by
  obtain ⟨no, D, v, hD, hv, he, -⟩ := enters G w ds a κ I hG sane owes run.1 run.2.1 run.2.2
  obtain ⟨no', D', v', hD', hv', he', -⟩ := enters G (Δ.world w) ds a κ I hG (sane_passed sane (world_rids ..)) (owes_passed owes (world_rids ..))
    run.1 run.2.1 run.2.2
  have : ((Δ.world w).entryAt I a κ).runNo = (w.entryAt I a κ).runNo := congrArg (List.idxOf I) (world_rids Δ w)
  rw [he, he'] at this
  obtain rfl : no' = no := this
  obtain rfl := Option.some.inj (hD.symm.trans hD')
  rw [world_get, hv] at hv'
  obtain rfl : v + Δ.pre no' = v' := (Prod.ext_iff.1 (Option.some.inj hv')).2
  rw [he', he, world_of, Pi.add_apply, add_assoc]
theorem entries_of (stays : Stays) (blinds : Blinds) (enters : Enters) (kept : Kept') : Entries := by
  intro G β g pad F F' s Γ w ds f I a κ hG B good R
  by_cases bad : Bad s Γ w ds
  · exact bad_le bad _ (fun n => Up.mean_le _ fun _ _ => B.one _) _
  have sane : w.Sane Task.plan := sane_passed good.well.sane (world_rids _ w).symm
  have owes : w.Owes ds := owes_passed good.well.owes (world_rids _ w).symm
  obtain ⟨no, D, v, hD, hv, he, hl, up, seat, part⟩ := enters G w ds a κ I hG sane owes R.run.1 R.run.2.1 R.run.2.2
  have ent (Δ : Gap G) {w' : World G} (s' : w'.Sane Task.plan) (o' : w'.Owes ds) (h : w'.runs = w.runs) :=
    entry_world enters hG s' o' (a := a) (κ := κ) (I := I) (h ▸ R.run) Δ
  have ev : (virt w s).entryAt I a κ = ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v a.party + bump (taskAt w no) (notes s no) a.party⟩ := by
    have := ent (shift w (notes s)) sane owes rfl
    rw [he] at this; exact this
  set C := crowdOf (virt w s) no D
  have hC : (crowds s w ds)[no]? = some C := by rw [crowds_get, hD]; rfl
  have mC := List.mem_of_getElem? hC
  have ok := good.ok mC
  obtain ⟨hl', up'⟩ := Transcript.after_step hl up fun h => by have := (owes_pays owes hD).packed h; omega
  have u : C.Under a.transcript.afterCommit := ⟨hl'.ge, up'⟩
  have at0 : C.at a.transcript.afterCommit = 0 := Nat.sub_eq_zero_of_le hl'.le
  have tC : a.transcript.afterCommit.task = C.t := u.t
  have ta : a.transcript.task = D.base.task := (congrArg Transcript.task up :)
  have tw : taskAt w no = a.transcript.task := (task_due owes hD).trans ta.symm
  have sC : a.party ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt := by rw [← tC, Transcript.after_t, Task.after_old, Task.after_new]; exact seat
  have fresh : ∀ b ∈ s.runs, b.party = a.party → b.own.1 ≠ no := by have := R.fresh; rwa [ev] at this
  have bare : ∀ τ ∈ s.tags, τ.1 = a.party → ¬ C.Under τ.2.1 := fun τ hτ e x => by
    obtain ⟨-, -, b, hb, nb, sb, -⟩ := tag_under good.well.tidy mC hτ x
    exact fresh b hb (sb.trans e) nb
  have quiet (y : Loc) : lump C.t (notes s no) a.party = 0 ∧ lump C.t (notes s no + mend s C Γ y) a.party = 0 := by
    by_cases m : a.party ∈ C.t.testers
    · have z (k) (hk : k ≠ 0) : drew s no k = .none := good.undrawn mC (n := 0) hk (mem_sdiff.2 ⟨m, (mem_sdiff.1 sC).2⟩) (Nat.zero_le _)
        fun τ hτ e x => absurd x (bare τ hτ e)
      have n0 : notes s no = 0 := by simp [notes, z]
      have m0 : mend s C Γ y = 0 := if_neg (by rw [show C.no = no from rfl, z 5 (by decide)]; nofun)
      rw [m0, n0, add_zero, lump_zero]; exact ⟨rfl, rfl⟩
    · exact ⟨lump_out (.inl m) _, lump_out (.inl m) _⟩
  have fb (ε) : fill C.t a.party 0 (bump (taskAt w no) ε a.party) = lump C.t ε a.party := by
    rw [tw, ← (lump_after a.transcript.task).2, ← Transcript.after_t, tC]; exact fill_bump ok (mem_sdiff.1 sC).1 ε
  have held : (s.share C.t a.party).isSome := by
    rcases mem_union.1 (mem_sdiff.1 sC).1 with m | m
    · rw [show s.share C.t a.party = _ from (good.well.keys no D hD).1 _ (mem_sdiff.2 ⟨m, (mem_sdiff.1 sC).2⟩)]; rfl
    · have := disjoint_right.1 (disjoint_old_new ok) m
      unfold State.share; split <;> first | rfl | (rw [if_neg this]; rfl)
  let e : Entry G := ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v a.party + bump (taskAt w no) (notes s no) a.party⟩
  have out : fill e.transcript.task e.party ((s.share e.transcript.task e.party).getD 0) e.out = C.E e.party := by
    have pv : (virt w s).committed[no]? = some (I, v + bump (taskAt w no) (notes s no)) := (world_get ..).trans (by rw [hv]; rfl)
    show fill a.transcript.afterCommit.task a.party ((s.share a.transcript.afterCommit.task a.party).getD 0) (D.raw a.party + v a.party + bump (taskAt w no) (notes s no) a.party) =
      fill C.t a.party (D.key a.party) (D.raw a.party + (virt w s).committed[no]?.elim 0 (·.2 a.party))
    rw [pv, tC, add_assoc]
    by_cases m : a.party ∈ C.t.parties
    · rw [show s.share C.t a.party = _ from (good.well.keys no D hD).1 _ (mem_sdiff.2 ⟨m, (mem_sdiff.1 sC).2⟩)]; rfl
    · have nw := (mem_union.1 (mem_sdiff.1 sC).1).resolve_left m
      rcases e : C.t with _ | _ | ⟨S, k, ρ⟩ <;> rw [e] at m nw
      exacts [absurd nw (notMem_empty _), absurd nw (notMem_empty _), funext fun x => by
        cases x <;> simp only [fill, show a.party ∉ S from m, decide_false] <;> rfl]
  have fl (x) := (good.well.tidy.enter (e := e) hC u at0 sC (world_of _ w no).symm rfl out fresh x).1
  have re : s.Reached C a.party a.transcript.afterCommit := ⟨u, sC, fun w => absurd w.2 (by omega), by omega, fun _ _ _ h => by omega, fun w => absurd w.1.2 (by omega)⟩
  have far (k) (hk : 2 ≤ k) : ¬ AtStep C a.transcript.afterCommit k := fun y => by have := y.2; have := (lag_bounds (C := C) k).1; omega
  have bl (n x) := blind_both (a := e.run s x) blinds hG good bad n hC re ⟨x, by
      rw [Crowd.owns, if_neg (show ¬ C.Past (e.run s x) from fun p => p.elim (fun w => absurd w.2 (by show ¬ 3 ≤ C.at a.transcript.afterCommit; omega)) nofun)]
      exact congrArg (· + Pi.single .wideMask x) out⟩ (fun _ => ?_) (fun k hk _ y => absurd y (far k (by have := (mem_Icc.1 hk).1; omega)))
    (fun _ y => absurd y (far 2 le_rfl)) fun _ τ hτ e x => absurd x (bare τ hτ e)
  swap
  · rintro ⟨hn, k, hk, p⟩
    change D.base.afterCommit.task.receivers ≠ ∅ at hn
    change k ∈ ((D.base.afterCommit.task.parties ∪ D.base.afterCommit.task.receivers) \ G.corrupt).erase _ at hk
    change w.Parted D.base.afterCommit _ k ∨ w.Parted D.base.afterCommit k _ at p
    have plain : D.base.afterCommit = D.base := Transcript.after_plain (by
      rw [Transcript.after_t] at hn
      rcases e : D.base.task with _ | ⟨S, key, K, _ | k, x, y⟩ | _ <;> rw [e] at hn <;> first | rfl | exact absurd rfl hn)
    rw [plain, ← ta] at hn hk; rw [plain] at p
    have := part hn k (mem_of_mem_erase hk) (ne_of_mem_erase hk)
    exact p.elim this.1 this.2
  have st (s' : State G) : UpTag.Still g s' e.runNo e.flow := fun f k m of x y hf h _ => by
    rw [fl 0] at hf
    obtain ⟨-, hm, at', -⟩ := step_tag hf h
    exact far m (mem_Icc.1 hm).1 ⟨u, at'⟩
  have own (o : OutputShares) (x) : (Entry.run { e with out := D.raw a.party + v a.party + o } s x).own.2 = (e.run s x).own.2 + fill C.t a.party 0 o := by
    show fill a.transcript.afterCommit.task _ _ _ + _ = fill a.transcript.afterCommit.task _ _ _ + _ + _
    rw [tC, ← add_zero ((s.share C.t a.party).getD 0), fill_add, fill_add, fb, (quiet 0).1, add_zero]
    exact add_right_comm ..
  have one (n x) : Entry.run { e with out := D.raw a.party + v a.party + (coins s Γ w ds n).pre no a.party } (lift (coins s Γ w ds n) id s) x =
      (coins s Γ w ds n).run (e.run s x) := by
    have sh : (lift (coins s Γ w ds n) id s).share = s.share := by rw [lift_id, shift_state]; rfl
    refine congrArg (fun o => (⟨a.party, a.transcript.afterCommit, (no, o), [], .none, .none⟩ : OnlineRun G)) ?_
    refine Eq.trans ?_ ((own _ x).trans (congrArg (_ + ·) ((fb _).trans (congrFun₂ (good.task mC) _ _).symm)))
    show fill _ _ ((State.share _ _ _).getD 0) _ + _ = _
    rw [sh]; rfl
  have two (n x) : Entry.run { e with out := D.raw a.party + v a.party + (coins s Γ w ds n).pre no a.party + (realGap s Γ (crowds s w ds) n).pre no a.party }
      (above s Γ w ds n s) x = (realGap s Γ (crowds s w ds) n).run ((coins s Γ w ds n).run (e.run s x)) := by
    have sh : ((coins s Γ w ds n).state s).share = s.share := by rw [shift_state]; rfl
    refine congrArg (fun o => (⟨a.party, a.transcript.afterCommit, (no, o), [], .none, .none⟩ : OnlineRun G)) ?_
    have h1 := congrArg (·.own.2) (one n x)
    have gap : fill C.t a.party 0 ((realGap s Γ (crowds s w ds) n).pre no a.party) + fill C.t a.party (keyOfGap (realGap s Γ (crowds s w ds) n) C.t a.party) 0 =
        (realGap s Γ (crowds s w ds) n).post no a.party := by
      rw [← fill_add, zero_add, add_zero]
      simp only [realGap, hC, Option.elim]
      split_ifs with t
      · rw [(quiet _).2, sub_zero, filled, Crowd.keyNo]
        rcases t.cases with ⟨ρ, e⟩ | ⟨S, k, ρ, e⟩ <;> simp only [loc, Crowd.keyNo, e] <;> rfl
      · have := good.hides C mC
        rw [if_neg t] at this
        rw [show Γ.pre no = 0 from this]
        rcases e : C.t with _ | ⟨S, k, K⟩ | _
        exacts [absurd (by rw [Tests, e]; nofun) t, by
          funext y; by_cases c : y = .key
          · subst c; simp only [fill, keyOfGap, update_self, ← cutL_apply, map_smul]; rw [cutL_apply, keyGap, (cut_recGap ..).1, smul_zero]; rfl
          · simp only [fill, update_of_ne c]; rfl, absurd (by rw [Tests, e]; nofun) t]
    show fill a.transcript.afterCommit.task a.party ((State.share (lift _ _ _) _ _).getD 0) (D.raw a.party + v a.party + (coins s Γ w ds n).pre no a.party +
      (realGap s Γ (crowds s w ds) n).pre no a.party) + _ = ((coins s Γ w ds n).run (e.run s x)).own.2 + (realGap s Γ (crowds s w ds) n).post no a.party
    rw [tC, share_lift _ _ (mem_sdiff.1 sC).1 (sh ▸ held), ← h1, ← gap]
    show fill _ _ _ _ + _ + _ = fill a.transcript.afterCommit.task a.party ((State.share ((coins s Γ w ds n).state s) a.transcript.afterCommit.task a.party).getD 0)
      (D.raw a.party + v a.party + (coins s Γ w ds n).pre no a.party) + Pi.single .wideMask x + _
    rw [tC, ← add_zero ((State.share ((coins s Γ w ds n).state s) C.t a.party).getD 0), fill_add, add_zero]
    abel
  have well := ((kept G g hG).2 _ _ _ R.well).2.2.1 a κ I (fun _ => drawWideMask) pad R
  rw [ev, enter_eq, fixed_bind] at well
  refine le_trans (le_of_eq (congrArg _ (funext fun n => ?_))) ((calm_le stays hG B good ((fixed g (e.draw (plainHooks (fun _ => drawWideMask) pad))).map
    fun x => (s.add (e.run s x)).ends g s.runs.length (e.run s x) e.flow) (fun y hy => ?_) f).trans_eq (congrArg (· + _) (congrArg _ (funext fun n => ?_))))
  · have w1 := ent (coins s Γ w ds n) sane owes rfl
    have w2 := ent (realGap s Γ (crowds s w ds) n) (w' := (coins s Γ w ds n).world w) (sane_passed sane (world_rids ..)) (owes_passed owes (world_rids ..)) rfl
    rw [w1, he] at w2
    have two' := enter_lift (wide := fun _ => drawWideMask) (pad := pad) (s := (coins s Γ w ds n).state s) (dr := fun _ => []) false
      { e with out := D.raw a.party + v a.party + (coins s Γ w ds n).pre no a.party } _ (fun x => (two n x).trans (congrArg _ (one n x).symm))
      (fun x => by have := (bl n x).2; rw [← one n x, ← show e.flow = C.flow g (e.run s x).party (e.run s x).transcript from fl 0] at this; exact this) (st _)
    refine (congrArg (fun z => avg (fixed g (State.enter _ z _)) _) w2).trans ((congrArg (avg · _) two').trans ?_)
    rw [Up.mean_map, Up.mean_map]
    refine congrArg _ (funext fun x => ?_)
    have := ends_lift g (coins s Γ w ds n) id (s.add (e.run s x)) (add_get ..) (fl 0 ▸ (bl n x).1)
    have a1 : ((coins s Γ w ds n).state s).add ((coins s Γ w ds n).run (e.run s x)) = lift (coins s Γ w ds n) id (s.add (e.run s x)) := by
      simp only [State.add, lift, Gap.state, List.map_append, List.map_cons, List.map_nil]; rfl
    dsimp only
    rw [show Entry.run _ ((coins s Γ w ds n).state s) x = _ from one n x, a1, show ((coins s Γ w ds n).state s).runs.length = s.runs.length from List.length_map ..]
    exact congrArg (fun y : Response G × State G => F (f y.1, _, lift _ _ y.2, false)) this
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    refine ⟨well _ ((PMF.mem_support_bind_iff ..).2 ⟨x, hx, ?_⟩), calm_ends (a := e.run s x) (s₁ := s.add (e.run s x)) good mC rfl rfl u
      fun _ _ _ _ _ => ⟨fun y => absurd y (far 2 le_rfl), fun k hk y => absurd y (far k (by have := (mem_Icc.1 hk).1; omega))⟩⟩
    rw [fixed_settle g _ _ _ (add_get ..)]; exact (PMF.mem_support_pure_iff ..).2 rfl
  · have w1 := ent (coins s Γ w ds n) sane owes rfl
    rw [he] at w1
    refine Eq.symm ((congrArg (fun z => avg (fixed g (State.enter _ z _)) _) w1).trans ((congrArg (avg · _)
      (enter_lift (dr := id) true e _ (one n) (fun x => fl 0 ▸ (bl n x).1) (st _))).trans ?_))
    rw [Up.mean_map, Up.mean_map]; rfl
end MoulinHelped.Adaptive.Tags
