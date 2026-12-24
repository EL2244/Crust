import MoulinHelped.Adaptive.Proof.SplitKin
/-! # The release of an entry takes a family to a mixture of families -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift.Free
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open MoulinHelped.Adaptive.Tags
open scoped ENNReal
variable {G : Setup} {g : Oracles} {s s' : State G} {Γ : Ghost G} {w : World G} {ds : List (Due G)} {W : Noise G → Prop} {C : Crowd G}
  {a : OnlineRun G} {no : ℕ} {D : Due G} {j : Party G} {r : Broadcast G}

/-- A move that draws nothing for a test keeps the family. -/
theorem still (hG : G.Ok) (fine : Fine g ⟨s, Γ, w, ds, W⟩) (V : Well (virt w s) g s' ds) (calm : Calm s Γ w ds s' none)
    (log : Logged s' (crowds s w ds)) : Fine g ⟨s', Γ, w, ds, W⟩ ∧
      ∀ n, member s' Γ w ds n = ((member s Γ w ds n).1, above s Γ w ds n s', false) := by
  have v : virt w s' = virt w s := by unfold virt notes drew; rw [calm.1]
  obtain ⟨good', -, e⟩ := (stays G g s s' Γ w w ds hG fine.good (v ▸ V) rfl fun _ _ _ => id).1 calm
  have cs : crowds s' w ds = crowds s w ds := crowds_same calm.1 rfl
  have dr := drew_same calm.1
  refine ⟨⟨⟨good', ?_, ?_, ?_⟩, ?_⟩, fun n => ?_⟩
  · show Logged s' (crowds s' w ds)
    rwa [cs]
  · have := fine.weighed.keys
    simp only [Kin.cs, cs, dr] at this ⊢
    exact this
  · have := fine.weighed.mass
    simp only [dr] at this ⊢
    exact this
  · have := fine.told
    simp only [Told, Kin.cs, cs, dr] at this ⊢
    exact fun C hC T k hk h => (this C hC T k hk h).imp_right fun ⟨τ, hτ, x⟩ => ⟨τ, calm.sub hτ, x⟩
  · simp only [member, ideal, (e _).1, (e _).2]; rfl
theorem blind_two (blinds : Blinds') (hG : G.Ok) (good : Good s Γ g w ds) (un : ¬ Rooty s Γ w ds) (n : Noise G)
    (hC : (crowds s w ds)[a.own.1]? = some C) (re : s.Reached C a.party a.transcript) (own : ∃ u, a.own.2 = C.owns g a + Pi.single .wideMask u)
    (h0 : C.at a.transcript = 0 → ¬ Barred C.base w a.party) (dr : ∀ k ∈ Icc 3 5, Tests C → AtStep C a.transcript k → (drew s C.no k).isSome)
    (op : Shut s C Γ → AtStep C a.transcript 2 → a.party ∈ C.t.testers → nth n C.no 5 = 0)
    (last : Tests C → ∀ τ ∈ s.tags, τ.1 = a.party → C.Under τ.2.1 → C.at τ.2.1 < C.at a.transcript) :
    Blind g (coins s Γ w ds n) a (C.flow g a.party a.transcript) ∧
      Blind g (realGap s Γ (crowds s w ds) n) ((coins s Γ w ds n).run a) (C.flow g a.party a.transcript) := by
  obtain ⟨h1, h2, -⟩ := blinds G g s Γ w ds C a n hG good un hC re own h0 dr op last
  have no := crowd_no good hC
  have z {b} (e : (C.flow g a.party a.transcript).head g = .done (some b)) := post_batch (Γ := Γ) (no ▸ hC) (done_batch e) n
  exact ⟨⟨fun key share h => (h2 key share h).1.trans (by simp [shift]), fun f k h => (h1 f k h).1, fun b e => no ▸ congrFun (z e).1 _⟩,
    fun key share h => (h2 key share h).2.trans (by rw [(h2 key share h).1]; rfl), fun f k h => (h1 f k h).2.trans (h1 f k h).1.symm,
    fun b e => by show Gap.post _ a.own.1 _ = 0; exact no ▸ congrFun (z e).2 _⟩
/-- A party that has passed the commit point holds the same keys as its partners. -/
theorem unbarred (hG : G.Ok) (V : Well (virt w s) g s ds) (en : w.Entered D.base j) :
    ¬ Barred D.base.afterCommit w j := by
  rintro ⟨new, i, hi, par⟩
  have base : D.base.afterCommit = D.base := Transcript.after_plain (by
    rw [Transcript.after_t] at new
    rcases e : D.base.task with _ | ⟨S, key, K, _ | k, m, T⟩ | _ <;> rw [e] at new <;> first | rfl | exact absurd rfl new)
  obtain ⟨a, ha, hk⟩ := en
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  have hp := List.find?_some ha
  simp only [decide_eq_true_eq] at hp
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 hp.2.1
  obtain ⟨no', D', v, hD', hv, -, -, up, -, hB⟩ := enters_holds G _ ds a κ I hG V.sane V.owes (List.mem_of_find?_eq_some ha) hκ hI
  obtain ⟨y, hy, hr, -⟩ := owes_get V.owes hD'
  obtain rfl : (I, v) = y := Option.some.inj (hv.symm.trans hy)
  have rid : D'.base.sid = D.base.sid := hr.trans (hI.symm.trans hp.2.2)
  have task {d : Transcript G} (h : d.sid = some I) : I.1 = d.task := by obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  have e : a.transcript.task = D.base.task := (task hI).symm.trans (task (hp.2.2.symm.trans hI))
  rw [base] at new hi par
  have := hB (e ▸ new) i (e ▸ (mem_erase.1 hi).2) (hp.1 ▸ (mem_erase.1 hi).1)
  simp only [World.Parted, World.peerRun, rid, hp.1] at this
  exact par.elim this.1 this.2
omit [Bad] in
theorem entry_gap (Δ : Tags.Gap G) {y} (h : w.committed[no]? = some y) :
    entryOf D no j r (Δ.world w) = { entryOf D no j r w with out := (entryOf D no j r w).out + Δ.pre no j } := by
  let _ : Bad := ⟨fun _ => False⟩
  simp only [entryOf, world_of, world_get, h, Option.map_some, Option.elim, Pi.add_apply, add_assoc]
/-- The state stays well at a release. -/
theorem release_well (V : Well w g s ds) (hD : ds[no]? = some D) (fresh : ∀ b ∈ s.runs, b.party = j → b.own.1 ≠ no)
    (seat : j ∈ (D.base.afterCommit.task.parties ∪ D.base.afterCommit.task.receivers) \ G.corrupt) (en : w.Entered D.base j) {u : Vals}
    (hu : u ∈ (fixed g ((entryOf D no j r w).draw real)).support) :
    let e := entryOf D no j r w; let y := (s.add (e.run s u)).ends g s.runs.length (e.run s u) e.flow
    Well w g y.2 ds ∧ ∀ b ∈ y.2.runs, (∃ a ∈ s.runs, a.party = b.party ∧ a.own.1 = b.own.1) ∨ some (j, no) = some (b.party, b.own.1) := by
  intro e y
  obtain ⟨x, hx, -⟩ := owes_get V.owes hD
  have H : Queue.Waits w ds w.committed e.trim e.trim := ⟨no, j, e.transcript, D, x, x, hD, hx, hx, by simp only [e, entryOf, hx]; rfl,
    by simp only [e, entryOf, hx]; rfl, rfl, rfl, seat, en⟩
  have := Queue.release_well V H fresh r y (by
    rw [show e.trim.rehead r = e.trim from rfl, enter_trim, enter_eq, fixed_bind, PMF.mem_support_bind_iff]
    exact ⟨u, hu, by rw [fixed_settle g _ _ _ (add_get ..)]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩)
  exact ⟨this.1, fun b hb => (this.2 b hb).imp_right fun h => by rw [h.1, h.2]; rfl⟩
/-- Each member makes the move that the family makes. -/
theorem enter_member (blinds : Blinds') (hG : G.Ok) (good : Good s Γ g w ds) (un : ¬ Rooty s Γ w ds) (hD : ds[no]? = some D)
    (fresh : ∀ b ∈ s.runs, b.party = j → b.own.1 ≠ no)
    (seat : j ∈ (D.base.afterCommit.task.parties ∪ D.base.afterCommit.task.receivers) \ G.corrupt) (en : w.Entered D.base j) :
    let e := entryOf D no j r (virt w s); let y (u : Vals) := (s.add (e.run s u)).ends g s.runs.length (e.run s u) e.flow
    (∀ u, Calm s Γ w ds (y u).2 none) ∧ ∀ n, fixed g (State.enter real (entryOf D no j r (member s Γ w ds n).1) (member s Γ w ds n).2.1) =
      (fixed g (e.draw real)).map fun u => ((y u).1, above s Γ w ds n (y u).2) := by
  have owes : w.Owes ds := owes_passed good.well.owes (world_rids _ w).symm
  obtain ⟨⟨I, v⟩, hv, -⟩ := owes_get owes hD
  set C := crowdOf (virt w s) no D
  have hC : (crowds s w ds)[no]? = some C := by rw [crowds_get, hD]; rfl
  have mC := List.mem_of_getElem? hC
  have ok := good.ok mC
  let d : Transcript G := ⟨C.t, r :: C.base.past⟩
  have u : C.Under d := Queue.head_under r
  have at0 : C.at d = 0 := Queue.head_at r
  have he : entryOf D no j r w = ⟨j, d, no, w.of no, D.told, D.raw j + v j⟩ := by simp only [entryOf, hv]; rfl
  let e : Entry G := ⟨j, d, no, w.of no, D.told, D.raw j + v j + bump (taskAt w no) (notes s no) j⟩
  have ev : entryOf D no j r (virt w s) = e := (entry_gap _ hv).trans (by rw [he]; rfl)
  rw [ev]
  intro _ y
  have tw : taskAt w no = D.base.task := task_due owes hD
  have sC : j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt := seat
  have bare : ∀ τ ∈ s.tags, τ.1 = j → ¬ C.Under τ.2.1 := fun τ hτ e x => by
    obtain ⟨-, -, b, hb, nb, sb, -⟩ := tag_under good.well.tidy mC hτ x
    exact fresh b hb (sb.trans e) nb
  have quiet (y : Loc) : lump C.t (notes s no) j = 0 ∧ lump C.t (notes s no + mend s C Γ y) j = 0 := by
    by_cases m : j ∈ C.t.testers
    · have z (k) (hk : k ≠ 0) : drew s no k = .none := good.undrawn mC (n := 0) hk (mem_sdiff.2 ⟨m, (mem_sdiff.1 sC).2⟩) (Nat.zero_le _)
        fun τ hτ e x => absurd x (bare τ hτ e)
      have n0 : notes s no = 0 := by simp [notes, z]
      have m0 : mend s C Γ y = 0 := if_neg (by rw [show C.no = no from rfl, z 5 (by decide)]; nofun)
      rw [m0, n0, add_zero, lump_zero]; exact ⟨rfl, rfl⟩
    · exact ⟨lump_out (.inl m) _, lump_out (.inl m) _⟩
  have fb (ε) : fill C.t j 0 (bump (taskAt w no) ε j) = lump C.t ε j := by
    rw [tw, ← (lump_after D.base.task).2, ← Transcript.after_t]; exact fill_bump ok (mem_sdiff.1 sC).1 ε
  have held : (s.share C.t j).isSome := by
    rcases mem_union.1 (mem_sdiff.1 sC).1 with m | m
    · rw [show s.share C.t j = _ from (good.well.keys no D hD).1 _ (mem_sdiff.2 ⟨m, (mem_sdiff.1 sC).2⟩)]; rfl
    · have := disjoint_right.1 (disjoint_old_new ok) m
      unfold State.share; split <;> first | rfl | (rw [if_neg this]; rfl)
  have out : fill e.transcript.task e.party ((s.share e.transcript.task e.party).getD 0) e.out = C.E e.party := by
    have pv : (virt w s).committed[no]? = some (I, v + bump (taskAt w no) (notes s no)) := (world_get ..).trans (by rw [hv]; rfl)
    show fill C.t j ((s.share C.t j).getD 0) (D.raw j + v j + bump (taskAt w no) (notes s no) j) =
      fill C.t j (D.key j) (D.raw j + (virt w s).committed[no]?.elim 0 (·.2 j))
    rw [pv, add_assoc]
    exact Queue.fill_share (C := C) good.well hD rfl sC _
  have fl (x) := (good.well.tidy.enter (e := e) hC u at0 sC (world_of _ w no).symm rfl out fresh x).1
  have re : s.Reached C j d := ⟨u, sC, fun w => absurd w.2 (by omega), by omega, fun _ _ _ h => by omega, fun w => absurd w.1.2 (by omega)⟩
  have far (k) (hk : 2 ≤ k) : ¬ AtStep C d k := fun y => by have := y.2; have := (lag_bounds (C := C) k).1; omega
  have bl (n x) := blind_two (a := e.run s x) blinds hG good un n hC re ⟨x, by
      rw [Crowd.owns, if_neg (show ¬ C.Past (e.run s x) from fun p => p.elim (fun w => absurd w.2 (by show ¬ 3 ≤ C.at d; omega)) nofun)]
      exact congrArg (· + Pi.single .wideMask x) out⟩ (fun _ => unbarred hG good.well en)
    (fun k hk _ y => absurd y (far k (by have := (mem_Icc.1 hk).1; omega))) (fun _ y => absurd y (far 2 le_rfl)) fun _ τ hτ e x => absurd x (bare τ hτ e)
  have st (s' : State G) : UpTag.Still g s' e.runNo e.flow := fun f k m of x y hf h _ => by
    rw [fl 0] at hf
    obtain ⟨-, hm, at', -⟩ := step_tag hf h
    exact far m (mem_Icc.1 hm).1 ⟨u, at'⟩
  have own (o : OutputShares) (x) : (Entry.run { e with out := D.raw j + v j + o } s x).own.2 = (e.run s x).own.2 + fill C.t j 0 o := by
    show fill C.t _ _ _ + _ = fill C.t _ _ _ + _ + _
    rw [← add_zero ((s.share C.t j).getD 0), fill_add, fill_add, fb, (quiet 0).1, add_zero]
    exact add_right_comm ..
  have one (n x) : Entry.run { e with out := D.raw j + v j + (coins s Γ w ds n).pre no j } (lift (coins s Γ w ds n) id s) x =
      (coins s Γ w ds n).run (e.run s x) := by
    have sh : (lift (coins s Γ w ds n) id s).share = s.share := by rw [lift_id, shift_state]; rfl
    refine congrArg (fun o => (⟨j, d, (no, o), [], .none, .none⟩ : OnlineRun G)) ?_
    refine Eq.trans ?_ ((own _ x).trans (congrArg (_ + ·) ((fb _).trans (congrFun₂ (good.task mC) _ _).symm)))
    show fill _ _ ((State.share _ _ _).getD 0) _ + _ = _
    rw [sh]; rfl
  have two (n x) : Entry.run { e with out := D.raw j + v j + (coins s Γ w ds n).pre no j + (realGap s Γ (crowds s w ds) n).pre no j }
      (above s Γ w ds n s) x = (realGap s Γ (crowds s w ds) n).run ((coins s Γ w ds n).run (e.run s x)) := by
    have sh : ((coins s Γ w ds n).state s).share = s.share := by rw [shift_state]; rfl
    refine congrArg (fun o => (⟨j, d, (no, o), [], .none, .none⟩ : OnlineRun G)) ?_
    have h1 := congrArg (·.own.2) (one n x)
    have gap : fill C.t j 0 ((realGap s Γ (crowds s w ds) n).pre no j) + fill C.t j (keyOfGap (realGap s Γ (crowds s w ds) n) C.t j) 0 =
        (realGap s Γ (crowds s w ds) n).post no j := by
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
    show fill C.t j ((State.share (lift _ _ _) _ _).getD 0) (D.raw j + v j + (coins s Γ w ds n).pre no j +
      (realGap s Γ (crowds s w ds) n).pre no j) + _ = ((coins s Γ w ds n).run (e.run s x)).own.2 + (realGap s Γ (crowds s w ds) n).post no j
    rw [share_lift _ _ (mem_sdiff.1 sC).1 (sh ▸ held), ← h1, ← gap]
    show fill _ _ _ _ + _ + _ = fill C.t j ((State.share ((coins s Γ w ds n).state s) C.t j).getD 0)
      (D.raw j + v j + (coins s Γ w ds n).pre no j) + Pi.single .wideMask x + _
    rw [← add_zero ((State.share ((coins s Γ w ds n).state s) C.t j).getD 0), fill_add, add_zero]
    abel
  refine ⟨fun x => calm_ends (a := e.run s x) (s₁ := s.add (e.run s x)) good mC rfl rfl u
    fun _ _ _ _ _ => ⟨fun y => absurd y (far 2 le_rfl), fun k hk y => absurd y (far k (by have := (mem_Icc.1 hk).1; omega))⟩, fun n => ?_⟩
  have w1 := entry_gap (D := D) (j := j) (r := r) (coins s Γ w ds n) hv
  have w2 := entry_gap (D := D) (j := j) (r := r) (realGap s Γ (crowds s w ds) n) (w := (coins s Γ w ds n).world w) ((world_get ..).trans (by rw [hv]; rfl))
  rw [w1, he] at w2
  have two' := enter_lift (wide := fun _ => drawWideMask) (pad := State.padded) (s := (coins s Γ w ds n).state s) (dr := fun _ => []) false
    { e with out := D.raw j + v j + (coins s Γ w ds n).pre no j } _ (fun x => (two n x).trans (congrArg _ (one n x).symm))
    (fun x => by have := (bl n x).2; rw [← one n x, ← show e.flow = C.flow g (e.run s x).party (e.run s x).transcript from fl 0] at this; exact this) (st _)
  refine (congrArg (fun z => fixed g (State.enter _ z _)) w2).trans (two'.trans (congrArg (PMF.map · _) (funext fun x => ?_)))
  have := ends_lift g (coins s Γ w ds n) id (s.add (e.run s x)) (add_get ..) (fl 0 ▸ (bl n x).1)
  have a1 : ((coins s Γ w ds n).state s).add ((coins s Γ w ds n).run (e.run s x)) = lift (coins s Γ w ds n) id (s.add (e.run s x)) := by
    simp only [State.add, lift, Gap.state, List.map_append, List.map_cons, List.map_nil]; rfl
  dsimp only
  rw [show Entry.run _ ((coins s Γ w ds n).state s) x = _ from one n x, a1, show ((coins s Γ w ds n).state s).runs.length = s.runs.length from List.length_map ..]
  exact congrArg (fun y : Response G × State G => (y.1, lift _ _ y.2)) this
end Free
open Classical Finset Function Shared.Games Moulin.Proof Common Tags Free
open Moulin.Proof.Up (fixed_bind)
open scoped ENNReal
theorem frees_of (blinds : Blinds') (visible : Visible) (logs : Logs) (grown : Grown) : Frees := by
  rintro G β g ⟨s, Γ, w, ds, W⟩ no D j r f F F' hG fine hD fresh seat en L go
  by_cases bad : Marred s Γ w ds
  · refine le_trans (le_of_eq ((Up.mean_congr _ fun n _ => ?_).trans (Up.mean_const _ 0))) zero_le
    split_ifs
    swap
    · rfl
    refine (Up.mean_congr _ fun y hy => L.dead _ _ ?_).trans (Up.mean_const _ 0)
    obtain ⟨-, h2, h3⟩ := (grown G g).2 (Kin.at ⟨s, Γ, w, ds, W⟩ n).2.1
    exact (h3 _ (h2 _ y hy)).1 ((visible G g ⟨s, Γ, w, ds, W⟩ n hG).1 fine bad)
  have good : Good s Γ g w ds := fine.good
  obtain ⟨calm, law⟩ := enter_member (r := r) blinds hG good (fun c => bad (.inl c)) hD fresh seat en
  set e := entryOf D no j r (virt w s)
  let y (u : Vals) := (s.add (e.run s u)).ends g s.runs.length (e.run s u) e.flow
  have each (u) (hu : u ∈ (fixed g (e.draw real)).support) : Fine g ⟨(y u).2, Γ, w, ds, W⟩ ∧ Follows (some (j, no)) ⟨s, Γ, w, ds, W⟩ ⟨(y u).2, Γ, w, ds, W⟩ ∧
      ∀ n, member (y u).2 Γ w ds n = ((member s Γ w ds n).1, above s Γ w ds n (y u).2, false) := by
    obtain ⟨V, came⟩ := release_well good.well hD fresh seat en hu
    have log := (logs G g (virt w s) s ds hG good.well fine.logged).2.1 no D j r (fun _ => drawWideMask) State.padded hD fresh seat (y u) (by
      rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff]
      exact ⟨u, hu, by rw [fixed_settle g _ _ _ (add_get ..)]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩)
    obtain ⟨h1, h2⟩ := still hG fine V (calm u) log
    exact ⟨h1, ⟨rfl, rfl, rfl, came⟩, h2⟩
  have mix (F : β × Z3 G → ℝ≥0∞) : Kin.mean ⟨s, Γ, w, ds, W⟩ (go F) =
      avg (fixed g (e.draw real)) fun u => Kin.mean ⟨(y u).2, Γ, w, ds, W⟩ fun z => F (f (y u).1, z) := by
    simp only [Kin.mean, Kin.at]
    rw [Up.mean_comm (fixed g (e.draw real))]
    refine Up.mean_congr _ fun n _ => ?_
    split_ifs
    · simp only [go, law n, Up.mean_map]
      exact Up.mean_congr _ fun u hu => by rw [(each u hu).2.2 n]
    · exact (Up.mean_const ..).symm
  exact (mix F).trans_le ((Up.mean_mono _ fun u hu => L.fam _ _ (each u hu).1 (each u hu).2.1).trans_eq (mix F').symm)
end MoulinHelped.Adaptive.Rift
