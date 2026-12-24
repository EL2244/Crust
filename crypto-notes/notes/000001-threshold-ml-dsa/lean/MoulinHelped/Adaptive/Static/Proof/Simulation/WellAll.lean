-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.WellAll`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.WellBase
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Up Moulin.Proof.Up
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind)
variable {G : Setup} {g : Oracles} {w w' : World G} {s s' : State G} {ds : List (Due G)} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}

theorem Well.goes (W : Well w g s ds) (sane : w'.Sane Task.plan) (h : w.Goes s.takes w') : Well w' g s ds where
  sane := sane
  owes := by unfold World.Owes; rw [h.passed]; exact W.owes.imp fun _ _ x => ⟨x.1, h.pays _ x.2⟩
  tidy := crowds_congr h.passed ds ▸ W.tidy
  holds b hb := (h.runs b hb).elim id fun ⟨x, hx, e, e'⟩ => e ▸ e' ▸ W.holds x hx
  keys := W.keys
  entered b hb D hD := h.entered _ _ (W.entered b hb D hD)
  fit := crowds_congr h.passed ds ▸ W.fit
  fits := crowds_congr h.passed ds ▸ W.fits
  shorts := crowds_congr h.passed ds ▸ W.shorts
theorem Well.late (W : Well w g s ds) (T : s'.Tidy g (w.crowds ds)) (S : s'.Shorts g (w.crowds ds)) (sub : s.stored ⊆ s'.stored)
    (h : ∀ b ∈ s'.runs, ∀ D ∈ ds[b.own.1]?, w.Entered D.base b.party) : Well w g s' ds where
  sane := W.sane
  owes := W.owes
  tidy := T
  holds b hb := let ⟨_, e⟩ := Option.isSome_iff_exists.1 (W.holds b hb); by rw [share_stays T sub e]; rfl
  keys no D hD := ⟨fun j hj => share_stays T sub ((W.keys no D hD).1 j hj), (W.keys no D hD).2⟩
  entered := h
  fit := W.fit
  fits := W.fits
  shorts := S
theorem Well.among (W : Well w g s ds) (h : Among s s') : ∀ b ∈ s'.runs, ∀ D ∈ ds[b.own.1]?, w.Entered D.base b.party :=
  fun b hb D hD => let ⟨x, hx, e, e'⟩ := h b hb; e ▸ W.entered x hx D (e' ▸ hD)
theorem Well.stays (W : Well w g s ds) (h : Stays g (w.crowds ds) s s') (sub : s.stored ⊆ s'.stored) : Well w g s' ds :=
  W.late h.1 h.2.1 sub (W.among h.2.2)
theorem Well.lt (W : Well w g s ds) {b : OnlineRun G} (hb : b ∈ s.runs) : b.own.1 < ds.length := by
  obtain ⟨C, hC, -⟩ := W.tidy.runs b hb
  exact crowds_length w ds ▸ (List.getElem?_eq_some_iff.1 hC).1
theorem Well.fresh (enters : Enters) (hG : G.Ok) (W : Well w g s ds) {ds' : List (Due G)} (W' : Well w' g s (ds ++ ds'))
    (run : a ∈ w'.runs ∧ a.result = some κ ∧ a.transcript.sid = some I) (h : ¬ w.Entered a.transcript a.party) :
    ∀ b ∈ s.runs, b.party = a.party → b.own.1 ≠ (w'.entryAt I a κ).runNo := fun b hb e e' => by
  obtain ⟨no, D, v, hD, -, en, -, up, -⟩ := enters G w' _ a κ I hG W'.sane W'.owes run.1 run.2.1 run.2.2
  rw [en] at e'
  have long := (owes_get W'.owes hD).long.1
  rw [← show b.own.1 = no from e', List.getElem?_append_left (W.lt hb)] at hD
  have := W.entered b hb D hD
  unfold World.Entered at this h
  rw [mate_of_rid w (d' := a.transcript) (by rw [← up, Transcript.rid_upto _ long]), e] at this
  exact h this
theorem Up.make_of {t : Task G} (h : t matches .keygen _) : ∃ ρ, t = .keygen ρ := by cases t <;> simp_all
theorem Up.curve_move (f : ℕ) (c : ℕ → Vals) (z : ℕ → Twin) (δ : Vals) (e : ℕ) :
    curve f (fun k => c k + z k • δ) e = curve f c e + curve f z e • δ := by
  simp only [curve, smul_add, sum_add_distrib, sum_smul, smul_eq_mul, mul_smul]
theorem Well.first (firsts : Firsts) (hG : G.Ok) (W : Well w g s ds) (P : w.Passing s.takes w' a κ I)
    (none : ¬ (w.committed.lookup I).isSome) (sound : w'.Sound Task.plan a.transcript) (aim : OutputShares) (π : Table G) (u : Party G → Vals) :
    Well (w'.with I (w'.added a κ aim π + fun j => Pi.single .wideMask (u j))) g s (ds ++ [w'.due a κ s]) := by
  have sane := P.sane; rw [if_neg none] at sane
  have owes : w'.Owes ds := by
    unfold World.Owes; rw [P.grows.passed]; exact W.owes.imp fun _ _ x => ⟨x.1, P.grows.pays _ x.2⟩
  obtain ⟨ow, -, -, -, -, new, fit⟩ := firsts G w' ds a κ I s hG sane owes P.run.1 P.run.2.1 P.run.2.2
  generalize hv : (w'.added a κ aim π + fun j => Pi.single .wideMask (u j)) = v
  generalize hD : w'.due a κ s = D at ow fit new
  have t : D.base.task = a.transcript.task := by rw [← hD]; rfl
  have key : D.key = fun j => (s.share a.transcript.task j).getD 0 := by rw [← hD]; rfl
  have last : (ds ++ [D])[ds.length]? = some D := List.getElem?_concat_length
  have pays := owes_get (ow v) last
  have e : (w'.with I v).committed[ds.length]? = some (I, v) := by rw [owes.length_eq]; exact List.getElem?_concat_length
  have cr := crowds_with owes.length_eq I v D
  rw [crowds_congr P.grows.passed] at cr
  have holds : ∀ b ∈ w'.runs, (s.share b.transcript.task b.party).isSome := fun b hb =>
    (P.grows.runs b hb).elim id fun ⟨x, hx, e, e'⟩ => e ▸ e' ▸ W.holds x hx
  have share : ∀ j ∈ D.base.afterCommit.task.parties \ G.corrupt, s.share D.base.afterCommit.task j = some (D.key j) := fun j hj => by
    rw [Transcript.after_t, Task.after_old] at hj
    rw [Transcript.after_t, s.share_after (mem_union_left _ (mem_sdiff.1 hj).1)]
    obtain ⟨b, hb, -, -, up, -⟩ := pays.seats j
      (mem_sdiff.2 ⟨mem_union_left _ (Task.holders_subset _ (mem_sdiff.1 hj).1), (mem_sdiff.1 hj).2⟩)
    have e : b.party = j := by have := List.find?_some hb; simp only [decide_eq_true_eq] at this; exact this.1
    have := holds b (List.mem_of_find?_eq_some hb)
    rw [e, show b.transcript.task = a.transcript.task from (congrArg Transcript.task up).trans t] at this
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this
    rw [t, key]; simp only [hx, Option.getD_some]
  have curved (hn : a.transcript.task.receivers = ∅) : let C := crowdOf (w'.with I v) ds.length D
      ∃ c : ℕ → OutputShares, ∀ j ∈ C.t.parties \ G.corrupt, ∀ x, x ≠ .pad → x ≠ .wideMask → (C.t matches .batch .. → x ≠ .key) →
        C.E j x = curve C.t.f (c · x) (G.point j) := by
    obtain ⟨c, hc⟩ := fit sound hn
    obtain ⟨z, hz⟩ := zAt_deg hG a.transcript.task.committee
    refine ⟨fun k x => c k x + z k • (aim x - w'.secrets a κ x), fun j hj x h1 h2 h3 => ?_⟩
    have t' : D.base.afterCommit.task = a.transcript.task.afterCommit := by rw [Transcript.after_t, t]
    show fill D.base.afterCommit.task j _ (D.raw j + (w'.with I v).committed[ds.length]?.elim 0 (·.2 j)) x = curve D.base.afterCommit.task.f _ _
    change j ∈ D.base.afterCommit.task.parties \ G.corrupt at hj
    change (D.base.afterCommit.task matches .batch .. → _) at h3
    rw [t'] at hj h3 ⊢
    rw [Task.after_old] at hj
    rw [Task.after_f, curve_move, ← hc j hj x h1, show curve a.transcript.task.f z (G.point j) = vanishing a.transcript.task.committee j from (hz _).symm, e, ← hv]
    have fl (k : Vals) (out : OutputShares) : fill a.transcript.task.afterCommit j k out x = out x := by
      rcases ht : a.transcript.task.afterCommit with _ | _ | _ <;> rw [ht] at h3
      · rfl
      · exact update_of_ne (h3 rfl) ..
      · have := Task.after_hand.1 ht
        have ok := pays.ok; rw [t, this] at ok; rw [this] at hn
        exact absurd hn ok.2.2.2.2.2.ne_empty
    have am : shiftTo a.transcript.task (w'.secrets a κ) aim j x = vanishing a.transcript.task.committee j • (aim x - w'.secrets a κ x) := by
      have ok := pays.ok; rw [t] at ok
      rcases ht : a.transcript.task with _ | _ | _ <;> rw [ht] at ok hn
      exacts [rfl, rfl, absurd hn ok.2.2.2.2.2.ne_empty]
    simp only [fl, World.added, am, Option.elim, Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero]
  refine ⟨sane v, ow v, cr ▸ W.tidy.append ?_ ⟨(crowds_length w ds).symm, pays_after hG pays⟩, holds,
    fun no D' hD' => ?_, fun b hb D' hD' => ?_, fun C hC mk => ?_, fun C hC mk => ?_, cr ▸ W.shorts.append W.tidy⟩
  · rw [crowds_rids]; exact new
  · rcases Nat.lt_or_ge no ds.length with lt | ge
    · rw [List.getElem?_append_left lt] at hD'; exact W.keys no D' hD'
    · rw [List.getElem?_append_right ge, List.getElem?_singleton] at hD'
      split_ifs at hD' with z; cases hD'
      refine ⟨share, fun S k ht => ?_⟩
      obtain ⟨j, hj⟩ := honest_nonempty hG (pays_after hG pays).1
      have := W.tidy.lt_of_stored (share_mem ht (mem_sdiff.1 hj).1 (share j hj))
      rw [crowds_length] at this; exact this.trans_le ge
  · rw [Option.mem_def, List.getElem?_append_left (W.lt hb)] at hD'
    exact P.grows.entered _ _ (W.entered b hb D' hD')
  · rw [cr] at hC
    rcases List.mem_append.1 hC with hC | hC
    · exact W.fit C hC mk
    obtain rfl := List.mem_singleton.1 hC
    obtain ⟨ρ, hρ⟩ : ∃ ρ, a.transcript.task = .keygen ρ := (make_of mk).imp fun ρ e => by
      change D.base.afterCommit.task = _ at e
      rwa [Transcript.after_t, Task.after_make, t] at e
    obtain ⟨c, hc⟩ := curved (by rw [hρ]; rfl)
    exact ⟨c, fun j hj x h1 h2 => hc j hj x h1 h2 fun h => by obtain ⟨_, e⟩ := make_of mk; simp [e] at h⟩
  · rw [cr] at hC
    rcases List.mem_append.1 hC with hC | hC
    · exact W.fits C hC mk
    obtain rfl := List.mem_singleton.1 hC
    obtain ⟨c, hc⟩ := curved (by
      change D.base.afterCommit.task matches .batch .. at mk
      rw [← t, ← Task.after_new, ← Transcript.after_t]
      rcases e : D.base.afterCommit.task with _ | _ | _ <;> simp_all [Task.receivers])
    exact ⟨c, fun j hj x h1 h2 h3 => hc j hj x h1 h2 fun _ => h3⟩
theorem Ready.enter (enters : Enters) (hG : G.Ok) (R : Ready w g s ds a κ I) (wide : Bool → X Vals) (pad : Pad G) :
    ∀ r ∈ (fixed g (State.enter (plainHooks wide pad) (w.entryAt I a κ) s)).support, Well w g r.2 ds := by
  intro r hr
  have W := R.well
  have sub := recs_enter g wide _ s r hr
  have fresh := R.fresh
  obtain ⟨no, D, v, hD, hp, en, len, up, seat, -⟩ := enters G w _ a κ I hG W.sane W.owes R.run.1 R.run.2.1 R.run.2.2
  obtain ⟨len', up'⟩ := Transcript.after_step len up fun h => by have := (owes_get W.owes hD).packed h; omega
  have t : D.base.afterCommit.task = a.transcript.afterCommit.task := by rw [← up']; rfl
  replace seat : a.party ∈ (a.transcript.afterCommit.task.parties ∪ a.transcript.afterCommit.task.receivers) \ G.corrupt := by
    rwa [Transcript.after_t, Task.after_old, Task.after_new]
  rw [en] at hr fresh
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g wide _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  subst hr
  have hC : (w.crowds ds)[no]? = some (crowdOf w no D) := by rw [crowds_get, hD]; rfl
  have n : ¬ (crowdOf w no D).Short a.transcript.afterCommit := fun h => by
    have : 3 ≤ a.transcript.afterCommit.past.length - (D.base.afterCommit.past.length + 1) := h.1.2; omega
  have T := (W.tidy.enter (C := crowdOf w no D) (e := ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v a.party⟩)
    (by rw [crowds_get, hD]; rfl) ⟨len'.ge, up'⟩ (by show a.transcript.afterCommit.past.length - (D.base.afterCommit.past.length + 1) = 0; omega)
    (by show _ ∈ (D.base.afterCommit.task.parties ∪ D.base.afterCommit.task.receivers) \ G.corrupt; rwa [t]) rfl rfl (by
      show fill a.transcript.afterCommit.task _ _ _ = fill D.base.afterCommit.task _ _ (_ + w.committed[no]?.elim 0 (·.2 a.party))
      rw [hp, ← t]
      by_cases old : a.party ∈ D.base.afterCommit.task.parties
      · rw [(W.keys no D hD).1 _ (mem_sdiff.2 ⟨old, (mem_sdiff.1 seat).2⟩)]; rfl
      · exact fill_new old ((mem_union.1 (t ▸ (mem_sdiff.1 seat).1)).resolve_left old) ..) fresh u).2
  refine W.late T ((W.shorts.add (s' := s.add _) hC n rfl rfl).ends (add_get ..) hC n _) sub fun b hb D' hD' => ?_
  obtain ⟨x, hx, e, e'⟩ := among_ends (add_get ..) _ b hb
  rcases List.mem_append.1 hx with hx | hx
  · exact e ▸ W.entered x hx D' (e' ▸ hD')
  · obtain rfl := List.mem_singleton.1 hx
    obtain rfl : D = D' := Option.some.inj (hD.symm.trans ((show no = b.own.1 from e') ▸ hD'))
    obtain ⟨c, hc⟩ := List.getElem?_of_mem R.run.1
    have := ((W.sane.runs c a hc).mate (List.ne_nil_of_length_pos (by omega))).1
    rw [← e]
    exact ⟨a, by rw [mate_of_rid w (d' := a.transcript) (by rw [← up, Transcript.rid_upto _ (owes_get W.owes hD).long.1])]; exact this,
      by rw [R.run.2.1]; rfl⟩

theorem kept_of (keeps : Keeps) (planned : Planned) (firsts : Firsts) (enters : Enters) : Kept' := fun G g hG => by
  refine ⟨⟨(keeps G _ hG (planned G hG)).1, .nil, ⟨⟨.nil, nofun⟩, nofun, .nil, nofun, nofun, nofun, le_rfl, Nat.zero_le _⟩,
    nofun, nofun, nofun, nofun, nofun, nofun, nofun, .nil, nofun⟩, fun w s ds W => ⟨fun w' => W.goes, fun w' a κ I P => ?_,
      fun a κ I wide pad R => R.enter enters hG wide pad, fun x wide pad fits r hr => ?_⟩⟩
  · split_ifs with h
    · have W' := W.goes (by have := P.sane; rwa [if_pos h] at this) P.grows
      exact ⟨W', P.run, W.fresh (ds' := []) enters hG (by rwa [List.append_nil]) P.run P.fresh.1⟩
    · intro sound aim π u
      have W' := W.first firsts hG P h sound aim π u
      exact ⟨W', P.run, W.fresh enters hG W' P.run P.fresh.1⟩
  · exact W.stays (answer_tidy W.tidy W.shorts hG wide fits x r hr) (recs_answer g wide fits x s r hr)
end MoulinHelped.Adaptive
