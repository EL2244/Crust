import MoulinHelped.Live.Proof.EntriesKept
import MoulinHelped.Live.Proof.GoodAttempt
/-! # A short session in the middle game -/
open MoulinMajority MoulinHelped.Fast.Witness MoulinHelped.MacField MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Correct MoulinHelped.FirstBatch
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {b : FastPhase G} {a₀ : PrepRun G} {E : Party G → OutputShares}

theorem out_pad (hG : G.Ok) (hw : w.Sane Task.plan) {c : ℕ} {κ S key K} (hc : w.runs[c]? = some a₀) (hκ : a₀.result = some κ)
    (ht : a₀.transcript.task = .batch S key K) (j o) : κ.out j o .pad = 0 := by
  by_cases h0 : a₀.transcript.task.slots = 0
  · obtain ⟨y, hy, rfl, -⟩ := plain_form hG hw hc hκ ht h0
    have hy' := hy
    rw [Option.mem_def, Plan.trace] at hy'
    split_ifs at hy'
    have : y.1.shared .pad = 0 := by
      refine walk_gives (P := fun out : Outputs Affine => out.shared .pad = 0) _ _ _ _ y hy' ?_
      obtain ⟨K, k, u, T⟩ := K
      simp only [ht, Task.plan]
      unfold batchProgram
      refine gives_bind _ ?_
      rintro ⟨⟨shown, nx, u⟩, coin⟩
      exact .done rfl
    funext k; simp [Plan.ended, Plan.eval, this]
  · obtain ⟨-, -, -, rfl⟩ := (done_iff hG (hw.runs c a₀ hc).task.1 h0).1 (((hw.runs c a₀ hc).kept κ).1 hκ)
    funext k; simp [ended, outs, eval]
/-- The pads that a first commit adds to a batch cancel over its honest holders. -/
def PadsCancel (w : World G) : Prop := ∀ y ∈ w.committed, IsBatch y.1.1 → ∑ j ∈ y.1.1.holders \ G.corrupt, y.2 j .pad = 0
theorem pads_steady (hG : G.Ok) : Steady (midMode (G := G) g) fun z => z.2.2 = false → (∃ ds, Well z.1 g z.2.1 ds) ∧ PadsCancel z.1 := by
  rintro x ⟨w, s, l⟩ h r hr ur
  obtain rfl : l = false := by
    cases l
    · rfl
    · exact absurd (mid_lost_stays x (w, s, true) rfl r hr) (by simp [ur])
  obtain ⟨⟨ds, W⟩, F⟩ := h rfl
  rcases step_dues hG W hr ur with ⟨e, W'⟩ | ⟨w', a, κ, I, aim, ha, π, u, pw, ⟨hI, mem, hκ⟩, e, W'⟩
  · exact ⟨⟨ds, W'⟩, fun y hy => F y (e ▸ hy)⟩
  refine ⟨⟨_, W'⟩, fun y hy hb => ?_⟩
  rw [e, World.with, List.mem_append, List.mem_singleton] at hy
  obtain hy | rfl := hy
  · exact F y (pw ▸ hy) hb
  have et : I.1 = a.transcript.task := rid_task hI
  obtain ⟨S, key, K, ht⟩ := et ▸ hb
  obtain ⟨c, hc⟩ := List.getElem?_of_mem mem
  have sane := e ▸ W'.sane
  obtain ⟨h, hh⟩ := Finset.min_of_nonempty (honest_holder hG (sane.runs c a hc).task.1)
  obtain ⟨m, z, δ, y, rfl⟩ := ideal_support ht hh ha
  have zero := out_pad hG sane hc hκ ht
  have sec : w'.secrets a κ .pad = 0 := by
    have e0 (j : Party G) : ((w'.peerRun a.transcript j).elim 0 fun b => κ.out j (w'.own b)) .pad = 0 := by cases w'.peerRun a.transcript j; exacts [rfl, zero ..]
    simp [World.secrets, secretOf, MoulinMajority.through, Finset.sum_apply, e0]
  rw [et, ← Find.pads_cancel_of (o := fun j => ⟨fun i => (π j i, π i j), 0, 0⟩) (s := a.transcript.task.holders \ G.corrupt) (fun _ _ _ _ _ => rfl) .online]
  refine sum_congr rfl fun j _ => ?_
  have aim0 : Function.update (aimL w' a κ h m z δ) .macKeys y .pad = 0 := (Function.update_of_ne (show Output.pad ≠ .macKeys from nofun) ..).trans rfl
  have sh : shiftTo a.transcript.task (w'.secrets a κ) (Function.update (aimL w' a κ h m z δ) .macKeys y) j .pad = 0 := by
    rw [ht, shiftTo, aim0, sec, sub_zero, smul_zero] <;> nofun
  simp only [World.added, wideOf, Pi.add_apply, sh, Pi.single_eq_same, zero_add, Pi.single_eq_of_ne (show Output.pad ≠ .wideMask from nofun), add_zero,
    World.pads_old (w := w') (d := a.transcript) (j := j) (by rw [ht]; exact notMem_empty _)]
theorem mid_pads (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) (un : z.2.2 = false) : PadsCancel z.1 :=
  ((pads_steady hG).free h (fun _ => ⟨⟨[], (kept_holds G g hG).1⟩, nofun⟩) un).2
theorem crowd_pads (hG : G.Ok) (W : Well w g s ds) (pc : PadsCancel w) {A C} {v : Phase G} (H : v.Ready (w, s) A a₀) (hC : (w.crowds ds)[v.no]? = some C)
    (hon : Disjoint v.d.task.parties G.corrupt) : ∑ j ∈ v.d.task.parties, C.E j .pad = 0 := by
  obtain ⟨D, κ, hD, hκ, -, -, len, up⟩ := held_due hG W H
  obtain rfl : Up.crowdOf w v.no D = C := Option.some.inj ((by rw [Up.crowds_get, hD]; rfl : _ = some _).symm.trans hC)
  have dt : D.base.afterCommit.task = v.d.task := by rw [Transcript.after_t, ← up, H.task.1]; rfl
  obtain ⟨aft, S', K', hv⟩ := H.task
  obtain ⟨c, hc⟩ := List.getElem?_of_mem H.passed.1
  obtain ⟨S, key, K, ht⟩ : ∃ S key K, a₀.transcript.task = .batch S key K := by
    rw [aft] at hv
    rcases e : a₀.transcript.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · rw [e] at hv; cases hv
    · exact ⟨_, _, _, rfl⟩
    · rw [e] at hv; cases hv
  have old : v.d.task.parties = a₀.transcript.task.holders := by rw [aft, Task.after_old]
  have P := Up.owes_get W.owes hD
  have bt : D.base.task = a₀.transcript.task := by rw [← up]; rfl
  have od {j} (hj : j ∈ v.d.task.parties) : j ∈ a₀.transcript.task.parties \ G.corrupt := mem_sdiff.2 ⟨Task.holders_subset _ (old ▸ hj), disjoint_left.1 hon hj⟩
  have zero := out_pad hG W.sane hc hκ ht
  have added : ∑ j ∈ v.d.task.parties, (w.committed[v.no]?.elim 0 (·.2 j) : OutputShares) .pad = 0 := by
    obtain ⟨y, hy, r⟩ := (pins_of W hD).rid
    have := pc y (List.mem_of_getElem? hy) (by rw [rid_task r, bt]; exact ⟨_, _, _, ht⟩)
    rw [rid_task r, bt, ← old, sdiff_eq_self_of_disjoint hon] at this
    simpa only [hy, Option.elim] using this
  refine Eq.trans (sum_congr rfl fun j hj => ?_) (sum_add_distrib.trans ((congrArg₂ (· + ·) (Find.pads_cancel_of (o := w.holds a₀.transcript)
    (s := v.d.task.parties) (fun i hi j hj _ => keys_swap hG W hc hκ ht (od hi) (od hj)) .online) added).trans (add_zero 0)))
  have hj' : j ∈ (a₀.transcript.task.parties ∪ a₀.transcript.task.receivers) \ G.corrupt := sdiff_subset_sdiff subset_union_left (Subset.refl _) (od hj)
  obtain ⟨e, he, -, l', u, κ', -, raw, f⟩ := P.seats j (bt ▸ hj')
  obtain ⟨e', he', -, -, -, f'⟩ := passed G _ w hG (planned G hG) W.sane a₀ (List.mem_of_getElem? hc) κ hκ j hj'
  have m : w.peerRun D.base j = w.peerRun a₀.transcript j := Up.mate_of_rid w (by rw [← up, Transcript.rid_upto _ P.long.1]) j
  obtain rfl : e = e' := Option.some.inj ((m ▸ he : w.peerRun a₀.transcript j = some e).symm.trans he')
  obtain ⟨cb, h⟩ := List.getElem?_of_mem (mate_spec he').1
  obtain ⟨-, k, fl⟩ := log_flight W.sane.toTidy h (n := D.base.past.length) (List.getElem?_eq_getElem (by simp; omega))
  have e1 := f {} 0 k _ (u ▸ fl)
  have e2 := f' {} 0 k _ (by rw [len, Nat.add_sub_cancel]; exact fl)
  have kp := mem_union_left a₀.transcript.task.receivers (old ▸ hj)
  rw [if_pos (bt ▸ kp)] at e1; rw [if_pos kp] at e2
  cases e1.symm.trans e2
  show fill D.base.afterCommit.task j _ (D.raw j + w.committed[v.no]?.elim 0 (·.2 j)) _ = _
  rw [dt, hv, ← raw]
  simp only [fill, Function.update_of_ne (show Output.pad ≠ .key from nofun), Pi.add_apply, zero, Pi.single_eq_same, zero_add, World.holds,
    Option.mem_def.1 he', Option.elim, Task.padSet, bt, show a₀.transcript.task.receivers = ∅ by rw [ht]; rfl, notMem_empty, if_false, ← old, hv]
theorem ran_tied (hG : G.Ok) (W : Well w g s ds) (B : Briefed g s (w.crowds ds)) {A} (H : Ran b (w, s) A a₀ E) :
    ∃ D, Correct.Tied w ds b.phase E D ∧ ∀ j ∈ b.d.task.parties, E j .part = (Up.crowdOf w b.no D).term g j := by
  obtain ⟨D, hD, ct, told, hC, ok, -⟩ := ready_due hG W H.toReady
  obtain ⟨-, S, K, ht⟩ := H.task
  obtain ⟨j₀, hj₀⟩ := (keepers_card hG ok ht).2.2.2
  have F (j) (hj : j ∈ b.d.task.signers) := brief_facts W.tidy W.shorts B hC ht (H.sent j hj)
  have own (j) (hj : j ∈ b.d.task.parties) : ∀ x ≠ .wideMask, E j x = Function.update ((Up.crowdOf w b.no D).E j) .part ((Up.crowdOf w b.no D).term g j) x := by
    by_cases k : j ∈ b.d.task.signers
    · exact (F j k).2.2.2.1
    · obtain ⟨c, hc, rfl, e, p⟩ := H.deposited j (mem_sdiff.2 ⟨hj, k⟩)
      obtain ⟨u, hu⟩ := (fine_of W.tidy hc (by rw [e]; exact hC)).own
      intro x hx
      rw [show E c.party = c.own.2 by rw [e], hu, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero, Crowd.owns, if_pos (.inr p)]; rfl
  have F₀ := F j₀ (mem_sdiff.1 hj₀).1
  exact ⟨D, ⟨hD, ct, told, F₀.1, F₀.2.1, F₀.2.2.1, fun j hj x h1 h2 => (own j (mem_sdiff.1 hj).1 x h1).trans (Function.update_of_ne h2 ..)⟩,
    fun j hj => (own j hj .part nofun).trans (Function.update_self ..)⟩
/-- The first reply holds the true commitments and the second the true values of the test, and an attempt that the true values
accept gives the true response. -/
theorem ran_facts (hG : G.Ok) (W : Well w g s ds) (B : Briefed g s (w.crowds ds)) (pc : PadsCancel w)
    (one : ∀ j key y y', (j, key, y) ∈ s.stored → (j, key, y') ∈ s.stored → y = y') (whole : ¬ s.BrokenAt g) (H : Ran b (w, s) (g (.a b.key.rho)) a₀ E) :
    Facts g w s ds b.phase a₀ E := by
  obtain ⟨D, T, part⟩ := ran_tied hG W B H
  obtain ⟨k, ck, wh, c0, hc⟩ := T.key hG W H.toReady one whole
  have pad : ∑ j ∈ b.d.task.parties, E j .pad = 0 := (sum_congr rfl fun j hj => T.own j (mem_sdiff.2 ⟨hj, disjoint_left.1 H.honest hj⟩) .pad nofun nofun).trans
    (crowd_pads hG W pc H.toReady (by rw [Up.crowds_get, T.due]; rfl) H.honest)
  refine ⟨D, T, ?_⟩
  have tt := fun x h1 h2 => T.tot (x := x) h1 h2
  change ∀ x, x ≠ .wideMask → x ≠ .part → secretOf b.d.task.parties b.d.task.f E x = (Up.crowdOf w b.no D).tot x at tt
  change picksAt g b.phase = (Up.crowdOf w b.no D).pick g b.d b.key ∧ _ ∧ (b.τ ∈ (Up.crowdOf w b.no D).taken g b.d b.key → _)
  obtain ⟨aft, S, K, ht⟩ := H.task
  change b.d.task = .batch S b.key K at ht
  have k0 : b.d.task.slots = 0 := (congrArg Task.slots aft).trans (Task.after_k _)
  have hC : (w.crowds ds)[b.no]? = some (Up.crowdOf w b.no D) := by rw [Up.crowds_get, show ds[b.no]? = some D from T.due]; rfl
  have dig := T.digits W H.toReady b.r₁.sum rfl
  have own := T.own; have un := T.under; have at3 := T.three; have tries := T.tries
  change ∀ j ∈ b.d.task.parties \ G.corrupt, ∀ x, x ≠ .wideMask → x ≠ .part → E j x = (Up.crowdOf w b.no D).E j x at own
  have ts : b.phase.attempts = (Up.crowdOf w b.no D).ts b.d := ts_eq un at3
  have msg : b.phase.msg = (Up.crowdOf w b.no D).msg b.d := by rw [Phase.msg, head_eq un at3]; rfl
  change (Up.crowdOf w b.no D).Under b.d at un; change (Up.crowdOf w b.no D).at b.d = 3 at at3; change (Up.crowdOf w b.no D).Tries b.d at tries
  have ct : (Up.crowdOf w b.no D).t = b.d.task := T.task
  change b.phase.digits _ = tildes ((Up.crowdOf w b.no D).pool g b.key) ((Up.crowdOf w b.no D).ts b.d) _ at dig
  have cr := W.tidy.crowds.2 _ _ hC
  generalize Up.crowdOf w b.no D = C at *
  have ok' : b.d.task.Ok := ct ▸ W.tidy.ok hC
  have hold := Task.holders_plain k0
  have hon (j) (hj : j ∈ b.d.task.parties) : j ∈ b.d.task.parties \ G.corrupt := mem_sdiff.2 ⟨hj, disjoint_left.1 H.honest hj⟩
  have honK : Disjoint b.d.task.signers G.corrupt := H.honest.mono_left (Task.keepers_old _)
  obtain ⟨cc, fit⟩ := W.fits C (List.mem_of_getElem? hC) (by rw [ct, ht])
  let c' (m : ℕ) : OutputShares := Function.update (cc m) .key (ck m)
  have on (j) (hj : j ∈ b.d.task.parties \ G.corrupt) (x) (hx : x = .macKeys ∨ x = .key ∨ ∃ τ, x = .nonce τ ∨ x = .cross τ ∨ x = .noise τ) :
      E j x = curve b.d.task.f (c' · x) (G.point j) := by
    by_cases e : x = .key
    · subst e; simp only [c', Function.update_self]; exact hc j hj
    · have n : x ≠ .pad ∧ x ≠ .wideMask ∧ x ≠ .part := by rcases hx with rfl | rfl | ⟨τ, rfl | rfl | rfl⟩ <;> exact ⟨nofun, nofun, nofun⟩
      simp only [c', Function.update_of_ne e]
      rw [own j hj x n.2.1 n.2.2, fit j (ct ▸ hj) x n.1 n.2.1 e, ct]
  have tot (x) (hx : x = .macKeys ∨ x = .key ∨ ∃ τ, x = .nonce τ ∨ x = .cross τ ∨ x = .noise τ) : secretOf b.d.task.parties b.d.task.f E x = c' 0 x :=
    (curve_total hG ok' (by rw [ht]; rfl) (c := (c' · x)) (.name x) fun j hj => on j hj x hx).symm
  let d₄ : Transcript G := ⟨b.d.task, b.r₁ :: b.d.past⟩
  have F (j) (hj : j ∈ b.d.task.signers) := (brief_facts W.tidy W.shorts B hC ht (H.sent j hj)).2.2.2.2
  have pk : picksAt g b.phase = C.pick' g d₄ b.key := by
    have r4 : C.rep d₄ 4 = b.r₁ := by have := un.rep_cons b.r₁; rwa [at3] at this
    have e := Crowd.rep_pre (C := C) (b.d.pre_cons b.r₁) at3.ge (by decide)
    rw [Crowd.pick', ← Crowd.mu_congr g _ e, ← Crowd.ts_congr e, r4, ← dig, Crowd.mu, ← msg, ct]; rfl
  have live : b.phase.taken (picksAt g b.phase) = (C.ts b.d).filter (C.c' g d₄ b.key · ≠ none) := by
    refine (List.filter_eq_self.2 fun _ _ => decide_eq_true rfl).trans ?_
    rw [ts, pk]; congr 1; funext τ; simp [Crowd.c']
  have live' : C.live' g d₄ b.key = (C.ts b.d).filter (C.c' g d₄ b.key · ≠ none) := by
    rw [Crowd.live', ← Crowd.ts_pre (b.d.pre_cons b.r₁) at3.ge]
  obtain ⟨j₀, hj₀⟩ := (keepers_card hG ok' ht).2.2.2
  replace hj₀ := (mem_sdiff.1 hj₀).1
  have term' (j) (hj : j ∈ b.d.task.parties) : E j .part = depositShare b.d.task j (C.pool g b.key) (E j) := by
    rw [part j hj, Gap.term_alike _ _ _ fun x h1 h2 => own j (hon j hj) x h2 h1]
    unfold Crowd.term; rw [ct, ht]
  have rep (F : Party G → OutputShares → Vals) : replied b.d.task (C.pool g b.key) E j₀ F =
      ∑ i ∈ b.d.task.signers, F i (additiveShares b.d.task i (E i)) + F j₀ (b.coordinator E) := by
    have e : hubKeep b.d.task (C.pool g b.key) E = b.coordinator E := funext fun x => by
      rw [hubKeep, FastPhase.coordinator, hold, sum_congr rfl fun j hj => term' j (mem_sdiff.1 hj).1]
    rw [replied, e]
    refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
    rw [keeperKeep, ← term' i (Task.keepers_old _ hi), Function.update_eq_self]
  obtain ⟨h1, h2, -, h4⟩ := complete G b.d.task (C.pool g b.key) c' E (C.ts b.d) (C.c' g d₄ b.key) j₀ hG ok'
    ⟨_, _, _, ht, by rw [ht] at k0; exact k0⟩
    (fun τ hτ => ct ▸ cr.2.2.2.2 τ (Option.isSome_iff_ne_none.2 ((tries ⟨by rw [ct, ht], at3.ge⟩).2.2 τ hτ)))
    (fun j hj x hx => (on j (hon j (hold ▸ hj)) x hx).trans (by simp [curve, Finset.sum_apply])) (hold ▸ pad)
  simp only [rep] at h1 h2 h4
  set l := (C.ts b.d).filter (C.c' g d₄ b.key · ≠ none)
  obtain ⟨y₁, y₂, y₃, y₄, e₁, e₂, e₃, e₄, -, -, -, -, hh⟩ := F j₀ hj₀
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, e₁, e₂, e₃, e₄] at hh
  rw [show C.live' g ⟨b.d.task, b.r₁ :: b.d.past⟩ b.key = l from live', show C.c' g ⟨b.d.task, b.r₁ :: b.d.past⟩ b.key = C.c' g d₄ b.key from rfl] at hh
  have full {d : Transcript G} (hd : d.task = b.d.task) {l' n x st} {m : Party G → Vals} (h : ∀ j ∈ d.task.signers, ∃ y, y.1 = briefSent l' n x st (fun _ => False) (fun _ => True) ∧
      Padded s j (E j) d y (m j)) : ∑ j ∈ b.d.task.signers, m j =
      ∑ j ∈ b.d.task.signers, ((briefSent (G := G) l' n x st (fun _ => False) fun _ => True).body (additiveShares b.d.task j (E j))).sum := by
    funext i
    have at' (t : Twin) (hL) := sum_padded B (hd ▸ honK) h (Correct.place i t) hL
    rw [hd] at at' h
    have out (j) (hj : j ∈ b.d.task.signers) : (¬ i < n.1 * l'.length → (m j i).1 = 0) ∧ (¬ i < n.2 * l'.length → (m j i).2 = 0) := by
      obtain ⟨y, e, v, -, -, hm⟩ := h j hj
      rw [hm, e]; exact ⟨fun h => if_neg h, fun h => if_neg h⟩
    refine Prod.ext ?_ ?_
    · by_cases lt : i < n.1 * l'.length
      · have := congrArg Prod.fst (at' (1, 0) fun j v => by simp [Correct.place, briefSent, cut, lt, Prod.ext_iff])
        simpa only [Correct.place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, one_mul] using this
      · simp only [Finset.sum_apply, Prod.fst_sum]
        exact sum_congr rfl fun j hj => ((out j hj).1 lt).trans (if_neg lt).symm
    · by_cases lt : i < n.2 * l'.length
      · have := congrArg Prod.snd (at' (0, 1) fun j v => by simp [Correct.place, briefSent, cut, lt, Prod.ext_iff])
        simpa only [Correct.place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_mul, one_mul] using this
      · simp only [Finset.sum_apply, Prod.snd_sum]
        exact sum_congr rfl fun j hj => ((out j hj).2 lt).trans (if_neg lt).symm
  have ew := H.sums.1.trans (congrArg₂ (· + ·) (full rfl fun j hj => let ⟨y, _, _, _, e, _, _, _, p, _⟩ := F j hj; ⟨y, e, p⟩) hh.1)
  have ex := H.sums.2.1.trans (congrArg₂ (· + ·) (full (d := d₄) rfl fun j hj =>
    let ⟨_, y, _, _, _, e, _, _, _, p, _⟩ := F j hj; ⟨y, live' ▸ e, p⟩) hh.2.1)
  change b.r₁.sum = ∑ i ∈ b.d.task.signers, ((sentW (G := G) (C.pool g b.key).A (C.ts b.d) ((C.pool g b.key).on (C.ts b.d))).body (additiveShares b.d.task i (E i))).sum + _ at ew
  change b.r₂.sum = ∑ i ∈ b.d.task.signers, ((sentGv b.d.task (C.pool g b.key).maskedKey (C.c' g d₄ b.key) (C.ts b.d) l b.r₁.sum).body (additiveShares b.d.task i (E i))).sum + _ at ex
  simp only [← ew] at h1 h2 h4
  simp only [← ex] at h2 h4
  have w1 (τ) (m : τ ∈ C.ts b.d) (i : Fin (6 * 256)) : (b.r₁.sum (1536 * (C.ts b.d).idxOf τ + i)).2 =
      imageOf (g (.a b.key.rho)) (fun k => (C.tot (.nonce τ) k).2) i := by
    rw [h1 _ m _ i.2, imaged, nth_fin, ← tot _ (.inr (.inr ⟨_, .inl rfl⟩)), tt (.nonce τ) nofun nofun]; rfl
  have til : tildes (C.pool g b.key) (C.ts b.d) b.r₁.sum = tildes (C.pool g b.key) (C.ts b.d) (C.w g b.d b.key) := by
    funext τ
    by_cases m : τ ∈ C.ts b.d
    · simp only [tildes, (idxOf?_get m).1, Option.map_some]
      refine congrArg some (congrArg (enc' 14) (funext fun i => ?_))
      have lt : 1536 * (C.ts b.d).idxOf τ + i.val < 1536 * (C.ts b.d).length := Correct.place_lt (List.idxOf_lt_length_of_mem m) i.2
      rw [w1 τ m i]
      simp only [Crowd.w, cut, if_pos lt, signW, ofQ, byTry_at _ (idxOf?_get m).2 (show i.val < 1536 from i.2), nth_fin]
    · simp only [tildes, List.idxOf?_eq_none_iff.2 m, Option.map_none]
  have pk' : picksAt g b.phase = C.pick g b.d b.key := by
    unfold picksAt Crowd.pick Crowd.mu; dsimp only
    rw [dig, til, msg, ct]; rfl
  have cc' : C.c' g d₄ b.key = C.c g b.d b.key := funext fun τ => by rw [Crowd.c', Crowd.c, ← pk, pk']
  have ll : l = C.live g b.d b.key := by rw [Crowd.live, ← cc']
  refine ⟨pk', fun mem => ?_, fun tk => ?_⟩
  · rw [Phase.digits, (idxOf?_get mem).1, Option.map_some, show b.phase.image (g (.a b.phase.key.rho)) b.phase.τ = _ from H.word]
    refine congrArg some (congrArg (enc' 14) (funext fun i => ?_))
    rw [show b.phase.cw 0 = b.r₁.sum from rfl, ts, show b.phase.τ = b.τ from rfl, w1 _ (ts ▸ mem), ← tt (.nonce b.τ) nofun nofun]
    simp only [imageOf, Phase.y, Prod.fst_add, Prod.snd_add, Correct.app_add, Pi.add_apply]
    exact (add_add_add_comm ..).trans rfl
  obtain ⟨mem, passes⟩ := List.mem_filter.1 tk
  rw [decide_eq_true_eq, Crowd.acc, acc_live mem, Crowd.gv, gvOf_live mem, Option.getD_some] at passes
  rw [← ll] at mem
  refine ⟨live ▸ mem, fun p wt ok hp hw acc => ?_⟩
  have same (t : Task G) (d c) : testShare t d c b.τ (c' 0) = testShare t d c b.τ C.tot := by
    simp only [testShare, ← tot _ (.inr (.inr ⟨b.τ, .inl rfl⟩)), ← tot _ (.inr (.inr ⟨b.τ, .inr (.inl rfl)⟩)), ← tot _ (.inr (.inr ⟨b.τ, .inr (.inr rfl)⟩)),
      ← tot _ (.inr (.inl rfl)), tt (.nonce b.τ) nofun nofun, tt (.cross b.τ) nofun nofun, tt (.noise b.τ) nofun nofun, tt .key nofun nofun]
  have hc' : C.c' g d₄ b.key b.τ = some p.c := by rw [Crowd.c', ← pk]; exact congrArg (Option.map (·.c)) hp
  refine signs_at H.toReady wh ((tot .key (.inr (.inl rfl))).trans ((Function.update_self ..).trans c0)) hp hw
    (ts ▸ (List.mem_filter.1 mem).1) (fun i => ?_) (fun i => ?_) acc
  · show (b.r₁.sum (1536 * b.phase.attempts.idxOf b.τ + i)).2 = imageOf _ (fun k => (secretOf b.d.task.parties b.d.task.f E (.nonce b.τ) k).2) i
    rw [ts, h1 _ (List.mem_filter.1 mem).1 _ i.2, imaged, nth_fin, tot _ (.inr (.inr ⟨_, .inl rfl⟩))]; rfl
  · have := h4 b.τ mem (by
      rw [show gvOf l b.r₂.sum b.τ = some (b.r₂.sum (l.idxOf b.τ)).1 by rw [gvOf, (idxOf?_get mem).1]; rfl, Option.getD_some,
        ← tot _ (.inr (.inr ⟨b.τ, .inr (.inr rfl)⟩)), h2 _ mem, tt (.noise b.τ) nofun nofun, cc', same, ← ct]; exact passes) i
    rw [hc', Option.getD_some, ← tot _ (.inr (.inr ⟨_, .inl rfl⟩)), ← tot _ (.inr (.inl rfl))] at this
    refine Eq.trans ?_ this
    show ((((∑ j ∈ b.d.task.signers, b.m₄ j + b.h₄) (1280 * (b.phase.taken (picksAt g b.phase)).idxOf b.τ + i)).1.val : ℕ) : Fq) = _
    rw [live]
    have idx := List.idxOf_lt_length_of_mem mem
    have lt : 1280 * l.idxOf b.τ + i.val < 1280 * l.length := Correct.place_lt idx i.2
    have ey : (MacField.element b.r₃.sum (l.idxOf b.τ)).1 = (MacField.element (∑ i ∈ b.d.task.signers, ((sentAcc b.d.task i (C.c' g d₄ b.key) l b.r₂.sum).body
        (additiveShares b.d.task i (E i))).sum + ((sentAcc b.d.task j₀ (C.c' g d₄ b.key) l b.r₂.sum).body (b.coordinator E)).sum) (l.idxOf b.τ)).1 := by
      refine congrArg ofCoords (funext fun a => ?_)
      have la : 4 * l.idxOf b.τ + a.val < 4 * l.length := Correct.place_lt idx a.2
      have := congrArg Prod.fst (sum_padded (d := ⟨b.d.task, b.r₂ :: b.r₁ :: b.d.past⟩) B honK (f := fun i => sentAcc b.d.task i (C.c' g d₄ b.key) l b.r₂.sum)
        (fun j hj => let ⟨_, _, y, _, _, _, e, _, _, _, p, _⟩ := F j hj; ⟨y, live' ▸ e, p⟩) (Correct.place (4 * l.idxOf b.τ + a) (1, 0))
        fun j v => by simp [Correct.place, sentAcc, briefSent, cut, la, Prod.ext_iff])
      simp only [Correct.place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, one_mul] at this
      show (b.r₃.sum (4 * l.idxOf b.τ + a)).1 = _
      rw [H.sums.2.2, hh.2.2.1, Pi.add_apply, Prod.fst_add, this]; rfl
    have := congrArg Prod.fst (sum_padded (d := ⟨b.d.task, b.r₃ :: b.r₂ :: b.r₁ :: b.d.past⟩) B honK
      (f := fun i => sentShut b.d.task i (C.c' g d₄ b.key) l b.r₂.sum b.r₃.sum)
      (fun j hj => let ⟨_, _, _, y, _, _, _, e, _, _, _, p, _⟩ := F j hj; ⟨y, live' ▸ e, p⟩) (Correct.place (1280 * l.idxOf b.τ + i) (1, 0))
      fun j v => by simp [Correct.place, sentShut, briefSent, cut, lt, Prod.ext_iff])
    simp only [Correct.place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, one_mul] at this
    refine congrArg (fun x : Moulin.Fp => ((x.val : ℕ) : Fq)) ?_
    rw [Pi.add_apply, Prod.fst_add, this, hh.2.2.2]
    simp only [sentShut, briefSent, Pi.add_apply, Prod.fst_add, Finset.sum_apply, Prod.fst_sum, cut, if_pos lt,
      byTry_at _ (idxOf?_get mem).2 (show i.val < 1280 from i.2), shut_congr _ _ _ ey]
theorem ended_facts (hG : G.Ok) {l} (h : Reached (g := g) (w, s, l)) (un : l = false) (whole : ¬ s.BrokenAt g) {v : Phase G}
    (H : RanOut v (w, s) (g (.a v.key.rho)) (picksAt g v) a₀ E) : ∃ ds, Well w g s ds ∧ Facts g w s ds v a₀ E := by
  obtain ⟨ds, W, L, B⟩ := invM hG (both_carriedM hG) h un
  refine ⟨ds, W, ?_⟩
  obtain H | ⟨b, rfl, H⟩ := H
  exacts [held_facts hG W L (mid_single hG h) whole H, ran_facts hG W B (mid_pads hG h un) (mid_single hG h) whole H]
end MoulinHelped.Live
