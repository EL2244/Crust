import Refine.Gyre.Proof.LeadTags
import Refine.Gyre.Proof.ShadowRounds
/-! # The coordinator sends the sums of a round, and opens the ends of the check -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre _root_.Gyre.Engine
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [gyre.Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

theorem words_max (hW : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, hW]
theorem lone_byte (a : Array U8 1#usize) : lift (Std.Array.to_slice a) ⦃ y => (alloc.slice.Slice.into_vec y).val = a.val ⦄ := by
  simp [lift, alloc.slice.Slice.into_vec, alloc.vec.Vec.val]
theorem lead_stage_ne (a b : Stage) : core.cmp.PartialEq.ne.trait_default coordinator.Stage.Insts.CoreCmpPartialEqStage a b =
    ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, lead_stage_eq]
theorem no_strings : strings (alloc.vec.Vec.new Str) = [] := rfl
theorem Prog.shape (h : Prog c d) (hi : Mirrors c d) (hf : Firm O d) : Shape c.task (node d) c.stage := Core.At.shape h hi.task hf.valid
/-- The kind of statement at the stages that pass on tags. -/
theorem Prog.kind (h : Prog c d) (hi : Mirrors c d) (hf : Firm O d) (hs : c.stage ∈ [Stage.EchoView, .Ends, .EchoUse, .First, .Second, .Third,
    .Votes]) : leadKind d = kindOf c.stage := by
  have s := h.shape hi hf
  have m := hi.mode
  unfold leadKind
  rw [← m]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with e | e | e | e | e | e | e <;> rw [e] at s ⊢
  · obtain ⟨h1, Q, h2⟩ := s; rw [show d.plan = _ from h2, show d.locked = _ from h1]; rfl
  · obtain ⟨h1, _, _, h2⟩ := s; rw [show d.plan = _ from h2, show d.locked = _ from h1]; rfl
  · obtain ⟨h1, Q, h2⟩ := s; rw [show d.plan = _ from h2, show d.locked = _ from h1]; rfl
  · obtain ⟨h1, h3, _, _, _, h2⟩ := s; rw [show d.plan = _ from h2, show d.locked = _ from h1, show d.shown = _ from h3]; rfl
  · obtain ⟨h1, h3, _, _, _, h2⟩ := s; rw [show d.plan = _ from h2, show d.locked = _ from h1, show d.shown = _ from h3]; rfl
  · obtain ⟨h1, h3, _, _, _, h2⟩ := s; rw [show d.plan = _ from h2, show d.locked = _ from h1, show d.shown = _ from h3]; rfl
  · rfl
/-- A new round begins, and the message goes out with its request. -/
theorem round_done (hW : Words64) (hi : Mirrors c d) (ho : Open O d) (hm : d.mode ≠ .dealing) (hl : d.log.length < 2 ^ 57)
    (hs : 2 * d.batch.f < d.steady.length) {P : Plan Fq} {size : Usize} (h1 : sumsOf P = size.val) (h2 : size.val ≤ 2 ^ 23) {out : Str}
    (h3 : out.val ≠ [] ∧ out.val.length < 2 ^ 40) {next : Stage} (hn : mode next = .running ∧ next ≠ .EchoUse)
    (hP : (core c).At { node d with plan := P, sums := size.val } next) :
    (do let self2 ← Coordinator.new_round c size
        let ret2 ← links.Request.put self2.request out
        Coordinator.send self2 ret2 (alloc.vec.Vec.new Str) next) ⦃ e c' =>
      Done O ((d.round P).send (bytes out.val ++ (d.round P).request.bytes) [] .running) e c' ⦄ := by
  have big := words_max hW
  have hf : Firm O (d.round P) := ho.toFirm.round fun v k e => by subst e; exact h1.trans_le h2
  refine spec_bind (new_round_spec hi ho.toFirm size P (by rw [← h1]; cases P <;> rfl) fun v k e => by subst e; exact h1.trans_le h2) fun c2 ⟨i2, k2⟩ => ?_
  have l1 := hf.active.length_le.trans hf.small
  have l2 : (d.round P).request.blocks.length ≤ 128 := hf.blocks.length_le.trans (by simpa [Party.upTo] using hf.small)
  refine spec_bind (request_put_spec _ _ i2.request out (by omega)) fun r hr => spec_mono (send_spec i2 hl hW r _ next) ?_
  rintro ⟨_, c'⟩ ⟨rfl, m, e1, e2⟩
  rw [hr, hn.1, no_strings, List.append_assoc] at m
  refine ⟨trivial, m, hf.sends ho.side ho.noGifts (ho.tested hm) nofun (by simp [bytes, h3.1]) (.inl rfl) (.inl ho.tagged) (fun _ => hs)
    fun a => absurd (e2.symm.trans a.1) hn.2, ?_⟩
  unfold Prog
  rw [e1, e2, k2.1]
  convert hP using 1
  unfold node
  dsimp only [Party.Lead.send]
  rw [round_sums, List.length_replicate, h1]; rfl
theorem announce_coin {g f} (ef : g d.sums = .coin f) (h : f (O.challenge (O.view d.view 3 (Party.pack d.sums))) ≠ .stop) :
    d.announce O g = let V := O.view d.view 3 (Party.pack d.sums)
      let d' := { d with view := O.view V 14 (Party.pack (List.ofFn (O.challenge V))) }.round (f (O.challenge V))
      d'.send (3 :: Party.pack d.sums ++ d'.request.bytes) [] .running := by
  unfold Party.Lead.announce
  simp only [ef]
  generalize f _ = P at h
  cases P
  case stop => exact absurd rfl h
  all_goals rfl
theorem announce_stop {g f} (ef : g d.sums = .coin f) (h : f (O.challenge (O.view d.view 3 (Party.pack d.sums))) = .stop) :
    d.announce O g = { d with view := O.view d.view 3 (Party.pack d.sums) }.vote := by
  unfold Party.Lead.announce
  simp only [ef, h]; rfl
theorem announce_sum {g v' g'} (ef : g d.sums = .sum v' g') :
    d.announce O g = let d' := { d with view := O.view d.view 3 (Party.pack d.sums) }.round (.sum v' g')
      d'.send (3 :: Party.pack d.sums ++ d'.request.bytes) [] .running := by
  unfold Party.Lead.announce
  simp only [ef]; rfl
theorem announces (hW : Words64) (hA : Answers O) : Announces O := by
  intro c d v g hi ho hp hs e hst hl
  have big := words_max hW
  have ls := ho.sums
  have lc := hi.sums.length
  have hm : d.mode ≠ .dealing := by rw [← hi.mode]; rcases hs with e | e | e <;> rw [e] <;> nofun
  have pl : Party.packedLen d.sums.length ≤ 2 ^ 25 := by unfold Party.packedLen; omega
  unfold Coordinator.announce
  refine spec_bind (lone_byte _) fun y hy => ?_
  refine spec_bind (pack_spec _ _ 0#usize _ d.sums (by simp) (by simp) (by simpa [deref_val] using hi.sums)
    (by rw [hy]; simp; omega)) fun r hr => ?_
  have hr : bytes r.val = 3 :: Party.pack d.sums := by rw [hr, hy]; unfold message.SUMS; rfl
  have lr : r.val.length = 1 + Party.packedLen d.sums.length := by
    rw [← bytes_length, hr, List.length_cons, pack_spell, spell, List.length_map, List.length_range]; omega
  step as ⟨s1, hs1⟩
  refine spec_bind (hA.view _ _ _) fun a ha => ?_
  rw [hi.view, show bytes s1.val = Party.pack d.sums by rw [hs1, bytes_drop, hr]; rfl, show message.SUMS.val = 3 by unfold message.SUMS; rfl] at ha
  have i1 (c1 : Coordinator) (e : c1 = { c with view := a, shadow := c1.shadow, live := c1.live, left := c1.left, d := c1.d })
      (n : c.first.val ≤ c1.d.val.length ∧ c1.d.val.length ≤ 64 := by exact hi.attempts) :
      Mirrors c1 { d with view := O.view d.view 3 (Party.pack d.sums) } := by rw [e]; exact { hi with view := ha, attempts := n }
  have o1 (V) : Open O { d with view := V } := { ho with toFirm := { ho.toFirm with } }
  have r3 : r.val ≠ [] ∧ r.val.length < 2 ^ 40 := ⟨fun e => by rw [e] at lr; simp at lr, by omega⟩
  have coin {c1 : Coordinator} {size : Usize} {next : Stage} {f} (m : Mirrors c1 { d with view := O.view d.view 3 (Party.pack d.sums) })
      (ef : g d.sums = .coin f) {γ} (hγ : ExtIs γ (O.challenge (O.view d.view 3 (Party.pack d.sums)))) (h2 : size.val ≤ 2 ^ 23)
      (hn : mode next = .running ∧ next ≠ .EchoUse) (hP : let P := f (O.challenge (O.view d.view 3 (Party.pack d.sums)))
        sumsOf P = size.val ∧ P ≠ .stop ∧ (core c1).At { node d with plan := P, sums := size.val } next) :
      (do let s2 ← lift (Array.to_slice γ)
          let v ← wire.packed s2
          let a1 ← hash.view c1.view message.CHALLENGE v.deref
          let self2 ← Coordinator.new_round { c1 with view := a1 } size
          let ret2 ← links.Request.put self2.request r
          Coordinator.send self2 ret2 (alloc.vec.Vec.new Str) next) ⦃ e c' => Done O (d.announce O g) e c' ⦄ := by
    simp only [lift, bind_tc_ok]
    refine spec_bind (packed_spec _ _ (by rw [to_slice_val]; exact hγ) (by simp)) fun w hw => spec_bind (hA.view _ _ _) fun a1 ha1 => ?_
    rw [m.view, deref_val, hw, show message.CHALLENGE.val = 14 by unfold message.CHALLENGE; rfl] at ha1
    dsimp only at ha1 hP
    have m' : Mirrors { c1 with view := a1 } { d with view := bytes a1.val } := { m with view := rfl }
    have := round_done hW m' (o1 _) hm hl hst hP.1 h2 r3 hn hP.2.2
    rw [hr, ha1] at this
    rw [announce_coin ef hP.2.1]
    exact this
  simp only [lead_stage_eq, lead_stage_ne, bind_tc_ok]
  rcases hs with hs | hs | hs
  · rw [Prog, hs] at hp
    rw [if_pos (by simp [hs])]
    obtain ⟨⟨⟨size, next⟩, c1⟩, e0, e1, h2, n, hh⟩ := spec_imp_exists (after_products_spec (c := { c with view := a }) hp hi.sums rfl e)
    have n := And.intro (show c.first.val ≤ c1.d.val.length by rw [show c.first.val = 0 from hp.1.2.2.2.2]; omega) n
    rw [e0]
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    obtain ⟨rfl, ⟨v', g', e'⟩, h3, h4⟩ | ⟨rfl, f, ef, hf⟩ := hh
    · dsimp only at h2 h3 h4
      rw [if_neg (by simp)]
      have := round_done hW (i1 c1 e1 n) (o1 _) hm hl hst h3 h2 r3 (next := .Products) ⟨rfl, nofun⟩ h4
      rw [hr] at this
      rw [announce_sum e']
      rw [e'] at this
      exact this
    · dsimp only at h2 hf
      rw [if_pos (by simp)]
      refine spec_bind (hA.challenge _) fun γ hγ => ?_
      rw [(i1 c1 e1 n).view] at hγ
      rw [if_neg (by rw [e1]; simp [hs])]
      exact coin (i1 c1 e1 n) ef hγ h2 ⟨rfl, nofun⟩ (hf _)
  · rw [Prog, hs] at hp
    obtain ⟨h1, h2, h3, K, h4, h5⟩ := hp
    obtain ⟨v', f, e', -, hf⟩ := h5.more h2
    obtain ⟨rfl, rfl⟩ := Plan.sum.inj (e.symm.trans e')
    have h2 : 2 ≤ c.left.val := h2
    rw [if_neg (by simp [hs]), if_neg (by simp [hs])]
    have one : (do
        let i3 ← core.num.Usize.div_ceil c.left 16#usize
        let (i4, s3) ← if i3 = 1#usize then ok (check.LAST_VALUES, Stage.Last) else ok (check.FOLD_VALUES, Stage.Folding)
        ok (i3, i4, s3)) ⦃ x => x.2.1.val ≤ 480 ∧ (x.2.2 = .Last ∨ x.2.2 = .Folding) ∧ ∀ ρ, sumsOf (f d.sums ρ) = x.2.1.val ∧ f d.sums ρ ≠ .stop ∧
          (core { c with view := a, left := x.1 }).At { node d with plan := f d.sums ρ, sums := x.2.1.val } x.2.2 ⦄ := by
      step as ⟨i3, hi3⟩
      have hi3 : i3.val = (c.left.val + 15) / 16 := by simpa using hi3
      have f480 : check.FOLD_VALUES.val = 480 := by unfold check.FOLD_VALUES; rfl
      have f32 : check.LAST_VALUES.val = 32 := by unfold check.LAST_VALUES; rfl
      have hf (ρ) : FoldsAt K i3.val (f d.sums ρ) := hi3 ▸ hf d.sums ρ
      split
      · rename_i e1
        simp only [bind_tc_ok, spec_ok]
        refine ⟨f32.trans_le (by decide), .inl rfl, fun ρ => ?_⟩
        have := hf ρ; rw [e1] at this
        obtain ⟨v', f', e5, e6, -⟩ := this.last
        exact ⟨by rw [e5]; exact e6.trans f32.symm, by rw [e5]; nofun, h1, f32, K, h4, this⟩
      · rename_i e1
        have : 2 ≤ i3.val := by have : i3.val ≠ 1 := fun c => e1 (UScalar.eq_of_val_eq c); omega
        simp only [bind_tc_ok, spec_ok]
        refine ⟨f480.le, .inr rfl, fun ρ => ?_⟩
        obtain ⟨v', f', e5, e6, -⟩ := (hf ρ).more this
        exact ⟨by rw [e5]; exact e6.trans f480.symm, by rw [e5]; nofun, h1, this, f480, K, h4, hf ρ⟩
    obtain ⟨⟨i3, size, next⟩, e3, b1, b2, b3⟩ := spec_imp_exists one
    rw [e3]
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    rw [if_pos (by rcases b2 with b | b <;> simp [show next = _ from b])]
    refine spec_bind (hA.challenge _) fun γ hγ => ?_
    rw [ha] at hγ
    rw [if_neg (by simp [hs])]
    exact coin (size := size) (next := next) (i1 { c with view := a, left := i3 } rfl) rfl hγ (b1.trans (by decide)) (by rcases b2 with b | b <;> rw [show next = _ from b] <;> exact ⟨rfl, nofun⟩) (b3 _)
  · rw [Prog, hs] at hp
    obtain ⟨h1, h3, K, h4, h5⟩ := hp
    obtain ⟨v', f, e', -, hf⟩ := h5.last
    obtain ⟨rfl, rfl⟩ := Plan.sum.inj (e.symm.trans e')
    rw [if_neg (by simp [hs]), if_pos (by simp [hs])]
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    rw [if_pos (by simp)]
    refine spec_bind (hA.challenge _) fun γ hγ => ?_
    rw [ha] at hγ
    rw [if_pos (by simp [hs]), word16_eq, bind_tc_ok]
    obtain ⟨z1, z2⟩ := hf d.sums (O.challenge (O.view d.view 3 (Party.pack d.sums)))
    split
    · rename_i z
      rw [announce_stop rfl (z1 ((hγ.eq_iff zero_is).1 (by simpa using z)))]
      exact vote_done (i1 { c with view := a } rfl) (o1 _).toFirm ho.side ho.noGifts (ho.tested hm) hl hW
    · rename_i z
      obtain ⟨Q, e5, e6⟩ := z2 fun c => z (by simpa using (hγ.eq_iff zero_is).2 c)
      exact coin (size := 0#usize) (next := .EchoView) (i1 { c with view := a } rfl) rfl hγ (by simp) ⟨rfl, nofun⟩ ⟨by rw [e5]; rfl, by rw [e5]; nofun, h1, .inr ⟨K, Q, h4, e5, e6⟩⟩
/-- An opening goes out. -/
theorem opened_done (hW : Words64) (hi : Mirrors c d) {own} (hn : Noting O d (strings own)) (hl : d.log.length < 2 ^ 57) {next : Stage}
    (hm : mode next = .running) (hS : ¬ Summing next) (hA : next = .EchoUse → c.task.kind ≠ .Sign) (hP : (core c).At (node d) next) :
    (do let y ← lift (Std.Array.to_slice (Array.make 1#usize [message.OPENED] : Array U8 1#usize))
        Coordinator.send c (alloc.slice.Slice.into_vec y) own next) ⦃ e c' => Done O (d.send [6] (strings own) .running) e c' ⦄ := by
  refine spec_bind (lone_byte _) fun y hy => spec_mono (send_spec hi hl hW _ own next) ?_
  rintro ⟨_, c'⟩ ⟨rfl, m, e1, e2⟩
  rw [hy, hm, show bytes (Array.make 1#usize [message.OPENED] : Array U8 1#usize).val = [6] by unfold message.OPENED; rfl] at m
  refine ⟨trivial, m, hn.toFirm.sends hn.side hn.noGifts hn.tested nofun nofun (.inr hn.parts.1) (.inr ⟨hn.next, hn.parts⟩)
    (fun s => absurd (e2 ▸ s) hS) fun a => absurd ((congrArg (·.task.kind) e1).symm.trans a.2) (hA (e2.symm.trans a.1)), ?_⟩
  unfold Prog
  rw [e1, e2]
  exact hP
theorem Takes.running {a} (h : Takes O c d a) (hm : mode c.stage = .running) : d.mode ≠ .dealing := by rw [← h.is.mode, hm]; nofun
/-- An opening fails and names the senders of malformed answers, or gives values and parts. -/
theorem open_or (hW : Words64) (hA : Answers O) {a} (h : Takes O c d a) (hs : c.stage ∈ [Stage.Ends, .First, .Second, .Third]) (n : Usize)
    (hn : n.val ≤ 2 ^ 20) : Coordinator.open c a n ⦃ r c' => (r = none ∧
      Mirrors c' (d.formed (said a.val) 5 n.val (32 * (d.members.length - 1))) ∧ d.opening O decoder (said a.val) n.val = none) ∨
      ∃ values own o d', r = some (values, own) ∧ d.opening O decoder (said a.val) n.val = some (o, strings own, d') ∧ Mirrors c' d' ∧
        Keeps c c' ∧ Holds values.val o ∧ o.length = n.val ∧ node d' = node d ∧ Noting O d' (strings own) ∧ d'.log.length < 2 ^ 57 ⦄ := by
  have hm := h.running (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with e | e | e | e <;> rw [e] <;> rfl)
  refine spec_mono (open_spec hW hA h.is h.starts.toOpen hm a h.starts.ans (h.prog.kind h.is h.starts.toFirm
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢; tauto)) n hn) ?_
  rintro ⟨r, c1⟩ hr
  generalize d.opening O decoder (said a.val) n.val = z at hr ⊢
  obtain _ | ⟨values, own⟩ := r <;> obtain _ | ⟨o, own', d1⟩ := z
  · exact .inl ⟨rfl, hr, rfl⟩
  · exact hr.elim
  · exact hr.elim
  · obtain ⟨i1, k1, ho, lo, rfl, n1, t1, l1, -⟩ := hr
    exact .inr ⟨_, _, _, _, rfl, rfl, i1, k1, ho, lo, n1, t1, l1 ▸ h.room.log⟩
theorem ends_done (hW : Words64) (hA : Answers O) {a} (h : Takes O c d a) (hs : c.stage = .Ends) {v note g} (e : d.plan = .show v note g) :
    Coordinator.ends c a ⦃ e c' => Done O (d.shares O H E decoder v g (said a.val)) e c' ⦄ := by
  have hp := h.prog
  rw [Prog, hs] at hp
  obtain ⟨h1, K, h2, u, g', e', hu, hg⟩ := hp
  obtain ⟨rfl, -, rfl⟩ := Plan.show.inj (e.symm.trans e')
  have hm := h.running (by rw [hs]; rfl)
  have lk : d.locked = false := h1.1
  have f48 : check.END_VALUES.val = 48 := by unfold check.END_VALUES; rfl
  unfold Coordinator.ends Party.Lead.shares
  refine spec_bind (open_or hW hA h (by simp [hs]) _ (by omega)) ?_
  rw [f48, hu]
  rintro ⟨r, c1⟩ (⟨rfl, i0, e1⟩ | ⟨values, own, o, d1, rfl, e1, i1, k1, ho, lo, n1, t1, hl⟩)
  · rw [e1]; simp only [lk]
    exact vote_done i0 (h.starts.toFirm.name _) h.starts.side h.starts.noGifts (h.starts.tested hm) h.room.log hW
  have s1 : d1.set = [] := (congrArg Node.set n1).trans h1.2.2.1
  have tk : d1.task = d.task := congrArg Node.task n1
  have i2 : Mirrors c1 { d1 with set := Party.Lead.feed (d.shown = 1) d1.set o } := { i1 with }
  have t2 : Noting O { d1 with set := Party.Lead.feed (d.shown = 1) d1.set o } (strings own) := { t1 with toFirm := { t1.toFirm with } }
  rw [e1]
  dsimp only
  refine spec_bind (ends_meet_spec (deref_val values ▸ ho) lo) fun b hb => ?_
  rw [hg o]
  split
  swap
  · rename_i nb
    rw [if_neg (show ¬ Meet o from fun c => nb (hb.2 c))]
    simp only [lk]
    exact vote_done i2 t2.toFirm t2.side t2.noGifts t2.tested hl hW
  rename_i nb
  rw [if_pos (show Meet o from hb.1 nb)]
  have i3 : Mirrors c1 { d1 with set := Party.Lead.feed (d.shown = 1) d1.set o, plan := K, locked := true } := { i1 with }
  have t3 : Noting O { d1 with set := Party.Lead.feed (d.shown = 1) d1.set o, plan := K, locked := true } (strings own) :=
    { t1 with toFirm := { t1.toFirm with } }
  have kd := h.is.task.kind
  simp only [kind_eq, bind_tc_ok, k1.task]
  unfold Core.Next at h2
  rw [← k1.1, ← n1] at h1 h2
  rw [show (core c1).task = c.task from k1.task] at h2
  cases ek : c.task.kind <;> rw [ek] at h2 kd <;> dsimp only [kind] at h2 kd
  · rw [if_pos (by decide), if_neg (show ¬ d.task.kind = .sign by rw [kd]; nofun)]
    split
    · rename_i z
      obtain rfl : K = .stop := (if_pos (show (core c1).live.val = 0 from congrArg UScalar.val z)).mp h2
      exact fail_done i2 t2.toFirm
    · rename_i z
      obtain ⟨m, rfl⟩ := (if_neg (show ¬ (core c1).live.val = 0 from fun c => z (UScalar.eq_of_val_eq c))).mp h2
      rw [if_pos (by decide)]
      refine opened_done hW i3 t3 hl rfl (by simp [Summing]) (fun _ => by rw [k1.task, ek]; nofun) ⟨rfl, by rw [s1]; rfl, h1.2.2.2.1, ?_⟩
      rw [show (core c1).task = c.task from k1.task, ek]
      exact ⟨h1.2.1, m, rfl⟩
  · rw [if_neg (by decide), if_neg (by decide), if_pos kd]
    have := opened_done hW i3 t3 hl (next := .Idle) rfl (by simp [Summing]) nofun
      ⟨rfl, (congrArg (·.kind) k1.task).trans ek, h2.1, by rw [show (core c1).task = c.task from k1.task]; exact h2.2⟩
    simp only [lift, bind_tc_ok] at this ⊢
    refine spec_bind this ?_
    rintro ⟨_, c2⟩ ⟨-, h⟩
    exact (spec_ok _).2 ⟨trivial, h⟩
end Refine.Gyre
