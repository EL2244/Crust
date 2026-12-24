import Gyre.Async.Proof.Keys.MapStepWires
import Gyre.Async.Proof.Signing.MapStepFacts
open Gyre.Async.Basic Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Hiding Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω : Ω I} {σ : State ℕ (V L)}
variable {a : Foe L} {ms : List (Sd L × ℕ × ℕ)} {s : Sd L} {D : Stmts ℕ (V L)} {pub pub' : Pub ℕ (V L)} {k j : ℕ}

structure OutAt (E : Env L) (ω : Ω I) (σ : State ℕ (V L)) (s : Sd L) (pub : Pub ℕ (V L)) : Prop where
  had : σ.Had (.held (.deal s 1 pub.deal))
  held : HeldAt E ω σ s pub.deal
  kind : s.hd.kind ≠ .sign
  shape : (E.c ω).shapeOn .none s pub = (E.c ω).shape .none s 1 pub.deal
  reads : pub.vals.map (·.1) = (List.range (E.p.counts.nsteps s)).map .pre
  right : ∀ y ∈ pub.vals, (E.c ω).PreOn s ((E.c ω).shape .none s 1 pub.deal) (E.now ω s pub.deal) y.1 y.2
  runs : (E.c ω).circ.runs s ((E.c ω).shape .none s 1 pub.deal) pub.vals .give = true
  coms : ∀ pub', comsOf σ s = some pub' → pub'.deal = pub.deal ∧ pub'.vals = pub.vals
omit [Field L] [Algebra Fq L] in
theorem comsOf_had (h : comsOf σ s = some pub) : σ.Had (.used s .coms 1 pub) := by
  unfold comsOf at h
  split_ifs at h with he
  exact Option.some.inj h ▸ he.choose_spec
theorem whole_runs (p : Game.Setup L) (u H η vals st) (hs : s.hd.kind ≠ .sign) : (p.whole u H).runs s η vals st =
    (st matches .pre _ || decide (s.hd.kind ≠ .keygen) || (p.trits η vals).isSome) := if_neg hs
theorem nsteps_pos (p : Game.Setup L) : 0 < p.counts.nsteps s := by
  cases h : s.hd.kind
  · rw [nsteps_sign p h]; omega
  · rw [nsteps_reshare p h]; omega
  · rw [nsteps_keygen p h]; omega
section
variable (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ)
include hE h hn
theorem presc_used {st} (hu : σ.Had (.used s st 1 pub)) : (E.c ω).Prescribed .none σ s st pub :=
  Checks.used_presc (Env.good hE).1 (from_of_reach h.reach) hn hu
theorem out_kind {st} (hst : st = .give ∨ st = .coms) (hu : σ.Had (.used s st 1 pub)) : s.hd.kind ≠ .sign := fun hk => by
  have := (presc_used hE h hn hu).2.2.2.2.1
  rw [Ctx.hasStep_none] at this
  rcases hst with rfl | rfl <;> simp [Ctx.steps, hk] at this
theorem out_reads {st} (hst : st = .give ∨ st = .coms) (hu : σ.Had (.used s st 1 pub)) :
    pub.vals.map (·.1) = (List.range (E.p.counts.nsteps s)).map .pre := by
  rw [Output.presc_reads (presc_used hE h hn hu) (by rcases hst with rfl | rfl <;> simp [Step.needs]), c_circ, reads_eq,
    if_neg (out_kind hE h hn hst hu)]
  rcases hst with rfl | rfl <;> rfl
theorem out_same {st st'} (hst : st = .give ∨ st = .coms) (hu : σ.Had (.used s st 1 pub)) (hst' : st' = .give ∨ st' = .coms)
    (hu' : σ.Had (.used s st' 1 pub')) : pub'.deal = pub.deal ∧ pub'.vals = pub.vals := by
  have hG := (Env.good (ω := ω) hE).1
  have p1 := presc_used hE h hn hu
  have p2 := presc_used hE h hn hu'
  have e := Output.presc_deal (Top.oneDecision _ hG σ h.reach) p2 p1
  have r1 := out_reads hE h hn hst hu
  refine ⟨e, Output.list_eq_of_fst ((out_reads hE h hn hst' hu').trans r1.symm) fun y hy y' hy' e1 => ?_⟩
  have hm := List.mem_map_of_mem (f := (·.1)) hy'
  rw [r1] at hm
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hm
  have k1 := p2.2.2.2.1 y hy
  have k2 := p1.2.2.2.1 y' hy'
  rw [← e, ← e1] at k2
  rw [← e1] at hi
  exact Output.trueOpen_det hG k1 (by simp [← hi, Step.needs]) (by simp [← hi, Step.needs]) k2
theorem outAt {st} (hst : st = .give ∨ st = .coms) (hu : σ.Had (.used s st 1 pub)) : OutAt E ω σ s pub := by
  have p1 := presc_used hE h hn hu
  have hk := out_kind hE h hn hst hu
  have hr := out_reads hE h hn hst hu
  refine ⟨Output.presc_held p1, heldAt hE h (Output.presc_held p1), hk, Output.presc_shape p1, hr, fun y hy => ?_, ?_,
    fun pub' e => out_same hE h hn hst hu (.inr rfl) (comsOf_had e)⟩
  · have hm := List.mem_map_of_mem (f := (·.1)) hy
    rw [hr] at hm
    obtain ⟨i, -, hi⟩ := List.mem_map.1 hm
    exact Output.preOn_of_trueOpen (Env.good hE).1 (p1.2.2.2.1 y hy) ⟨i, hi.symm⟩
  · have h1 : (E.c ω).circ.runs s ((E.c ω).shapeOn .none s pub) pub.vals st = true := p1.2.2.2.2.2
    rw [Output.presc_shape p1] at h1
    obtain ⟨ha, hm, hb⟩ := Plan.allowed_of_runs (c_fits E ω) h1
    have h0 : pub.vals.lookup (.pre 0) ≠ none := fun e => by
      have : Step.pre 0 ∈ pub.vals.map (·.1) := hr ▸ List.mem_map_of_mem (List.mem_range.2 (nsteps_pos E.p))
      obtain ⟨y, hy, e1⟩ := List.mem_map.1 this
      have := List.lookup_eq_none_iff.1 e y hy
      simp [e1] at this
    rw [(c_fits E ω).circ]
    rw [whole_runs _ _ _ _ _ _ hk] at hb
    simp only [Plan.mayRun, if_neg hk, h0, and_false, decide_false, Bool.false_or] at hm
    simp only [Plan.circ, ha, Plan.mayRun, if_neg hk, h0, hm, whole_runs _ _ _ _ _ _ hk]
    rcases hst with rfl | rfl <;> simpa using hb
theorem comsOf_eq (hu : σ.Had (.used s .coms 1 pub)) : comsOf σ s = some pub := by
  have he : ∃ pub, σ.Had (.used s .coms 1 pub) := ⟨pub, hu⟩
  rw [comsOf, dif_pos he]
  have hu' := he.choose_spec
  generalize he.choose = pub' at hu'
  have p1 := presc_used hE h hn hu
  have p2 := presc_used hE h hn hu'
  obtain ⟨e1, e2⟩ := out_same hE h hn (.inr rfl) hu (.inr rfl) hu'
  have e3 : pub'.deals = pub.deals := by rw [Output.presc_deals p1, Output.presc_deals p2, e1]
  have e4 : pub'.msgs = pub.msgs := (show pub'.msgs = [] from p2.2.1.2.1).trans (show pub.msgs = [] from p1.2.1.2.1).symm
  obtain ⟨k1, a1, b1⟩ := Output.presc_fix p1 rfl
  obtain ⟨k2, a2, b2⟩ := Output.presc_fix p2 rfl
  have e5 := (Entry.fix.inj (Top.oneDecision _ (Env.good hE).1 σ h.reach _ _ b2 b1 rfl)).2
  cases pub; cases pub'
  simp_all
theorem keygen_unique {s'} (hs : σ.Joined s) (hk : s.hd.kind = .keygen) (hk' : s'.hd.kind = .keygen) (hu : comsOf σ s' = some pub')
    (e : Game.origin s' = Game.origin s) : s' = s := by
  have hj := (outAt hE h hn (.inr rfl) (comsOf_had hu)).held.joined
  have src {s : Sd L} (hs : σ.Joined s) (hk : s.hd.kind = .keygen) : s.src = [] := by
    have := (Top.joinedOk _ (Env.good (ω := ω) hE).1 σ h.reach s hs).2.2.1
    simp only [Ctx.openOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1.1 hk
  have e1 := src hs hk
  have e2 := src hj hk'
  obtain ⟨hd, sr⟩ := s
  obtain ⟨hd', sr'⟩ := s'
  obtain rfl : sr = [] := e1
  obtain rfl : sr' = [] := e2
  exact congrArg (Sid.mk · []) (code_inj e)
theorem keygenOf_eq (hs : σ.Joined s) (hk : s.hd.kind = .keygen) : keygenOf σ (Game.origin s) = (comsOf σ s).map (s, ·) := by
  unfold keygenOf
  split_ifs with he
  · obtain ⟨h1, h2, h3⟩ := he.choose_spec
    generalize he.choose = z at h1 h2 h3
    obtain ⟨s', pub'⟩ := z
    obtain rfl : s' = s := keygen_unique hE h hn hs hk h1 h3 h2
    rw [h3]
    rfl
  · cases e : comsOf σ s with
    | none => rfl
    | some pub => exact absurd ⟨(s, pub), hk, rfl, e⟩ he
end

theorem countP_or {α : Type} (p q : α → Bool) (l : List α) : l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.countP_cons]; cases p x <;> cases q x <;> simp <;> omega
theorem outZeros_positions (hE : E.Fit) (h : Inside E ω σ) (hr : (E.c ω).committeeOk s.hd.target = true) :
    Positions nodes.N (E.outZeros σ s) ∧ (E.outZeros σ s).length ≤ s.d' := by
  obtain ⟨-, ⟨-, h2⟩, ⟨-, h3, h4⟩, -, h6⟩ := committeeOk_spec hr
  have hc : s.positions'.countP (fun h => (s.party' h).any E.p.cor) ≤ s.f' := (Basic.corrupt_places (E.c ω) _).trans_le h6
  have ha : s.positions'.countP (fun h => !(fixOf σ s).all fun acks => (acks.lookup h).isSome) ≤ s.a' := by
    unfold fixOf
    split_ifs with he
    · obtain ⟨k1, k2⟩ := Top.fixCounted (E.c ω) (Env.good hE).1 σ h.reach s _ he.choose_spec
      generalize he.choose = acks at k1 k2
      simp only [positionSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at k1
      have k3 : (acks.map (·.1)).Subperm (s.positions'.filter fun h => (acks.lookup h).isSome) := k1.1.subperm fun i hi => by
        have := k1.2 i hi
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
        exact List.mem_filter.2 ⟨List.mem_range'_1.2 ⟨this.1, by omega⟩, List.lookup_isSome_iff.2 ⟨y, hy, by simp⟩⟩
      have k4 := k3.length_le
      have k5 := List.length_eq_countP_add_countP (fun h => (acks.lookup h).isSome) (l := s.positions')
      simp only [List.length_map, ← List.countP_eq_length_filter, Sid.positions', List.length_range', Option.all_some,
        Bool.not_eq_true, Bool.decide_eq_false] at k4 k5 ⊢
      omega
    · simp
  have hz : (s.positions'.filter fun h => ¬ ((fixOf σ s).all (fun acks => (acks.lookup h).isSome) ∧
      (s.party' h).any (!E.p.cor ·))).length ≤ s.d' := by
    rw [← List.countP_eq_length_filter]
    refine (List.countP_mono_left (q := fun h => (s.party' h).any E.p.cor ||
      !(fixOf σ s).all fun acks => (acks.lookup h).isSome) fun i hi hz => ?_).trans ?_
    · obtain ⟨q, hq⟩ : ∃ q, s.party' i = some q := party_of_position hi
      simp only [hq, Option.any_some] at hz ⊢
      revert hz
      cases E.p.cor q <;> simp
    · exact (countP_or _ _ _).trans (Nat.add_le_add hc ha)
  have hN : nodes.N = 256 := rfl
  have hd : s.d' ≤ s.n' := by
    have := Output.d_lt_t (E.c ω) hr
    exact this.le.trans h4
  change s.n' ≤ 128 at h2
  unfold Env.outZeros
  generalize hZ : (s.positions'.filter fun h => ¬ ((fixOf σ s).all (fun acks => (acks.lookup h).isSome) ∧
      (s.party' h).any (!E.p.cor ·))) = Z at hz
  have hm : ∀ i ∈ Z, 1 ≤ i ∧ i ≤ s.n' := fun i hi => by
    have := List.mem_range'_1.1 (List.mem_of_mem_filter (hZ ▸ hi)); omega
  have hnd : Z.Nodup := hZ ▸ (List.nodup_range' ..).filter _
  refine ⟨⟨List.nodup_append.2 ⟨hnd, List.nodup_range' .., fun a ha b hb => ?_⟩, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · have := hm a ha
    have := (List.mem_range'_1.1 hb).1
    omega
  · rcases List.mem_append.1 hj with h | h
    · exact (hm j h).1
    · have := (List.mem_range'_1.1 h).1; omega
  · rcases List.mem_append.1 hj with h | h
    · have := hm j h; omega
    · have := (List.mem_range'_1.1 h).2; omega
  · simp only [List.length_append, List.length_range']; omega
theorem out_share (hE : E.Fit) (h : Inside E ω σ) (hr : (E.c ω).committeeOk s.hd.target = true) (hk : s.hd.kind ≠ .sign)
    (hj : j ∈ s.positions') : (E.out ω σ ms s j k).1 = lag nodes (E.outZeros σ s) j • E.dval ω σ (Game.origin s) k := by
  unfold Env.out
  split_ifs with hc
  · rfl
  · rw [lag_mem nodes (outZeros_positions hE h hr).1 (List.mem_append_left _ (List.mem_filter.2
      ⟨hj, decide_eq_true fun e => hc ⟨hk, e.2⟩⟩)), zero_smul]
    rfl
theorem first_key (hE : E.Fit) (h : Inside E ω σ) (hD : HeldAt E ω σ s D) (hk : k < s.chunks) :
    E.first ω (E.one ω σ ms) s D (.key k) = E.dval ω σ (Game.origin s) k := by
  have hG := (Env.good (ω := ω) hE).1
  obtain ⟨o, ho⟩ : ∃ o, s.out = some o := by
    cases e : s.out with
    | none => simp [Sid.chunks, e] at hk
    | some o => exact ⟨o, rfl⟩
  obtain ⟨oj, otar, -, -, x, hx, -, -, -, acks, -, -, -, hfix, -⟩ :=
    Top.heldShown _ hG σ h.reach o ((Top.joinedOk _ hG σ h.reach s hD.joined).2.2.2.1 o ho)
  have hro : s.committee = o.sid.hd.target := (committee_out ho).trans otar
  have hr : (E.c ω).committeeOk o.sid.hd.target = true := hro ▸ hD.committee
  have hok : o.sid.hd.kind ≠ .sign := fun e => by
    have := (Top.joinedOk _ hG σ h.reach _ oj).2.2.1
    simp only [Ctx.openOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
    have h3 := (committeeOk_spec hr).2.1.1
    rw [this.1.1.1.2 e] at h3
    exact absurd h3 (by decide)
  have hz := outZeros_positions hE h hr
  have hmem : ∀ i ∈ ((Ctx.counted .none s 1 D).take (s.d + 1)).map (·.1), i ∈ s.positions := fun i hi => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hi
    exact List.mem_of_mem_filter (Dealing.counted_mem (List.mem_of_mem_take hd)).1
  have hs' : o.sid.positions' = s.positions := by simp only [Sid.positions', Sid.positions, Sid.n', Sid.n, hro]
  have e : E.first ω (E.one ω σ ms) s D (.key k) = nodes.interp (((Ctx.counted .none s 1 D).take (s.d + 1)).map (·.1))
      (fun i => lag nodes (E.outZeros σ o.sid) i • E.dval ω σ (Game.origin o.sid) k) 0 := by
    refine (if_pos hk).trans (congrFun (interp_congr _ fun i hi => ?_) 0)
    rw [← out_share (ms := ms) hE h hr hok (hs' ▸ hmem i hi)]
    split_ifs with hp
    · simp only [held, ho, Option.map_some, Option.getD_some]
      rfl
    · rw [Env.out, if_neg fun e => hp fun z hz => by
        obtain rfl : z = i := by simpa using hz
        simpa only [Sid.party, Sid.party', hro] using e.2]
      rfl
  have hnd : (((Ctx.counted .none s 1 D).take (s.d + 1)).map (·.1)).Nodup := by
    rw [List.map_take]
    refine List.Nodup.sublist (List.take_sublist _ _) ?_
    unfold Ctx.counted
    rw [List.map_filterMap]
    refine List.Nodup.filterMap (fun i i' b hb hb' => ?_) ((List.nodup_range' ..).filter _)
    simp only [Option.mem_def, Option.map_map, Option.map_eq_some_iff, Function.comp_apply] at hb hb'
    obtain ⟨_, -, rfl⟩ := hb
    obtain ⟨_, -, e⟩ := hb'
    exact e.symm
  have hdd : o.sid.d' = s.d := by simp only [Sid.d', Sid.d, hro]
  have hn := positions_le_nodes hD.committee
  rw [e, interp_of_isPoly nodes hnd (fun l hl => (((positions_positions s).le l (hmem l hl)).trans hn))
    (lag_isPoly nodes hz.1 hz.2 _) (by
      have := hD.counts
      have : s.d ≤ 2 * s.f := by unfold Sid.d Committee.d Committee.a Sid.f; omega
      rw [List.length_map, List.length_take]; omega), lag_zero nodes hz.1, one_smul,
    show Game.origin s = Game.origin o.sid from congrArg (fun z : Sd L => code z.hd) (Output.origin_of_out ho)]
end Gyre.Async.Coupling
