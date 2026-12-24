import Gyre.Async.Proof.Keys.AgreeStep
import Gyre.Async.Proof.Keys.Coms
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Ag
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
section Coms
variable {L : Type} [Field L] [Algebra Fq L] (u : Public) (m : Rec L) (c : Ctx Fq (V L) ℕ) (s : Sd L) (η : Shape)
  (vals : List (Step × List (V L))) (x y d : Wire → V L) (a : Fq)
theorem coms_kept (acks : Acks (V L)) (h1 : c.b1 = u.1.part 0 256) (h2 : c.b2 = u.1.part 256 1280)
    (low : ∀ k j w, m.com s (j, k) = some w → ∀ i : Fin 3584, 1280 ≤ i.1 → (c.newChunk s η vals (y + d) k j).1 i = 0)
    (kept : ∀ j k w, m.com s (j, k) = some w → halves w = c.com (c.newChunk s η vals y k j))
    (rest : ∀ j ∈ s.positions', ∀ k < s.chunks', m.com s (j, k) = none →
      c.newChunk s η vals (y + d) k j = c.newChunk s η vals y k j)
    (shown : ∀ j ∈ unacked s acks, ∀ k, m.com s (j, k) = none) :
    Ctx.comsVals { c with circ := m.circ u c s (y + d) a true } .none s η vals acks (x + a • d) =
      c.comsVals .none s η vals acks x := by
  generalize hc : ({ c with circ := m.circ u c s (y + d) a true } : Ctx Fq (V L) ℕ) = c'
  have same (j k) (h : m.com s (j, k) = none) (z) : c'.newChunk s η vals z k j = c.newChunk s η vals z k j := by
    subst hc; simp only [Ctx.newChunk, Ctx.newVal, Ctx.coefWire, Rec.circ, h, Option.filter_none, Option.elim_none]
  have plain (j) (hj : j ∈ s.positions') (k) (hk : k < s.chunks') (h : m.com s (j, k) = none) :
      c'.newChunk s η vals (x + a • d) k j = c.newChunk s η vals x k j := by
    rw [same j k h, ← chunk_moved c s η vals x y d a k j, rest j hj k hk h, sub_self, smul_zero, add_zero]
  have com' : c'.com = c.com := by subst hc; rfl
  simp only [Ctx.comsVals, Ctx.shareWires_none, Faults.none, Bool.false_and, Bool.false_eq_true, if_false, List.append_nil]
  congr 1
  · refine List.flatMap_congr fun j hj => congrArg flat ?_
    simp only [Ctx.newShare, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    simp only [Function.comp, com']
    rcases h : m.com s (j, k) with _ | w
    · rw [plain j hj k (List.mem_range.1 hk) h]
    · obtain ⟨e1, e2⟩ := solve_spec u.1 (halves w - c.com (c.newChunk s η vals (y + d) k j))
        (fun i hi => by simp [halves, Ctx.com, h1, vec_zero _ i hi, part_apply, Nat.not_lt.2 hi])
        (fun i hi => by simp [halves, Ctx.com, h2, vec_zero _ i hi, part_apply, Nat.not_lt.2 hi, low k j w h i hi])
      have e : c'.newChunk s η vals (x + a • d) k j = c.newChunk s η vals (x + a • d) k j +
          (0, a • solve u.1 (halves w - c.com (c.newChunk s η vals (y + d) k j))) := by
        subst hc
        simp only [Ctx.newChunk, Ctx.newVal, Ctx.coefWire, Rec.circ, h, Option.filter_some, if_true, Option.elim_some,
          Form.ev, halves, Prod.mk_add_mk, add_zero, add_assoc]
      rw [e, ← com_moved c s η vals x y d a k j, ← kept j k w h]
      rw [← h1] at e1; rw [← h2] at e2
      refine Prod.ext ?_ ?_ <;> simp only [Ctx.com, Prod.fst_add, Prod.snd_add, map_add, map_smul, Prod.smul_fst,
        Prod.smul_snd, add_zero] <;> simp only [Ctx.com] at e1 e2
      · rw [e1]
      · rw [e2]; abel
  · refine List.flatMap_congr fun j hj => congrArg flat (List.map_congr_left fun k hk => ?_)
    exact plain j (List.mem_filter.1 hj).1 k (List.mem_range.1 hk) (shown j hj k)
theorem chunk_add {k j Γ} (h : c.newChunk s η vals (y + d) k j = c.newChunk s η vals y k j + Γ) :
    c.newChunk s η vals (x + a • d) k j = c.newChunk s η vals x k j + a • Γ := by
  rw [← chunk_moved c s η vals x y d a k j, h]
  module
theorem low_of_com (h2 : c.b2 = u.1.part 256 1280) {w z} (h : halves w = c.com z) (i : Fin 3584) (hi : 1280 ≤ i.1) : z.1 i = 0 := by
  have := congrFun (congrArg Prod.snd h) i
  simpa [halves, Ctx.com, h2, vec_zero _ i hi, part_apply, Nat.not_lt.2 hi] using this.symm
theorem rec_omega (b) : (m.circ u c s y a b).omega = c.circ.omega.zipIdx.map fun (φ, v) => ⟨φ.lin, φ.cst + a •
    (algebraMap Fq _ ((List.ofFn (m.ω (Game.origin s))).getD v 0) - φ.ev fun k => y (.key k))⟩ := rfl
theorem rec_tee (b xs) : (m.circ u c s y a b).tee xs = (c.circ.tee xs).zipIdx.map fun (φ, v) => ⟨φ.lin, φ.cst + a •
    (algebraMap Fq _ ((List.ofFn (m.t (Game.origin s))).getD v 0) - φ.ev fun k => y (.key k))⟩ := rfl
theorem key_gap {φs φs' : List (Form Fq (V L) ℕ)} {T : List Fq} {y' z : Wire → V L}
    (h : φs' = φs.zipIdx.map fun (φ, v) => ⟨φ.lin, φ.cst + a • (algebraMap Fq _ (T.getD v 0) - φ.ev fun k => y' (.key k))⟩)
    (hy : y' = y + d) (hz : z = x + a • d) (hw : ∀ v (hv : v < (φs.map fun φ => φ.ev fun k => y (.key k)).length),
      (φs.map fun φ => φ.ev fun k => y (.key k))[v] = algebraMap Fq _ (T.getD v 0)) :
    (φs'.map fun φ => φ.ev fun k => z (.key k)) = φs.map fun φ => φ.ev fun k => x (.key k) := by
  subst h hy hz
  exact forms_moved a φs (fun k => x (.key k)) (fun k => y (.key k)) (fun k => d (.key k)) (fun v => algebraMap Fq _ (T.getD v 0))
    fun v hv => by rw [← hw v (by simpa using hv), List.getElem_map]
theorem opened_key (n) : m.opened s n .rho = List.ofFn (m.ω (Game.origin s)) ∧ m.opened s n .pub = List.ofFn (m.t (Game.origin s)) :=
  ⟨rfl, rfl⟩
end Coms

variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I}
variable {σ σ' σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {g : ISt}
variable {x : Proc ℕ (V L)} {s : Sd L} {j run : ℕ} {sh : Share (V L)} {st : Step} {pub : Pub ℕ (V L)}
theorem pad_low (circ q s j r k) (i : Fin 3584) (hi : 1280 ≤ i.1) :
    ((E.own ω' circ).pad q s j r k).1 i = 0 ∧ ((E.c ω).pad q s j r k).1 i = 0 := ⟨vec_zero _ i hi, vec_zero _ i hi⟩
theorem game_honest' : (E.c ω).honest' s j = (s.party' j).any (!E.p.cor ·) := rfl
attribute [local irreducible] Setup.game Setup.own Setup.circuit

theorem give_sim (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) (hl : (E.c ω).live x s = some (j, sh))
    (hg : (E.c ω).gate .none x s .give 1 = some pub) (hu : σf.Had (.used s .give 1 pub)) {i} (hi : i ∈ s.positions') :
    let c' := E.own ω' (E.p.circuit E.u ω'.H)
    c'.giveVals .none s pub i (c'.myPt ((E.move ω Δ).proc x) s) =
      (E.move ω Δ).add s i ((E.move ω Δ).lag s j) ((E.c ω).giveVals .none s pub i ((E.c ω).myPt x s)) := by
  intro c'
  have ha := atStep h hx hl (.inl hg)
  have hs : Both.Same₃ (E.c ω) c' := same_log h
  rw [giveVals_eq, giveVals_eq, show c'.newChunk = _ from own_chunk, shapeOn₃ hs, wires₃ hs, moved_wires hs hl ha, moved_lin,
    ha.agree]
  refine add_range fun k hk => chunk_add _ _ _ _ _ (E.now ω s pub.deal) _ _ ?_
  rw [← new_eq (live_committee h hx hl) ha.one.2]
  exact (h.link.give s _ pub (.inl rfl) hu i hi).1 k hk
theorem ack_sim (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) {v} (hj : positionIn s.hd.target x.party = some j)
    (hv : x.decodedAt s = some v) : binaryOpenings ((E.move ω Δ).add s j 1 v) = binaryOpenings v := by
  obtain ⟨h1, h2, -, pub, hu, h3, rfl⟩ := decoded_true (good h) (Env.good h.fit).2 h.now.reach (luck h) hx hj hv
  obtain ⟨k1, k2⟩ := h.link.give s _ pub (.inl rfl) (h.below.had hu) j h1
  rw [h2, giveVals_eq, ← now_eq h3, ← add_range (w := fun k => (E.c ω).newChunk s ((E.c ω).shapeOn .none s pub) pub.vals
    (E.new ω Δ s pub.deal) k j) fun k hk => by rw [one_smul]; exact k1 k hk]
  exact k2
theorem encrypt_sim (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) {v z} (hj : positionIn s.hd.target x.party = some j)
    (hv : x.decodedAt s = some v) (ho : σf.Had (.obj x.party (.ack s x.life z))) (circ) :
    (E.own ω' circ).encryptShare x.party s j x.life ((E.move ω Δ).add s j 1 v) = (E.c ω).encryptShare x.party s j x.life v := by
  obtain ⟨-, -, -, pub, -, -, rfl⟩ := decoded_true (good h) (Env.good h.fit).2 h.now.reach (luck h) hx hj hv
  obtain ⟨y, hy, ho⟩ := ho
  refine encrypt_add fun k hk => ?_
  rw [own_pad _ _ _ _ circ (E.p.circuit E.u ω.H)]
  exact h.link.encrypted _ _ _ _ (marks_mem h.last.reach hy ho) j (Basic.positionIn_some hj) k (by simpa [giveVals_eq] using hk)

theorem mem_kept {k} : (j, k) ∈ E.p.kept s pub ↔ (j ∈ s.positions' ∧ ((pub.acks.getD []).lookup j).isSome ∧
    (E.c ω).honest' s j = true) ∧ k < s.chunks' := by
  simp [Setup.kept, game_honest']
theorem vals_coms_sim (h : OnRun E ω ω' σ σf msf Δ) (h' : OnRun E ω ω' σ' σf msf Δ) (hf : Follows E ω ω' σ' ms m g)
    (hm : ∀ z, z ∈ ms ↔ z ∈ pairs E σ') (hx : x ∈ σ.procs) (hl : (E.c ω).live x s = some (j, sh))
    (hg : (E.c ω).gate .none x s .coms 1 = some pub) (hu : σ'.Had (.used s .coms 1 pub)) {c'}
    (hc : c' = Env.simWith E ω' m s (E.new ω Δ s pub.deal) (E.p.lag s j) true) :
    c'.stepVals .none s pub .coms (c'.myPt ((E.move ω Δ).proc x) s) = (E.c ω).stepVals .none s pub .coms ((E.c ω).myPt x s) := by
  have ha := atStep h hx hl (.inl hg)
  have hs : Both.Same₃ (E.c ω) c' := hc ▸ same_sim h ..
  have hp := (presc h' hu nofun).2
  obtain ⟨acks, e1, e2⟩ : ∃ acks, pub.acks = some acks ∧ σ'.Had (.held (.fix s acks)) := hp.2.1.2.2
  have com {i k} : (m.com s (i, k)).isSome ↔ (i, k) ∈ E.p.kept s pub := by
    rw [hf.count.2.2, hm, mem_pairs]
    refine ⟨fun ⟨run, pub', k1, k2⟩ => ?_, fun k => ⟨1, pub, hu, k⟩⟩
    rwa [Opening.presc_unique (good h) (Top.oneDecision _ (good h) σ' h'.now.reach) hp (presc h' k1 nofun).2]
  have gv := h.link.give s _ pub (.inr rfl) (h'.below.had hu)
  have hn := new_eq (Δ := Δ) (live_committee h hx hl) ha.one.2
  set c0 := E.own ω' (E.p.circuit E.u ω'.H) with h0
  have hch : c0.newChunk = (E.c ω).newChunk := own_chunk
  have hb := ownB (E := E) (ω' := ω') (E.p.circuit E.u ω'.H)
  have hcom : c0.com = (E.c ω).com := by funext y; simp only [Ctx.com, h0, hb.1, hb.2, gameB.1, gameB.2]
  have e3 : c'.comsVals .none = Ctx.comsVals { c0 with circ := m.circ E.u c0 s (E.new ω Δ s pub.deal) (E.p.lag s j) true } .none := by
    subst hc
    exact comsVals_congr (newChunk_congr (by rw [ownCirc]) (by rw [ownCirc]) (by rw [ownCirc]))
      ((ownB _).1.trans hb.1.symm) ((ownB _).2.trans hb.2.symm)
  rw [vals_coms, vals_coms, shapeOn₃ hs, wires₃ hs, moved_wires hs hl ha, moved_lin, ha.agree, e3, hn,
    ← comsVals_congr hch (hb.1.trans gameB.1.symm) (hb.2.trans gameB.2.symm)]
  have kept : ∀ i k w, m.com s (i, k) = some w → halves w = (E.c ω).com ((E.c ω).newChunk s ((E.c ω).shapeOn .none s pub)
    pub.vals (E.now ω s pub.deal) k i) := fun i k w e => hf.com s i k w pub e hu
  refine coms_kept _ _ _ _ _ _ _ _ _ _ _ hb.1 hb.2 (fun k i w e y hy => ?_) (by rw [hch, hcom]; exact kept)
    (fun i hi k hk e => ?_) fun i hi k => ?_
  · obtain ⟨⟨k1, k2, k3⟩, k4⟩ := (mem_kept (ω := ω)).1 (com.1 (by rw [e]; rfl))
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 k2
    rw [e1, Option.getD_some] at hz
    obtain ⟨q, q1, q2⟩ := (Output.held_log (Output.inv_reach _ h.last.reach) (h'.below.had e2)).2.2.2.2 (i, z) (by
      obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hz
      simp [e])
    have q3 := q2.resolve_left (by simpa [Ctx.honest', show s.party' i = some q from q1] using k3)
    have := congrFun (congrArg Prod.fst (h.link.encrypted _ _ _ _ q3 i q1 k k4)) y
    rw [Prod.fst_sub, Pi.sub_apply, (pad_low (ω := ω) _ _ _ _ _ _ y hy).1, (pad_low (ω' := ω') (E.p.circuit E.u ω.H) _ _ _ _ _ y hy).2,
      zero_sub, zero_eq_neg] at this
    rw [hch, ← hn, (gv i k1).1 k k4, Prod.fst_add, Pi.add_apply, this, low_of_com _ _ gameB.2 (kept i k w e) y hy, add_zero]
  · have : Δ.out s i = 0 := h.link.still s i (by
      by_cases k3 : (E.c ω).honest' s i = true
      · refine .inr (.inr ⟨acks, h'.below.had e2, ?_⟩)
        by_contra k2
        have := com.2 ((mem_kept (ω := ω)).2 ⟨⟨hi, by rw [e1]; exact Option.isSome_iff_ne_none.2 k2, k3⟩, hk⟩)
        rw [e] at this; cases this
      · exact .inl k3)
    rw [hch, ← hn, (gv i hi).1 k hk, this, Pi.zero_apply, add_zero]
  · refine Option.not_isSome_iff_eq_none.1 fun k1 => ?_
    have k2 := ((mem_kept (ω := ω)).1 (com.1 k1)).1.2.1
    have k3 := (List.mem_filter.1 hi).2
    rw [Option.isNone_iff_eq_none.1 k3] at k2
    cases k2
theorem vals_key_sim (h : OnRun E ω ω' σ σf msf Δ) (h' : OnRun E ω ω' σ' σf msf Δ) (hf : Follows E ω ω' σ' ms m g)
    (hx : x ∈ σ.procs) (hl : (E.c ω).live x s = some (j, sh)) (hg : (E.c ω).gate .none x s st 1 = some pub)
    (hu : σ'.Had (.used s st 1 pub)) (hst : st = .rho ∨ st = .pub) (b) {c'}
    (hc : c' = Env.simWith E ω' m s (E.new ω Δ s pub.deal) (E.p.lag s j) b) :
    c'.stepVals .none s pub st (c'.myPt ((E.move ω Δ).proc x) s) = (E.c ω).stepVals .none s pub st ((E.c ω).myPt x s) := by
  have ha := atStep h hx hl (.inl hg)
  have hs : Both.Same₃ (E.c ω) c' := hc ▸ same_sim h ..
  have hw := wants h' hf hu (.inr hst)
  have hn := new_eq (Δ := Δ) (live_committee h hx hl) ha.one.2
  have hz := (wires₃ hs).trans ((moved_wires (Δ := Δ) hs hl ha).trans moved_lin)
  rw [now_eq ha.one.2] at hn
  rcases hst with rfl | rfl
  · rw [vals_rho, vals_rho, ha.agree]
    rw [(opened_key m s _).1] at hw
    exact key_gap _ _ _ _ (by rw [hc, ownCirc, rec_omega, ownCirc, hash_eq ω ω', gameCirc]) hn hz hw
  · rw [vals_pub, vals_pub, ha.agree]
    rw [(opened_key m s _).2] at hw
    exact key_gap _ _ _ _ (by rw [hc, ownCirc, rec_tee, ownCirc, hash_eq ω ω', gameCirc]) hn hz hw
end Gyre.Async.Coupling.Ag
