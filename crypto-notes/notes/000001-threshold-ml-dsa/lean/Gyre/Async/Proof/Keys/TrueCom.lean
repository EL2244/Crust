import Gyre.Async.Proof.Keys.TrueKey
import Gyre.Async.Proof.Signing.TrueKey
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I}
variable {σ σf : State ℕ (V L)} {msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L}

theorem coef_mem {p : Game.Setup L} {u H} {c : Ctx Fq (V L) ℕ} (hc : c.circ = p.circuit u H) (s η k g pub pt) :
    c.wires .none s pub pt (c.coefWire s η k g) ∈ LinearMap.range (vecL L 1280) := by
  have e : c.coefWire s η k g = .pk 1 (Plan.inTurn (Plan.placeIn 1 η.eta)
      (p.counts.start1 s (p.counts.tau s η) η.proved (.coef k g)) (p.counts.clen k)) := by rw [Ctx.coefWire, hc]; rfl
  have hl : p.counts.clen k ≤ 1280 := by
    show (if k < 2 then 5 * 256 else 256 + 12) ≤ 1280
    split_ifs <;> omega
  rw [e, Ctx.wires, Values.wire_pk]
  split_ifs
  · rw [Plan.fill_inTurn (W := p.roots) (by rw [hc]; rfl)]
    refine sum_mem fun i hi => Submodule.smul_mem _ _ ⟨Pi.single ⟨i, (Finset.mem_range.1 hi).trans_le hl⟩ 1, funext fun x => ?_⟩
    show algebraMap Fq L (nth _ x) = if x.1 = i then 1 else 0
    unfold nth
    split_ifs with h1 h2 h2
    · subst h2; rw [Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne (fun e => h2 (congrArg Fin.val e)), map_zero]
    · exact absurd (h2 ▸ (Finset.mem_range.1 hi).trans_le hl) h1
    · exact map_zero _
  · exact zero_mem _
theorem coefs_mem {p : Game.Setup L} {u H} {c : Ctx Fq (V L) ℕ} (hc : c.circ = p.circuit u H) (s η k pub pt) (j : ℕ) :
    ((List.range' 1 s.d').map fun g => (j : V L) ^ g * c.wires .none s pub pt (c.coefWire s η k g)).sum ∈
      LinearMap.range (vecL L 1280) := by
  refine list_sum_mem fun y hy => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hy
  rw [← map_natCast (algebraMap Fq (V L)), ← map_pow, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (coef_mem hc ..)
theorem newVal_true (h : OnRun E ω ω' σ σf msf Δ) {s pub k} (hu : σ.Had (.used s .coms 1 pub)) (hk : k < s.chunks') :
    (E.c ω).newVal s ((E.c ω).shapeOn .none s pub) pub.vals (E.now ω s pub.deal) k = vec ((ω'.β (Game.origin s)).chunk k) := by
  by_cases hg : s.hd.kind = .keygen
  · exact (h.link.blank s pub hg (h.below.had hu) k (by simpa [Sid.chunks', hg] using hk)).symm
  · have hD := Output.presc_held (Chain.run_one h.prescribed rfl hu).2
    have hs := Output.held_joined h.hyps.inv hD
    have ho : s.src ≠ [] := fun e => by
      have := (h.hyps.joinedOk s hs).2.2.1
      simp [Ctx.openOk, Faults.none, e, hg] at this
    rw [Ctx.newVal, if_neg hg]
    refine key_true h hs ho hD k ?_
    obtain ⟨y, rest, e⟩ := List.exists_cons_of_ne_nil ho
    simp only [Sid.chunks', if_neg hg] at hk
    simp only [Sid.chunks, Output.out_cons e, Option.map_some, Option.getD_some, Body.chunks]
    split_ifs <;> omega
theorem halves_com (B : Com) (r : Vec 14 Fq) (v : Vec 5 Fq) :
    let w : Vec 6 Fq := fun i => B.app r i + if 256 ≤ i.1 then nth v (i - 256) else 0
    ((vec fun i : Fin 256 => nth w i, vec fun i : Fin 1280 => nth w (256 + i)) : V L × V L) =
      (B.part 0 256 (vec r), B.part 256 1280 (vec r) + vec v) := by
  intro w
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · show algebraMap Fq L (nth _ c) = B.part 0 256 (vec r) c
    rw [part_vec, nth]
    split_ifs with h
    · rw [Nat.zero_add, nth, nth, dif_pos (by omega), dif_pos (by omega)]
      show algebraMap Fq L (_ + if 256 ≤ c.1 then _ else 0) = _
      rw [if_neg (by omega), add_zero]
    · exact map_zero _
  · show algebraMap Fq L (nth _ c) = B.part 256 1280 (vec r) c + algebraMap Fq L (nth v c)
    rw [part_vec, nth]
    split_ifs with h
    · have hc : 256 + c.1 < 6 * 256 := by omega
      rw [← map_add, show nth (B.app r) (256 + c) = B.app r ⟨_, hc⟩ from dif_pos hc]
      refine congrArg _ ((show nth w (256 + c) = w ⟨_, hc⟩ from dif_pos hc).trans ?_)
      show (_ + if 256 ≤ 256 + c.1 then nth v (256 + c.1 - 256) else 0) = _
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [nth, dif_neg h, zero_add]
theorem commit_eq (h : OnRun E ω ω' σ σf msf Δ) {s j k pub n} (hu : σ.Had (.used s .coms 1 pub))
    (hk : (j, k) ∈ E.p.kept s pub) (hn : msf[n]? = some (s, j, k)) :
    let c := E.c ω; let η := c.shapeOn .none s pub; let y := E.new ω Δ s pub.deal; let l := E.p.lagOut s pub j
    let x : Vec 5 Fq := fun i => E.p.sc (nth ((c.newChunk s η pub.vals y k j).1 - l • c.newVal s η pub.vals y k) i)
    c.com (c.newChunk s η pub.vals (E.now ω s pub.deal) k j) = (E.u.1.part 0 256 (vec (bits (ω'.ρ n))),
      E.u.1.part 256 1280 (vec (bits (ω'.ρ n))) + vec (x + l • (ω'.β (Game.origin s)).chunk k)) := by
  intro c η y l x
  obtain ⟨hj, hk⟩ := List.mem_product.1 hk
  have hj := (List.mem_filter.1 hj).1
  have hk := List.mem_range.1 hk
  have hf := h.below.had hu
  have h1 : c.newChunk s η pub.vals y k j = _ := ((h.link.give s .coms pub (Or.inr rfl) hf j hj).1 k hk)
  have h2 : (Δ.out s j k).1 = l • _ := h.link.out s pub hf j hj k hk
  have h3 : c.newVal s η pub.vals (E.now ω s pub.deal) k = _ := newVal_true h hu hk
  obtain ⟨z, hz⟩ := coefs_mem (E.circ ω) s η k ⟨[pub.deal], [], none, []⟩ (c.truePt s 0) j
  have h4 : (c.newChunk s η pub.vals (E.now ω s pub.deal) k j).1 = vecL L 1280 ((ω'.β (Game.origin s)).chunk k + z) := by
    rw [map_add, hz]
    exact congrArg (· + _) h3
  have h5 : x = z + (1 - l) • (ω'.β (Game.origin s)).chunk k := funext fun i => by
    have : (c.newChunk s η pub.vals y k j).1 - l • c.newVal s η pub.vals y k =
        vecL L 1280 (z + (1 - l) • (ω'.β (Game.origin s)).chunk k) := by
      rw [h1, Prod.fst_add, h2, h3, h4, map_add, map_add, map_smul]
      show _ = _ + (1 - l) • vec _
      simp only [vecL, LinearMap.coe_mk, AddHom.coe_mk, smul_sub, sub_smul, one_smul]
      abel
    show E.p.sc (nth _ i) = _
    rw [this, nth, dif_pos (by omega)]
    exact (sc_vec E.p _ _).trans (dif_pos i.2)
  have h6 := h.link.opening n s j k pub hn hf
  show (E.u.1.part 0 256 _, E.u.1.part 256 1280 _ + _) = _
  rw [← h6, h4, h5, add_assoc, ← add_smul, sub_add_cancel, one_smul, add_comm z]
  rfl
end Gyre.Async.Coupling
