import MoulinCores.Proof.Engine.Wired.Truth

/-! # Kept gates on a true run take the values of their circuit -/
noncomputable section
namespace MoulinCores.Run
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits Frame Frame.Order
namespace Circuit
variable {Pub I : Type} {c : Circuit Pub I} (hc : c.Layered) (π : Pub) (x : I → Bit)
theorem upTo_stable {g : c.Gate} {r r' : ℕ} (hg : c.layer g ≤ r) (hr : r ≤ r') : c.upTo π x r' g = c.upTo π x r g := by
  induction r', hr using Nat.le_induction with
  | base => rfl
  | succ r' hr ih => exact (if_neg (by omega)).trans ih
include hc
/-- Each gate is its form on the wires. -/
theorem wires_gate (g : c.Gate) : c.wires π x (.inr g) = (c.form g).value π (c.wires π x) := by
  obtain ⟨h1, h2, h3⟩ := hc g
  obtain ⟨n, hn⟩ : ∃ n, c.layer g = n + 1 := ⟨c.layer g - 1, by omega⟩
  refine (upTo_stable π x hn.le (hn ▸ h2)).trans ?_
  refine (if_pos hn).trans (Quad.value_congr h3 π ?_)
  rintro (v | v) hv
  · rfl
  · exact (upTo_stable π x (by have : c.layer v < c.layer g := hv; omega) (by omega)).symm
/-- Values that meet the equations of all gates are those of the circuit. -/
theorem solves (K : I ⊕ c.Gate → Bit) (hx : ∀ i, K (.inl i) = x i) (h : ∀ g, K (.inr g) = (c.form g).value π K) : K = c.wires π x := by
  have key (n) : ∀ g, c.layer g < n → K (.inr g) = c.wires π x (.inr g) := by
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro g hg
      rw [h, wires_gate hc]
      refine Quad.value_congr (hc g).2.2 π ?_
      rintro (v | v) hv
      · exact hx v
      · exact ih v (by have : c.layer v < c.layer g := hv; omega)
  funext v
  rcases v with v | v
  exacts [hx v, key _ v (Nat.lt_succ_self _)]
end Circuit

namespace Gates
open Wired
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}
  {h : (F.setting C C').Hand} {x : p.Party → F.Index → Vec 6 Fq} {named : F.Values} {r : ℕ}
/-- The run through round `r`. -/
abbrev run (o : F.Order) (L : F.Layout C C') (h : (F.setting C C').Hand) (x : p.Party → F.Index → Vec 6 Fq) (named : F.Values) (r : ℕ) :
    F.Values := (o.program' L).run h x named r
/-- A formed place that has run holds its true reply. -/
theorem run_true {y} (hy : Uses o y) (hc : cls y = .kept ∨ cls y = .fixed ∨ cls y = .covered) (h1 : 1 ≤ o.round y) (hr : o.round y ≤ r) :
    run o L h x named r y = (o.program' L).truth h x (run o L h x named r) y :=
  run_formed _ h x named ((round_uses hy).symm ▸ h1) ((round_uses hy).symm ▸ hr)
    ((formed_iff (by rcases hc with e | e | e <;> rw [e] <;> nofun)).2 ⟨hy, hc⟩)
/-- A note, the terms, or an input in `C⁺` holds the named value. -/
theorem run_named' {y} (hy : Uses o y) (hf : ¬ (o.program' L).Formed y) (h1 : 1 ≤ o.round y) (hr : o.round y ≤ r) :
    run o L h x named r y = named y := run_named _ h x named ((round_uses hy).symm ▸ h1) ((round_uses hy).symm ▸ hr) hf
theorem keptAt_prior {y z : F.Spot} (hy : Uses o y) (hr : o.round y < o.round z) (e : F.Values) :
    keptAt h.t (prior o L z e) y = keptAt h.t e y := by rw [keptAt, keptAt, prior, before_uses hy hr]

/-- **The gates of a nonce.** -/
theorem gate_run (hc : F.nonce.gates.Layered) {a} (ha : o.Has .nonces a) (hr : F.nonce.gates.depth ≤ r) (i) :
    gateBits h.t (run o L h x named r) a i = F.nonce.gates.wires () fun v => gateBits h.t 0 a i (.inl v) := by
  refine Circuit.solves hc () _ _ (fun v => by cases v <;> rfl) fun g => ?_
  have := run_true (L := L) (h := h) (x := x) (named := named) (y := .gate a i g) ha (.inl rfl) (hc g).1 ((hc g).2.1.trans hr)
  rw [truth_gate h x _ ha] at this
  refine (show keptAt h.t _ (.gate a i g) = _ by rw [keptAt, this, add_sub_cancel]).trans (Quad.value_congr (hc g).2.2 () ?_)
  rintro ((_ | v) | v) hv
  exacts [rfl, rfl, keptAt_prior (y := .gate a i v) (z := .gate a i g) ha hv _]
theorem gateBits_prior (hc : F.nonce.gates.Layered) {a} (ha : o.Has .nonces a) {z} (hz : F.nonce.gates.depth < o.round z) (e i) :
    gateBits h.t (prior o L z e) a i = gateBits h.t e a i := funext fun
  | .inl none | .inl (some _) => rfl
  | .inr g => keptAt_prior (y := .gate a i g) ha ((hc g).2.1.trans_lt hz) _
/-- **The gates of a coin.** -/
theorem toss_run (hc : F.kit.toss.Layered) {a} (ha : o.Has .kits a) (hr : F.kit.toss.depth ≤ r) :
    tossBits h.t (run o L h x named r) a = F.kit.toss.wires () fun b => tot h.t (·.1.coin a b) := by
  refine Circuit.solves hc () _ _ (fun _ => rfl) fun g => ?_
  have := run_true (L := L) (h := h) (x := x) (named := named) (y := .toss a g) ha (.inl rfl) (hc g).1 ((hc g).2.1.trans hr)
  rw [truth_toss h x _ ha] at this
  refine (show keptAt h.t _ (.toss a g) = _ by rw [keptAt, this, add_sub_cancel]).trans (Quad.value_congr (hc g).2.2 () ?_)
  rintro (v | v) hv
  exacts [rfl, keptAt_prior (y := .toss a v) (z := .toss a g) ha hv _]
theorem tossBits_prior (hc : F.kit.toss.Layered) {a} (ha : o.Has .kits a) {z} (hz : F.kit.toss.depth < o.round z) (e) :
    tossBits h.t (prior o L z e) a = tossBits h.t e a := funext fun
  | .inl _ => rfl
  | .inr g => keptAt_prior (y := .toss a g) ha ((hc g).2.1.trans_lt hz) _
/-- **The adders of a kit,** on the reply of the difference, the bits `β` and the bits of the coin. -/
theorem add_run (hc : F.kit.toss.Layered) (hc' : F.kit.add.Layered) {a} (ha : o.Has .kits a) (hr : max F.kit.toss.depth 2 + F.kit.add.depth ≤ r) :
    addBits h.t (run o L h x named r) a = F.kit.add.wires (run o L h x named r (.difference a))
      (Sum.elim (fun b => parity (tot h.t (·.1.beta a b))) (F.kit.coinBits fun b => tot h.t (·.1.coin a b))) := by
  refine Circuit.solves hc' _ _ _ (fun v => ?_) fun g => ?_
  · rcases v with b | b
    · rfl
    · exact congrArg ((F.kit.coinBit b).value ()) (toss_run hc ha (by omega))
  have h1 := (hc' g).1; have h2 := (hc' g).2.1
  have := run_true (L := L) (h := h) (x := x) (named := named) (r := r) (y := .add a g) ha (.inl rfl)
    (show 1 ≤ max _ 2 + _ by omega) (show max _ 2 + _ ≤ r by omega)
  rw [truth_add h x _ ha, prior, before_uses (x := .difference a) (r := o.round (.add a g)) ha (show 2 < max _ 2 + _ by omega)] at this
  refine (show keptAt h.t _ (.add a g) = _ by rw [keptAt, this, add_sub_cancel]).trans (Quad.value_congr (hc' g).2.2 _ ?_)
  rintro ((v | v) | v) hv
  · rfl
  · exact congrArg ((F.kit.coinBit v).value ()) (tossBits_prior (z := .add a g) hc ha (show _ < max _ 2 + _ by omega) _)
  · exact keptAt_prior (y := .add a v) (z := .add a g) ha (Nat.add_lt_add_left hv _) _
theorem inputBit_before {c : F.Column} (hc : o.New c.1 (F.home c.2.1)) {n} (hn : 1 < n) (e i) :
    inputBit o h.t ((o.program' L).before n e) c i = inputBit o h.t e c i := by
  rw [inputBit, inputBit, before_uses (x := .input c i) hc hn]
/-- **The adders of a new group,** on the bits that the dealers have entered. -/
theorem make_run (hc : F.core.make.Layered) {a g} (ha : o.New a (F.home g)) (hr : 1 + F.core.make.depth ≤ r) :
    makeBits o h.t (run o L h x named r) a g = F.core.make.wires () fun y => inputBit o h.t (run o L h x named r) (a, g, y.1) y.2 := by
  refine Circuit.solves hc () _ _ (fun _ => rfl) fun y => ?_
  have h1 := (hc y).1; have h2 := (hc y).2.1
  have := run_true (L := L) (h := h) (x := x) (named := named) (r := r) (y := .make a g y) ha (.inl rfl)
    (show 1 ≤ 1 + _ by omega) (show 1 + _ ≤ r by omega)
  rw [truth_make h x _ ha] at this
  refine (show keptAt h.t _ (.make a g y) = _ by rw [keptAt, this, add_sub_cancel]).trans (Quad.value_congr (hc y).2.2 () ?_)
  rintro (v | v) hv
  · exact inputBit_before (c := (a, g, v.1)) ha (show 1 < 1 + _ by omega) _ _
  · exact keptAt_prior (y := .make a g v) (z := .make a g y) ha (Nat.add_lt_add_left hv _) _
theorem makeBits_prior (hc : F.core.make.Layered) {a g} (ha : o.New a (F.home g)) {z} (hz : 1 + F.core.make.depth < o.round z) (e) :
    makeBits o h.t (prior o L z e) a g = makeBits o h.t e a g := funext fun
  | .inl v => inputBit_before (c := (a, g, v.1)) ha (by omega) _ _
  | .inr y => keptAt_prior (y := .make a g y) ha ((Nat.add_le_add_left (hc y).2.1 1).trans_lt hz) _
/-- **The gates against `J`,** on the kept bits and the dithers. -/
theorem carry_run (hc : F.core.make.Layered) (hc' : F.core.carry.Layered) (home : ∀ i, p.slot i = F.home (F.e.seat i).1)
    (hV : ∀ c, h.car .bit c ∈ (F.kind .bit).W) {a} (ha : o.Has .attempts a) (hr : o.ready + F.core.carry.depth ≤ r) (i) :
    carryBits o h.t (run o L h x named r) h.car a i = F.core.carry.wires (reply a (run o L h x named r) i)
      (Sum.elim (keptBit o h.t (run o L h x named r) h.car a i) fun y => part h.t (F.holder o.crew i y.1) (·.1.dither a y.1 i y.2)) := by
  refine Circuit.solves hc' _ _ _ (fun v => by cases v <;> rfl) fun g => ?_
  have h1 := (hc' g).1; have h2 := (hc' g).2.1
  have := run_true (L := L) (h := h) (x := x) (named := named) (r := r) (y := .carry a i g) ha (.inl rfl)
    (show 1 ≤ o.ready + _ by omega) (show o.ready + _ ≤ r by omega)
  have h3 := sends_le_ready (o := o)
  rw [truth_carry h x _ hV ha, reply, prior, before_uses (x := .terms a) (r := o.round (.carry a i g)) ha (show o.sends < o.ready + _ by omega)] at this
  refine (show keptAt h.t _ (.carry a i g) = _ from (congrArg (_ + ·) this).trans (add_sub_cancel _ _)).trans (Quad.value_congr (hc' g).2.2 _ ?_)
  rintro ((v | v) | v) hv
  · change keptBit o h.t _ h.car a i v = keptBit o h.t _ h.car a i v
    unfold keptBit
    split_ifs with n
    · exact congrArg _ (makeBits_prior (z := .carry a i g) hc (home i ▸ n) (show 1 + _ < o.ready + _ by have := make_le_ready n; omega) _)
    · rfl
  · rfl
  · exact keptAt_prior (y := .carry a i v) (z := .carry a i g) ha (Nat.add_lt_add_left hv _) _
/-- **Inputs.** An honest dealer outside `C⁺` has entered the spelling of its residue, and the others what was named. -/
theorem input_run {c : F.Column} (hc : o.New c.1 (F.home c.2.1)) (hr : 1 ≤ r) (i) : inputBit o h.t (run o L h x named r) c i =
    if o.dealer c ∈ C'.1 then part h.t (o.dealer c) (·.2 (.input c i)) + named (.input c i)
    else spell (larger (part h.t (o.dealer c) (·.1.xi c))) i := by
  rw [inputBit]
  split_ifs with hd
  · rw [run_named' (y := .input c i) hc (fun f => (formed_input.1 f).2 hd) le_rfl hr]
  · have := run_formed (o.program' L) h x named (p := .input c i) (r := r) (round_uses (x := .input c i) hc).ge
      ((round_uses (x := .input c i) hc).trans_le hr) (formed_input.2 ⟨hc, hd⟩)
    rw [truth_inputAt h x _ hc] at this
    rw [run, this, add_sub_cancel]
end Gates

end MoulinCores.Run
