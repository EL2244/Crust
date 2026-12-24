import Refine.MoulinMajorityFull.Proof.ClassDist
import Refine.MoulinMajorityFull.Proof.PackedDealBlocks
import Refine.MoulinMajorityFull.Proof.PackedRunNext
import Refine.MoulinMajorityFull.Proof.PackedRunSend
open Refine.MoulinMajorityFull.Packed MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

omit X in
theorem sizes_spec (ht : Ok C.t) {n x s γ fl mw ms} (h : Stage C n x s γ fl mw ms) : packed.prepare.Flow.sizes fl
    ⦃ z => z.1.val = C.t.slots ∧ z.2.1.val = polysPerUnit C.t ∧ z.2.2.val = C.t.candidates ⦄ := by
  have F := ht.facts
  have hk := h.pk.layout.k
  have := F.k2
  unfold packed.prepare.Flow.sizes
  step as ⟨c, hc⟩
  refine spec_bind (Audit.candidates_spec _ _ (h.attempts ▸ F.K32)) fun d hd => (spec_ok _).2 ⟨hk, ?_, ?_⟩
  · rw [hc, hk]; unfold ntt.N; rfl
  · rw [hd, h.attempts, Task.candidates, F.audits]; rfl

omit X in
theorem fits_step {m m₁ m₂ : Prog} {K : ℕ} (f : m.Fits (K + 2 ^ 26)) (g : m.Grows m₁ (2 ^ 25)) (a : m₂.wires ≤ m₁.wires + 2 ^ 24)
    (b : m₂.lists.length ≤ m₁.lists.length + 2 ^ 24) : m₂.settle.Fits (K + 2 ^ 24) := by
  have := g.wires.2; have := g.lists.2; have := f.1; have := f.2
  exact ⟨lt_of_le_of_lt (show m₂.wires + _ ≤ _ by linarith) f.1, lt_of_le_of_lt (show m₂.lists.length + _ ≤ _ by linarith) f.2⟩
def Next (C : Setting G Self S) (n : ℕ) (s : S) (γ : ℕ → Broadcast G) (fl : packed.prepare.Flow) (c : packed.program.Packed) (mw₁ ms₁ : Prog)
    (d : link.received.Received × Usize) (z : Self × packed.program.Packed) (r : Broadcast G) (s' : S) : Prop := ∃ ms',
  Stage C (n + 1) z.1 s' (update γ n r) { fl with packed := z.2 } (nextW C (C.V s') (γ 3) n mw₁) ms'.settle ∧
  Flew C n γ s c mw₁ ms₁ r s' z.2 ms' ∧ ms'.settle.Fits ((13 - (n + 1)) * 2 ^ 26 + 2 ^ 24) ∧ d.2.val = giveAt n + 1 ∧
  LandsAt C.party C.t C.i C.R n d.1 r (C.p.own s) (C.p.own s') s'

theorem send_next (hC : C.Ok) {n : ℕ} (h5 : 5 ≤ n) (h10 : n ≤ 10) {x s γ fl mw ms} (h : Stage C n x s γ fl mw ms)
    {c : packed.program.Packed} {mw₁ ms₁ : Prog} (hb : Built C.t n mw ms mw₁ ms₁)
    (hc : Packed.Is c C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s)) γ n mw₁ ms₁)
    (hB : Boardable c C.t C.party (C.V s) γ n mw₁) (hr : c.reads = fl.packed.reads)
    (hl : ∀ e ∈ c.named.val.drop c.next.val, e.2.1.covers.val.length = 44 * polysPerUnit C.t ∧
      ∃ b < C.t.attempts / 4, e.1.val = placesTo C.t n + 44 * polysPerUnit C.t * b) (hwait : n ≠ 7 → ∀ w, ms₁.wait w = false)
    (hseven : n = 7 → ms₁.boarding (ms₁.path 0) = (crossRelations C.t (γ 3)).map (onPoints (MoulinMajority.read (C.V s))))
    {more : alloc.vec.Vec wire.Field} {data : alloc.vec.Vec (alloc.vec.Vec U8)}
    (hmore : List.Forall₂ (FieldIs C.t (n - 1) (decide (n = 3))) more.val (further C.t n))
    (hthin : ∀ f ∈ more.val, Thin f)
    (hdata : Rust.owned data.val = (further C.t n).map
      (entryAt C.party C.t C.i C.A C.R s ((sentAt C.t γ C.i n).body (C.p.own s)))) {b : Bool} (eb : b = decide (n = 7)) :
    Meets X.toTables (fun z : Self × packed.program.Packed => C.line z.1) endKind
      (packed.prepare.exchange_packed C.run x c fl.ground true more data b)
      ((sendOn C.p true (sentAt C.t γ C.i n)).run s) (C.line x) fun r z w => ∃ d y, r = .Ok d ∧ w.1 = .done y ∧
        Next C n s γ fl c mw₁ ms₁ d z y.1 w.2 := by
  have R := h.rests.room
  have big : 2 ^ 25 + 2 ^ 24 ≤ (13 - n) * 2 ^ 26 := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega : 0 < 13 - n))
  have k25 : n * 2 ^ 25 ≤ 10 * 2 ^ 25 := Nat.mul_le_mul_right _ h10
  have m := send_meets hC (by omega) (by omega) h.stage h.r3 hc hB h.ground
    (fun e he _ => (hl e he).1 ▸ Dvd.intro_left _ rfl) (fun e6 e he => by obtain ⟨l, b, hb, p⟩ := hl e he; exact ⟨b, hb, e6 ▸ p, l⟩)
    (by omega) (hr ▸ h.rests.reads) ⟨(R.1.mono big).after hb.wide.1, (R.2.1.mono big).after hb.summed.1, by
      have := hb.summed.2.1; have := R.2.2.2.2.2; omega⟩ hwait (fun e7 => by
      have S := h.rests.summed
      subst e7
      have g := hb.summed.1.same
      exact ⟨by rw [g.2.2.2.1, S.2.1, S.1]; rfl, by rw [g.2.2.2.2, ← List.length_eq_zero_iff, S.2.2.1, S.1]; rfl, hb.summed.2.2.2.2.1,
        hseven rfl⟩) hmore hthin hdata
  rw [decide_eq_true (show n ≠ 11 by omega), decide_eq_true (show n ≠ 4 by omega), ← eb] at m
  refine meets_weaken m (fun _ _ h => h) ?_
  rintro _ z w ⟨d, y, rfl, e, h1, h2, h3, ms', hf⟩
  rw [if_neg (by omega)] at h2
  have dy := h.dy
  rw [← hf.views.dy (by omega)] at dy
  have st := h.next hC (by omega) hb hB hf h2 (by omega) (fun e7 => (h3.seven e7).1) (dy := fl.dy) (by simpa [show n ≠ 3 by omega] using dy)
  rw [update_of_ne (by omega)] at st
  refine ⟨d, y, rfl, e, ms', st, hf, ?_, h1, h3⟩
  have g := hf.grows.1
  have l : (landS C.t n y.1 ms₁).wires = ms₁.wires ∧ (landS C.t n y.1 ms₁).lists = ms₁.lists := by unfold landS; split <;> exact ⟨rfl, rfl⟩
  have f0 := R.2.1
  rw [show 13 - n = 13 - (n + 1) + 1 by omega, Nat.succ_mul] at f0
  exact fits_step f0 hb.summed.1 (l.1 ▸ g.wires.2) (l.2 ▸ g.lists.2)

omit X in
theorem Stage.summed {n x s γ fl mw ms} (h : Stage C n x s γ fl mw ms) {p ms' k} (a : Circ.Added (ptsS C.t (C.V s)) fl.packed.summed ms p ms' k)
    (fit : ms.Fits ((13 - n) * 2 ^ 26 + k)) (hk : ms'.kept = ms.kept) (hw : ∀ w, ms'.wait w = false) :
    Stage C n x s γ { fl with packed := { fl.packed with summed := p } } mw ms' :=
  have R := h.rests
  have g := a.adds.grows
  { h with
    pk := h.pk.withSummed a.is (.of_grows g) a.adds.fine
    rests := { R with
      ready := ⟨R.ready.1, hw⟩
      room := ⟨R.room.1, (Nat.add_comm .. ▸ fit).after g, R.room.2.2.1, a.adds.quiet.products ▸ R.room.2.2.2.1, R.room.2.2.2.2.1,
        hk ▸ R.room.2.2.2.2.2⟩
      summed := by rw [a.adds.quiet.count, g.same.2.2.2.1, g.same.2.2.2.2, a.adds.quiet.2]; exact R.summed }
    m := h.m.grows g }
omit X in
theorem Stage.still {n x s γ fl mw ms} (h : Stage C n x s γ fl mw ms) (h7 : n ≠ 7) :
    ms.Grows ms (2 ^ 25) ∧ ms.kept.length ≤ ms.kept.length + 2 ^ 24 ∧ ms.products ≤ 2 ^ 24 ∧ ms.taken false = 0 ∧
    ms.count = (if 7 ≤ n then 256 * C.t.attempts else 0) ∧ ms.taken true = 2816 + if 7 ≤ n then 256 * C.t.attempts else 0 := by
  have S := h.rests.summed
  have e : (8 ≤ n) = (7 ≤ n) := propext (by omega)
  simp only [e] at S
  exact ⟨.refl _ _, by omega, h.rests.room.2.2.2.1, S.2.2.2.1, S.1, S.2.2.2.2⟩
end Refine.MoulinMajorityFull.PackedRun
