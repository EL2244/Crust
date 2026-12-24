import Refine.MoulinMajorityFull.Proof.PackedRunLand
open Refine.MoulinMajorityFull.Packed MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

structure Built (t : MoulinMajority.Task G) (n : ℕ) (mw ms mw' ms' : Prog) : Prop where
  wide : mw.Grows mw' (2 ^ 25) ∧ mw'.taken false = start t (min (n + 1) 11) ∧ mw'.taken true = 0 ∧
    mw'.products ≤ mw.products + 2 ^ 24 ∧ (n ≤ 5 → mw'.kept = [])
  summed : ms.Grows ms' (2 ^ 25) ∧ ms'.kept.length ≤ ms.kept.length + 2 ^ 24 ∧ ms'.products ≤ 2 ^ 24 ∧ ms'.taken false = 0 ∧
    ms'.count = (if 7 ≤ n then 256 * t.attempts else 0) ∧ ms'.taken true = 2816 + if 7 ≤ n then 256 * t.attempts else 0

omit X in
theorem has_next {V' : Dealt} {r : Broadcast G} {n k : ℕ} {mw : Prog} {v : Wv} {f : Ys → ℕ → Moulin.Fp} (h : mw.Has v k f) :
    (nextW C V' r n mw).Has v k fun ys => f ((nextW C V' r n mw).path ys) := by
  have : (landW C.t C.party V' r n mw).Has v k f := by
    unfold landW
    dsimp only
    split
    · exact ⟨h.len, h.listed, fun i hi => ⟨(h.val i hi).1.trans_le (Nat.le_add_right _ _), fun ys =>
        (if_neg fun e => absurd (h.val i hi).1 (Nat.not_lt.2 e.1)).trans ((h.val i hi).2 ys)⟩⟩
    · exact h.land _
  exact this.settle
omit X in
theorem nextW_keeps {V' : Dealt} {r : Broadcast G} {n : ℕ} {mw : Prog} : let m := nextW C V' r n mw
    m.claims = mw.claims ∧ m.taken = mw.taken ∧ m.lists = mw.lists ∧ m.kept = mw.kept ∧ m.wires ≤ mw.wires + roots C.t ∧
    ∀ w, m.wait w = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, landW_ready⟩ <;> unfold nextW landW <;> dsimp only <;> split <;>
    first | rfl | exact le_rfl | exact Nat.le_add_right _ _
theorem Stage.next (hC : C.Ok) {n : ℕ} {x x' : Self} {s s' : S} {γ : ℕ → Broadcast G} {fl : packed.prepare.Flow} {mw ms mw₁ ms₁ ms' : Prog}
    {c c' : packed.program.Packed} {r : Broadcast G} {dy : alloc.vec.Vec field.Fq} (h : Stage C n x s γ fl mw ms) (h11 : n ≤ 11)
    (hb : Built C.t n mw ms mw₁ ms₁) (hB : Boardable c C.t C.party (C.V s) γ n mw₁)
    (hf : Flew C n γ s c mw₁ ms₁ r s' c' ms') (hx : C.At (n + 1) x' s')
    (h3 : n = 3 → r = C.R.r3 s' ∧ Packed.Test C.t (update γ n r) 3) (h7 : n = 7 → r.word = C.R.word s')
    (hdy : Tab IsQ dy.val (if C.party = true then 0 else 2816 * C.t.candidates) (C.R.dy s')) :
    Stage C (n + 1) x' s' (update γ n r) { fl with packed := c', dy := dy }
      (nextW C (C.V s') (update γ n r 3) n mw₁) ms'.settle := by
  have ht := hC.task
  have n3 := h.pk.round.1
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := nextW_keeps (C := C) (V' := C.V s') (r := update γ n r 3) (n := n) (mw := mw₁)
  obtain ⟨⟨w1, w2⟩, w3, w4, w5, w6⟩ := h.rests.room
  obtain ⟨g1, g2, g3, g4⟩ := hf.grows
  obtain ⟨a1, a2, a3, a4, a5⟩ := hb.wide
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb.summed
  have rt : roots C.t ≤ 2 ^ 22 := by have := (shown_le ht le_rfl (by omega : 3 ≤ 11)).1; rwa [shown_3] at this
  have step : placesTo C.t (n + 1) = placesTo C.t n + openedIn C.t n := Finset.sum_Ico_succ_top n3 _
  have lS : (landS C.t n r ms₁).wires = ms₁.wires ∧ (landS C.t n r ms₁).lists = ms₁.lists ∧ (landS C.t n r ms₁).claims = ms₁.claims ∧
      (landS C.t n r ms₁).taken = ms₁.taken ∧ Packed.Keeps ms₁ (landS C.t n r ms₁) := by
    unfold landS; split
    exacts [⟨rfl, rfl, rfl, rfl, .land _ _⟩, ⟨rfl, rfl, rfl, rfl, .of_grows (.refl _ 0)⟩]
  have cS : ms'.count = ms₁.count := by rw [Prog.count, g2.1, lS.2.2.1]; rfl
  have e13 : (13 - n) * 2 ^ 26 = (13 - (n + 1)) * 2 ^ 26 + 2 ^ 26 := by rw [show 13 - n = 13 - (n + 1) + 1 by omega, Nat.add_mul, one_mul]
  have same (e : ℕ) (he : e ≠ n) : update γ n r e = γ e := update_of_ne he _ _
  have lands : ms'.landed = ms'.count ∧ ms'.values.length = ms'.count := by
    obtain ⟨s1, s2, s3, -⟩ := h.rests.summed
    rw [g1.same.2.2.2.1, g1.same.2.2.2.2, cS, b5]
    unfold landS
    split
    · next h7 => subst h7; exact ⟨b5, by
        have : ms₁.values = [] := by rw [b1.same.2.2.2.2, ← List.length_eq_zero_iff, s3, s1]; rfl
        simp [Prog.land, this]⟩
    · rw [b1.same.2.2.2.1, b1.same.2.2.2.2, s2, s3, s1]; constructor <;> exact if_congr (by omega) rfl rfl
  refine ⟨hx, hf.pk, ⟨fun _ => hf.named.2, hf.reads, ?_, ?_, ⟨k6, g3⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, fun e => ?_, ?_⟩, ?_⟩, fun _ => ?_,
    fun e => ?_, ?_, ?_, h.attempts, ?_, ?_, ?_, ?_⟩
  · rw [Prog.count, k1, max_eq_left (by omega), step]; exact hB.count.trans (by rw [a1.same.2.2.2.1, h.pk.places.2.1])
  · rw [k2, max_eq_left (by omega)]; exact ⟨a2, a3⟩
  · have := a1.wires.2; omega
  · rw [k3]; have := a1.lists.2; omega
  · have := g1.wires.2; have := b1.wires.2; have := w3.1; show ms'.wires + _ < _; omega
  · have := g1.lists.2; have := b1.lists.2; have := w3.2; rw [lS.2.1] at *; show ms'.lists.length + _ < _; omega
  · rw [Prog.products, k1, Nat.add_mul]; exact a4.trans (by omega)
  · show ms'.products ≤ _
    rw [Prog.products, g2.1, lS.2.2.1]; exact b3
  · rw [k4]; exact a5 (by omega)
  · show ms'.kept.length ≤ _
    have := w6.2; rw [Nat.add_mul]; omega
  · refine ⟨cS.trans (b5.trans (if_congr (by omega) rfl rfl)), lands.1, lands.2, ?_, ?_⟩
    · show ms'.taken false = _
      rw [g2.2, lS.2.2.2.1, b4]
    · show ms'.taken true = _
      rw [g2.2, lS.2.2.2.1, b6]; exact congrArg _ (if_congr (by omega) rfl rfl)
  · by_cases e : n = 3
    · exact ⟨by rw [e, update_self]; exact (h3 e).1, (h3 e).2⟩
    · have := h.r3 (by omega)
      exact ⟨by rw [same 3 (Ne.symm e), hf.views.r3 e]; exact this.1, by rw [test_three, same 3 (Ne.symm e)]; exact this.2⟩
  · by_cases e7 : n = 7
    · rw [e7, update_self]; exact h7 e7
    · rw [same 7 (Ne.symm e7), hf.views.word e7]; exact h.word (by omega)
  · rw [hf.views.told (by omega)]; exact h.ground
  · exact ⟨h.on.1, h.on.2.1, by rw [hf.views.sid]; exact h.on.2.2.1, by rw [hf.views.nu (by omega)]; exact h.on.2.2.2⟩
  · exact h.cx.congr fun j hj => by rw [hf.cx j (by split at hj <;> omega)]
  · exact h.mq.congr fun j hj => by rw [hf.cx j (by split at hj <;> omega)]
  · refine ⟨h.m.plain, ((((h.m.has.grows b1).stays lS.2.2.2.2).grows g1).settle).congr fun _ g hg => ?_, fun ⟨i, _, e⟩ => ?_⟩
    · have low : (count C.t true).1 ≤ place C.t true n := place_three.ge.trans (place_le_of n3)
      have : (count C.t true).1 = rest C.t true + 2856 + 256 * C.t.attempts + 16 * (plan C.t).k1 + 16 * (plan C.t).k2 := rfl
      exact (hf.agrees true (rest C.t true + g) (by omega)).symm
    · rw [show ms'.settle.wait = ms'.wait from rfl, g3] at e; cases e
  · rwa [if_congr (show C.party = true ∨ n + 1 = 3 ↔ C.party = true from ⟨fun e => e.resolve_right (by omega), .inl⟩) rfl rfl]
end Refine.MoulinMajorityFull.PackedRun
