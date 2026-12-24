import ExactSeeds.Proof.BatchLate
import ExactSeeds.Proof.BatchHands
import Common.Tools.Norm
/-! # The wires that a batch leaves, from the functionality and from the circuits -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function Common ExactSeeds.Protocol ExactSeeds.Batch

section Put
variable {N : ℕ} {ρ : Rule} (σ : Slots) (A : Mat) (h : Held ρ) (b : ℕ) (r : BatchReq N)
def here {α : Type} (new : ℕ → α) (old : Name → α) : Name → α := fun x => if x.1 = b then new x.2 else old x
variable (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ)
/-- The nonces of the attempts, once the new parts are held. -/
def noncesOf (i : ℕ) : Vec 5 ℤ :=
  if i < r.attempts.length then join (here b k h.kept (here b (r.attempts.getD · default) h.parts (b, i)).1)
    (here b f h.fresh (here b (r.attempts.getD · default) h.parts (b, i)).2) else 0
/-- The slots of the functionality. -/
def slotsOf (m : Made) (ω : ρ.Coins) (ζ : ℕ → PerSlot Fp) (i : ℕ) : PerSlot Slot
  | .low, j => slotOf σ.low 64 (spotsW (A.app (modq (m.nonces i)))) j (ζ i .low j) (ρ.place ω i .low j, ρ.number ω ζ i .low j)
  | .kept, j => slotOf σ.kept 32 (spotsY (m.kept i)) j (ζ i .kept j) (ρ.place ω i .kept j, ρ.number ω ζ i .kept j)
  | .fresh, j => slotOf σ.fresh 32 (spotsY (m.fresh i)) j (ζ i .fresh j) (ρ.place ω i .fresh j, ρ.number ω ζ i .fresh j)
/-- The wires after the batch. -/
def put (named : ℕ → Vec 6 ℤ) (g : ℕ → Gate) (ω : ρ.Coins) (ζ : ℕ → PerSlot Fp) : Held ρ where
  kept := here b k h.kept
  fresh := here b f h.fresh
  gate := here b (fun i p => (g i p).val + named i p) h.gate
  parts := here b (r.attempts.getD · default) h.parts
  slot := here b (slotsOf σ A ⟨k, f, noncesOf h b r k f, g⟩ ω ζ) h.slot
  spoils := update h.spoils b (some (⟨k, f, noncesOf h b r k f, g⟩, ζ, ω))
theorem held_ext {x y : Held ρ} (a : x.kept = y.kept) (b : x.fresh = y.fresh) (c : x.gate = y.gate) (d : x.parts = y.parts)
    (e : x.slot = y.slot) (f : x.spoils = y.spoils) : x = y := by
  cases x; cases y; congr
theorem true_go {Q : Type} {R : Q → Type} (s : Pair) (z : ρ.Z) (named : ℕ → Vec 6 ℤ) :
    (trueValues (Q := Q) (R := R) N ρ σ A s).go b r z named h =
      several r.kept (nonce 3) 0 >>= fun k => several r.fresh (nonce 2) 0 >>= fun f => several r.gates (unif Gate) 0 >>= fun g =>
        sample (ρ.coins z ⟨k, f, noncesOf h b r k f, g⟩) >>= fun ω => masks σ r >>= fun ζ =>
          pure (put σ A h b r k f named g ω ζ) := by
  simp only [trueValues]
  refine congrArg _ (funext fun k => congrArg _ (funext fun f => congrArg _ (funext fun g => congrArg _ (funext fun ω =>
    congrArg _ (funext fun ζ => congrArg _ (held_ext rfl rfl rfl rfl (funext fun x => ?_) rfl))))))
  refine if_congr Iff.rfl ?_ rfl
  funext P j
  cases P <;> rfl
theorem nonces_eq {i : ℕ} (hi : i < r.attempts.length) : noncesOf h b r k f i =
    join (here b k h.kept (r.attempts.getD i default).1) (here b f h.fresh (r.attempts.getD i default).2) := by
  simp only [noncesOf, if_pos hi, here, if_true]
theorem carried_nonces : carried b r (noncesOf h b r k f) = carried b r (heldParts h r) := by
  funext a t
  unfold carried
  refine if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl
  rw [nonces_eq h b r k f c.1]
  have := c.2
  unfold heldParts join here
  split_ifs at this ⊢ <;> first | rfl | contradiction
end Put

variable {N : ℕ} {G : Program N} {Δ : Dealing G}
/-- New parts from the circuits where they give output, and spare parts elsewhere. -/
def mixed {α : Type} (z : Note Δ) (P : Part) (new spare : ℕ → α) (i : ℕ) : α := if z.Gives P i then new i else spare i
theorem centred_eq {n : ℕ} {w : Vec n Fq} {y : Vec n ℤ} (h : ∀ t, w t = y t ∧ -524287 ≤ y t ∧ y t ≤ 524288) : centred w = y := by
  rw [show w = modq y from funext fun t => (h t).1]
  refine centred_modq _ (size_le_iff.2 fun t => ?_)
  have := (h t).2
  have : q / 2 = 4190208 := by norm_num [q]
  omega
section Circuit
variable (hG : G.Sound) {z : Note Δ} {h : Held Δ.rule} {ξ : Residues} {κ : Δ.Rest}
  (done : (∀ F, z.Has F) → (∀ F, (z.run (heldParts h z.r) ξ κ).True F) ∧ (z.run (heldParts h z.r) ξ κ).opened = z.seen)
theorem nonce_mixed (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) {a : ℕ} (ha : z.Gives .low a) :
    noncesOf h z.b z.r (mixed z .kept (z.run (heldParts h z.r) ξ κ).kept k) (mixed z .fresh (z.run (heldParts h z.r) ξ κ).fresh f) a =
      (z.run (heldParts h z.r) ξ κ).nonce a := by
  have hi : a < z.r.attempts.length := ha.2.1.1
  have := ha.2.2 rfl
  rw [nonces_eq _ _ _ _ _ hi]
  funext t
  simp only [join, here, mixed, Run.nonce, Run.whole, Note.run, Note.start, carried, heldParts]
  by_cases c : t.val < 768
  · by_cases c' : (z.r.attempts.getD a default).1.1 = z.b
    · simp only [c, c', dif_pos, if_true, if_pos (show z.Gives .kept _ from ⟨ha.1, this.1 c', nofun⟩)]; rfl
    · simp only [c, c', dif_pos, if_true, if_false, hi, true_and, ne_eq, not_false_eq_true]
  · by_cases c' : (z.r.attempts.getD a default).2.1 = z.b
    · simp only [c, c', dif_neg, not_false_eq_true, if_true, if_false,
        if_pos (show z.Gives .fresh _ from ⟨ha.1, this.2 c', nofun⟩)]; rfl
    · simp only [c, c', dif_neg, if_true, if_false, hi, true_and, ne_eq, not_false_eq_true]
include hG done in
theorem circuit_go {Q : Type} {R : Q → Type} (s : Pair) (o : Opened) (w1 : Name → Option Tops) {v : Hid Δ}
    (hv : v z.b = some (ξ, κ)) (small : G.f ≤ 255) (far : ∀ i, z.r.gates ≤ i → ξ.hidden i = 0) :
    (circuitValues (Q := Q) (R := R) Δ z.A s).go z.b z.r (z, o) (Δ.known z.pieces).named (h, w1, v) =
      several z.r.kept (nonce 3) 0 >>= fun k' => several z.r.fresh (nonce 2) 0 >>= fun f' =>
        let k := mixed z .kept (z.run (heldParts h z.r) ξ κ).kept k'
        let f := mixed z .fresh (z.run (heldParts h z.r) ξ κ).fresh f'
        pure (put G.slots z.A h z.b z.r k f (Δ.known z.pieces).named ξ.hidden
            (z, ⟨k, f, noncesOf h z.b z.r k f, ξ.hidden⟩, { ξ with mask := 0 }, κ) ξ.mask,
          here z.b (fun a => if z.Gives .low a then some (tops (z.A.app (modq (noncesOf h z.b z.r k f a)))) else none) w1, v) := by
  simp only [circuitValues, hv, Option.elim_some]
  refine congrArg _ (funext fun k' => congrArg _ (funext fun f' => congrArg _ ?_))
  generalize hx : z.run (heldParts h z.r) ξ κ = x
  have H (d : ∀ F, z.Has F) := hands N G x hG (hx ▸ (done d).1)
  have gives {P i} (c : z.Gives P i) : x.opened.Gives G x.b x.r P i := by rw [← hx, (done c.1).2]; exact c.2
  have ek : (fun i => if z.Gives .kept i then centred fun t => x.part x.wire .kept i t else k' i) = mixed z .kept x.kept k' :=
    funext fun i => if_ctx_congr Iff.rfl (fun c => centred_eq ((H c.1).1 i (gives c)).2) fun _ => rfl
  have ef : (fun i => if z.Gives .fresh i then centred fun t => x.part x.wire .fresh i t else f' i) = mixed z .fresh x.fresh f' :=
    funext fun i => if_ctx_congr Iff.rfl (fun c => centred_eq ((H c.1).2.1 i (gives c)).2) fun _ => rfl
  have en {a} (c : z.Gives .low a) : noncesOf h z.b z.r (mixed z .kept x.kept k') (mixed z .fresh x.fresh f') a = x.nonce a :=
    hx ▸ nonce_mixed k' f' c
  have er : z.run (noncesOf h z.b z.r (mixed z .kept x.kept k') (mixed z .fresh x.fresh f')) ξ κ = x := by
    rw [← hx, Note.run, Note.run, Note.start, Note.start, carried_nonces]
  simp only [congrFun ek, congrFun ef]
  refine congrArg₂ (·, ·, v) ?_ ?_
  · refine held_ext rfl rfl (funext fun y => ?_) rfl (funext fun y => ?_) rfl
    · refine if_congr Iff.rfl (funext fun p => ?_) rfl
      split_ifs with c
      · have := named_range (Δ.known z.pieces) y.2 p
        have := (ξ.hidden y.2 p).2
        rw [gate_eq x (hx ▸ c), ZMod.val_intCast, ← hx]
        refine Int.emod_eq_of_lt ?_ ?_ <;> simp only [Note.run, Note.start, q] <;> omega
      · rw [far _ (not_lt.1 c)]; simp
    · refine if_congr Iff.rfl (funext fun P => funext fun j => ?_) rfl
      by_cases c : z.Gives P y.2 ∧ j < (G.lay P).slots
      · refine (if_pos c).trans ?_
        have e := c.1
        have xA : x.A = z.A := hx ▸ rfl
        have xξ : x.ξ = ξ := hx ▸ rfl
        cases P
        · rw [(((H e.1).2.2.1 _ (gives e)).1 j c.2).2, ← en e, xA, xξ]
          conv_lhs => enter [6, 2, 2]; rw [← er]
          generalize noncesOf h z.b z.r (mixed z .kept x.kept k') (mixed z .fresh x.fresh f') = m
          simp only [slotsOf, Dealing.rule]
          generalize z.A.app (modq (m y.2)) = w
          have : univ.filter (fun t => (spotsW w t).1 ≠ .far) = univ.filter fun t => kindW (w t) ≠ .far :=
            filter_congr fun _ _ => by simp only [spotsW]
          rw [this]
          rfl
        · rw [(((H e.1).1 _ (gives e)).1 j c.2).2, show x.kept y.2 = mixed z .kept x.kept k' y.2 from (if_pos e).symm, xξ]
          conv_lhs => enter [6, 2, 2]; rw [← er]
          rfl
        · rw [(((H e.1).2.1 _ (gives e)).1 j c.2).2, show x.fresh y.2 = mixed z .fresh x.fresh f' y.2 from (if_pos e).symm, xξ]
          conv_lhs => enter [6, 2, 2]; rw [← er]
          rfl
      · refine (if_neg c).trans ?_
        cases P <;> rfl
  · funext y
    refine if_congr Iff.rfl (if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl) rfl
    rw [((H c.1).2.2.1 _ (gives c)).2.2, en c, ← hx]; rfl
end Circuit
end ExactSeeds.Proof.Batch
