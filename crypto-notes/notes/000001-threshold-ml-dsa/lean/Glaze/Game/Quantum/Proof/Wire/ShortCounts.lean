import Glaze.Game.Quantum.Statement.ShortCounts
import Glaze.Game.Quantum.Proof.Wire.ShortEnd
import Glaze.Game.Quantum.Proof.Joined.Summed
/-! # Counts pass on along a route of two calls -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Classical Function JointTest _root_.Quantum OnEngine Raising
open MoulinUnaided.EngineWire (Suite)
open Sess (row_sizes)
namespace Short

section
variable {Q Q' Z Z₀ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type} {S : Regs} {ρ : (x : Q) → Prog Q' R' (R x)}
theorem plain_on {o : Q → Bool} {o' : Q' → Bool} {j : ℕ} (u : ∀ x, o x → Law.Plain o' (ρ x) j) {p : Prog Q R β} {k : ℕ} (h : Law.Plain o p k) :
    Law.Plain o' (p.via ρ) (k * j) := by
  induction p generalizing k with
  | ret a => trivial
  | draw l f ih => exact h.elim
  | ask x f ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.2.1.ne'
    exact ((u x h.1).bind fun y => ih y (h.2.2 y)).mono (by simp [Nat.succ_mul, Nat.add_comm])
theorem calls_on {c : Q → Bool} {c' : Q' → Bool} {w : ℕ} (u : ∀ x, Law.Calls c' (ρ x) (w * (c x).toNat)) {p : Prog Q R β} {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls c' (p.via ρ) (w * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    exact Law.calls_bind.2 (Law.spends_of_calls (u x) (Nat.mul_le_mul_left w h.1) fun r m hm =>
      Law.calls_mono (ih r (h.2 r)) ((Nat.mul_sub ..).le.trans hm))
theorem caps_on {c : Q → Bool} {c' : Q' → Bool} {w : ℕ} (u : ∀ x, Law.Calls c' (ρ x) (w * (c x).toNat)) {ok ok'} (v : ∀ f, ok f → ok' (f.via ρ))
    {t : Tree S Q R α} {q d n : ℕ} (h : t.Caps c ok q d n) : (reroute ρ t).Caps c' ok' q d (w * n) := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    exact caps_after.2 (Law.spends_of_calls (u x) (Nat.mul_le_mul_left w h.1) fun r m hm =>
      (ih r (h.2 r)).mono (fun _ e => e) le_rfl le_rfl ((Nat.mul_sub ..).le.trans hm))
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | layer l f k ih => exact ⟨fun x => v _ (h.1 x), h.2.1, h.2.2.1, ih h.2.2.2⟩
theorem calls_sent {c' : Q' → Bool} {e : Q → Q'} {m : (x : Q) → R' (e x) → R x} (u : ∀ x, c' (e x) = false) (p : Prog Q R β) (n) :
    Law.Calls c' (p.via fun x => Prog.ask (R := R') (e x) fun v => .ret (m x v)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b n
  | ask x k ih => exact ⟨(u x).symm ▸ Nat.zero_le _, fun _ => ih _ _⟩
variable {C T H : Type} {o : Q → Bool} {o' : Q' → Bool} (u : ∀ x, o x → Law.Plain o' (ρ x) 2)
include u in
theorem slot_past (f : Extract.Code C T H R β) (h : Extract.Slot o 1 f) : Extract.Slot o' 2 (f.via (past ρ)) := by
  obtain ⟨c, e, rfl⟩ | ⟨g, hg, rfl⟩ := h
  · exact .inl ⟨c, e, rfl⟩
  · refine .inr ⟨g.via ρ, plain_on u hg, ?_⟩
    rw [Extract.lift, Extract.lift, via_via, via_via]
    exact congrArg g.via (funext fun x => via_call ..)
include u in
theorem caps_past {c : Extract.Call C T Q → Bool} {c' : Extract.Call C T Q' → Bool} (a : ∀ y, c' (.hash y) = c (.hash y)) (b : ∀ y, c' (.extract y) = c (.extract y))
    (e : ∀ x, c' (.other x) = false) {t : Extract.Player S C T H R α} {q d n : ℕ} (h : t.Caps c (Extract.Slot o 1) q d n) :
    (reroute (past ρ) t).Caps c' (Extract.Slot o' 2) q d n := by
  refine one_mul n ▸ caps_on (w := 1) (fun x => ?_) (slot_past u) h
  rcases x with y | y | x
  exacts [⟨by rw [a, one_mul], fun _ => trivial⟩, ⟨by rw [b, one_mul], fun _ => trivial⟩,
    calls_sent (R' := Extract.Call.Reply H R') (e := .other) (m := fun _ v => v) e _ _]
include u in
theorem fits_past {t : Extract.Player S C T H R α} {q d n l : ℕ} (h : Extract.Fits o 1 q d n l t) : Extract.Fits o' 2 q d n l (reroute (past ρ) t) :=
  ⟨caps_past u (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h.1, caps_past u (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h.2⟩
variable {τ : (z : Z₀) → Prog Z V (V₀ z)}
theorem plain_inr {c : Q → Bool} {p : Prog Z V β} {n : ℕ} (h : Law.Plain (fun _ => true) p n) :
    Law.Plain (Sum.elim c fun _ => true) (p.via fun y => call (R := Two R V) (.inr y)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact h.elim
  | ask z k ih => exact ⟨rfl, h.2.1, fun v => ih _ (h.2.2 _)⟩
theorem plain_own (t : Twice τ) (c : Q → Bool) (x : Q ⊕ Z₀) (hx : (Sum.elim c (fun _ => true) x : Bool) = true) : Law.Plain (Sum.elim c fun _ => true) (own τ R x) 2 := by
  rcases x with x | z
  exacts [⟨hx, two_pos, fun _ => trivial⟩, plain_inr (t z)]
theorem caps_own (t : Twice τ) (c : Q → Bool) {s : Tree S (Q ⊕ Z₀) (Two R V₀) α} {q d n : ℕ}
    (h : s.Caps (Sum.elim c fun _ => true) (Law.Plain (Sum.elim c fun _ => true) · 1) q d n) :
    (reroute (own τ R) s).Caps (Sum.elim c fun _ => true) (Law.Plain (Sum.elim c fun _ => true) · 2) q d (2 * n) := by
  refine caps_on (fun x => ?_) (fun f hf => plain_on (plain_own t c) hf) h
  rcases x with x | z
  exacts [⟨Nat.le_mul_of_pos_left _ two_pos, fun _ => trivial⟩, (plain_inr (t z)).calls]
theorem calls_own (c : Q → Bool) {p : Prog (Q ⊕ Z₀) (Two R V₀) β} {n : ℕ} (h : Law.Calls (Sum.elim c fun _ => false) p n) :
    Law.Calls (Sum.elim c fun _ => false) (p.via (own τ R)) n := by
  refine one_mul n ▸ calls_on (w := 1) (fun x => ?_) h
  rcases x with x | z
  exacts [⟨(one_mul _).ge, fun _ => trivial⟩, calls_sent (R' := Two R V) (e := .inr) (m := fun _ v => v) (fun _ => rfl) _ _]
end

variable {Γ : Setting} {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} {τ : (z : Z₀) → Prog Z V (V₀ z)} (C : Finset (Party Γ.ρ))
theorem probing_routed (Qa Qs Qr) (𝒜 : Quantal (scheme₃ Γ) V₀) (x) : probing C Qa Qs Qr (routed τ 𝒜) x = reroute (toBench τ) (probing C Qa Qs Qr 𝒜 x) := by
  refine serve_commutes (ρ' := toBench τ) _ (fun y s => ?_) _ _
  rcases y with y | z
  · exact (serve_call ..).trans (measurer_via τ C ..).symm
  · refine (serve_still (V := V) (g' := fun y => call (R := Extract.Call.Reply (C := Cell Γ) (T := Tag Γ) Dig (Under₂ (Γ := Γ) V)) (.other (.inr (.inl y)))) (fun _ => by rfl) _).trans ?_
    simp only [measurer, Common.via_map, via_call, past, Extract.lift, own, wider, via_via]
theorem atDesk_routed (𝒜 : Quantal (scheme₂ Γ) V₀) (x) : atDesk C (routed τ 𝒜) x = reroute (toDesk τ) (atDesk C 𝒜 x) := by
  refine serve_commutes (ρ' := toDesk τ) _ (fun y s => ?_) _ _
  rcases y with y | z
  · exact (serve_call ..).trans (clerking_via τ C ..).symm
  · refine (serve_still (V := V) (g' := fun y => call (R := Extract.Call.Reply (C := Cell₂ Γ) (T := Label Γ × Dig) Dig (Beneath (Γ := Γ) V)) (.other (.inr (.inl y))))
      (fun _ => by rfl) _).trans ?_
    simp only [clerking, Common.via_map, via_call, past, Extract.lift, own, wider, via_via]
theorem slot_eq {Y : Type} : slotCall (Γ := Γ) (Z := Y) = Sum.elim (fun x => slotCall (Z := Empty) (.inl x)) fun _ => true := funext fun y => by
  rcases y with ((_ | (z | _)) | _ | _ | _) | _ <;> first | rfl | (cases z <;> rfl)
theorem desk_eq {Y : Type} : deskCall (Γ := Γ) (Z := Y) = Sum.elim (fun x => deskCall (Z := Empty) (.inl x)) fun _ => false := funext fun y => by
  rcases y with ((_ | (z | _)) | _ | _ | _) | _ <;> first | rfl | (cases z <;> rfl)
/-- The counts of the clerk around an adversary whose own oracles are read through a route of two calls. -/
theorem clerk_routed (main : ClerkCosts) (u : Calling τ) (t : Twice τ) (row : Γ.ρ ∈ rows) {𝒜 : Quantal (scheme₂ Γ) V₀} {q d h M : ℕ} (c : 𝒜.Counts q d h M) :
    let ℬ := clerked C (routed τ 𝒜)
    ℬ.Caps slotCall 2 q d (2 * poolReads h M) ∧ ∀ x, Law.Calls deskCall (ℬ.tree x).skel (2 ^ 25 * M) ∧
      Law.Calls (Sum.elim (!·.isOracle) fun _ => false) (ℬ.tree x).skel M ∧ ℬ.tree x = Extract.compress mark₂ (atDesk C (routed τ 𝒜) x) ∅ ∧
      Extract.Fits slotCall 2 q d (h + 20 * (M + 1)) (40 * (M + 1)) (atDesk C (routed τ 𝒜) x) := by
  obtain ⟨a, b⟩ := main Γ C _ _ 𝒜 q d h M row c
  intro ℬ
  have e (x) : ℬ.tree x = reroute (own (wider τ _) _) ((clerked C 𝒜).tree x) :=
    congrFun (eq_of_heq (Attacker.mk.inj (clerked_routed C u 𝒜)).2.2) x
  refine ⟨⟨a.1, fun x => ?_⟩, fun x => ⟨?_, ?_, rfl, ?_⟩⟩
  · have := a.2 x
    rw [slot_eq] at this ⊢
    exact e x ▸ caps_own t.wider _ this
  · have := (b x).1
    rw [desk_eq] at this ⊢
    exact e x ▸ skel_reroute _ ((clerked C 𝒜).tree x) ▸ calls_own _ this
  · exact e x ▸ skel_reroute _ ((clerked C 𝒜).tree x) ▸ calls_own _ (b x).2.1
  · have := (b x).2.2.2
    rw [slot_eq] at this ⊢
    exact atDesk_routed C 𝒜 x ▸ fits_past (plain_own t.wider _) this
variable {C} (t : Twice τ) (row : Γ.ρ ∈ rows) {𝒜 : Quantal (scheme₃ Γ) V₀} {𝒮 : Quantal (scheme₃ Γ) V} (e : 𝒮 = routed τ 𝒜) {q d h l : ℕ} (c : 𝒜.Counts q d h (2 * l))
include t row e c
theorem measures_routed (main : Measures) (Qa Qs Qr x) {o} (h₁ : ∀ y, o (.hash y) = false) (h₂ : ∀ y, o (.extract y) = true) (h₃ : ∀ y, o (.other y) = false) :
    (probing C Qa Qs Qr 𝒮 x).Caps o (Extract.Slot (Sum.elim Move.isOracle fun _ => true) 2) q d (extractions (2 ^ 6 * l)) := by
  rw [show 2 ^ 6 * l = 2 ^ 5 * (2 * l) by ring, e, probing_routed]
  exact caps_past (plain_own t.wider _) h₁ h₂ h₃ (main Γ C Qa Qs Qr _ _ 𝒜 q d h _ row c x)
theorem stores_routed (main : Stores) {Qa} (a : Qa ≤ 2 ^ 72) (Qs Qr x) : Extract.Fits (Sum.elim Move.isOracle fun _ => true) 2 q d (h + 2 ^ 28 * l)
    (extractions (2 ^ 6 * l)) (probing C Qa Qs Qr 𝒮 x) := by
  rw [show 2 ^ 6 * l = 2 ^ 5 * (2 * l) by ring, show 2 ^ 28 * l = 2 ^ 27 * (2 * l) by ring, e, probing_routed]
  exact fits_past (plain_own t.wider _) (main Γ C Qa Qs Qr _ _ 𝒜 q d h _ row a c x)
theorem stacked_counts (main : ClerkCosts) (u : Calling τ) (n : Numbers) (Qr) :
    let 𝒞 := measuring C n.Qa n.Qs Qr 𝒮; let ℬ := stacked n Qr C 𝒮; let h' := h + 2 ^ 22 * l; let M := 2 ^ 6 * l
    ℬ.Caps slotCall 2 q d (2 * poolReads h' M) ∧ ∀ x, Law.Calls deskCall (ℬ.tree x).skel (2 ^ 25 * M) ∧
      Law.Calls (Sum.elim (!·.isOracle) fun _ => false) (ℬ.tree x).skel M ∧ ℬ.tree x = Extract.compress mark₂ (atDesk C 𝒞 x) ∅ ∧
      Extract.Fits slotCall 2 q d (h' + 20 * (M + 1)) (40 * (M + 1)) (atDesk C 𝒞 x) := by
  obtain ⟨hK, hN⟩ := row_sizes row
  have := clerk_routed C main u.wider t.wider row (Argument.Reduce.measuring_counts C n.Qa n.Qs Qr hN hK (Game.Argument.eight_le row) c)
  rw [← measuring_routed C u, ← e] at this
  rw [show 2 ^ 6 * l = 2 ^ 5 * (2 * l) by ring, show 2 ^ 22 * l = 2 ^ 21 * (2 * l) by ring]
  exact this
end Short
open Short

theorem shortSummed_of (main : ShortInFigures) : ShortSummed := fun Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d h l m sub c b hk meets z sp hq =>
  Summing.summed_of (zero_le_one.trans z.specified.1.caps.counts.2.2.2.2.2) z.specified.2.1 z.specified.1.caps.counts.1 sp (by positivity) le_rfl
    ((main Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m sub c b hk meets z).2.2 hq)
attribute [local irreducible] strippedShort
theorem shortMeasures_of (main : Measures) : ShortMeasures := fun _ _ _ _ _ _ _ _ _ r _ _ _ _ _ ν 𝒜 _ _ _ _ _ _ u _ row x =>
  ⟨rfl, measures_routed twice_points.wider.own.wider row (stripped_short r 𝒜 ν) (free_counts r 𝒜 ν u) main _ _ _ x (fun _ => rfl) (fun _ => rfl) fun _ => rfl⟩
theorem shortStores_of (main : Stores) : ShortStores := fun _ _ _ _ _ _ _ _ _ r _ _ _ _ _ ν 𝒜 _ _ _ _ _ _ u _ row a x =>
  stores_routed twice_points.wider.own.wider row (stripped_short r 𝒜 ν) (free_counts r 𝒜 ν u) main a _ _ x
theorem shortClerk_of (main : ClerkCosts) : ShortClerk := fun _ _ _ _ _ _ n Qr _ r _ _ _ _ _ ν 𝒜 _ _ _ _ _ _ u _ row =>
  stacked_counts twice_points.wider.own.wider row (stripped_short r 𝒜 ν) (free_counts r 𝒜 ν u) main calling_points.wider.own.wider n Qr
end Glaze.Game.Quantum.Tossing
