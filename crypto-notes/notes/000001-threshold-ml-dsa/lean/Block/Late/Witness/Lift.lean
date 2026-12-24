import Block.Late.Witness.Statement
import Block.Late.Proof.Late
/-! # From paths with early notes to paths with late notes -/
noncomputable section
namespace Block.Late.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Block.Witness
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot)
set_option linter.unusedSectionVars false
variable [kit : Kit]

/-! ## Logs grow -/
section
variable {O : Type} {R : O → Type} {S : Scheme τ O R}
theorem step_log (M : Model S) (i n x c) :
    Leaves (fun y => y.2.log = Option.elim y.1 c.log fun o => c.log.add (.step i n x o.1 o.2)) (M.answer (.step i n x) c) := by
  simp only [Model.answer]
  split_ifs
  exacts [Core.leaves_seq _ fun _ => Core.leaves_seq _ fun _ => rfl, rfl]
theorem other_log (Q) (x : Move S) (h : ∀ i n y, x ≠ .step i n y) (c) : Leaves (fun y => y.2.log = c.log) ((capped S Q).answer x c) := by
  cases x with
  | oracle z => exact fun _ => rfl
  | step i n x => exact (h _ _ _ rfl).elim
  | corrupt i => simp only [Model.answer, capped, Model.static, false_and, if_false]; rfl
  | ideal k y => simp only [Model.answer]; split_ifs; exacts [Core.leaves_map _ fun _ => rfl, rfl]
theorem grows {α : Type} (Q) (p : Prog (Move S) Move.Reply α) (c) :
    Leaves (fun r => ∀ e ∈ c.log.events, e ∈ r.2.log.events) (p.serve (capped S Q).answer c) := by
  induction p generalizing c with
  | ret a => exact fun _ => id
  | draw d k ih => exact fun b => ih b c
  | ask x k ih =>
    have : Leaves (fun r => ∀ e ∈ c.log.events, e ∈ r.2.log.events) ((capped S Q).answer x c) := by
      by_cases h : ∀ i n y, x ≠ .step i n y
      · exact leaves_imp (other_log Q x h c) fun r e => e ▸ fun _ => id
      push Not at h
      obtain ⟨i, n, y, rfl⟩ := h
      refine leaves_imp (step_log _ i n y c) fun r e => ?_
      rw [e]; cases r.1; exacts [fun _ => id, fun _ => List.mem_cons_of_mem _]
    exact Hop.leaves_bind this fun r q => leaves_imp (ih r.1 r.2) fun _ u e he => u e (q e he)
end

/-! ## A relay that reads no notes -/
def Blind {α : Type} : Relay α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Blind (k b)
  | .ask (.step _ _ y) k => (∀ σ, y ≠ .inr (.sum σ)) ∧ (∀ o l l', k (some (o, l)) = k (some (o, l'))) ∧ ∀ r, Blind (k r)
  | .ask (.oracle _) k | .ask (.corrupt _) k | .ask (.ideal ..) k => ∀ r, Blind (k r)
theorem Blind.bind {α β : Type} {p : Relay α} {f : α → Relay β} (h : Blind p) (hf : ∀ a, Blind (f a)) : Blind (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | step i n y => exact ⟨h.1, fun o l l' => congrArg (Prog.bind · f) (h.2.1 o l l'), fun r => ih r (h.2.2 r)⟩
    | _ => exact fun r => ih r (h r)
theorem blind_go {n x} (h : ∀ σ, x ≠ .inr (.sum σ)) : Blind (go n x) := ⟨h, fun _ _ _ => rfl, fun _ => trivial⟩
theorem blind_round {n x p} (h : ∀ σ, x ≠ .inr (.sum σ)) : Blind (round n x p) := (blind_go h).bind fun _ _ => trivial
theorem blind_vow {n x p} (h : ∀ σ, x ≠ .sum σ) : Blind (vow n x p) :=
  .bind (blind_go fun σ e => h σ (Sum.inr.inj e)) fun _ => .bind (p := look _) (fun _ => trivial) fun _ =>
    .bind (blind_go (by nofun)) fun _ => trivial
theorem blind_plain {α : Type} (p : Prog Oracle Oracle.Answer α) : Blind (p.via oracle) := by
  induction p with
  | ret => trivial
  | draw d k ih => exact ih
  | ask z k ih => exact ih
attribute [local irreducible] Core.pickOn pick in
theorem blind_assembling (a msg k) : Blind (assembling a msg k) := .bind (p := Block.Witness.look _) (fun _ => trivial) fun _ =>
  .bind (p := Prog.via oracle (Core.pickOn ..)) (blind_plain _) fun _ => .bind (blind_go (by nofun)) fun _ => .bind (blind_go (by nofun)) fun _ => trivial
theorem blind_upTo (a msg) : Blind (upTo a msg) := by
  have nm (sid t) : Blind (name sid t) := fun _ => trivial
  have k : Blind keygen := .bind (nm _ _) fun _ => .bind (blind_round (by nofun)) fun _ => .bind (blind_round (by nofun)) fun _ =>
    .bind (blind_vow (by nofun)) fun _ => .bind (blind_round (by nofun)) fun _ => .bind (blind_vow (by nofun)) fun _ =>
    .bind (blind_go (by nofun)) fun _ => trivial
  have b : Blind before := .bind k fun _ => .bind (blind_go (by nofun)) fun _ => .bind (p := coin 1) (fun _ => trivial) fun _ =>
    .bind (nm _ _) fun _ => .bind (blind_round (by nofun)) fun _ => .bind (blind_vow (by nofun)) fun _ => .bind (blind_go (by nofun)) fun _ => trivial
  have m (t y) : Blind (middle a msg t y) := .bind (p := look _) (fun _ => trivial) fun _ => .bind (blind_round (by nofun)) fun _ =>
    .bind (blind_round (by nofun)) fun _ => trivial
  exact .bind b fun _ => .bind (p := asks ..) ⟨nofun, fun _ _ _ => rfl, fun _ => trivial⟩ fun _ => .bind (m _ _) fun _ =>
    .bind (p := bet ..) (fun _ _ _ _ => trivial) fun _ => trivial
/-- The late log has the starts and notes of the first one, but for the releases, which R lists. -/
def Held (R : ℕ → ℕ → Bytes → Prop) (v : Log (Block.scheme caps)) (w : Log (scheme caps)) : Prop :=
  Twin v w ∧ (∀ i n y, (∀ z, y ≠ .release z) → (v.Noted i n y ↔ w.Noted i n y)) ∧ ∀ i n y, w.Noted i n (.release y) ↔ R i n y
theorem other_mem {n x m l} {y : Note τ} (h : ∀ z, y ≠ .release z) : y ∈ notes n x m l ↔ y ∈ l := by
  cases y <;> first | exact (h _ rfl).elim | simp [notes]
theorem Held.step {R R' v w i n x o l m} (h : Held R v w) (e : ∀ j k y, R' j k y ↔ R j k y ∨ j = i ∧ k = n ∧ releases n x m = some y) :
    Held R' (v.add (.step i n x o l)) (w.add (.step i n x o (notes n x m l))) :=
  ⟨⟨corrupt_add.trans (h.1.1.trans corrupt_add.symm), by funext j k t; exact propext (started_add.trans (h.1.2 ▸ started_add.symm))⟩,
    fun j k y q => noted_add.trans (((h.2.1 j k y q).or (and_congr_right' (and_congr_right' (other_mem q).symm))).trans noted_add.symm),
    fun j k y => noted_add.trans (((h.2.2 j k y).or (and_congr_right' (and_congr_right' ⟨release_mem, fun q => by simp [notes, q]⟩))).trans (e j k y).symm)⟩
theorem lift {α : Type} {R} {p : Relay α} (b : Blind p) : ∀ {c w}, Held R c.log w → ∀ r ∈ (fixed table (p.serve (Block.model caps).answer c)).support,
    ∃ w', (r.1, (⟨w', r.2.state, r.2.shared⟩ : Config (scheme caps))) ∈
      (fixed table ((p.via toLate).serve (model caps).answer ⟨w, c.state, c.shared⟩)).support ∧ Held R r.2.log w' := by
  induction p with
  | ret a => intro c w h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨w, mem_pure _, h⟩
  | draw d k ih =>
    intro c w h r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨w', m, h'⟩ := ih y (b y) h r hr
    exact ⟨w', (PMF.mem_support_bind_iff ..).2 ⟨y, hy, m⟩, h'⟩
  | ask x k ih =>
    intro c w h r hr
    rw [show fixed table ((Prog.ask x k).serve _ c) = _ from Middle.fixed_bind' table ((Block.model caps).answer x c) _] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have one (x' : Move (scheme caps)) (k : (un x').Reply → Relay α) (y) (hy : y ∈ (fixed table ((Block.model caps).answer (un x') c)).support)
        (k' : x'.Reply → Relay α) (e : k' (mend c.state x' y.1) = k y.1) {w'}
        (m : (r.1, (⟨w', r.2.state, r.2.shared⟩ : Config (scheme caps))) ∈ (fixed table (((k y.1).via toLate).serve (model caps).answer
          ⟨grow c.state w x' y.1, y.2.state, y.2.shared⟩)).support) :
        (r.1, (⟨w', r.2.state, r.2.shared⟩ : Config (scheme caps))) ∈ (fixed table ((call x' >>= fun a => (k' a).via toLate).serve
          (model caps).answer ⟨w, c.state, c.shared⟩)).support := by
      rw [serve_seq, serve_call, show (model caps).answer x' _ = _ from answer_renote caps h.1 x', bind_map_left]
      exact mem_then y hy (by rw [e]; exact m)
    cases x with
    | step i n x =>
      have lg := Core.fix_leaves table (step_log _ i n x c) y hy
      have no : releases n x (c.state i) = none := by
        rcases x with _ | x; · rfl
        cases x <;> first | rfl | exact (b.1 _ rfl).elim
      have : Held R y.2.log (grow c.state w (.step i n x) y.1) := by
        rw [lg]
        rcases y.1 with _ | o
        exacts [h, h.step fun _ _ _ => by simp [no]]
      obtain ⟨w', m, h'⟩ := ih y.1 (b.2.2 _) this r hr
      exact ⟨w', one (.step i n x) k y hy k (by rcases y.1 with _ | o; exacts [rfl, b.2.1 ..]) m, h'⟩
    | oracle z =>
      obtain ⟨w', m, h'⟩ := ih y.1 (b _) (w := w) (Core.fix_leaves table (other_log caps (.oracle z) (by nofun) c) y hy ▸ h) r hr
      exact ⟨w', one (.oracle z) k y hy k rfl m, h'⟩
    | corrupt z =>
      obtain ⟨w', m, h'⟩ := ih y.1 (b _) (w := w) (Core.fix_leaves table (other_log caps (.corrupt z) (by nofun) c) y hy ▸ h) r hr
      exact ⟨w', one (.corrupt z) k y hy k rfl m, h'⟩
    | ideal a z =>
      obtain ⟨w', m, h'⟩ := ih y.1 (b _) (w := w) (Core.fix_leaves table (other_log caps (.ideal a z) (by nofun) c) y hy ▸ h) r hr
      exact ⟨w', one (.ideal a z) k y hy k rfl m, h'⟩

theorem lazy_never {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {p : Prog Z V Prop} (h : Leaves (¬ ·) p) (T) : lazy ν p T True = 0 := by
  induction p generalizing T with
  | ret a => exact PMF.pure_apply_of_ne _ _ fun e => h (e ▸ trivial)
  | draw q k ih => exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero_of_right _ (ih b (h b) T)
  | ask z k ih =>
    unfold lazy
    split
    exacts [ih _ (h _) T, ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero_of_right _ (ih b (h b) _)]
open Prog.Calls in
theorem calls_upTo {c : Move (scheme caps) → Bool} {a b : ℕ} (ha : ∀ z, (c (.oracle z)).toNat ≤ a)
    (hs : ∀ n x, (c (.step 0 n x)).toNat ≤ b) (hb : ∀ y, (c (.ideal none y)).toNat ≤ b) (k msg) : ((upTo k msg).via toLate).Calls c (4 * a + 29 * b) := by
  let c' : Move (Block.scheme caps) → Bool
    | .oracle z => c (.oracle z) | .step i n x => c (.step i n x) | .corrupt i => c (.corrupt i) | .ideal k y => c (.ideal k y)
  have s (n x) : (Common.call (Move.step (S := Block.scheme caps) 0 n x) : Relay _).Calls c' b := (Prog.Calls.call _).mono (hs n x)
  have m (y) : (Common.call (Move.ideal (S := Block.scheme caps) none y) : Relay _).Calls c' b := (Prog.Calls.call _).mono (hb y)
  have o (z) : (oracle z).Calls c' a := (Prog.Calls.call _).mono (ha z)
  have g (n x) : (go n x).Calls c' b := (s ..).map
  have l (y) : (Block.Witness.look y).Calls c' b := m _
  have r (n x p) : (round n x p).Calls c' (2 * b) := bind_le (g n x) (fun _ => bind_le (l _) (fun _ => pure _ 0) le_rfl) (by omega)
  have v (n x p) : (vow n x p).Calls c' (3 * b) :=
    bind_le (g n _) (fun _ => bind_le (l _) (fun _ => bind_le (g n _) (fun _ => pure _ 0) le_rfl) le_rfl) (by omega)
  have kg : keygen.Calls c' (14 * b) := bind_le (m _).map (fun _ => bind_le (r ..) (fun _ => bind_le (r ..) (fun _ => bind_le (v ..) (fun _ => bind_le (r ..)
    (fun _ => bind_le (v ..) (fun _ => bind_le (g ..) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) (by omega)
  have one : before.Calls c' (23 * b) := bind_le kg (fun _ => bind_le (g ..) (fun _ => bind_le (m _).map (fun _ => bind_le (m _).map (fun _ => bind_le (r ..)
    (fun _ => bind_le (v ..) (fun _ => bind_le (g ..) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) (by omega)
  have two (t y) : (middle k msg t y).Calls c' (5 * b) :=
    bind_le (l _) (fun _ => bind_le (r ..) (fun _ => bind_le (r ..) (fun _ => pure _ 0) le_rfl) le_rfl) (by omega)
  have three (key) : (bet msg key).Calls c' (4 * a) := bind_le (o _) (fun _ => bind_le (a := a + a)
    (bind_le (o _) (fun _ => bind_le (o _) (fun _ => pure _ 0) le_rfl) (by omega)) (fun _ => bind_le (o _) (fun _ => pure _ 0) le_rfl) le_rfl) (by omega)
  refine (Prog.Calls.via (o := c') (k := 1) (fun x => ?_) (bind_le one (fun _ => bind_le (s ..).map
    (fun _ => bind_le (two ..) (fun _ => bind_le (three _) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl)).mono (by omega)
  cases x <;> exact (Prog.Calls.call _).mono (one_mul _).ge
/-- Steps of other parties than party 0. -/
def others : Move (scheme caps) → Bool | .step i .. => i ≠ 0 | _ => false
theorem only {α : Type} {p : Prog (Move (scheme caps)) Move.Reply α} (h : p.Calls others 0) (c) (hc : ∀ i n t, c.log.Started i n t → i = 0) :
    Leaves (fun r => ∀ i n t, r.2.log.Started i n t → i = 0) (p.serve (model caps).answer c) := by
  induction p generalizing c with
  | ret a => exact hc
  | draw d k ih => exact fun b => ih b (h b) c hc
  | ask x k ih =>
    have : Leaves (fun r => ∀ i n t, r.2.log.Started i n t → i = 0) ((model caps).answer x c) := by
      by_cases e : ∀ i n y, x ≠ .step i n y
      · exact leaves_imp (other_log caps x e c) fun r e => e ▸ hc
      push Not at e
      obtain ⟨i, n, y, rfl⟩ := e
      obtain rfl : i = 0 := by simpa [others] using h.1
      refine leaves_imp (step_log _ 0 n y c) fun r e => ?_
      rw [e]; cases r.1; exacts [hc, fun j m t q => (started_add.1 q).elim (hc _ _ _) (·.1)]
    exact Hop.leaves_bind this fun r q => ih r.1 ((h.2 _).mono (Nat.sub_le ..)) r.2 q
end Block.Late.Witness
