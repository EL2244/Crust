import Gyre.Party.Statement.Claim
import Gyre.Party.Bridge.Proof.CountTyped
import Gyre.Party.Proof.AlgebraLists
/-! # The costs of the translator's code

A weight gives each call of the translator a cost: a call of the typed oracle, a move of the parties below, or a read of the
private table. The code is costed on desks whose record has one key for each party and whose lists of parties are short, and it keeps that. -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Classical
open Gyre.Engine (Setup Party)
open Gyre.Keyed.Typed (In)
set_option linter.unusedSectionVars false

section Cost
variable {Q : Type} {R : Q → Type} {α β : Type}
/-- On each path the calls spend at most `n` and the result meets `φ`. -/
def Costs (w : Q → ℕ) : Prog Q R α → ℕ → (α → Prop) → Prop
  | .ret a, _, φ => φ a
  | .draw _ k, n, φ => ∀ b, Costs w (k b) n φ
  | .ask x k, n, φ => w x ≤ n ∧ ∀ r, Costs w (k r) (n - w x) φ
namespace Costs
variable {w : Q → ℕ}
theorem mono {p : Prog Q R α} {m n : ℕ} {φ ψ : α → Prop} (h : Costs w p m φ) (e : m ≤ n) (hφ : ∀ a, φ a → ψ a) : Costs w p n ψ := by
  induction p generalizing m n with
  | ret a => exact hφ a h
  | draw l k ih => exact fun b => ih b (h b) e
  | ask x k ih => exact ⟨h.1.trans e, fun r => ih r (h.2 r) (Nat.sub_le_sub_right e _)⟩
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} {m n : ℕ} {φ : α → Prop} {ψ : β → Prop} (hp : Costs w p m φ)
    (hf : ∀ a, φ a → Costs w (f a) n ψ) : Costs w (p >>= f) (m + n) ψ := by
  induction p generalizing m with
  | ret a => exact (hf a hp).mono (Nat.le_add_left _ _) fun _ h => h
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1.trans (Nat.le_add_right _ _), fun r => by
      rw [show m + n - w x = m - w x + n by have := hp.1; omega]; exact ih r (hp.2 r)⟩
theorem pure (a : α) {φ : α → Prop} (h : φ a) (n : ℕ) : Costs w (Pure.pure a : Prog Q R α) n φ := h
theorem call (x : Q) {n : ℕ} (e : w x ≤ n) : Costs w (Common.call x : Prog Q R (R x)) n fun _ => True := ⟨e, fun _ => trivial⟩
theorem sample (q : PMF α) (n : ℕ) : Costs w (Common.sample q : Prog Q R α) n fun _ => True := fun _ => trivial
theorem map {p : Prog Q R α} {f : α → β} {n : ℕ} {ψ : β → Prop} (h : Costs w p n (ψ ∘ f)) : Costs w (f <$> p) n ψ := by
  induction p generalizing n with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem lift {x : Q} {n : ℕ} {γ : Type} (g : R x → γ) {φ : γ → Prop} (e : w x ≤ n) (h : ∀ r, φ (g r)) :
    Costs w (Common.call x >>= fun r => Pure.pure (g r) : Prog Q R γ) n φ :=
  ⟨e, fun r => h r⟩
end Costs
end Cost

variable {p : Setup} {κ : Fixed} {α β : Type}
/-- The budget of a move: a query of the oracle, a delivery by its length, and any other move. -/
def weighBy (u : Bytes → ℕ) (cH cD cO : ℕ) : Party.Move → ℕ
  | .hash _ => cH
  | .deliver _ b => cD * u b
  | _ => cO
def weigh (cH cD cO : ℕ) : Party.Move → ℕ
  | .hash _ => cH
  | .deliver _ b => cD * (b.length / 9 + 1)
  | _ => cO
abbrev Q0 (p : Setup) (κ : Fixed) := Calls p κ ⊕ Label × Input
/-- A weight, with the most that a typed call, a private read, a hash on bytes (one of each), a move, a status and a challenge cost. -/
structure Wt (p : Setup) (κ : Fixed) where
  (w : Q0 p κ → ℕ) (cA cP cI cB cS cC : ℕ)
  (hI : ∀ x, w (.inl (.inl x)) ≤ cA) (hAP : cP + cA ≤ cI) (hB : ∀ mv, w (.inl (.inr mv)) ≤ cB)
  (hS : ∀ n, w (.inl (.inr (.status n))) ≤ cS) (hC : ∀ n, w (.inl (.inr (.coin n))) ≤ cC) (hP : ∀ x, w (.inr x) ≤ cP)
/-- A shade lists fewer than 256 parties in its batch and among its dealers. -/
def ShadeOK (x : Shade p) : Prop := x.batch.listed.length < 256 ∧ ∀ r, x.phase = .running r → r.D.length < 256
/-- The record, if any, has one key for each party, and each shade is in order. -/
def Good (d : Desk p) : Prop := (∀ c ∈ d.record, c.keys.length = p.N) ∧ ∀ x ∈ d.shades, ShadeOK x
/-- From a good desk, the code spends at most `n` and leaves a good desk. -/
def SC (W : Wt p κ) (c : Tr p κ α) (n : ℕ) : Prop := ∀ d, Good d → Costs W.w (c.run d) n fun r => Good r.2
/-- The same, with a fact on the result. -/
def SCP (W : Wt p κ) (c : Tr p κ α) (n : ℕ) (φ : α → Prop) : Prop := ∀ d, Good d → Costs W.w (c.run d) n fun r => Good r.2 ∧ φ r.1
namespace SC
variable {W : Wt p κ}
theorem bindP {c : Tr p κ α} {f : α → Tr p κ β} {m n k : ℕ} {φ : α → Prop} (h : SCP W c m φ) (hf : ∀ a, φ a → SC W (f a) n)
    (e : m + n ≤ k) : SC W (c >>= f) k := fun d hd => by
  rw [StateT.run_bind]
  exact Costs.mono (Costs.bind (h d hd) fun r hr => hf r.1 hr.2 r.2 hr.1) e fun _ h => h
theorem mono {c : Tr p κ α} {m n : ℕ} (h : SC W c m) (e : m ≤ n) : SC W c n := fun d hd => Costs.mono (h d hd) e fun _ h => h
theorem pure (a : α) (n : ℕ) : SC W (Pure.pure a : Tr p κ α) n := fun _ hd => hd
theorem bind {c : Tr p κ α} {f : α → Tr p κ β} {m n : ℕ} (h : SC W c m) (hf : ∀ a, SC W (f a) n) : SC W (c >>= f) (m + n) :=
  fun d hd => by
    rw [StateT.run_bind]
    exact Costs.bind (h d hd) fun r hr => hf r.1 r.2 hr
theorem bind_le {c : Tr p κ α} {f : α → Tr p κ β} {m n k : ℕ} (h : SC W c m) (hf : ∀ a, SC W (f a) n) (e : m + n ≤ k) :
    SC W (c >>= f) k := (h.bind hf).mono e
theorem step {c : Tr p κ α} {f : α → Tr p κ β} {m k : ℕ} (h : SC W c m) (hf : ∀ a, SC W (f a) (k - m)) (e : m ≤ k) :
    SC W (c >>= f) k := h.bind_le hf (by omega)
theorem stepP {c : Tr p κ α} {f : α → Tr p κ β} {m k : ℕ} {φ : α → Prop} (h : SCP W c m φ) (hf : ∀ a, φ a → SC W (f a) (k - m))
    (e : m ≤ k) : SC W (c >>= f) k := bindP h hf (by omega)
theorem look {f : Desk p → Tr p κ β} {k : ℕ} (hf : ∀ d, Good d → SC W (f d) k) : SC W (MonadState.get >>= f) k :=
  fun d hd => hf d hd d hd
theorem free {c : Tr p κ α} {f : α → Tr p κ β} {k : ℕ} (h : SC W c 0) (hf : ∀ a, SC W (f a) k) : SC W (c >>= f) k :=
  h.bind_le hf (by omega)
theorem map {c : Tr p κ α} {f : α → β} {n : ℕ} (h : SC W c n) : SC W (f <$> c) n := fun d hd => by
  rw [StateT.run_map]
  exact Costs.map (Costs.mono (h d hd) le_rfl fun _ h => h)
theorem get (n : ℕ) : SC W (MonadState.get : Tr p κ (Desk p)) n := fun _ hd => hd
theorem modify (f : Desk p → Desk p) (hf : ∀ d, Good d → Good (f d)) (n : ℕ) : SC W (_root_.modify f : Tr p κ Unit) n :=
  fun d hd => hf d hd
/-- A change of a desk that keeps the record and the shades keeps it good. -/
theorem good_of {d e : Desk p} (hd : Good d) (r : e.record = d.record) (s : e.shades = d.shades) : Good e := by
  obtain ⟨h1, h2⟩ := hd; exact ⟨r ▸ h1, s ▸ h2⟩
theorem askT (x : In p (prims κ)) : SC W (Bridge.askT κ x) W.cA := fun d hd => by
  simp only [Bridge.askT, StateT.run_lift]
  exact Costs.lift _ (W.hI x) fun _ => hd
theorem moveT (mv : TMove p (prims κ)) {n : ℕ} (e : W.w (.inl (.inr mv)) ≤ n) : SC W (Bridge.moveT κ mv) n := fun d hd => by
  simp only [Bridge.moveT, StateT.run_lift]
  exact Costs.lift _ e fun _ => hd
theorem drawT {γ : Type} [Fintype γ] [Nonempty γ] (n : ℕ) : SC W (Bridge.drawT κ (α := γ)) n := fun d hd => by
  simp only [Bridge.drawT, StateT.run_lift]
  exact fun _ => hd
theorem mapM {γ : Type} {f : γ → Tr p κ α} {a : ℕ} (h : ∀ y, SC W (f y) a) (l : List γ) : SC W (l.mapM f) (l.length * a) := by
  induction l with
  | nil => exact SC.pure _ _
  | cons y l ih =>
    rw [List.mapM_cons, List.length_cons, add_mul, one_mul, add_comm]
    exact (h y).bind fun _ => (ih.bind (n := 0) fun _ => SC.pure _ _).mono (by omega)
theorem mapM_count {γ : Type} {f : γ → Tr p κ α} {a : ℕ} (q : γ → Bool) (h : ∀ y, SC W (f y) (if q y then a else 0)) (l : List γ) :
    SC W (l.mapM f) (l.countP q * a) := by
  induction l with
  | nil => exact SC.pure _ _
  | cons y l ih =>
    rw [List.mapM_cons, List.countP_cons, add_mul]
    exact (h y).bind_le (fun _ => ih.bind (n := 0) fun _ => SC.pure _ _) (by split <;> omega)
end SC
variable (κ) (wide : Bool) {W : Wt p κ}
theorem sc_fresh (x : Label × Bytes) : SC W (fresh κ x) W.cP := by
  unfold fresh; split
  · intro d hd
    simp only [StateT.run_lift]
    exact Costs.lift _ (W.hP _) fun _ => hd
  · exact SC.pure _ _
theorem sc_hashB (x : Label × Bytes) : SC W (hashB κ wide x) W.cI := by
  unfold hashB
  refine SC.bind_le (sc_fresh κ x) (fun r => ?_) (n := W.cA) W.hAP
  refine SC.bind_le (SC.get 0) (fun d => ?_) (n := W.cA) (by omega)
  split
  · exact SC.pure _ _
  · split
    · exact (SC.askT _).map
    · exact SC.pure _ _
theorem sc_dig (k : ℕ) (b : Bytes) : SC W (dig κ wide k b) W.cI := (sc_hashB κ wide _).map
theorem sc_purposeT (c : Committee) : SC W (purposeT κ wide c) W.cI := sc_dig κ wide _ _
theorem sc_recordT (c : Committee) : SC W (recordT κ wide c) (2 * W.cI) :=
  SC.bind_le (sc_purposeT κ wide c) (fun _ => sc_dig κ wide _ _) (by omega)
theorem sc_keyNameT (rho t) : SC W (keyNameT κ wide rho t) W.cI := sc_dig κ wide _ _
theorem sc_taskNameT (x : Task) : SC W (taskNameT κ wide x) (4 * W.cI) := by
  unfold taskNameT
  refine SC.bind_le (m := W.cI) ?_ (fun s => SC.bind_le (sc_recordT κ wide _) (fun _ => sc_dig κ wide _ _) le_rfl) (by omega)
  cases x.sharing
  · exact SC.pure _ _
  · exact (sc_keyNameT κ wide _ _).map
theorem sc_validT (c : Committee) : SC W (validT κ wide c) ((c.all.length + 1) * W.cI) :=
  SC.bind_le (sc_purposeT κ wide c) (fun _ => SC.bind_le (SC.mapM (fun _ => sc_dig κ wide _ _) _) (fun _ => SC.pure _ 0) le_rfl)
    (by rw [add_mul, one_mul]; omega)
theorem sc_noteSig (k : ℕ) (b : Bytes) : SC W (noteSig κ wide k b) W.cI :=
  SC.bind_le (sc_dig κ wide _ _) (fun _ => SC.bind_le (SC.modify _ (fun d hd => by split; exacts [SC.good_of hd rfl rfl, hd]) 0) (fun _ => SC.pure _ 0) le_rfl) (by omega)
theorem sc_noteKept (k : ℕ) (b : Bytes) : SC W (noteKept κ wide k b) W.cI :=
  SC.bind_le (sc_dig κ wide _ _) (fun _ => SC.bind_le (SC.modify _ (fun d hd => by split; exacts [SC.good_of hd rfl rfl, hd]) 0) (fun _ => SC.pure _ 0) le_rfl) (by omega)
theorem sc_setShade (x : Shade p) (hx : ShadeOK x) (n : ℕ) : SC W (setShade κ x) n :=
  SC.modify (fun s => { s with shades := s.shades.set x.n x }) (fun d hd => ⟨hd.1, fun y hy => by
    rcases List.mem_or_eq_of_mem_set hy with h | h
    · exact hd.2 y h
    · exact h ▸ hx⟩) n
theorem sc_statementT (x : Shade p) (r : Pub p) (kind : ℕ) (body : Bytes) : SC W (statementT κ wide x r kind body) W.cI := sc_dig κ wide _ _
theorem sc_tagsT (x : Shade p) (r : Pub p) (y : Bytes) (τ) : SC W (tagsT κ wide x r y τ) (r.D.length * (2 * W.cI)) := by
  unfold tagsT
  refine SC.map ((SC.mapM (a := 2 * W.cI) (fun l => ?_) _).mono (Nat.mul_le_mul_right _ (List.length_filter_le _ _)))
  split
  · exact SC.pure _ _
  · exact SC.bind_le (sc_hashB κ wide _) (fun _ => (sc_hashB κ wide _).map) (by omega)
theorem SC.mapP {c : Tr p κ α} {g : α → β} {n : ℕ} {φ : β → Prop} (h : SC W c n) (hg : ∀ a, φ (g a)) :
    SCP W (c >>= fun a => Pure.pure (g a)) n φ := fun d hd => by
  rw [StateT.run_bind]
  exact Costs.mono (Costs.bind (n := 0) (h d hd) fun r hr => Costs.pure _ ⟨hr, hg r.1⟩ 0) (by omega) fun _ h => h
theorem ShadeOK.with {x y : Shade p} (hx : ShadeOK x) (b : y.batch = x.batch) (hr : ∀ r, y.phase = .running r → r.D.length < 256) :
    ShadeOK y := ⟨b ▸ hx.1, hr⟩
theorem sc_refresh (x : Shade p) (r : Pub p) : SCP W (refresh κ x r) W.cS fun o => o.1.D = r.D := by
  unfold refresh statusT
  exact SC.mapP κ (SC.moveT _ (W.hS _)) fun o => by split <;> rfl
variable (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
theorem sc_enterT (x : Shade p) (hx : ShadeOK x) (last : Bool) (req : Request) : ∀ (fuel : ℕ) (r0 : Pub p), r0.D.length < 256 →
    SC W (enterT κ wide H E Ends x last req fuel r0) (fuel * (W.cS + W.cC) + (W.cB + W.cS + (3 + 2 * r0.D.length) * W.cI)) := by
  intro fuel
  induction fuel with
  | zero => intro r0 _; exact SC.pure _ _
  | succ fuel ih =>
    intro r0 hr
    simp only [enterT]
    refine SC.bindP (sc_refresh κ x r0) (fun o hD => ?_) (n := fuel * (W.cS + W.cC) + W.cC + (W.cB + W.cS + (3 + 2 * r0.D.length) * W.cI)) (by nlinarith)
    obtain ⟨r, halted⟩ := o
    simp only at hD
    have ok (y : Shade p) (b : y.batch = x.batch) (r' : Pub p) (py : y.phase = .running r') (e : r'.D = r0.D) : ShadeOK y :=
      hx.with b fun r'' h => by rw [py] at h; cases h; rw [e]; exact hr
    have tags (r' : Pub p) (e : r'.D = r0.D) y τ : SC W (tagsT κ wide x r' y τ) (2 * r0.D.length * W.cI) :=
      (sc_tagsT κ wide x r' y τ).mono (by rw [e]; nlinarith)
    dsimp only
    split
    · exact SC.bind_le (sc_setShade κ _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) (by omega)
    split
    · exact SC.bind_le (SC.moveT _ (W.hC _)) (fun _ => (ih _ (by simpa [hD] using hr)).mono (n := fuel * (W.cS + W.cC) + (W.cB + W.cS + (3 + 2 * r0.D.length) * W.cI)) (by simp [hD])) (by nlinarith)
    · split
      · exact SC.bind_le (sc_setShade κ _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) (by omega)
      · exact SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.bind_le (sc_setShade κ _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) le_rfl)
          (by nlinarith)
    · exact SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.bind_le (sc_statementT κ wide _ _ _ _) (fun _ =>
        SC.bind_le (tags _ hD _ _) (fun _ => SC.bind_le (sc_setShade κ _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) le_rfl) le_rfl)
        le_rfl) (by nlinarith)
    · exact SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.bind_le (sc_dig κ wide _ _) (fun _ => SC.bind_le (sc_statementT κ wide _ _ _ _)
        (fun _ => SC.bind_le (tags _ hD _ _) (fun _ => SC.bind_le (sc_setShade κ _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) le_rfl)
          le_rfl) le_rfl) le_rfl) (by nlinarith)
    · exact SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.bindP (sc_refresh κ x _) (fun o e => by
        obtain ⟨r', h'⟩ := o
        exact SC.bind_le (sc_setShade κ _ (by exact ok _ rfl _ rfl (by simp only at e; rw [e, hD])) 0) (fun _ => SC.pure _ 0) le_rfl) le_rfl)
        (by nlinarith)
    · exact SC.bind_le (sc_setShade κ _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) (by omega)
    · refine SC.bind_le (sc_noteKept κ wide _ _) (fun _ => SC.bind_le (n := W.cI + W.cB) (sc_noteKept κ wide _ _) (fun _ => ?_) (by omega))
        (n := 2 * W.cI + W.cB) (by nlinarith)
      split
      · exact SC.bind_le (sc_setShade κ _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) (by omega)
      · exact SC.bind_le (sc_noteSig κ wide _ _) (fun _ => SC.bind_le (SC.moveT _ (W.hB _)) (fun _ =>
          SC.bind_le (sc_setShade κ _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) le_rfl) le_rfl) (by nlinarith)
    · exact SC.bind_le (sc_setShade κ _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) (by omega)
namespace SCP
variable {κ} {W : Wt p κ}
theorem bind {c : Tr p κ α} {f : α → Tr p κ β} {m n : ℕ} {φ : α → Prop} {ψ : β → Prop} (h : SCP W c m φ)
    (hf : ∀ a, φ a → SCP W (f a) n ψ) : SCP W (c >>= f) (m + n) ψ := fun d hd => by
  rw [StateT.run_bind]
  exact Costs.bind (h d hd) fun r hr => hf r.1 hr.2 r.2 hr.1
theorem mono {c : Tr p κ α} {m n : ℕ} {φ ψ : α → Prop} (h : SCP W c m φ) (e : m ≤ n) (hφ : ∀ a, φ a → ψ a) : SCP W c n ψ :=
  fun d hd => Costs.mono (h d hd) e fun r hr => ⟨hr.1, hφ _ hr.2⟩
theorem pure {a : α} {ψ : α → Prop} (h : ψ a) (n : ℕ) : SCP W (Pure.pure a : Tr p κ α) n ψ := fun _ hd => ⟨hd, h⟩
theorem of_SC {c : Tr p κ α} {n : ℕ} {ψ : α → Prop} (h : SC W c n) (hψ : ∀ a, ψ a) : SCP W c n ψ :=
  fun d hd => Costs.mono (h d hd) le_rfl fun r hr => ⟨hr, hψ _⟩
theorem toSC {c : Tr p κ α} {n : ℕ} {ψ : α → Prop} (h : SCP W c n ψ) : SC W c n := fun d hd => Costs.mono (h d hd) le_rfl fun _ h => h.1
end SCP
/-- The number of objections that fit in some bytes. -/
def objs (b : Bytes) : ℕ := b.length / (2 + sigBytes)
theorem sc_objectionsT (c : Committee) (within : List ℕ) (b : Bytes) (i : ℕ) :
    SCP W (objectionsT κ wide c within b i) (objs b * W.cI) fun o => ∀ l ∈ o, l.length ≤ objs b ∧ l.Nodup := by
  unfold objectionsT
  have hl : ((b.length - i) / (2 + sigBytes)) ≤ objs b := Nat.div_le_div_right (Nat.sub_le _ _)
  refine SCP.mono (SCP.bind (SCP.of_SC (SC.mapM (a := W.cI) (fun _ => sc_dig κ wide _ _) _) (ψ := fun _ => True) fun _ => trivial)
    (n := 0) fun d _ => SCP.pure ?_ 0) (by simp only [List.length_map, List.length_range]; nlinarith) fun _ h => h
  intro l hl'
  split at hl'
  · next ok =>
    cases hl'
    exact ⟨by simpa using hl, .of_map (fun a : ℕ × ℕ => 256 * a.1 + a.2) (by rw [List.map_map]; exact ok.2.2.1.imp ne_of_lt)⟩
  · cases hl'
theorem sc_fitsT (B : Batch) (i l : ℕ) (header parcel : Bytes) : SC W (fitsT κ wide B i l header parcel) W.cI :=
  SC.bind_le (sc_dig κ wide _ _) (fun _ => SC.pure _ 0) (by omega)
theorem sc_batchT (x : Task) (b : Bytes) :
    SCP W (batchT κ wide x b) (objs b * W.cI + 260 * W.cI) fun o => ∀ B ∈ o, B.listed.length < 256 := by
  unfold batchT
  split
  next listed hp =>
    have hm := (parties_some hp).2.2.1
    refine SCP.bind (n := 260 * W.cI) (sc_objectionsT κ wide _ _ _ _) fun o _ => ?_
    split
    next objs _ =>
      have h1 : SCP W (taskNameT κ wide x) (4 * W.cI) fun _ => True := SCP.of_SC (sc_taskNameT κ wide x) fun _ => trivial
      refine SCP.mono (SCP.bind (n := 256 * W.cI) h1 fun name _ => ?_) (by omega) fun _ h => h
      have h2 : SCP W ((List.range listed.length).mapM fun k => dig κ wide 12 (name ++ byte (listed.getD k 0) ::
          (cut b (1 + listed.length + k * (helloHead + sigBytes)) (helloHead + sigBytes)).take helloHead)) (255 * W.cI) fun _ => True :=
        SCP.of_SC ((SC.mapM (a := W.cI) (fun _ => sc_dig κ wide _ _) _).mono (by simp only [List.length_range]; nlinarith)) fun _ => trivial
      refine SCP.mono (SCP.bind (n := W.cI) h2 fun _ _ => ?_) (by omega) fun _ h => h
      split
      · exact SCP.mono (SCP.bind (n := 0) (SCP.of_SC (sc_dig κ wide _ _) (ψ := fun _ => True) fun _ => trivial) fun _ _ =>
          SCP.pure (by intro B hB; cases hB; exact hm) 0) (by omega) fun _ h => h
      · exact SCP.pure (by intro B hB; cases hB) _
    next => exact SCP.pure (by intro B hB; cases hB) _
  next => exact SCP.pure (by intro B hB; cases hB) _
theorem sc_wellFormedT (x : Shade p) (header b : Bytes) :
    SCP W (wellFormedT κ wide x header b) (510 * W.cI) fun o => ∀ r ∈ o, r.1.length < 256 := by
  unfold wellFormedT
  dsimp only
  split
  next D hp =>
    have hm := (parties_some hp).2.2.1
    split
    next req _ =>
      refine SCP.mono (SCP.bind (n := 0) (SCP.of_SC (SC.mono (n := 510 * W.cI) (SC.mapM (a := 2 * W.cI) (fun k => ?_) _) ?_) (ψ := fun _ => True)
        fun _ => trivial) fun _ _ => SCP.pure ?_ 0) (by omega) fun _ h => h
      · show SC W _ (2 * W.cI)
        try dsimp only
        have e : W.cI + W.cI ≤ 2 * W.cI := by omega
        split
        · exact SC.bind_le (m := W.cI) (n := W.cI) (SC.pure _ _) (fun _ => SC.bind_le (n := 0) (sc_dig (W := W) κ wide _ _) (fun _ => SC.pure _ 0) (by omega)) e
        · exact SC.bind_le (m := W.cI) (n := W.cI) (sc_fitsT κ wide _ _ _ _ _) (fun _ => SC.bind_le (n := 0) (sc_dig (W := W) κ wide _ _) (fun _ => SC.pure _ 0) (by omega)) e
      · simp only [List.length_range]; nlinarith
      · intro r hr; split at hr
        · cases hr; exact hm
        · cases hr
    next => exact SCP.pure (by intro r hr; cases hr) _
  next => exact SCP.pure (by intro r hr; cases hr) _
/-- What the answers to objections cost at most: a digest for each objection, and a move for each party that objects. -/
def answerCost {κ : Fixed} (W : Wt p κ) (b : Bytes) : ℕ := objs b * W.cI + min (objs b) p.N * W.cB
theorem sc_answerT (x : Shade p) (b : Bytes) : SC W (answerT κ wide x b) (answerCost W b) := by
  unfold answerT
  refine SC.look fun d _ => ?_
  split
  next c _ =>
    refine SC.bindP (n := min (objs b) p.N * W.cB) (sc_objectionsT κ wide _ _ _ _) (fun o ho => ?_) le_rfl
    rcases o with _ | l
    · exact SC.pure _ _
    obtain ⟨few, nd⟩ := ho l rfl
    refine SC.bind_le (SC.mapM_count (a := W.cB) (fun a => (Drawn.party p a.1).isSome) (fun a => ?_) _) (fun _ => SC.pure _ 0)
      (Nat.mul_le_mul_right _ (le_min (List.countP_le_length.trans ((List.length_filter_le ..).trans few)) ?_))
    · rcases Drawn.party p a.1 with _ | j
      · exact SC.pure _ _
      · exact SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.pure _ 0) le_rfl
    rw [List.countP_eq_length_filter, ← List.length_map (·.1)]
    refine (List.Nodup.subperm (l₂ := (List.range p.N).map (· + 1)) (((nd.filter _).filter _).map_on fun a ha a' ha' e => Prod.ext e ?_)
      fun i hi => ?_).length_le.trans (by simp)
    · exact (of_decide_eq_true (List.mem_filter.1 (List.mem_filter.1 ha).1).2).trans
        (of_decide_eq_true (List.mem_filter.1 (List.mem_filter.1 ha').1).2).symm
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
      have := (List.mem_filter.1 ha).2
      simp only [Drawn.party, Option.isSome_dite] at this
      exact List.mem_map.2 ⟨a.1 - 1, List.mem_range.2 (by omega), by omega⟩
  next => exact SC.pure _ _
/-- What entering the program costs at most. -/
def enterCost {κ : Fixed} (W : Wt p κ) : ℕ := 64 * (W.cS + W.cC) + W.cB + W.cS + 513 * W.cI
theorem sc_afterTest (x : Shade p) (hx : ShadeOK x) (last : Bool) (test : Bytes) (D : List ℕ) (hD : D.length < 256) (req o) :
    SC W (afterTest κ wide H E Ends x last test D req o) (enterCost W) := by
  unfold afterTest enterCost
  dsimp only
  split
  · refine SC.bind_le (m := 0) (n := 255 * W.cI) (sc_setShade κ _ (by exact hx.with rfl fun r h => by cases h) 0) (fun _ => ?_) (by omega)
    refine SC.bind_le (SC.get 0) (fun d => ?_) (n := 255 * W.cI) (by omega)
    split
    · refine SC.bind_le (SC.mapM (a := W.cI) (fun _ => sc_noteSig κ wide _ _) _) (fun _ => SC.pure _ 0) ?_
      have := List.length_filter_le (fun i => ((Drawn.party p i).bind o.sigs).isSome) D
      nlinarith
    · exact SC.pure _ _
  · exact ((sc_enterT κ wide H E Ends x hx last req 64 _ hD).map).mono (by nlinarith)
theorem sc_attestT (x : Shade p) (b : Bytes) : SC W (attestT κ wide x b) (W.cI + W.cB) := by
  unfold attestT
  split
  · exact SC.pure _ _
  split
  · split
    · exact SC.pure _ _
    · exact SC.bind_le (sc_noteSig κ wide _ _) (fun _ => SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.pure _ 0) le_rfl) le_rfl
  · exact SC.pure _ _
/-- What a message to a running member costs at most. -/
def runCost {κ : Fixed} (W : Wt p κ) (b : Bytes) : ℕ := enterCost W + W.cI + W.cB + W.cS + answerCost W b
theorem sc_runT (x : Shade p) (hx : ShadeOK x) (last : Bool) (r : Pub p) (hr : r.D.length < 256) (kind : ℕ) (b : Bytes) :
    SC W (runT κ wide H E Ends x last r kind b) (runCost W b) := by
  have go (r' : Pub p) (e : r'.D.length < 256) (x' : Shade p) (hx' : ShadeOK x') req :
      SC W (Pure.pure <$> enterT κ wide H E Ends x' last req 64 r' : Tr p κ (Except Abort Bytes)) (enterCost W) :=
    ((sc_enterT κ wide H E Ends x' hx' last req 64 r' e).map).mono (by unfold enterCost; nlinarith)
  have moved : SC W (do let (r', _) ← refresh κ x r; Pure.pure (r.events.length < r'.events.length) : Tr p κ Bool) W.cS :=
    SC.bind_le (SCP.toSC (sc_refresh κ x r)) (fun _ => SC.pure _ 0) (by omega)
  have tags y τ : SC W (tagsT κ wide x r y τ) (510 * W.cI) := (sc_tagsT κ wide x r y τ).mono (by nlinarith)
  have ok (r' : Pub p) (e : r'.D = r.D) (s) : ShadeOK { x with phase := .running r', stored := s } :=
    hx.with rfl fun r'' h => by cases h; rw [e]; exact hr
  have ok' (r' : Pub p) (e : r'.D = r.D) : ShadeOK { x with phase := .running r' } := ok r' e x.stored
  unfold runT runCost enterCost
  dsimp only
  split
  · exact (sc_answerT κ wide x b).mono (by nlinarith)
  · split
    · split
      · split
        · split
          · exact SC.pure _ _
          · exact SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.pure _ 0) (by nlinarith)
        · exact SC.pure _ _
      · exact SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.bind_le (sc_statementT κ wide _ _ _ _) (fun _ =>
          SC.bind_le (tags _ _) (fun _ => SC.bind_le (sc_setShade κ _ (by exact ok' _ rfl) 0) (fun _ => SC.pure _ 0) le_rfl) le_rfl) le_rfl)
          (by nlinarith)
      · exact SC.pure _ _
      · exact SC.pure _ _
    · exact SC.pure _ _
  · split
    · exact SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => go r hr x hx _) (by unfold enterCost; nlinarith)
    · exact SC.pure _ _
  · split
    · split
      · exact SC.pure _ _
      · exact SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.pure _ 0) (by nlinarith)
    · exact SC.pure _ _
  · split
    · exact SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.bind_le moved (fun m => by
        split; exacts [go r hr x hx _, SC.pure _ _]) le_rfl) (by unfold enterCost; nlinarith)
    · exact SC.pure _ _
  · repeat' (first | exact SC.pure _ _ | split)
    all_goals exact (SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.bind_le moved (fun m => by
      split; exacts [go r hr x hx _, SC.pure _ _]) le_rfl) le_rfl).mono (by unfold enterCost; nlinarith)
  · refine SC.bind_le (sc_dig κ wide _ _) (fun d => ?_) (n := W.cB + enterCost W) (by unfold enterCost; nlinarith)
    split
    · exact SC.pure _ _
    · exact SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => go r hr _ (by exact hx.with rfl fun r' h => hx.2 r' h) _) le_rfl
  · repeat' (first | exact SC.pure _ _ | split)
    all_goals exact (SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.bind_le moved (fun m => by
      split; exacts [go r hr x hx _, SC.pure _ _]) le_rfl) le_rfl).mono (by unfold enterCost; nlinarith)
  · exact SC.bind_le (SC.moveT _ (W.hB _)) (fun _ => SC.bind_le (sc_statementT κ wide _ _ _ _) (fun _ =>
      SC.bind_le (tags _ _) (fun _ => SC.bind_le (sc_setShade κ _ (by exact ok' _ rfl) 0) (fun _ => SC.pure _ 0) le_rfl) le_rfl) le_rfl)
      (by nlinarith)
  · exact SC.pure _ _
end Gyre.Party.Bridge
