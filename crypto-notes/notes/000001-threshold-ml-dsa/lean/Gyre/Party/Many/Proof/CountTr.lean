import Gyre.Party.Many.Statement.Claim
import Gyre.Party.Many.Proof.CountTyped
import Gyre.Party.Bridge.Proof.Count
/-! # The costs of the translator's code

A weight gives each call of the translator a cost: a call of the typed oracle, a move of the parties below, or a read of the
private table. The code is costed on desks whose committees and lists of dealers are short, and it keeps that. -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical
open Gyre.Engine (Setup Party)
open Gyre.Records.Typed (In member setOf seats seat seats_point member_some setOf_subset)
open Gyre.Records.Typed.Tally (Within)
open Gyre.Party.Bridge (Costs objs Pub)
set_option linter.unusedSectionVars false

variable {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type}
/-- The budget of a move: a query of the oracle, a delivery by its length, and any other move. -/
def weighBy (u : Bytes → ℕ) (cH cD cO : ℕ) : Move p → ℕ
  | .hash _ => cH
  | .deliver _ b => cD * u b
  | _ => cO
def weigh (cH cD cO : ℕ) : Move p → ℕ
  | .hash _ => cH
  | .deliver _ b => cD * (b.length / 9 + 1)
  | _ => cO
abbrev Q0 (p : Setup) (κ : Fixed) (K : ℕ) := Calls p κ K ⊕ Label × Input
/-- A weight, with the most that a typed call, a private read, a hash on bytes (one of each), a move, a status and a challenge cost. -/
structure Wt (p : Setup) (κ : Fixed) (K : ℕ) where
  (w : Q0 p κ K → ℕ) (cA cP cI cB cS cC : ℕ)
  (hI : ∀ x, w (.inl (.inl x)) ≤ cA) (hAP : cP + cA ≤ cI) (hB : ∀ mv, Within 128 256 mv → w (.inl (.inr mv)) ≤ cB)
  (hS : ∀ n, w (.inl (.inr (.status n))) ≤ cS) (hC : ∀ n, w (.inl (.inr (.coin n))) ≤ cC) (hP : ∀ x, w (.inr x) ≤ cP)
/-- At most 128 members, and other parties have the number 0. -/
def FewSeats (c : Reshare.Committee p) : Prop := c.members.card ≤ 128 ∧ ∀ j ∉ c.members, Records.Typed.num c j = 0
theorem few_seats {π : Records.Primitives} (pub : Records.Public p.N π) (f T : ℕ) (ids : List π.sig.PK) (h : ids.length ≤ 128) :
    FewSeats (seats pub f T ids) := by
  refine ⟨?_, fun j hj => ?_⟩
  · have : (seats pub f T ids).members.image some ⊆ (Finset.range ids.length).image (seat pub ids) := fun o ho => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ho
      obtain ⟨k, lt, e, -⟩ := seats_point hj
      exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 lt, e⟩
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_range] at this
    omega
  · simp only [seats, Finset.mem_filter, Finset.mem_univ, true_and, Option.not_isSome_iff_eq_none] at hj
    simp only [Records.Typed.num, seats, hj, Option.elim_none, ZMod.val_zero]
/-- The committee of a shade is short, and so is its list of dealers. -/
def ShadeOK (x : Shade p) : Prop := FewSeats x.com ∧ ∀ r, x.phase = .running r → r.D.length < 256
def DeskOK (d : Desk p) : Prop := ∀ x ∈ d.shades, ShadeOK x
/-- From a good desk, the code spends at most `n` and leaves a good desk. -/
def SC (W : Wt p κ K) (c : Tr p κ K α) (n : ℕ) : Prop := ∀ d, DeskOK d → Costs W.w (c.run d) n fun r => DeskOK r.2
/-- The same, with a fact on the result. -/
def SCP (W : Wt p κ K) (c : Tr p κ K α) (n : ℕ) (φ : α → Prop) : Prop := ∀ d, DeskOK d → Costs W.w (c.run d) n fun r => DeskOK r.2 ∧ φ r.1
namespace SC
variable {W : Wt p κ K}
theorem bindP {c : Tr p κ K α} {f : α → Tr p κ K β} {m n k : ℕ} {φ : α → Prop} (h : SCP W c m φ) (hf : ∀ a, φ a → SC W (f a) n)
    (e : m + n ≤ k) : SC W (c >>= f) k := fun d hd => by
  rw [StateT.run_bind]
  exact Costs.mono (Costs.bind (h d hd) fun r hr => hf r.1 hr.2 r.2 hr.1) e fun _ h => h
theorem mono {c : Tr p κ K α} {m n : ℕ} (h : SC W c m) (e : m ≤ n) : SC W c n := fun d hd => Costs.mono (h d hd) e fun _ h => h
theorem pure (a : α) (n : ℕ) : SC W (Pure.pure a : Tr p κ K α) n := fun _ hd => hd
theorem bind {c : Tr p κ K α} {f : α → Tr p κ K β} {m n : ℕ} (h : SC W c m) (hf : ∀ a, SC W (f a) n) : SC W (c >>= f) (m + n) :=
  fun d hd => by
    rw [StateT.run_bind]
    exact Costs.bind (h d hd) fun r hr => hf r.1 r.2 hr
theorem bind_le {c : Tr p κ K α} {f : α → Tr p κ K β} {m n k : ℕ} (h : SC W c m) (hf : ∀ a, SC W (f a) n) (e : m + n ≤ k) :
    SC W (c >>= f) k := (h.bind hf).mono e
theorem step {c : Tr p κ K α} {f : α → Tr p κ K β} {m k : ℕ} (h : SC W c m) (hf : ∀ a, SC W (f a) (k - m)) (e : m ≤ k) :
    SC W (c >>= f) k := h.bind_le hf (by omega)
theorem stepP {c : Tr p κ K α} {f : α → Tr p κ K β} {m k : ℕ} {φ : α → Prop} (h : SCP W c m φ) (hf : ∀ a, φ a → SC W (f a) (k - m))
    (e : m ≤ k) : SC W (c >>= f) k := bindP h hf (by omega)
theorem look {f : Desk p → Tr p κ K β} {k : ℕ} (hf : ∀ d, DeskOK d → SC W (f d) k) : SC W (MonadState.get >>= f) k :=
  fun d hd => hf d hd d hd
theorem free {c : Tr p κ K α} {f : α → Tr p κ K β} {k : ℕ} (h : SC W c 0) (hf : ∀ a, SC W (f a) k) : SC W (c >>= f) k :=
  h.bind_le hf (by omega)
theorem map {c : Tr p κ K α} {f : α → β} {n : ℕ} (h : SC W c n) : SC W (f <$> c) n := fun d hd => by
  rw [StateT.run_map]
  exact Costs.map (Costs.mono (h d hd) le_rfl fun _ h => h)
theorem get (n : ℕ) : SC W (MonadState.get : Tr p κ K (Desk p)) n := fun _ hd => hd
theorem modify (f : Desk p → Desk p) (hf : ∀ d, DeskOK d → DeskOK (f d)) (n : ℕ) : SC W (_root_.modify f : Tr p κ K Unit) n :=
  fun d hd => hf d hd
/-- A change of a desk that keeps the shades keeps it good. -/
theorem good_of {d e : Desk p} (hd : DeskOK d) (s : e.shades = d.shades) : DeskOK e := fun x hx => hd x (s ▸ hx)
theorem askT (x : In p (primitives p κ K)) : SC W (Many.askT κ K x) W.cA := fun d hd => by
  simp only [Many.askT, StateT.run_lift]
  exact Costs.lift _ (W.hI x) fun _ => hd
theorem moveT (mv : TMove p (primitives p κ K)) {n : ℕ} (e : W.w (.inl (.inr mv)) ≤ n) : SC W (Many.moveT κ K mv) n := fun d hd => by
  simp only [Many.moveT, StateT.run_lift]
  exact Costs.lift _ e fun _ => hd
theorem move (mv : TMove p (primitives p κ K)) (h : Within 128 256 mv := by exact trivial) : SC W (Many.moveT κ K mv) W.cB := moveT mv (W.hB mv h)
theorem elim {γ : Type} (x : Option γ) {c : Tr p κ K α} {f : γ → Tr p κ K α} {n : ℕ} (h : SC W c n) (hf : ∀ y ∈ x, SC W (f y) n) :
    SC W (x.elim c f) n := by cases x; exacts [h, hf _ rfl]
theorem ite {q : Prop} [Decidable q] {c c' : Tr p κ K α} {n : ℕ} (h : SC W c n) (h' : SC W c' n) : SC W (if q then c else c') n := by
  split; exacts [h, h']
theorem drawT {γ : Type} [Fintype γ] [Nonempty γ] (n : ℕ) : SC W (Many.drawT κ K (α := γ)) n := fun d hd => by
  simp only [Many.drawT, StateT.run_lift]
  exact fun _ => hd
theorem mapM {γ : Type} {f : γ → Tr p κ K α} {a : ℕ} (h : ∀ y, SC W (f y) a) (l : List γ) : SC W (l.mapM f) (l.length * a) := by
  induction l with
  | nil => exact SC.pure _ _
  | cons y l ih =>
    rw [List.mapM_cons, List.length_cons, add_mul, one_mul, add_comm]
    exact (h y).bind fun _ => (ih.bind (n := 0) fun _ => SC.pure _ _).mono (by omega)
theorem mapM_count {γ : Type} {f : γ → Tr p κ K α} {a : ℕ} (q : γ → Bool) (h : ∀ y, SC W (f y) (if q y then a else 0)) (l : List γ) :
    SC W (l.mapM f) (l.countP q * a) := by
  induction l with
  | nil => exact SC.pure _ _
  | cons y l ih =>
    rw [List.mapM_cons, List.countP_cons, add_mul]
    exact (h y).bind_le (fun _ => ih.bind (n := 0) fun _ => SC.pure _ _) (by split <;> omega)
end SC
variable (κ K) (wide : Bool) {W : Wt p κ K}
theorem sc_fresh (x : Label × Bytes) : SC W (fresh κ K x) W.cP := by
  unfold fresh; split
  · intro d hd
    simp only [StateT.run_lift]
    exact Costs.lift _ (W.hP _) fun _ => hd
  · exact SC.pure _ _
theorem sc_hashB (x : Label × Bytes) : SC W (hashB κ K wide x) W.cI := by
  unfold hashB
  refine SC.bind_le (sc_fresh κ K x) (fun r => ?_) (n := W.cA) W.hAP
  refine SC.bind_le (SC.get 0) (fun d => ?_) (n := W.cA) (by omega)
  split
  · exact SC.pure _ _
  · split
    · exact (SC.askT _).map
    · exact SC.pure _ _
theorem sc_dig (k : ℕ) (b : Bytes) : SC W (dig κ K wide k b) W.cI := (sc_hashB κ K wide _).map
theorem sc_noteSig (k : ℕ) (b : Bytes) : SC W (noteSig κ K wide k b) W.cI :=
  SC.bind_le (sc_dig κ K wide _ _) (fun _ => SC.bind_le (SC.modify _ (fun d hd => by split; exacts [SC.good_of hd rfl, hd]) 0) (fun _ => SC.pure _ 0) le_rfl) (by omega)
theorem sc_noteKept (k : ℕ) (b : Bytes) : SC W (noteKept κ K wide k b) W.cI :=
  SC.bind_le (sc_dig κ K wide _ _) (fun _ => SC.bind_le (SC.modify _ (fun d hd => by split; exacts [SC.good_of hd rfl, hd]) 0) (fun _ => SC.pure _ 0) le_rfl) (by omega)
theorem sc_purposeT (c : Committee) : SC W (purposeT κ K wide c) W.cI := sc_noteKept κ K wide _ _
theorem sc_recordT (c : Committee) : SC W (recordT κ K wide c) (2 * W.cI) :=
  SC.bind_le (sc_purposeT κ K wide c) (fun _ => sc_noteKept κ K wide _ _) (by omega)
theorem sc_keyNameT (rho t) : SC W (keyNameT κ K wide rho t) W.cI := sc_dig κ K wide _ _
theorem sc_taskNameT (x : Task) : SC W (taskNameT κ K wide x) (6 * W.cI) :=
  SC.step (m := W.cI) (SC.elim _ (SC.pure _ _) fun _ _ => (sc_keyNameT κ K wide _ _).map) (fun _ => SC.step (sc_recordT κ K wide _) (fun _ =>
    SC.step (m := 2 * W.cI) (SC.elim _ (SC.pure _ _) fun _ _ => sc_recordT κ K wide _) (fun _ => (sc_dig κ K wide _ _).mono (by omega)) (by omega))
      (by omega)) (by omega)
theorem Formed.all {c : Committee} (h : Formed p c) : c.all.length ≤ 128 := by simpa [Committee.all, upTo] using h.2.2.2.2.2.1
theorem sc_validT {c : Committee} (h : Formed p c) : SC W (validT κ K wide c) (129 * W.cI) :=
  SC.bind_le (sc_purposeT κ K wide c) (fun _ => SC.bind_le (SC.mapM (fun _ => sc_dig κ K wide _ _) _) (fun _ => SC.pure _ 0) le_rfl)
    (by have := Nat.mul_le_mul_right W.cI h.all; omega)
theorem sc_setShade (x : Shade p) (hx : ShadeOK x) (n : ℕ) : SC W (setShade κ K x) n :=
  SC.modify (fun s => { s with shades := s.shades.set x.n x }) (fun d hd y hy => by
    rcases List.mem_or_eq_of_mem_set hy with h | h
    · exact hd y h
    · exact h ▸ hx) n
theorem sc_statementT (x : Shade p) (r : Pub p) (kind : ℕ) (body : Bytes) : SC W (statementT κ K wide x r kind body) W.cI := sc_dig κ K wide _ _
theorem sc_tagsT (x : Shade p) (r : Pub p) (y : Bytes) (τ) : SC W (tagsT κ K wide x r y τ) (r.D.length * (2 * W.cI)) := by
  unfold tagsT
  refine SC.map ((SC.mapM (a := 2 * W.cI) (fun l => ?_) _).mono (Nat.mul_le_mul_right _ (List.length_filter_le _ _)))
  split
  · exact SC.pure _ _
  · exact SC.bind_le (sc_hashB κ K wide _) (fun _ => (sc_hashB κ K wide _).map) (by omega)
theorem SC.mapP {c : Tr p κ K α} {g : α → β} {n : ℕ} {φ : β → Prop} (h : SC W c n) (hg : ∀ a, φ (g a)) :
    SCP W (c >>= fun a => Pure.pure (g a)) n φ := fun d hd => by
  rw [StateT.run_bind]
  exact Costs.mono (Costs.bind (n := 0) (h d hd) fun r hr => Costs.pure _ ⟨hr, hg r.1⟩ 0) (by omega) fun _ h => h
theorem ShadeOK.with {x y : Shade p} (hx : ShadeOK x) (b : y.com = x.com) (hr : ∀ r, y.phase = .running r → r.D.length < 256) :
    ShadeOK y := ⟨b ▸ hx.1, hr⟩
theorem sc_refresh (x : Shade p) (r : Pub p) : SCP W (refresh κ K x r) W.cS fun o => o.1.D = r.D := by
  unfold refresh statusT
  exact SC.mapP κ K (SC.moveT _ (W.hS _)) fun o => by split <;> rfl
theorem blocks_few {b i members f req} (h : request b i members f = some req) : req.blocks.length < 256 := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, e, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> cases h
  exact (parties_some e).2.2.1
theorem small_parts {x : Shade p} (hx : ShadeOK x) {req : Request} (hq : req.blocks.length < 256) :
    Within (π := primitives p κ K) 128 256 (.parts x.n (groupsOf x req)) :=
  ⟨req.blocks.map (· - 1), by rw [List.length_map]; omega, fun k _ G hG => by
    simp only [groupsOf, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hG
    exact ⟨List.mem_map.2 ⟨_, hG.1, rfl⟩, hG.2 ▸ (Finset.card_le_card (setOf_subset ..)).trans hx.1.1⟩⟩
variable (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
theorem sc_enterT (x : Shade p) (hx : ShadeOK x) (last : Bool) (req : Request) (hq : req.blocks.length < 256) : ∀ (fuel : ℕ) (r0 : Pub p), r0.D.length < 256 →
    SC W (enterT κ K wide H E Ends x last req fuel r0) (fuel * (W.cS + W.cC) + (W.cB + W.cS + (3 + 2 * r0.D.length) * W.cI)) := by
  intro fuel
  induction fuel with
  | zero => intro r0 _; exact SC.pure _ _
  | succ fuel ih =>
    intro r0 hr
    simp only [enterT]
    refine SC.bindP (sc_refresh κ K x r0) (fun o hD => ?_) (n := fuel * (W.cS + W.cC) + W.cC + (W.cB + W.cS + (3 + 2 * r0.D.length) * W.cI)) (by nlinarith)
    obtain ⟨r, halted⟩ := o
    simp only at hD
    have ok (y : Shade p) (b : y.com = x.com) (r' : Pub p) (py : y.phase = .running r') (e : r'.D = r0.D) : ShadeOK y :=
      hx.with b fun r'' h => by rw [py] at h; cases h; rw [e]; exact hr
    have tags (r' : Pub p) (e : r'.D = r0.D) y τ : SC W (tagsT κ K wide x r' y τ) (2 * r0.D.length * W.cI) :=
      (sc_tagsT κ K wide x r' y τ).mono (by rw [e]; nlinarith)
    dsimp only
    split
    · exact SC.bind_le (sc_setShade κ K _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) (by omega)
    split
    · exact SC.bind_le (SC.moveT _ (W.hC _)) (fun _ => (ih _ (by simpa [hD] using hr)).mono (n := fuel * (W.cS + W.cC) + (W.cB + W.cS + (3 + 2 * r0.D.length) * W.cI)) (by simp [hD])) (by nlinarith)
    · split
      · exact SC.bind_le (sc_setShade κ K _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) (by omega)
      · exact SC.bind_le (SC.move _ (small_parts κ K hx hq))
          (fun _ => SC.bind_le (sc_setShade κ K _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) le_rfl) (by nlinarith)
    · exact SC.bind_le (SC.move _) (fun _ => SC.bind_le (sc_statementT κ K wide _ _ _ _) (fun _ =>
        SC.bind_le (tags _ hD _ _) (fun _ => SC.bind_le (sc_setShade κ K _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) le_rfl) le_rfl)
        le_rfl) (by nlinarith)
    · exact SC.bind_le (SC.move _) (fun _ => SC.bind_le (sc_dig κ K wide _ _) (fun _ => SC.bind_le (sc_statementT κ K wide _ _ _ _)
        (fun _ => SC.bind_le (tags _ hD _ _) (fun _ => SC.bind_le (sc_setShade κ K _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) le_rfl)
          le_rfl) le_rfl) le_rfl) (by nlinarith)
    · refine SC.bind_le (SC.move _) (fun _ => SC.bindP (n := W.cI) (sc_refresh κ K x _) (fun ⟨r', h'⟩ e => ?_) le_rfl) (by nlinarith)
      have e : r'.D = r0.D := e.trans hD
      dsimp only
      split
      · exact SC.free (sc_setShade κ K _ (by exact ok _ rfl _ rfl e) 0) fun _ => SC.pure _ _
      · exact SC.bind_le (sc_noteSig κ K wide _ _) (fun _ => SC.free (sc_setShade κ K _ (by exact ok _ rfl _ rfl e) 0) fun _ => SC.pure _ 0) le_rfl
    · exact SC.bind_le (sc_setShade κ K _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) (by omega)
    · refine SC.bind_le (sc_noteKept κ K wide _ _) (fun _ => SC.bind_le (n := W.cI + W.cB) (sc_noteKept κ K wide _ _) (fun _ => ?_) (by omega))
        (n := 2 * W.cI + W.cB) (by nlinarith)
      split
      · exact SC.bind_le (sc_setShade κ K _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) (by omega)
      · exact SC.bind_le (sc_noteSig κ K wide _ _) (fun _ => SC.bind_le (SC.move _) (fun _ =>
          SC.bind_le (sc_setShade κ K _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) le_rfl) le_rfl) (by nlinarith)
    · exact SC.bind_le (sc_setShade κ K _ (by exact ok _ rfl _ rfl hD) 0) (fun _ => SC.pure _ 0) (by omega)
namespace SCP
variable {κ K} {W : Wt p κ K}
theorem bind {c : Tr p κ K α} {f : α → Tr p κ K β} {m n : ℕ} {φ : α → Prop} {ψ : β → Prop} (h : SCP W c m φ)
    (hf : ∀ a, φ a → SCP W (f a) n ψ) : SCP W (c >>= f) (m + n) ψ := fun d hd => by
  rw [StateT.run_bind]
  exact Costs.bind (h d hd) fun r hr => hf r.1 hr.2 r.2 hr.1
theorem mono {c : Tr p κ K α} {m n : ℕ} {φ ψ : α → Prop} (h : SCP W c m φ) (e : m ≤ n) (hφ : ∀ a, φ a → ψ a) : SCP W c n ψ :=
  fun d hd => Costs.mono (h d hd) e fun r hr => ⟨hr.1, hφ _ hr.2⟩
theorem pure {a : α} {ψ : α → Prop} (h : ψ a) (n : ℕ) : SCP W (Pure.pure a : Tr p κ K α) n ψ := fun _ hd => ⟨hd, h⟩
theorem of_SC {c : Tr p κ K α} {n : ℕ} {ψ : α → Prop} (h : SC W c n) (hψ : ∀ a, ψ a) : SCP W c n ψ :=
  fun d hd => Costs.mono (h d hd) le_rfl fun r hr => ⟨hr, hψ _⟩
theorem toSC {c : Tr p κ K α} {n : ℕ} {ψ : α → Prop} (h : SCP W c n ψ) : SC W c n := fun d hd => Costs.mono (h d hd) le_rfl fun _ h => h.1
end SCP
theorem sc_objectionsT (c : Committee) (within : List ℕ) (b : Bytes) (i : ℕ) :
    SCP W (objectionsT κ K wide c within b i) (objs b * W.cI) fun o => ∀ l ∈ o, l.length ≤ objs b ∧ l.Nodup ∧ ∀ y ∈ l, y.1 ∈ within ∧ y.2 ∈ within := by
  unfold objectionsT
  have hl : ((b.length - i) / (2 + sigBytes)) ≤ objs b := Nat.div_le_div_right (Nat.sub_le _ _)
  refine SCP.mono (SCP.bind (SCP.of_SC (SC.mapM (a := W.cI) (fun _ => sc_dig κ K wide _ _) _) (ψ := fun _ => True) fun _ => trivial)
    (n := 0) fun d _ => SCP.pure ?_ 0) (by simp only [List.length_map, List.length_range]; nlinarith) fun _ h => h
  intro l hl'
  split at hl'
  · next ok =>
    cases hl'
    refine ⟨by simpa using hl, .of_map (fun a : ℕ × ℕ => 256 * a.1 + a.2) (by rw [List.map_map]; exact ok.2.2.1.imp ne_of_lt), fun y hy => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
    have := ok.2.2.2 k hk
    rw [List.getD_eq_getElem _ _ hk] at this
    exact ⟨this.2.1, this.2.2.1⟩
  · cases hl'
theorem sc_fitsT (B : Batch) (i l : ℕ) (header parcel : Bytes) : SC W (fitsT κ K wide B i l header parcel) W.cI :=
  SC.bind_le (sc_dig κ K wide _ _) (fun _ => SC.pure _ 0) (by omega)
theorem sc_batchT (x : Task) (name b : Bytes) :
    SCP W (batchT κ K wide x name b) (objs b * W.cI + 256 * W.cI) fun o => ∀ B ∈ o, ∀ y ∈ B.objections, 0 < y.1 ∧ 0 < y.2 := by
  unfold batchT
  split
  next listed hp =>
    have hm := (parties_some hp).2.2.1
    refine SCP.bind (n := 256 * W.cI) (sc_objectionsT κ K wide _ _ _ _) fun o ho => ?_
    split
    next objs =>
      have h2 : SCP W ((List.range listed.length).mapM fun k => dig κ K wide 12 (name ++ byte (listed.getD k 0) ::
          (cut b (1 + listed.length + k * (helloHead + sigBytes)) (helloHead + sigBytes)).take helloHead)) (255 * W.cI) fun _ => True :=
        SCP.of_SC ((SC.mapM (a := W.cI) (fun _ => sc_dig κ K wide _ _) _).mono (by simp only [List.length_range]; nlinarith)) fun _ => trivial
      refine SCP.mono (SCP.bind (n := W.cI) h2 fun _ _ => ?_) (by omega) fun _ h => h
      split
      · exact SCP.mono (SCP.bind (n := 0) (SCP.of_SC (sc_dig κ K wide _ _) (ψ := fun _ => True) fun _ => trivial) fun _ _ =>
          SCP.pure (by
            intro B hB y hy; cases hB
            have := (ho _ rfl).2.2 y hy
            exact ⟨((parties_some hp).2.2.2.2 _ this.1).1, ((parties_some hp).2.2.2.2 _ this.2).1⟩) 0) (by omega) fun _ h => h
      · exact SCP.pure (by intro B hB; cases hB) _
    next => exact SCP.pure (by intro B hB; cases hB) _
  next => exact SCP.pure (by intro B hB; cases hB) _
theorem sc_wellFormedT (x : Shade p) (header b : Bytes) :
    SCP W (wellFormedT κ K wide x header b) (510 * W.cI) fun o => ∀ r ∈ o, r.1.length < 256 ∧ r.2.blocks.length < 256 := by
  unfold wellFormedT
  dsimp only
  split
  next D hp =>
    have hm := (parties_some hp).2.2.1
    split
    next req hq =>
      refine SCP.mono (SCP.bind (n := 0) (SCP.of_SC (SC.mono (n := 510 * W.cI) (SC.mapM (a := 2 * W.cI) (fun k => ?_) _) ?_) (ψ := fun _ => True)
        fun _ => trivial) fun _ _ => SCP.pure ?_ 0) (by omega) fun _ h => h
      · show SC W _ (2 * W.cI)
        try dsimp only
        have e : W.cI + W.cI ≤ 2 * W.cI := by omega
        split
        · exact SC.bind_le (m := W.cI) (n := W.cI) (SC.pure _ _) (fun _ => SC.bind_le (n := 0) (sc_dig (W := W) κ K wide _ _) (fun _ => SC.pure _ 0) (by omega)) e
        · exact SC.bind_le (m := W.cI) (n := W.cI) (sc_fitsT κ K wide _ _ _ _ _) (fun _ => SC.bind_le (n := 0) (sc_dig (W := W) κ K wide _ _) (fun _ => SC.pure _ 0) (by omega)) e
      · simp only [List.length_range]; nlinarith
      · intro r hr; split at hr
        · cases hr; exact ⟨hm, blocks_few hq⟩
        · cases hr
    next => exact SCP.pure (by intro r hr; cases hr) _
  next => exact SCP.pure (by intro r hr; cases hr) _
/-- What the answers to objections cost at most: a digest for each objection, and a move for each member that objects. -/
def answerCost {κ : Fixed} {K : ℕ} (W : Wt p κ K) (b : Bytes) : ℕ := objs b * W.cI + min (objs b) 128 * W.cB
theorem sc_answerT (x : Shade p) (hx : ShadeOK x) (b : Bytes) : SC W (answerT κ K wide x b) (answerCost W b) := by
  unfold answerT
  refine SC.bindP (n := min (objs b) 128 * W.cB) (sc_objectionsT κ K wide _ _ _ _) (fun o ho => ?_) le_rfl
  rcases o with _ | l
  · exact SC.pure _ _
  obtain ⟨few, nd, -⟩ := ho l rfl
  refine SC.bind_le (SC.mapM_count (a := W.cB) (fun a => (x.at a.1).isSome) (fun a => ?_) _) (fun _ => SC.pure _ 0)
    (Nat.mul_le_mul_right _ (le_min (List.countP_le_length.trans ((List.length_filter_le ..).trans few)) ?_))
  · rcases x.at a.1 with _ | j
    · exact SC.pure _ _
    · exact SC.bind_le (SC.move _) (fun _ => SC.pure _ 0) le_rfl
  rw [List.countP_eq_length_filter, ← List.length_map (·.1)]
  refine (List.Nodup.subperm (l₂ := x.com.members.toList.map (Records.Typed.num x.com)) (((nd.filter _).filter _).map_on fun a ha a' ha' e => Prod.ext e ?_)
    fun i hi => ?_).length_le.trans (by simpa using hx.1.1)
  · exact (of_decide_eq_true (List.mem_filter.1 (List.mem_filter.1 ha).1).2).trans
      (of_decide_eq_true (List.mem_filter.1 (List.mem_filter.1 ha').1).2).symm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
    obtain ⟨j, e⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 ha).2
    exact List.mem_map.2 ⟨j, Finset.mem_toList.2 (member_some e).1, (member_some e).2⟩
/-- What entering the program costs at most. -/
def enterCost {κ : Fixed} {K : ℕ} (W : Wt p κ K) : ℕ := 64 * (W.cS + W.cC) + W.cB + W.cS + 513 * W.cI
theorem sc_afterTest (x : Shade p) (hx : ShadeOK x) (last : Bool) (test : Bytes) (D : List ℕ) (hD : D.length < 256) (req : Request)
    (hq : req.blocks.length < 256) (o) : SC W (afterTest κ K wide H E Ends x last test D req o) (enterCost W) := by
  unfold afterTest enterCost
  dsimp only
  split
  · refine SC.free (sc_setShade κ K _ (by exact hx.with rfl fun r h => by cases h) 0) fun _ => ?_
    refine SC.bind_le (SC.mapM (a := W.cI) (fun _ => sc_noteSig κ K wide _ _) _) (fun _ => SC.pure _ 0) ?_
    have := List.length_filter_le (fun i => ((x.at i).bind o.sigs).isSome) D
    nlinarith
  · exact ((sc_enterT κ K wide H E Ends x hx last req hq 64 _ hD).map).mono (by nlinarith)
theorem sc_attestT (x : Shade p) (b : Bytes) : SC W (attestT κ K wide x b) (W.cI + W.cB) := by
  unfold attestT
  split
  · exact SC.pure _ _
  split
  · split
    · exact SC.pure _ _
    · exact SC.bind_le (sc_noteSig κ K wide _ _) (fun _ => SC.bind_le (SC.move _) (fun _ => SC.pure _ 0) le_rfl) le_rfl
  · exact SC.pure _ _
/-- What a message to a running member costs at most. -/
def runCost {κ : Fixed} {K : ℕ} (W : Wt p κ K) (b : Bytes) : ℕ := enterCost W + W.cI + W.cB + W.cS + answerCost W b
theorem sc_runT (x : Shade p) (hx : ShadeOK x) (last : Bool) (r : Pub p) (hr : r.D.length < 256) (kind : ℕ) (b : Bytes) :
    SC W (runT κ K wide H E Ends x last r kind b) (runCost W b) := by
  have go (r' : Pub p) (e : r'.D.length < 256) (x' : Shade p) (hx' : ShadeOK x') (req : Request) (hq : req.blocks.length < 256) :
      SC W (Pure.pure <$> enterT κ K wide H E Ends x' last req 64 r' : Tr p κ K (Except Abort Bytes)) (enterCost W) :=
    ((sc_enterT κ K wide H E Ends x' hx' last req hq 64 r' e).map).mono (by unfold enterCost; nlinarith)
  have moved : SC W (do let (r', _) ← refresh κ K x r; Pure.pure (r.events.length < r'.events.length) : Tr p κ K Bool) W.cS :=
    SC.bind_le (SCP.toSC (sc_refresh κ K x r)) (fun _ => SC.pure _ 0) (by omega)
  have tags y τ : SC W (tagsT κ K wide x r y τ) (510 * W.cI) := (sc_tagsT κ K wide x r y τ).mono (by nlinarith)
  have ok (r' : Pub p) (e : r'.D = r.D) (s) : ShadeOK { x with phase := .running r', stored := s } :=
    hx.with rfl fun r'' h => by cases h; rw [e]; exact hr
  have ok' (r' : Pub p) (e : r'.D = r.D) : ShadeOK { x with phase := .running r' } := ok r' e x.stored
  unfold runT runCost enterCost
  dsimp only
  split
  · exact (sc_answerT κ K wide x hx b).mono (by nlinarith)
  · split
    · split
      · split
        · split
          · exact SC.pure _ _
          · exact SC.bind_le (SC.move _ (small_parts κ K hx (blocks_few ‹_›))) (fun _ => SC.pure _ 0) (by nlinarith)
        · exact SC.pure _ _
      · exact SC.bind_le (SC.move _) (fun _ => SC.bind_le (sc_statementT κ K wide _ _ _ _) (fun _ =>
          SC.bind_le (tags _ _) (fun _ => SC.bind_le (sc_setShade κ K _ (by exact ok' _ rfl) 0) (fun _ => SC.pure _ 0) le_rfl) le_rfl) le_rfl)
          (by nlinarith)
      · exact SC.pure _ _
      · exact SC.pure _ _
    · exact SC.pure _ _
  · split
    · exact SC.bind_le (SC.move _) (fun _ => go r hr x hx _ (blocks_few ‹_›)) (by unfold enterCost; nlinarith)
    · exact SC.pure _ _
  · split
    · split
      · exact SC.pure _ _
      · exact SC.bind_le (SC.move _ (small_parts κ K hx (blocks_few ‹_›))) (fun _ => SC.pure _ 0) (by nlinarith)
    · exact SC.pure _ _
  · split
    · exact SC.bind_le (SC.move _) (fun _ => SC.bind_le moved (fun m => by
        split; exacts [go r hr x hx _ (by decide), SC.pure _ _]) le_rfl) (by unfold enterCost; nlinarith)
    · exact SC.pure _ _
  · repeat' (first | exact SC.pure _ _ | split)
    all_goals exact (SC.bind_le (SC.move _) (fun _ => SC.bind_le moved (fun m => by
      split; exacts [go r hr x hx _ (by decide), SC.pure _ _]) le_rfl) le_rfl).mono (by unfold enterCost; nlinarith)
  · refine SC.bind_le (sc_dig κ K wide _ _) (fun d => ?_) (n := W.cB + enterCost W) (by unfold enterCost; nlinarith)
    split
    · exact SC.pure _ _
    · exact SC.bind_le (SC.move _) (fun _ => go r hr _ (by exact hx.with rfl fun r' h => hx.2 r' h) _ (by decide)) le_rfl
  · repeat' (first | exact SC.pure _ _ | split)
    all_goals exact (SC.bind_le (SC.move _) (fun _ => SC.bind_le moved (fun m => by
      split; exacts [go r hr x hx _ (by decide), SC.pure _ _]) le_rfl) le_rfl).mono (by unfold enterCost; nlinarith)
  · exact SC.bind_le (SC.move _) (fun _ => SC.bind_le (sc_statementT κ K wide _ _ _ _) (fun _ =>
      SC.bind_le (tags _ _) (fun _ => SC.bind_le (sc_setShade κ K _ (by exact ok' _ rfl) 0) (fun _ => SC.pure _ 0) le_rfl) le_rfl) le_rfl)
      (by nlinarith)
  · exact SC.pure _ _
end Gyre.Party.Many
