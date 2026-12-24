import Gyre.Party.Many.Proof.CountTr
/-! # The costs of messages, deliveries and moves -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical
open Gyre.Engine (Setup Party)
open Gyre.Party.Bridge (Costs objs parsed)
open Gyre.Records.Typed.Tally (Within)
set_option linter.unusedSectionVars false
variable {p : Setup} (κ : Fixed) (K : ℕ) (wide : Bool) {W : Wt p κ K} (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)

/-- What one message costs at most, beside its objections. -/
def frameCost {κ : Fixed} {K : ℕ} (W : Wt p κ K) : ℕ := 66 * W.cS + 64 * W.cC + 3 * W.cB + 1023 * W.cI
theorem sc_handleT (x : Shade p) (hx : ShadeOK x) (last : Bool) (kind : ℕ) (b : Bytes) :
    SC W (handleT κ K wide H E Ends x last kind b) (frameCost W + answerCost W b) := by
  have split_objs : objs b * W.cI ≤ answerCost W b := Nat.le_add_right ..
  have after (test : Bytes) (D : List ℕ) (hD : D.length < 256) (req : Request) (hq : req.blocks.length < 256) (o) (k : ℕ) (e : enterCost W ≤ k) :
      SC W (afterTest κ K wide H E Ends x last test D req o) k := (sc_afterTest κ K wide H E Ends x hx last test D hD req hq o).mono e
  unfold handleT frameCost
  dsimp only
  split
  · refine SC.stepP (sc_batchT κ K wide _ _ _) (fun o ho => ?_) (by omega)
    rcases o with _ | B
    · exact SC.pure _ _
    have hB := ho B rfl
    dsimp only
    split
    · exact SC.pure _ _
    refine SC.step (SC.move _ ⟨x.com.members, hx.1.1, fun l i h => ?_⟩) (fun o => ?_) (by omega)
    · have := hB _ (by_contra fun n => absurd ((congrArg Option.isSome (if_neg n)).symm.trans h) (by simp) : (Records.Typed.num x.com l, Records.Typed.num x.com i) ∈ B.objections)
      exact ⟨by_contra fun n => this.1.ne' (hx.1.2 l n), by_contra fun n => this.2.ne' (hx.1.2 i n)⟩
    split
    · refine SC.free (SC.drawT 0) fun _ => SC.free (sc_setShade κ K _ (by exact hx.with rfl fun r h => by cases h) 0) fun _ => ?_
      exact SC.step (sc_noteSig κ K wide _ _) (fun _ => SC.pure _ _) (by omega)
    · exact SC.pure _ _
  · refine SC.stepP (sc_wellFormedT κ K wide _ _ _) (fun o ho => ?_) (by omega)
    rcases o with _ | ⟨D, req⟩
    · exact SC.pure _ _
    exact SC.step (SC.move _) (fun o => after _ D (ho (D, req) rfl).1 _ (ho (D, req) rfl).2 o _ (by unfold enterCost; omega)) (by omega)
  · exact (sc_answerT κ K wide x hx _).mono (by omega)
  · split
    swap
    · exact SC.pure _ _
    split
    swap
    · exact SC.pure _ _
    rename_i D hD
    have hD := (parties_some hD).2.2.1
    split
    swap
    · exact SC.pure _ _
    have hq := blocks_few ‹request _ _ _ _ = some _›
    split
    · exact SC.pure _ _
    exact SC.step (SC.move _) (fun o => after _ D hD _ hq o _ (by unfold enterCost; omega)) (by omega)
  · have hD := hx.2 _ ‹x.phase = .running _›
    split
    · exact (sc_runT κ K wide H E Ends x hx last _ hD _ b).mono (by unfold runCost enterCost; omega)
    · split
      · exact SC.pure _ _
      split
      swap
      · exact SC.pure _ _
      refine SC.step (SC.move _) (fun o => ?_) (by omega)
      split
      · exact SC.pure _ _
      refine SC.free (SC.modify _ (by intro d hd; exact SC.good_of hd rfl) 0) fun _ => ?_
      exact SC.free (sc_setShade κ K _ (by exact hx.with rfl fun r' h => by cases h; exact hD) 0) fun _ => SC.pure _ _
    · exact SC.pure _ _
  · exact SC.pure _ _
theorem good_seen {d : Desk p} (hd : DeskOK d) (n : ℕ) :
    DeskOK { d with shades := d.shades.modify n fun y => { y with seen := y.seen + 1 } } := fun y hy => by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
  have hk' : k < d.shades.length := by simpa using hk
  have := hd _ (List.getElem_mem hk')
  simp only [List.getElem_modify]
  split
  · exact this
  · exact this
/-- What nine bytes of a delivery cost at most. -/
def unitCost {κ : Fixed} {K : ℕ} (W : Wt p κ K) : ℕ := frameCost W + (W.cI + W.cB)
/-- A cost that pays for each frame, and for the frames after it, pays for a delivery. -/
theorem sc_framesT {cost : ℕ → Bytes → ℕ} (pays : ∀ fuel b, b ≠ [] → ∀ len, number (cut b 4 4) = len →
    ¬ (b.length < 9 ∨ len = 0 ∨ b.length < 8 + len) →
      frameCost W + answerCost W (cut b 8 len).tail + cost fuel (b.drop (8 + len)) ≤ cost (fuel + 1) b) (fuel : ℕ) :
    ∀ (n : ℕ) (last : Except Abort Bytes) (b : Bytes), SC W (framesT κ K wide H E Ends fuel n last b) (cost fuel b) := by
  induction fuel with
  | zero => intro n last b; unfold framesT; exact SC.pure _ _
  | succ fuel ih =>
    intro n last b
    rcases b with _ | ⟨b₀, b'⟩
    · unfold framesT; exact SC.pure _ _
    have pay := pays fuel _ (List.cons_ne_nil b₀ b') _ rfl
    unfold framesT
    generalize b₀ :: b' = b at pay
    refine SC.look fun d hd => ?_
    split
    swap
    · exact SC.pure _ _
    rename_i x hx
    have hx := hd x (List.mem_of_getElem? hx)
    dsimp only
    split
    · exact SC.pure _ _
    have pay := pay ‹_›
    split
    · exact (sc_attestT κ K wide x _).mono (by unfold frameCost at pay; omega)
    split
    · exact SC.pure _ _
    split
    · exact (ih _ _ _).mono (by omega)
    refine SC.bind_le (sc_handleT κ K wide H E Ends x hx _ _ _) (fun o => ?_) pay
    split
    · exact SC.free (SC.modify _ (by intro d hd; exact good_seen hd n) 0) fun _ => ih _ _ _
    · exact SC.pure _ _
theorem pays_bytes (b : Bytes) (len : ℕ) (fit : ¬ (b.length < 9 ∨ len = 0 ∨ b.length < 8 + len)) :
    frameCost W + answerCost W (cut b 8 len).tail + unitCost W * ((b.drop (8 + len)).length / 9) ≤ unitCost W * (b.length / 9) := by
  have hm : objs (cut b 8 len).tail + 1 ≤ (8 + len) / 9 ∨ objs (cut b 8 len).tail = 0 := by
    have : (cut b 8 len).tail.length ≤ len := by simp [cut]
    show _ / 4629 + 1 ≤ _ ∨ _ / 4629 = 0
    omega
  have h9 : 1 ≤ (8 + len) / 9 := by omega
  have hs : (8 + len) / 9 + (b.length - (8 + len)) / 9 ≤ b.length / 9 := by omega
  have few := Nat.mul_le_mul_right W.cB (min_le_left (objs (cut b 8 len).tail) 128)
  have hf : frameCost W + answerCost W (cut b 8 len).tail ≤ unitCost W * ((8 + len) / 9) := by
    unfold unitCost answerCost
    rcases hm with h | h
    · nlinarith
    · rw [h] at few ⊢; nlinarith
  rw [List.length_drop]
  exact (Nat.add_le_add_right hf _).trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ hs)
theorem pays_frames (free : W.cI = 0) (fuel : ℕ) (b : Bytes) (ne : b ≠ []) (len : ℕ) (e : number (cut b 4 4) = len)
    (fit : ¬ (b.length < 9 ∨ len = 0 ∨ b.length < 8 + len)) : frameCost W + answerCost W (cut b 8 len).tail +
      (frameCost W + 128 * W.cB) * parsed fuel (b.drop (8 + len)) ≤ (frameCost W + 128 * W.cB) * parsed (fuel + 1) b := by
  obtain ⟨b₀, b', rfl⟩ := List.exists_cons_of_ne_nil ne
  have few := Nat.mul_le_mul_right W.cB (min_le_right (objs (cut (b₀ :: b') 8 len).tail) 128)
  rw [parsed, e, if_neg fit, mul_add, answerCost, free]
  omega
theorem sc_deliverT {cost : ℕ} (n : ℕ) (b : Bytes) (h : ∀ last, SC W (framesT κ K wide H E Ends b.length n last b) cost) :
    SC W (deliverT κ K wide H E Ends n b) cost := by
  unfold deliverT
  refine SC.look fun d _ => ?_
  split
  swap
  · exact SC.pure _ _
  refine SC.bind_le (h _) (fun o => ?_) (n := 0) le_rfl
  refine SC.free (by split <;> first | exact (SC.get 0).map | exact SC.pure _ _) fun y => SC.look fun s hs => ?_
  split
  swap
  · exact SC.pure _ _
  rename_i x hx
  have hx := hs x (List.mem_of_getElem? hx)
  refine SC.free (sc_setShade κ K _ (by exact hx.with rfl fun r h => hx.2 r h) 0) fun _ => ?_
  split
  · exact SC.free (SC.modify _ (by intro d hd; exact SC.good_of hd rfl) 0) fun _ => SC.pure _ _
  · exact SC.pure _ _
theorem SC.forIn {γ : Type} {f : γ → PUnit → Tr p κ K (ForInStep PUnit)} {a : ℕ} (l : List γ) (h : ∀ y ∈ l, ∀ u, SC W (f y u) a) (u : PUnit) :
    SC W (forIn l u f) (l.length * a) := by
  induction l with
  | nil => exact SC.pure _ _
  | cons y l ih =>
    rw [List.forIn_cons, List.length_cons, add_mul, one_mul, add_comm]
    refine (h y List.mem_cons_self u).bind fun r => ?_
    cases r
    · exact SC.pure _ _
    · exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)
theorem sc_taskT {x : Task} (hw : Formed p x.who) (ht : ∀ d ∈ x.target, Formed p d) : SC W (taskT κ K wide x) (260 * W.cI) :=
  SC.step (sc_validT κ K wide hw) (fun _ => SC.step (m := 131 * W.cI) (SC.elim _ (SC.pure _ _) fun c hc => SC.step (sc_validT κ K wide (ht c hc))
    (fun _ => SC.step (sc_recordT κ K wide _) (fun _ => SC.pure _ _) (by omega)) (by omega)) (fun _ => SC.pure _ _) (by omega)) (by omega)
/-- What a move other than a query or a delivery costs at most. -/
def moveCost {κ : Fixed} {K : ℕ} (W : Wt p κ K) : ℕ := 528 * W.cI + W.cB
variable {u : Bytes → ℕ} {cD : ℕ} (hD : ∀ n last b, SC W (framesT κ K wide H E Ends b.length n last b) (cD * u b))
include hD
theorem sc_answerB (keys) (x : Move p) : SC W (answerB κ K wide H E Ends keys x) (weighBy u W.cI cD (moveCost W) x) := by
  cases x
  case hash y => exact sc_hashB κ K wide _
  case deliver n b =>
    simp only [answerB, weighBy]
    split
    · exact SC.pure _ _
    · exact sc_deliverT κ K wide H E Ends n b fun _ => hD _ _ _
  case link j c old =>
    simp only [answerB, weighBy, moveCost]
    refine SC.look fun s _ => ?_
    split
    · exact SC.pure _ _
    rename_i ho
    have ho : ∀ o ∈ old, Formed p o := (not_not.1 ho).2.2.2.1
    refine SC.step (sc_purposeT κ K wide _) (fun _ => SC.step (m := 129 * W.cI) (SC.elim _ (SC.pure _ _) fun o e => sc_validT κ K wide (ho o e))
      (fun _ => SC.step (m := 2 * W.cI) (SC.elim _ (SC.pure _ _) fun _ _ => sc_recordT κ K wide _) (fun _ => SC.ite (SC.pure _ _) ?_) (by omega))
      (by omega)) (by omega)
    refine SC.step (m := W.cI) (SC.elim _ (SC.pure _ _) fun _ _ => (sc_purposeT κ K wide _).map) (fun _ => SC.step (SC.move _) (fun o => ?_) (by omega))
      (by omega)
    split
    swap
    · exact SC.pure _ _
    exact SC.step (sc_noteSig κ K wide _ _) (fun _ => SC.free (SC.modify _ (by intro d hd; exact SC.good_of hd rfl) 0) fun _ => SC.pure _ _) (by omega)
  case join j c job =>
    simp only [answerB, weighBy, moveCost]
    refine SC.look fun s hs => ?_
    split
    · exact SC.pure _ _
    rename_i hc
    have hc : Formed p c := (not_not.1 hc).1
    refine SC.step (sc_purposeT κ K wide _) (fun _ => ?_) (by omega)
    split
    swap
    · exact SC.pure _ _
    split
    · exact SC.pure _ _
    rename_i a _ ht
    generalize e : job.task c wide _ = task at ht ⊢
    have ht : ∀ d ∈ task.target, Formed p d := (not_not.1 ht).1
    have hw : Formed p task.who := by rw [← e]; cases job <;> exact hc
    have noted : SC W (forIn (c :: task.target.toList) PUnit.unit fun d _ => do
        let _ ← d.all.mapM fun l => noteKept κ K wide 9 (d.linkKey l); pure (ForInStep.yield PUnit.unit) : Tr p κ K PUnit) (256 * W.cI) :=
      (SC.forIn κ K (a := 128 * W.cI) _ (fun d hd _ => SC.step (SC.mapM (fun _ => sc_noteKept κ K wide _ _) _) (fun _ => SC.pure _ _)
        (Nat.mul_le_mul_right _ (Formed.all ((List.mem_cons.1 hd).elim (· ▸ hc) fun h => ht d (Option.mem_toList.1 h))))) _).mono
        (by have := task.target.length_toList_le; rw [List.length_cons]; nlinarith)
    refine SC.step (sc_taskT κ K wide hw ht) (fun _ => SC.step (sc_recordT κ K wide _) (fun _ => SC.step (m := 2 * W.cI)
      (SC.elim _ (SC.pure _ _) fun _ _ => (sc_recordT κ K wide _).map) (fun _ => SC.ite (SC.pure _ _) ?_) (by omega)) (by omega)) (by omega)
    refine SC.step noted (fun _ => SC.step (sc_taskNameT κ K wide _) (fun _ => SC.step (SC.move _) (fun o => ?_) (by omega))
      (by omega)) (by omega)
    split
    swap
    · exact SC.pure _ _
    refine SC.step (sc_noteSig κ K wide _ _) (fun _ => SC.free (SC.modify _ ?_ 0) fun _ => SC.pure _ _) (by omega)
    intro d hd y hy
    rcases List.mem_append.1 hy with h | h
    · exact hd y h
    · rw [List.mem_singleton.1 h]; exact ⟨few_seats _ _ _ _ hc.2.2.2.2.2.1, fun r h => by cases h⟩
  case receive j c old next b n =>
    simp only [answerB, weighBy, moveCost]
    refine SC.look fun s hs => ?_
    split
    · exact SC.pure _ _
    rename_i hc
    obtain ⟨-, -, hc, hn, -⟩ := not_not.1 hc
    refine SC.step (sc_noteKept κ K wide _ _) (fun _ => SC.step (sc_noteKept κ K wide _ _) (fun _ => SC.ite (SC.pure _ _)
      (SC.step (sc_purposeT κ K wide _) (fun _ => ?_) (by omega))) (by omega)) (by omega)
    split
    swap
    · exact SC.pure _ _
    refine SC.step (sc_taskT κ K wide hc fun d hd => by cases hd; exact hn) (fun _ => SC.ite (SC.pure _ _) ?_) (by omega)
    split
    swap
    · exact SC.pure _ _
    exact SC.ite (SC.pure _ _) (SC.step (SC.move _) (fun _ => SC.ite (SC.pure _ _) (SC.step (sc_recordT κ K wide _) (fun _ =>
      SC.step (sc_noteSig κ K wide _ _) (fun _ => SC.free (SC.modify _ (by intro d hd; exact SC.good_of hd rfl) 0) fun _ => SC.pure _ _) (by omega))
      (by omega))) (by omega))
  case erase j name =>
    simp only [answerB, weighBy]
    refine SC.look fun s hs => ?_
    split
    · exact SC.free (SC.modify _ (by intro d hd; exact SC.good_of hd rfl) 0) fun _ => SC.pure _ _
    · exact SC.pure _ _
  case approve n ctx m =>
    simp only [answerB, weighBy, moveCost]
    refine SC.look fun s hs => ?_
    split
    · exact SC.pure _ _
    split
    swap
    · exact SC.pure _ _
    rename_i x hx
    have hx := hs x (List.mem_of_getElem? hx)
    split
    swap
    · exact SC.pure _ _
    split
    · exact SC.pure _ _
    split
    · refine SC.step (SC.move _) (fun _ => SC.step (sc_dig κ K wide _ _) (fun _ => ?_) (by omega)) (by omega)
      exact SC.free (sc_setShade κ K _ (by exact hx.with rfl fun r h => hx.2 r h) 0) fun _ => SC.pure _ _
    · exact SC.free (sc_setShade κ K _ (by exact hx.with rfl fun r h => hx.2 r h) 0) fun _ => SC.pure _ _
  case endorse i r k m =>
    simp only [answerB, weighBy, moveCost]
    exact SC.ite (SC.pure _ _) (SC.step (sc_keyNameT κ K wide _ _) (fun _ => SC.step (sc_noteSig κ K wide _ _) (fun _ =>
      SC.step (SC.move _) (fun _ => SC.pure _ _) (by omega)) (by omega)) (by omega))
theorem sc_answerBy (keys) (x : Move p) : SC W (answerM κ K wide H E Ends keys x) (weighBy u W.cI cD (moveCost W) x) := by
  unfold answerM
  refine SC.look fun s _ => SC.free (SC.modify _ (by intro d hd; exact SC.good_of hd rfl) 0) fun _ => ?_
  exact SC.bind_le (sc_answerB κ K wide H E Ends hD keys x) (fun _ =>
    SC.free (SC.modify _ (by intro d hd; exact SC.good_of hd rfl) 0) fun _ => SC.pure _ 0) le_rfl
omit hD in
theorem sc_answerM (keys) (x : Move p) : SC W (answerM κ K wide H E Ends keys x) (weigh W.cI (unitCost W) (moveCost W) x) :=
  (sc_answerBy κ K wide H E Ends (u := fun b => b.length / 9 + 1) (fun n last b => (sc_framesT κ K wide H E Ends
    (cost := fun _ b => unitCost W * (b.length / 9)) (fun _ b _ len _ => pays_bytes κ K b len) _ n last b).mono
    (Nat.mul_le_mul_left _ (Nat.le_succ _))) keys x).mono (by cases x <;> exact le_rfl)
end Gyre.Party.Many
