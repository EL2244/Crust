import Gyre.Party.Bridge.Proof.CountTr
/-! # The costs of messages, deliveries and moves -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Classical
open Gyre.Engine (Setup Party)
set_option linter.unusedSectionVars false
variable {p : Setup} (κ : Fixed) (wide : Bool) {W : Wt p κ} (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)

theorem ite_SC {α : Type} {κ : Fixed} {W : Wt p κ} {q : Prop} [Decidable q] {c c' : Tr p κ α} {n : ℕ} (h : SC W c n) (h' : SC W c' n) :
    SC W (if q then c else c') n := by split; exacts [h, h']
/-- What one message costs at most, beside its objections. -/
def frameCost {κ : Fixed} (W : Wt p κ) : ℕ := 66 * W.cS + 64 * W.cC + 3 * W.cB + 1023 * W.cI
theorem sc_handleT (x : Shade p) (hx : ShadeOK x) (last : Bool) (kind : ℕ) (b : Bytes) :
    SC W (handleT κ wide H E Ends x last kind b) (frameCost W + answerCost W b) := by
  have split_objs : objs b * W.cI ≤ answerCost W b := Nat.le_add_right ..
  have after (test : Bytes) (D : List ℕ) (hD : D.length < 256) (req o) (k : ℕ) (e : enterCost W ≤ k) :
      SC W (afterTest κ wide H E Ends x last test D req o) k := (sc_afterTest κ wide H E Ends x hx last test D hD req o).mono e
  unfold handleT frameCost
  refine SC.look fun d _ => ?_
  split
  swap
  · exact SC.pure _ _
  split
  · refine SC.stepP (sc_batchT κ wide _ _) (fun o ho => ?_) (by omega)
    rcases o with _ | B
    · exact SC.pure _ _
    have hB := ho B rfl
    dsimp only
    split
    · exact SC.pure _ _
    refine SC.step (SC.moveT _ (W.hB _)) (fun o => ?_) (by omega)
    split
    · refine SC.free (SC.drawT 0) fun _ => SC.free (sc_setShade κ _ (by exact ⟨hB, fun r h => by cases h⟩) 0) fun _ => ?_
      exact SC.step (sc_noteSig κ wide _ _) (fun _ => SC.pure _ _) (by omega)
    · exact SC.pure _ _
  · refine SC.stepP (sc_wellFormedT κ wide _ _ _) (fun o ho => ?_) (by omega)
    rcases o with _ | ⟨D, req⟩
    · exact SC.pure _ _
    exact SC.step (SC.moveT _ (W.hB _)) (fun o => after _ D (ho (D, req) rfl) _ o _ (by unfold enterCost; omega)) (by omega)
  · exact (sc_answerT κ wide x _).mono (by omega)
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
    split
    · exact SC.pure _ _
    exact SC.step (SC.moveT _ (W.hB _)) (fun o => after _ D hD _ o _ (by unfold enterCost; omega)) (by omega)
  · have hD := hx.2 _ ‹x.phase = .running _›
    split
    · exact (sc_runT κ wide H E Ends x hx last _ hD _ b).mono (by unfold runCost enterCost; omega)
    · split
      · exact SC.pure _ _
      split
      swap
      · exact SC.pure _ _
      refine SC.step (SC.moveT _ (W.hB _)) (fun o => ?_) (by omega)
      split
      · exact SC.pure _ _
      refine SC.free (SC.modify _ (by intro d hd; exact SC.good_of hd rfl rfl) 0) fun _ => ?_
      exact SC.free (sc_setShade κ _ (by exact hx.with rfl fun r' h => by cases h; exact hD) 0) fun _ => SC.pure _ _
    · exact SC.pure _ _
  · exact SC.pure _ _
theorem objs_le (b : Bytes) : objs b ≤ b.length / 9 := Nat.div_le_div_left (by norm_num) (by norm_num)
theorem good_seen {d : Desk p} (hd : Good d) (n : ℕ) :
    Good { d with shades := d.shades.modify n fun y => { y with seen := y.seen + 1 } } := ⟨hd.1, fun y hy => by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
  have hk' : k < d.shades.length := by simpa using hk
  have := hd.2 _ (List.getElem_mem hk')
  simp only [List.getElem_modify]
  split
  · exact this
  · exact this⟩
/-- What nine bytes of a delivery cost at most. -/
def unitCost {κ : Fixed} (W : Wt p κ) : ℕ := frameCost W + (W.cI + W.cB)
/-- A cost that pays for each frame, and for the frames after it, pays for a delivery. -/
theorem sc_framesT {cost : ℕ → Bytes → ℕ} (pays : ∀ fuel b, b ≠ [] → ∀ len, number (cut b 4 4) = len →
    ¬ (b.length < 9 ∨ len = 0 ∨ b.length < 8 + len) →
      frameCost W + answerCost W (cut b 8 len).tail + cost fuel (b.drop (8 + len)) ≤ cost (fuel + 1) b) (fuel : ℕ) :
    ∀ (n : ℕ) (last : Except Abort Bytes) (b : Bytes), SC W (framesT κ wide H E Ends fuel n last b) (cost fuel b) := by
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
    have hx := hd.2 x (List.mem_of_getElem? hx)
    dsimp only
    split
    · exact SC.pure _ _
    have pay := pay ‹_›
    split
    · exact (sc_attestT κ wide x _).mono (by unfold frameCost at pay; omega)
    split
    · exact SC.pure _ _
    split
    · exact (ih _ _ _).mono (by omega)
    refine SC.bind_le (sc_handleT κ wide H E Ends x hx _ _ _) (fun o => ?_) pay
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
  have few := Nat.mul_le_mul_right W.cB (min_le_left (objs (cut b 8 len).tail) p.N)
  have hf : frameCost W + answerCost W (cut b 8 len).tail ≤ unitCost W * ((8 + len) / 9) := by
    unfold unitCost answerCost
    rcases hm with h | h
    · nlinarith
    · rw [h] at few ⊢; nlinarith
  rw [List.length_drop]
  exact (Nat.add_le_add_right hf _).trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ hs)
theorem pays_frames (free : W.cI = 0) (fuel : ℕ) (b : Bytes) (ne : b ≠ []) (len : ℕ) (e : number (cut b 4 4) = len)
    (fit : ¬ (b.length < 9 ∨ len = 0 ∨ b.length < 8 + len)) : frameCost W + answerCost W (cut b 8 len).tail +
      (frameCost W + p.N * W.cB) * parsed fuel (b.drop (8 + len)) ≤ (frameCost W + p.N * W.cB) * parsed (fuel + 1) b := by
  obtain ⟨b₀, b', rfl⟩ := List.exists_cons_of_ne_nil ne
  have few := Nat.mul_le_mul_right W.cB (min_le_right (objs (cut (b₀ :: b') 8 len).tail) p.N)
  rw [parsed, e, if_neg fit, mul_add, answerCost, free]
  omega
theorem sc_deliverT {cost : ℕ} (n : ℕ) (b : Bytes) (h : ∀ last, SC W (framesT κ wide H E Ends b.length n last b) cost) :
    SC W (deliverT κ wide H E Ends n b) cost := by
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
  have hx := hs.2 x (List.mem_of_getElem? hx)
  refine SC.free (sc_setShade κ _ (by exact hx.with rfl fun r h => hx.2 r h) 0) fun _ => ?_
  split
  · split
    · exact SC.pure _ _
    · exact SC.free (SC.modify _ (by intro d hd; exact SC.good_of hd rfl rfl) 0) fun _ => SC.pure _ _
  · exact SC.pure _ _
/-- What a move other than a query or a delivery costs at most. -/
def moveCost {κ : Fixed} (W : Wt p κ) : ℕ := p.N * W.cI + p.N * W.cI + 6 * W.cI + W.cB
variable {u : Bytes → ℕ} {cD : ℕ} (hD : ∀ n last b, SC W (framesT κ wide H E Ends b.length n last b) (cD * u b))
include hD
theorem sc_answerB (keys) (x : Party.Move) : SC W (answerB κ wide H E Ends keys x) (weighBy u W.cI cD (moveCost W) x) := by
  cases x
  case hash y => exact sc_hashB κ wide _
  case deliver n b =>
    simp only [answerB, weighBy]
    split
    · exact SC.pure _ _
    · exact sc_deliverT κ wide H E Ends n b fun _ => hD _ _ _
  case link i u =>
    simp only [answerB, weighBy, moveCost]
    refine SC.look fun s _ => ?_
    split
    swap
    · exact SC.pure _ _
    split
    · exact SC.pure _ _
    refine SC.step (sc_noteSig κ wide _ _) (fun _ => SC.step (SC.moveT _ (W.hB _)) (fun _ => ?_) (by omega)) (by omega)
    exact SC.free (SC.modify _ (by intro d hd; exact SC.good_of hd rfl rfl) 0) fun _ => SC.pure _ _
  case record c =>
    simp only [answerB, weighBy, moveCost]
    refine SC.look fun s _ => ?_
    split
    · exact SC.pure _ _
    rename_i hc
    have hc : c.keys.length = p.N := (not_not.1 hc).2.1
    refine SC.step (sc_purposeT κ wide _) (fun _ => SC.step (sc_recordT κ wide _) (fun _ =>
      SC.step (SC.moveT _ (W.hB _)) (fun _ => ?_) (by omega)) (by omega)) (by omega)
    exact SC.free (SC.modify _ (by intro d hd; exact ⟨fun c' h => by cases h; exact hc, hd.2⟩) 0) fun _ => SC.pure _ _
  case join i job =>
    simp only [answerB, weighBy, moveCost]
    refine SC.look fun s hs => ?_
    split
    swap
    · exact SC.pure _ _
    rename_i c hc
    have hc : c.all.length = p.N := by simpa [Committee.all, upTo] using hs.1 c hc
    split
    swap
    · exact SC.pure _ _
    split
    · exact SC.pure _ _
    have valid : SC W (validT κ wide c) (p.N * W.cI + W.cI) := (sc_validT κ wide c).mono (by rw [hc, add_mul, one_mul])
    have noted : SC W (c.all.mapM fun l => noteSig κ wide 9 (c.linkKey l)) (p.N * W.cI) :=
      (SC.mapM (fun _ => sc_noteSig κ wide _ _) _).mono (by rw [hc])
    refine SC.step valid (fun ok => ?_) (by omega)
    refine ite_SC (SC.pure _ _) ?_
    refine SC.step noted (fun _ => SC.step (sc_taskNameT κ wide _) (fun _ => SC.step (SC.moveT _ (W.hB _)) (fun o => ?_) (by omega))
      (by omega)) (by omega)
    split
    swap
    · exact SC.pure _ _
    refine SC.step (sc_noteSig κ wide _ _) (fun _ => SC.free (SC.modify _ ?_ 0) fun _ => SC.pure _ _) (by omega)
    intro d hd
    refine ⟨hd.1, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with h | h
    · exact hd.2 y h
    · rw [List.mem_singleton.1 h]; exact ⟨by simp, fun r h => by cases h⟩
  case approve n ctx m =>
    simp only [answerB, weighBy, moveCost]
    refine SC.look fun s hs => ?_
    split
    · exact SC.pure _ _
    split
    swap
    · exact SC.pure _ _
    rename_i x hx
    have hx := hs.2 x (List.mem_of_getElem? hx)
    split
    swap
    · exact SC.pure _ _
    split
    · exact SC.pure _ _
    split
    · refine SC.step (SC.moveT _ (W.hB _)) (fun _ => SC.step (sc_dig κ wide _ _) (fun _ => ?_) (by omega)) (by omega)
      exact SC.free (sc_setShade κ _ (by exact hx.with rfl fun r h => hx.2 r h) 0) fun _ => SC.pure _ _
    · exact SC.free (sc_setShade κ _ (by exact hx.with rfl fun r h => hx.2 r h) 0) fun _ => SC.pure _ _
  case endorse i name m =>
    simp only [answerB, weighBy, moveCost]
    refine SC.look fun s _ => ?_
    split
    swap
    · exact SC.pure _ _
    split
    · exact SC.pure _ _
    split
    swap
    · exact SC.pure _ _
    have rec' : SC W (s.record.elim (pure []) (recordT κ wide)) (2 * W.cI) := by cases s.record; exacts [SC.pure _ _, sc_recordT κ wide _]
    exact SC.step rec' (fun _ => SC.step (sc_keyNameT κ wide _ _) (fun _ => SC.step (sc_noteSig κ wide _ _) (fun _ =>
      SC.step (SC.moveT _ (W.hB _)) (fun _ => SC.pure _ _) (by omega)) (by omega)) (by omega)) (by omega)
theorem sc_answerBy (keys) (x : Party.Move) : SC W (answerM κ wide H E Ends keys x) (weighBy u W.cI cD (moveCost W) x) := by
  unfold answerM
  refine SC.look fun s _ => SC.free (SC.modify _ (by intro d hd; exact SC.good_of hd rfl rfl) 0) fun _ => ?_
  exact SC.bind_le (sc_answerB κ wide H E Ends hD keys x) (fun _ =>
    SC.free (SC.modify _ (by intro d hd; exact SC.good_of hd rfl rfl) 0) fun _ => SC.pure _ 0) le_rfl
omit hD in
theorem sc_answerM (keys) (x : Party.Move) : SC W (answerM κ wide H E Ends keys x) (weigh W.cI (unitCost W) (moveCost W) x) :=
  (sc_answerBy κ wide H E Ends (u := fun b => b.length / 9 + 1) (fun n last b => (sc_framesT κ wide H E Ends
    (cost := fun _ b => unitCost W * (b.length / 9)) (fun _ b _ len _ => pays_bytes κ b len) _ n last b).mono
    (Nat.mul_le_mul_left _ (Nat.le_succ _))) keys x).mono (by cases x <;> exact le_rfl)
end Gyre.Party.Bridge
