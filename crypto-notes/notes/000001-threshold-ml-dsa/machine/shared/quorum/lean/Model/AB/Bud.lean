import Model.AB.Defs
/-! Budgets of the simulator. -/
namespace E2E.AB
open MM Fields Classical Skel Skel.Prog E2E.AD E2E.AL E2E.PG
open AW (QS AS)
namespace Bu
variable {α : Type} {u m : Nat}

def cS (u m : Nat) (q : QS Job) : Nat := u * q.isHash + m * q.isMsg
def cV (u m : Nat) (q : VQA) : Nat := u * q.isHash + m * q.isMsg
theorem ask_b {q} {k : AS → FS' α} {n : Nat} (e : cS u m q ≤ n) (h : ∀ a, Budget (cS u m) (k a) 0) : Budget (cS u m) (.ask q k) n :=
  ⟨e, fun a => (h a).mono (Nat.zero_le _)⟩
theorem lift_b {T : Prog Bytes Y α} : ∀ {n}, Budget (fun _ => 1) T n → Budget (cS u m) (liftS T) (u * n) := by
  induction T with
  | ret x => exact fun _ => trivial
  | coin d k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih =>
    intro n h
    have e : cS u m (.hash x) = u := by simp [cS, QS.isHash, QS.isMsg]
    have l : u * 1 ≤ u * n := Nat.mul_le_mul_left _ h.1
    unfold liftS
    refine ⟨by omega, fun a => ?_⟩
    dsimp only; split
    · exact (ih _ (h.2 _)).mono (by rw [e, Nat.mul_sub]; dsimp only; omega)
    · exact budget_fail _ _
theorem get_b (s : SE) {q n} (e : cS u m q ≤ n) : Budget (cS u m) (s.getV q) n := ask_b e fun a => by
  split
  · trivial
  · trivial
  · exact budget_fail _ _
theorem fix_b (s : SE) (E n b c0) {k : SE → LR → FS' α} (h : ∀ s b, Budget (cS u m) (k s b) 0) : Budget (cS u m) (s.fix E n b c0 k) m := by
  have z : ∀ q, QS.isHash q = 0 → QS.isMsg q = 0 → cS u m q ≤ 0 := fun q a b => by simp [cS, a, b]
  unfold SE.fix SE.share; split
  · refine ask_b (by simp [cS, QS.isHash, QS.isMsg]) fun a => ?_
    split
    · exact ask_b (z _ rfl rfl) fun _ => h _ _
    · exact budget_fail _ _
  · refine ask_b (by simp [cS, QS.isHash, QS.isMsg]) fun a => ?_
    split
    · exact ask_b (z _ rfl rfl) fun _ => h _ _
    · exact budget_fail _ _
  · exact ask_b (Nat.le_trans (z _ rfl rfl) (Nat.zero_le _)) fun _ => h _ _
theorem act_b (s : SE) (E j n x) : Budget (cS u m) (s.act E j n x) m := by
  unfold SE.act; split
  · exact budget_fail _ _
  · refine bud_ite (fun _ _ _ => trivial) fun _ => ?_
    dsimp only; split
    · exact bud_ite (fun _ => trivial) fun _ => fix_b _ _ _ _ _ fun _ _ => trivial
    · trivial
theorem entry_b (s : SE) (n i w) : Budget (cS u m) (s.entry n i w) m := by
  cases w <;> simp only [SE.entry] <;> first
    | exact get_b _ (by simp [cS, QS.isHash, QS.isMsg, What.job])
    | exact bud_ite (fun _ => get_b _ (by simp [cS, QS.isHash, QS.isMsg])) fun _ =>
        ask_b (by simp [cS, QS.isHash, QS.isMsg]) fun _ => get_b _ (by simp [cS, QS.isHash, QS.isMsg])
theorem asks_b : ∀ (pl) (s : SE), Budget (cS u m) (SE.asks pl s) 0
  | [], _ => trivial
  | x :: pl, s => by
    unfold SE.asks; split
    · refine bud_ite (fun _ => asks_b pl s) fun _ => ask_b (by simp [cS, QS.isHash, QS.isMsg]) fun a => ?_
      split
      · exact asks_b pl _
      · exact budget_fail _ _
    · exact asks_b pl s
theorem step_b (X E j) (s : SE) (q) : Budget (cS u m) (simE X E j s q) (cV u m q) := by
  unfold simE
  refine bud_ite (fun _ => budget_fail _ _) fun _ => ?_
  cases q with
  | corruption pl ps => exact bud_map ((asks_b pl s).mono (Nat.zero_le _)) _
  | q x N =>
    refine bud_map ?_ _
    have a : m ≤ u * 0 + m * 1 := by omega
    cases x with
    | hash x => exact bud_map ((lift_b (askH_bud x)).mono (Nat.le_add_right _ _)) _
    | new R => exact fun _ _ => trivial
    | join n i l k src => exact (act_b ..).mono a
    | reply n i y => exact (act_b ..).mono a
    | fin n i => exact (act_b ..).mono a
    | peek n i l k => exact (act_b ..).mono a
    | form n i w => exact bud_ite (fun _ => (entry_b ..).mono a) fun _ => trivial
    | encResp n i I y =>
      refine bud_ite (fun _ => get_b _ (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.le_refl _))) fun _ =>
        bud_map ((lift_b (shut_bud ..)).mono (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_right 268 _)) (Nat.le_add_right _ _))) _
      cases y <;> exact Nat.le_max_left 268 _
    | store => trivial
    | forge => trivial
    | guess => exact budget_fail _ _
end Bu
/-- One step of the simulator. -/
theorem simE_bud (X E j) (s : SE) (q) : Budget QS.isHash (simE X E j s q) q.isHash ∧ Budget QS.isMsg (simE X E j s q) q.isMsg := by
  have a := Bu.step_b (u := 1) (m := 0) X E j s q
  have b := Bu.step_b (u := 0) (m := 1) X E j s q
  unfold Bu.cS Bu.cV at a b
  simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at a b
  exact ⟨a, b⟩
theorem hopBB : StmtBB := fun X E j _ _ _ _ a b =>
  ⟨(Budget.via (fun s q => (simE_bud X E j s q).1) a _).bind (m := 0) fun _ => by split; trivial; exact budget_fail _ _,
   (Budget.via (fun s q => (simE_bud X E j s q).2) b _).bind (m := 0) fun _ => by split; trivial; exact budget_fail _ _⟩

end E2E.AB
