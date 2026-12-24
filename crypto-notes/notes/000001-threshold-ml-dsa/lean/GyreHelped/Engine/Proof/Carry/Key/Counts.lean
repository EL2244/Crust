import GyreHelped.Engine.Proof.Carry.Key.Defs
import GyreHelped.Engine.Proof.Basic
import GyreHelped.Engine.Proof.Carry.Step.Frame
import GyreHelped.Engine.Proof.Key.Counts
/-! # The counts that key generation deals

Key generation deals five times, with counts that no input changes (`keyCount`): the forms, batch 1, its check, batch 2 and its
check. So a helper's dealing after a view has the counts of its number (`keyAt_deal`), and in every reached state a helper's process
keeps those counts (`Reached.keyCounts`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {S α β : Type}

/-! ## Plans whose dealings have given counts -/

/-- Along inputs of the right lengths, the plan's dealing number `m` (counting from the given number) has the counts `cnt m`, with
`m < cap`; `fin` holds where it passes. -/
def Deals (cnt : ℕ → Deal.Count) (cap : ℕ) (fin : α → ℕ → Prop) : Plan κ S α → ℕ → Prop
  | .deal r k c, m => (⟨r, k⟩ : Deal.Count) = cnt m ∧ m < cap ∧ Deals cnt cap fin c (m + 1)
  | .show v k, m => ∀ o, o.length = v.length → Deals cnt cap fin (k o) m
  | .echo c, m => Deals cnt cap fin c m
  | .take c, m => Deals cnt cap fin c m
  | .list _ k, m => ∀ ps, Deals cnt cap fin (k ps) m
  | .coin _ k, m => ∀ r, Deals cnt cap fin (k r) m
  | .sealed _ k, m => ∀ ps, Deals cnt cap fin (k ps) m
  | .pass a, m => fin a m
  | .stop, _ => True

section Deals
variable {cnt : ℕ → Deal.Count} {cap : ℕ}
theorem Deals.after {fin : α → ℕ → Prop} {c : Plan κ S α} {m : ℕ} (h : Deals cnt cap fin c m) (i : Input κ) :
    Deals cnt cap fin (c.after i) (m + dealsIn [i]) := by
  cases c <;> cases i <;> simp only [Plan.after] <;> (try split_ifs with hl) <;>
    first | trivial | exact h | exact h.2.2 | exact h _ | exact h _ hl
theorem Deals.run {fin : α → ℕ → Prop} {c : Plan κ S α} {m : ℕ} (h : Deals cnt cap fin c m) (W : List (Input κ)) :
    Deals cnt cap fin (c.run W) (m + dealsIn W) := by
  induction W generalizing c m with
  | nil => exact h
  | cons i W ih =>
    have e : m + dealsIn (i :: W) = m + dealsIn [i] + dealsIn W := by cases i <;> simp [dealsIn] <;> omega
    rw [e]
    exact ih (h.after i)
theorem Deals.bind {fin : β → ℕ → Prop} {c : Plan κ S α} {k : α → Plan κ S β} {m : ℕ}
    (h : Deals cnt cap (fun a m => Deals cnt cap fin (k a) m) c m) : Deals cnt cap fin (c.bind k) m := by
  induction c generalizing m with
  | deal r c' k' ih => exact ⟨h.1, h.2.1, ih h.2.2⟩
  | «show» v k' ih => exact fun o ho => ih o (h o ho)
  | echo k' ih => exact ih h
  | take k' ih => exact ih h
  | list v k' ih => exact fun o => ih o (h o)
  | coin t k' ih => exact fun r => ih r (h r)
  | sealed v k' ih => exact fun o => ih o (h o)
  | pass a => exact h
  | stop => trivial
/-- The entries of `Hide.dealings` are the given counts. -/
theorem Deals.dealings {fin : α → ℕ → Prop} {c : Plan κ S α} {m : ℕ} (h : Deals cnt cap fin c m) (V : List (Input κ)) {k : ℕ}
    {x : Deal.Count} (hx : (Hide.dealings c V)[k]? = some x) : x = cnt (m + k) ∧ m + k < cap := by
  induction V generalizing c m k with
  | nil =>
    cases c with
    | deal r n c =>
      cases k with
      | zero => exact ⟨(Option.some.inj hx).symm.trans h.1, h.2.1⟩
      | succ k => cases hx
    | _ => cases hx
  | cons i V ih =>
    change (Hide.dealAt c ++ Hide.dealings (c.after i) V)[k]? = some x at hx
    cases c with
    | deal r n c =>
      cases k with
      | zero => exact ⟨(Option.some.inj hx).symm.trans h.1, h.2.1⟩
      | succ k =>
        have h' : Deals cnt cap fin ((Plan.deal r n c).after i) (m + 1) := by cases i <;> first | exact h.2.2 | trivial
        have := ih h' (k := k) hx
        rwa [Nat.add_assoc, Nat.add_comm 1 k] at this
    | _ =>
      refine ih (m := m) ?_ hx
      have h' := h.after i
      cases i <;> first | exact h' | trivial

variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
theorem deals_folds {fin : α → ℕ → Prop} (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) {m : ℕ}
    (hl : ∀ i F G H, Deals cnt cap fin (last i F G H) m) :
    ∀ fuel f i len u v z, Deals cnt cap fin (foldsTo g pub τ' last fuel f i len u v z) m := by
  intro fuel
  induction fuel with
  | zero => intros; trivial
  | succ fuel ih =>
    intro f i len u v z
    unfold foldsTo
    split_ifs
    · unfold fold coinPlan
      intro o _ ps r
      dsimp only
      split_ifs
      · trivial
      · exact ih _ _ _ _ _ _
    · unfold fold coinPlan
      intro o _ ps r
      dsimp only
      split_ifs
      · trivial
      · exact hl _ _ _ _
theorem deals_check {fin : α → ℕ → Prop} (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α)
    {m P : ℕ} (hP : (log.map (·.1.pairs.length)).sum = P)
    (hc : (⟨(checkCounts g.κ P).1, (checkCounts g.κ P).2⟩ : Deal.Count) = cnt m) (hm : m < cap)
    (hk : Deals cnt cap fin k (m + 1)) : Deals cnt cap fin (check g pub n τ τ' log k) m := by
  simp only [check_to]
  unfold checkTo
  dsimp only
  split_ifs
  · trivial
  · refine ⟨by rw [hP]; exact hc, hm, ?_⟩
    unfold coinPlan
    refine fun _ γ => deals_folds g pub τ' _ (fun i F G H => ?_) _ _ _ _ _ _ _
    unfold lastOpen
    intro δ ps
    dsimp only
    split_ifs
    · exact hk
    · trivial
omit [AddCommGroup S] [Module Fq S] in
theorem pairs_zip {v : List (Show S)} {o : List (Fin κ → Fq)} (h : o.length = v.length) {d : ℕ} (hd : ∀ y ∈ v, y.pairs.length = d) :
    ((v.zip o).map (·.1.pairs.length)).sum = v.length * d := by
  rw [List.sum_eq_card_nsmul _ d, List.length_map, List.length_zip, h, min_self, smul_eq_mul]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact hd _ (List.of_mem_zip hy).1
end Deals

section Key
variable [AddCommGroup S] [Module Fq S] (N d M h : ℕ) (pub : (Fin 1 → Fq) →ₗ[Fq] S)
/-- Batch 1 makes the dealings number 1 and 2. -/
theorem deals_batch1 {cap : ℕ} (hcap : 2 < cap) {fin : Option (Key.Out1 S) → ℕ → Prop} (τ τ' : ℕ → S) (hk : ∀ a, fin a 3) :
    Deals (keyCount N d) cap fin (batch (Key.geo M h) pub Key.tapeLen Key.showLen τ τ' (Key.circuit pub τ)) 1 := by
  unfold batch
  split_ifs
  · trivial
  refine ⟨rfl, by omega, ?_⟩
  unfold Key.circuit
  intro o₁ h₁ o₂ h₂
  refine deals_check (Key.geo M h) pub _ _ _ _ _ (P := Key.showLen) ?_ rfl hcap (hk _)
  rw [List.map_append, List.sum_append, List.nil_append, pairs_zip h₁ (d := 1), pairs_zip h₂ (d := 1)]
  · simp only [List.length_append, List.length_map, List.length_range, Key.showLen]
  · intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    rfl
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy <;> rfl
/-- Batch 2 makes the dealings number 3 and 4. -/
theorem deals_batch2 (sl : Key.Slots L) {fin : (Fin N → Fin 256 → Fin sl.d → S) → ℕ → Prop} (K : Fin N → Fin L.ℓ → Fin sl.d → S)
    (B : Fin 256 → Fin sl.d → S) (τ τ' : ℕ → S) (hk : ∀ a, fin a 5) :
    Deals (keyCount N sl.d) 5 fin (batch (Key.geo M h) pub (N * 256 * sl.d) (N * 256 * sl.d) τ τ' (Key.products pub sl N K B τ)) 3 := by
  unfold batch
  split_ifs
  · trivial
  refine ⟨rfl, by omega, ?_⟩
  unfold Key.products
  intro o ho
  refine deals_check (Key.geo M h) pub _ _ _ _ _ (P := N * 256 * sl.d * sl.d) ?_ rfl (by omega) (hk _)
  rw [List.nil_append, pairs_zip ho (d := sl.d), List.length_mapIdx, Key.length_prodShows]
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hy
  have hm := List.getElem_mem hi
  generalize (Key.prodShows sl N K B)[i] = z at hm ⊢
  unfold Key.prodShows at hm
  simp only [List.mem_flatMap, List.mem_map] at hm
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hm
  simp [Key.Slots.mulShow]
/-- Key generation makes five dealings, with the counts `keyCount`. -/
theorem deals_keyPlan (sl : Key.Slots L) (levels : List ℕ) (expandA : Rho → Mat) (F : Key.Forms S N M L.ℓ sl.d)
    (τ₁ τ₁' τ₂ τ₂' : ℕ → S) : Deals (keyCount N sl.d) 5 (fun _ _ => True)
      (.deal 0 0 <| Key.plan sl N M h levels expandA pub F τ₁ τ₁' τ₂ τ₂') 0 := by
  unfold Key.plan
  refine ⟨rfl, by omega, Deals.bind (deals_batch1 N sl.d M h pub (by omega) _ _ fun o => ?_)⟩
  cases o with
  | none => trivial
  | some o =>
    unfold Key.rest Key.formPlan
    intro _ δ ps
    dsimp only
    split_ifs
    · intro pr
      dsimp only
      split_ifs
      · exact fun pt => Deals.bind (deals_batch2 N M h pub sl _ _ _ _ fun _ => trivial)
      · trivial
    · trivial
end Key

/-- The dealings of batch 1 along any view have the counts of key generation's dealings 1 and 2, and there are no more. -/
theorem batch1Skel_dealings (p : Setup) (d : ℕ) (V : List (Input 1)) (k : ℕ) :
    ((Hide.dealings (batch1Skel p) V).getD k ⟨0, 0⟩ = ⟨0, 0⟩ ∨
      (Hide.dealings (batch1Skel p) V).getD k ⟨0, 0⟩ = keyCount p.N d (k + 1)) ∧
    (2 ≤ k → (Hide.dealings (batch1Skel p) V).getD k ⟨0, 0⟩ = ⟨0, 0⟩) := by
  have h := deals_batch1 (S := PUnit) p.N d p.M p.h 0 (cap := 3) (by omega) (fin := fun _ _ => True) 0 0 fun _ => trivial
  rw [List.getD_eq_getElem?_getD]
  cases e : (Hide.dealings (batch1Skel p) V)[k]? with
  | none => exact ⟨.inl rfl, fun _ => rfl⟩
  | some x =>
    obtain ⟨h1, h2⟩ := h.dealings V e
    exact ⟨.inr (by rw [Option.getD_some, h1, Nat.add_comm]), fun hk => by omega⟩

section Game
variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)
/-- A helper's dealing in key generation after a view has the counts of its number, below five. -/
theorem keyAt_deal (x : Proc p 1) {W : List (Input 1)} {r k : ℕ} {c : Plan 1 Fq (KeyOut p L sl)}
    (h : x.keyAt E sl ω W = .deal r k c) : (⟨r, k⟩ : Deal.Count) = keyCount p.N sl.d (dealsIn W) ∧ dealsIn W < 5 := by
  have hd : Deals (keyCount p.N sl.d) 5 (fun _ _ => True) (x.keyPlan E sl ω W) 0 := by
    unfold Proc.keyPlan
    split
    · exact deals_keyPlan _ _ _ _ sl _ _ _ _ _ _ _
    · trivial
  have := hd.run W
  rw [Nat.zero_add, ← Proc.keyAt, h] at this
  exact ⟨this.1, this.2.1⟩

/-- How a move changes the processes of key generation: each is as it was, or new, or a holder's, or made one step. -/
def KeyMoved (s s' : State p L) : Prop := ∀ x' ∈ s'.keys, x' ∈ s.keys ∨ (x'.view = [] ∧ x'.counts = []) ∨ x'.party.isRight ∨
  ∃ x j mk said said', x ∈ s.keys ∧ Stepped mk j (x.keyAt E sl ω x.view) x said x' said'
theorem keyMoved_same {s s' : State p L} (h : s'.keys = s.keys) : KeyMoved E sl ω s s' := fun _ hx => .inl (h ▸ hx)
theorem procStep_keyMoved {Q : Type} {R : Q → Type} (plant : Plant p L) (mv : Move p L) (n : PId) (s : State p L) :
    Leaves (fun y => KeyMoved E sl ω s y.2) (procStep (Q := Q) (R := R) E sl plant ω mv n s) := by
  cases n with
  | inl n =>
    unfold procStep
    dsimp only
    split
    · split
      · exact leaves_map _ (leaves_all _ fun y => keyMoved_same E sl ω rfl)
      · exact keyMoved_same E sl ω rfl
    · exact keyMoved_same E sl ω rfl
  | inr n =>
    cases hx : s.keys[n]? with
    | none => unfold procStep; simp only [hx]; exact keyMoved_same E sl ω rfl
    | some x =>
      have hm := List.mem_of_getElem? hx
      cases hp : x.party with
      | inl j =>
        rw [procStep_key E sl plant ω mv hx hp]
        refine leaves_map _ (leaves_mono (stepPlan_stepped _ _ _ _ _ _ _ _) fun y hy x' hx' => ?_)
        obtain ⟨b, l, e, -⟩ := keyPre_spec mv (x.keyAt E sl ω x.view) x j s
        rw [e] at hx'
        rcases List.mem_or_eq_of_mem_set hx' with h | rfl
        · exact .inl h
        · exact .inr (.inr (.inr ⟨x, _, _, _, _, hm, hy⟩))
      | inr i =>
        unfold procStep
        simp only [hx, hp]
        split
        · split_ifs
          · intro x' hx'
            rcases List.mem_or_eq_of_mem_set hx' with h | rfl
            · exact .inl h
            · exact .inr (.inr (.inl rfl))
          · exact keyMoved_same E sl ω rfl
        · exact keyMoved_same E sl ω rfl
theorem answer_keyMoved {Q : Type} {R : Q → Type} (plant : Plant p L) (mv : Move p L) (s : State p L) :
    Leaves (fun y => KeyMoved E sl ω s y.2) (answerWith (Q := Q) (R := R) H E sl plant ω mv s) := by
  cases mv with
  | coin x => exact leaves_map _ (leaves_all _ fun _ => keyMoved_same E sl ω rfl)
  | oracle x => exact leaves_map _ (leaves_all _ fun _ => keyMoved_same E sl ω rfl)
  | start j r t =>
    simp only [answerWith]; split
    · split_ifs <;> exact keyMoved_same E sl ω rfl
    · exact keyMoved_same E sl ω rfl
  | keygen x r =>
    simp only [answerWith]; split_ifs
    · intro x' hx'
      rcases List.mem_append.1 hx' with h | h
      · exact .inl h
      · rw [List.mem_singleton.1 h]; exact .inr (.inl ⟨rfl, rfl⟩)
    · exact keyMoved_same E sl ω rfl
  | join n ns =>
    simp only [answerWith]; split
    · split_ifs <;> exact keyMoved_same E sl ω rfl
    · exact keyMoved_same E sl ω rfl
  | deal n nm => exact procStep_keyMoved E sl ω plant _ _ _
  | take n nm got => exact procStep_keyMoved E sl ω plant _ _ _
  | send n => exact procStep_keyMoved E sl ω plant _ _ _
  | shown n o => exact procStep_keyMoved E sl ω plant _ _ _
  | echo n => exact procStep_keyMoved E sl ω plant _ _ _
  | pass n => exact procStep_keyMoved E sl ω plant _ _ _
  | lists n Ls => exact procStep_keyMoved E sl ω plant _ _ _
  | sealed n Ls => exact procStep_keyMoved E sl ω plant _ _ _
  | toss n => exact procStep_keyMoved E sl ω plant _ _ _
  | handoff n rq named =>
    simp only [answerWith]
    split
    · split
      · split
        · split_ifs
          · exact leaves_bind_all _ fun _ => keyMoved_same E sl ω rfl
          · exact keyMoved_same E sl ω rfl
        · exact keyMoved_same E sl ω rfl
      · exact keyMoved_same E sl ω rfl
    · exact keyMoved_same E sl ω rfl
  | nonce i => simp only [answerWith]; split_ifs <;> exact keyMoved_same E sl ω rfl
  | accept i lab named =>
    simp only [answerWith]
    split
    · split_ifs <;> exact keyMoved_same E sl ω rfl
    · exact keyMoved_same E sl ω rfl
  | receive i r rc => simp only [answerWith]; split_ifs <;> exact keyMoved_same E sl ω rfl
  | round1 a j msg =>
    simp only [answerWith]
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => keyMoved_same E sl ω rfl
      · exact keyMoved_same E sl ω rfl
    · exact keyMoved_same E sl ω rfl
  | round2 a j e =>
    simp only [answerWith]
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => keyMoved_same E sl ω rfl
      · exact keyMoved_same E sl ω rfl
    · exact keyMoved_same E sl ω rfl
  | round3 a j psi psi' =>
    simp only [answerWith]
    split
    · split_ifs
      · refine leaves_bind_all _ fun _ => ?_
        split_ifs
        · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
            leaves_bind_all _ fun _ => keyMoved_same E sl ω rfl
        · exact keyMoved_same E sl ω rfl
      · exact keyMoved_same E sl ω rfl
    · exact keyMoved_same E sl ω rfl

variable {H E sl ω}
/-- **The counts of a helper's key generation** are those of its dealings, five at most, in every reached state. -/
theorem Reached.keyCounts {s : State p L} (h : Reached H E sl ω s) :
    ∀ x ∈ s.keys, x.party.isLeft →
      x.counts = (List.range (dealsIn x.view)).map (keyCount p.N sl.d) ∧ dealsIn x.view ≤ 5 := by
  induction h with
  | refl => intro x hx; simp [State.empty] at hx
  | @tail s s' hs hn ih =>
    obtain ⟨mv, rp, hn⟩ := hn
    have hm := Leaves.of_possible (P := fun y : mv.Reply × State p L => KeyMoved E sl ω s y.2)
      (answer_keyMoved (Q := Empty) (R := fun _ => Unit) H E sl ω (fun _ _ _ _ v => v) mv s) hn
    intro x' hx' hl
    rcases hm x' hx' with h | ⟨h1, h2⟩ | h | ⟨x, j, mk, said, said', hx, hst⟩
    · exact ih x' h hl
    · rw [h1, h2]; exact ⟨rfl, Nat.zero_le _⟩
    · cases hp : x'.party <;> simp [hp] at h hl
    · have old := ih x hx (hst.grows.1.same.1 ▸ hl)
      cases hst with
      | deal r k c' nm hc' hh =>
        dsimp only
        rw [dealsIn_snoc, old.1, (keyAt_deal E sl ω x hc').1]
        exact ⟨by simp [List.range_succ], (keyAt_deal E sl ω x hc').2⟩
      | same => exact old
      | halt => exact old
      | say => exact old
      | «seal» => exact old
      | _ => dsimp only; rw [dealsIn_snoc]; exact old
end Game
end GyreHelped.Engine
