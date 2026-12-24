import MoulinTables.Proof.Wire.Ends.Relay.Sem

/-! # The last board and the translator make up one message, and open the same sums -/
noncomputable section
namespace MoulinTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) {X X' : Type} {A : X → Type} {A' : X' → Type}

/-- The notes agree but for what the ideal steps have shown. -/
structure Alike (M M' : Notes R) : Prop where
  (who : M.who = M'.who) (sent : M.sent = M'.sent) (points : M.points = M'.points) (passed : M.passed = M'.passed) (set : M.set = M'.set)
/-- The notes keep what the ideal steps have shown. -/
structure Knows (M M' : Notes R) : Prop where (sums : M'.sums = M.sums) (toss : M'.toss = M.toss) (mask : M'.mask = M.mask)
/-- The settings agree on the items of a list. -/
structure Agree (v : View p) (σ σ' : Setting R) : Prop where
  (key : σ.key = σ'.key) (chals : σ.chals = σ'.chals) (coin : σ.coin v = σ'.coin v)
  kit : ∀ i < v.list.positions.length, σ.kit v i = σ'.kit v i
  attempt : ∀ i < v.list.positions.length, σ.attempt v i = σ'.attempt v i
  short : (v.steps.map (·.2)).sum ≤ v.list.positions.length
theorem done_total (v : View p) : done v ≤ (v.steps.map (·.2)).sum := by
  unfold done
  rcases v.steps.eq_nil_or_concat with e | ⟨s, x, e⟩ <;> simp [e]
theorem starts_lt {n s : ℕ} {l : List ℕ} (h : n ∈ starts s l) : n < s + l.sum := by
  induction l generalizing s with
  | nil => cases h
  | cons m l ih =>
    rcases List.mem_append.1 h with h | h
    · split_ifs at h with e
      · cases h
      · obtain rfl := List.mem_singleton.1 h; rw [List.sum_cons]; omega
    · have := ih h; rw [List.sum_cons]; omega

variable {v : View p} {σ σ' : Setting R}
namespace Agree
variable (a : Agree v σ σ')
include a
theorem released {i : ℕ} (h : Released v i) : i < v.list.positions.length := h.2.trans_le ((done_total v).trans a.short)
theorem masked {i : ℕ} (h : i < v.list.positions.length) (o j) : σ.masked C' v o i j = σ'.masked C' v o i j := by
  simp only [Setting.masked, a.key, a.chals, a.kit i h, a.attempt i h]
theorem response {i : ℕ} (h : i < v.list.positions.length) (o j) : σ.response C' v o i j = σ'.response C' v o i j := by
  simp only [Setting.response, a.key, a.chals, a.attempt i h]
theorem chain {i : Fin 16} (h : Released v i) (s j) : σ.chain C' v s i j = σ'.chain C' v s i j := by
  simp only [Setting.chain, a.coin]
  refine Prod.ext rfl (Prod.ext (if_congr Iff.rfl (List.map_congr_left fun n hn => ?_) rfl) (List.map_congr_left fun n hn => ?_))
  · rw [a.kit n ((starts_lt hn).trans_le (by rw [zero_add]; exact (done_total v).trans a.short))]
  · rw [a.kit n ((List.mem_range.1 hn).trans (a.released h))]
theorem term (o y s j O) : let m : Terms R := term C' σ o y s j (.step v) O; let m' : Terms R := term C' σ' o y s j (.step v) O
    m.1 = m'.1 ∧ (∀ i : Fin 16, i < v.list.positions.length → m.2.1 i = m'.2.1 i ∧ m.2.2.2 i = m'.2.2.2 i) ∧ (sent v < done v → m.2.2.1 = m'.2.2.1) := by
  refine ⟨by simp only [Wire.term, a.coin], fun i h => by simp only [Wire.term, a.masked C' h, a.kit i h, and_self], fun h => ?_⟩
  simp only [Wire.term, a.kit _ (a.released ⟨le_rfl, h⟩)]
  refine funext fun g => congrArg _ (congrArg _ (sum_congr rfl fun i hi => ?_))
  have := a.released (mem_filter.1 hi).2
  rw [a.kit i this, a.masked C' this]
end Agree

/-- The message before locks and streams. -/
def msgOf (σ : Setting R) (M : Notes R) (j : p.Party) (l : Label p) (s : Secrets R) (u : l.Msg R) : l.Msg R :=
  l.gather j fun O => l.hide (if (O \ C).erase j ⊆ M.who l then
    M.total C' σ s l - ∑ i ∈ O ∩ C, term C' σ {} 0 s i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
variable {M M' : Notes R} {j : p.Party}
theorem msg_step (a : Agree v σ σ') (m : Alike M M') (k : (v.list.signers \ C).erase j ⊆ M'.who (.step v) → M.toss v.list.coin = M'.toss v.list.coin ∧
    ∀ i, Masked v i ∨ Released v i → M.mask (position v i).kit = M'.mask (position v i).kit) :
    msgOf C C' σ M j (.step v) = msgOf C C' σ' M' j (.step v) := by
  funext s u
  simp only [msgOf, m.who, m.sent, Label.gather, Label.hide]
  by_cases e : (v.list.signers \ C).erase j ⊆ M'.who (.step v)
  swap
  · simp only [if_neg e]
  obtain ⟨k₁, k₂⟩ := k e
  have t (i) := a.term C' {} 0 s i v.list.signers
  simp only [if_pos e]
  refine Prod.ext (funext fun l => if_congr Iff.rfl ?_ rfl) (Prod.ext (funext fun i => ite_congr rfl (fun h => ?_) fun _ => rfl)
    (Prod.ext (funext fun l => ite_congr rfl (fun h => ?_) fun _ => rfl) rfl))
  · simp only [Notes.total, Prod.fst_sub, Prod.fst_sum, k₁, a.coin, fun i => (t i).1]
  · have lt : i.val < v.list.positions.length := h.2.trans_le a.short
    simp only [Notes.total, Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum, Pi.sub_apply, Finset.sum_apply, k₂ i (.inl h),
      fun k => ((t k).2.1 i lt).1]
  · simp only [Notes.total, Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum, Pi.sub_apply, Finset.sum_apply, fun k => (t k).2.2 h.1,
      a.kit _ (a.released ⟨le_rfl, h.1⟩)]
    congr 3
    exact sum_congr rfl fun i hi => by rw [k₂ i (.inr (mem_filter.1 hi).2)]
theorem msg_list {l : Listing p} (a : σ.named (.coin l.coin) = σ'.named (.coin l.coin)) (m : Alike M M')
    (k : (l.signers \ C).erase j ⊆ M'.who (.list l) → M.toss l.coin = M'.toss l.coin) : msgOf C C' σ M j (.list l) = msgOf C C' σ' M' j (.list l) := by
  funext s u
  simp only [msgOf, m.who, m.sent, Label.gather, Label.hide]
  exact ite_congr rfl (fun e => by simp only [Notes.total, k e, term, a]) fun _ => rfl
theorem msg_commit {b : Name} (a : σ.named (.attempt b) = σ'.named (.attempt b)) (a' : σ.A = σ'.A) (m : Alike M M') (k : M.sums b = M'.sums b) :
    msgOf C C' σ M j (.commit b) = msgOf C C' σ' M' j (.commit b) := by
  funext s u
  simp only [msgOf, m.who, m.sent, Notes.total, k, term, a, a']

theorem twin_secrets (l : Label p) : Twin (R := R) (A := A) (A' := A') Eq (secretsOf l) (secretsOf l) := by
  cases l with
  | step v => exact (Twin.look _).same fun _ => (Twin.each fun i => Twin.look (.kitKeys (position v i).kit)).same fun _ => .pure rfl
  | _ => exact .pure rfl
theorem twin_fake {l : Label p} (a : ∀ v, l = .step v → Agree v σ σ') (m : Alike M M') (e : msgOf C C' σ M j l = msgOf C C' σ' M' j l) :
    Twin (A := A) (A' := A') (fun r r' => r.1 = r'.1 ∧ Alike r.2 r'.2 ∧ Knows M' r'.2 ∧ r'.2.passed = M'.passed ∧
      r'.2.who = update M'.who l (insert j (M'.who l))) (fake C C' σ M j l) (fake C C' σ' M' j l) := by
  refine (twin_secrets l).same fun s => Twin.same (by cases l <;> exact Twin.sample _) fun u => (Twin.sample _).same fun w => ?_
  have e' := congrFun (congrFun e s) u
  simp only [msgOf] at e'
  have st : Twin (A := A) (A' := A') Eq (streams C' σ s j l) (streams C' σ' s j l) := by
    cases l with
    | step v =>
      refine Twin.map (Twin.each fun i => .ite (fun h => ?_) fun _ => .pure rfl) fun _ _ e => e ▸ rfl
      rw [(a v rfl).chain C' h]; exact Twin.look (.hash (.body ..))
    | _ => exact .pure rfl
  have lk : Twin (A := A) (A' := A') Eq (locked C' σ {} s j l) (locked C' σ' {} s j l) := by
    cases l with
    | step v =>
      simp only [locked]
      refine Twin.each fun i => .ite (fun h => ?_) fun _ => .pure rfl
      have := (a v rfl).released h
      rw [(a v rfl).kit i this, (a v rfl).response C' this]
      exact (Twin.look (.hash (.lock ..))).map fun _ _ e => e ▸ rfl
    | _ => exact .pure rfl
  cases l with
  | step v =>
    dsimp only
    refine .ite (fun _ => lk.same fun z => st.same fun b => .pure ?_) fun _ => (Twin.pure rfl).same fun z => st.same fun b => .pure ?_ <;>
      exact ⟨by rw [e'], ⟨by rw [m.who], by rw [e', m.sent], by rw [m.points], m.passed, m.set⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  | _ => exact st.same fun b => .pure ⟨by rw [e'], ⟨by rw [m.who], by rw [e', m.sent], by rw [m.points], m.passed, m.set⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
theorem twin_unlock (a : Agree v σ σ') (m : Alike M M') {i : Fin 16} (h : Released v i) (z) :
    Twin (A := A) (A' := A') (fun r r' => Alike r r' ∧ Knows M' r' ∧ r'.who = M'.who ∧
      r'.passed = if z.isSome then insert (v.list, i.val) M'.passed else M'.passed) (unlock C C' σ v i z M) (unlock C C' σ' v i z M') := by
  have lt := a.released h
  refine (twin_secrets _).same fun s => Twin.bind (Rel := fun r r' => Alike r r' ∧ Knows M' r' ∧ r'.who = M'.who ∧ r'.passed = M'.passed)
    (Twin.foldlM _ (fun g _ N N' n => ?_) ⟨m, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩) fun N N' n => .pure ?_
  · rw [a.chain C' h, a.kit i lt]
    refine (Twin.look _).same fun b => .pure ⟨⟨n.1.who, n.1.sent, n.1.points, n.1.passed, ?_⟩, ⟨n.2.1.sums, n.2.1.toss, n.2.1.mask⟩, n.2.2⟩
    simp only [n.1.set, n.1.sent, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
      fun k => ((a.term C' {} 0 s k v.list.signers).2.1 i lt).2]
  · cases z with
    | none => exact n
    | some z =>
      refine ⟨⟨n.1.who, n.1.sent, n.1.points, by simp only [Option.elim, n.1.passed], ?_⟩, ⟨n.2.1.sums, n.2.1.toss, n.2.1.mask⟩, n.2.2.1, ?_⟩
      · simp only [Option.elim, n.1.set, n.1.points, a.response C' lt]; rw [a.kit i lt]
      · simp only [Option.elim, n.2.2.2, Option.isSome_some, if_true]

end MoulinTables.Wire.Ends.Relay
