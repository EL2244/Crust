import RobustTables.Witness.Controls.Frame
import RobustTables.Statement.Claims

/-! # Controls: one party prepares a stock of coins, attempts and kits -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinTables.Witness (made fresh)
variable {p : Profile} {X : Firm p} {β : Type}

/-- The number of an item. -/
def number : Item → Name | .attempt a => a | .kit κ => κ | .coin n => n
/-- Each batch holds the coin, the attempt and the kit with its number, and all holders prepare. -/
structure Threes (X : Firm p) : Prop where
  batch : X.batch = number
  items : ∀ b, X.items b = [.coin b, .attempt b, .kit b]
  crew : ∀ b, X.crew b = univ
/-- Zero points for the three items of a batch. -/
def naming (b : Name) : X.Player Unit := do
  act (.name (some (.coin b)) {} 0); act (.name (some (.attempt b)) {} 0); act (.name (some (.kit b)) {} 0)
/-- The lock, ready and the pass with the set `K`. -/
def passing (j : p.Party) (b : Name) (K : Finset Name) : X.Player Unit := do
  let _ ← act (.lock j b); act (.ready j b); act (.pass j b K)
/-- The party takes the three items, sends Commit and takes `w* = 0`. -/
def holding (j : p.Party) (b : Name) : X.Player Unit := do
  act (.hold j (.coin b)); act (.hold j (.kit b)); act (.hold j (.attempt b))
  let _ ← act (.commit j b); let _ ← plain (.take j b 0)
def settle (j : p.Party) (b : Name) (K : Finset Name) : X.Player Unit := do naming b; passing j b K; holding j b
def kits : ℕ → X.Player Unit | 0 => pure () | m + 1 => do kits m; let _ ← plain (.kit m 0)
def batches (j : p.Party) (K : Name → Finset Name) : ℕ → X.Player Unit
  | 0 => pure ()
  | n + 1 => do batches j K n; let _ ← plain (.coin n); let _ ← plain (.nonce n 0); settle j n (K n)
/-- The key, and `m` batches, where batch `b` has the set `K b`. -/
def stockUp (j : p.Party) (K : Name → Finset Name) (m : ℕ) : X.Player Unit := do
  let _ ← plain .key; act (.name none {} 0); kits m; batches j K m

/-- The state after `m` kits and `n` batches. -/
structure Stocked (key : Key) (j : p.Party) (K : Name → Finset Name) (m n : ℕ) (F : X.Front) (W : X.Held) : Prop where
  keyed : W.desk.book.key = some key.pub
  made : ∀ b, (.coin b ∈ W.desk.book.made ↔ b < n) ∧ (.attempt b ∈ W.desk.book.made ↔ b < n) ∧ (.kit b ∈ W.desk.book.made ↔ b < m)
  names : F.names none ≠ none ∧ ∀ y, n ≤ number y → F.names (some y) = none
  zero : Blank F.names ∧ Blank W.desk.named
  stage : ∀ b, F.stage j b = if b < n then .passed else .fresh
  chosen : ∀ b, F.chosen b = if b < n then some (K b) else none
  spoiled : F.spoiled = ∅
  marks : ∀ y, W.desk.book.mark j y = if number y < n then some .free else none
  took : ∀ a, W.desk.book.took j a = 0
  committed : (∀ a, a ∈ W.desk.book.committed ↔ a < n) ∧ (∀ a, (j, a) ∈ W.desk.committed ↔ a < n) ∧ W.desk.book.tries = n
  quiet : W.desk.book.lists j = (fun _ => none) ∧ W.seen j = (fun _ => none) ∧ W.holds = ∅ ∧ W.answered j = fun _ => none
/-- A kit or a nonce that its making can give. -/
def CanKit (key : Key) (k : Kit p.seeds) : Prop := ∀ κ (V : Vault p), ∃ e, (e, { V with kits := update V.kits κ k }) ∈ (Vault.answer key (.kit κ 0) V).support
def CanNonce (key : Key) (x : Nonce p.seeds) : Prop :=
  ∀ a (V : Vault p), ∃ e, (e, { V with nonces := update V.nonces a x }) ∈ (Vault.answer key (.nonce a 0) V).support

variable {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {P : β → X.State → Prop} {F : X.Front} {W : X.Held} {V : Vault p} {j : p.Party}
  {ε : ℝ} {K : Name → Finset Name} {m n : ℕ}
theorem split_sums (ok : X.Fine C C' ε) (m : Named X.R) (a : Name) : (m.split C' a).Sums C a := by
  have one {A V : Type} [CommRing A] [AddCommGroup V] (π : Points p.Party A) {s : A} (hs : π.Slot s) (pr : A →+ V) {S : Finset p.Party} (hS : #C' < #S) :
      ∑ j ∈ S \ C, pr (π.weight s S j * π.phi s C' (π.x j)) = pr 1 := by
    rw [← Points.phi_slot hs C', ← (Points.Shares.phi π s s S C').interpolate subset_rfl hS, map_sum]
    exact sum_subset sdiff_subset fun j hj n => by rw [π.phi_mem s (ok.sub (by_contra fun c => n (mem_sdiff.2 ⟨hj, c⟩))), mul_zero, map_zero]
  obtain ⟨-, -, t₁, t₂⟩ := ok.ok.profile.sizes
  have hf := ok.card
  exact ⟨fun i => (one _ (ok.ok.rings.slots _).2.1 X.R.pr₁ (by rw [(ok.ok.profile.panels a).1]; omega)).trans ok.ok.rings.linear.2.1,
    fun i => (one _ (ok.ok.rings.slots _).2.2 X.R.pr₂ (by rw [(ok.ok.profile.panels a).2]; omega)).trans ok.ok.rings.linear.2.2.2⟩
theorem Blank.update {N : Option Item → Option (Named X.R)} (h : Blank N) (y) : Blank (update N y (some {})) := fun k => by
  by_cases e : k = y
  · subst e; simp
  · rw [update_of_ne e]; exact h k
theorem Threes.attempts (h : Threes X) (b : Name) : X.attempts b = [b] := by simp [Firm.attempts, h.items]

theorem settle_ends (ok : X.Fine C C' ε) (three : Threes X) (hj : j ∉ C) (hK : K n ⊆ {n} ∧ (r.audits → n ∉ K n)) (hn : n < m ∧ n < Q)
    (h : Stocked key j K m n F W) : Ends r C C' Q G key (fun _ s => Stocked key j K m (n + 1) s.1 s.2.1 ∧ s.2.2 = V) (settle j n (K n))
      (F, { W with desk := { W.desk with book := made (.attempt n) (made (.coin n) W.desk.book) } }, V) := by
  obtain ⟨keyed, md, names, zero, stage, chosen, spoiled, marks, took, committed, quiet⟩ := h
  have pre : j ∈ p.preparers := by simp [ok.ok.holders.2.2]
  simp only [settle, naming, passing, holding, bind_assoc]
  have n₁ := names.2 (.coin n) le_rfl; have n₂ := names.2 (.attempt n) le_rfl; have n₃ := names.2 (.kit n) le_rfl
  iterate 3 refine on_name (by simp [made, n₁, n₂, n₃, md, hn.1]) fun _ => ?_
  refine on_lock (by simp [Front.MayLock, three.crew, three.items, hj, stage, names.1]) fun _ _ => ?_
  refine on_ready (by simp [Front.move, spoiled]) (on_pass (by simp [Front.move, three.attempts, hK.1, chosen]) ?_)
  have z := ((zero.1.update (some (.coin n))).update (some (.attempt n))).update (some (.kit n))
  simp only [Front.move, update_idem, update_self]
  generalize e : Front.mk _ _ _ _ _ _ _ _ _ = F'
  have may (y) (hy : number y = n) : MayHoldBy r F' j y := by
    subst e; cases y <;> cases hy <;> simp only [MayHoldBy, Front.Audits] <;> rw [three.batch] <;> simp [number]
    exact hK.2
  replace z : Blank F'.names := e ▸ z
  refine on_hold ⟨may _ rfl, by simp [number, made, keyed, pre, hj, marks]⟩ ⟨z, zero.2⟩ fun _ z₁ => ?_
  refine on_hold ⟨may _ rfl, by simp [number, made, keyed, pre, hj, marks, Book.setMarks, md, hn.1]⟩ ⟨z, z₁⟩ fun _ z₂ => ?_
  refine on_hold ⟨may _ rfl, by simp [number, made, keyed, pre, hj, marks, Book.setMarks]⟩ ⟨z, z₂⟩ fun _ z₃ => ?_
  refine on_commit ⟨may _ rfl, by simp [Desk.Waits, Book.setMarks, fresh, committed]⟩ keyed
    ⟨by simp [made, Book.setMarks], by simp [made, Book.setMarks, committed], by simp [made, Book.setMarks, committed, hn.2], split_sums ok _ _⟩ ?_
  refine on_take ⟨keyed, by simp [Book.setMarks, fresh]⟩ fun _ => ends_pure ⟨⟨keyed, fun b => ?_, ?_, ⟨z, z₃⟩, fun b => ?_, fun b => ?_, e ▸ spoiled,
    fun y => ?_, fun a => ?_, ?_, quiet⟩, rfl⟩
  · simp [made, Book.setMarks, md, Nat.lt_succ_iff, le_iff_lt_or_eq, or_comm]
  · subst e
    refine ⟨by simpa using names.1, fun y hy => ?_⟩
    have ne (x) (hx : number x = n) : some y ≠ some x := fun e => by rw [Option.some.inj e, hx] at hy; omega
    simp only [update_of_ne (ne (.coin n) rfl), update_of_ne (ne (.attempt n) rfl), update_of_ne (ne (.kit n) rfl)]
    exact names.2 y (by omega)
  · subst e; by_cases c : b = n <;> simp [c, stage, le_iff_lt_or_eq]
  · subst e; by_cases c : b = n <;> simp [c, chosen, le_iff_lt_or_eq]
  · simp only [made, Book.setMarks, update_self, update_idem]
    rcases y with a | a | a <;> by_cases c : a = n <;> simp [c, marks, number, fresh, le_iff_lt_or_eq] <;> congr
  · simp [made, Book.setMarks, update_apply, took]
  · simp [made, Book.setMarks, committed, le_iff_lt_or_eq, or_comm]
theorem Stocked.kit (h : Stocked key j K m 0 F W) : Stocked key j K (m + 1) 0 F { W with desk := { W.desk with book := Witness.made (.kit m) W.desk.book } } :=
  { h with made := fun b => by simp [Witness.made, h.made, le_iff_lt_or_eq, or_comm] }
theorem start_ends (hk : KeyTest key.2) {f : Unit → X.Player β} {y} :
    y ∈ (fixed G.all (runBy r C C' Q key (do let _ ← plain .key; act (.name none {} 0) >>= f) ({}, {}, {}))).support ↔
      y ∈ (fixed G.all (runBy r C C' Q key (f ()) ({ names := update (fun _ => none) none (some {}) },
        { desk := { book := { key := some key.pub, keyed := True } } }, {}))).support := by
  have e (W : X.Held) : fixed G.all (runBy r C C' Q key (act (.name none {} 0)) ({}, W, {})) =
      .pure ((), { names := update (fun _ => none) none (some {}) }, W, {}) := by
    rw [run_act]; simp only [moveBy, Firm.move, Front.note]; rw [if_pos (by simp)]; simp only [reduceCtorEq, if_false]; rfl
  simp only [mem_seq, key_ends hk, exists_eq_left, e, PMF.mem_support_pure_iff]
theorem stocked_start : Stocked (X := X) key j K 0 0 { names := update (fun _ => none) none (some {}) } { desk := { book := { key := some key.pub, keyed := True } } } :=
  ⟨rfl, by simp, by simp, ⟨Blank.update (fun _ => rfl) _, fun _ => rfl⟩, by simp, by simp, rfl, by simp, by simp, by simp, by simp⟩
theorem kits_end (h : Stocked key j K 0 0 F W) (m : ℕ) : Ends r C C' Q G key (fun _ s => Stocked key j K m 0 s.1 s.2.1) (kits m) (F, W, V) := by
  induction m with
  | zero => exact ends_pure h
  | succ m ih =>
    refine ends_then ih fun _ F W V h => ends_seq fun y hy => ?_
    obtain ⟨_, -, rfl⟩ := (kit_ends ⟨h.keyed, by simp [h.made]⟩).1 hy
    exact ends_pure h.kit
theorem batches_end (ok : X.Fine C C' ε) (three : Threes X) (hj : j ∉ C) (hK : ∀ b, K b ⊆ {b} ∧ (r.audits → b ∉ K b)) (hm : m ≤ Q)
    (h : Stocked key j K m 0 F W) (hn : n ≤ m) : Ends r C C' Q G key (fun _ s => Stocked key j K m n s.1 s.2.1) (batches j K n) (F, W, V) := by
  induction n with
  | zero => exact ends_pure h
  | succ n ih =>
    refine ends_then (ih (by omega)) fun _ F W V h => on_coin ⟨h.keyed, by simp [h.made]⟩ fun _ V _ _ => ends_seq fun y hy => ?_
    obtain ⟨y, -, rfl⟩ := (nonce_ends (by exact ⟨h.keyed, by simp [made, h.made]⟩)).1 hy
    have := (settle_ends (G := G) (V := y.2) (Q := Q) ok three hj (hK n) (by omega) h).mono (P' := fun _ s => Stocked key j K m (n + 1) s.1 s.2.1) fun _ _ h => h.1
    exact this
/-- Each run ends with all items free at the party. -/
theorem stockUp_ends (ok : X.Fine C C' ε) (three : Threes X) (hj : j ∉ C) (hk : KeyTest key.2) (hK : ∀ b, K b ⊆ {b} ∧ (r.audits → b ∉ K b)) (hm : m ≤ Q) :
    Ends r C C' Q G key (fun _ s => Stocked key j K m m s.1 s.2.1) (stockUp j K m) ({}, {}, {}) := fun y hy =>
  ends_then (kits_end stocked_start m) (fun _ _ _ _ h => batches_end ok three hj hK hm h le_rfl) y ((start_ends hk).1 hy)
theorem kits_reach {ks : Name → Kit p.seeds} (can : ∀ b, CanKit key (ks b)) (h : Stocked key j K 0 0 F W) (m : ℕ) :
    ∃ y ∈ (fixed G.all (runBy r C C' Q key (kits m) (F, W, V))).support, ∀ b < m, y.2.2.2.kits b = ks b := by
  induction m with
  | zero => exact ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, by simp⟩
  | succ m ih =>
    obtain ⟨⟨_, F', W', V'⟩, hy, t⟩ := ih
    have s := kits_end h m _ hy
    obtain ⟨e, he⟩ := can m m V'
    refine ⟨_, mem_seq.2 ⟨_, hy, mem_seq.2 ⟨_, (kit_ends ⟨s.keyed, by simp [s.made]⟩).2 ⟨_, he, rfl⟩, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩, fun b hb => ?_⟩
    by_cases c : b = m
    · simp [c]
    · simpa [c] using t b (by omega)
theorem batches_reach (ok : X.Fine C C' ε) (three : Threes X) (hj : j ∉ C) (hK : ∀ b, K b ⊆ {b} ∧ (r.audits → b ∉ K b)) (hm : m ≤ Q)
    {xs : Name → Nonce p.seeds} (can : ∀ b, CanNonce key (xs b)) (h : Stocked key j K m 0 F W) (hn : n ≤ m) :
    ∃ y ∈ (fixed G.all (runBy r C C' Q key (batches j K n) (F, W, V))).support, y.2.2.2.kits = V.kits ∧ ∀ b < n, y.2.2.2.nonces b = xs b := by
  induction n with
  | zero => exact ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, by simp⟩
  | succ n ih =>
    obtain ⟨⟨_, F', W', V'⟩, hy, k, t⟩ := ih (by omega)
    have s := batches_end ok three hj hK hm h (by omega) _ hy
    obtain ⟨y₁, h₁⟩ := (fixed G.all (runBy r C C' Q key (plain (.coin n)) (F', W', V'))).support_nonempty
    obtain ⟨V₁, e₁, k₁, t₁⟩ : ∃ V₁ : Vault p, y₁.2 = (F', { W' with desk := { W'.desk with book := made (.coin n) W'.desk.book } }, V₁) ∧ V₁.kits = V'.kits ∧
        V₁.nonces = V'.nonces := on_coin (f := pure) (P := fun _ z => ∃ V₁ : Vault p,
        z = (F', { W' with desk := { W'.desk with book := made (.coin n) W'.desk.book } }, V₁) ∧ V₁.kits = V'.kits ∧ V₁.nonces = V'.nonces) ⟨s.keyed, by simp [s.made]⟩
      (fun _ V₁ a b => ends_pure ⟨V₁, rfl, a, b⟩) y₁ (by rwa [bind_pure])
    obtain ⟨e, he⟩ := can n n V₁
    obtain ⟨y₂, h₂⟩ := (fixed G.all (runBy r C C' Q key (settle j n (K n)) (F', { W' with desk := { W'.desk with
      book := made (.attempt n) (made (.coin n) W'.desk.book) } }, { V₁ with nonces := update V₁.nonces n (xs n) }))).support_nonempty
    have v := (settle_ends ok three hj (hK n) (by omega) s _ h₂).2
    refine ⟨y₂, mem_seq.2 ⟨_, hy, mem_seq.2 ⟨_, h₁, e₁ ▸ mem_seq.2 ⟨_, (nonce_ends (by exact ⟨s.keyed, by simp [made, s.made]⟩)).2 ⟨_, he, rfl⟩, h₂⟩⟩⟩,
      by rw [v]; exact k₁.trans k, fun b hb => ?_⟩
    rw [v]
    by_cases c : b = n
    · simp [c]
    · simpa [c, t₁] using t b (by omega)
/-- Some run gives any kits and nonces that can be made. -/
theorem stockUp_reaches (ok : X.Fine C C' ε) (three : Threes X) (hj : j ∉ C) (hk : KeyTest key.2) (hK : ∀ b, K b ⊆ {b} ∧ (r.audits → b ∉ K b)) (hm : m ≤ Q)
    {ks : Name → Kit p.seeds} {xs : Name → Nonce p.seeds} (h : ∀ b, CanKit key (ks b) ∧ CanNonce key (xs b)) :
    ∃ y ∈ (fixed G.all (runBy r C C' Q key (stockUp j K m) ({}, {}, {}))).support, ∀ b < m, y.2.2.2.kits b = ks b ∧ y.2.2.2.nonces b = xs b := by
  obtain ⟨⟨_, F, W, V⟩, hy, t⟩ := kits_reach (r := r) (C := C) (C' := C') (Q := Q) (G := G) (V := {}) (fun b => (h b).1) (stocked_start (j := j) (K := K)) m
  obtain ⟨z, hz, k, u⟩ := batches_reach (G := G) (V := V) ok three hj hK hm (fun b => (h b).2) (kits_end stocked_start m _ hy) le_rfl
  exact ⟨z, (start_ends hk).2 (mem_seq.2 ⟨_, hy, hz⟩), fun b hb => ⟨k ▸ t b hb, u b hb⟩⟩
/-- Some kit passes each test, and some nonce can be made. -/
theorem sure_items (p : Profile) (key : Key) : ∃ k x, CanKit (p := p) key k ∧ CanNonce (p := p) key x ∧ k.coin.2 = 123 := by
  obtain ⟨E, hE, e⟩ := MoulinTables.Witness.top_coin
  obtain ⟨x, hx⟩ := Row.three.table.support_nonempty
  refine ⟨⟨⟨fun _ => (0, 0), 0 - E.1 - scaledSum (fun _ : Fin p.seeds => (0, 0)) 0⟩, 0, E⟩,
    ⟨⟨0, (fun i => (product x key.2 i : Short)) - ∑ U, (0 : Fin p.seeds → Fin 256 → Short) U - 0⟩, x, 0, 0⟩, fun κ V => ?_, fun a V => ?_, e⟩ <;>
    simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
  · exact ⟨_, 0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, E, hE, 0, PMF.mem_support_uniformOfFintype _, rfl⟩
  · exact ⟨_, x, hx, 0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, rfl⟩
/-- Some run ends with kits that pass each test. -/
theorem stockUp_sure (ok : X.Fine C C' ε) (three : Threes X) (hj : j ∉ C) (hk : KeyTest key.2) (hK : ∀ b, K b ⊆ {b} ∧ (r.audits → b ∉ K b)) (hm : m ≤ Q) :
    ∃ y ∈ (fixed G.all (runBy r C C' Q key (stockUp j K m) ({}, {}, {}))).support, ∀ x : Position, x.kit < m → ∀ c, y.2.2.2.Passes key x c := by
  obtain ⟨k, x, a, b, e⟩ := sure_items p key
  obtain ⟨y, hy, t⟩ := stockUp_reaches (G := G) ok three hj hk hK hm (ks := fun _ => k) (xs := fun _ => x) fun _ => ⟨a, b⟩
  exact ⟨y, hy, fun z hz c => MoulinTables.Witness.top_passes (by rw [(t _ hz).1, e]) _⟩

end RobustTables.Witness.Controls
