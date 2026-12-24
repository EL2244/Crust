import LargeTables.Proof.Signer.Use.Keeps

/-! # The numbers that have shown -/
noncomputable section
namespace LargeTables.Signer.Using
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fit firstAdmitted)
open MoulinTables.Listing (mem_items at_attempt at_kit)
open MoulinCores (Chal)
variable {p : Profile} {C : Finset p.Party} {Q : ℕ} {k : Public} {B : Book p}

/-- The masks that have shown are those of the records. -/
structure Masked (B : Book p) (m : Name → Option (Name × Chal × Long)) : Prop where
  source : ∀ κ, m κ ≠ none → ∃ n r i, B.records n = some r ∧ r.list.At i (.kit κ) ∧ i < r.numbers.length
  value : ∀ n r (i : ℕ) (x : Position) (y : Chal × Long), B.records n = some r → r.list.positions[i]? = some x → r.numbers[i]? = some y → m x.kit = some (x.attempt, y.1, y.2)
/-- One record changes, and keeps its list and its masks, or is new and has none. -/
theorem Masked.note {m n r'} {B' : Book p} (h : Masked B m) (hB : B'.records = update B.records n (some r'))
    (hr : (B.records n = none ∧ r'.numbers = []) ∨ ∃ r, B.records n = some r ∧ r'.list = r.list ∧ r'.numbers = r.numbers) : Masked B' m := by
  refine ⟨fun κ e => ?_, fun n' r i x y e a b => ?_⟩
  · obtain ⟨n', r, i, a, b, c⟩ := h.source κ e
    by_cases z : n' = n
    · subst z
      rcases hr with ⟨u, -⟩ | ⟨r₀, u, v, w⟩
      · rw [u] at a; cases a
      · obtain rfl := Option.some.inj (u.symm.trans a)
        exact ⟨n', r', i, by simp [hB], v ▸ b, w ▸ c⟩
    · exact ⟨n', r, i, by rw [hB, update_of_ne z]; exact a, b, c⟩
  · by_cases z : n' = n
    · subst z
      obtain rfl : r' = r := by simpa [hB] using e
      rcases hr with ⟨-, u⟩ | ⟨r₀, u, v, w⟩
      · simp [u] at b
      · exact h.value _ r₀ i x y u (v ▸ a) (w ▸ b)
    · exact h.value n' r i x y (by rwa [hB, update_of_ne z] at e) a b

/-- The numbers of a complete step 2, one after the other. -/
theorem number_loop {M : Monitor p} (ms : M.σ → Name → Option (Name × Chal × Long)) (J : M.σ → Prop) (ok : p.Ok) (hf : #C ≤ p.f)
    (h : Sound C B) {n r s} {chals : List Chal} (hr : B.records n = some r) (rm : r.numbers = []) (hc : chals.length = r.list.positions.length)
    (hs : Masked B (ms s)) (hJ : J s) (call : ∀ s (t : ℕ) (x : Position) c, J s → r.list.positions[t]? = some x → chals[t]? = some c →
      ms s x.kit = none → Abides M (fun D s' => J s' ∧ ms s' = update (ms s) x.kit (some (x.attempt, c, D))) (vault (.number x.attempt x.kit c)) s)
    (T : Prop) : Abides M (fun D s => J s ∧ D.length = chals.length ∧ Masked (B.note n { r with numbers := chals.zip D, true := T }) (ms s))
      ((r.list.positions.zip chals).mapM fun x => vault (.number x.1.attempt x.1.kit x.2)) s := by
  have nd := (h.records n r hr).2.1.2.2.2
  have at' {t : ℕ} {x c} : (r.list.positions.zip chals)[t]? = some (x, c) ↔ r.list.positions[t]? = some x ∧ chals[t]? = some c :=
    List.getElem?_zip_eq_some
  have len : (r.list.positions.zip chals).length = chals.length := by simp [hc]
  refine (Abides.mapM (M := M) _ (fun l d s' => J s' ∧ l = (r.list.positions.zip chals).drop d.length ∧ d.length ≤ chals.length ∧
      (∀ κ, ms s' κ ≠ none → ms s κ ≠ none ∨ ∃ t < d.length, r.list.At t (.kit κ)) ∧ (∀ κ, ms s κ ≠ none → ms s' κ = ms s κ) ∧
      ∀ (t : ℕ) (x : Position) c D, r.list.positions[t]? = some x → chals[t]? = some c → d[t]? = some D → ms s' x.kit = some (x.attempt, c, D))
    (fun ⟨x, c⟩ l d s' ⟨a₁, a₂, _, a₃, a₄, a₅⟩ => ?_) _ [] s ⟨hJ, rfl, Nat.zero_le _, fun _ => .inl, fun _ _ => rfl, by simp⟩).mono
    fun D s' ⟨a₁, a₂, a₀, a₃, a₄, a₅⟩ => ?_
  · have e : (r.list.positions.zip chals)[d.length]? = some (x, c) := by rw [← add_zero d.length, ← List.getElem?_drop, ← a₂]; rfl
    have lt : d.length < chals.length := len ▸ (List.getElem?_eq_some_iff.1 e).1
    obtain ⟨e₁, e₂⟩ := at'.1 e
    have un : ms s' x.kit = none := by_contra fun z => (a₃ _ z).elim (fun z => by
        obtain ⟨m, r', i, b₁, b₂, b₃⟩ := hs.source _ z
        rw [(h.unshared ok hf hr b₁ (at_kit e₁) b₂).2.1, rm] at b₃; cases b₃)
      fun ⟨t, b₁, b₂⟩ => by have := b₂.unique nd (at_kit e₁); omega
    refine (call s' _ x c a₁ e₁ e₂ un).mono fun D s'' ⟨b₁, b₂⟩ => ⟨b₁, by simpa using (congrArg List.tail a₂), by simpa using lt, fun κ z => ?_,
      fun κ z => ?_, fun t x' c' D' z₁ z₂ z₃ => ?_⟩
    · by_cases y : κ = x.kit
      · exact .inr ⟨d.length, by simp, y ▸ at_kit e₁⟩
      · rw [b₂, update_of_ne y] at z
        exact (a₃ κ z).imp id fun ⟨t, u, v⟩ => ⟨t, by simp; omega, v⟩
    · rw [b₂, update_of_ne, a₄ κ z]
      rintro rfl; exact z ((a₄ _ z).symm.trans un)
    · rcases lt_or_ge t d.length with y | y
      · rw [List.getElem?_append_left y] at z₃
        rw [b₂, update_of_ne, a₅ t x' c' D' z₁ z₂ z₃]
        intro w
        have := (at_kit z₁).unique nd (w ▸ at_kit e₁); omega
      · rw [List.getElem?_append_right y, List.getElem?_singleton] at z₃
        split_ifs at z₃ with w
        obtain rfl : t = d.length := by omega
        obtain rfl := Option.some.inj (e₁.symm.trans z₁); obtain rfl := Option.some.inj (e₂.symm.trans z₂); obtain rfl := Option.some.inj z₃
        simp [b₂]
  · rw [List.nil_append] at *
    have dl : D.length = chals.length := by have := congrArg List.length a₂; simp only [List.length_nil, List.length_drop, len] at this; omega
    refine ⟨a₁, dl, fun κ z => ?_, fun m r' i x y z₁ z₂ z₃ => ?_⟩
    · rcases a₃ κ z with z | ⟨t, u, v⟩
      · obtain ⟨m, r', i, b₁, b₂, b₃⟩ := hs.source κ z
        by_cases w : m = n
        · obtain rfl : r' = r := Option.some.inj (by rw [← b₁, w, hr])
          rw [rm] at b₃; cases b₃
        · exact ⟨m, r', i, by rw [note_records, if_neg w]; exact b₁, b₂, b₃⟩
      · exact ⟨n, _, _, (note_records ..).trans (if_pos rfl), v, by simp [dl]; omega⟩
    · rw [note_records] at z₁
      split_ifs at z₁ with w
      · obtain rfl := Option.some.inj z₁
        rw [List.getElem?_zip_eq_some] at z₃
        exact a₅ _ x _ _ z₂ z₃.1 z₃.2
      · rw [a₄ _ (by simp [hs.value m r' i x y z₁ z₂ z₃]), hs.value m r' i x y z₁ z₂ z₃]

end LargeTables.Signer.Using
