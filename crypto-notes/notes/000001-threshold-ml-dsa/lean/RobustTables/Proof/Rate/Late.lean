import RobustTables.Proof.Rate.Touch

/-! # Hidden values may be drawn when they are first read

A table in which each item that was made has its cell gives a vault and a table of the hash. Each call that makes no item runs alike on both sides. A call that makes an item draws
its cell on one side, and on the other side the cell may be drawn at this time. -/
noncomputable section
namespace RobustTables.Rate.Late
open Common Common.KeyOnly MoulinTables Finset Function Classical
open scoped ENNReal
variable {p : Profile} {α β : Type} (key : Key)

abbrev Table (p : Profile) := Tab (Cell.Val (p := p))
/-- The vault that the faces and the cells give. -/
def vaultOf (s : Faces p) (T : Table p) : Vault p where
  nonces a := (s.covers a).elim (({} : Vault p).nonces a) fun r => nonceOf key.2 r ((T (.nonce a)).getD 0)
  kits κ := (s.faces κ).elim (({} : Vault p).kits κ) fun φ => ⟨φ, ((T (.kit κ)).getD 0).1, ((T (.kit κ)).getD 0).2⟩
  coins n := if n ∈ s.coins then (T (.coin n)).getD 0 else 0
  shifts x := T (.shift x.1 x.2.1 x.2.2)
/-- The table of the hash. -/
def hashOf (T : Table p) : Tab fun _ : Bytes => Out := fun z => T (.hash z)
/-- The items that were made have cells, and no others do. -/
structure Full (s : Faces p) (T : Table p) : Prop where
  nonce : ∀ a, T (.nonce a) = none ↔ s.covers a = none
  kit : ∀ κ, T (.kit κ) = none ↔ s.faces κ = none
  coin : ∀ n, T (.coin n) = none ↔ n ∉ s.coins
/-- The record holds each item that has a face. -/
structure Made (u : Ghost p) (s : Faces p) : Prop where
  nonce : ∀ a, .attempt a ∉ u.made → s.covers a = none
  kit : ∀ κ, .kit κ ∉ u.made → s.faces κ = none
  coin : ∀ n, .coin n ∉ u.made → n ∉ s.coins
abbrev fair : (z : Bytes) → PMF ((fun _ : Bytes => Out) z) := fun _ => unif Out

variable {key} {s : Faces p} {T : Table p}
/-! ## Reads -/
theorem law_cell {z : Cell p} {v : z.Val} (h : T z = some v) : lawWith (ro Cell.law) (cell z) T = .pure (v, T) := by
  rw [cell, lawWith_call, ro_some _ h]
theorem read_nonce (h : Full s T) (a : Name) : lawWith (ro Cell.law) (fromCells key s (.nonce a)) T = .pure ((vaultOf key s T).nonces a, T) := by
  simp only [fromCells, vaultOf]
  rcases e : s.covers a with _ | r
  · rfl
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (mt (h.nonce a).1 (by simp [e]))
    simp only [Option.elim, lawWith_map, law_cell hv, PMF.pure_map, hv, Option.getD_some]
theorem read_kit (h : Full s T) (κ : Name) : lawWith (ro Cell.law) (fromCells key s (.kit κ)) T = .pure ((vaultOf key s T).kits κ, T) := by
  simp only [fromCells, vaultOf]
  rcases e : s.faces κ with _ | r
  · rfl
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (mt (h.kit κ).1 (by simp [e]))
    simp only [Option.elim, lawWith_map, law_cell hv, PMF.pure_map, hv, Option.getD_some]
theorem read_coin (h : Full s T) (n : Name) : lawWith (ro Cell.law) (fromCells key s (.coin n)) T = .pure ((vaultOf key s T).coins n, T) := by
  simp only [fromCells, vaultOf]
  split_ifs with e
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (mt (h.coin n).1 (not_not.2 e))
    simp only [law_cell hv, hv, Option.getD_some]
  · rfl

/-! ## New points of the hash and new shifts -/
theorem hash_new (z : Bytes) (v : Out) : hashOf (update T (.hash z) (some v)) = update (hashOf T) z (some v) := by
  funext y; by_cases e : y = z
  · subst e; simp [hashOf]
  · rw [update_of_ne e, hashOf, update_of_ne (by simpa using e)]; rfl
theorem hash_other {z : Cell p} (h : ∀ y, z ≠ .hash y) (v) : hashOf (update T z v) = hashOf T := funext fun y => update_of_ne (h y).symm ..
theorem vault_hash (z : Bytes) (v) : vaultOf key s (update T (.hash z) v) = vaultOf key s T := by
  simp only [vaultOf, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
theorem vault_shift (κ l i) (y : Plus) : vaultOf key s (update T (.shift κ l i) (some y)) =
    { vaultOf key s T with shifts := update (vaultOf key s T).shifts (κ, l, i) (some y) } := by
  simp only [vaultOf, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
  congr 1
  funext ⟨κ', l', i'⟩
  by_cases e : (κ', l', i') = (κ, l, i)
  · cases e; simp
  · rw [update_of_ne e, update_of_ne (by simpa using e)]
theorem Full.hash (h : Full s T) (z : Bytes) (v) : Full s (update T (.hash z) v) :=
  ⟨fun a => by rw [update_of_ne (by simp)]; exact h.nonce a, fun a => by rw [update_of_ne (by simp)]; exact h.kit a,
    fun a => by rw [update_of_ne (by simp)]; exact h.coin a⟩
theorem Full.shift (h : Full s T) (κ l i v) : Full s (update T (.shift κ l i) v) :=
  ⟨fun a => by rw [update_of_ne (by simp)]; exact h.nonce a, fun a => by rw [update_of_ne (by simp)]; exact h.kit a,
    fun a => by rw [update_of_ne (by simp)]; exact h.coin a⟩
theorem step_hash (h : Full s T) (z : Bytes) {F : Out × Tab (fun _ : Bytes => Out) → ℝ≥0∞} {G : Out × Table p → ℝ≥0∞}
    (e : ∀ o T', Full s T' → vaultOf key s T' = vaultOf key s T → F (o, hashOf T') = G (o, T')) :
    mean (ro fair z (hashOf T)) F = mean (ro Cell.law (.hash z) T) G := by
  rcases t : T (.hash z) with _ | v
  · rw [ro_none _ t, ro_none fair (show hashOf T z = none from t), mean_map, mean_map]
    exact mean_congr _ fun o _ => (congrArg F (by rw [hash_new]; congr!)).trans (e o _ (h.hash ..) (vault_hash ..))
  · rw [ro_some _ t, ro_some fair (show hashOf T z = some v from t), mean_pure, mean_pure]
    exact e v T h rfl
theorem step_shift (h : Full s T) (k : Key) (κ l i) {F : Plus × Vault p → ℝ≥0∞} {G : Plus × Table p → ℝ≥0∞}
    (e : ∀ y T', Full s T' → hashOf T' = hashOf T → F (y, vaultOf key s T') = G (y, T')) :
    mean (Vault.answer k (.plus κ l i) (vaultOf key s T)) F = mean (ro Cell.law (.shift κ l i) T) G := by
  have v : (vaultOf key s T).shifts (κ, l, i) = T (.shift κ l i) := rfl
  simp only [Vault.answer, lookUp, v, Common.mean_map']
  rcases t : T (.shift κ l i) with _ | y
  · rw [ro_none _ t, mean_map]
    simp only [Option.elim, Common.mean_map']
    exact mean_congr _ fun y _ => (congrArg F (by rw [vault_shift]; congr!)).trans (e y _ (h.shift ..) (hash_other (by simp) _))
  · rw [ro_some _ t, mean_pure]
    simp only [Option.elim, mean_pure']
    exact e y T h rfl

/-! ## The last test -/
theorem last_eq (d : Reader p β) (φ : β → ℝ≥0∞) (h : Full s T) :
    mean (lazy fair (Prod.fst <$> d.serve reads (vaultOf key s T)) (hashOf T)) φ = mean (lazy Cell.law (d.via (fromCells key s)) T) φ := by
  induction d using Prog.induction_do generalizing T with
  | hp a => exact (mean_pure _ _).trans (mean_pure _ _).symm
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, _root_.map_bind, mean_lazy_seq, mean_lawWith_sample, ih _ h]
  | hc z k ih =>
    simp only [serve_seq, serve_call, via_bind, via_call, _root_.map_bind, mean_lazy_seq]
    cases z with
    | hash z =>
      simp only [reads, fromCells, cell, mean_lawWith_map, lawWith_call]
      exact step_hash (key := key) h z fun o T' f v => by rw [← v]; exact ih o f
    | shift κ l i =>
      simp only [reads, fromCells, cell, mean_lawWith_sample, lawWith_call]
      exact step_shift h 0 κ l i fun y T' f v => by rw [← v]; exact ih y f
    | nonce a => rw [read_nonce h, mean_pure]; exact (mean_pure _ _).trans (ih _ h)
    | kit a => rw [read_kit h, mean_pure]; exact (mean_pure _ _).trans (ih _ h)
    | coin a => rw [read_coin h, mean_pure]; exact (mean_pure _ _).trans (ih _ h)

end RobustTables.Rate.Late
