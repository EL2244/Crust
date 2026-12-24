import LargeTables.Proof.Wire.Ends.Real.Sends
import LargeTables.Proof.Wire.Ends.LocStep

/-! # Passes and noises -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares)
open MoulinCores (coupled_maps coupled_binds coupled_seq)
open MoulinCores.Wire.Pads (ro_eq)
open LargeTables.Signer.Using (setMarks_mark)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}
attribute [-instance] instDecidableEqSum

theorem item_self (m : Named R) (s V d c) (M : Mine R) : item m.item (m.learn C' s V d c M) = item m.item (m.learn C' s V d c {}) := by
  have e (M : Mine R) : { m.learn C' s V d c M with key := {} } = m.learn C' s V d c { M with key := {} } := by cases m <;> rfl
  rw [item, item, e, e]; exact only_learn_self m s V d c rfl
theorem item_other (m : Named R) {y} (hy : y ≠ m.item) (s V d c) (M : Mine R) : item y (m.learn C' s V d c M) = item y M := by
  have e : { m.learn C' s V d c M with key := {} } = m.learn C' s V d c { M with key := {} } := by cases m <;> rfl
  rw [item, item, e]; exact only_learn m hy ..
theorem still_hold (B : Book p) (j y) : (still C Q B (.hold j y)).committed = B.committed ∧
    ∀ l z, (still C Q B (.hold j y)).mark l z ≠ none → (l = j ∧ z = y) ∨ B.mark l z ≠ none := by
  cases e : B.key with
  | none => rw [still_none e (x := .hold j y) (by simp)]; exact ⟨rfl, fun _ _ a => .inr a⟩
  | some k =>
    rw [still_act e rfl]; dsimp only; split
    · refine ⟨rfl, fun l z a => ?_⟩
      rw [setMarks_mark] at a; grind
    · exact ⟨rfl, fun _ _ a => .inr a⟩
theorem drawn_at (y : Item) (T : Cells R) : ∀ r ∈ (lawWith (ro Cell.law) (drawnAt y) T).support, Holds r.2 y r.1 ∧ Grows T r.2 ∧
    ∀ c, (∀ a, y = .attempt a → c ≠ .blind a) → (∀ κ, y = .kit κ → c ≠ .cover κ) → r.2 c = T c := fun r hr => by
  have gr := grows_run _ T r hr
  cases y with
  | coin => rw [mem_lawWith_pure.1 hr]; exact ⟨trivial, .refl _, fun _ _ _ => rfl⟩
  | attempt a =>
    obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
    rw [cell, lawWith_call, ro_eq] at hu
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    exact ⟨by simp [Holds], gr, fun c h _ => update_of_ne (h a rfl) ..⟩
  | kit a =>
    obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
    rw [cell, lawWith_call, ro_eq] at hu
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    exact ⟨by simp [Holds], gr, fun c _ h => update_of_ne (h a rfl) ..⟩

variable {t : Stock R} {s : State R} {T T' : Cells R}
theorem Points.first (q : Points C' key t s T) (y) : t.wires y = none ↔ s.named y = none := by
  refine ⟨fun e => ?_, fun e => (q.unnamed y e).1⟩
  cases h : s.named y with
  | none => rfl
  | some u => obtain ⟨d, -, a, -⟩ := q.named y u.1 u.2 h; rw [a] at e; cases e
/-- The first pass names the wires. -/
theorem Points.name (q : Points C' key t s T) (k : Kept g C C' key s) {y : Named R} (n : s.named y.item = none) {d} (h : Holds T' y.item d) (gr : Grows T T')
    (off : ∀ c, (∀ a, y.item = .attempt a → c ≠ .blind a) → (∀ κ, y.item = .kit κ → c ≠ .cover κ) → T' c = T c) :
    Points C' key { t with wires := update t.wires y.item (some (y.learn C' key.2 s.vault d)) } (s.name C' y) T' := by
  have cut : cutVault s.desk.book.made s.vault = s.vault := by
    have e₁ : cutNonces s.desk.book.made s.vault.nonces = s.vault.nonces := funext fun b => by
      unfold cutNonces; split; exacts [rfl, (k.unmade.1 b ‹_›).symm]
    have e₂ : cutKits s.desk.book.made s.vault.kits = s.vault.kits := funext fun b => by
      unfold cutKits; split; exacts [rfl, (k.unmade.2 b ‹_›).symm]
    rw [cutVault, e₁, e₂]
  rw [State.name, if_pos n]
  refine ⟨fun z e => ?_, fun z m seen e => ?_, fun e => ?_⟩
  · have ne : z ≠ y.item := by rintro rfl; simp at e
    obtain ⟨a, b, c⟩ := q.unnamed z ((update_of_ne ne ..).symm.trans e)
    refine ⟨(update_of_ne ne ..).trans a, fun x u => (off _ ?_ (by simp)).trans (b x u), fun x u => (off _ (by simp) ?_).trans (c x u)⟩ <;>
      (intro x' u'; rintro ⟨⟩; exact ne (u.trans u'.symm))
  · by_cases ne : z = y.item
    · subst ne
      obtain ⟨rfl, rfl⟩ : y = m ∧ s.desk.book.made = seen := by simpa using e
      exact ⟨d, h, by rw [cut]; simp, fun j a => (k.marks j _ a n).elim⟩
    · obtain ⟨d', a, b, c⟩ := q.named z m seen ((update_of_ne ne ..).symm.trans e)
      exact ⟨d', a.grow gr, (update_of_ne ne ..).trans b, c⟩
  · obtain ⟨u, a⟩ := q.key e
    exact ⟨u, fun j => ⟨(a j).1, (learn_key ..).trans (a j).2⟩⟩
/-- A party learns its points. -/
theorem Points.mark (q : Points C' key t s T) (k : Kept g C C' key s) {j y w} (hw : t.wires y = some w) {b} :
    Points C' key { t with desk := { t.desk with book := b, mine := update t.desk.mine j (w j (t.desk.mine j)) } } (s.onBook (still C Q s.desk.book (.hold j y))) T := by
  obtain ⟨⟨m, seen⟩, hm⟩ := Option.ne_none_iff_exists'.1 (mt (q.first y).2 (by simp [hw]))
  obtain ⟨d, -, a, -⟩ := q.named y m seen hm
  obtain rfl := Option.some.inj (hw.symm.trans a)
  obtain ⟨rfl, -⟩ := k.named y m seen hm
  refine ⟨q.unnamed, fun z m' seen' e => ?_, fun e => ?_⟩
  · obtain ⟨d', a', b', c'⟩ := q.named z m' seen' e
    refine ⟨d', a', b', fun l u => ?_⟩
    by_cases el : l = j
    swap
    · dsimp only; rw [update_of_ne el]; exact c' l (((still_hold _ j _).2 l z u).resolve_left fun x => el x.1)
    subst el
    dsimp only; rw [update_self]
    by_cases ez : z = m.item
    · subst ez; rw [item_self, Option.some.inj (a.symm.trans b')]; rfl
    · rw [item_other m ez]; exact c' l (((still_hold _ l _).2 l z u).resolve_left fun x => ez x.2)
  · obtain ⟨u, a⟩ := q.key e
    refine ⟨u, fun l => ⟨?_, (a l).2⟩⟩
    by_cases el : l = j
    · subst el; dsimp only; rw [update_self, learn_key]; exact (a l).1
    · dsimp only; rw [update_of_ne el]; exact (a l).1

/-- Fresh cells of noise are draws. -/
theorem fresh_noise (a : Name) {n : ℕ} (e : Fin n → p.Party) (he : Injective e) (P : Fin n → Prop) [DecidablePred P] (h : Fin n → Shares) (TX : Tab (XVal R))
    (hT : ∀ l h', TX (.inr (a, e l, h')) = none) :
    Coupled (fun r y => r.1 = y ∧ (∀ l, ¬ P l → r.2 (.inr (a, e l, h l)) = some (y l)) ∧ ∀ x, (∀ l h', x ≠ .inr (a, e l, h')) → r.2 x = TX x) 1 0
      (lawWith (ro (xlaw ν)) (each n fun l => if P l then pure 0 else noiseCell a (e l) (h l)) TX) (each n fun l => if P l then pure 0 else ν (h l)) := by
  induction n generalizing TX with
  | zero => exact .pure ⟨rfl, fun l => l.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    have one : Coupled (fun r y => r.1 = y ∧ (¬ P 0 → r.2 (.inr (a, e 0, h 0)) = some y) ∧ ∀ x, (∀ h', x ≠ .inr (a, e 0, h')) → r.2 x = TX x) 1 0
        (lawWith (ro (xlaw ν)) (if P 0 then pure 0 else noiseCell a (e 0) (h 0)) TX) (if P 0 then pure 0 else ν (h 0)) := by
      split
      · exact .pure ⟨rfl, fun u => (u ‹_›).elim, fun _ _ => rfl⟩
      · rw [noiseCell, lawWith_call, ro_none _ (hT 0 _), ← PMF.map_id (ν (h 0))]
        exact coupled_maps _ fun v _ => ⟨rfl, fun _ => by simp, fun x u => update_of_ne (u _) ..⟩
    have ne (l : Fin n) : e l.succ ≠ e 0 := fun u => Fin.succ_ne_zero l (he u)
    rw [each, each, lawWith_seq]
    refine coupled_seq one fun r y ⟨r₁, r₂, r₃⟩ => ?_
    rw [lawWith_seq]
    refine coupled_seq (ih (fun l => e l.succ) (fun _ _ u => Fin.succ_injective _ (he u)) (fun l => P l.succ) (fun l => h l.succ) r.2
      fun l h' => (r₃ _ fun _ u => ne l (by injection u with u; exact congrArg (·.2.1) u)).trans (hT ..)) fun r' y' ⟨s₁, s₂, s₃⟩ => .pure ⟨by rw [r₁, s₁], fun l u => ?_, fun x u => ?_⟩
    · refine Fin.cases (fun u => ?_) (fun l u => s₂ l u) l u
      exact (s₃ _ fun l _ v => ne l (by injection v with v; exact (congrArg (·.2.1) v).symm)).trans (r₂ u)
    · exact (s₃ x fun l => u l.succ).trans (r₃ x (u 0))

end LargeTables.Wire.Ends.Real
