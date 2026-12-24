import MoulinTables.Proof.Wire.Ends.Relay.Hosts

/-! # The walk along released positions: the translator's questions meet the last board's test -/
noncomputable section
namespace MoulinTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinCores.Wire.Relay (both byG)
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

def askL (J : Job R) (v : View p) (M : Notes R) (i : Fin 16) : Code' R (Notes R) :=
  if Released v i ∧ v.list.signers \ C ⊆ M.who (.step v) ∧ J.Live v i then unlock C C' J.setting v i (J.answer v i) M else pure M
def askR (σ : Setting R) (v : View p) (M : Notes R) (i : Fin 16) : Relay R (Notes R) :=
  if Released v i ∧ v.list.signers \ C ⊆ M.who (.step v) then do
    let z : Option (Option (Vec 5 Fq)) ← pass (.inr (.ask v.list.coin)); z.elim (pure M) fun z => unlock C C' σ v i z M
  else pure M
/-- The two sides after a part of the walk that began with the book `B` and the notes `M`. -/
def Walked (B : Book p) (V : Vault p) (M : Notes R) (e : Name → View p → ℕ) (a : Notes R × Cells R × Unit) (b : Notes R × Cells R × Book p × Vault p) : Prop :=
  Alike a.1 b.1 ∧ a.2.1 = b.2.1 ∧ b.2.2.2 = V ∧ (∃ ρ, b.2.2.1 = swap B ρ ∧ Same ρ B.records) ∧ b.2.2.1.Sound C C' ∧ Known g C key b.2.2.1 V b.1 e ∧
    Knows M b.1 ∧ b.1.who = M.who

variable {g C C' Q key} {B : Book p} {V : Vault p} {M M' : Notes R} {v : View p}
theorem walk_idle (J : Job R) (σ) (h : ¬ v.list.signers \ C ⊆ M'.who (.step v)) (m : Alike M M') (l : List (Fin 16)) :
    l.foldlM (askL C C' J v) M = pure M ∧ l.foldlM (askR C C' σ v) M' = pure M' := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons i l ih =>
    rw [List.foldlM_cons, List.foldlM_cons, askL, askR, if_neg fun e => h (m.who ▸ e.2.1), if_neg fun e => h e.2]
    exact ih
theorem law_ask {n r x y} (hk : B.key ≠ none) (hr : B.records n = some r) (hx : r.list.positions[r.asked]? = some x) (hy : r.masks[r.asked]? = some y)
    (a : r.asked < r.ready ∧ r.passed = none) : let z := if Pass V x y.2 then some ((V.nonces x.attempt).mask + modq (scale y.1 key.2.1)) else none
    lawWith (beside g (Vault.answer key)) (Book.step C C' Q (.ask n) B) V =
      .pure ((some z, B.note n { r with asked := r.asked + 1, passed := z.map fun _ => r.asked }), V) := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk
  simp only [Book.step, e, act, hr, Option.elim, hx, hy, if_pos a, lawWith_map]
  erw [law_vault]; exact PMF.pure_map ..
theorem ask_refused {n r} (hr : B.records n = some r) (a : ¬ (r.asked < r.ready ∧ r.passed = none)) :
    Book.step C C' Q (.ask n) B = pure (none, B) := by
  unfold Book.step
  cases B.key with
  | none => rfl
  | some k =>
    simp only [act, hr, Option.elim]
    split
    · exact if_neg a
    · rfl

variable {W : Desk R} {cs : List Chal} {j : p.Party} (hj : j ∈ v.list.signers \ C) (pk : Picked g key V v cs)
  (sh : v.total ≤ v.list.positions.length)
include hj pk sh
theorem walk_one (h : B.Sound C C') (hk : B.key ≠ none) (ch : Chain B) (ag : B.Agreed C v)
    (mx : ∀ u ∈ B.called j, u.list.coin = v.list.coin → u.steps.length ≤ v.steps.length) (all : v.list.signers \ C ⊆ M'.who (.step v))
    (m : Alike M M') (i : Fin 16) (k : Known g C key B V M' (upto v.list.coin i)) (T) :
    Coupled (Walked g C C' key B V M' (upto v.list.coin (i + 1))) 1 0
      (lawWith (both Table.law (byG g)) (askL C C' (listJob key W V v.list cs) v M i) (T, ()))
      (lawWith (above g C C' Q key) (askR C C' (W.setting cs) v M' i) (T, B, V)) := by
  obtain ⟨r, hr, rl, b⟩ := k.at h ch hj ag mx
  have idle (a : ¬ Released v i ∨ ¬ (r.true ∧ r.passed = none)) : Walked g C C' key B V M' (upto v.list.coin (i + 1)) (M, T, ()) (M', T, B, V) := by
    refine ⟨m, rfl, rfl, ⟨B.records, rfl, fun _ => Iff.rfl⟩, h, k.shift fun n r' w c d => ?_, ⟨rfl, rfl, rfl⟩, rfl⟩
    simp only [upto]
    split_ifs with e
    · refine ⟨by omega, fun t u => ?_⟩
      obtain rfl : r' = r := Option.some.inj (by rw [← c, e, hr])
      have wj : w ∈ B.called j := d.top.1 j (by rw [d.top.2.1, rl]; exact hj)
      have wc : w.list.coin = v.list.coin := by rw [d.top.2.1, rl]
      obtain rfl : w = v := ch j _ _ wj (ag j hj) wc (le_antisymm (mx _ wj wc) (d.top.2.2 _ ag rl.symm))
      have := a.resolve_right fun a => a ⟨t, u⟩
      have := sent_le w
      simp only [Released] at *; omega
    · exact ⟨le_rfl, fun _ _ => rfl⟩
  by_cases hi : Released v i
  swap
  · rw [askL, askR, if_neg fun e => hi e.1, if_neg fun e => hi e.1]; exact .pure (idle (.inl hi))
  have up : upto v.list.coin i v.list.coin v = i := by have := hi.1; have := hi.2; simp only [upto, if_true]; omega
  rw [up] at b
  have lv := b.live (W := W) h pk hr sh hi
  rw [askR, if_pos ⟨hi, all⟩, lawWith_seq, askL]
  erw [above_call]
  dsimp only
  by_cases t : r.true ∧ r.passed = none
  · have ra : r.asked = i := (b.ready.1 t.1).2 t.2
    have lt : i.val < v.total := hi.2.trans_le (done_total v)
    obtain ⟨x, hx⟩ : ∃ x, v.list.positions[i.val]? = some x := ⟨_, List.getElem?_eq_getElem (lt.trans_le sh)⟩
    obtain ⟨y, hy⟩ : ∃ y, r.masks[i.val]? = some y := ⟨_, List.getElem?_eq_getElem (b.total ▸ lt)⟩
    have hx' : r.list.positions[i.val]? = some x := by rw [rl, hx]
    have rp : reported v i = y.2 := ((b.truth.1 t.1).resolve_left fun e => by simpa [done, e] using hi.2).2 i hi.2 y hy
    rw [if_pos ⟨hi, m.who ▸ all, lv.2 t⟩, law_ask hk hr (ra ▸ hx') (ra ▸ hy) ⟨by rw [ra, (b.ready.1 t.1).1]; exact hi.2, t.2⟩, PMF.pure_map,
      PMF.pure_bind, job_answer hx, rp, b.chal pk hx' hy lt]
    generalize hz : (if Pass V x y.2 then some ((V.nonces x.attempt).mask + modq (scale y.1 key.2.1)) else none) = z
    refine ((twin_unlock C C' (job_agree sh) m hi z).coupled _ _ T _ _).mono (fun a c ⟨⟨d₁, d₂, d₃, d₄⟩, e₁, _, e₂⟩ => ?_) le_rfl le_rfl
    refine ⟨d₁, e₁, by rw [e₂], ⟨_, by rw [e₂]; rfl, fun n => ?_⟩, ?_, ?_, d₂, d₃⟩
    · by_cases e : n = v.list.coin
      · subst e; simp [hr]
      · rw [update_of_ne e]
    · rw [e₂]; exact h.ask hr (by rw [ra, (b.ready.1 t.1).1]; exact hi.2) t.2 z
    · rw [e₂]; exact k.ask h hr b hi t.1 t.2 hx' hy z (by rw [← hz]; split_ifs with e <;> simp [e]) d₂ d₄
  · rw [if_neg fun e => t (lv.1 e.2.2), ask_refused hr fun a => t ⟨by_contra fun u => a.1.ne (b.ready.2 u a.2), a.2⟩]
    simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind, Option.elim]
    exact .pure (idle (.inr t))
theorem walk (l : List (Fin 16)) (n : ℕ) (hl : l.map Fin.val = List.range' n l.length) (h : B.Sound C C') (hk : B.key ≠ none) (ch : Chain B)
    (ag : B.Agreed C v) (mx : ∀ u ∈ B.called j, u.list.coin = v.list.coin → u.steps.length ≤ v.steps.length)
    (all : v.list.signers \ C ⊆ M'.who (.step v)) (m : Alike M M') (k : Known g C key B V M' (upto v.list.coin n)) (T) :
    Coupled (Walked g C C' key B V M' (upto v.list.coin (n + l.length))) 1 0
      (lawWith (both Table.law (byG g)) (l.foldlM (askL C C' (listJob key W V v.list cs) v) M) (T, ()))
      (lawWith (above g C C' Q key) (l.foldlM (askR C C' (W.setting cs) v) M') (T, B, V)) := by
  induction l generalizing n B M M' T with
  | nil => exact .pure ⟨m, rfl, rfl, ⟨B.records, rfl, fun _ => Iff.rfl⟩, h, k, ⟨rfl, rfl, rfl⟩, rfl⟩
  | cons i l ih =>
    rw [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hl
    obtain ⟨rfl, hl⟩ := hl
    rw [List.foldlM_cons, List.foldlM_cons, lawWith_seq, lawWith_seq]
    refine bind_rel (walk_one hj pk sh h hk ch ag mx all m i k T) ?_
    rintro ⟨N, T₁, ⟨⟩⟩ ⟨N', _, _, _⟩ ⟨a, rfl, rfl, ⟨ρ, rfl, s⟩, b, c, d, e⟩
    refine (ih _ hl b hk ch ag mx (e ▸ all) a c T₁).mono (fun x y ⟨a', t', v', ⟨ρ', r', s'⟩, b', c', d', e'⟩ => ?_) le_rfl le_rfl
    exact ⟨a', t', v', ⟨ρ', r', fun n => (s' n).trans (s n)⟩, b', by rwa [List.length_cons, ← add_assoc, add_right_comm],
      ⟨d'.sums.trans d.sums, d'.toss.trans d.toss, d'.mask.trans d.mask⟩, e'.trans e⟩

end MoulinTables.Wire.Ends.Relay
