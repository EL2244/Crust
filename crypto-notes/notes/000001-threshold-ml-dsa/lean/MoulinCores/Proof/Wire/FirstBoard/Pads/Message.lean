import MoulinCores.Proof.Wire.FirstBoard.Pads.Cells
import MoulinCores.Proof.Wire.Pads.Message

/-! # One message under pads: an entry is uniform unless it completes its sum -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Pairs
open Common Common.KeyOnly SeedEngine SeedEngine.Proof Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C : Finset p.Party}

section Any
variable {M : Type} [AddCommGroup M] [Fintype M] {E : Finset p.Party → M →+ M}
/-- For any group of messages whose entries are sorted by their senders. -/
theorem message_law (hE : ∀ O O' x, E O (E O' x) = if O = O' then E O x else 0) {j : p.Party} {gather : (Finset p.Party → M) → M}
    (hg : ∀ g, gather g = ∑ O with j ∈ O, E O (g O)) (W : Finset p.Party)
    (old : Sym2 p.Party → Option M) (t rst : Finset p.Party → M) (fresh : ∀ i, i ∉ W → old s(j, i) = none)
    (done : ∀ O, j ∈ O → (O \ C).erase j ⊆ W → ∀ ω : Sym2 p.Party → M,
      E O (t O + ∑ i ∈ (O \ C).erase j, signed j i ((old s(j, i)).getD (ω s(j, i)))) = E O (rst O)) (g : M → ℝ≥0∞) :
    mean (unif (Sym2 p.Party → M))
        (fun ω => g (gather fun O => t O + ∑ i ∈ (O \ C).erase j, signed j i ((old s(j, i)).getD (ω s(j, i))))) =
      mean (unif M) fun u => g (gather fun O => if (O \ C).erase j ⊆ W then rst O else u) := by
  let I : Finset (Finset p.Party) := {O | j ∈ O ∧ ¬ (O \ C).erase j ⊆ W}
  have pick (O : Finset p.Party) : ∃ i, O ∈ I → i ∈ (O \ C).erase j ∧ i ∉ W := by
    by_cases h : O ∈ I
    · obtain ⟨i, a, b⟩ := not_subset.1 (mem_filter.1 h).2.2
      exact ⟨i, fun _ => ⟨a, b⟩⟩
    · exact ⟨j, fun k => (h k).elim⟩
  choose i₀ hi₀ using pick
  let x (O : Finset p.Party) (ω : Sym2 p.Party → M) := t O + ∑ i ∈ (O \ C).erase j, signed j i ((old s(j, i)).getD (ω s(j, i)))
  let base : M := ∑ O with j ∈ O ∧ (O \ C).erase j ⊆ W, E O (rst O)
  let Q (u : M) : M := ∑ O ∈ I, E O u
  have parts (y : Finset p.Party → M) (h : ∀ O, j ∈ O → (O \ C).erase j ⊆ W → E O (y O) = E O (rst O)) :
      gather y = base + ∑ O ∈ I, E O (y O) := by
    rw [hg, ← sum_filter_add_sum_filter_not _ fun O => (O \ C).erase j ⊆ W, filter_filter, filter_filter]
    exact congrArg (· + _) (sum_congr rfl fun O k => h O (mem_filter.1 k).2.1 (mem_filter.1 k).2.2)
  have left (ω) : gather (fun O => x O ω) = base + ∑ O ∈ I, E O (x O ω) := parts _ fun O a b => done O a b ω
  have right (u) : gather (fun O => if (O \ C).erase j ⊆ W then rst O else u) = base + Q u :=
    (parts _ fun O _ b => by rw [if_pos b]).trans
      (congrArg _ (sum_congr rfl fun O k => by rw [if_neg (mem_filter.1 k).2.2]))
  let d (δ : M) (s : Sym2 p.Party) : M := ∑ O ∈ I, if s = s(j, i₀ O) then signed j (i₀ O) (E O δ) else 0
  have ed (δ s) {O} (k : O ∈ I) : E O (d δ s) = if s = s(j, i₀ O) then signed j (i₀ O) (E O δ) else 0 := by
    rw [map_sum, sum_eq_single_of_mem O k fun O' _ ne => ?_]
    · split_ifs
      · rw [Wire.Pads.map_signed, hE, if_pos rfl]
      · exact map_zero _
    · split_ifs
      · rw [Wire.Pads.map_signed, hE, if_neg ne.symm, Pad.signed_zero]
      · exact map_zero _
  have moves (δ ω) {O} (k : O ∈ I) : E O (x O (ω + d δ)) = E O (x O ω) + E O δ := by
    have one (i) (hi : i ∈ (O \ C).erase j) : E O (signed j i ((old s(j, i)).getD ((ω + d δ) s(j, i)))) =
        E O (signed j i ((old s(j, i)).getD (ω s(j, i)))) + if i = i₀ O then E O δ else 0 := by
      rcases e : old s(j, i) with _ | v
      · rw [Option.getD_none, Option.getD_none, Pi.add_apply, Pad.signed_add, map_add, Wire.Pads.map_signed _ j i (d δ _), ed δ _ k]
        by_cases a : i = i₀ O
        · rw [if_pos (by rw [a]), if_pos a, a, Pad.signed_signed]
        · rw [if_neg fun k => a (Sym2.congr_right.1 k), if_neg a, Pad.signed_zero]
      · have ne : i ≠ i₀ O := fun a => by rw [a, fresh _ (hi₀ O k).2] at e; cases e
        rw [if_neg ne, add_zero]; rfl
    simp only [x, map_add, map_sum]
    rw [sum_congr rfl one, sum_add_distrib, sum_ite_eq', if_pos (hi₀ O k).1, add_assoc]
  have fixed (ω δ) : ∑ O ∈ I, E O (x O ω) + Q δ = Q (∑ O ∈ I, E O (x O ω) + δ) := by
    simp only [Q, map_add, sum_add_distrib, map_sum, hE]
    exact congrArg (· + _) (sum_congr rfl fun O k => by rw [sum_ite_eq, if_pos k])
  have one (δ) : mean (unif (Sym2 p.Party → M)) (fun ω => g (gather fun O => x O ω)) =
      mean (unif (Sym2 p.Party → M)) fun ω => g (base + Q (∑ O ∈ I, E O (x O ω) + δ)) := by
    rw [← mean_unif_equiv (Equiv.addRight (d δ))]
    refine mean_congr _ fun ω _ => congrArg g ?_
    rw [Equiv.coe_addRight, left, ← fixed, sum_congr rfl fun O k => moves δ ω k, sum_add_distrib]
  show mean _ (fun ω => g (gather fun O => x O ω)) = _
  simp only [right]
  rw [← mean_const (unif M) (mean _ fun ω => g (gather fun O => x O ω)), mean_congr _ fun δ _ => one δ, mean_comm,
    ← mean_const (unif (Sym2 p.Party → M)) (mean (unif M) fun u => g (base + Q u))]
  exact mean_congr _ fun ω _ => mean_unif_equiv (Equiv.addLeft _) fun u => g (base + Q u)
end Any

/-- The values toward the members of `S`. -/
def toward {A : Type} [AddCommGroup A] (S : Finset p.Party) : (p.Party → A) →+ (p.Party → A) where
  toFun x i := if i ∈ S then x i else 0
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
theorem toward_toward {A : Type} [AddCommGroup A] (S : Finset p.Party) (x : p.Party → A) : toward S (toward S x) = toward S x := by
  funext i; simp only [toward, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; split_ifs <;> rfl
/-- The low part of a stage whose senders are `O`. -/
def lows (c : p.Crew) (O : Finset p.Party) (s : ℕ) : Vec 6 Fq →+ Vec 6 Fq where
  toFun x i := if p.stage (p.slot i) = s ∧ p.openers c (p.slot i) = O then x i else 0
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
/-- The entries of a message whose senders are `O`. -/
def entry (c : p.Crew) (O : Finset p.Party) : (l : Label R) → l.Msg →+ l.Msg
  | .top .. => { toFun x e := if p.openers c (p.slot e.1) = O then x e else 0
                 map_zero' := by funext e; simp
                 map_add' x y := by funext e; simp only [Pi.add_apply]; split_ifs <;> simp }
  | .stage _ s _ => (lows c O s).prodMap (if s = p.last ∧ p.signers c = O then (AddMonoidHom.id _).prodMap (toward (p.signers c)) else 0)
  | .open .. => if p.signers c = O then .id _ else 0
  | .answer .. => if p.signers c = O then (toward (p.signers c)).prodMap ((toward (p.signers c)).prodMap (.id _)) else 0
theorem gather_eq {c : p.Crew} {j : p.Party} (hj : j ∈ p.signers c) (l : Label R) (g : Finset p.Party → l.Msg) :
    l.gather c j g = ∑ O with j ∈ O, entry c O l (g O) := by
  cases l with
  | top a m =>
    funext e
    simp only [Label.gather, entry, Finset.sum_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_ite_eq, mem_filter, mem_univ, true_and]
  | stage a s v =>
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [Label.gather, entry, lows, Prod.fst_sum, Finset.sum_apply, AddMonoidHom.coe_prodMap, Prod.map_fst, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk]
      by_cases h : p.stage (p.slot i) = s <;> simp [h]
    · simp only [Label.gather, entry, Prod.snd_sum, AddMonoidHom.coe_prodMap, Prod.map_snd]
      rw [sum_eq_single_of_mem (p.signers c) (by simpa using hj) fun O _ h => by rw [if_neg fun k => h k.2.symm]; rfl]
      by_cases h : s = p.last
      · rw [if_pos h, if_pos ⟨h, rfl⟩]; rfl
      · rw [if_neg h, if_neg fun k => h k.1]; rfl
  | «open» a v =>
    simp only [Label.gather, entry]
    rw [sum_eq_single_of_mem (p.signers c) (by simpa using hj) fun O _ h => by rw [if_neg h.symm]; rfl, if_pos rfl]; rfl
  | answer a v e =>
    simp only [Label.gather, entry]
    rw [sum_eq_single_of_mem (p.signers c) (by simpa using hj) fun O _ h => by rw [if_neg h.symm]; rfl, if_pos rfl]; rfl
theorem entry_entry (c : p.Crew) (l : Label R) (O O' : Finset p.Party) (x : l.Msg) :
    entry c O l (entry c O' l x) = if O = O' then entry c O l x else 0 := by
  cases l with
  | top a m =>
    funext e
    simp only [entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_apply, Pi.zero_apply]
    split_ifs <;> simp_all
  | stage a s v =>
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [entry, lows, AddMonoidHom.coe_prodMap, Prod.map_fst, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      split_ifs <;> simp_all
    · simp only [entry, AddMonoidHom.coe_prodMap, Prod.map_snd]
      split_ifs <;> simp_all [Prod.map, toward_toward]
  | «open» a v => simp only [entry]; split_ifs <;> simp_all
  | answer a v e => simp only [entry]; split_ifs <;> simp_all [Prod.map, toward_toward]
theorem entry_gather {c : p.Crew} {j : p.Party} (hj : j ∈ p.signers c) {O : Finset p.Party} (hO : j ∈ O) (l : Label R)
    (g : Finset p.Party → l.Msg) : entry c O l (l.gather c j g) = entry c O l (g O) := by
  rw [gather_eq hj, map_sum]
  simp only [entry_entry]
  rw [sum_ite_eq, if_pos (by simpa using hO)]

variable (C) in
/-- The message before wrap and lock, on the terms `t` and the pads `w`. -/
def plain (c : p.Crew) (j : p.Party) (l : Label R) (t : p.Party → Finset p.Party → l.Msg) (w : Sym2 p.Party → l.Msg) : l.Msg :=
  l.gather c j fun O => t j O + ∑ i ∈ (O \ C).erase j, signed j i (w s(j, i))
theorem plain_congr (c j) (l : Label R) (t) {w w' : Sym2 p.Party → l.Msg} (h : ∀ s, j ∈ s → w s = w' s) :
    plain C c j l t w = plain C c j l t w' := by
  have e (i : p.Party) : w s(j, i) = w' s(j, i) := h _ (Sym2.mem_mk_left _ _)
  simp only [plain, e]
/-- The completing entry. -/
theorem completes (c : p.Crew) (l : Label R) (t) {O : Finset p.Party} {j : p.Party} (hj : j ∈ O \ C) (w : Sym2 p.Party → l.Msg)
    (sent : p.Party → l.Msg) (hs : ∀ i ∈ (O \ C).erase j, i ∈ p.signers c ∧ sent i = plain C c i l t w) :
    entry c O l (t j O + ∑ i ∈ (O \ C).erase j, signed j i (w s(j, i))) =
      entry c O l (∑ i ∈ O \ C, t i O - ∑ i ∈ (O \ C).erase j, sent i) := by
  let y (i : p.Party) := t i O + ∑ k ∈ (O \ C).erase i, signed i k (w s(i, k))
  have a : entry c O l (∑ i ∈ (O \ C).erase j, sent i) = entry c O l (∑ i ∈ (O \ C).erase j, y i) := by
    rw [map_sum, map_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(hs i hi).2, plain, entry_gather (hs i hi).1 (mem_sdiff.1 (mem_of_mem_erase hi)).1]
  have b : y j + ∑ i ∈ (O \ C).erase j, y i = ∑ i ∈ O \ C, t i O := by
    rw [add_sum_erase _ _ hj, sum_add_distrib, Pad.sum_signed, add_zero]
  show entry c O l (y j) = _
  rw [map_sub, a, ← b, map_add _ (y j)]
  abel

end MoulinCores.Wire.First.Mid.Pairs
