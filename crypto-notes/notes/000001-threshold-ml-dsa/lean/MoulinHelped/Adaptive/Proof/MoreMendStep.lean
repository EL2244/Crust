import MoulinHelped.Adaptive.Proof.MoreMendForm
import MoulinHelped.Adaptive.Proof.MoreMendDeal
/-! # The patch of the rounds, one link after the other -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {m : ℕ} {π : Table G} {h : Party G} {v : Vals} {bd : Transcript G → Table G}
namespace Mend

/-- The rounds that are closed once the first m links are patched. -/
def mixed (P : Finset (Party G)) (j : Party G) (zf : Stand G) (m : ℕ) (d : Transcript G) : Prop :=
  Shut P zf d ∨ d ∈ (zf.links.map (·.1)).take m ∧ Shut (insert j P) zf d
/-- The state at that time. -/
def standAt (bd : Transcript G → Table G) (zf : Stand G) (m : ℕ) : Stand G :=
  { zf with links := zf.links.mapIdx fun k y => if k < m then y else (y.1, y.2 + bd y.1) }
variable (g P j Sx Sp zf nf lf) in
/-- The notes and the ideal signer at that time. -/
structure Stage (m : ℕ) (n : Notes G) (l : List KeyState) : Prop where
  fixed : n.coins = nf.coins ∧ n.moved = nf.moved ∧ n.masks = nf.masks
  sent : ∀ d, n.sent d = if d ∈ (zf.links.map (·.1)).take m then nf.sent d else
    fun i => if i ∈ d.task.signers \ P ∧ zf.s.Marked i d then want g P j zf nf d i else 0
  boxed : Boxed g Sx Sp (mixed P j zf m) zf.w n l
  lag : Lag (onBlocks Sx) lf l
theorem mixed_shut (c : mixed P j zf m d) : Shut (insert j P) zf d := c.elim (shut_mono · (subset_insert _ _)) (·.2)
theorem chain_mixed (fit : G.Fit) (bears : G.Bears (insert j P)) (neat : Neat g zf) (scope : Scope Sx Sp (insert j P) zf) (m : ℕ) :
    Chain Sx Sp zf.w (mixed P j zf m) := by
  have ch := chain_shut fit bears subset_rfl neat scope
  have ch' := chain_shut fit bears (subset_insert j P) neat scope
  refine ⟨fun d c => (mixed_shut c).1, fun d c C hC u lt => c.imp (ch'.pred d · C hC u lt) fun c => ⟨?_, ch.pred d c.2 C hC u lt⟩,
    fun d d' c c' => ch.line d d' (mixed_shut c) (mixed_shut c'), fun d c => ch.off d (mixed_shut c)⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem c.1
  rw [List.getElem?_take] at hk
  split_ifs at hk with lt'
  exact (List.take_prefix_take_left lt'.le).subset (neat.links.2.2 k d hk C hC u lt)
section
variable (e : zf.links[m]? = some (d, π))
include e
theorem key_get : (zf.links.map (·.1))[m]? = some d := by rw [List.getElem?_map, e]; rfl
theorem mem_next : d' ∈ (zf.links.map (·.1)).take (m + 1) ↔ d' ∈ (zf.links.map (·.1)).take m ∨ d' = d := by
  rw [List.take_add_one, key_get e, List.mem_append]; simp
theorem not_yet (neat : Neat g zf) : d ∉ (zf.links.map (·.1)).take m := fun c => by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem c
  rw [List.getElem?_take] at hk
  split_ifs at hk with lt
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 (key_get e)
  exact lt.ne ((neat.links.1.getElem_inj_iff).1 (e1.trans e2.symm))
theorem stand_get : (standAt bd zf m).links[m]? = some (d, π + bd d) := by
  simp only [standAt, List.getElem?_mapIdx, e, Option.map_some, lt_irrefl, if_false]
theorem stand_set : ({ standAt bd zf m with links := (standAt bd zf m).links.set m (d, π) } : Stand G) = standAt bd zf (m + 1) := by
  simp only [standAt, Stand.mk.injEq, true_and]
  refine List.ext_getElem? fun k => ?_
  by_cases q : m = k
  · subst q
    rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 e).1), List.getElem?_mapIdx, e, Option.map_some, if_pos (Nat.lt_succ_self _)]
  · rw [List.getElem?_set_ne q, List.getElem?_mapIdx, List.getElem?_mapIdx]
    congr 1; funext y; exact if_congr (by omega) rfl rfl
theorem mixed_next : mixed P j zf (m + 1) d' ↔ mixed P j zf m d' ∨ d' = d ∧ Shut (insert j P) zf d := by
  simp only [mixed, mem_next e]
  constructor
  · rintro (c | ⟨c | rfl, c'⟩)
    exacts [.inl (.inl c), .inl (.inr ⟨c, c'⟩), .inr ⟨rfl, c'⟩]
  · rintro ((c | c) | ⟨rfl, c⟩)
    exacts [.inl c, .inr ⟨.inl c.1, c.2⟩, .inr ⟨.inr rfl, c⟩]
theorem mixed_same (c : Shut (insert j P) zf d → Shut P zf d) : mixed P j zf (m + 1) d' ↔ mixed P j zf m d' :=
  (mixed_next e).trans ⟨fun x => x.elim id fun x => x.1 ▸ .inl (c x.2), .inl⟩
/-- The messages on d are now those of the left side. -/
theorem Stage.next {n₀ : Notes G} (st : Stage g P j Sx Sp zf nf lf m n₀ l) (same : n.coins = n₀.coins ∧ n.moved = n₀.moved ∧ n.masks = n₀.masks ∧ n.sent = n₀.sent)
    (boxed : Boxed g Sx Sp (mixed P j zf (m + 1)) zf.w n l₁) (lag : Lag (onBlocks Sx) lf l₁) :
    Stage g P j Sx Sp zf nf lf (m + 1) { n with sent := update n.sent d (nf.sent d) } l₁ := by
  refine ⟨⟨same.1.trans st.fixed.1, same.2.1.trans st.fixed.2.1, same.2.2.1.trans st.fixed.2.2⟩, fun d' => ?_,
    boxed.notes rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) fun _ => Iff.rfl, lag⟩
  by_cases q : d' = d
  · subst q; rw [if_pos ((mem_next e).2 (.inr rfl))]; exact update_self d' _ n.sent
  · show update n.sent d _ d' = _
    rw [update_of_ne q, same.2.2.2, st.sent]
    exact if_congr ((mem_next e).trans (or_iff_left q)).symm rfl rfl
variable (neat : Neat g zf) (hC : C ∈ crowds zf.w) (r : Round C d)
include neat hC r
omit e in
theorem sender_iff : (zf.sender d i).isSome ↔ zf.s.Marked i d := by
  refine ⟨fun c => by_contra fun q => by simp [sender_none q] at c, fun c => ?_⟩
  obtain ⟨a, ea, -⟩ := neat.sender hC r.under c
  rw [ea]; rfl
theorem landed_eq (said : Said g (insert j P) zf nf lf) (hj : j ∈ d.task.signers)
    (sent : n.sent d = fun i => if i ∈ d.task.signers \ P ∧ zf.s.Marked i d then want g P j zf nf d i else 0)
    (back : π + bd d + tug P j h (v - padAmong (π + bd d) (insert j (d.task.signers \ insert j P)) j) = π) :
    landed P j (standAt bd zf m) m d (π + bd d) h v n = (standAt bd zf (m + 1), { n with sent := update n.sent d (nf.sent d) }) := by
  simp only [landed, back, stand_set e, Prod.mk.injEq, true_and]
  congr 2
  funext i
  have iff : ((standAt bd zf m).sender d i).isSome ↔ zf.s.Marked i d := sender_iff (zf := zf) neat hC r
  by_cases c : i ∈ d.task.signers \ insert j P ∧ zf.s.Marked i d
  · have ne : i ≠ j := fun q => (mem_sdiff.1 c.1).2 (q ▸ mem_insert_self _ _)
    rw [if_pos ⟨c.1, iff.2 c.2⟩, sent]
    simp only [if_pos (And.intro (sdiff_subset_sdiff subset_rfl (subset_insert j P) c.1) c.2), want, if_neg ne, if_pos hj,
      linkAt_eq neat (List.mem_of_getElem? e), add_sub_cancel_right]
  · rw [if_neg fun q => c ⟨q.1, iff.1 q.2⟩, said.zero d i c]
end
end Mend
end MoulinHelped.Adaptive.More
