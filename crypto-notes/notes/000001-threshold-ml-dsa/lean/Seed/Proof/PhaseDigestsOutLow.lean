import Seed.Proof.PhaseDigestsOutStep
/-! # The runs and parts that were hashed follow from the game on digests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {kem : Kem Sd Cn EK DK Ct K} {c : Code w.toCore Hs} {h : In w.toCore Hs → Hs} {L : Finset (In w.toCore Hs)} {J : Finset Hs} {j : F}
  {ω : Om Sd Cn Hs w} {u : DCall w.toCore Hs} {a : St Hs w} {y : Inbox F (τ w.toCore Hs)} {σ' : Scene F (τ w.toCore Hs)}
variable {L' : Finset (In w.toCore Hs)} {t : In w.toCore Hs}

theorem post_context {τ : Types} {q : Plan F τ} {H e m x m' o} (r : round q H e m x = some (m', some o)) :
    ∃ s, m'.last = some s ∧ o.1 = context q m' s := by
  rcases round_cases r with ⟨-, -, b, -⟩ | ⟨b, -⟩ | ⟨n, s, b, ps, sl, -, rfl, b'⟩
  · cases b
  · cases b
  · cases b'; exact ⟨s, rfl, by cases s <;> rfl⟩
theorem parts_none {τ : Types} {q : Plan F τ} {H} {m : Member F τ} (b : m.joins = none) (i s l) :
    parts q H (frameOf q m) i s l = none := by
  simp only [parts, capsule, frameOf, b, Option.getD_none, Option.map_none, ite_self]
/-- The run of a member on digests. -/
def runAt (m : Member F (τ w.toCore Hs)) : w.τ.Run := ((m.batch, m.out), m.joins.getD fun _ => none)
variable (g : Host F (τ w.toCore Hs)) (σ' j y t) in
/-- The runs and parts that a round shows, and those that it hashes unseen. -/
def Shows : Prop := ∃ m o, g.out σ' j y = some (m, some o) ∧ ((∃ i ∈ w.base.committee, t = .part (o.2.2.1 i)) ∨
  ((m.last = some .deal ∨ m.last = some .state) ∧ t = .run (runAt m)))
variable (g : Host F (τ w.toCore Hs)) (σ' j y t) in
def Hides : Prop := let m := σ'.mem j; let y' := g.filtered σ' y
  t = .run ((m.batch, m.out), g.listed m y') ∨ t = .run (runAt m) ∨ ∃ i ∈ w.base.committee, ∃ l ∈ w.base.committee,
    ∃ s ∈ seedsIn g.plan m (g.heard σ' j y) i, t = .part (if m.last = some .join then none else
      parts (τ := τ w.toCore Hs) g.plan (g.tablesOf m y') (frameOf g.plan (mid g.plan m y')) i s l)

theorem attached_sub : attached (w := w) (Hs := Hs) (inbox kem c ω a j y) .part .slice ⊆
    attached (upX ω.2.1 c a.2.1 j y) .part .slice := by
  refine biUnion_mono fun i _ => union_subset_union (union_subset_union ?_ ?_) ?_
  all_goals
    intro r b
    obtain ⟨p, b1, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toFinset.1 b)
    exact Option.mem_toFinset.2 (Option.mem_map_of_mem _ (Option.filter_eq_some_iff.1 b1).1)
theorem attached_low (ht : Low t) (e : ∀ t, Low t → (t ∈ L ↔ t ∈ L'))
    (b : t ∈ attached (upX h c L j y) .part .slice) : t ∈ attached (upX h c L' j y) .part .slice := by
  have e1 : pick h L .part = pick h L' .part :=
    funext fun _ => pick_congr fun r => and_congr_left fun _ => e _ trivial
  obtain ⟨i, hi, b⟩ := mem_biUnion.1 b
  refine mem_biUnion.2 ⟨i, hi, mem_union_left _ (mem_union_left _ ?_)⟩
  simp only [mem_union, Option.mem_toFinset, Option.mem_def, Option.map_eq_some_iff] at b
  rcases b with (⟨p, b0, rfl⟩ | ⟨p, b0, rfl⟩) | ⟨p, b0, rfl⟩ <;> try exact ht.elim
  obtain ⟨⟨v, d, p, l⟩, b1, rfl⟩ := Option.map_eq_some_iff.1 b0
  refine Option.mem_toFinset.2 (Option.map_eq_some_iff.2 ⟨_, Option.map_eq_some_iff.2 ⟨_, b1, rfl⟩, ?_⟩)
  cases d <;> simp only [Prod.map, upGot, e1]
theorem mem_hidden (ht : Low t) {g : Host F w.τ} {m y} : t ∈ hidden h c g m y 0 ↔
    t = .run (nameOf g.plan m, g.listed m y) ∨ t = .run (runOf g.plan m) ∨ t ∈ attached y .part .slice ∨
      ∃ i ∈ w.base.committee, ∃ l ∈ w.base.committee, ∃ s ∈ seedsIn g.plan m (view g.plan m y).1 i,
        t = .part (parts g.plan (g.tablesOf m y) (frameOf g.plan (mid g.plan m y)) i s l) := by
  simp only [hidden, mem_union, mem_insert, mem_singleton, mem_biUnion, Option.mem_toFinset, Option.mem_def,
    Option.map_eq_some_iff, or_assoc]
  refine or_congr_right (or_congr_right (or_congr_right (exists_congr fun i => and_congr_right fun _ =>
    exists_congr fun l => and_congr_right fun _ => ⟨fun b => b.elim (fun b => (b ▸ ht).elim) ?_, ?_⟩)))
  · exact fun ⟨s, b1, b2⟩ => ⟨s, b1, b2.symm⟩
  · exact fun ⟨s, b1, b2⟩ => .inr ⟨s, b1, b2.symm⟩
theorem not_low (ht : Low t) {n : ℕ} : t ∉ unseen kem c ω a (n + 1) u := by
  rcases u with (_ | _ | ⟨j, y⟩ | _) | _ | _ | _ | _ <;> try exact notMem_empty _
  intro b
  rcases n with _ | _ | _ | n <;>
    simp only [unseen, hidden, Nat.succ_ne_zero, if_false, union_empty, mem_biUnion, mem_union, mem_insert,
      mem_singleton, Option.mem_toFinset, Option.mem_def, Option.map_eq_some_iff, notMem_empty] at b
  · obtain ⟨_, -, ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩⟩ := b <;> exact ht
  · rcases b with rfl | rfl <;> exact ht
  · rcases b with rfl | rfl | rfl <;> exact ht

variable (ta : At kem c L J ω (.act (.round j y)) a) (mt : Match c ω.2.1 σ' a.1) (ht : Low t)
include ta mt ht
theorem At.shows : t ∈ grown kem c ω a (.act (.round j y)) ↔ t ∈ a.2.1 ∨ Shows j y σ' t (gR kem ω) := by
  rw [grown, mem_union, Shows, ta.out mt]
  refine or_congr_right ?_
  rcases e : outOf kem c ω a j y with _ | ⟨m, _ | o⟩
  · simp [dgOut]
  · simp [dgOut]
  obtain ⟨s, s1, s2⟩ := post_context (out_round e).2
  simp only [dgOut, Option.map_some, Option.join_some, Option.getD_some, mem_shown, Option.some.injEq, Prod.mk.injEq]
  refine ⟨fun b => ⟨_, _, ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · rcases b with ⟨i, hi, rfl | rfl⟩ | ⟨r, b, rfl⟩ | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ | ⟨_, _, -, -, _, -, _, _, _, -, rfl⟩ |
      ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> try exact ht.elim
    · exact .inl ⟨i, hi, rfl⟩
    · rw [s2] at b
      cases s <;> cases b
      · exact .inr ⟨.inl s1, rfl⟩
      · exact .inr ⟨.inr s1, rfl⟩
  · rintro ⟨_, _, ⟨rfl, rfl⟩, ⟨i, hi, rfl⟩ | ⟨b, rfl⟩⟩
    · exact .inl ⟨i, hi, .inl rfl⟩
    · refine .inr (.inl ⟨_, ?_, rfl⟩)
      rw [s2]
      rcases b with b | b <;> cases s1.symm.trans b <;> rfl
theorem At.hides (hj : j ∈ w.base.committee) : t ∈ unseen kem c ω a 0 (.act (.round j y)) ↔
    Hides j y σ' t (gR kem ω) ∨ t ∈ attached y .part .slice ∨ t ∈ attached (upX ω.2.1 c a.2.1 j y) .part .slice := by
  have e1 : ∀ i s l, (if (σ'.mem j).last = some .join then none else parts (gR kem ω).plan ((gR kem ω).tablesOf
      (σ'.mem j) ((gR kem ω).filtered σ' y)) (frameOf (gR kem ω).plan (Real.mid (gR kem ω).plan (σ'.mem j)
        ((gR kem ω).filtered σ' y))) i s l) = parts (gOf kem ω).plan ((gOf kem ω).tablesOf (a.1.mem j)
      (inbox kem c ω a j y)) (frameOf (gOf kem ω).plan (Real.mid (gOf kem ω).plan (a.1.mem j)
        (inbox kem c ω a j y))) i s l := fun i s l => by
    by_cases b : (a.1.mem j).last = some .join
    · rw [if_pos (by rw [mt.mem]; exact b), Real.mid, if_neg (by rw [b]; nofun),
        parts_none ((ta.lite.mem j).early (.inr b))]
    · rw [if_neg (by rw [mt.mem]; exact b), ta.tables mt hj, ta.mid mt hj,
        ← mid_dg ta.zero ta.clear.1 (ta.lite.mem j).keeps (ta.heard hj) ta.hidden ta.base]
      exact congrFun
        (parts_dg ta.zero ta.clear.1 (ta.lite.mem j).keeps (ta.heard hj) ta.hidden ta.base ta.agrees b i s) l
  rw [unseen, if_pos rfl, mem_union, mem_union, mem_hidden ht, Hides]
  dsimp only
  simp only [e1]
  rw [ta.listed mt hj, ta.seeds mt hj, mt.mem]
  exact ⟨fun b => b.elim (fun b => b.elim (fun b => .inl (.inl b)) fun b => b.elim (fun b => .inl (.inr (.inl b)))
    fun b => b.elim (fun b => .inr (.inr (attached_sub b))) fun b => .inl (.inr (.inr b))) .inr,
    fun b => b.elim (fun b => .inl (b.imp_right (.imp_right .inr))) .inr⟩
end Seed.Phase.Real
