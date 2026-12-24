import Block.Active.Statement.EngineOuter
import MoulinUnaided.Proof.WireKeys.Streams
/-! # The zero-shares cancel, and few of their streams are read -/
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {F : Face G} {Γ : Suite G}

theorem fixed_then {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) {p : Prog Z V α} {a} (h : fixed g p = .pure a) (k : α → Prog Z V β) :
    fixed g (p >>= k) = fixed g (k a) := by
  have e (p : Prog Z V α) : fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := by
    induction p with
    | ret b => exact (PMF.pure_bind b fun a => fixed g (k a)).symm
    | draw d f ih => exact (congrArg d.bind (funext ih)).trans (PMF.bind_bind ..).symm
    | ask z f ih => exact ih _
  rw [e, h, PMF.pure_bind]
theorem fixed_list {Z ι β : Type} {V : Z → Type} (g : (z : Z) → V z) {f : ι → Prog Z V β} {v : ι → β} (h : ∀ j, fixed g (f j) = .pure (v j)) :
    ∀ l : List ι, fixed g (l.mapM f) = .pure (l.map v)
  | [] => rfl
  | j :: l => by rw [List.mapM_cons, fixed_then g (h j), fixed_then g (fixed_list g h l)]; rfl
theorem keyOf_comm (s : Name G) (i j : Party G) : keyOf s i j = keyOf s j i := by
  unfold keyOf; split <;> simp only [and_comm]
theorem marked_comm (i j : Party G) (d : Digest G) : Γ.marked i j d = Γ.marked j i d := by
  unfold Suite.marked; simp only [and_comm]
/-- Values of pairs, added by the lesser party and subtracted by the other, sum to zero. -/
theorem sum_pairs {M : Type} [AddCommGroup M] (S : Finset (Party G)) (y : Party G → Party G → M) (h : ∀ i j, y i j = y j i) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, (if i < j then y i j else -y i j) = 0 := by
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun p hp => ?_) (fun p hp _ e => ?_) (fun p hp => ?_) fun _ _ => rfl
  · have ne := ne_of_mem_erase (mem_sigma.1 hp).2
    dsimp only
    rw [h p.2 p.1]
    rcases lt_or_gt_of_ne ne with c | c
    · rw [if_neg c.not_gt, if_pos c, neg_add_cancel]
    · rw [if_pos c, if_neg c.not_gt, add_neg_cancel]
  · exact ne_of_mem_erase (mem_sigma.1 hp).2 (congrArg Sigma.fst e)
  · have := mem_sigma.1 hp
    exact mem_sigma.2 ⟨mem_of_mem_erase this.2, mem_erase.2 ⟨(ne_of_mem_erase this.2).symm, this.1⟩⟩
theorem cancels : Cancels := fun G F Γ Φ g k d => by
  let x (i j : Party G) : PadInput G := (min i j, max i j, chain (Γ.hash ∘ .inl) (nameOf d) (Γ.marked i j d).2)
  let s (i j : Party G) : Pad := g (.inr ((keyOf (nameOf d) i j, min i j, max i j), x i j))
  let y (i j : Party G) : Pad := if j ∈ G.C then (Φ.F (k (keyOf (nameOf d) i j) i j) (.inr (x i j))).2 else s i j
  refine ⟨fun i => ∑ j ∈ d.1.old.erase i, if i < j then y i j else -y i j, fun i => ?_, ?_⟩
  · rw [zeroShare, map_eq_pure_bind, fixed_then g (fixed_list g (v := fun j => if i < j then y i j else -y i j) (fun j => ?_) _),
      ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset]
    · rfl
    · by_cases c : j ∈ G.C <;> simp only [y, c, if_true, if_false] <;> rfl
  · rw [← zero_add (∑ i ∈ d.1.old \ G.C, ∑ j ∈ d.1.old ∩ G.C, _), ← sum_pairs (d.1.old \ G.C) s fun i j => by
      dsimp only [s, x]; rw [keyOf_comm _ i j, marked_comm i j, min_comm i j, max_comm i j], ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    beta_reduce
    rw [show d.1.old.erase i = (d.1.old \ G.C).erase i ∪ d.1.old ∩ G.C by
      ext j; have := mem_sdiff.1 hi
      simp only [mem_erase, mem_union, mem_sdiff, mem_inter]
      by_cases c : j ∈ G.C <;> simp only [c, not_true, not_false_iff, and_true, and_false, false_or, or_false]
      exact ⟨And.right, fun h => ⟨fun e => this.2 (e ▸ c), h⟩⟩,
      sum_union (disjoint_left.2 fun j a b => (mem_sdiff.1 (mem_of_mem_erase a)).2 (mem_inter.1 b).2)]
    exact congrArg₂ _ (sum_congr rfl fun j hj => by simp only [y, if_neg (mem_sdiff.1 (mem_of_mem_erase hj)).2])
      (sum_congr rfl fun j hj => by simp only [y, if_pos (mem_inter.1 hj).2, x])

def isBegin : Move F Γ → Bool | .begin .. => true | _ => false
theorem padding_step (Φ : Wider Γ) (x : Move F Γ) (b : Book Γ) : ∃ a ≤ 255 * b.ready.length, (padding Φ x b).Calls Sum.isRight a ∧
    Leaves (fun r => a + 255 * r.2.ready.length ≤ 255 * (b.ready.length + (isBegin x).toNat)) (padding Φ x b) := by
  have same {y : Move F Γ} {n} : ∃ a ≤ 255 * b.ready.length, ((·, b) <$> pass y).Calls Sum.isRight a ∧
      Leaves (fun r => a + 255 * r.2.ready.length ≤ 255 * (b.ready.length + n)) ((·, b) <$> pass y) :=
    ⟨0, Nat.zero_le _, ⟨le_rfl, fun _ => trivial⟩, fun _ => show 0 + 255 * b.ready.length ≤ _ by omega⟩
  cases x with
  | start j t => exact ⟨0, Nat.zero_le _, ⟨le_rfl, fun _ => trivial⟩, fun r => by cases r <;> exact (zero_add _).le⟩
  | begin c ns => exact ⟨0, Nat.zero_le _, ⟨le_rfl, fun _ => trivial⟩, fun r => by
      cases r <;> exact (zero_add _).trans_le (Nat.mul_le_mul_left _ (by simp [isBegin]))⟩
  | key => exact ⟨0, Nat.zero_le _, ⟨le_rfl, fun _ => trivial⟩, fun _ => (zero_add _).le⟩
  | reply c r held sum tags =>
    rw [padding]
    split
    swap; · exact same
    rename_i i t ns x _ e
    split_ifs with q
    swap; · exact same
    have lt : (b.ready.filter (·.1 ≠ c)).length < b.ready.length :=
      List.length_filter_lt_length_iff_exists.2 ⟨(c, ns, x), (by obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 e; simp [e]), by simp⟩
    refine ⟨255, by omega, Prog.Calls.bind_le (a := 255) (b := 0) (Prog.Calls.mono (Prog.Calls.map (MoulinUnaided.WireKeys.calls_mapM (k := 1)
      (fun j => Prog.Calls.map ?_) _)) ?_) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl,
      (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun _ _ _ => show 255 + 255 * List.length _ ≤ _ by dsimp only; omega⟩
    · split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · rw [length_sort, card_erase_of_mem q.1]
      have := (card_le_card (subset_union_left (s₁ := t.old) (s₂ := t.new))).trans q.2.2
      omega
  | _ => exact same
theorem fewPads : FewPads := fun G α F Γ Φ A b x h => by
  have run (p : Prog (Move F Γ) Move.Reply α) : ∀ n (k : Book Γ), p.Calls isBegin n →
      (p.serve (padding Φ) k).Calls Sum.isRight (255 * (n + k.ready.length)) := by
    induction p with
    | ret => exact fun _ _ _ => trivial
    | draw d f ih => exact fun n k h c => ih c n k (h c)
    | ask y f ih =>
      intro n k h
      obtain ⟨a, le, c, l⟩ := padding_step Φ y k
      have := h.1
      exact (MoulinUnaided.WireKeys.calls_then (b := 255 * (n + k.ready.length) - a) c l fun r hr => (ih r.1 _ r.2 (h.2 r.1)).mono (by omega)).mono (by omega)
  exact (run _ b ⟨[], [], fun _ _ _ => default⟩ (h.of_le fun y => by cases y <;> exact id)).map
end MoulinBlock.EngineWire
