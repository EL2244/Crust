import Refine.Serac.Statement.Party
import Refine.NunatakCores.Proof.Party.Start
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
variable {φ : Type}
/-- m' holds no item, kit, pool or attempt that m does not hold, and no more entries. -/
structure Sub (m m' : Memory φ) : Prop where
  items : ∀ h' ∈ m'.items, ∃ h ∈ m.items, h'.item = h.item
  kits : m'.kits ⊆ m.kits
  pools : m'.pools ⊆ m.pools
  attempts : m'.attempts ⊆ m.attempts
  count : m'.count ≤ m.count
theorem Sub.refl (m : Memory φ) : Sub m m := ⟨fun h e => ⟨h, e, rfl⟩, fun _ e => e, fun _ e => e, fun _ e => e, le_rfl⟩
theorem Sub.trans {a b c : Memory φ} (x : Sub a b) (y : Sub b c) : Sub a c :=
  ⟨fun h e => let ⟨g, e1, e2⟩ := y.items h e; let ⟨k, e3, e4⟩ := x.items g e1; ⟨k, e3, e2.trans e4⟩,
    fun _ e => x.kits (y.kits e), fun _ e => x.pools (y.pools e), fun _ e => x.attempts (y.attempts e), y.count.trans x.count⟩
theorem out_subset {α : Type} (l : List α) (i : ℕ) : out l i ⊆ l := by
  unfold out
  cases h : l.getLast? with
  | none => exact List.dropLast_subset _
  | some x => exact fun y e => (List.mem_or_eq_of_mem_set (List.dropLast_subset _ e)).elim id fun e => e ▸ List.mem_of_getLast? h
theorem out_le {α : Type} (l : List α) (i : ℕ) : (out l i).length ≤ l.length := by rw [NunatakCores.Pool.out_length]; omega
theorem sweep_keeps {μ : Type} {hit : μ → ℕ → Prop} {act : μ → ℕ → μ} (I : μ → Prop) (h : ∀ m i, I m → I (act m i)) :
    ∀ n i m, I m → I (sweep hit act n i m)
  | 0, _, _, e => e
  | n + 1, i, m, e => by
    unfold sweep
    split
    exacts [sweep_keeps I h n _ _ (h m i e), sweep_keeps I h n _ _ e]
theorem without_sub {α : Type} (hit : α → Prop) (l : List α) : without hit l ⊆ l ∧ (without hit l).length ≤ l.length :=
  sweep_keeps (fun x => x ⊆ l ∧ x.length ≤ l.length) (fun x i e => ⟨fun _ c => e.1 (out_subset x i c), (out_le x i).trans e.2⟩) _ _ _ ⟨fun _ e => e, le_rfl⟩
theorem freed_item (s : Stand) (h : Kept) : (h.freed s).item = h.item := by unfold Kept.freed; split <;> rfl

variable (m : Memory φ)
theorem close_sub (i : ℕ) : Sub m (m.close i) := by
  unfold Memory.close
  cases m.attempts[i]? with
  | none => exact .refl m
  | some a =>
    refine ⟨fun h e => ?_, fun _ e => e, fun _ e => e, out_subset _ _, ?_⟩
    · obtain ⟨g, c, rfl⟩ := List.mem_map.1 e
      exact ⟨g, c, freed_item ..⟩
    · have := out_le m.attempts i
      simp only [Memory.count, Option.elim, List.length_map]; omega
theorem closeHolder_sub (s : Stand) : Sub m (m.closeHolder s) := by
  cases s with
  | bound x =>
    unfold Memory.closeHolder
    dsimp only
    cases m.attempt x.1 x.2
    exacts [.refl m, close_sub m _]
  | _ => exact .refl m
theorem erase_sub (i : ℕ) : Sub m (m.erase i) :=
  ⟨fun h e => ⟨h, out_subset _ _ e, rfl⟩, fun _ e => e, fun _ e => e, fun _ e => e, by
    have := out_le m.items i
    simp only [Memory.count, Memory.erase]; omega⟩
theorem drop_sub (i : ℕ) : Sub m (m.drop i) := by
  unfold Memory.drop
  cases m.items[i]?
  exacts [.refl m, (erase_sub m i).trans (closeHolder_sub _ _)]
theorem put_sub (i : ℕ) (s : Stand) : Sub m (m.put i s) := by
  refine ⟨fun h e => ?_, fun _ e => e, fun _ e => e, fun _ e => e, by simp [Memory.count, Memory.put]⟩
  obtain ⟨j, c⟩ := List.getElem?_of_mem e
  simp only [Memory.put, List.getElem?_modify, Option.map_eq_map, Option.map_eq_some_iff] at c
  obtain ⟨g, c, rfl⟩ := c
  exact ⟨g, List.mem_of_getElem? c, by split <;> rfl⟩
theorem closeFlights_sub : Sub m m.closeFlights := sweep_keeps (Sub m) (fun x i e => e.trans (close_sub x i)) _ _ _ (.refl m)
theorem fail_sub : Sub m m.fail :=
  ⟨fun h e => ⟨h, (without_sub _ _).1 e, rfl⟩, fun _ e => e, fun _ e => e, fun _ e => e, by
    have := (without_sub (·.state = .locked) m.items).2
    simp only [Memory.count, Memory.fail]; omega⟩
theorem kit_sub (i : ℕ) : Sub m { m with kits := out m.kits i } :=
  ⟨fun h e => ⟨h, e, rfl⟩, out_subset _ _, fun _ e => e, fun _ e => e, by
    have := out_le m.kits i
    simp only [Memory.count]; omega⟩
theorem dropNamed_sub (x : Ident) : Sub m (m.dropNamed x) := by
  unfold Memory.dropNamed
  have same {m : Memory φ} (i) : (m.close i).kits = m.kits ∧ (m.close i).pools = m.pools := by
    unfold Memory.close; cases m.attempts[i]? <;> exact ⟨rfl, rfl⟩
  have s := sweep_keeps (hit := fun m i => ∃ h ∈ m.items[i]?, h.id.1.take 8 = x.1 ∧ h.id.2 = x.2) (act := Memory.drop)
    (fun y => Sub m y ∧ y.kits = m.kits ∧ y.pools = m.pools) (fun y i e => ⟨e.1.trans (drop_sub y i), by
      rw [← e.2.1, ← e.2.2]
      unfold Memory.drop
      cases y.items[i]? with
      | none => exact ⟨rfl, rfl⟩
      | some h =>
        show ((y.erase i).closeHolder h.state).kits = _ ∧ ((y.erase i).closeHolder h.state).pools = _
        cases h.state with
        | bound z =>
          unfold Memory.closeHolder
          dsimp only
          cases (y.erase i).attempt z.1 z.2
          exacts [⟨rfl, rfl⟩, same _]
        | _ => exact ⟨rfl, rfl⟩⟩) m.items.length 0 m ⟨.refl m, rfl, rfl⟩
  refine ⟨s.1.items, (without_sub _ _).1, (without_sub _ _).1, s.1.attempts, ?_⟩
  have a := (without_sub (fun y => y.1.1.take 8 = x.1 ∧ (y.1.2 = x.2 ∨ x.2 = 65535)) m.kits).2
  have b := (without_sub (fun y => y.1.take 8 = x.1 ∧ x.2 = 65535) m.pools).2
  have c := s.1.count
  simp only [Memory.count, s.2.1, s.2.2] at c ⊢
  omega
theorem lock_sub (places : List ℕ) : Sub m (m.lock places) := by
  unfold Memory.lock
  induction places generalizing m with
  | nil => exact .refl m
  | cons i l ih =>
    refine Sub.trans ?_ (ih _)
    dsimp only
    cases m.items[i]?
    exacts [.refl m, (closeHolder_sub m _).trans (put_sub _ _ _)]
theorem empty_sub : Sub m {} := ⟨by simp, by simp, by simp, by simp, by simp [Memory.count]⟩

theorem _root_.Refine.Serac.FitMemory.sub {p j m m'} (h : FitMemory p j m) (s : Sub m m') : FitMemory p j m' :=
  ⟨fun k e => let ⟨g, e1, e2⟩ := s.items k e; e2 ▸ h.items g e1, fun x e => h.kits x (s.kits e), fun x e => h.pools x (s.pools e),
    fun a e => h.attempts a (s.attempts e)⟩
theorem _root_.Refine.Serac.FitParty.sub {P : Party} (h : FitParty P) {pl : pool.Pool} (s : Sub (memory id P.pool) (memory id pl)) :
    FitParty { P with pool := pl } :=
  ⟨h.share, h.keys, h.layer, h.limits, h.named, h.noise, h.salt, h.pool.sub s, h.work, (Nat.add_le_add_right s.count _).trans h.count⟩
theorem _root_.Refine.Serac.FitParty.idle {P : Party} (h : FitParty P) : FitParty { P with work := none } :=
  ⟨h.share, h.keys, h.layer, h.limits, h.named, h.noise, h.salt, h.pool, fun _ e => (by cases e), (Nat.le_add_right _ _).trans h.count⟩
theorem _root_.Refine.Serac.FitParty.row {P : Party} (h : FitParty P) : Row P.share.group.profile := h.share.group.row
theorem _root_.Refine.Serac.FitParty.layer_length {P : Party} (h : FitParty P) : P.layer.val.val.length = N P.share.group.profile := by
  have := congrArg List.length h.layer
  simp only [keyBytes, layerKeys, List.length_map, List.length_range] at this
  rw [this, h.keys.2.1.1.1]
/-- Two facts on one call. -/
theorem spec_both {α : Type} {x : Result α} {A B : α → Prop} (a : x ⦃ A ⦄) (b : x ⦃ B ⦄) : x ⦃ r => A r ∧ B r ⦄ := by
  obtain ⟨r, e, a⟩ := spec_imp_exists a
  rw [e] at b ⊢
  exact (spec_ok _).2 ⟨a, (spec_ok _).1 b⟩

end Refine.Serac.Proof
