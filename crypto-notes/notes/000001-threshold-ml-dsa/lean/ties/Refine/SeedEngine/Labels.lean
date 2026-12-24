import Refine.SeedEngine.Statement.Labels
import Refine.SeedEngine.Proof.Run.Base
/-! # The claims on labels -/
noncomputable section
namespace Refine.SeedEngine.Labels
open Aeneas Aeneas.Std Rust seed_engine Batch Refine.SeedEngine.Batch.Proof
open Common (Bytes)

theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : le n a = le n b) : a = b := by
  have := congrArg number h
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem front {n a b : ℕ} {x y : Bytes} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : le n a ++ x = le n b ++ y) : a = b ∧ x = y :=
  (List.append_inj h (by simp)).imp_left (le_inj ha hb)

theorem back {n a b : ℕ} {x y : Bytes} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : x ++ le n a = y ++ le n b) : x = y ∧ a = b :=
  (List.append_inj' h (by simp)).imp_right (le_inj ha hb)

/-- The number of the label in the list of all. -/
def Call.rank : Call → Fin 18
  | .join .. => 0 | .pad .. => 1 | .verdict .. => 2 | .tag .. => 3
  | .key u => if u.cover then 4 else 5
  | .send .. => 6 | .echo .. => 7
  | .long .Source .. => 8 | .long .Mask .. => 9 | .long .Blind .. => 10 | .long .Release .. => 11 | .long .RunMask .. => 12 | .long .RunBlind .. => 13
  | .cover .bits .. => 14 | .cover .residues .. => 15 | .cover .ring .. => 16 | .cover .short .. => 17

def sample : Fin 18 → Call := ![.join [] 0 0, .pad 0 [], .verdict 0 [], .tag 0 [] 0 0, .key ⟨true, 0⟩, .key ⟨false, 0⟩, .send 0 0, .echo 0 0 [],
  .long .Source [] 0 [], .long .Mask [] 0 [], .long .Blind [] 0 [], .long .Release [] 0 [], .long .RunMask [] 0 [], .long .RunBlind [] 0 [],
  .cover .bits [] 0 0 [], .cover .residues [] 0 0 [], .cover .ring [] 0 0 [], .cover .short [] 0 0 []]

theorem label_rank (c : Call) : c.label = (sample c.rank).label := by
  rcases c with _ | _ | _ | _ | ⟨_ | _, _⟩ | _ | _ | ⟨_ | _ | _ | _ | _ | _⟩ | ⟨_ | _ | _ | _⟩ <;> rfl

theorem ranks_apart : ∀ i j : Fin 18, text (sample i).label = text (sample j).label → i = j := by decide +kernel
theorem ranks_start : ∀ i : Fin 18, (text (sample i).label).take 12 = text "seed-engine/" := by decide +kernel

theorem apart : Apart := by
  refine ⟨fun c c' f f' l e => ?_, fun c => label_rank c ▸ ranks_start _⟩
  have r := ranks_apart _ _ (label_rank c ▸ label_rank c' ▸ l)
  have one {a : ℕ} (h : a < 256) : a < 256 ^ 1 := h
  rcases c with _ | _ | _ | _ | ⟨_ | _, _⟩ | _ | _ | ⟨_ | _ | _ | _ | _ | _⟩ | ⟨_ | _ | _ | _⟩ <;>
    rcases c' with _ | _ | _ | _ | ⟨_ | _, _⟩ | _ | _ | ⟨_ | _ | _ | _ | _ | _⟩ | ⟨_ | _ | _ | _⟩ <;>
    first | (simp [Call.rank] at r; done) | skip
  all_goals simp only [Call.input, Call.Formed] at e f f'
  · obtain ⟨e₁, rfl⟩ := back (one f.2) (one f'.2) e
    obtain ⟨rfl, rfl⟩ := back (one f.1) (one f'.1) e₁; rfl
  · obtain ⟨rfl, rfl⟩ := front f f' e; rfl
  · obtain ⟨rfl, rfl⟩ := front (one f) (one f') e; rfl
  · obtain ⟨e₁, e₂⟩ := List.append_inj' e (by simp)
    obtain ⟨rfl, rfl⟩ := front f.1 f'.1 e₁
    obtain ⟨rfl, e₃⟩ := front (one f.2.1) (one f'.2.1) e₂
    rw [le_inj (one f.2.2) (one f'.2.2) e₃]
  · rw [le_inj f f' e]
  · rw [le_inj f f' e]
  · obtain ⟨rfl, e₁⟩ := front (one f.1) (one f'.1) e
    rw [le_inj (one f.2) (one f'.2) e₁]
  · rw [List.append_assoc, List.append_assoc] at e
    obtain ⟨rfl, e₁⟩ := front (one f.1) (one f'.1) e
    obtain ⟨rfl, rfl⟩ := front (one f.2) (one f'.2) e₁; rfl
  iterate 6
    rw [List.append_assoc, List.append_assoc] at e
    obtain ⟨rfl, e₁⟩ := List.append_inj e (f.1.trans f'.1.symm)
    obtain ⟨rfl, rfl⟩ := front f.2 f'.2 e₁; rfl
  iterate 4
    simp only [List.append_assoc] at e
    obtain ⟨rfl, e₁⟩ := List.append_inj e (f.1.trans f'.1.symm)
    obtain ⟨rfl, e₂⟩ := front f.2.1 f'.2.1 e₁
    obtain ⟨rfl, rfl⟩ := front (one f.2.2) (one f'.2.2) e₂; rfl

theorem made : Made := by
  refine ⟨fun _ _ _ _ _ => rfl, fun x y k m h => ?_, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => ⟨_, rfl⟩, fun _ _ _ _ => rfl,
    fun κ h c r e => ?_, fun _ _ _ _ _ => rfl, fun _ _ _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ _ => rfl⟩⟩
  · unfold Party.round at h
    obtain ⟨-, h⟩ := need_bind.1 h
    split at h
    · simp [halts_pure] at h
    · obtain ⟨parts, h3, h⟩ := draws_bind.1 h
      split at h
      · simp only [halts_pure, Prod.mk.injEq, Except.ok.injEq] at h
        exact ⟨parts, h3, h.1 ▸ List.suffix_append _ _⟩
      · cases h
  · unfold Holder.make at e
    dsimp only at e
    split at e
    · cases e
    · cases e; rfl

def Ask.rank : Ask → Fin 18
  | .whole .name _ => 0 | .whole .salt _ => 1 | .whole .holders _ => 2 | .whole .terms _ => 3 | .whole .sealedName _ => 4
  | .whole .ciphertext _ => 5 | .whole .coins _ => 6 | .whole .pair _ => 7 | .whole .sealedPair _ => 8 | .whole .both _ => 9
  | .whole .seed _ => 10 | .whole .coverSeed _ => 11
  | .chain .. => 12 | .part .. => 13 | .coin .. => 14 | .link .. => 15 | .page .. => 16 | .«seal» .. => 17

def asks : Fin 18 → Ask := ![.whole .name [], .whole .salt [], .whole .holders [], .whole .terms [], .whole .sealedName [], .whole .ciphertext [],
  .whole .coins [], .whole .pair [], .whole .sealedPair [], .whole .both [], .whole .seed [], .whole .coverSeed [], .chain 0 [] [], .part 0 [] 0 [],
  .coin [] 0 [], .link [] 0 0 [] [], .page [] 0, .«seal» 0 0 0 [] []]

theorem ask_rank (c : Ask) : c.label = (asks c.rank).label := by
  rcases c with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ <;> rfl

theorem asks_apart : ∀ i j : Fin 18, text (asks i).label = text (asks j).label → i = j := by decide +kernel

theorem asksApart : AsksApart := by
  intro c c' f f' l e
  have r := asks_apart _ _ (ask_rank c ▸ ask_rank c' ▸ l)
  have one {a : ℕ} (h : a < 256) : a < 256 ^ 1 := h
  rcases c with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ <;>
    rcases c' with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ <;>
    first | (simp [Ask.rank] at r; done) | skip
  all_goals simp only [Ask.input, Ask.Formed, List.append_assoc] at e f f'
  iterate 12 rw [e]
  · obtain ⟨rfl, e₁⟩ := front f.1 f'.1 e
    obtain ⟨rfl, rfl⟩ := List.append_inj e₁ (f.2.trans f'.2.symm); rfl
  · obtain ⟨rfl, e₁⟩ := front f.1 f'.1 e
    obtain ⟨rfl, e₂⟩ := List.append_inj e₁ (f.2.1.trans f'.2.1.symm)
    obtain ⟨rfl, rfl⟩ := front (one f.2.2) (one f'.2.2) e₂; rfl
  · obtain ⟨rfl, e₁⟩ := List.append_inj e (f.1.trans f'.1.symm)
    obtain ⟨rfl, rfl⟩ := front (one f.2) (one f'.2) e₁; rfl
  · obtain ⟨rfl, e₁⟩ := List.append_inj e (f.1.trans f'.1.symm)
    obtain ⟨rfl, e₂⟩ := front (one f.2.1) (one f'.2.1) e₁
    obtain ⟨rfl, e₃⟩ := front f.2.2.1 f'.2.2.1 e₂
    obtain ⟨rfl, rfl⟩ := List.append_inj e₃ (f.2.2.2.trans f'.2.2.2.symm); rfl
  · obtain ⟨rfl, rfl⟩ := back f f' e; rfl
  · obtain ⟨rfl, e₁⟩ := front f.1 f'.1 e
    obtain ⟨rfl, e₂⟩ := front f.2.1 f'.2.1 e₁
    obtain ⟨rfl, e₃⟩ := front (one f.2.2.1) (one f'.2.2.1) e₂
    obtain ⟨rfl, rfl⟩ := List.append_inj e₃ (f.2.2.2.trans f'.2.2.2.symm); rfl

theorem asked : Asked := by
  refine ⟨fun _ _ => rfl, fun x y reply a h ne => ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ both _ _ => by cases both <;> rfl, fun h l => ?_⟩
  · unfold Party.taken at h
    dsimp only at h
    split at h
    · cases h; exact absurd rfl ne
    split at h
    · cases h; exact absurd rfl ne
    obtain ⟨_, -, h⟩ := halts_bind.1 h
    obtain ⟨_, -, h⟩ := halts_bind.1 h
    cases halts_pure.1 h; rfl
  · refine congrArg (digest _) (congrArg (List.flatMap · _) (funext fun u => ?_))
    cases u.cover <;> rfl

end Refine.SeedEngine.Labels
