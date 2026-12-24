import MoulinHelped.Witness.Bytes.CtlGateMsg
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.Run.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.Approvals (Path Does hashOf keyOf)
open MoulinHelped.Linking.Keep (openRest short_parts)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low σ o h} {w : Wires Tri} {s : σ}

theorem gb_starts (hb : GbBriefs L) {j : Sit} {b : Message Tri} {z : GameState Tri} {name : Bytes} {key : KeyInfo} {keys : Sit → ℕ}
    (r : w.committees = [(0, rosterOf w.pk, hashOf h "cohort" [rosterOf w.pk])]) (n : name.length = 64) (hm : key.committee = 0)
    (f : w.stored.find? (·.1 = j) = some (j, name, key, keys)) (a : ∀ x ∈ w.stored, x.2.1 = name ∧ x.2.2.1 = key)
    (d : Does o (.start j (.batch univ key 4)) (L.core s) (.sent b) z) :
    let parts := batchTask (hashOf h "cohort" [rosterOf w.pk]) name (Approvals.keyOf o h key.rho key.t)
    Can L (startRun kit j (encode parts)) w s fun y w' s' => Begun L w s j parts (.batch univ key 4) b z y w' s' ∧
      ∃ l, w'.links = w.links ++ [l] ∧ y.take 64 = l.nonce ∧
        y.length = 64 + (if j ∈ (Task.batch univ key 4 : Task Tri).rounders then 192 * l.seeds.length else 0) := by
  intro parts
  have hl (x p) : (hashOf h x p).length = 64 := List.length_ofFn
  have dec (p : List Bytes) (n : p.length ≤ 9) (v : ∀ x ∈ p, x.length ≤ 512) : decodeParts (encode p) = some p :=
    decode_encode _ ((short_parts n v).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  have ver : version.length = 10 := by decide
  have all : ((Tri.members 0).filter fun i => (counted [1, 2, 3]).tail.contains (.ofNat 256 (Tri.point i))) = univ := by
    rw [on_zero]; exact Finset.filter_true_of_mem fun i _ => by rcases sit i with rfl | rfl | rfl <;> rfl
  have nums : counted [1, 2, 3] = counted (((univ : Finset Sit).sort (· ≤ ·)).map Tri.point) := by rw [sorted]; rfl
  have de : decodeParts (encode parts) = some parts :=
    dec _ (by simp [parts, batchTask]) (by simp [parts, batchTask, hl, ver, counted, le, n, Approvals.keyOf])
  unfold startRun
  refine can_get ?_
  split
  swap
  · rename_i no; exact (no _ _ _ _ _ _ _ de).elim
  rename_i ve kind K ro se na more e
  have v := Option.some.inj (de.symm.trans e)
  simp only [parts, batchTask, List.cons.injEq, and_true] at v
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := v
  dsimp only
  split
  swap
  · rename_i no; exact (no 0 (by simp [r])).elim
  rename_i ρ hρ
  obtain rfl : ρ = 0 := by simpa [r] using hρ.symm
  rw [all]
  have f' : w.stored.find? (fun y => y.2.1 = name ∧ y.2.2.1.committee = 0 ∧ (j ∈ (univ : Finset Sit) → y.1 = j)) = some (j, name, key, keys) := by
    rw [← f]; exact List.find?_congr fun x m => by simp [a x m, hm]
  rw [f']
  have kl : (counted [1, 2, 3]).tail.map (·.val) = [1, 2, 3] := by decide
  have ks : ([1, 2, 3] : List ℕ).toFinset.sort (· ≤ ·) = [1, 2, 3] := (List.toFinset_sort (· ≤ ·) (by decide)).2 (by decide)
  have kp : ((counted [1, 2, 3]).tail.map (·.val)).toFinset = ({1, 2, 3} : Finset ℕ) := by decide
  refine can_calm0 (calm_keyHash _) fun y s₁ c₁ k₁ e => can_need ⟨nums, by rw [kl, ks], e.symm⟩ (can_need rfl ?_)
  rw [kp]
  refine (gb_rest hb (s := s₁) (shape (.inr ⟨key, hm, rfl⟩)) ?_ (by simp [Task.attempts]) _ rfl (fun i => Finset.mem_sort _)
    (by simp [Task.partyList, Task.parties]) (c₁ ▸ d)).mono ?_
  · simp [at', Task.rounds, Field.targets, Task.attempts]
  · rintro _ _ s' ⟨⟨l, v₁, v₂, v₃, v⟩, bytes⟩
    exact ⟨⟨l, v₁, v₂, by simpa using k₁.trans v₃, c₁ ▸ v⟩, bytes⟩

end MoulinHelped.ByteMove.Run.Walk
