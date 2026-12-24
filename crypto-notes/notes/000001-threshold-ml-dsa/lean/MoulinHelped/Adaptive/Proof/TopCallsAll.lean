import MoulinHelped.Adaptive.Proof.TopCallsSim
import MoulinHelped.Adaptive.Proof.TopVal
/-! # The calls of the simulator for falls -/
open MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Calls
open Classical Shared.Games Moulin.Proof Common
open Common.Hop (weigh_below)
open Common.Hop.Pass (spends_up)
variable {G : Setup} {α : Type} {e : Call → Bool} {A B : ℕ}

theorem oks_put {w : World G} (h : w.Oks) (k : ℕ) (ω : Draw G) : (w.put k ω).Oks := fun a ha => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  split <;> exact h b hb
/-- The state is quiet, and has the falls, marks and transcripts of rounds of z. -/
def Beside (z z' : Stand G) : Prop := Quiet z' ∧ z'.falls = z.falls ∧ keys z'.s = keys z.s ∧ z'.links.map (·.1) = z.links.map (·.1)
theorem quiet_patch {z₀ : Stand G} (D : Finset (Party G)) (j : Party G) (z : Stand G × Notes G) (no : ℕ) (hz : Beside z₀ z.1) :
    Beside z₀ (Stand.patchAt D j z no).1 := by
  have all (o : Option (Stand G × Notes G)) (h : ∀ u, o = some u → Beside z₀ u.1) : Beside z₀ (o.getD z).1 := by
    cases o; exacts [hz, h _ rfl]
  refine all _ fun u hu => ?_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hu
  obtain ⟨I, -, y, -, ω, -, a, -, κ, -, _, -, rfl⟩ := hu
  simp only [World.rewrite_eq]
  exact ⟨⟨oks_put hz.1.1 _ _, calm_runs hz.1.2 _ rfl (fun b => .inl (by split <;> rfl)) (fun _ h => h) rfl⟩, hz.2⟩
theorem quiet_patches {z₀ : Stand G} (D : Finset (Party G)) (j : Party G) (l : List ℕ) (z : Stand G × Notes G) (hz : Beside z₀ z.1) :
    Beside z₀ (l.foldl (Stand.patchAt D j) z).1 := by
  induction l generalizing z with
  | nil => exact hz
  | cons no l ih => exact ih _ (quiet_patch D j z no hz)

/-- The round on d closes at the fall of j. -/
def Closes (D : Finset (Party G)) (j : Party G) (K : List (Party G × Transcript G)) (d : Transcript G) : Prop :=
  j ∈ d.task.signers ∧ (j, d) ∉ K ∧ ¬ Open (insert j D) K d
theorem owed_fall {D : Finset (Party G)} {j : Party G} (hj : j ∉ D) (K) (l : List (Transcript G)) :
    owed (insert j D) K l + l.countP (fun d => decide (Closes D j K d)) ≤ owed D K l := by
  induction l with
  | nil => exact le_rfl
  | cons d l ih =>
    have a : Open (insert j D) K d → Open D K d := fun ⟨i, hi, u⟩ =>
      ⟨i, Finset.sdiff_subset_sdiff le_rfl (Finset.subset_insert ..) hi, u⟩
    have b : Closes D j K d → Open D K d ∧ ¬ Open (insert j D) K d := fun h => ⟨⟨j, Finset.mem_sdiff.2 ⟨h.1, hj⟩, h.2.1⟩, h.2.2⟩
    unfold owed at *
    simp only [List.countP_cons, decide_eq_true_eq]
    split_ifs <;> first | omega | tauto
theorem count_range (l : List α) (p : α → Prop) :
    (List.range l.length).countP (fun k => decide (∃ d ∈ l[k]?, p d)) = l.countP fun d => decide (p d) := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [List.range_succ_eq_map, List.countP_cons, List.countP_map, ← ih, Function.comp_def]
theorem mark_of_sender {z : Stand G} {d : Transcript G} {i : Party G} (h : (z.sender d i).isSome) : (i, d) ∈ keys z.s := by
  by_contra c
  unfold Stand.sender keys at *
  simp [guard, c] at h

section
variable (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include ha hb
theorem pays_patchRound {z₀ : Stand G} (D : Finset (Party G)) (j : Party G) (z : Stand G) (k : ℕ) (hz : Beside z₀ z) :
    Pays e (Stand.patchRound D j z k) (if ∃ d ∈ (z₀.links.map (·.1))[k]?, Closes D j (keys z₀.s) d then A + 32 * B else 0) (Beside z₀) := by
  rw [← hz.2.2.1, ← hz.2.2.2]
  unfold Stand.patchRound
  cases hk : z.links[k]? with
  | none => exact pays_pure hz
  | some y =>
    obtain ⟨d, π⟩ := y
    rw [Option.elim_some]
    dsimp only
    have fin (π' : Table G) : Beside z₀ { z with links := z.links.set k (d, π') } := ⟨hz.1, hz.2.1, hz.2.2.1, by
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hk
      rw [← hz.2.2.2]
      show (z.links.set k (d, π')).map (·.1) = _
      rw [List.map_set]
      exact (congrArg _ (by rw [List.getElem_map, e])).trans (List.set_getElem_self (by simpa using lt))⟩
    by_cases hj : j ∈ d.task.signers
    swap
    · rw [if_neg hj]; exact pays_pure hz
    rw [if_pos hj]
    cases (d.task.signers \ insert j D).min with
    | top => exact pays_pure hz
    | coe h =>
      refine (?_ : Pays e (Option.elim (some h) _ _) _ _)
      rw [Option.elim_some]
      split
      · exact fun _ => fin _
      · split
        · next c =>
          rw [if_pos ⟨d, by simp [hk], hj, c.1, fun ⟨i, hi, u⟩ => u (mark_of_sender (c.2 i hi))⟩]
          exact Pays.bind (m := 0) ((@pays_close G e A B (Bad.of (insert j D)) ha hb _ _ _).bind (m := 0) (P' := fun _ => True)
            (fun _ _ _ => trivial) le_rfl) (fun y _ _ => fin _) le_rfl
        · exact fun _ => fin _
      · exact fun _ => fin _
theorem pays_rounds {z₀ : Stand G} (D : Finset (Party G)) (j : Party G) (l : List ℕ) (z : Stand G) (hz : Beside z₀ z) :
    Pays e (l.foldlM (Stand.patchRound D j) z)
      ((A + 32 * B) * l.countP fun k => decide (∃ d ∈ (z₀.links.map (·.1))[k]?, Closes D j (keys z₀.s) d)) (Beside z₀) := by
  induction l generalizing z with
  | nil => exact pays_pure hz
  | cons k l ih =>
    rw [List.foldlM_cons]
    refine (pays_patchRound ha hb D j z k hz).bind ih ?_
    rw [List.countP_cons, Nat.mul_add]
    simp only [decide_eq_true_eq]
    split <;> omega
theorem spends_answer (P : Finset (Party G)) (x : Act G) (z : Stand G × Notes G) (hz : Quiet z.1) :
    Law.Spends e (Sim.answer P x z) (A * 1024 + (A + 32 * B) + (A + 32 * B) * Stand.owed (z.1.fallen ∪ P) z.1)
      fun y m => Quiet y.2.1 ∧ (A + 32 * B) * Stand.owed (y.2.1.fallen ∪ P) y.2.1 ≤ m := by
  cases x with
  | move x =>
    obtain ⟨β, p, f, e₁, same⟩ := move_falls (Sim.hooksAt (z.1.fallen ∪ P)) (Sim.modeAt z.1.fallen (z.1.fallen ∪ P))
      (Sim.roundsAt z.1.fallen (z.1.fallen ∪ P)) x z.1
    have h := holds_move (counts_hooks ha hb (z.1.fallen ∪ P)) (counts_mode ha hb z.1.fallen (z.1.fallen ∪ P))
      (counts_rounds ha hb z.1.fallen (z.1.fallen ∪ P)) (by omega)      (Nat.le_add_left ..) x z.1 hz z.2
    refine Law.spends_map.2 ?_
    rw [e₁] at h ⊢
    refine Law.spends_bind.2 ((Law.spends_bind.1 h).imp fun y m u => ?_)
    have : (f y.1).2.fallen = z.1.fallen := congrArg List.toFinset (same _)
    exact ⟨u.1, by show _ * Stand.owed ((f y.1).2.fallen ∪ P) _ ≤ _; rw [this]; exact u.2⟩
  | fall j =>
    have out {z' : Stand G} (h : Beside z.1 z') : Quiet (z'.without j) ∧
        Stand.owed ((z'.without j).fallen ∪ P) (z'.without j) = owed (insert j (z.1.fallen ∪ P)) (keys z.1.s) (z.1.links.map (·.1)) := by
      refine ⟨quiet_without h.1 j, ?_⟩
      have : (z'.without j).fallen = insert j z.1.fallen := by
        show (z'.falls ++ [j]).toFinset = _
        rw [h.2.1]; ext i; simp [Stand.fallen]
      rw [this, Finset.insert_union, ← h.2.2.1, ← h.2.2.2]; rfl
    have here : Beside z.1 z.1 := ⟨hz, rfl, rfl, rfl⟩
    simp only [Sim.answer]
    split
    · next may =>
      refine Law.spends_map.2 ?_
      split
      · next told =>
        refine ⟨(out here).1, ?_⟩
        rw [(out here).2, Finset.insert_eq_of_mem (Finset.mem_union_right _ told)]
        exact Nat.le_add_left ..
      · next told =>
        have new : j ∉ z.1.fallen ∪ P := fun h => (Finset.mem_union.1 h).elim may.1 told
        have first := quiet_patches (z.1.fallen ∪ P) j (List.range z.1.w.committed.length) z here
        have len := congrArg List.length first.2.2.2
        have drop := Nat.mul_le_mul_left (A + 32 * B) (owed_fall new (keys z.1.s) (z.1.links.map (·.1)))
        have h := pays_rounds ha hb (z.1.fallen ∪ P) j (List.range (z.1.links.map (·.1)).length) _ first
        rw [count_range] at h
        rw [List.length_map] at len
        rw [len]
        rw [Nat.mul_add] at drop
        refine h.holds (P' := fun y m => Quiet (y.without j) ∧ (A + 32 * B) * Stand.owed ((y.without j).fallen ∪ P) (y.without j) ≤ m)
          ?_ (fun y m hy hm => ⟨(out hy).1, ?_⟩) _
        · unfold Stand.owed; omega
        · rw [(out hy).2]; unfold Stand.owed at hm; omega
    · exact ⟨hz, Nat.le_add_left ..⟩
end
theorem reserve_falls (P : Finset (Party G)) {c : Call ⊕ Empty → Bool} {w₀ w : ℕ} (ha : ∀ z, (c (.inl (.ora z))).toNat ≤ A)
    (hb : ∀ x, x.isOra = false → (c (.inl x)).toNat ≤ B) (h₀ : A ≤ w₀) (hw : A * 1024 + (A + 32 * B) ≤ w) :
    Reserve (simulatorAt G P) Act.isOra c (fun z => Quiet z.1) (fun z => (A + 32 * B) * Stand.owed (z.1.fallen ∪ P) z.1) w₀ w :=
  let _ : Bad := ⟨fun _ => False⟩
  { first := fun _ => ⟨quiet_init, Nat.zero_le _⟩
    host := fun x z _ hz => spends_lowered (spends_up (spends_answer (e := fun y => c (.inl y)) ha hb P x z hz) (Nat.add_le_add_right hw _)
      fun _ _ _ h u => ⟨h.1, by have := h.2; omega⟩)
    last := fun o z _ => Law.calls_iff.2 (spends_lowered (Law.calls_iff.1
      (Law.calls_mono (@calls_last (Bad.of z.1.fallen) G (fun y => c (.inl y)) A ha o z.1.s) h₀))) }
def ansFalls (_ : Unit) : (x : Act G) → Prog (Call ⊕ Empty) (Two Call.Reply Nothing) x.Reply
  | .move x => ansSim () x
  | .fall _ => pure none
theorem reads_falls (P : Finset (Party G)) : (simulatorAt G P).Reads Act.isOra Call.isOra (fun _ => ()) ansFalls id := by
  refine ⟨fun s x h => ?_, fun t x k h => ?_⟩
  · rcases x with (_ | _ | _ | _ | (z | _ | _ | _ | _ | _ | _)) | _ <;> first | rfl | cases h
  · rcases x with (_ | _ | _ | _ | (z | _ | _ | _ | _ | _ | _)) | _ <;> first | exact weigh_below rfl le_rfl | cases h
end Calls
open Calls in
theorem profilesFalls : ProfilesFalls := fun _ => ⟨⟨ansFalls, reads_falls ∅⟩, _, _, _,
  reserve_falls ∅ (A := 1) (B := 0) (fun _ => le_rfl) (fun x h => by show (Call.isOra x).toNat ≤ 0; rw [h]; rfl) le_rfl (by norm_num),
  reserve_falls ∅ (A := 0) (B := 1) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) le_rfl (by norm_num)⟩
end MoulinHelped.Adaptive
