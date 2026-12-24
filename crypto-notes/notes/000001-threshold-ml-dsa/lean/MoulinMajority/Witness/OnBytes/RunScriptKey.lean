import MoulinMajority.Proof.LinkCoreAll
import MoulinMajority.Witness.OnBytes.RunScriptEarly
import MoulinMajority.Witness.OnBytes.RunScriptLate
import MoulinMajority.Witness.Runs.Bridge
import MoulinMajority.Witness.Runs.KeyAlgLined
import MoulinMajority.Witness.Runs.KeyAll
import MoulinMajority.Witness.Runs.OwnAt
import MoulinMajority.Witness.Runs.RestFitsShare
import MoulinMajority.Witness.Runs.Shape
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.ByteMove.Run.Script
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Witness
variable {t : Task Tri}

theorem fol_done {G : Setup} {O Q β : Type} {R : Q → Type} {ok call ans} {fin : List (Broadcast G) → ℕ → β → Prop} {p : PartySteps G O Q R β}
    {past live} (h : Fol ok call ans fin p past live) {γ : List (Got G)} {b} (e : p.after γ = .done b) : ∃ now lv, fin now lv b := by
  induction γ generalizing p past live with
  | nil => rw [PartySteps.after_nil] at e; subst e; cases h; exact ⟨_, _, ‹_›⟩
  | cons g γ ih => cases h with
    | fly _ h => exact ih (h g.1 g.2) e
    | done u => cases e; exact ⟨_, _, u⟩
    | _ => cases e
def wholeB (t : Task Tri) (a b : ℕ → Sit → Message Tri) (n : ℕ) : Sit → Message Tri := if n < passAt t then a n else b (n - passAt t)
theorem whole_early {a b} (n) (u : n < passAt t) : wholeB t a b n = a n := if_pos u
theorem whole_late {a b} (n) : wholeB t a b (passAt t + n) = b n := by rw [wholeB, if_neg (by omega), Nat.add_sub_cancel_left]
theorem entry_out (k : Kind t) {T δ r N κ} {B : ℕ → Sit → Message Tri} (hB : B 1 = earlyB t T δ r 1) (long : 1 < N)
    (done : ∀ j, Witness.after t j (L t T δ r N) = .done (κ j)) (j : Sit) :
    (entryAt t T δ r [] (N - 1) j (κ j)).out = outOf t (plainOf T) (dithOf t δ) B κ j := by
  rw [out_eq k hB (done j)]
  simp only [entryAt, show N - 1 + 1 = N by omega, own_ge_two t T δ r rfl long j k.k]
  simp [passedAfter]
end MoulinMajority.ByteMove.Run.Script
namespace MoulinMajority.ByteMove.Run
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Witness MoulinMajority.ByteMove.Run.Script
theorem keyValues_of (h : ∃ g T δ r N κ wd M key, KeyEarly T δ r N κ ∧ KeyLate g T δ r N κ wd M key) : KeyValues := by
  obtain ⟨g, T, δ, r, N, κ, wd, M, key, he, hl⟩ := h
  have k : Kind (.keygen 0) := .inl rfl
  have s₀ : Sit := ⟨0, by decide⟩
  have aud : (r 2).audited = ∅ := by
    have a := done_at k (he.done s₀); rw [List.length_map, L_length] at a
    obtain ⟨m, f, e, -⟩ := he.calm.fly 3 (lt_of_lt_of_le (by decide) a) s₀ (k.old ▸ mem_univ _)
    obtain ⟨σ, st, -⟩ := (member_fly k.k).1 ⟨f, e⟩
    have sq : (Task.keygen 0 : Task Tri).plan.Squared (.keygen 0) (V (.keygen 0) T δ r 2).broadcast := by
      by_contra c
      have : _ = _ := st
      simp only [L_succ, show L (.keygen 0) T δ r 0 = [] from rfl, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Plan.stage,
        k.new, if_true, Plan.engineStage, if_neg c] at this
      cases this
    exact card_eq_zero.1 sq.2.1
  set q₀ := keyQ (.keygen 0) (D (.keygen 0) T δ r N)
  set own := keepK T δ r N κ wd
  let B := wholeB (.keygen 0) (earlyB (.keygen 0) T δ r) (lateB g (.keygen 0) own q₀)
  have b1 : B 1 = earlyB (.keygen 0) T δ r 1 := whole_early 1 (by decide)
  have d0 : dithOf (.keygen 0 : Task Tri) δ = 0 := by funext j; simp [dithOf, Task.attempts]
  obtain ⟨-, early⟩ := early_of k (B := B) he.dith he.calm he.done ⟨aud, .inl rfl⟩ whole_early
  have eo : (fun j => outOf (.keygen 0) (plainOf T) 0 B κ j + Pi.single .wideMask (wd j)) = own := funext fun j => by
    rw [← d0, ← entry_out k b1 he.long he.done j]; rfl
  have part (j) (x : Output) (a : x ≠ .pad) (b : x ≠ .wideMask) : own j x = (κ j).out j (own' (.keygen 0) T δ j) x := by
    rw [← eo, ← d0]; simp only [out_eq k b1 (he.done j), Pi.add_apply, Pi.single_eq_of_ne a, Pi.single_eq_of_ne b, add_zero]
  have w (j) : Wk (Tight (.keygen 0) j (own j)) 4 (fun _ _ => True) (q₀ j) 0 := wk_keying (by
    obtain ⟨_, _, -, u, -⟩ := fol_done (member_shape k.ok (by rw [k.old]; exact mem_union_left _ (mem_univ j))) (he.done j)
    rw [part j .seedCoin nofun nofun]; exact van_of_cut (u _).1) _
  have st (j) : 4 ≤ M ∧ ∃ sh m f, stores (lateAt g (.keygen 0) univ own q₀ 4 j).1 = [(key, sh)] ∧ lq g (.keygen 0) univ own q₀ 4 j = .send m f ∧
      sh = shareOf (firstLate g (.keygen 0) univ own (D (.keygen 0) T δ r N)) := by
    obtain ⟨n, le, sh, mem⟩ := hl.store j
    have mem' : (key, sh) ∈ stores (lateAt g (.keygen 0) univ own q₀ n j).1 := List.mem_filterMap.2 ⟨_, mem, rfl⟩
    rcases (walk_at hl.calm (w j) n le).2 with e | ⟨rfl, x, m, f, e, e'⟩ <;> rw [e] at mem'
    · cases mem'
    · exact ⟨le, sh, m, f, by rw [e, List.mem_singleton.1 mem'], e', store_share _ _ _ _ _ mem⟩
  have same (j) : κ j = κ s₀ := by
    have hs : shape (Witness.after (.keygen 0) j (L (.keygen 0) T δ r N)) = shape (Witness.after (.keygen 0) s₀ (L (.keygen 0) T δ r N)) := by
      simp only [Witness.after, shape_after, same_member (.keygen 0) j s₀]
    rw [he.done, he.done] at hs; simpa [shape] using hs
  have curve' (x : Output) (a : x ≠ .pad) (b : x ≠ .wideMask) : ∃ C : ℕ → Vals, ∀ j, own j x = curve 1 C (Tri.point j) := by
    obtain ⟨C, hC⟩ := out_curve (.keygen 0) (own' (.keygen 0) T δ) (trio_ok 1) k.ok rfl (agree_ownOf _ T _)
      (fun b j m => by cases b; exacts [k.dealers j, by simpa [Task.holders, k.new] using m]) (engine_kept _ s₀ rfl _ _ (he.done s₀)) x
    exact ⟨C, fun j => by rw [part j x a b, same, hC j (k.old ▸ mem_univ j), k.f]⟩
  obtain ⟨K, hK⟩ := curve' .key nofun nofun; obtain ⟨Mb, hM⟩ := curve' .tieMask nofun nofun
  refine ⟨g, plainOf T, B, ((D (.keygen 0) T δ r N).reply 1).sid, wd, key, fun j => shareOf (firstLate g (.keygen 0) univ own (D (.keygen 0) T δ r N)) (own j), ⟨κ, fun n j => (lateAt g (.keygen 0) univ own q₀ n j).1,
    lq g (.keygen 0) univ own q₀, d0 ▸ early, hl.wide, hl.home, ?_, fun j => ⟨fun n u => ?_, ?_⟩⟩, share_line own _ hK hM⟩
  · rw [eo]; exact late_of k hl.calm (st s₀).1 w whole_late
  · exact (walk_at hl.calm (w j) n (by have := (st j).1; omega)).2.resolve_right fun c => by omega
  · obtain ⟨-, sh, m, f, a, b, c⟩ := st j
    rw [eo]
    refine ⟨⟨sh, a, by rw [c]⟩, m, f, b, ?_⟩
    rw [show B 27 = _ from whole_late (t := .keygen 0) 4]; simp only [lateB, b]
end MoulinMajority.ByteMove.Run
