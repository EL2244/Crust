import MoulinMajority.Witness.OnBytes.RunScriptKey
import MoulinMajority.Witness.ResharingOnBytes.ScriptEarly
import MoulinMajority.Witness.ResharingOnBytes.ScriptLate
import MoulinMajority.Witness.Runs.RestKey
noncomputable section
namespace MoulinMajority.ByteMove.Hand.Script
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Witness
open MoulinMajority.ByteMove.Run.Script (fol_done)
variable {t : Task Tri}

def wholeB (t : Task Tri) (a b : ℕ → Sit → Message Tri) (n : ℕ) : Sit → Message Tri := if n < passAt t then a n else b (n - passAt t)
theorem whole_early {a b} (n) (u : n < passAt t) : wholeB t a b n = a n := if_pos u
theorem whole_late {a b} (n) : wholeB t a b (passAt t + n) = b n := by rw [wholeB, if_neg (by omega), Nat.add_sub_cancel_left]
theorem entry_out (k : Kind t) {T δ r N κ} {B : ℕ → Sit → Message Tri} (hB : B 1 = earlyB t T δ r 1) (long : 1 < N) {j : Sit} (hj : j ∈ Tri.members 0)
    (done : Witness.after t j (L t T δ r N) = .done (κ j)) :
    (entryAt t T δ r [] (N - 1) j (κ j)).out = outOf t (plainOf T) (dithOf t δ) B κ j := by
  rw [out_eq k hB hj done]
  simp only [entryAt, show N - 1 + 1 = N by omega, own_ge_two t T δ r rfl long j k.k]
  simp [passedAfter]
theorem late_congr {g B q₀ N A q} {own own' : Sit → OutputShares} (e : ∀ j ∈ act t, own j = own' j) (h : Late' t g B own q₀ N A q) :
    Late' t g B own' q₀ N A q := fun j hj => by
  obtain ⟨a, b⟩ := h j hj
  exact ⟨a, fun n u => let ⟨m, k, x, y, z⟩ := b n u; ⟨m, k, x, by rw [← e j hj]; exact y, z⟩⟩
end MoulinMajority.ByteMove.Hand.Script
namespace MoulinMajority.ByteMove.Hand
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Witness MoulinMajority.ByteMove.Hand.Script
open MoulinMajority.ByteMove.Run.Script (fol_done)
theorem keyValues : KeyValues := by
  obtain ⟨T, δ, N, κ₀, key, he, hl⟩ := key_on (trio_ok 2) rfl (.keygen 0) rfl make_ok_trio2
    (by show #((trio 2).members 0) ≤ _; rw [trio2_card]; rfl) keyReplies2 keyReplies2_nonce rfl Chain.table fun _ _ _ _ => rfl
  set g := Chain.table
  set r := keyReplies2
  set κ : Sit → PrepResult Tri := fun _ => κ₀
  set wd : Sit → Vals := fun _ => 0
  have k : Script.Kind (.keygen 0) := rfl
  have h₀ : (⟨0, by decide⟩ : Sit) ∈ Tri.members 0 := (on0 _).2 (by decide)
  have aud : (r 2).audited = ∅ := by
    have a := done_at k (he.done _ h₀); rw [List.length_map, L_length] at a
    obtain ⟨m, f, e, -⟩ := he.calm.fly 3 (lt_of_lt_of_le (by decide) a) ⟨0, by decide⟩ (k.old ▸ h₀)
    obtain ⟨σ, st, -⟩ := (member_fly k.k).1 ⟨f, e⟩
    have sq : (Task.keygen 0 : Task Tri).plan.Squared (.keygen 0) (V (.keygen 0) T δ r 2).broadcast := by
      by_contra c
      have : _ = _ := st
      simp only [L_succ, show L (.keygen 0) T δ r 0 = [] from rfl, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Plan.stage,
        k.new, if_true, Plan.engineStage, if_neg c] at this
      cases this
    exact card_eq_zero.1 sq.2.1
  set q₀ := keyQ (.keygen 0) (D (.keygen 0) T δ r N)
  set own := keepOn 0 T δ r N κ wd
  let B := wholeB (.keygen 0) (earlyB (.keygen 0) T δ r) (lateB g (.keygen 0) own q₀)
  have b1 : B 1 = earlyB (.keygen 0) T δ r 1 := whole_early 1 (by decide)
  have d0 : dithOf (.keygen 0 : Task Tri) δ = 0 := by funext j; simp [dithOf, Task.attempts]
  obtain ⟨-, early⟩ := early_of k (B := B) he.dith he.calm he.done ⟨aud, .inl rfl⟩ whole_early
  have eo (j) (hj : j ∈ Tri.members 0) : outOf (.keygen 0) (plainOf T) 0 B κ j + Pi.single .wideMask (wd j) = own j := by
    rw [← d0, ← entry_out k b1 he.long hj (he.done j hj)]; rfl
  have part (j) (hj : j ∈ Tri.members 0) (x : Output) (a : x ≠ .pad) (b : x ≠ .wideMask) : own j x = (κ j).out j (own' (.keygen 0) T δ j) x := by
    rw [← eo j hj, ← d0]; simp only [out_eq k b1 hj (he.done j hj), Pi.add_apply, Pi.single_eq_of_ne a, Pi.single_eq_of_ne b, add_zero]
  have w (j) (hj : j ∈ S0) : Wk (Tight (.keygen 0) j (own j)) 4 (fun _ _ => True) (q₀ j) 0 := wk_keying hj (by
    obtain ⟨_, _, -, u, -⟩ := fol_done (member_shape k.ok (by rw [k.old]; exact mem_union_left _ hj)) (he.done j hj)
    rw [part j hj .seedCoin nofun nofun]; exact van_of_cut (u _).1) _
  have st (j) (hj : j ∈ S0) : ∃ sh m f, stores (lateAt g (.keygen 0) S0 own q₀ 4 j).1 = [(key, sh)] ∧ lq g (.keygen 0) S0 own q₀ 4 j = .send m f ∧
      sh = shareOf (firstLate g (.keygen 0) S0 own (D (.keygen 0) T δ r N)) := by
    obtain ⟨n, le, sh, mem⟩ := hl.store j hj
    have mem' : (key, sh) ∈ stores (lateAt g (.keygen 0) S0 own q₀ n j).1 := List.mem_filterMap.2 ⟨_, mem, rfl⟩
    rcases (walk_at hl.calm hj (w j hj) n le).2 with e | ⟨rfl, x, m, f, e, e'⟩ <;> rw [e] at mem'
    · cases mem'
    · exact ⟨sh, m, f, by rw [e, List.mem_singleton.1 mem'], e', store_share _ _ _ _ _ mem⟩
  refine ⟨g, plainOf T, B, ((D (.keygen 0) T δ r N).reply 1).sid, wd, key, fun j => shareOf (firstLate g (.keygen 0) S0 own (D (.keygen 0) T δ r N)) (own j),
    ⟨κ, fun n j => (lateAt g (.keygen 0) S0 own q₀ n j).1, lq g (.keygen 0) S0 own q₀, d0 ▸ early, hl.wide, hl.home, ?_, fun j hj => ⟨fun n u => ?_, ?_⟩⟩⟩
  · exact late_congr (fun j hj => (eo j (k.act ▸ hj)).symm) (late_of k hl.calm (by omega) w whole_late)
  · rw [k.act] at hj; exact (walk_at hl.calm hj (w j hj) n (by omega)).2.resolve_right fun c => by omega
  · rw [k.act] at hj
    obtain ⟨sh, m, f, a, -, c⟩ := st j hj
    exact ⟨sh, a, by simp only [c]; rw [eo j hj]⟩
end MoulinMajority.ByteMove.Hand
