import Refine.RimeWider.Witness.Desk
import Refine.RimeWider.Proof.Named.Tools
import Refine.RimeWider.Proof.Ends.Sources
/-! # In the specification, a session with heads runs to a signature -/
noncomputable section
namespace Refine.RimeWider.Witness
open Classical
open Common hiding part
open Rust (le)
open Fips204 (part)
open Heads (head_len)
theorem takes {τ : Type} {p : Prop} {h x : Bytes} {f : Bytes → Except Why τ} {z} (hp : p) (e : f x = .ok z) :
    taken p h (h ++ x) f = .ok (.done z) := by
  rw [taken, if_pos ⟨hp, List.prefix_append ..⟩, List.drop_left, e]; rfl
theorem commit_taken (φ) (a : Signer) (nm fresh z) (l : nm.length = 16) (e : a.commit φ fresh = .ok z) :
    a.onCommit φ (Front.ask φ a.g nm) fresh = .ok ((z.1, nm), head 1 a.i nm ++ z.2) := by
  have g : ((a.g.gid φ).take 16).length = 16 := by rw [List.length_take, Group.gid, H_length]; rfl
  have t : (Front.ask φ a.g nm).take 16 = (a.g.gid φ).take 16 := List.take_left' g
  have d : (Front.ask φ a.g nm).drop 16 = nm := List.drop_left' g
  have n : (Front.ask φ a.g nm).length = 32 := by rw [Front.ask, List.length_append, g, l]
  unfold Signer.onCommit
  rw [need, if_pos n, need, if_pos t, e, d]; rfl
theorem reveal_taken (φ) (a : Signer) (c nm x ctx msg z) (l : nm.length = 16) (e : a.reveal φ c x ctx msg = .ok z) :
    a.onReveal φ (a.reveal φ c · ctx msg) (c, nm) (head 2 0 nm ++ x) = .ok (.done (z.1, head 2 a.i z.1.ssid ++ z.2)) := by
  have e' := e
  obtain ⟨_, k1, e'⟩ := Ends.bind_ok e'
  obtain ⟨_, -, e'⟩ := Ends.bind_ok e'
  obtain ⟨_, k3, e'⟩ := Ends.bind_ok e'
  obtain ⟨_, k4, e'⟩ := Ends.bind_ok e'
  obtain ⟨_, k5, -⟩ := Ends.bind_ok e'
  replace k1 := Ends.need_ok k1
  replace k3 := Ends.need_ok k3
  replace k4 := Ends.need_ok k4
  replace k5 := Ends.need_ok k5
  have l19 : (head 2 0 nm).length = 19 := by rw [head_len, l]
  have m := idx_lt k3.2
  rw [k3.1.1] at m
  have n : num (head 2 0 nm ++ x) 19 8 = num x 0 8 := by
    unfold num Fips204.part; rw [List.drop_left' l19, List.drop_zero]
  refine takes ⟨k1, ?_⟩ (by dsimp only; rw [e]; rfl)
  unfold Signer.Lists
  rw [n]
  refine ⟨by rw [List.length_append, l19]; omega, k3.2, m, ?_⟩
  rw [← k5, Group.digestOf]
  generalize (members (setOf (num x 0 8))).idxOf a.i = k at m
  unfold Fips204.part
  rw [show 27 + 64 * k = (head 2 0 nm).length + (8 + 64 * k) by omega, ← List.drop_drop, List.drop_left, List.drop_take,
    List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
theorem flag_taken (φ) (a : Signer) (r x z) (e : a.flag φ r x = .ok z) :
    a.onFlag φ (a.flag φ r) r (head 3 0 r.ssid ++ x) = .ok (.done ((z.1, r.ssid), head 3 a.i r.ssid ++ z.2)) := by
  obtain ⟨_, k1, -⟩ := Ends.bind_ok e
  exact takes (Ends.need_ok k1) (by rw [e]; rfl)
theorem respond_taken (φ) (a : Signer) (f s x z) (e : a.respond φ f x = .ok z) :
    a.onRespond φ (fun _ => True) (f, s) (head 4 0 s ++ x) = .ok (.done (head 4 a.i s ++ z)) := by
  obtain ⟨_, k1, -⟩ := Ends.bind_ok e
  exact takes (Ends.need_ok k1) (by dsimp only; rw [need, if_pos trivial, e]; rfl)
theorem bodies_taken (st : ℕ) (S : Parties) {T : ℕ} (hT : S.card = T) {x b : Bytes} (hb : b ≠ []) :
    bodiesOf st S x ((members S).map fun j => head st j x ++ b) = .ok (List.replicate T b) := by
  subst hT
  have v : ∀ j ∈ members S, valueOf S ((members S).map fun j => head st j x ++ b) j = head st j x ++ b := fun j hj => by
    have := List.idxOf_lt_length_of_mem hj
    rw [valueOf, getElem!_pos _ _ (by simpa using this), List.getElem_map, List.getElem_idxOf]
  refine need_then (fun j hj => by rw [v j hj]; exact List.prefix_append ..) (ok_then (Witness.blame_ok fun j hj => ?_) ?_)
  · rw [v j hj, List.length_append, head_len]
    have := List.length_pos_of_ne_nil hb; omega
  · show Except.ok _ = _
    rw [List.map_map, ← members_length S]
    congr 1
    exact List.eq_replicate_iff.2 ⟨by simp, fun y hy => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact List.drop_left' (head_len ..)⟩
variable {ρ : Row} (h : Calm ρ) {S : Parties} (hS : ρ.Quorum S)
include h hS
/-- With heads, at the toy functions: each member of S takes the four requests, and the coordinator makes them and a signature. -/
theorem headed (nm fresh : Bytes) (l : nm.length = 16) : ∃ (r : ℕ → ℕ → Bytes) (q₁ q₂ q₃ σ : Bytes) (n₁ n₂ n₃ n₄ n₅ : Front),
    (∀ k < 4, ∀ j, (r k j).length ≤ 2 ^ 32 - 1) ∧ (n₁.d.ρ = ρ ∧ n₂.d.ρ = ρ ∧ n₃.d.ρ = ρ ∧ n₄.d.ρ = ρ) ∧
    Front.committed (toy ρ) (group₀ ρ) S nm ((members S).map (r 0)) = .ok n₁ ∧ n₁.reveal (toy ρ) (group₀ ρ) [] [] = .ok (q₁, n₂) ∧
    n₂.revealed (toy ρ) (group₀ ρ) ((members S).map (r 1)) = .ok (q₂, n₃) ∧
    n₃.flagged (toy ρ) (group₀ ρ) ((members S).map (r 2)) = .ok (some q₃, n₄) ∧
    n₄.responded (toy ρ) (group₀ ρ) ((members S).map (r 3)) = .ok (some σ, n₅) ∧
    ∀ i ∈ S, let a := signer₀ ρ i; ∃ (c : Committed × Bytes) (s : Revealed) (f : Flagged × Bytes), (c.1.owner.ρ = ρ ∧ s.c.owner.ρ = ρ ∧ f.1.owner.ρ = ρ) ∧
      a.onCommit (toy ρ) (Front.ask (toy ρ) a.g nm) fresh = .ok (c, r 0 i) ∧
      a.onReveal (toy ρ) (a.reveal (toy ρ) c.1 · [] []) c q₁ = .ok (.done (s, r 1 i)) ∧
      a.onFlag (toy ρ) (a.flag (toy ρ) s) s q₂ = .ok (.done (f, r 2 i)) ∧
      a.onRespond (toy ρ) (fun _ => True) f q₃ = .ok (.done (r 3 i)) := by
  obtain ⟨σ, d, last⟩ := responded₁ h hS
  have z64 : (zeros 64).length = 64 := List.length_replicate
  have len {f : ℕ → Bytes} : ((members S).map f).length = S.card := by rw [List.length_map, members_length]
  have k := h.sizes.2.2.2
  have nb : (bitBytes ρ.K fun _ => true) ≠ [] := fun e => by
    have := congrArg List.length e
    rw [bitBytes, AllLive.Tie.bitsBytes_length, List.length_nil] at this; omega
  refine ⟨fun k j => [head 1 j nm ++ zeros (64 + (group₀ ρ).sumLen), head 2 j (zeros 64) ++ zeros 48,
      head 3 j (zeros 64) ++ bitBytes ρ.K fun _ => true, head 4 j (zeros 64) ++ zeros (3680 * 2)][k]!,
    head 2 0 nm ++ ask₀ ρ S, head 3 0 (zeros 64) ++ zeros (48 * ρ.T), head 4 0 (zeros 64) ++ ask₂, σ,
    ⟨desk₀ ρ S 1 (zeros 64) [] [] 0, nm, zeros 64⟩, ⟨desk₀ ρ S 2 mu₀ [] [] 0, nm, zeros 64⟩,
    ⟨desk₀ ρ S 3 mu₀ (zeros (48 * ρ.T)) [] 0, nm, zeros 64⟩, ⟨desk₀ ρ S 4 mu₀ (zeros (48 * ρ.T)) [pick₀ ρ, pick₀ ρ] ρ.K, nm, zeros 64⟩,
    ⟨d, nm, zeros 64⟩, fun k hk j => ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_,
    fun i hi => ⟨(committed₀ ρ i, nm), revealed₀ ρ S i, (flagged₀ ρ S i, zeros 64), ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩⟩
  · have k210 := (tame h.listed).session.2.2.2.2.2.2
    have sl : (group₀ ρ).sumLen ≤ 2 ^ 20 := by show 192 * ρ.bits * ρ.K ≤ _; rw [h.sizes.2.2.1]; omega
    interval_cases k
    · show (head 1 j nm ++ zeros _).length ≤ _; rw [List.length_append, head_len, l, List.length_replicate]; omega
    · show (head 2 j _ ++ zeros _).length ≤ _; rw [List.length_append, head_len, z64, List.length_replicate]; omega
    · show (head 3 j _ ++ bitBytes _ _).length ≤ _; rw [List.length_append, head_len, z64, bitBytes, AllLive.Tie.bitsBytes_length]; omega
    · show (head 4 j _ ++ zeros _).length ≤ _; rw [List.length_append, head_len, z64, List.length_replicate]; omega
  · refine need_then ⟨hS, len.trans hS.1⟩ (ok_then (bodies_taken 1 S hS.1 (zeros_ne (by omega))) (ok_then (committed₁ hS) rfl))
  · refine ok_then reveal₁ ?_
    show Except.ok (_, Front.mk _ _ (Fns.H _ "session" _)) = _
    rw [H_mute "session"]
  · exact need_then ⟨gid₀ _, rfl, len⟩ (ok_then (bodies_taken 2 S hS.1 (zeros_ne (by omega))) (ok_then (revealed₁ hS) rfl))
  · exact need_then ⟨gid₀ _, rfl, len⟩ (ok_then (bodies_taken 3 S hS.1 nb) (ok_then (flagged₁ h hS) rfl))
  · exact need_then ⟨gid₀ _, rfl, len⟩ (ok_then (bodies_taken 4 S hS.1 (zeros_ne (by omega))) (ok_then last rfl))
  · exact commit_taken _ _ _ _ _ l (commit₀ h _)
  · exact reveal_taken _ _ _ _ _ _ _ _ l (reveal₀ h hS hi)
  · exact flag_taken _ _ (revealed₀ ρ S i) _ _ (flag₀ h hS)
  · exact respond_taken _ _ _ _ _ _ (respond₀ h)
end Refine.RimeWider.Witness
