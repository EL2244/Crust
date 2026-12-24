import Refine.Gyre.Witness.Signed
/-! # Witnesses: a batch locks with a party absent, and the coordinator of the code gives a key -/
noncomputable section
namespace Refine.Gyre.Witness
open Aeneas Aeneas.Std Common gyre Rust Classical Polynomial
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Witness
open _root_.Gyre.Circuit (keyPrepare keyFinish)
variable {vk sk : ℕ → Bytes}
attribute [local irreducible] Circuit.finish Circuit.prepare
theorem three_of (w : Words64) (h : Signers vk sk) (wide : Bool) : ∃ (_ : gyre.Ext) (O : Oracles), Answers O ∧
    ∃ me task link fresh held, task.committee.t.val = 3 ∧ task.committee.keys.val.length = 4 ∧ held 4 = none ∧ (wide = true ↔ task.form = .Wide) ∧
      ∃ s ∈ Run.start me task link fresh held [1, 2, 3], ∃ n ≤ 23, ∃ y ∈ Run.drive me n s, y.1 = .Ready := by
  obtain ⟨rho, hE⟩ := ends
  obtain ⟨⟨Ψ, hΨ⟩, hf⟩ := Circuit.Main.generates
  obtain ⟨κ₀, k₀, h₀⟩ := Circuit.Witness.key_somewhere
  let k : Circuit.KeyDraw := (0, 0, rho)
  have hk : (keyPrepare (Ψ (κ₀, k)).1).run.2 = some k.material := by rw [hΨ, h₀]; rfl
  let g : Sharing := ⟨rho, image (E rho) k.key, zeros 64⟩
  let τ : ℕ → Fq := 0
  let x : Task := ⟨.sign, board τ vk sk, some g, 8, 2, wide, none⟩
  have v : x.Valid (field τ) := ⟨board_valid τ h, by simp [x], by simp [x], by simp [x], by simp [x], nofun, fun _ => by simp [x]⟩
  have hC : Committed (field τ) x (who vk sk) link fresh [1, 2, 3] :=
    (committed' τ h rfl v).fewer (show [1, 2, 3].Sublist [1, 2, 3, 4] by decide) le_rfl
  let P (j : Fin 1280) : Fq[X] := X + C (k.material.s1 j)
  let X₀ := calls (field τ)
  have hA : Answers (field τ) := answers stock_ok (table τ)
  have z64 : (zeros 64).length = 64 := List.length_replicate
  choose me eme using held_who h
  choose lk elk using fun i => held_array 64#usize (link i) (List.length_ofFn ..)
  choose fr efr using fun i => held_array 64#usize (fresh i) (List.length_ofFn ..)
  obtain ⟨g', eg⟩ := held_sharing g hE z64
  obtain ⟨task, ht, -⟩ := held_task x v ⟨List.length_replicate, z64, List.length_replicate⟩ nofun (by simp [x]) (some g') (.some eg)
  have sh : ∀ i, i ∈ [1, 2, 3] → ∃ a, ShareIs a ⟨g, x.who.name (field τ), i, wide, fun j => (P j).eval (i : Fq), link i⟩ := fun i hi =>
    held_share _ hE z64 ((sound' τ).long.1 ..) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; dsimp only; omega) (List.length_ofFn ..)
  choose held eh using sh
  obtain ⟨m, hm⟩ : ∃ m : Slice U8, m.val = [] := ⟨(alloc.vec.Vec.new U8).deref, by simp [Rust.deref_val]⟩
  obtain ⟨dec, hs⟩ := Main.runSigns (field τ) w hA
  have hs := hs me task x lk fr (fun i => if hi : i ∈ [1, 2, 3] then some (held i hi) else none) [1, 2, 3] g (Ψ (κ₀, k)).1 k.material P m m
  dsimp only at hs
  rw [show Run.ids me = who vk sk from funext eme, show Run.seeds lk = link from funext elk, show Run.seeds fr = fresh from funext efr] at hs
  obtain ⟨c', xs, st, hl, s, es, q⟩ := hs ht (sound' τ) rfl rfl hC (fun i hi => by rw [dif_pos hi]; exact .some (eh i hi)) (by simp [hm]) (by simp [hm]) hk (hf E k)
    fun j => ⟨(natDegree_X_add_C _).le, by simp [P]⟩
  replace hl : c'.batch.listed = [1, 2, 3] := hl
  obtain ⟨n, ln, y, ey, y1, -⟩ := (q fun i hi => works' τ h rfl ((show [1, 2, 3].Sublist (upTo 4) by decide).subset (hl ▸ hi)) (by simp) _ _).resolve_left fun e =>
    not_zero τ _ _ (.inr (not_coin (shape_sign H x _ _ _ _ (by simp [x]) _).1)) ((zero_same τ _ _).1 e)
  exact ⟨X₀, _, hA, me, task, lk, fr, _, (congrArg (·.T) ht.who).symm, by simpa [committee, strings, x, board, upTo] using (congrArg (·.keys.length) ht.who).symm,
    dif_neg (by decide), ht.wide, s, es, n, ln, y, ey, by revert y1; cases y.1 <;> simp [EventIs]⟩
attribute [local irreducible] keyPrepare keyFinish in
theorem key_of (w : Words64) (h : Signers vk sk) : ∃ (_ : gyre.Ext) (O : Oracles), Answers O ∧
    ∃ me task link fresh, ∃ s ∈ Run.start me task link fresh (fun _ => none) [1, 2, 3, 4], ∃ n ≤ 27, ∃ y ∈ Run.drive me n s,
      (∃ a b c, y.1 = .Key a b c) ∧ ∀ i ∈ [1, 2, 3, 4], (y.2.disk i).isSome := by
  obtain ⟨rho, hE⟩ := ends
  obtain ⟨⟨Ψ, hΨ⟩, hf⟩ := Circuit.Main.generates
  obtain ⟨κ₀, k₀, h₀⟩ := Circuit.Witness.key_somewhere
  let k : Circuit.KeyDraw := (0, 0, rho)
  have hk : (keyPrepare (Ψ (κ₀, k)).1).run.2 = some k.material := by rw [hΨ, h₀]; rfl
  let τ (t : ℕ) : Fq := Circuit.nth (Ψ (κ₀, k)).1 (t - 2944)
  let x : Task := ⟨.keygen, board τ vk sk, none, 0, 0, false, none⟩
  have v : x.Valid (field τ) := ⟨board_valid τ h, by simp [x], by simp [x], by simp [x], by simp [x], fun _ => ⟨rfl, rfl⟩, nofun⟩
  let X₀ := calls (field τ)
  have hA : Answers (field τ) := answers stock_ok (table τ)
  choose me eme using held_who h
  choose lk elk using fun i => held_array 64#usize (link i) (List.length_ofFn ..)
  choose fr efr using fun i => held_array 64#usize (fresh i) (List.length_ofFn ..)
  obtain ⟨task, ht, -⟩ := held_task x v ⟨List.length_replicate, List.length_replicate, List.length_replicate⟩ nofun (by simp [x]) none .none
  obtain ⟨dec, hs⟩ := Main.runGenerates (field τ) w hA
  have hs := hs me task x lk fr (upTo 4)
  dsimp only at hs
  rw [show Run.ids me = who vk sk from funext eme, show Run.seeds lk = link from funext elk, show Run.seeds fr = fresh from funext efr] at hs
  obtain ⟨c, xs, st, hl, s, es, q⟩ := hs ht (sound' τ) rfl (committed' τ h rfl v)
  obtain ⟨b1, b2, b3⟩ := start_batch (sound' τ) st
  replace hl : c.batch.listed = upTo 4 := hl
  have len : c.batch.len = 7260 := b3.trans (by
    show (2944 + 11544) ⌈/⌉ ((if Kind.keygen = .sign then _ else 3) - 1) + 16 = 7260
    simp [Nat.ceilDiv_eq_add_pred_div])
  obtain ⟨n, ln, y, ey, q⟩ := (q fun i hi => works' τ h rfl (hl ▸ hi) (by simp) _ _).resolve_left fun e =>
    not_zero τ _ _ (.inr (not_coin (shape_keygen E _).1)) ((zero_same τ _ _).1 e)
  have e' : (fun t : Fin 11544 => Party.clear (field τ) x link fresh c.batch (2944 + t)) = (Ψ (κ₀, k)).1 := funext fun t => by
    refine (clear_eq τ x (t := 2944 + t) hl b2 b1 (by omega) (by omega)).trans ?_
    simp only [τ, Nat.add_sub_cancel_left, Circuit.nth, dif_pos t.2]
  obtain ⟨μ, hk, hr⟩ : ∃ μ, (keyPrepare (Ψ (κ₀, k)).1).run.2 = some μ ∧ (keyFinish E μ).run.2.1 = rho := ⟨_, hk, by rw [hf E k]⟩
  rw [e', hk] at q
  dsimp only at q
  rw [if_pos (hr.symm ▸ hE), hl] at q
  obtain ⟨-, g, -, -, ⟨P, -, hP⟩, cert⟩ := q
  obtain ⟨rs, ev⟩ := cert fun i hi => works' τ h rfl hi (by simp) _ _
  refine ⟨X₀, _, hA, me, task, lk, fr, s, es, n, ln, y, ey, ?_, fun i hi => ?_⟩
  · revert ev; cases y.1 <;> simp [EventIs]
  · obtain ⟨a, ea, -⟩ := hP i hi; rw [Option.mem_def.1 ea]; rfl
/-- With party 4 absent and with no share, three members of the code lock a batch of eight attempts, at either width. -/
theorem absent (w : Words64) (wide : Bool) : ∃ (_ : gyre.Ext) (O : Oracles), Answers O ∧
    ∃ me task link fresh held, task.committee.t.val = 3 ∧ task.committee.keys.val.length = 4 ∧ held 4 = none ∧ (wide = true ↔ task.form = .Wide) ∧
      ∃ s ∈ Run.start me task link fresh held [1, 2, 3], ∃ n ≤ 23, ∃ y ∈ Run.drive me n s, y.1 = .Ready :=
  have ⟨_, _, h⟩ := signers
  three_of w h wide
/-- At 3 of 4, the coordinator of the code gives a key, and all four callers hold a share. -/
theorem generated (w : Words64) : ∃ (_ : gyre.Ext) (O : Oracles), Answers O ∧
    ∃ me task link fresh, ∃ s ∈ Run.start me task link fresh (fun _ => none) [1, 2, 3, 4], ∃ n ≤ 27, ∃ y ∈ Run.drive me n s,
      (∃ a b c, y.1 = .Key a b c) ∧ ∀ i ∈ [1, 2, 3, 4], (y.2.disk i).isSome :=
  have ⟨_, _, h⟩ := signers
  key_of w h
end Refine.Gyre.Witness
