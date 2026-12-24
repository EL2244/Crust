import MoulinUnaided.Proof.Core.Commit
/-! # The signer's blocks of a batch -/
noncomputable section
namespace MoulinUnaided.Core
open Common Moulin Finset Classical Function
open IdealSigner (BlockId)
variable {O : Table} {Q : Caps} {s : Pair}

/-- The draws of one block: nonces, noise, masks and dithers. -/
abbrev Draw := (Block × (Fin 4 → Coin × Fp)) × (Fin 4 → Pair)
def Draw.law (k : Size) : PMF Draw := do pure (← unif (Block × (Fin 4 → Coin × Fp)), ← each 4 fun _ => k.dither)
def Draw.made (β : Draw) (k : Size) (a : Fin 4 → Vec 5 Fp × Vec 6 Fp) (j : Fin 4) : IdealSigner.Attempt :=
  .make k (β.1.1.nonce j) (β.1.2 j).1.E (β.1.2 j).2 (a j) (β.2 j)
def addBlocks (σ : IdealSigner.State) (l : List (BlockId × (Fin 4 → IdealSigner.Attempt))) : IdealSigner.State :=
  { σ with blocks := σ.blocks ++ l }
theorem pmf_bind {α β : Type} (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem pmf_pure {α : Type} (x : α) : (pure x : PMF α) = PMF.pure x := rfl
theorem srv_block {σ : IdealSigner.State} {no : BlockId} (h : σ.Makes Q.signer no) (a) :
    (srv O Q s (call (IdealSigner.Call.block no a)) σ).map Prod.snd =
      (Draw.law no.2).map fun β => addBlocks σ [(no, β.made no.2 a)] := by
  rw [show srv O Q s (call (IdealSigner.Call.block no a)) σ = _ from srv_call ..]
  simp only [IdealSigner.answer, if_pos h, fix_bind, fix_sample, fix_pure, PMF.map_bind, PMF.pure_map, Draw.law,
    pmf_bind, pmf_pure]
  rfl
theorem srv_blocks {n : ℕ} (k : Size) (no : Fin n → ℕ) (inj : Injective no) (a : Fin n → Fin 4 → Vec 5 Fp × Vec 6 Fp)
    (σ : IdealSigner.State) (hk : σ.key.isSome) (new : ∀ b, σ.blocks.lookup (no b, k) = none)
    (room : σ.blocks.length + n ≤ Q.signer.blocks) :
    (srv O Q s (each n fun b => call (IdealSigner.Call.block (no b, k) (a b))) σ).map Prod.snd =
      (each n fun _ => Draw.law k).map fun β => addBlocks σ (List.ofFn fun b => ((no b, k), (β b).made k (a b))) := by
  induction n generalizing σ with
  | zero => rw [each_zero, srv_pure, PMF.pure_map]; exact ((PMF.pure_map ..).trans (by simp [addBlocks])).symm
  | succ n ih =>
    have e (r : Option (Fin 4 → Pair) × IdealSigner.State) : (srv O Q s (each n (fun b : Fin n =>
        call (IdealSigner.Call.block (no b.succ, k) (a b.succ))) >>= fun v => pure (Fin.cons r.1 v : Fin (n + 1) → _)) r.2).map Prod.snd =
        (srv O Q s (each n fun b : Fin n => call (IdealSigner.Call.block (no b.succ, k) (a b.succ))) r.2).map Prod.snd := by
      rw [srv_bind, PMF.map_bind, ← PMF.bind_pure_comp]
      exact congrArg _ (funext fun y => by rw [srv_pure, PMF.pure_map]; rfl)
    rw [each_succ, srv_bind, PMF.map_bind]
    refine (congrArg _ (funext e)).trans ?_
    refine (PMF.bind_map _ Prod.snd fun σ' => (srv O Q s (each n fun b : Fin n =>
      call (IdealSigner.Call.block (no b.succ, k) (a b.succ))) σ').map Prod.snd).symm.trans ?_
    rw [srv_block ⟨hk, new 0, by omega⟩, PMF.bind_map, each_succ, pmf_bind, PMF.map_bind]
    refine congrArg _ (funext fun β => ?_)
    rw [comp_apply, ih (fun b => no b.succ) (inj.comp (Fin.succ_injective n)) (fun b => a b.succ)
      (addBlocks σ [((no 0, k), β.made k (a 0))]) hk (fun b => ?_) ?_, pmf_bind,
      PMF.map_bind, ← PMF.bind_pure_comp]
    · refine congrArg _ (funext fun v => ((PMF.pure_map ..).trans ?_).symm)
      simp [addBlocks, List.ofFn_succ]
    · simp only [addBlocks, List.length_append, List.length_singleton]; omega
    · have : (no b.succ, k) ≠ (no 0, k) := fun c => Fin.succ_ne_zero b (inj (congrArg Prod.fst c))
      simp [addBlocks, List.lookup_append, new, List.lookup_cons, beq_eq_false_iff_ne.2 this]
theorem lookup_ofFn {κ β : Type} [BEq κ] [LawfulBEq κ] {n : ℕ} (f : Fin n → κ) (inj : Injective f) (v : Fin n → β) :
    (∀ i, (List.ofFn fun b => (f b, v b)).lookup (f i) = some (v i)) ∧
      ∀ x, (∀ i, x ≠ f i) → (List.ofFn fun b => (f b, v b)).lookup x = none := by
  induction n with
  | zero => exact ⟨nofun, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun b => f b.succ) (inj.comp (Fin.succ_injective n)) fun b => v b.succ
    refine ⟨fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [List.ofFn_succ]
      · rw [List.ofFn_succ, List.lookup_cons, beq_eq_false_iff_ne.2 fun c => Fin.succ_ne_zero i (inj c)]; exact h1 i
    · rw [List.ofFn_succ, List.lookup_cons, beq_eq_false_iff_ne.2 (hx 0)]; exact h2 x fun i => hx _
end MoulinUnaided.Core
