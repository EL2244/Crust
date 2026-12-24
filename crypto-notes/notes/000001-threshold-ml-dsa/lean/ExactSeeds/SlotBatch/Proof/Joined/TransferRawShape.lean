import ExactSeeds.SlotBatch.Proof.Joined.TransferRawAbove
import ExactSeeds.SlotBatch.Proof.Joined.TransferPlan
import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsCalls
import ExactSeeds.SlotBatch.Proof.Joined.WholeSingleCode
import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsTools
/-! # The shape of the whole game after an honest set-up -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Transfer.Raw
open Finset Classical Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Has)
open SeedEngine.Setup.Setting (Serves Wire Joint atHolders)
open SeedEngine.Setup.Witness.Passing (sending admitEach)
open SeedEngine.Keyed.Proof (fetch_via calls_serve_zero)
open WholeCounts

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H) {α : Type}
section Natural
variable {Q Q' τ : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x))
theorem onStore_via (kid : S.Kid) (stream : S.E.H → (l : Label kid) → Prog Q R (Y.Raw kid l)) (key x w) :
    (onStore Y H C kid stream key x w).via g = onStore Y H C kid (fun j l => (stream j l).via g) key x w := by
  simp only [onStore, via_map, via_serve]
  refine congrArg (fun h => _ <$> Prog.serve h _ _) (funext₂ ?_)
  rintro ((c | z) | ⟨i, u⟩) ⟨s, T, T'⟩
  · simp only [supplies, via_map, via_serve]
    refine congrArg (fun h => _ <$> Prog.serve h _ _) (funext₂ ?_)
    rintro (z | ⟨j, p, u⟩) T
    · exact fetch_via ..
    · exact via_map ..
  · simp only [supplies, via_map, fetch_via]
  · simp only [supplies, via_map]
theorem host_via (engine : (c : S.E.Call) → Prog Q R (Call.Ans S.E c))
    (below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ → Prog Q R (kid.J.Answers x × τ)) (B : S.Caller α) (m w) :
    (B.serve (host engine C below) (m, w)).via g =
      B.serve (host (fun c => (engine c).via g) C fun kid key x w => (below kid key x w).via g) (m, w) := by
  rw [← Keys.Ends.serve_host, ← Keys.Ends.serve_host, via_map, via_serve]
  refine congrArg (fun h => _ <$> Prog.serve h _ _) (funext₂ ?_)
  rintro (c | ⟨kid, key, x⟩) w
  · exact via_map ..
  · rfl
end Natural

/-- A read under a key. -/
def asked' (kid : S.Kid) (j : S.E.H) (l : Label kid) : Prog (Up Y.keying) Up.Ans (Y.Raw kid l) :=
  (·.getD (Y.keying.out' ⟨kid, l⟩).some) <$> call (R := Up.Ans (K := Y.keying)) (.inr (j, Y.name kid l, ⟨kid, l⟩))
/-- The program with the parties, over the engine and reads. -/
def signer (B : S.Caller α) (φ : S.Test α) : Prog (Up Y.keying) Up.Ans Prop := do
  let (a, m, w) ← B.serve (host (fun c => call (R := Up.Ans (K := Y.keying)) (.inl c)) C fun kid => onStore Y H C kid (asked' Y kid))
    (⟨0, fun _ => [], fun _ _ => none⟩, Stores.start)
  pure (φ a m fun kid => (w kid).1)
theorem signer_via {Q : Type} {R : Q → Type} (g : (x : Up Y.keying) → Prog Q R x.Ans) (B : S.Caller α) (φ : S.Test α) :
    (signer Y H C B φ).via g = (do
      let (a, m, w) ← B.serve (host (fun c => g (.inl c)) C fun kid => onStore Y H C kid fun j l =>
        (·.getD (Y.keying.out' ⟨kid, l⟩).some) <$> g (.inr (j, Y.name kid l, ⟨kid, l⟩))) (⟨0, fun _ => [], fun _ _ => none⟩, Stores.start)
      pure (φ a m fun kid => (w kid).1)) := by
  simp only [signer, via_bind, host_via, onStore_via, asked', via_map, via_call]
  rfl

variable {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P) (W : P.Wiring)
theorem whole_shape (τ run c₀) (B : S.Caller α) (φ : S.Test α) : (do
      let (a, m, w) ← (afterSetUp Y T W τ run c₀ B).serve (parties Y W call C fun kid => onStore Y H C kid (streamed Y W kid))
        (⟨0, fun _ => [], fun _ _ => none⟩, Stores.start)
      pure (φ a m fun kid => (w kid).1) : Joint Y.keying P (Wire W) Wire.Ans Prop) = (do
      (sending τ run c₀).via fun c => .ask (.inl (.inl c)) .ret
      admitEach (fun j => run (T.same j)) univ.toList
      (signer Y H C B φ).via (lift P)) := by
  let h := parties Y W call C fun kid => onStore Y H C kid (streamed Y W kid)
  have pass {β : Type} (p : Prog (Wire W) Wire.Ans β) (s) : (p.via fun c => call (R := Acts.Ans W) (.inl (.inl (.inl c)))).serve h s =
      (·, s) <$> p.via fun c => .ask (.inl (.inl c)) .ret := by
    induction p using Prog.induction_do with
    | hp a => rfl
    | hs β l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, ih, bind_map_left, _root_.map_bind]
    | hc x k ih => simp only [via_bind, via_call, serve_seq, serve_call, h, parties, bind_map_left, _root_.map_bind]; exact bind_congr ih
  have admits (l : List S.E.H) (s) : (l.forM fun j => call (R := Acts.Ans W) (.inl (.inr (S.holder.symm j, run (T.same j))))).serve h s =
      (·, s) <$> admitEach (fun j => run (T.same j)) l := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.forM_eq_forM, List.forM_cons, serve_seq, serve_call, h, parties, bind_map_left] at ih ⊢
      rw [S.holder.apply_symm_apply, ih]
      rfl
  have front : afterSetUp Y T W τ run c₀ B = (do
      (sending τ run c₀).via fun c => call (R := Acts.Ans W) (.inl (.inl (.inl c)))
      univ.toList.forM fun j : S.E.H => call (R := Acts.Ans W) (.inl (.inr (S.holder.symm j, run (T.same j))))
      B.via fun c => call (R := Acts.Ans W) (.inr c)) := by
    simp only [afterSetUp, sending, atHolders, via_bind, via_pure, via_map, SeedEngine.Setup.Proof.Stored.via_eachOf, via_ite,
      LawfulMonad.bind_assoc, pure_bind]
    rfl
  rw [front, serve_seq, pass, bind_map_left, LawfulMonad.bind_assoc]
  refine bind_congr fun _ => ?_
  rw [serve_seq, admits, bind_map_left, LawfulMonad.bind_assoc]
  refine bind_congr fun _ => ?_
  rw [signer_via, serve_via]
  simp only [serve_call]
  rfl

/-- A read under a key that the reader lacks. -/
def lacks : Up Y.keying → Bool
  | .inr y => ¬ Has y.1 y.2.1
  | _ => false
theorem of_lift {β : Type} {p : Prog (Up Y.keying) Up.Ans β} 
    (h : (p.via (lift P (B := Wire W) (RB := Wire.Ans))).Calls (strange Y W) 0) : p.Calls (lacks Y) 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | x <;> exact ⟨h.1, fun r => (ih r ((h.2 r).mono (Nat.sub_le ..))).mono (Nat.zero_le _)⟩
include W in
theorem signer_owns {δ apart} (r : Y.Reads δ apart) (B : S.Caller α) (φ : S.Test α) : (signer Y H C B φ).Calls (lacks Y) 0 := by
  refine of_lift Y W ?_
  rw [signer_via]
  refine .map (calls_serve_zero (I := fun s : S.Memory × S.Stores => ∀ kid, Brief (s.2 kid).1) (fun c s b => ?_) (fun c s b => ?_) B
    fun _ _ _ _ h => nomatch h)
  · exact weigh_host (o := strange Y W) (fun c => Prog.Calls.call_zero rfl _) c s fun kid y key _ => own_onStore r y (b kid)
  · exact leaves_host (I := fun w : S.Stores => ∀ kid, Brief (w kid).1) (fun _ _ y _ i => brief_onStore y i) c b
include W in
theorem signer_reads {δ apart} (r : Y.Reads δ apart) (g : Y.keying.Streams) (B : S.Caller α) (φ : S.Test α) :
    (signer Y H ∅ B φ).via (reads g) = played Y H (fun x => g (.inr (Y.name x.1 x.2, x))) B φ := by
  let all : (c : Up Y.keying) → Prog S.E.Call (Call.Ans S.E) c.Ans
    | .inl c => call c
    | .inr y => pure (some (g (.inr y.2)))
  rw [Whole.Single.via_quiet (g' := all) (fun c h => ?_) (signer_owns Y H ∅ W r B φ), signer_via]
  · rfl
  · rcases c with c | c
    · rfl
    · exact congrArg pure (if_pos (by simpa [lacks] using h))
end ExactSeeds.SlotBatch.Joined.Proof.Transfer.Raw
