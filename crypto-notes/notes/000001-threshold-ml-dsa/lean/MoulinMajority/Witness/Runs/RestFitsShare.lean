import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Witness.Runs.KeyValLate
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β : Type}

def shareOf (r : Broadcast G) (o : OutputShares) : Vals :=
  cut (2944, 1280) fun k => ((o .key k).1, (o .tieMask k).2 + ((r.sum k).1.valMinAbs : ℤ) + (r.sum k).2)
def StoresOf (r : Broadcast G) (x : Ask) : Prop := ∀ key sh, x = .store key sh → sh = shareOf r

variable (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)

theorem keyQ_stores (j : Party G) : ∃ f k, keyQ t D₀ j = .send f k ∧ ∀ r l, EveryL (Calm1L t) (StoresOf r) (k r l) := by
  refine ⟨_, _, rfl, fun r l => ?_⟩
  refine EveryL.map (P := Calm1L t) (A := StoresOf r) (fun _ => (none : Option ReadyBatch)) (p := openChecked t j (· .seedCoin) >>= _) ?_
  refine EveryL.bind (everyL_opened t j _ _) fun ω => ?_
  refine EveryL.bind (EveryL.ask fun _ _ h => by cases h) fun Am => ?_
  refine EveryL.bind (EveryL.ask fun _ _ h => by cases h) fun gw => ?_
  refine EveryL.bind (everyL_spread t j _ _ _ _) fun z => ?_
  obtain ⟨Tz, y⟩ := z
  refine EveryL.bind (EveryL.require _) fun _ => ?_
  refine EveryL.bind (EveryL.require _) fun _ => ?_
  unfold storing
  exact EveryL.bind (EveryL.ask fun _ _ h => by cases h; rfl) fun _ =>
    EveryL.bind (EveryL.flight ⟨subset_rfl, fun h => absurd h (by simp), fun _ _ _ _ => rfl⟩) fun _ =>
      EveryL.ask fun _ _ h => by cases h

theorem servedLog_keeps {P : Outgoing G OutputShares → Prop} {A : Ask → Prop} (p : PostCommit G β) (h : EveryL P A p) :
    EveryL P A (servedLog g p).2 ∧ ∀ x ∈ (servedLog g p).1, A x := by
  induction p with
  | done _ => exact ⟨trivial, fun _ h => by cases h⟩
  | fail => exact ⟨trivial, fun _ h => by cases h⟩
  | send m k _ => exact ⟨h, fun _ h => by cases h⟩
  | ask x k ih =>
    cases x with
    | matrix rho => exact ⟨(ih _ (h.2 _)).1, List.forall_mem_cons.2 ⟨h.1, (ih _ (h.2 _)).2⟩⟩
    | weights rid ω => exact ⟨(ih _ (h.2 _)).1, List.forall_mem_cons.2 ⟨h.1, (ih _ (h.2 _)).2⟩⟩
    | store key sh => exact ⟨(ih _ (h.2 _)).1, List.forall_mem_cons.2 ⟨h.1, (ih _ (h.2 _)).2⟩⟩
    | report key => exact ⟨(ih _ (h.2 _)).1, List.forall_mem_cons.2 ⟨h.1, (ih _ (h.2 _)).2⟩⟩
    | spend key A m => exact ⟨h, fun _ h => by cases h⟩
    | offsets r A mu wt => exact ⟨h, fun _ h => by cases h⟩

def firstLate : Broadcast G := (lateView t S own (lq g t S own (keyQ t D₀) 0)).broadcast

theorem lateAt_stores (j : Party G) : ∀ n,
    EveryL (Calm1L t) (StoresOf (firstLate g t S own D₀)) (lateAt g t S own (keyQ t D₀) (n + 1) j).2 ∧
      ∀ x ∈ (lateAt g t S own (keyQ t D₀) (n + 1) j).1, StoresOf (firstLate g t S own D₀) x
  | 0 => by
    obtain ⟨f, k, hfk, hk⟩ := keyQ_stores t D₀ j
    have h0 : (lateAt g t S own (keyQ t D₀) 0 j).2 = .send f k := by simp only [lateAt, hfk]; rfl
    have e : lateAt g t S own (keyQ t D₀) (0 + 1) j =
        servedLog g (k (firstLate g t S own D₀) (lateGot t S own (lq g t S own (keyQ t D₀) 0) j)) := by
      show (match (lateAt g t S own (keyQ t D₀) 0 j).2 with
        | .send _ k => servedLog g (k (lateView t S own fun i => (lateAt g t S own (keyQ t D₀) 0 i).2).broadcast
            (lateGot t S own (fun i => (lateAt g t S own (keyQ t D₀) 0 i).2) j))
        | p => ([], p)) = _
      rw [h0]; rfl
    rw [e]; exact servedLog_keeps g _ (hk _ _)
  | n + 1 => by
    have ih := (lateAt_stores j n).1
    rw [lateAt]
    generalize (lateAt g t S own (keyQ t D₀) (n + 1) j).2 = q at ih
    cases q with
    | send m k => exact servedLog_keeps g _ (ih.2 _ _)
    | done b => exact ⟨ih, fun _ h => by cases h⟩
    | fail => exact ⟨ih, fun _ h => by cases h⟩
    | ask x k => exact ⟨ih, fun _ h => by cases h⟩

theorem store_share {m : ℕ} {j : Party G} {key : KeyInfo} {sh : OutputShares → Vals}
    (h : Ask.store key sh ∈ (lateAt g t S own (keyQ t D₀) m j).1) : sh = shareOf (firstLate g t S own D₀) := by
  cases m with
  | zero =>
    obtain ⟨f, k, hfk, -⟩ := keyQ_stores t D₀ j
    simp only [lateAt, hfk, servedLog] at h; cases h
  | succ n => exact (lateAt_stores g t S own D₀ j n).2 _ h key sh rfl

theorem share_line (r : Broadcast G) {K Mb : ℕ → Vals} (hK : ∀ j, own j .key = curve 1 K (G.point j))
    (hM : ∀ j, own j .tieMask = curve 1 Mb (G.point j)) : ∃ c : ℕ → Vals, ∀ j, shareOf r (own j) = curve 1 c (G.point j) := by
  refine ⟨fun m => cut (2944, 1280) fun k => ((K m k).1, (Mb m k).2 +
    if m = 0 then (((r.sum k).1.valMinAbs : ℤ) : Fq) + (r.sum k).2 else 0), fun j => ?_⟩
  funext k
  simp only [shareOf, hK j, hM j, curve, cut, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul,
    pow_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_ne_zero, if_true, if_false, add_zero]
  ext
  · simp only [Prod.fst_add, Prod.fst_mul]; split_ifs <;> simp
  · simp only [Prod.snd_add, Prod.snd_mul]
    split_ifs
    · simp; ring
    · simp
end MoulinMajority.Witness
