import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.PostPut
import MoulinMajority.Witness.Runs.CorruptLock
import MoulinMajority.Witness.Runs.Pass
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (Vw : ℕ → View G)

def LK (n : ℕ) : List (Broadcast G) := (List.range n).map fun m => (Vw m).broadcast
def DK (n : ℕ) : Transcript G := ⟨t, (LK Vw n).reverse⟩
def runK : ℕ → Party G → PrepRun G
  | 0, j => match t.plan.party t j with | .send _ k => fresh t j k | _ => fresh t j fun _ _ => .fail
  | n + 1, j => let a := heard (runK n j) (Vw n).broadcast ((Vw n).priv j) (dithAfter δ (runK n j))
      match Witness.after t j (LK Vw (n + 1)) with
      | .send m k => { a with wait := some k, log := (m, m.body (ownT T a)) :: a.log }
      | .done κ => { a with result := some κ }
      | _ => a
def ridK : SessionId G := (t, fun j => if j ∈ t.parties ∪ t.receivers then some ((Vw 0).broadcast.nonces j) else none, (Vw 0).broadcast.sid)

theorem LK_succ (n : ℕ) : LK Vw (n + 1) = LK Vw n ++ [(Vw n).broadcast] := by simp [LK, List.range_succ]
theorem LK_length (n : ℕ) : (LK Vw n).length = n := by simp [LK]
theorem afterK_succ (j : Party G) (n : ℕ) :
    Witness.after t j (LK Vw (n + 1)) = (Witness.after t j (LK Vw n)).after [((Vw n).broadcast, (Vw n).broadcast.list)] := by
  simp only [Witness.after, LK_succ, List.map_append, List.map_cons, List.map_nil, PartySteps.after_append]
theorem runK_seat (n : ℕ) (j : Party G) : (runK t T δ Vw n j).party = j := by
  induction n with
  | zero => simp only [runK]; split <;> rfl
  | succ n ih => simp only [runK]; split <;> simp [heard, ih]
theorem runK_dg (n : ℕ) (j : Party G) : (runK t T δ Vw n j).transcript = DK t Vw n := by
  induction n with
  | zero => simp only [runK, DK, LK]; split <;> rfl
  | succ n ih => simp only [runK]; split <;> simp [heard, ih, DK, LK_succ]
theorem LK_head (n : ℕ) : (LK Vw (n + 1)).head? = some (Vw 0).broadcast := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LK_succ, List.head?_append, ih]; rfl
theorem DK_rid (n : ℕ) : (DK t Vw (n + 1)).sid = some (ridK t Vw) := by
  simp only [DK, Transcript.sid, List.getLast?_reverse, LK_head, Option.map_some, ridK]
  rfl

structure HonestViews : Prop where
  bad : ∀ n j, ((Vw n).priv j).spoiled = ∅
  named : ∀ n j i, i ∉ G.corrupt → ((Vw n).priv j).named i = none

structure HalfK (c : Party G → ℕ) (n : ℕ) (D' : Finset (Party G)) (w : World G) : Prop where
  runs : ∀ j ∈ hon t, w.runs[c j]? = some (runK t T δ Vw (if j ∈ D' then n + 1 else n) j)
  named : ∀ b ∈ w.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none
  table : (1 ≤ n ∨ D'.Nonempty) → w.tables.lookup (ridK t Vw) = some T
  unseen : ¬ (1 ≤ n ∨ D'.Nonempty) → w.tables.lookup (ridK t Vw) = none
  tags : ∀ i ∈ hon t, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ s k, Witness.after t i (LK Vw m) = .send s k → i ∈ s.echo →
    (i, DK t Vw m, (s.body (ownT T (runK t T δ Vw m i))).entry) ∈ w.tags

structure CalmK (N : ℕ) : Prop where
  fly : ∀ n < N, ∀ j ∈ hon t, ∃ m k, Witness.after t j (LK Vw n) = .send m k ∧ m.spread = false ∧ m.echo ⊆ t.parties
  echo : ∀ n < N, ∀ i ∈ hon t, ∀ j ∈ hon t, ∀ mi ki mj kj, Witness.after t i (LK Vw n) = .send mi ki →
    Witness.after t j (LK Vw n) = .send mj kj → i ∈ mj.echo → i ∈ mi.echo
  entry : ∀ n < N, ∀ i ∈ hon t, ∀ m k, Witness.after t i (LK Vw n) = .send m k → (m.lists ∨ m.echo.Nonempty) → ∀ j,
    (m.body (ownT T (runK t T δ Vw n i))).entry j = (Vw n).broadcast.list i

theorem runK_wait {n : ℕ} {j : Party G} {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (h : Witness.after t j (LK Vw n) = .send m k) (h0 : n = 0 → m = {}) :
    (runK t T δ Vw n j).wait = some k ∧ (runK t T δ Vw n j).log.head? = some (m, m.body (ownT T (runK t T δ Vw n j))) := by
  cases n with
  | zero =>
    have hm := h0 rfl; subst hm
    simp only [Witness.after, LK, List.range_zero, List.map_nil, PartySteps.after_nil] at h
    simp [runK, h, fresh]
  | succ n =>
    simp [runK, h]; rfl

theorem first_flightK {j : Party G} {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (h : Witness.after t j (LK Vw 0) = .send m k) : m = {} := by
  obtain ⟨k', hk'⟩ := member_first t j
  simp only [Witness.after, LK, List.range_zero, List.map_nil, PartySteps.after_nil, hk', PartySteps.send.injEq] at h
  exact h.1.symm

theorem take_halfK (hv : HonestViews Vw) (c : Party G → ℕ) {N n : ℕ} (hn : n < N) (hcalm : CalmK t T δ Vw N)
    {D' : Finset (Party G)} {w : World G} (hw : HalfK t T δ Vw c n D' w) {j : Party G} (hj : j ∈ hon t) (hjD : j ∉ D')
    {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hm : Witness.after t j (LK Vw n) = .send m k) :
    (runK t T δ Vw n j).take w.tags (fun i => (runK t T δ Vw n j).transcript.past.length = 2 ∧ w.KeysDiffer (runK t T δ Vw n j) i)
      (Vw n).broadcast ((Vw n).priv j) = some (.inr (k (Vw n).broadcast (Vw n).broadcast.list)) := by
  obtain ⟨m', k', hm', hs, hsub⟩ := hcalm.fly n hn j hj
  rw [hm] at hm'; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm'
  obtain ⟨hwait, hhead⟩ := runK_wait t T δ Vw hm fun h0 => first_flightK t Vw (h0 ▸ hm)
  have ha : runK t T δ Vw n j ∈ w.runs := by
    have := hw.runs j hj; rw [if_neg hjD] at this; exact List.mem_of_getElem? this
  have hjC : j ∉ G.corrupt := (mem_sdiff.1 hj).2
  refine take_ok _ _ _ _ _ hwait hhead hs (fun hl => ?_) (hv.bad n j) fun i hi hiC => ⟨?_, ?_⟩
  · rw [runK_seat, hcalm.entry n hn j hj m k hm (.inl hl) j]
  · rintro ⟨-, hA | ⟨b, hb, hbn⟩⟩
    · exact hA (hw.named _ ha i hiC)
    · have hbw : b ∈ w.runs := List.mem_of_find?_eq_some hb
      rw [runK_seat] at hbn
      exact hbn (hw.named b hbw j hjC)
  · have hio : i ∈ hon t := mem_sdiff.2 ⟨hsub (mem_of_mem_erase hi), hiC⟩
    obtain ⟨mi, ki, hmi, -, -⟩ := hcalm.fly n hn i hio
    have hie : i ∈ mi.echo := hcalm.echo n hn i hio j hj mi ki m k hmi hm (mem_of_mem_erase hi)
    refine ⟨_, hw.tags i hio n (by split_ifs <;> omega) mi ki hmi hie, rfl, (runK_dg t T δ Vw n j).symm, ?_⟩
    dsimp only
    rw [runK_seat, hcalm.entry n hn i hio mi ki hmi (.inr ⟨i, hie⟩) j]
end MoulinMajority.Packed.Wit
