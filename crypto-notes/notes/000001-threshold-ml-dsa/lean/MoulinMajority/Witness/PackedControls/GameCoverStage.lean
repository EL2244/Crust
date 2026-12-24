import MoulinMajority.Witness.Packed.True
import MoulinMajority.Witness.PackedControls.GameCoverRead3
import MoulinMajority.Witness.PackedControls.WalkBuild
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Packed.Ablation.Walk (buildS own₀C saidC replyS dueS pastS fillS buildS_fst_le buildS_fst_new buildS_keys buildS_dith buildS_handed)
variable {G : Setup} (t : Task G) (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair)

abbrev bB (n : ℕ) : (ℕ → Broadcast G) × (Party G → PartyState G) := buildS t r T K δ 0 (saidC t bareCopy) (bareGives t) n

variable {t r T K δ}
theorem buildB_due (hk : t.slots ≠ 0) {n : ℕ} (b : Bool) (j : Party G) {g : ℕ} (hg : g < gives t b (n + 1)) :
    ((bB t r T K δ (n + 1)).2 j).received b j (place t b (n + 1) + g) =
      dueS (saidC t bareCopy) (bareGives t) (bB t r T K δ (n + 1)).1 (bB t r T K δ n).2 (n + 1) b j g := by
  show t.receives (n + 1 - 1) _ _ b j _ = _
  rw [Nat.add_sub_cancel, hands_at hk hg]
  simp only [if_true, Pi.zero_apply, add_zero]
  rfl

theorem stageB_handed (ht : Ok t) {k N : ℕ} (hk : 1 ≤ k) (hN : k - 1 ≤ N) (j : Party G) (b : Bool) {x : ℕ}
    (hx : x < place t b k) : ((bB t r T K δ N).2 j).received b j x = ((bB t r T K δ (k - 1)).2 j).received b j x :=
  buildS_handed r T K δ 0 _ _ ht.packed hN b j (by rwa [Nat.sub_add_cancel hk])

theorem saidB_of (ht : Ok t) {k : ℕ} (hk : 1 ≤ k) (γ : ℕ → Broadcast G) (o : Party G → PartyState G)
    (hγ : ∀ e < k, γ e = (bB t r T K δ (k - 1)).1 e) (hkeys : ∀ j, (o j).streams = (own₀C T K δ j).streams)
    (hdith : ∀ j, (o j).dither = δ j)
    (hh : ∀ j b x, x < place t b k → (o j).received b j x = ((bB t r T K δ (k - 1)).2 j).received b j x)
    (hg : Goes t γ (k - 1)) (j : Party G) :
    saidC t bareCopy γ o k j = saidC t bareCopy (bB t r T K δ (k - 1)).1 (bB t r T K δ (k - 1)).2 k j := by
  unfold saidC
  split_ifs with hj
  swap
  · rfl
  show (bareSent t γ j k).body (o j) = (bareSent t _ j k).body _
  rw [congrCov t γ _ j k hγ]
  refine causalCov G t ht _ j k _ _ ((goes_congr fun e he => hγ e (by omega)).1 hg) ?_ (fun _ => ?_) (hh j)
  · rw [hkeys, buildS_keys]
  · rw [hdith, buildS_dith]

theorem saidT_of (ht : Ok t) {k : ℕ} (hk : 1 ≤ k) (γ : ℕ → Broadcast G) (o : Party G → PartyState G)
    (hγ : ∀ e < k, γ e = (bB t r T K δ (k - 1)).1 e) (hkeys : ∀ j, (o j).streams = (own₀C T K δ j).streams)
    (hdith : ∀ j, (o j).dither = δ j)
    (hh : ∀ j b x, x < place t b k → (o j).received b j x = ((bB t r T K δ (k - 1)).2 j).received b j x)
    (hg : Goes t γ (k - 1)) (j : Party G) :
    said t γ o k j = said t (bB t r T K δ (k - 1)).1 (bB t r T K δ (k - 1)).2 k j := by
  unfold said
  rw [sentAt_congr j hγ]
  refine causal G t ht _ j k _ _ ((goes_congr fun e he => hγ e (by omega)).1 hg) ?_ (fun _ => ?_) (hh j)
  · rw [hkeys, buildS_keys]
  · rw [hdith, buildS_dith]

theorem saidB_stage (ht : Ok t) {k N N' : ℕ} (hk : 1 ≤ k) (hN : k - 1 ≤ N) (hN' : k - 1 ≤ N')
    (hg : Goes t (bB t r T K δ N).1 (k - 1)) (j : Party G) :
    saidC t bareCopy (bB t r T K δ N).1 (bB t r T K δ N').2 k j =
      saidC t bareCopy (bB t r T K δ (k - 1)).1 (bB t r T K δ (k - 1)).2 k j :=
  saidB_of ht hk _ _ (fun e he => buildS_fst_le t r T K δ 0 _ _ (by omega) hN) (fun j => buildS_keys t r T K δ 0 _ _ N' j)
    (fun j => buildS_dith t r T K δ 0 _ _ N' j) (fun j b x hx => stageB_handed ht hk hN' j b hx) hg j
theorem saidT_stage (ht : Ok t) {k N N' : ℕ} (hk : 1 ≤ k) (hN : k - 1 ≤ N) (hN' : k - 1 ≤ N')
    (hg : Goes t (bB t r T K δ N).1 (k - 1)) (j : Party G) :
    said t (bB t r T K δ N).1 (bB t r T K δ N').2 k j = said t (bB t r T K δ (k - 1)).1 (bB t r T K δ (k - 1)).2 k j :=
  saidT_of ht hk _ _ (fun e he => buildS_fst_le t r T K δ 0 _ _ (by omega) hN) (fun j => buildS_keys t r T K δ 0 _ _ N' j)
    (fun j => buildS_dith t r T K δ 0 _ _ N' j) (fun j b x hx => stageB_handed ht hk hN' j b hx) hg j

theorem pastS_read (hu : ∀ j, j ∈ t.parties) (γ : ℕ → Broadcast G) (o : Party G → PartyState G) :
    (pastS (saidC t bareCopy) γ o).read t = (past t γ o).read t := by
  have e2 : saidC t bareCopy γ o 2 = said t γ o 2 := saidC_ne hu (by decide)
  funext n b j s
  simp only [RoundLog.read, pastS, past, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.elim, e2]

theorem pastT_stage (ht : Ok t) {N N' : ℕ} (hN : 3 ≤ N) (hN' : 2 ≤ N') :
    (past t (bB t r T K δ N).1 (bB t r T K δ N').2).read t = (past t (bB t r T K δ 3).1 (bB t r T K δ 2).2).read t := by
  have e2 : said t (bB t r T K δ N).1 (bB t r T K δ N').2 2 = said t (bB t r T K δ 3).1 (bB t r T K δ 2).2 2 := funext fun j =>
    (saidT_stage ht (k := 2) (by omega) (by omega) (by omega) (Wit.goes_low _ (by omega)) j).trans
      (saidT_stage ht (k := 2) (by omega) (by omega) (by omega) (Wit.goes_low _ (by omega)) j).symm
  have e3 : (bB t r T K δ N).1 3 = (bB t r T K δ 3).1 3 := buildS_fst_le t r T K δ 0 _ _ le_rfl hN
  funext n b j s
  simp only [RoundLog.read, past, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim,
    e2, e3]
end MoulinMajority.Packed.Ablation.Game.Cover
