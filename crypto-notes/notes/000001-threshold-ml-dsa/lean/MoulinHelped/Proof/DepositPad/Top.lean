import MoulinHelped.Proof.DepositPad.Field
import MoulinHelped.Proof.DepositPad.Pad
open MoulinMajority MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.DepositPad
open Classical Finset Function Shared.Games Moulin.Proof
open Shared.Gauss (Chal)
variable {G : Setup} {l : Link G} {ts : List ℕ} {c : ℕ → Option Chal}

theorem Wave.live (W : Wave ts c) (p : ℕ → Bool) (h : ∀ τ, p τ ↔ c τ ≠ none) : (List.range 32).filter p = ts.filter (c · ≠ none) :=
  rising_eq W.1 W.2.1 _ _ fun τ => by rw [h]; simpa using W.2.2.1 τ
theorem Wave.kept (W : Wave ts c) (x : Vals) (D : ∀ τ, Decidable (gvOf (ts.filter (c · ≠ none)) x τ ≠ none)) :
    (List.range 32).filter (fun τ => @decide _ (D τ)) = ts.filter (c · ≠ none) :=
  rising_eq W.1 W.2.1 _ _ fun τ => by simp [gvOf, List.idxOf?_eq_none_iff]
theorem tested {live : List ℕ} {x z : Vals} {o o' : OutputShares} (h : Same l (4 * live.length, 8 * #l.task.signers * live.length)
    (sentAcc l.task l.party c live x) o o') (v : Vals) :
    (sentShut l.task l.party c live x z).holds (((sentAcc l.task l.party c live x).body (additiveShares l.task l.party o)).sum + l.owes (.accept (gvOf live x)) + v) ↔
      (sentShut l.task l.party c live x z).holds (((sentAcc l.task l.party c live x).body (additiveShares l.task l.party o')).sum + v) := by
  refine forall₂_congr fun k hk => ?_
  rw [← h.1]
  show _ ↔ (z k).2 + ((if k < _ then _ else 0) + (v k).2) = 0
  rw [if_pos hk.1]; rfl
theorem parts : Parts := fun G l p ts c w x z o W => by
  have acc (e : l.picks = picksOf c) : Same l (4 * (ts.filter (c · ≠ none)).length, 8 * #l.task.signers * (ts.filter (c · ≠ none)).length)
      (sentAcc l.task l.party c (ts.filter (c · ≠ none)) x) o (update o .part (o .part + l.owed)) := by
    refine same_of (n := (4, 8 * #l.task.signers)) (fun τ => MacField.narrow (testGap l.task ((c τ).getD 0) ((gvOf (ts.filter (c · ≠ none)) x τ).getD 0) τ
      (Pi.single Output.part l.owed : OutputShares), 0) + ofQ fun k => (depositOf l.task τ (Pi.single Output.part l.owed : OutputShares) (8 + k)).2) ?_
      (fun τ _ g _ => by rw [shares_part, ← acc_add]; rfl) fun τ _ g _ => by rw [shares_part, ← acc_add]; rfl
    have ch (τ) (m : τ ∈ ts.filter (c · ≠ none)) : (fun e : Fin 256 =>
        (((l.picks.getD (256 * (ts.filter (c · ≠ none)).idxOf τ + e) 0).val : ℤ) + 1) % 3 - 1) = (c τ).getD 0 := funext fun a => by
      rw [e, picks_rows, W.live _ fun _ => decide_eq_true_iff, getD_rows (fun τ => bytesOf ((c τ).getD 0)) (fun _ => List.length_ofFn) 0 a.2 _ m]
      refine read_back (fun e => ?_) a
      rcases h : c τ with _ | b
      exacts [by simp, W.2.2.2 τ b h e]
    unfold Link.owes; dsimp only; rw [W.kept x fun _ => Classical.propDecidable _]
    funext k; unfold byAttempt
    refine Prod.ext ?_ ?_ <;> dsimp only
    all_goals
      generalize hk : (ts.filter (c · ≠ none))[k / _]? = u
      rcases u with _ | τ
      · simp only [Option.elim]
      · simp only [Option.elim]; rw [← ch τ (List.mem_of_getElem? hk)]
  refine ⟨same_of (n := (0, 1536)) (fun _ => 0) ?_ (fun _ _ _ h => nomatch h) fun τ _ g _ => ?_,
    same_of (n := (1, 8)) (fun τ => ofQ fun k => (depositOf l.task τ (Pi.single Output.part l.owed : OutputShares) k).2) ?_
      (fun τ _ g _ => by rw [shares_part, ← gv_add]; rfl) fun τ _ g _ => by rw [shares_part, ← gv_add]; rfl,
    fun e => ⟨acc e, tested (acc e)⟩,
    same_of (n := (1280, 0)) (fun τ => skip (1508, 0) (depositOf l.task τ (Pi.single Output.part l.owed : OutputShares))) ?_
      (fun τ _ g _ => by rw [shares_part, ← shut_add]; rfl) fun _ _ _ h => nomatch h⟩
  · funext k; unfold byAttempt; refine Prod.ext ?_ ?_ <;> dsimp only <;> cases ts[k / _]? <;> rfl
  · rw [shares_part]; simp only [fieldW, imaged, update_of_ne (show Output.nonce τ ≠ Output.part from nofun)]; exact add_zero _
  · unfold Link.owes; dsimp only; rw [W.live (fun b => @decide (c b ≠ none) (Classical.propDecidable _)) fun _ => by simp]
  · unfold Link.owes; dsimp only; rw [W.kept x fun _ => Classical.propDecidable _]

section
variable {t : Task G} {K K' : OutputShares} (off : ∀ x, x ≠ .part → x ≠ .pad → K x = K' x) (hp : cut (size t) (K .part) = cut (size t) (K' .part))
  {τ : ℕ} (hτ : τ < t.attempts)
include hp hτ
theorem term_one {k : ℕ} (hk : k < 2788) : (depositOf t τ K k).1 = (depositOf t τ K' k).1 := by
  have lt : 512 + 2788 * τ + k < (size t).1 := by show _ < 512 + 2788 * t.attempts; omega
  simpa only [cut, if_pos lt, depositOf, skip] using congrArg (fun v : Vals => (v (512 + 2788 * τ + k)).1) hp
theorem term_two {k : ℕ} (hk : k < 8 + 8 * #t.signers) : (depositOf t τ K k).2 = (depositOf t τ K' k).2 := by
  have lt : (8 + 8 * #t.signers) * τ + k < (size t).2 :=
    (Nat.add_lt_add_left hk _).trans_le ((Nat.mul_succ ..).symm.trans_le (Nat.mul_le_mul_left _ hτ))
  simpa only [cut, if_pos lt, depositOf, skip] using congrArg (fun v : Vals => (v ((8 + 8 * #t.signers) * τ + k)).2) hp
include off
theorem gap_same (a : Chal) (gv : Moulin.Fp) : testGap t a gv τ K = testGap t a gv τ K' := by
  have x (k : ℕ) (hk : k < 377) : (ofCoords fun a => (depositOf t τ K (377 * a + k)).1) = ofCoords fun a => (depositOf t τ K' (377 * a + k)).1 :=
    congrArg _ (funext fun a => term_one hp hτ (by have := a.2; omega))
  have y (k : ℕ) (hk : k < 128) : (ofCoords fun a => (K .part (128 * a + k)).1) = ofCoords fun a => (K' .part (128 * a + k)).1 :=
    congrArg _ (funext fun a => by
      have lt : 128 * a.val + k < (size t).1 := by have := a.2; show _ < 512 + 2788 * t.attempts; omega
      simpa only [cut, if_pos lt] using congrArg (fun v : Vals => (v (128 * a.val + k)).1) hp)
  unfold testGap; dsimp only
  rw [off .macKeys nofun nofun, x 256 (by omega), sum_congr rfl fun k m => by rw [x k (by have := mem_range.1 m; omega)],
    sum_congr (s₁ := range 128) rfl fun k m => by rw [y k (mem_range.1 m)],
    sum_congr (s₁ := filter _ _) rfl fun j m => x (257 + j) (by have := mem_range.1 (mem_filter.1 m).1; omega)]
end
theorem body_same {L : List ℕ} {n : ℕ × ℕ} {x : OutputShares → ℕ → Vals} {step own holds} {K K' : OutputShares}
    (h₁ : ∀ τ ∈ L, ∀ g < n.1, (x K τ g).1 = (x K' τ g).1) (h₂ : ∀ τ ∈ L, ∀ g < n.2, (x K τ g).2 = (x K' τ g).2) :
    ((briefSent L n x step own holds : Outgoing G OutputShares).body K).sum = ((briefSent L n x step own holds : Outgoing G OutputShares).body K').sum := by
  funext k; simp only [briefSent, cut]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs with hk <;> try rfl
  exacts [byTry_congr hk h₁, byTry_congr hk h₂]
theorem fields : Fields := fun G l p ts c w x z o y W lt e => by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := parts G l p ts c w x z (ready l.task l.party p o) W
  generalize hK : update (ready l.task l.party p o) .part (ready l.task l.party p o .part + l.owed) = r at h₁ h₂ h₃ h₄
  generalize hK' : ready l.task l.party p (update o .pad y) = r'
  have off (a) (u : a ≠ Output.part) (v : a ≠ Output.pad) : additiveShares l.task l.party r a = additiveShares l.task l.party r' a := by
    rw [← hK, ← hK']; simp [additiveShares, ready, u, v]
  have hp : cut (size l.task) (additiveShares l.task l.party r .part) = cut (size l.task) (additiveShares l.task l.party r' .part) := by
    rw [← hK, ← hK', show y = o .pad + l.owed by rw [e]; abel]
    simp only [additiveShares, ready, if_true, update_self]; rw [cut_term, term_pad]
  have lv (τ) (m : τ ∈ ts.filter (c · ≠ none)) : τ < l.task.attempts := lt τ (List.mem_of_mem_filter m)
  have gd := off .macKeys nofun nofun
  have acc (u : l.picks = picksOf c) := same_trans (o'' := r') (h₃ u).1 (body_same
    (fun τ m g _ => by simp only [fieldAcc, gap_same off hp (lv τ m), macOf, gd, Pi.add_apply, Prod.fst_add, ofQ])
    fun τ m g hg => by
      simp only [fieldAcc, gap_same off hp (lv τ m), macTimes, macOf, gd, Pi.add_apply, Prod.snd_add, ofQ,
        term_two hp (lv τ m) (Nat.add_lt_add_left hg 8)])
  refine ⟨same_trans h₁ (body_same (fun _ _ _ h => nomatch h) fun τ _ g _ => ?_), same_trans h₂ (body_same (fun τ _ g _ => ?_) fun τ m g hg => ?_),
    fun u => ⟨acc u, tested (acc u)⟩, same_trans h₄ (body_same (fun τ m g hg => ?_) fun _ _ _ h => nomatch h)⟩
  · simp only [fieldW, imaged, off (.nonce τ) nofun nofun]
  · simp only [fieldGv, testShare, Pi.add_apply, Prod.fst_add, ofP, ofQ, off (.nonce τ) nofun nofun, off (.cross τ) nofun nofun, off .key nofun nofun,
      off (.noise τ) nofun nofun]
  · simp only [fieldGv, Pi.add_apply, Prod.snd_add, Prod.snd_sub, ofP, ofQ, macOf, gd, term_two hp (lv τ m) (show g < _ by have : g < 8 := hg; omega)]
  · simp only [fieldShut, lifted, macTimes, macOf, gd, Pi.add_apply, Prod.fst_add, skip, off (.nonce τ) nofun nofun, off .key nofun nofun,
      term_one hp (lv τ m) (show 1508 + g < 2788 by have : g < 1280 := hg; omega)]
theorem listed : Listed := fun G l c c' h => by
  have e : (fun b => @decide (c b ≠ none) (Classical.propDecidable _)) = fun b => @decide (c' b ≠ none) (Classical.propDecidable _) :=
    funext fun b => by rw [propext (h b)]
  unfold Link.owes; dsimp only; rw [e]
theorem joined : Joined := fun G f l o m e h => by
  rw [repads G f l m, PMF.mem_support_pure_iff] at h; rw [h, e]
theorem cancels : Cancels := ⟨named, repads, deposits, parts, fields, listed, joined⟩
end MoulinHelped.DepositPad
