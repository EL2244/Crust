import MoulinMajority.Witness.Packed.Calm2
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair}

variable (t rH T δ) in
structure Alike (Vw : ℕ → View G) : Prop where
  r : ∀ n, (Vw n).broadcast = γOf t rH T (dithOf t δ) (n + 1)
  named : ∀ n j, ((Vw n).priv j).named = fun _ => none
  bad : ∀ n j, ((Vw n).priv j).spoiled = ∅
  handed : ∀ n, 1 ≤ n → ∀ b j, ((Vw n).priv j).received b j = due t (γOf t rH T (dithOf t δ)) (oOf t rH T (dithOf t δ)) (n + 1) b j

variable {Vw : ℕ → View G}

theorem Alike.honest (hA : Alike t rH T δ Vw) : HonestViews Vw := ⟨hA.bad, fun n j i _ => by rw [hA.named]⟩

theorem Alike.lk (hA : Alike t rH T δ Vw) (n : ℕ) : LK Vw n = LK (vw t rH T δ) n := by
  unfold LK; congr 1; funext m; rw [hA.r]; rfl

theorem Alike.dk (hA : Alike t rH T δ Vw) (n : ℕ) : DK t Vw n = DK t (vw t rH T δ) n := by
  unfold DK; rw [hA.lk]

theorem runA_named (hA : Alike t rH T δ Vw) (n : ℕ) (j : Party G) : (runK t T δ Vw n j).own.1.named = fun _ => none := by
  induction n with
  | zero => simp only [runK]; split <;> rfl
  | succ n ih =>
    rw [runK_own_succ]; simp only [heard]
    split_ifs
    · rw [hA.named]; funext i; split_ifs <;> rfl
    · exact ih

theorem runA_handed (hA : Alike t rH T δ Vw) (ht : Ok t) {n : ℕ} (hn : n ≤ 17)
    (hg : Goes t (γOf t rH T (dithOf t δ)) (n - 1)) (j : Party G) (b : Bool) :
    (runK t T δ Vw n j).own.1.received b j = ((build t rH T (dithOf t δ) n).2 j).received b j := by
  induction n with
  | zero => simp only [runK]; split <;> rfl
  | succ n ih =>
    have e1 : (runK t T δ Vw (n + 1) j).own.1.received = t.receives n (runK t T δ Vw n j).own.1.received ((Vw n).priv j).received := by
      rw [runK_own_succ]
      have hd := runK_dg t T δ Vw n j
      have hl : (runK t T δ Vw n j).transcript.past.length = n := by rw [hd]; simp [DK, LK_length]
      show (runK t T δ Vw n j).transcript.task.receives _ _ _ = _
      rw [hl, hd]; rfl
    have ih' := ih (by omega) (hg.mono (by omega))
    rw [e1]
    show _ = t.receives (n + 1 - 1) _ _ b j
    rw [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [Task.hands_zero, Task.hands_zero]; exact ih'
    · funext x
      simp only [Task.receives, if_neg ht.packed]
      split_ifs
      · rw [hA.handed n (by omega), due_stage ht causal (by omega) hn (by simpa using hg) b j, Nat.add_sub_cancel]
        rfl
      · exact congrFun ih' x

theorem runA_dith {n : ℕ} (hn : 2 ≤ n) (j : Party G) : (runK t T δ Vw n j).own.2 = dithOf t δ j := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : (runK t T δ Vw 1 j).own.2 = 0 := by
      rw [runK_own_succ]; simp only [heard, dithAfter, runK_dg, DK, List.length_reverse, LK_length]
      rw [if_neg (by omega)]; simp only [runK]; split <;> rfl
    rw [runK_own_succ]
    simp only [heard, dithAfter, runK_dg, DK, List.length_reverse, LK_length, runK_seat, dithOf, true_and, h1]
  | succ n hn ih =>
    rw [runK_own_succ]; simp only [heard, dithAfter, runK_dg, DK, List.length_reverse, LK_length]
    rw [if_neg (by omega), ih]

theorem ownA_keys (hA : Alike t rH T δ Vw) {n : ℕ} {j : Party G} (hj : j ∉ G.corrupt) :
    (ownT T (runK t T δ Vw n j)).streams = (own₀ T (dithOf t δ) j).streams := by
  funext i
  simp only [ownT, runA_named hA, Option.getD_none, runK_seat, own₀, honestT]
  by_cases hi : i ∈ G.corrupt
  · simp [hi, hj]; rfl
  · simp [hi, hj]

theorem bodyA_runK (hA : Alike t rH T δ Vw) (ht : Ok t) {n : ℕ} (hn : n + 1 ≤ 17)
    (hg : Goes t (γOf t rH T (dithOf t δ)) n) {j : Party G} (hj : j ∉ G.corrupt) :
    (sentAt t (γOf t rH T (dithOf t δ)) j (n + 1)).body (ownT T (runK t T δ Vw n j)) =
      said t (build t rH T (dithOf t δ) n).1 (build t rH T (dithOf t δ) n).2 (n + 1) j := by
  have hγ : ∀ e < n + 1, γOf t rH T (dithOf t δ) e = (build t rH T (dithOf t δ) n).1 e :=
    fun e he => build_fst_le t rH T _ (by omega) (by omega)
  unfold said
  rw [sentAt_congr j hγ]
  refine causal G t ht _ j (n + 1) _ _ ?_ ?_ (fun h3 => ?_) (fun b x hx => ?_)
  · exact (goes_congr fun e he => hγ e (by omega)).1 (by simpa using hg)
  · rw [ownA_keys hA hj, build_keys]
  · show (runK t T δ _ n j).own.2 = _
    rw [runA_dith (by omega), build_dith]
  · show (runK t T δ _ n j).own.1.received b j x = _
    rw [runA_handed hA ht (by omega) (hg.mono (by omega))]

theorem afterA (hA : Alike t rH T δ Vw) (j : Party G) (n : ℕ) : Witness.after t j (LK Vw n) = Witness.after t j (LK (vw t rH T δ) n) := by
  rw [hA.lk]

theorem calmA (hA : Alike t rH T δ Vw) (ht : Ok t) (h : HubOk rH) (hg : Goes t (γOf t rH T (dithOf t δ)) 17) :
    CalmK t T δ Vw 18 := by
  have hfl : ∀ n < 18, ∀ j m k, Witness.after t j (LK Vw n) = .send m k → m = sentAt t (γOf t rH T (dithOf t δ)) j (n + 1) :=
    fun n hn j m k hm => by
      obtain ⟨k', hk'⟩ := after_runK ht h hn (hg.mono (by omega)) j
      rw [afterA hA, hk'] at hm; exact (PartySteps.send.inj hm).1.symm
  refine ⟨fun n hn j hj => ?_, fun n hn i hi j hj mi ki mj kj hmi hmj hie => ?_, fun n hn i hi m k hm _ j' => ?_⟩
  · obtain ⟨k, hk⟩ := after_runK ht h hn (hg.mono (by omega)) j
    exact ⟨_, k, by rw [afterA hA]; exact hk, Wit.sentAt_spread _ _ _, Wit.sentAt_echo_sub _ (mem_sdiff.1 hj).1 _⟩
  · rw [hfl n hn i mi ki hmi]; rw [hfl n hn j mj kj hmj, sentAt_echo] at hie
    rw [sentAt_echo]
    split_ifs at hie ⊢ with hc
    · exact mem_echo i (mem_sdiff.1 hi).1
    · exact absurd hie (notMem_empty _)
  · rw [hfl n hn i m k hm]
    rcases (show n + 1 ≤ 17 ∨ n = 17 by omega) with hn' | rfl
    · rw [Wit.sentAt_entry _ i _ _ j' i, bodyA_runK hA ht hn' (hg.mono (by omega)) (mem_sdiff.1 hi).2, hA.r]
      show _ = (γOf t rH T (dithOf t δ) (n + 1)).list i
      rw [γOf, build_fst_le t rH T _ (m := n + 1) (n := n + 1) le_rfl (by omega), build_fst_new]
      rfl
    · rw [sentAt_lock le_rfl, hA.r]
      show 0 = (γOf t rH T (dithOf t δ) 18).list i
      rw [γOf, build_other 17 18 (by omega), h.late]; rfl
end MoulinMajority.Packed.CoordinatorWitness.Run
