import KeyMoves.Proof.SignerRuledHosts

/-! # From the true vaults to the signers with rules, until a coin is guessed -/
noncomputable section
namespace ManyBooks
open Common Common.KeyOnly Common.Ladder Function Classical MoulinTables MoulinTables.Ruled
open KeyMoves (Crew CrewCalls VaultCalls Books aroundAll gameMany)
open scoped ENNReal
variable {ι : Type} {s : ι → Crew} {α : Type} {g : Bytes → Out} {key : Key} {N : Counts} {p : Profile}

abbrev Records (s : ι → Crew) := (i : ι) → St (s i).p × (Name → Toss)
def vaultOf (u : St p × (Name → Toss)) : Vault p := { u.1.vault with shifts := u.1.seen.shifts, coins := u.2 }
def keptOf (u : St p × (Name → Toss)) : Option (Seen₃ p × Vault p) := some (u.1.seen, { u.1.vault with coins := u.2 })
variable (s g key N) in
/-- The signer for all working keys in its game, under the function `g`. -/
def signerAll (x : Bytes ⊕ VaultCalls s) (z : (Kept s × ℕ × ℕ) × List Bytes) : PMF (Rep s x × (Kept s × ℕ × ℕ) × List Bytes) :=
  fixed (V := fun _ => Out) g (hostAll (ruledAll s N) N.caps key x z)
theorem signerAll_inr (i : ι) (x : Ask (s i).p) (K : Kept s) {a n : ℕ} (log) (ha : (commits s ⟨i, x⟩).toNat ≤ a) (hn : 1 ≤ n) :
    signerAll s g key N (.inr ⟨i, x⟩) ((K, a, n), log) =
      (signer g key N x (K i, log)).map fun r => (r.1, (update K i r.2.1, a - (commits s ⟨i, x⟩).toNat, n - 1), r.2.2) := by
  show fixed (V := fun _ => Out) g (_ <$> Prog.serve _ (stepAll s N key ⟨i, x⟩ (K, a, n)) log) =
    (fixed (V := fun _ => Out) g (_ <$> Prog.serve _ (ruledStep N key x (K i)) log)).map _
  rw [stepAll, if_pos ⟨ha, hn⟩, serve_map, fixed_map, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
  rfl
theorem signer_complete (good : GoodKey key) {l : Listing p} {u : St p × (Name → Toss)} (go : u.1.Goes N (.complete l))
    (hit : ¬ u.1.seen.Guessed (u.2 l.coin) l) (log : List Bytes) (room : log.length + 16 ≤ 16 * N.calls) :
    signer g key N (.complete l) (keptOf u, log) = (fill g key.pub u.1.seen.shifts (u.2 l.coin) l l.positions 0).map fun o =>
      (u.2 l.coin, some (u.1.seen.note (.complete l) (u.2 l.coin) o, { u.1.vault with coins := u.2 }), List.replicate l.positions.length l.msg ++ log) := by
  have len := go.2.1.2.2.1
  show fixed (V := fun _ => Out) g (_ <$> Prog.serve _ (ruledStep N key (.complete l) (some _)) log) = _
  unfold ruledStep; dsimp only
  have o : fixed (V := fun _ => Out) g ((openSteps key.1.2 l l.positions).serve (answerAll N.caps key.pub.pk) log) = _ :=
    fixed_open g key.pub N.caps rfl (κ := u.2 l.coin) (T := u.1.seen.shifts) l.positions 0 log
      (fun j => by_contra fun e => hit ⟨j, e⟩) (by show _ ≤ 16 * N.calls; omega)
  rw [if_pos ⟨good, go.2⟩, if_neg hit, serve_map, fixed_map, fixed_map, o, PMF.map_comp, PMF.map_comp]
  rfl

theorem real_all (good : GoodKey key) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) {ψ : α × (Kept s × ℕ × ℕ) × List Bytes → ℝ≥0∞} {T : α → Records s → Prop}
    (last : ∀ a u c log, T a u → (∀ i, ¬ (u i).1.lost) → (∀ x ∈ log, ∃ i, x ∈ (u i).1.log) → φ a ≤ ψ (a, (fun i => keptOf (u i), c), log))
    (c : CodeAll s α) (u : Records s) (a n n' : ℕ) (log : List Bytes) (keep : KeepsAll N.tries g key.pub c (fun i => (u i).1.seen) a)
    (hc : Law.Calls (!Sum.isLeft ·) c n) (room : ∀ i, (u i).1.seen.calls + n < N.calls) (alive : ∀ i, ¬ (u i).1.lost) (le : n ≤ n')
    (short : log.length + 16 * n ≤ 16 * N.calls) (sub : ∀ x ∈ log, ∃ i, x ∈ (u i).1.log)
    (tie : ∀ r ∈ (lawWith (side g fun _ => eager g key N) c u).support, T r.1 r.2) :
    mean (lawWith (side g fun _ => Vault.answer key) c fun i => vaultOf (u i)) (φ ·.1) ≤
      mean (lawWith (signerAll s g key N) c ((fun i => keptOf (u i), a, n'), log)) ψ +
      mean (lawWith (side g fun _ => eager g key N) c u) fun r => ind (∃ i, (r.2 i).1.hit) := by
  induction c generalizing u a n n' log with
  | ret b =>
    simp only [lawWith, mean_pure]
    exact (last _ _ _ _ (tie (b, u) (mem_lawWith_pure.2 rfl)) alive sub).trans le_self_add
  | draw q k ih =>
    simp only [lawWith, mean_bind, ← mean_add]
    exact mean_mono _ fun b hb => ih b u a n n' log (keep b) (hc b hb) room alive le short sub fun r hr =>
      tie r ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, hr⟩)
  | ask x k ih =>
    rcases x with x | ⟨i, x⟩
    · have e (z) : signerAll s g key N (.inl x) z = .pure (g x, z) := rfl
      simp only [lawWith, mean_bind, side, e, mean_pure]
      exact ih _ u a n n' log keep (hc.2 _) room alive le short sub fun r hr =>
        tie r ((PMF.mem_support_bind_iff ..).2 ⟨(g x, u), (PMF.mem_support_pure_iff ..).2 rfl, hr⟩)
    have one : 1 ≤ n := hc.1
    have go : (u i).1.Goes N x := ⟨alive i, keep.1, by have := room i; omega⟩
    have next (y : x.Reply) (v : St (s i).p × (Name → Toss)) (o : MoulinTables.Drawn) (new : List Bytes) (mem : (y, v) ∈ (eager g key N x (u i)).support)
        (seen : v.1.seen = (u i).1.seen.note x.use (x.up y) o) (gives : (u i).1.seen.Gives g key.pub x y o) (ok : ¬ v.1.lost)
        (grown : v.1.log = new ++ (u i).1.log) (few : new.length ≤ 16) :
        mean (lawWith (side g fun _ => Vault.answer key) (k y) (update (fun j => vaultOf (u j)) i (vaultOf v))) (φ ·.1) ≤
          mean (lawWith (signerAll s g key N) (k y) ((update (fun j => keptOf (u j)) i (keptOf v), a - (commits s ⟨i, x⟩).toNat, n' - 1), new ++ log)) ψ +
          mean (lawWith (side g fun _ => eager g key N) (k y) (update u i v)) fun r => ind (∃ j, (r.2 j).1.hit) := by
      have up {β : ι → Type} (f : (j : ι) → St (s j).p × (Name → Toss) → β j) : update (fun j => f j (u j)) i (f i v) = fun j => f j (update u i v j) :=
        funext fun j => (apply_update f u i v j).symm
      rw [up fun _ => vaultOf, up fun _ => keptOf]
      refine ih y _ _ (n - 1) _ _ ?_ (hc.2 _) (fun j => ?_) (fun j => ?_) (by omega) (by rw [List.length_append]; omega) (fun m hm => ?_) fun r hr =>
        tie r ((PMF.mem_support_bind_iff ..).2 ⟨(y, update u i v), (PMF.mem_support_map_iff ..).2 ⟨_, mem, rfl⟩, hr⟩)
      · rw [← up fun _ v => v.1.seen, seen]; exact keep.2.2 y o gives
      · have := room j
        by_cases e : j = i
        · subst e; rw [update_self, seen]; show (u j).1.seen.calls + 1 + _ < _; omega
        · rw [update_of_ne e]; omega
      · by_cases e : j = i
        · subst e; rwa [update_self]
        · rw [update_of_ne e]; exact alive j
      · rcases List.mem_append.1 hm with hm | hm
        · exact ⟨i, by rw [update_self, grown]; exact List.mem_append_left _ hm⟩
        · obtain ⟨j, hj⟩ := sub m hm
          refine ⟨j, ?_⟩
          by_cases e : j = i
          · subst e; rw [update_self, grown]; exact List.mem_append_right _ hj
          · rwa [update_of_ne e]
    by_cases pl : Plain x
    · simp only [lawWith, mean_bind, side, mean_map, signerAll_inr i x _ _ keep.2.1 (one.trans le)]
      rw [vaultOf, keptOf, eager_plain pl go, answer_plain pl, signer_other good (by rintro l rfl; exact pl) go.2, plain_coins pl]
      simp only [mean_map, ← mean_add]
      refine mean_mono _ fun r hr => ?_
      obtain ⟨e, -, b, -, d, -⟩ := other_mem pl hr
      exact next r.1 (r.2, (u i).2) [] [] (by rw [eager_plain pl go]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩) e (other_gives pl hr)
        (b ▸ alive i) d (Nat.zero_le _)
    cases x
    case coin j =>
      simp only [lawWith, mean_bind, side, mean_map, signerAll_inr i _ _ _ keep.2.1 (one.trans le)]
      rw [vaultOf, keptOf, eager_coin go, signer_other good (by rintro l ⟨⟩) go.2]
      simp only [plainAnswer, Vault.answer, bind, pure, PMF.monad_map_eq_map, mean_map, mean_bind, mean_pure, ← mean_add]
      exact mean_mono _ fun κ hκ => next () ((u i).1.made j, update (u i).2 j κ) [] []
        (by rw [eager_coin go]; exact (PMF.mem_support_map_iff ..).2 ⟨κ, hκ, rfl⟩) rfl trivial (alive i) rfl (Nat.zero_le _)
    case complete l =>
      simp only [lawWith, mean_bind, side, mean_map, signerAll_inr i _ _ _ keep.2.1 (one.trans le)]
      rw [eager_complete go, St.closing, mean_map, mean_map]
      by_cases hit : (u i).1.seen.Guessed ((u i).2 l.coin) l
      · refine (mean_le_one _ fun _ => mean_le_one _ fun r => hφ _).trans (le_add_left (le_mean _ fun o _ => (hit_sure _ _ ⟨i, ?_⟩).ge))
        rw [update_self]; exact .inr hit
      rw [signer_complete good go hit log (by omega), mean_map]
      simp only [Vault.answer, pure, mean_pure, update_eq_self]
      rw [side_early φ _ _ i ((u i).2 l.coin) l l.positions, ← mean_add]
      refine mean_mono _ fun o ho => le_trans (le_of_eq ?_) (next _ ((u i).1.done l ((u i).2 l.coin) o, (u i).2) o _ ?_ rfl ?_ (alive i) rfl
        (by rw [List.length_replicate]; exact go.2.1.2.2.1))
      · have : ((u i).1.done l ((u i).2 l.coin) o).seen.shifts = laidOn (u i).1.seen.shifts ((u i).2 l.coin) l 0 o := funext fun z => by
          simp only [laidOn, Nat.zero_le, and_true, Nat.sub_zero]; rfl
        simp only [vaultOf, this]; rfl
      · rw [eager_complete go]
        exact (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩, rfl⟩
      · simpa only [Seen.Gives, zero_add, vaultOf] using fill_mem g key.pub _ _ o ho
    all_goals exact (pl trivial).elim

end ManyBooks
