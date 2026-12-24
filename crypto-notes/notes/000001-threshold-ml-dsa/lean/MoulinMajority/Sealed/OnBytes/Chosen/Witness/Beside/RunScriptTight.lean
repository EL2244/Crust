import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.StoresPlan
/-! # The run beside a corrupt member: RunScriptTight -/
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open MoulinMajority.Witness.Beside
noncomputable section
namespace MoulinMajority.Beside.ByteMove.Run.Script
open MoulinMajority.ByteMove
open MoulinMajority.ByteMove.Run hiding Early' Fits Has Hit KeyRun Keys Late' Plain Sit Tested Tri all_rounds at' commonOf handOf heard hit_one keyRun_of keyRun_zero listOf listed lvl lvl_next lvl_other lvl_out lvl_self number_inj outOf ownOf padEnd padEnd_inj padEnd_length padEnd_one privateOf seatAt spotAt sumOf tableG tablePrf
open MoulinMajority.ByteMove.Run.Script hiding At Kind ListTight SumTight Tight Wk alike_own at_succ check_at depthOf done_at earlyB early_of entry_out hand_deal keys_alike lateB late_of listOf_eq list_one list_zero next_eq out_eq plainOf plain_of stage_at sumForm sumOf_eq tight_at van_padded walk_at wholeB whole_early whole_late widths wk_bind wk_fitted wk_keying wk_listing wk_require wk_spread
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Linking.Empty
open MoulinMajority.ByteBlame.Road (reach_deep)
variable {t : Task Tri} {i j : Sit} {γ : List (Got Tri)} {F : List (Field Tri)}
def Kind (t : Task Tri) : Prop := t = .keygen 0 ∨ ∃ key : KeyInfo, key.committee = 0 ∧ t = .batch univ key 4
theorem Kind.old (k : Kind t) : t.parties = univ := by rcases k with rfl | ⟨_, _, rfl⟩; exacts [trio_on_zero, rfl]
theorem Kind.new (k : Kind t) : t.receivers = ∅ := by rcases k with rfl | ⟨_, _, rfl⟩ <;> rfl
theorem Kind.k (k : Kind t) : t.slots = 0 := by rcases k with rfl | ⟨_, _, rfl⟩ <;> rfl
theorem Kind.f (k : Kind t) : t.f = 1 := by rcases k with rfl | ⟨_, _, rfl⟩ <;> simp [Task.f, Setup.f, trio]
theorem Kind.olds (k : Kind t) (j : Sit) : j ∈ t.partyList := by simp [Task.partyList, k.old]
theorem Kind.dealers_eq (k : Kind t) : t.dealers = t.partyList := by
  have : t.dealers = t.partyList.take (2 * t.f + 1) := by rcases k with rfl | ⟨_, _, rfl⟩ <;> rfl
  rw [this, k.f]; exact List.take_of_length_le (by simp [Task.partyList, k.old]; rfl)
theorem Kind.dealers (k : Kind t) (j : Sit) : j ∈ t.dealers := k.dealers_eq ▸ k.olds j
theorem Kind.all (k : Kind t) : t.dealers.toFinset = univ := eq_univ_iff_forall.2 fun j => List.mem_toFinset.2 (k.dealers j)
theorem Kind.ok (k : Kind t) : t.Ok := by
  rcases k with rfl | ⟨key, h, rfl⟩
  · exact ⟨subset_rfl, by rw [Kind.old (.inl rfl)]; exact ⟨⟨0, by decide⟩, mem_univ _⟩, by rw [Kind.old (.inl rfl)]; exact le_of_eq (card_fin 3).symm, trivial⟩
  · exact ⟨by show univ ⊆ Tri.members key.committee; rw [h, trio_on_zero], ⟨⟨0, by decide⟩, mem_univ _⟩, le_of_eq (card_fin 3).symm, le_rfl, by decide, dvd_rfl, Or.inl ⟨rfl, rfl⟩⟩
def sumForm (F : List (Field Tri)) : Option (List Sit × Form) := F.findSome? fun | .sum s f => some (s, f) | _ => none
def SumTight (F : List (Field Tri)) (b : Message Tri) : Prop := (sumForm F).elim (b.sum = 0) fun x => x.1.toFinset = univ ∧ Van (Form.span x.2) b.sum
def ListTight (t : Task Tri) (j : Sit) (F : List (Field Tri)) (b : Message Tri) : Prop :=
  (listed t F j).elim (b.entry j = 0) fun f => Van (Form.span (f.entry t j)) (b.entry j)
theorem sumOf_eq {b : Sit → Message Tri} (h : ∀ j, SumTight F (b j)) : sumOf F b = ∑ j, (b j).sum := by
  have e : sumOf F b = (sumForm F).elim 0 fun x => cut (Form.span x.2) (∑ j ∈ x.1.toFinset, (b j).sum) := by
    unfold sumOf sumForm; clear h
    induction F with
    | nil => rfl
    | cons f F ih => cases f <;> first | rfl | exact ih
  rw [e]; unfold SumTight at h
  rcases u : sumForm F with _ | x <;> simp only [u, Option.elim] at h ⊢
  · simp [h]
  · rw [(h ⟨0, by decide⟩).1]
    exact (Van.cut fun n => ⟨fun a => by simp [Finset.sum_apply, Prod.fst_sum, fun j => ((h j).2 n).1 a],
      fun a => by simp [Finset.sum_apply, Prod.snd_sum, fun j => ((h j).2 n).2 a]⟩).symm
theorem listOf_eq {b : Sit → Message Tri} (h : ListTight t j F (b j)) : listOf t F b j = (b j).entry j := by
  unfold listOf; unfold ListTight at h
  rcases u : listed t F j with _ | f <;> simp only [u, Option.elim] at h ⊢
  exacts [h.symm, h.cut.symm]
theorem list_zero {b : Message Tri} (h : b.entry j = 0) : ListTight t j F b := by
  unfold ListTight; cases listed t F j
  exacts [h, h ▸ van_zero _]
theorem list_one {b : Message Tri} {f : Field Tri} (u : f matches .list _ ∨ f matches .echo ..) (e : F = [f]) (m : j ∈ f.senders t)
    (h : Van (Form.span (f.entry t j)) (b.entry j)) : ListTight t j F b := by
  have : listed t F j = some f := by rw [e, listed, List.find?_cons_of_pos (by simpa using ⟨u, m⟩)]
  unfold ListTight; rw [this]; exact h
def At (d : ℕ) (w : ℕ → ℕ) : Stage Tri → ℕ → Prop
  | .first, n => n = 0 | .deal, n => n = 1 | .squares, n => n = 2
  | .shows _ _ c _, n => 3 ≤ n ∧ n < 3 + d ∧ c.length ≤ w (n - 3)
  | .c1 _, n => n = d + 3 | .c2 .., n => n = d + 4 | .c3 .., n => n = d + 5 | .c4 .., n => n = d + 6 | .c5 .., n => n = d + 7
  | .c6 .., n => n = d + 8 | .lock .., n => n = d + 9
theorem check_at {P : Plan} {d w out r L} {γ : List (Got Tri)} {σ} (h : P.checkStage t out r L γ = some (.inl σ)) : At d w σ (d + 3 + γ.length) := by
  rcases γ with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, _ | ⟨g₄, _ | ⟨g₅, γ⟩⟩⟩⟩⟩⟩
  all_goals simp only [Plan.checkStage] at h
  · cases h; rfl
  all_goals
    rcases e₀ : t.coinOf g₀ with _ | r₀ <;> rw [e₀] at h <;> simp only [Option.elim_none, Option.elim_some] at h
    · cases h
  · cases h; rfl
  · cases h; rfl
  all_goals
    rcases e₂ : t.coinOf g₂ with _ | r₂ <;> rw [e₂] at h <;> simp only [Option.elim_none, Option.elim_some] at h
    · cases h
  · cases h; rfl
  · cases h; rfl
  all_goals
    rcases e₄ : t.coinOf g₄ with _ | r₄ <;> rw [e₄] at h <;> simp only [Option.elim_none, Option.elim_some] at h
    · cases h
  · split_ifs at h; cases h; rfl
  · rcases e₅ : fit Tri.point t.dealers.toFinset t.f fun j => skip (8, 16) (g₅.2 j) with _ | v <;> rw [e₅] at h <;>
      simp only [Option.elim_none, Option.elim_some] at h <;> split_ifs at h <;> cases h
    subst_vars; rfl
def depthOf (t : Task Tri) : ℕ := passAt t - 10
def widths : Task Tri → ℕ → ℕ | .keygen _ => makeSizes | _ => fun j => sizes j * 4
theorem stage_at (k : Kind t) {σ} (st : t.plan.stage t γ = some (.inl σ)) : At (depthOf t) (widths t) σ γ.length := by
  have deep : ∀ e live, Deep Short (t.plan.program e live) (depthOf t) ∧ Wide (t.plan.program e live) (widths t) := by
    rcases k with rfl | ⟨_, _, rfl⟩
    exacts [fun _ _ => ⟨deep_making .., wide_making ..⟩, fun _ _ => ⟨deep_batching _ _ _ le_rfl _, wide_batching _ _ _ le_rfl _⟩]
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩
  · cases st; rfl
  · cases st; rfl
  · simp only [Plan.stage, k.new, if_true, Plan.engineStage] at st; cases st; rfl
  simp only [Plan.stage, k.new, if_true, Plan.engineStage] at st
  split_ifs at st
  split at st
  · cases st
  · rename_i c cur _ e'
    cases st
    obtain ⟨a, a'⟩ := reach_wide (deep _ _).1 (deep _ _).2 e'
    exact ⟨by simp, by simp; omega, a⟩
  · rename_i out seen γ' e'
    have := reach_deep (deep _ _).1 e'
    rw [show (g₁ :: g₂ :: g₃ :: γ).length = depthOf t + 3 + γ'.length by simp; omega]
    exact check_at st
theorem van_padded (o : PartyState Tri) (a n m : ℕ) (x) (h : n ≤ m) : Van (Form.span [(false, m)]) (o.padded t j a n x) := (van_cut (n, 0) _).mono h le_rfl
theorem tight_at (k : Kind t) {m f} (e : (t.plan.party t j).after γ = .send m f) (o) : γ.length < passAt t ∧ m.spread = false ∧
    SumTight (at' t γ.length) (m.body o) ∧ ListTight t j (at' t γ.length) (m.body o) ∧ ∀ i, (m.body o).entry i = (m.body o).entry j := by
  obtain ⟨σ, st, rfl⟩ := (member_fly k.k).1 ⟨f, e⟩
  have a := stage_at k st
  have all := k.all; have d := k.dealers j; have d' : j ∈ t.dealers.toFinset := List.mem_toFinset.2 d
  have pa : passAt t = depthOf t + 10 := by rcases k with rfl | ⟨_, _, rfl⟩ <;> rfl
  have ck (n) (u : n < 7) : at' t (depthOf t + 3 + n) = (checkRounds t).getD n [] := by
    rcases k with rfl | ⟨_, _, rfl⟩ <;> interval_cases n <;> rfl
  refine ⟨by cases σ <;> simp only [At] at a <;> omega, sentAt_spread .., ?_⟩
  cases σ with
  | first => rw [show γ.length = 0 from a]; exact ⟨by rcases k with rfl | ⟨_, _, rfl⟩ <;> rfl, list_zero rfl, fun _ => rfl⟩
  | deal => rw [show γ.length = 1 from a]; exact ⟨by rcases k with rfl | ⟨_, _, rfl⟩ <;> rfl, list_zero rfl, fun _ => rfl⟩
  | squares =>
    rw [show γ.length = 2 from a]
    exact ⟨by rcases k with rfl | ⟨_, _, rfl⟩ <;> exact ⟨all, van_padded o _ _ _ _ le_rfl⟩, list_zero rfl, fun _ => rfl⟩
  | shows r first c cur =>
    obtain ⟨a1, a2, a3⟩ := a
    have z (i) : ((t.plan.sentAt t j (γ.length + 1) (.shows r first c cur)).body o).entry i = 0 := by
      simp only [Plan.sentAt]; split_ifs <;> rfl
    refine ⟨?_, list_zero (z j), fun i => (z i).trans (z j).symm⟩
    have len : (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1 : List (List (Affine × Affine) × Affine)).length ≤
        widths t (γ.length - 3) := (List.length_zipWith.trans_le (min_le_left ..)).trans a3
    generalize γ.length = n at *
    rcases k with rfl | ⟨_, _, rfl⟩
    · have a2 : n < 16 := a2
      interval_cases n <;> exact ⟨all, van_padded o _ _ _ _ len⟩
    · have a2 : n < 10 := a2
      interval_cases n <;> exact ⟨all, van_padded o _ _ _ _ len⟩
  | c1 =>
    rw [show γ.length = depthOf t + 3 + 0 from a, ck 0 (by omega)]
    exact ⟨rfl, list_one (f := .list _) (.inl rfl) rfl d (by show Van _ (if _ then _ else _); rw [if_pos d']; exact van_narrow _), fun _ => rfl⟩
  | c3 =>
    rw [show γ.length = depthOf t + 3 + 2 from a, ck 2 (by omega)]
    exact ⟨rfl, list_one (f := .list _) (.inl rfl) rfl d (by show Van _ (if _ then _ else _); rw [if_pos d']; exact van_narrow0 _), fun _ => rfl⟩
  | c5 =>
    rw [show γ.length = depthOf t + 3 + 4 from a, ck 4 (by omega)]
    exact ⟨rfl, list_one (f := .list _) (.inl rfl) rfl d (by show Van _ (if _ then _ else _); rw [if_pos d']; exact van_narrow0 _), fun _ => rfl⟩
  | c2 =>
    rw [show γ.length = depthOf t + 3 + 1 from a, ck 1 (by omega)]
    exact ⟨⟨all, van_padded o _ _ _ _ (by show 16 * (_ : ℕ) - 16 ≤ 16 * _ - 16; exact le_rfl)⟩, list_zero rfl, fun _ => rfl⟩
  | c4 =>
    rw [show γ.length = depthOf t + 3 + 3 from a, ck 3 (by omega)]
    exact ⟨⟨all, van_padded o _ _ _ _ (by show 16 * (Plan.k2 _ + 1) - 16 ≤ 16 * Plan.k2 _; omega)⟩, list_zero rfl, fun _ => rfl⟩
  | c6 =>
    rw [show γ.length = depthOf t + 3 + 5 from a, ck 5 (by omega)]
    refine ⟨rfl, list_one (f := .echo _ _ _ _ _) (.inr rfl) rfl (k.olds j) ?_, fun _ => rfl⟩
    show Van (Form.span (_ ++ if j ∈ (if t.slots = 0 then t.dealers else Packed.holders t true) then _ else _))
      (if j ∈ t.parties then cat _ _ (if _ then _ else _) else _)
    rw [if_pos k.k, if_pos d, if_pos (k.old ▸ mem_univ j), if_pos d']
    exact van_cat (n := (8, 16)) (van_cut (32, 0) _)
  | lock =>
    rw [show γ.length = depthOf t + 3 + 6 from a, ck 6 (by omega)]
    exact ⟨rfl, list_zero rfl, fun _ => rfl⟩
theorem done_at (k : Kind t) {κ} (e : (t.plan.party t j).after γ = .done κ) : passAt t ≤ γ.length := by
  obtain ⟨n, echo, lt, st⟩ := stage_done ((member_done k.k).1 e)
  have a : (γ.take n).length = depthOf t + 9 := stage_at k st
  have pa : passAt t = depthOf t + 10 := by rcases k with rfl | ⟨_, _, rfl⟩ <;> rfl
  rw [List.length_take] at a; omega
end MoulinMajority.Beside.ByteMove.Run.Script
