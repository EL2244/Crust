import MoulinMajority.Sealed.Adaptive.Moves.Witness.Script
import MoulinMajority.Proof.CallFlowLists
import MoulinMajority.Witness.OnBytes.RunScriptWide
import MoulinMajority.Witness.Runs.HandsFrom
/-! # The messages of a key generation before the commit point fit their forms -/
noncomputable section
namespace MoulinMajority.Witness.KeyRuns.Born
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Linking.Empty
open MoulinMajority.ByteBlame.Road (reach_deep)
open MoulinMajority.ByteMove.Run.Script (makeSizes wide_making)
variable {G : Setup} {t : Task G} {i j : Party G} {γ : List (Got G)} {F : List (Field G)}

def Kind (t : Task G) : Prop := t = .keygen 0
theorem Kind.new (k : Kind t) : t.receivers = ∅ := by subst k; rfl
theorem Kind.k (k : Kind t) : t.slots = 0 := by subst k; rfl
theorem Kind.tries (k : Kind t) : t.attempts = 0 := by subst k; rfl
theorem olds (j : Party G) : j ∈ t.partyList ↔ j ∈ t.parties := by simp [Task.partyList]
theorem Kind.act (k : Kind t) : KeyRuns.act t = t.parties := by rw [KeyRuns.act, k.new, union_empty]

def sumForm (F : List (Field G)) : Option (List (Party G) × Form) := F.findSome? fun | .sum s f => some (s, f) | _ => none
def SumTight (t : Task G) (j : Party G) (F : List (Field G)) (b : Message G) : Prop := (sumForm F).elim (b.sum = 0) fun x =>
  (t.dealers.toFinset ⊆ x.1.toFinset ∧ x.1.toFinset ⊆ t.parties ∧ (j ∈ x.1.toFinset → j ∉ t.dealers.toFinset → b.sum = 0)) ∧ Van (Form.span x.2) b.sum
def ListTight (t : Task G) (j : Party G) (F : List (Field G)) (b : Message G) : Prop :=
  (KeyRuns.listed t F j).elim (b.entry j = 0) fun f => Van (Form.span (f.entry t j)) (b.entry j)
theorem by_dealers {b : Message G} : t.dealers.toFinset ⊆ t.dealers.toFinset ∧ t.dealers.toFinset ⊆ t.parties ∧ (j ∈ t.dealers.toFinset → j ∉ t.dealers.toFinset → b.sum = 0) :=
  ⟨subset_rfl, dealers_subset t, fun u v => (v u).elim⟩
theorem sumOf_eq {b : Party G → Message G} (ne : t.parties.Nonempty) (h : ∀ j ∈ t.parties, SumTight t j F (b j)) : sumOf F b = ∑ j ∈ t.dealers.toFinset, (b j).sum := by
  have e : sumOf F b = (sumForm F).elim 0 fun x => cut (Form.span x.2) (∑ j ∈ x.1.toFinset, (b j).sum) := by
    unfold sumOf sumForm; clear h
    induction F with
    | nil => rfl
    | cons f F ih => cases f <;> first | rfl | exact ih
  rw [e]; unfold SumTight at h
  rcases u : sumForm F with _ | x <;> simp only [u, Option.elim] at h ⊢
  · rw [Finset.sum_eq_zero fun j m => h j (dealers_subset t m)]
  · obtain ⟨j₀, m₀⟩ := ne
    obtain ⟨⟨a, a', -⟩, -⟩ := h j₀ m₀
    rw [sum_subset a fun j m v => (h j (a' m)).1.2.2 m v]
    exact (Van.cut fun n => ⟨fun c => by rw [Finset.sum_apply, Prod.fst_sum]; exact sum_eq_zero fun j m => ((h j (a' m)).2 n).1 c,
      fun c => by rw [Finset.sum_apply, Prod.snd_sum]; exact sum_eq_zero fun j m => ((h j (a' m)).2 n).2 c⟩).symm
theorem listOf_eq {b : Party G → Message G} (h : ListTight t j F (b j)) : listOf t F b j = (b j).entry j := by
  unfold listOf; unfold ListTight at h
  rcases u : KeyRuns.listed t F j with _ | f <;> simp only [u, Option.elim] at h ⊢
  exacts [h.symm, h.cut.symm]
theorem list_zero {b : Message G} (h : b.entry j = 0) : ListTight t j F b := by
  unfold ListTight; cases KeyRuns.listed t F j
  exacts [h, h ▸ van_zero _]
theorem list_one {b : Message G} {f : Field G} (u : f matches .list _ ∨ f matches .echo ..) (e : F = [f]) (m : j ∈ f.senders t)
    (h : Van (Form.span (f.entry t j)) (b.entry j)) : ListTight t j F b := by
  have : KeyRuns.listed t F j = some f := by rw [e, KeyRuns.listed, List.find?_cons_of_pos (by simpa using ⟨u, m⟩)]
  unfold ListTight; rw [this]; exact h
/-- A list to which the dealers alone write. -/
theorem list_dealt {b : Message G} {x : Form} {v : Vals} (e : b.entry j = if j ∈ t.dealers.toFinset then v else 0) (h : Van (Form.span x) v) : ListTight t j [.list x] b := by
  by_cases d : j ∈ t.dealers.toFinset
  · exact list_one (f := .list x) (.inl rfl) rfl (List.mem_toFinset.1 d) (by rw [e, if_pos d]; exact h)
  · exact list_zero (e.trans (if_neg d))

def At (d : ℕ) (w : ℕ → ℕ) : Stage G → ℕ → Prop
  | .first, n => n = 0 | .deal, n => n = 1 | .squares, n => n = 2
  | .shows _ _ c _, n => 3 ≤ n ∧ n < 3 + d ∧ c.length ≤ w (n - 3)
  | .c1 _, n => n = d + 3 | .c2 .., n => n = d + 4 | .c3 .., n => n = d + 5 | .c4 .., n => n = d + 6 | .c5 .., n => n = d + 7
  | .c6 .., n => n = d + 8 | .lock .., n => n = d + 9
theorem check_at {P : Plan} {d w out r L} {γ : List (Got G)} {σ} (h : P.checkStage t out r L γ = some (.inl σ)) : At d w σ (d + 3 + γ.length) := by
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
  · rcases e₅ : fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (g₅.2 j) with _ | v <;> rw [e₅] at h <;>
      simp only [Option.elim_none, Option.elim_some] at h <;> split_ifs at h <;> cases h
    subst_vars; rfl
theorem stage_at (k : Kind t) {σ} (st : t.plan.stage t γ = some (.inl σ)) : At 13 makeSizes σ γ.length := by
  have deep : ∀ e live, Deep Short (t.plan.program e live) 13 ∧ Wide (t.plan.program e live) makeSizes := by
    subst k; exact fun _ _ => ⟨deep_making .., wide_making ..⟩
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
    rw [show (g₁ :: g₂ :: g₃ :: γ).length = 13 + 3 + γ'.length by simp; omega]
    exact check_at st
theorem van_padded (o : PartyState G) (a n m : ℕ) (x) (h : n ≤ m) : Van (Form.span [(false, m)]) (o.padded t j a n x) := (van_cut (n, 0) _).mono h le_rfl
theorem van_narrow0 (x) : Van (Form.span [(false, 8)]) (narrow (x, 0)) := fun n =>
  ⟨(van_narrow (x, 0) n).1, fun _ => by simp [narrow, Moulin.Engine.nth]⟩
theorem tight_at (k : Kind t) (hj : j ∈ t.parties) {m f} (e : (t.plan.party t j).after γ = .send m f) (o) : γ.length < 23 ∧
    SumTight t j (at' t γ.length) (m.body o) ∧ ListTight t j (at' t γ.length) (m.body o) := by
  obtain ⟨σ, st, rfl⟩ := (member_fly k.k).1 ⟨f, e⟩
  have a := stage_at k st
  have ck (n) (u : n < 7) : at' t (13 + 3 + n) = (checkRounds t).getD n [] := by
    subst k; interval_cases n <;> rfl
  refine ⟨by cases σ <;> simp only [At] at a <;> omega, ?_⟩
  cases σ with
  | first => rw [show γ.length = 0 from a]; exact ⟨by subst k; rfl, list_zero rfl⟩
  | deal => rw [show γ.length = 1 from a]; exact ⟨by subst k; rfl, list_zero rfl⟩
  | squares =>
    rw [show γ.length = 2 from a]
    exact ⟨by subst k; exact ⟨by_dealers, van_padded o _ _ _ _ le_rfl⟩, list_zero rfl⟩
  | shows r first c cur =>
    obtain ⟨a1, a2, a3⟩ := a
    have z (i) : ((t.plan.sentAt t j (γ.length + 1) (.shows r first c cur)).body o).entry i = 0 := by
      simp only [Plan.sentAt]; split_ifs <;> rfl
    refine ⟨?_, list_zero (z j)⟩
    have len : (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1 : List (List (Affine × Affine) × Affine)).length ≤
        makeSizes (γ.length - 3) := (List.length_zipWith.trans_le (min_le_left ..)).trans a3
    generalize γ.length = n at *
    subst k
    have a2 : n < 16 := a2
    interval_cases n <;> exact ⟨by_dealers, van_padded o _ _ _ _ len⟩
  | c1 =>
    rw [show γ.length = 13 + 3 + 0 from a, ck 0 (by omega)]
    exact ⟨rfl, list_dealt rfl (van_narrow _)⟩
  | c3 =>
    rw [show γ.length = 13 + 3 + 2 from a, ck 2 (by omega)]
    exact ⟨rfl, list_dealt rfl (van_narrow0 _)⟩
  | c5 =>
    rw [show γ.length = 13 + 3 + 4 from a, ck 4 (by omega)]
    exact ⟨rfl, list_dealt rfl (van_narrow0 _)⟩
  | c2 =>
    rw [show γ.length = 13 + 3 + 1 from a, ck 1 (by omega)]
    exact ⟨⟨by_dealers, van_padded o _ _ _ _ (by show 16 * (_ : ℕ) - 16 ≤ 16 * _ - 16; exact le_rfl)⟩, list_zero rfl⟩
  | c4 =>
    rw [show γ.length = 13 + 3 + 3 from a, ck 3 (by omega)]
    exact ⟨⟨by_dealers, van_padded o _ _ _ _ (by show 16 * (Plan.k2 _ + 1) - 16 ≤ 16 * Plan.k2 _; omega)⟩, list_zero rfl⟩
  | c6 =>
    rw [show γ.length = 13 + 3 + 5 from a, ck 5 (by omega)]
    refine ⟨rfl, list_one (f := .echo _ _ _ _ _) (.inr rfl) rfl ((olds j).2 hj) ?_⟩
    show Van (Form.span (_ ++ if j ∈ (if t.slots = 0 then t.dealers else Packed.holders t true) then _ else _))
      (if j ∈ t.parties then cat _ _ (if _ then _ else _) else _)
    rw [if_pos k.k, if_pos hj]
    by_cases d : j ∈ t.dealers
    · rw [if_pos d, if_pos (List.mem_toFinset.2 d)]; exact van_cat (n := (8, 16)) (van_cut (32, 0) _)
    · rw [if_neg d, if_neg (mt List.mem_toFinset.1 d)]; exact van_cat (n := (8, 16)) (van_zero (0, 0))
  | lock =>
    rw [show γ.length = 13 + 3 + 6 from a, ck 6 (by omega)]
    exact ⟨rfl, list_zero rfl⟩
theorem done_at (k : Kind t) {κ} (e : (t.plan.party t j).after γ = .done κ) : 23 ≤ γ.length := by
  obtain ⟨n, echo, lt, st⟩ := stage_done ((member_done k.k).1 e)
  have a : (γ.take n).length = 13 + 9 := stage_at k st
  rw [List.length_take] at a; omega
theorem listOf_out (k : Kind t) {b : Party G → Message G} (n : ℕ) {i : Party G} (hi : i ∉ t.parties) : listOf t (at' t n) b i = 0 := by
  unfold listOf KeyRuns.listed
  rw [List.find?_eq_none.2 fun f m => ?_]; · rfl
  have ho : i ∉ t.partyList := mt (olds i).1 hi
  have hd : i ∉ t.dealers := fun u => hi (dealers_subset t (List.mem_toFinset.2 u))
  subst k
  simp only [at', List.getD_eq_getElem?_getD] at m
  rcases e : (Task.rounds (.keygen 0 : Task G))[n]? with _ | F
  · rw [e] at m; cases m
  rw [e, Option.getD_some] at m
  have mf := List.mem_flatten.2 ⟨F, List.mem_of_getElem? e, m⟩
  have all : ∀ f ∈ (Task.keygen 0 : Task G).rounds.flatten, (f matches .list _ ∨ f matches .echo ..) → i ∉ f.senders (Task.keygen 0) := by
    simp [Task.rounds, checkRounds, Field.senders, ho, hd]
  exact fun u => all f mf (of_decide_eq_true u).1 (of_decide_eq_true u).2
theorem batched_at (k : Kind t) {n name x} (m : .batched name x ∈ at' t n) : n = 25 := by
  subst k
  by_cases u : n < 28
  · interval_cases n <;> first | rfl | simp [at', Task.rounds, checkRounds] at m
  · rw [at', List.getD_eq_default _ _ (show _ ≤ n from (show (Task.rounds (.keygen 0 : Task G)).length = 28 from rfl) ▸ not_lt.1 u)] at m; cases m
end MoulinMajority.Witness.KeyRuns.Born
