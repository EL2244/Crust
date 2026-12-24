import MoulinMajority.Proof.LinkStepMoves
open Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Step
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {tabs : Tabs G} {names names' : ℕ → Party G → Prop} {w w' : World G} {s : State G}

theorem serve_bare {σ Z : Type} {V : Z → Type} (h : (y : StepCall G ⊕ SecretCall G) → σ → Prog Z V (Beneath G y × σ)) (y : StepCall G) (t : σ) :
    (bare y).serve h t = h (.inl y) t := bind_pure (h (.inl y) t)
theorem lookup_ne_none {ι γ : Type} [DecidableEq ι] {l : List ι} {m : List (ι × γ)} (h : List.Forall₂ (fun j b => b.1 = j) l m) (j : ι) :
    m.lookup j ≠ none ↔ j ∈ l := by
  induction h with
  | nil => simp
  | @cons a b _ _ e _ ih =>
    obtain ⟨b, c⟩ := b; subst e
    by_cases q : j = b
    · simp [q]
    · rw [List.lookup_cons, beq_eq_false_iff_ne.2 q]; simp [ih, q]
variable (k : Kit G) (g : (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z)
theorem move_le (x : Vault G) (m : Move G) (sh : HiddenStore G) {F F'} (h : avg (fixed (fun z => g (.inl z)) (played m (w, s)))
    (fun y => F (y.1, y.2, sh, tabs)) ≤ avg (fixed (fun z => g (.inl z)) (played m (w', s))) fun y => F' (y.1, y.2, sh)) :
    avg (fixed g ((bare (.move m)).serve (filled k x) ((w, s), sh, tabs))) F ≤
      avg (fixed g ((bare (.move m)).serve (lowI k) ((w', s), sh))) F' := by
  rw [serve_bare, serve_bare]
  simp only [filled, lowI, fixed_map, avgM, fixed_ora]
  exact h
theorem after_le (h : WRel names tabs w w') (x : Vault G) (m : OnlineMove G) (sh : HiddenStore G) {F F'}
    (hF : ∀ y w₁ w₁' s₁, WRel names tabs w₁ w₁' → F (y, (w₁, s₁), sh, tabs) ≤ F' (y, (w₁', s₁), sh)) :
    avg (fixed g ((bare (.move (.online m))).serve (filled k x) ((w, s), sh, tabs))) F ≤
      avg (fixed g ((bare (.move (.online m))).serve (lowI k) ((w', s), sh))) F' := by
  refine move_le k g x _ sh ?_
  simp only [played_after, fixed_map, avgM]
  exact avg_le_avg fun _ _ => hF _ _ _ _ h
theorem stop_le (h : WRel names tabs w w') (l : Link G) {e : ℕ} (he : l.runBelow = .inl e)
    (hs : ∀ a ∈ w.runs[e]?, a.party = l.party ∧ a.transcript.task = l.task ∧ l.seeds.length = seedCount l.task a.party) (sh : HiddenStore G) {F F'}
    (hF : ∀ y w₁ w₁' sh₁, WRel names tabs w₁ w₁' → F (y, (w₁, s), sh₁, tabs) ≤ F' (y, (w₁', s), sh₁)) :
    avg (fixed g (((Vault.abort l).answer true).serve (filled k (.abort l)) ((w, s), sh, tabs))) F ≤
      avg (fixed g (((Vault.abort l).answer true).serve (lowI k) ((w', s), sh))) F' := by
  simp only [Vault.answer, he]
  refine (congrArg (fun p => avg (fixed g p) F) (Law.serve_bind ..)).trans_le
    (le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g p) F') (Law.serve_bind ..)).symm)
  refine (congrArg (avg · F) (fixed_bind ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · F') (fixed_bind ..)).symm)
  rw [avgB, avgB]
  refine move_le k g _ _ sh ?_
  unfold played host
  rw [answer_stop, answer_stop]
  refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
  rcases ha : w.runs[e]? with _ | a
  · rw [h.miss ha]
    exact (avg_pure ..).trans_le ((hF none _ _ sh h).trans_eq (avg_pure (none, (w', s), sh) F').symm)
  obtain ⟨a', ha', u⟩ := h.get ha
  obtain ⟨e1, e2, e3⟩ := hs a ha
  have q := h.quit u
  rw [ha']
  by_cases c : a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit
  · have c' : a'.wait.isSome ∧ a'.transcript.task.attempts ≠ 0 ∧ a'.transcript.past ≠ [] ∧ ∀ y ∈ a'.log.head?, ¬ y.1.step matches .commit := by
      rwa [u.wait, u.dg, u.log]
    obtain ⟨x, t, ex⟩ := List.exists_cons_of_ne_nil c.2.2.1
    have al := u.alike (w := w) h.tables (I := _) (by simp only [Transcript.sid, ex, List.getLast?_cons]; rfl)
    dsimp only
    rw [if_pos (by exact c), if_pos (by exact c')]
    refine (sec_le k g _ (Secs.seq (P' := fun _ => True) (secs_seeds l _ a.own.2) (secs_keys l (w.own a).streams) fun _ _ => trivial)
      _ _ sh fun b sh₁ _ => hF b _ _ sh₁ q).trans_eq (congrArg (fun p => avg (fixed g p) F') ?_)
    refine (Law.serve_bind ..).trans (Eq.trans ?_ (Law.serve_bind ..).symm)
    rw [serve_map, serve_map, seeds_eq k l (d' := a'.own.2) fun c hc => u.dith c (by rwa [e3, ← e2] at hc)]
    refine congrArg _ (funext fun r => (serve_map ..).trans (Eq.trans ?_ (serve_map ..).symm))
    rw [keys_eq k l (e1 ▸ e2 ▸ al.keys)]
  · have c' : ¬ (a'.wait.isSome ∧ a'.transcript.task.attempts ≠ 0 ∧ a'.transcript.past ≠ [] ∧ ∀ y ∈ a'.log.head?, ¬ y.1.step matches .commit) := by
      rwa [u.wait, u.dg, u.log]
    dsimp only
    rw [if_neg (by exact c), if_neg (by exact c')]
    exact (avg_pure ..).trans_le ((hF none _ _ sh q).trans_eq (avg_pure (none, (_, s), sh) F').symm)
theorem names_mono (μ : Watch G) (z sh) (x : Vault G) (y) (e j) (h : μ.Names e j) : (μ.note z sh x y).Names e j := by
  obtain ⟨v, hv, u⟩ := h
  refine ⟨v, ?_, u⟩
  unfold Watch.note
  dsimp only
  split
  · rename_i l _ _ _
    cases l.runBelow with
    | inl e => dsimp only [Sum.elim_inl]; split_ifs; exacts [List.mem_cons_of_mem _ hv, hv, hv]
    | inr e => exact hv
  all_goals exact hv
theorem vault_le (hG : G.Ok) (μ : Watch G) (h : WRel μ.Names tabs w w') (x : Vault G) (hx : μ.Steps (w, s) x) (sh : HiddenStore G) {F F'}
    (hF : ∀ y w₁ w₁' s₁ sh₁ tabs₁, WRel (μ.note (w, s) sh x y).Names tabs₁ w₁ w₁' → F (y, (w₁, s₁), sh₁, tabs₁) ≤ F' (y, (w₁', s₁), sh₁)) :
    avg (fixed g ((x.answer true).serve (filled k x) ((w, s), sh, tabs))) F ≤ avg (fixed g ((x.answer true).serve (lowI k) ((w', s), sh))) F' := by
  have up (y w₁ w₁' s₁ sh₁) (r : WRel μ.Names tabs w₁ w₁') : F (y, (w₁, s₁), sh₁, tabs) ≤ F' (y, (w₁', s₁), sh₁) :=
    hF _ _ _ _ _ _ (by simpa [← r.tables] using r.mono (names_mono μ _ sh x y) fun _ _ c => c)
  cases x with
  | ora z => exact after_le k g h _ _ sh fun _ _ _ _ r => up _ _ _ _ _ r
  | sign c ts msg => exact after_le k g h _ _ sh fun _ _ _ _ r => up _ _ _ _ _ r
  | look =>
    simp only [Vault.answer, serve_map, fixed_map, avgM]
    exact after_le k g h _ _ sh fun _ _ _ _ r => up _ _ _ _ _ r
  | count =>
    simp only [Vault.answer, serve_map, fixed_map, avgM]
    refine move_le k g _ _ sh ((avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm))
    exact h.len ▸ up _ _ _ _ _ h
  | start j t =>
    refine move_le k g _ _ sh ?_
    unfold played host
    rw [answer_start, answer_start]
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    by_cases c : w.Starts j t (s.share t j).isSome
    · rw [if_pos c, if_pos ((h.starts ..).2 c)]; exact up _ _ _ _ _ (h.begun hG c.1)
    · rw [if_neg c, if_neg fun q => c ((h.starts ..).1 q)]; exact up _ _ _ _ _ h
  | sec y free => exact sec_le k g _ (secs_safely y) _ _ sh fun _ _ _ => up _ _ _ _ _ h
  | audit l b => exact sec_le k g _ (secs_seeds ..) _ _ sh fun _ _ _ => up _ _ _ _ _ h
  | abort l =>
    rcases he : l.runBelow with e | e
    · exact stop_le k g h l he (hx e he) sh fun _ _ _ _ r => up _ _ _ _ _ r
    · simp only [Vault.answer, he]
      exact (avg_pure ..).trans_le ((up none _ _ _ sh h).trans_eq (avg_pure (none, (w', s), sh) F').symm)
  | step l r p =>
    simp only [Watch.Steps] at hx
    rcases he : l.runBelow with e | e <;> rw [he] at hx
    · obtain ⟨a, ha, hw, hs, ht, -, hn, h2, hl, h1, hd, hv⟩ := hx
      simp only [Vault.answer, he, Sum.elim_inl, not_true_eq_false, and_false, if_false, pure_bind, false_or]
      refine (congrArg (fun p => avg (fixed g p) F) (Law.serve_bind ..)).trans_le
        (le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g p) F') (Law.serve_bind ..)).symm)
      refine (congrArg (avg · F) (fixed_bind ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · F') (fixed_bind ..)).symm)
      rw [avgB, avgB]
      refine sec_le k g _ (secs_mapM (Q := fun j b => b.1 = j) _ fun j => Secs.seq (secs_arc ..) (secs_arc ..) fun _ _ => rfl)
        _ _ sh fun named sh₁ hb => ?_
      dsimp only
      rw [serve_bare, serve_bare]
      refine reply_le (names' := (μ.note (w, s) sh (.step l r p) .quiet).Names) k g hG h ha hw hs ht hn h2 hl h1 hd hv
        (fun n1 j => ?_) (names_mono μ _ _ _ _) sh₁ _ _ fun x w₁ w₁' s₁ tabs₁ c => hF _ _ _ _ _ _ c
      have m : named.lookup j ≠ none ↔ j ∈ others l ∧ ¬ Placed l j := by
        rw [lookup_ne_none hb, List.mem_filter]
        simp only [n1, true_and, decide_eq_true_eq, Placed, not_and_or, not_not, others]
      exact ⟨m, fun c => ⟨(e, ridOf l.task r, l), by simp [Watch.note, he, n1], rfl, m.1 c⟩⟩
    · simp only [Vault.answer, he, Sum.elim_inr]
      rw [serve_bare, serve_bare]
      simp only [filled, lowI, fixed_map, avgM, fixed_ora, played_after, bare_next hx]
      exact avg_le_avg fun _ _ => up _ _ _ _ _ h
theorem half_le (ok : k.Ok) {α : Type} (last : α → State G → X Bool) (B : Above G α) : (half k last).chance B ≤ (ideal k last).chance B := by
  refine on_le_lost id (fun _ v => v) injective_id (fun _ => PMF.map_id _) (fun σ => σ.2.misstep)
    (fun σ τ => τ.2 = σ.1.2.1 ∧ τ.1.2 = σ.1.1.2 ∧ WRel σ.2.Names σ.1.2.2 σ.1.1.1 τ.1.1) (fun g => ?_) B
  refine ⟨fun F F' h => ?_, fun x σ b r hr => ?_, fun a σ b => ?_, fun x σ τ F F' r h0 h => ?_, fun a σ τ r => ?_⟩
  · simp only [fixed_map, avgM]
    exact avg_le_avg fun y _ => h _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ c => by cases c⟩
  · rw [fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr
    exact Bool.or_eq_true_iff.2 (.inl b)
  · rw [fixed_map, map_true]
    simp [b, indB, avg]
  · obtain ⟨⟨⟨w, s⟩, sh, tabs⟩, μ⟩ := σ
    obtain ⟨⟨w', s'⟩, sh'⟩ := τ
    obtain ⟨rfl, rfl, r⟩ := r
    rw [fixed_map, avgM]
    by_cases c : μ.Steps (w, s') x
    · exact vault_le k g ok.1 μ r x c sh' fun y w₁ w₁' s₁ sh₁ tabs₁ q => h _ _ _ ⟨rfl, rfl, q⟩
    · refine le_trans (avg_le_avg fun y _ => (h0 _ _ (Bool.or_eq_true_iff.2 (.inr (decide_eq_true c)))).le) ?_
      rw [avg_const]; exact zero_le
  · rw [fixed_map, map_true, r.2.1, ← avg_true]
    exact avg_le_avg fun b _ => by cases b <;> cases σ.2.misstep <;> simp [indB]
end MoulinMajority.Linking.Step
namespace MoulinMajority.Linking
theorem stepped : Stepped := fun _ k _ last ok B => (Step.half_le k ok last B).trans (Step.ideal_le k last B)
end MoulinMajority.Linking
