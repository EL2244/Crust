import Flurry.Proof.RedrawHook
import Flurry.Proof.BaseFrame
import Common.MLDSA
import Common.Basic
import Common.Dist
import Common.Oracle
import Common.Tools.Mean
import Common.Prog
/-! # Redraws: pieces may be drawn at Open and nonces at Reveal -/
noncomputable section
open Common
namespace Flurry.Redraw
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {A : Mat} {g : (z : Bytes ⊕ Own G) → Plain G z} {m m' : Mem G}

/-- The state n is an offer or a token that is not bound, and l is the distribution of its secret. -/
def Live (m : Mem G) (n : ℕ) (l : PMF Pair) : Prop := (m.offers n ≠ none ∧ l = G.piece) ∨
  ∃ a k, m.tokens n = some a ∧ a.bound = none ∧ m.keys a.key = some k ∧ l = k.row.nonce
def Spent (m : Mem G) (n : ℕ) : Prop := ∃ a, m.tokens n = some a ∧ a.bound ≠ none
/-- Bound tokens have one nonce on both sides, and each secret that waits may be drawn anew. -/
def Fits (m : Mem G) : Cond := fun μ x => (∀ n, Spent m n → ∀ f ∈ μ.support, f n = x n) ∧ ∀ n l, Live m n l → Free μ n l
variable {μ : PMF (ℕ → Pair)} {x : ℕ → Pair}
theorem Fits.mono (h : Fits m μ x) (s : ∀ n, Spent m' n → Spent m n) (l : ∀ n l, Live m' n l → Live m n l) : Fits m' μ x :=
  ⟨fun n e => h.1 n (s n e), fun n k e => h.2 n k (l n k e)⟩
/-- A key changes, but not its set. -/
theorem Fits.key (h : Fits m μ x) {κ : ℕ} {k k' : Key G} (hk : m.keys κ = some k) (ks : m'.keys = update m.keys κ (some k'))
    (o : m'.offers = m.offers) (t : m'.tokens = m.tokens) (e : k'.D = k.D) : Fits m' μ x := by
  refine h.mono (fun n => by simp only [Spent, t, imp_self]) fun n l => ?_
  simp only [Live, o, t, ks]
  refine Or.imp id fun ⟨a, k1, e1, e2, e3, e4⟩ => ?_
  by_cases c : a.key = κ
  · rw [c, update_self] at e3; cases e3
    exact ⟨a, k, e1, e2, c ▸ hk, by rw [e4, Key.row, e]⟩
  · exact ⟨a, k1, e1, e2, by rwa [update_of_ne c] at e3, e4⟩
/-- One secret is put in at a number that is no bound token, and the others may still be drawn anew. -/
theorem Fits.put (h : Fits m μ x) {o : ℕ} (y : Pair) (s : ∀ n, Spent m' n → n ≠ o ∧ Spent m n)
    (l : ∀ n l, Live m' n l → n ≠ o ∧ Live m n l) : Fits m' (μ.map (update · o y)) x := by
  refine ⟨fun n e f hf => ?_, fun n k e => (h.2 n k (l n k e).2).put (l n k e).1 y⟩
  obtain ⟨f', hf', rfl⟩ := (PMF.mem_support_map_iff ..).1 hf
  exact (update_of_ne (s n e).1 ..).trans (h.1 n (s n e).2 f' hf')
theorem Fits.more (h : Fits m μ x) {o : ℕ} (l0 : PMF Pair) (s : ∀ n, Spent m' n → n ≠ o ∧ Spent m n)
    (l : ∀ n l, Live m' n l → n = o ∧ l = l0 ∨ n ≠ o ∧ Live m n l) : Fits m' (more μ o l0) x := by
  refine ⟨fun n e f hf => ?_, fun n k e => ?_⟩
  · obtain ⟨y, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hf
    obtain ⟨f', hf', rfl⟩ := (PMF.mem_support_map_iff ..).1 hf
    exact (update_of_ne (s n e).1 ..).trans (h.1 n (s n e).2 f' hf')
  · rcases l n k e with ⟨rfl, rfl⟩ | ⟨c, e⟩
    exacts [free_more .., (h.2 n k e).more c]
theorem spent_lt (I : m.Inv) {n : ℕ} (e : Spent m n) : n ≠ m.next := let ⟨a, h, _⟩ := e; (I.tokens n a h).1.ne
theorem live_lt (I : m.Inv) {n : ℕ} {l : PMF Pair} (e : Live m n l) : n ≠ m.next := by
  rcases e with ⟨e, -⟩ | ⟨a, -, h, -⟩
  · obtain ⟨a, h⟩ := Option.ne_none_iff_exists'.1 e; exact (I.offers n a h).1.ne
  · exact (I.tokens n a h).1.ne
theorem Fits.taken (h : Fits m μ x) {τ : ℕ} (o : m'.offers = m.offers) (t : m'.tokens = update m.tokens τ none)
    (ks : m'.keys = m.keys) : Fits m' μ x := by
  have drop (n a) (e : m'.tokens n = some a) : m.tokens n = some a := by
    rw [t] at e
    by_cases c : n = τ
    · rw [c, update_self] at e; cases e
    · rwa [update_of_ne c] at e
  exact h.mono (fun n ⟨a, e, b⟩ => ⟨a, drop n a e, b⟩) fun n l =>
    Or.imp (by rw [o]; exact id) fun ⟨a, k, e1, e2, e3, e4⟩ => ⟨a, k, drop n a e1, e2, ks ▸ e3, e4⟩

theorem Cmp.post {α : Type} {Pre : Cond} {p p' : MidAct G α} {Post Post' : Option α → Cond} (h : Cmp g Pre p p' Post)
    (i : ∀ a μ x, Post a μ x → Post' a μ x) : Cmp g Pre p p' Post' :=
  fun μ K hK F F' hF => h μ K hK F F' fun a μ' K' e => hF a μ' K' (i _ _ _ e)
/-- What the public states after a step ask of the secrets. -/
def After (m : Mem G) (x : Call G) (r : Option (x.Value × Mem G)) : Cond := Fits (r.elim (m.refused x) (·.2))
theorem inner_cmp (I : m.Inv) (rho : Rho) (x : Call G) :
    Cmp g (Fits m) (inner (left A) rho A m x) (inner (right A) rho A m x) (After m x) := by
  have same : ∀ μ y, Fits m μ y → Fits m μ y := fun _ _ h => h
  cases x with
  | g z =>
    intro μ K hK F F' hF
    show mean μ (fun f => mean (Common.fixed g ((fun v => (some (v, m), setx K f)) <$> readWhole z K.toKept)) F) ≤
      mean (Common.fixed g ((fun v => (some (v, m), K)) <$> readWhole z K.toKept)) F'
    simp only [fx_map, mean_map]
    rw [mean_comm]; exact mean_mono _ fun v _ => hF (some (v, m)) μ K hK
  | h y =>
    intro μ K hK F F' hF
    show mean μ (fun f => mean (Common.fixed g ((fun v => (some (v, m), setx K f)) <$> fipsCall y)) F) ≤
      mean (Common.fixed g ((fun v => (some (v, m), K)) <$> fipsCall y)) F'
    simp only [fx_map, mean_map]
    rw [mean_comm]; exact mean_mono _ fun v _ => hF (some (v, m)) μ K hK
  | name i p => exact .pure _ fun _ _ h => h
  | peek => exact .pure _ same
  | offer grp i =>
    refine .test _ (fun _ => (offer_cmp m grp i).bind (fun out => .pure _ ?_) ?_) same
    · rintro _ y ⟨μ, h, rfl⟩
      refine h.more _ (fun n e => ⟨spent_lt I e, e⟩) fun n l e => ?_
      by_cases c : n = m.next
      · refine .inl ⟨c, e.elim (·.2) fun ⟨a, _, e, _⟩ => absurd c (I.tokens n a e).1.ne⟩
      · exact .inr ⟨c, e.imp (fun e => ⟨by rw [← update_of_ne c _ m.offers]; exact e.1, e.2⟩) id⟩
    · rintro _ y ⟨μ, h, rfl⟩
      exact h.more _ (fun n e => ⟨spent_lt I e, e⟩) fun n l e => .inr ⟨live_lt I e, e⟩
  | «open» o e sum =>
    refine .need _ (fun a ha => .test _ (fun _ => .first (blind_H _) (fun kid => ?_) same) same) fun _ => same
    refine .bind (Mid' := fun r => r.elim (Fits m) fun _ => Fits (m.afterOpen o (newKey e a sum kid))) (.test _ (fun _ =>
      (open_cmp m o _ fun _ _ h => h.2 o _ (.inl ⟨by simp [ha], rfl⟩)).post ?_) same) (fun sp => .pure _ fun _ _ h => h) same
    rintro (_ | sp) _ y ⟨n0, μ, s, h, rfl⟩
    · exact absurd rfl n0
    have t := (I.offers o a ha).2.2
    refine h.put s (fun n ⟨b, e, c⟩ => ⟨fun d => (by rw [d] at e; cases t.2.symm.trans e), b, e, c⟩) fun n l e => ?_
    rcases e with ⟨e, el⟩ | ⟨b, k, e1, e2, e3, e4⟩
    · have c : n ≠ o := fun d => e (d ▸ update_self ..)
      exact ⟨c, .inl ⟨by rw [← update_of_ne c none m.offers]; exact e, el⟩⟩
    · obtain ⟨-, k', hk, -⟩ := I.tokens n b e1
      exact ⟨fun d => (by rw [d] at e1; cases t.2.symm.trans e1), .inr ⟨b, k, e1, e2,
        (update_of_ne (fun d => by rw [d, t.1] at hk; cases hk) ..).symm.trans e3, e4⟩⟩
  | finish κ sp sum =>
    refine .need _ (fun k hk => ?_) fun _ => same
    cases k.done with
    | none =>
      exact .first (blind_pads _ _ _ _) (fun _ => .first (blind_turns _) (fun _ => .first (blind_keep _ _ _ _ _ _)
        (fun _ => .pure _ fun _ _ h => h.key hk rfl rfl rfl rfl) same) same) same
    | some d => exact .pure _ same
  | agree κ j =>
    exact .need _ (fun k hk => .test _ (fun _ => .first (blind_give _ _ _ _) (fun _ => .pure _ same) same) same) fun _ => same
  | vouch κ => exact .need _ (fun _ _ => .need _ (fun _ _ => .test _ (fun _ => .pure _ same) same) fun _ => same) fun _ => same
  | check κ tag =>
    exact .need _ (fun k hk => .need _ (fun _ _ => .test _ (fun _ => .first (blind_checks _ _ _) (fun _ =>
      .test _ (fun _ => .pure _ fun _ _ h => h.key hk rfl rfl rfl rfl) same) same) same) fun _ => same) fun _ => same
  | commit κ =>
    refine .need _ (fun k hk => (commit_cmp m k).bind (fun out => .pure _ ?_) fun _ _ h => absurd rfl h.1) fun _ => same
    rintro _ y ⟨-, μ, h, rfl⟩
    refine h.more _ (fun n ⟨a, e, b⟩ => ?_) fun n l e => ?_
    · by_cases c : n = m.next
      · subst c; cases (update_self ..).symm.trans e; exact absurd rfl b
      · exact ⟨c, a, (update_of_ne c ..).symm.trans e, b⟩
    by_cases c : n = m.next
    · subst c
      rcases e with e | ⟨a, k', e1, -, e3, e4⟩
      · exact absurd rfl (live_lt I (.inl e))
      · cases (update_self ..).symm.trans e1; cases hk.symm.trans e3; exact .inl ⟨rfl, e4⟩
    · exact .inr ⟨c, e.imp id fun ⟨a, k', e1, e⟩ => ⟨a, k', (update_of_ne c ..).symm.trans e1, e⟩⟩
  | reveal κ τ salt S L sum msg =>
    refine .need _ (fun k hk => .need _ (fun d _ => .need _ (fun a ha => .test _ (fun ok => .first (sure_mu _ _).lift
      (fun mu => ?_) same) same) fun _ => same) fun _ => same) fun _ => same
    obtain ⟨-, -, -, -, key, unbound, -⟩ := ok
    refine .bind (Mid' := fun r => r.elim (Fits m) fun _ => Fits (m.afterReveal κ τ k d.1 a msg ⟨k.kid, mu, salt, S, L, sum⟩))
      (.test _ (fun _ => (reveal_cmp m τ k a _ fun _ _ h => h.2 τ _ (.inr ⟨a, k, ha, unbound, key ▸ hk, rfl⟩)).post ?_) same)
      (fun sp => .pure _ fun _ _ h => h) same
    rintro (_ | sp) _ _ ⟨n0, μ, y, s, h, rfl, rfl⟩
    · exact absurd rfl n0
    have h1 : Fits { m with keys := update m.keys κ (some { k with
        budget := fun j => k.budget j - charge (G.P * 2 ^ 32) (#S - G.T + 1) }) } μ y :=
      h.key hk rfl rfl rfl rfl
    refine ⟨fun n ⟨b, e, c⟩ f hf => ?_, fun n l e => ?_⟩
    · obtain ⟨f', hf', rfl⟩ := (PMF.mem_support_map_iff ..).1 hf
      by_cases d : n = τ
      · rw [d, update_self, update_self]
      · rw [update_of_ne d, update_of_ne d]
        exact h.1 n ⟨b, (update_of_ne d ..).symm.trans e, c⟩ f' hf'
    · have c : n ≠ τ := by
        rintro rfl
        rcases e with ⟨e, -⟩ | ⟨b, _, e1, e2, -⟩
        · obtain ⟨b, e⟩ := Option.ne_none_iff_exists'.1 e
          cases (I.offers _ b e).2.2.2.symm.trans ha
        · cases (update_self ..).symm.trans e1; cases e2
      exact (h1.2 n l (e.imp id fun ⟨b, k', e1, e⟩ => ⟨b, k', (update_of_ne c ..).symm.trans e1, e⟩)).put c s
  | answer τ sd =>
    refine .need _ (fun a ha => .need _ (fun ct hc => .need _ (fun k hk => ?_) fun hk _ _ h => ?_) fun hc _ _ h => ?_)
      fun ha _ _ h => ?_
    · have gone : ∀ μ y, Fits m μ y → After m (.answer τ sd) none μ y := fun μ y h => by
        show Fits (m.refused (.answer τ sd)) μ y
        rw [show m.refused (.answer τ sd) = m.taken τ from if_pos ⟨a, ct, k, ha, hc, hk⟩]
        exact h.taken rfl rfl rfl
      exact .first (blind_pads _ _ _ _) (fun _ => .first (blind_spins _) (fun _ => .first (sure_fips _).lift
        (fun _ => .first (sure_fips _).lift (fun _ => .first (blind_H _) (fun _ =>
          (answer_cmp m τ k a ct _ _ _ fun _ _ h => h.1 τ ⟨a, ha, by simp [hc]⟩).bind
            (fun _ => .pure _ fun _ _ h => (h.key (m' := { m with keys := (m.afterAnswer τ a.key k ct _).keys }) hk rfl rfl rfl rfl).taken
              rfl rfl rfl) gone) gone) gone) gone) gone) gone
    · show Fits (m.refused (.answer τ sd)) _ _
      rwa [show m.refused (.answer τ sd) = m from if_neg (by simp [ha, hk])]
    · show Fits (m.refused (.answer τ sd)) _ _
      rwa [show m.refused (.answer τ sd) = m from if_neg (by simp [ha, hc])]
    · show Fits (m.refused (.answer τ sd)) _ _
      rwa [show m.refused (.answer τ sd) = m from if_neg (by simp [ha])]
  | enter grp i r ds sum v =>
    refine .test _ (fun _ => .first (blind_turns _) (fun _ => .first (blind_enter _ _ _ _ _ _ _) (fun _ => .pure _
      fun _ _ h => h.mono (fun _ e => e) fun n l => Or.imp id fun ⟨a, k, e1, e2, e3, e4⟩ => ⟨a, k, e1, e2, ?_, e4⟩) same) same) same
    obtain ⟨-, k', hk, -⟩ := I.tokens n a e1
    exact (update_of_ne (I.keys _ k' hk).1.ne ..).symm.trans e3
  | give κ j nu γ =>
    exact .need _ (fun k hk => .test _ (fun _ => .first (blind_give _ _ _ _)
      (fun _ => .pure _ fun _ _ h => h.key hk rfl rfl rfl rfl) same) same) fun _ => same
  | take κ J γ tag =>
    exact .need _ (fun k hk => .need _ (fun _ _ => .first (blind_takes _ _ _ _ _ _)
      (fun _ => .pure _ fun _ _ h => h.key hk rfl rfl rfl rfl) same) fun _ => same) fun _ => same
end Redraw
open Classical Redraw in
/-- The step Redraws of the plan. -/
theorem redraws (keep : Keeping) : Redraws := fun G E 𝒜 few hP => by
  obtain ⟨I, hI⟩ := keep G few hP
  refine (chance_le 1 0 fun g => ?_).trans (by rw [one_mul, add_zero]; rfl)
  rw [one_mul, add_zero, mean_game, mean_game]
  refine mean_mono _ fun A _ => ?_
  simp only [pure, mean_pure]
  refine mean_mono _ fun rho _ => ?_
  have := worth_avg (h := atFixed g (left A) rho A) (h' := atFixed g (Redraw.right A) rho A)
    (fin := ends g (left A) A (fun f ok _ m K => K.Good ∧ E f ok m) rho)
    (fin' := ends g (Redraw.right A) A (fun f ok _ m K => K.Good ∧ E f ok m) rho)
    (fun t f => (t.1, setx t.2 f)) (fun μ t => I t.1 ∧ Fits t.1 μ t.2.x) (fun f μ t _ => ?_) (fun x μ t F F' r hF => ?_)
    (𝒜 rho A) (PMF.pure 0) (.empty, .empty 0)
    ⟨hI.start, fun n ⟨_, e, _⟩ => (nomatch e), fun n l e => e.elim (fun e => absurd rfl e.1) fun ⟨_, _, e, _⟩ => nomatch e⟩
  · rw [mean_pure] at this; exact this
  · refine (mean_le _ fun y _ => le_of_eq ?_)
    rw [ends, sure_reading _ rho f t.2 y, fx_map, mean_map]
    refine mean_congr _ fun r hr => ?_
    obtain ⟨-, ok, x, e⟩ := fx_leaves g (reading_frame (I := fun _ => True) (fun _ _ _ _ => trivial) A _ rho f t.2 trivial) r hr
    simp only [e]; rfl
  · obtain ⟨m, K⟩ := t
    have sup := fx_leaves g (hI.step _ _ _ (sampled A false) rho A x (m, K) r.1)
    have cut : mean (atFixed g (Redraw.right A) rho A x (m, K)) F' =
        mean (atFixed g (Redraw.right A) rho A x (m, K)) fun y => if I y.2.1 then F' y else ⊤ :=
      mean_congr _ fun y hy => (if_pos (sup y hy)).symm
    rw [cut]
    simp only [atFixed, step_run, fx_map, mean_map]
    refine inner_cmp (hI.inv _ r.1) rho x μ K r.2 _ _ fun a μ' K' e => ?_
    dsimp only
    split_ifs with c
    · exact hF _ μ' (_, K') ⟨c, e⟩
    · exact le_top
end Flurry
