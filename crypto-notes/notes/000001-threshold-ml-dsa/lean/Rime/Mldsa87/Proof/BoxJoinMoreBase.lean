import Rime.Mldsa87.Proof.BoxJoinRel
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
  (g : (z : Sp W) → SV W Cn z)
section means
variable {Q Z σ α β : Type} {R : Q → Type} {V : Z → Type} (H : (x : Q) → σ → PMF (R x × σ)) (t : σ) (T : (z : Z) → V z)
theorem law_draw (p : PMF β) (k : β → Prog Q R α) (G : α × σ → ℝ≥0∞) :
    mean (lawWith H (sample p >>= k) t) G = mean p fun b => mean (lawWith H (k b) t) G := mean_bind ..
theorem law_map (p : PMF β) (f : β → α) (G : α × σ → ℝ≥0∞) :
    mean (lawWith H (f <$> sample p) t) G = mean p fun b => G (f b, t) :=
  (mean_bind ..).trans (congrArg _ (funext fun _ => mean_pure ..))
theorem law_pure (a : α) (G : α × σ → ℝ≥0∞) : mean (lawWith H (pure a) t) G = G (a, t) := mean_pure ..
theorem at_draw (p : PMF β) (k : β → Prog Z V α) (G : α → ℝ≥0∞) :
    mean (fixed T (sample p >>= k)) G = mean p fun b => mean (fixed T (k b)) G := mean_bind ..
theorem at_map (p : PMF β) (f : β → α) (G : α → ℝ≥0∞) : mean (fixed T (f <$> sample p : Prog Z V α)) G = mean p fun b => G (f b) :=
  (mean_bind ..).trans (congrArg _ (funext fun _ => mean_pure ..))
theorem at_pure (a : α) (G : α → ℝ≥0∞) : mean (fixed T (pure a : Prog Z V α)) G = G a := mean_pure ..
end means
theorem mean_rightHost (x : Call ρ W) (u : Right ρ W) (F' : x.Reply × Right ρ W → ℝ≥0∞) :
    mean (fixed g (rightHost C' O x u)) F' = mean (lawWith (RH C' O g) (ih C' O x u.1) u.2) fun r => F' (r.1.1, r.1.2, r.2) := by
  rw [right_eq, mean_map]
theorem law_below {γ : Type} (y : Ideal.Call ρ W.qC) (f : y.Reply → γ) {t t' : Ideal.State ρ W.qC} {v : y.Reply}
    (e : RH C' O g (.inl y) t = PMF.pure (v, t')) : lawWith (RH C' O g) (f <$> below y) t = PMF.pure (f v, t') :=
  (congrArg (PMF.bind · fun r : y.Reply × Ideal.State ρ W.qC => PMF.pure (f r.1, r.2)) e).trans (PMF.pure_bind _ _)
theorem make_support {A : Mat} {w : PMF (Vec 8 Fq)} {lead : Prop} {r : Wh ρ × Img ρ} (hr : r ∈ (makeLaw O A w lead).support) :
    (¬ lead → ∃ R v, r.2 = .plain R v) ∧ ∀ R d, r.2 = .lead R d → lead ∧ r.1.1 = d := by
  by_cases c : lead
  · simp only [makeLaw, if_pos c, Lemmas.OneRound.Tok.mix, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr
    refine ⟨fun k => (k c).elim, fun R d e => ⟨c, ?_⟩⟩
    cases b
    · simp only [Bool.false_eq_true, if_false, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
      obtain ⟨_, -, _, -, rfl⟩ := hr
      exact (Img.lead.inj e).2
    · simp only [if_true, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
      obtain ⟨_, -, _, -, rfl⟩ := hr
      cases e
  · simp only [makeLaw, if_neg c, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨_, -, _, -, rfl⟩ := hr
    exact ⟨fun _ => ⟨_, _, rfl⟩, nofun⟩
variable {C' O g} {s : Front ρ W (Wait ρ W)} {u : Right ρ W}
theorem Rel.loaded (h : Rel C' O g s u) {n x} (e : s.book.toks n = some x) : ∀ i ∉ W.C, (u.1.shares i).isSome :=
  h.full (by have := (h.ok.tok n _ e).1; omega)
omit [Fintype Cn] [Nonempty Cn] in
theorem PlanOk.keep {s' : Front ρ W (Wait ρ W)} {c : At W} {q : Open ρ} (h : PlanOk O g s c q) (hk : s'.k = s.k)
    (hs : ∀ a, s.book.slots c.1 = some a → s'.book.slots c.1 = some a ∧ a.full s'.x.img c.1 = a.full s.x.img c.1 ∧
      ∀ k v ch, sumOf O s' a k v ch = sumOf O s a k v ch)
    (said : ∀ n x, s.book.said n = some x → s'.book.said n = some x) : PlanOk O g s' c q := by
  obtain ⟨a, v, e, fu, te, all⟩ := h
  obtain ⟨e', fu', su⟩ := hs a e
  have o (k v p b) : one O s' a k v p b = one O s a k v p b := by simp only [one, su]
  refine ⟨a, v, e', fu' ▸ fu, te, fun k => ?_⟩
  simp only [o, hk]
  exact ⟨(all k).1, fun no => (all k).2 fun yes => no fun j hj =>
    let ⟨n, hn, f, p, q⟩ := yes j hj; ⟨n, hn, f, said n _ p, q⟩⟩
end Rime.Mldsa87.Box.Join
