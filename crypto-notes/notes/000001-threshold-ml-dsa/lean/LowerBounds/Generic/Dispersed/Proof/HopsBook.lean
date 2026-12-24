import LowerBounds.Generic.Dispersed.Proof.Tables
/-! # The run with its book, under related hosts below -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal

section
variable {α β σ₁ σ₂ Z W : Type}
theorem Match.bind {Rel Rel' : σ₁ → σ₂ → Prop} {p₁ : PMF (α × σ₁)} {p₂ : PMF (α × σ₂)} (h : Match Rel p₁ p₂)
    {f₁ : α × σ₁ → PMF (β × σ₁)} {f₂ : α × σ₂ → PMF (β × σ₂)}
    (hf : ∀ a t₁ t₂, Rel t₁ t₂ → Match Rel' (f₁ (a, t₁)) (f₂ (a, t₂))) : Match Rel' (p₁.bind f₁) (p₂.bind f₂) :=
  fun ψ₁ ψ₂ hψ => by
    rw [mean_bind, mean_bind]; exact h _ _ fun a t₁ t₂ ht => hf a t₁ t₂ ht ψ₁ ψ₂ hψ

theorem lawWith_unit (p : Game α) (t : Unit) : lawWith nil p t = (law p).map (·, ()) := lawWith_nil p

/-- Calls at distinct new points give a uniform list, and leave the table as it is at all other points. -/
theorem each_fresh [Fintype W] [Nonempty W] {n : ℕ} (pts : Fin n → Z) (hp : Injective pts) (T : Tab fun _ : Z => W)
    (hT : ∀ i, T (pts i) = none) (ψ : (Fin n → W) × Tab (fun _ : Z => W) → ℝ≥0∞) (φ : (Fin n → W) → ℝ≥0∞)
    (h : ∀ v T', (∀ z, (∀ i, z ≠ pts i) → T' z = T z) → ψ (v, T') = φ v) :
    mean (lawWith (ro fun _ => unif W) (each n fun i => call (pts i)) T) ψ = mean (unif (Fin n → W)) φ := by
  induction n generalizing T with
  | zero =>
    rw [each_zero, mean_lawWith_pure, h _ T fun _ _ => rfl, ← mean_const (unif (Fin 0 → W)) (φ Fin.elim0)]
    exact congrArg _ (funext fun v => congrArg φ (Subsingleton.elim _ _))
  | succ n ih =>
    rw [each_succ, mean_lawWith_call_seq, ro_elim, hT 0, ← mean_unif_congr (Fin.consEquiv fun _ => W), mean_unif_prod]
    refine (mean_map _ _ _).trans (congrArg _ (funext fun a => ?_))
    rw [mean_lawWith_seq]
    refine ih (fun i => pts i.succ) (hp.comp (Fin.succ_injective n)) _
      (fun i => (put_ne _ (fun e => Fin.succ_ne_zero i (hp e)) _).trans (hT _)) _ _ fun v T' hT' => ?_
    rw [mean_lawWith_pure]
    exact h _ T' fun z hz => (hT' z fun i => hz i.succ).trans (put_ne _ (hz 0) _)
end

namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F)

/-- The cells that a run with no hidden number reads. -/
abbrev Read := Bytes ⊕ Fin ω.N × Bytes × Finset (Fin ω.N)
def Read.low {ω : Wrap S F} : ω.Read → ω.Low | .inl mu => .cell (.wrap mu) | .inr x => .cell (.token x.1 x.2)
def lift : (c : ω.Read) → Prog ω.Low Low.Ans (Key F)
  | .inl mu => call (R := Low.Ans) (.cell (.wrap mu))
  | .inr x => call (R := Low.Ans) (.cell (.token x.1 x.2))
/-- The wrap key and the data of one output. -/
def cells (mu : Bytes) (B : Finset (Fin ω.N)) : Prog ω.Read (fun _ => Key F) (Key F × (Fin ω.extra → Key F)) := do
  let w ← call (.inl mu)
  let tk ← each ω.N fun i => call (.inr (i, mu, B))
  pure (ω.wrapKey w tk, ω.helper w tk B)
/-- The book after a new value is numbered. -/
def Book.enter {ω : Wrap S F} (bk : ω.Book) (mu msg : Bytes) (sg : Option S.Γ.Sig) (x : Fin 3309 → F) : ω.Book :=
  ⟨bk.count + 1, update bk.kept mu (some ⟨bk.count, msg, sg, x⟩), msg :: bk.seen, bk.given⟩

omit [Fintype F] in
theorem replies_out (pk : S.Γ.PK) (C : Finset (Fin ω.N)) (msg : Bytes) (B : Finset (Fin ω.N)) (bk : ω.Book)
    (h : ω.formed msg ∧ ω.Names B) : ω.replies none pk C (.inl (msg, B)) bk =
      (ω.cells (S.rep pk msg) B).via ω.lift >>= fun r => (bk.kept (S.rep pk msg)).elim
        (call (R := Low.Ans) (.sign msg) >>= fun sg =>
          pure (some (ω.encode sg + pad fun t => ω.stream r.1 (S.rep pk msg, t), r.2),
            bk.enter (S.rep pk msg) msg sg (ω.encode sg + pad fun t => ω.stream r.1 (S.rep pk msg, t))))
        fun e => pure (some (e.wrapped, r.2), { bk with seen := msg :: bk.seen }) := by
  simp only [replies, if_pos h, cells, via_bind, via_each, via_call, via_pure, lift, reduceCtorEq, if_false, each_pure,
    pure_bind, bind_assoc]
  refine congrArg _ (funext fun w => congrArg _ (funext fun tk => ?_))
  cases bk.kept (S.rep pk msg) <;> rfl

omit [Field F] [Fintype F] in
theorem kept_enter (bk : ω.Book) (mu msg : Bytes) (sg : Option S.Γ.Sig) (x : Fin 3309 → F) :
    (fun m => (bk.enter mu msg sg x).kept m ≠ none) = fun m => bk.kept m ≠ none ∨ m = mu := by
  funext m
  by_cases h : m = mu
  · subst h; simp [Book.enter]
  · simp [Book.enter, h]

omit [Fintype F] in
/-- Two hosts below give one verdict if they match on cells, and on each request to sign a value that has no entry. -/
theorem judged_match {τ₁ τ₂ : Type} (L₁ : (x : ω.Low) → τ₁ → PMF (x.Ans × τ₁)) (L₂ : (x : ω.Low) → τ₂ → PMF (x.Ans × τ₂))
    (A : ω.Opener) (pk : S.Γ.PK) (eta : Key F) (ks : Fin ω.N → Key F) (Rel : (Bytes → Prop) → τ₁ → τ₂ → Prop)
    (hc : ∀ K c t₁ t₂, Rel K t₁ t₂ → Match (Rel K) (lawWith L₁ (ω.lift c) t₁) (lawWith L₂ (ω.lift c) t₂))
    (hs : ∀ K msg t₁ t₂, Rel K t₁ t₂ → ¬ K (S.rep pk msg) →
      Match (Rel fun m => K m ∨ m = S.rep pk msg) (L₁ (.sign msg) t₁) (L₂ (.sign msg) t₂))
    {t₁ t₂} (h0 : Rel (fun _ => False) t₁ t₂) :
    mean (lawWith L₁ (ω.judged A pk eta ks) t₁) (fun r => ind r.1) =
      mean (lawWith L₂ (ω.judged A pk eta ks) t₂) fun r => ind r.1 := by
  rw [judged, mean_lawWith_seq, mean_lawWith_seq, played, mean_lawWith_serve, mean_lawWith_serve]
  refine Match.run (Rel := fun (u₁ : ω.Book × τ₁) (u₂ : ω.Book × τ₂) => u₁.1 = u₂.1 ∧ Rel (fun m => u₁.1.kept m ≠ none) u₁.2 u₂.2)
    ?_ _ ⟨rfl, by simpa using h0⟩ _ _ ?_
  · rintro x ⟨bk, t₁⟩ ⟨_, t₂⟩ ⟨rfl, ht⟩ ψ₁ ψ₂ hψ
    rw [under, under, mean_map, mean_map]
    rcases x with ⟨msg, B⟩ | x
    · by_cases h : ω.formed msg ∧ ω.Names B
      · rw [replies_out _ _ _ _ _ _ h, mean_lawWith_seq, mean_lawWith_seq, lawWith_via, lawWith_via]
        refine Match.run (hc _) _ ht _ _ fun r t₁ t₂ ht => ?_
        rcases hk : bk.kept (S.rep pk msg) with _ | e
        · refine (mean_lawWith_call_seq ..).trans (Eq.trans ?_ (mean_lawWith_call_seq ..).symm)
          refine hs _ msg t₁ t₂ ht (by simp [hk]) _ _ fun sg t₁ t₂ ht => ?_
          rw [mean_lawWith_pure, mean_lawWith_pure]
          exact hψ _ _ _ ⟨rfl, by rwa [kept_enter]⟩
        · simp only [Option.elim, mean_lawWith_pure]
          exact hψ _ _ _ ⟨rfl, ht⟩
      · simp only [replies, if_neg h, mean_lawWith_pure]
        exact hψ _ _ _ ⟨rfl, ht⟩
    · by_cases h : ω.Gives A.corrupt x
      · simp only [replies, if_pos h, mean_lawWith_seq, mean_lawWith_pure]
        exact hc _ (.inr (x.1, S.rep pk x.2.1, x.2.2)) t₁ t₂ ht _ _ fun r t₁ t₂ ht => hψ _ _ _ ⟨rfl, ht⟩
      · simp only [replies, if_neg h, mean_lawWith_pure]
        exact hψ _ _ _ ⟨rfl, ht⟩
  · rintro out ⟨bk, t₁⟩ ⟨_, t₂⟩ ⟨rfl, ht⟩
    simp only [mean_lawWith_seq, lawWith_empty, mean_map]
    rcases hk : bk.kept (S.rep pk out.1) with _ | e
    · simp only [Option.elim, lawWith_call]
      exact hs _ out.1 t₁ t₂ ht (by simp [hk]) _ _ fun _ _ _ _ => rfl
    · simp only [Option.elim, mean_lawWith_pure]
end Wrap

end LowerBounds.Generic.Dispersed
