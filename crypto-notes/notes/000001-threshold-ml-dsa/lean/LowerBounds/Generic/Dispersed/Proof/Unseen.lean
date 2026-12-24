import LowerBounds.Generic.Dispersed.Proof.Book
import LowerBounds.Generic.Dispersed.Proof.Hidden
/-! # Lemma 3 along a run: the wrap key at one number may be drawn apart from all tokens -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal

theorem mean_unif_sum {ι κ V : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype V] [Nonempty V] (g : (ι ⊕ κ → V) → ℝ≥0∞) :
    mean (unif (ι ⊕ κ → V)) g = mean (unif (ι → V)) fun a => mean (unif (κ → V)) fun b => g (Sum.elim a b) := by
  rw [← mean_unif_congr (Equiv.sumArrowEquivProdArrow ι κ V).symm, mean_unif_prod]; rfl
/-- A function of a value with a uniform law, cut by the value. -/
theorem mean_cut {A Ω : Type} [Fintype A] (p : PMF Ω) (L : Ω → A) (g : A → Ω → ℝ≥0∞) :
    mean p (fun v => g (L v) v) = ∑ a, mean p fun v => ind (L v = a) * g a v := by
  rw [← mean_sum]
  refine congrArg _ (funext fun v => ?_)
  rw [sum_eq_single (L v) (fun a _ h => by rw [ind_neg h.symm, zero_mul]) (by simp), ind_pos rfl, one_mul]

namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F) {τ α : Type}

/-- The places of tokens at one `μ`, and the data of all sets that pass A2. -/
abbrev Place := Fin ω.N × Finset (Fin ω.N)
abbrev Data := {A // ω.Names A} → Fin ω.extra → Key F
def famOne (mu : Bytes) : Unit ⊕ ω.Place → ω.Cell | .inl _ => .wrap mu | .inr z => .token z.1 (mu, z.2)
def famTwo (mu : Bytes) : ω.Place ⊕ ({A // ω.Names A} × Fin ω.extra) → ω.Cell
  | .inl z => .token z.1 (mu, z.2) | .inr y => .helper y.1 y.2
theorem famOne_inj (mu : Bytes) : Injective (ω.famOne mu) := by
  rintro (a | ⟨i, A⟩) (b | ⟨i', A'⟩) h <;> simp_all [famOne]
theorem famTwo_inj (mu : Bytes) : Injective (ω.famTwo mu) := by
  rintro (⟨i, A⟩ | ⟨A, e⟩) (⟨i', A'⟩ | ⟨A', e'⟩) h <;> simp_all [famTwo, Subtype.ext_iff]
def clOne (mu : Bytes) (w : Key F) (tk : ω.Place → Key F) : ω.CellHost := reads (ω.famOne mu) (Sum.elim (fun _ => w) tk)
def clTwo (mu : Bytes) (tk : ω.Place → Key F) (y : ω.Data) : ω.CellHost := reads (ω.famTwo mu) (Sum.elim tk fun z => y z.1 z.2)
/-- The wrap key and the data that `w` and the tokens give. -/
def link (w : Key F) (tk : ω.Place → Key F) : Key F × ω.Data :=
  (ω.wrapKey w fun i => tk (i, ∅), fun A => ω.helper w (fun i => tk (i, A)) A)
def noBlocks : Blocks F τ := fun _ t => .pure (0, t)
def keyBlocks (wk : Key F) : Blocks F τ := fun x t => .pure (ω.stream wk x, t)

theorem clOne_wrap (mu w tk T) : ω.clOne mu w tk (.wrap mu) T = .pure (w, T) := reads_fam (ω.famOne_inj mu) _ (.inl ()) T
theorem clOne_token (mu w tk i B T) : ω.clOne mu w tk (.token i (mu, B)) T = .pure (tk (i, B), T) :=
  reads_fam (ω.famOne_inj mu) _ (.inr (i, B)) T
theorem clTwo_token (mu tk y i B T) : ω.clTwo mu tk y (.token i (mu, B)) T = .pure (tk (i, B), T) :=
  reads_fam (ω.famTwo_inj mu) _ (.inl (i, B)) T
theorem clTwo_helper (mu tk y B) (h : ω.Names B) (e T) : ω.clTwo mu tk y (.helper B e) T = .pure (y ⟨B, h⟩ e, T) :=
  reads_fam (ω.famTwo_inj mu) _ (.inr (⟨B, h⟩, e)) T
theorem clOne_off {mu mu'} (h : mu' ≠ mu) (w tk T) : ω.clOne mu w tk (.wrap mu') T = fresh _ _ (.wrap mu') T ∧
    ∀ i B, ω.clOne mu w tk (.token i (mu', B)) T = fresh _ _ (.token i (mu', B)) T :=
  ⟨reads_off _ (by rintro (a | z) <;> simp [famOne, h.symm]) T,
    fun _ _ => reads_off _ (by rintro (a | z) <;> simp [famOne, h.symm]) T⟩
theorem clTwo_off {mu mu'} (h : mu' ≠ mu) (tk y T) : ω.clTwo mu tk y (.wrap mu') T = fresh _ _ (.wrap mu') T ∧
    ∀ i B, ω.clTwo mu tk y (.token i (mu', B)) T = fresh _ _ (.token i (mu', B)) T :=
  ⟨reads_off _ (by rintro (a | z) <;> simp [famTwo]) T,
    fun _ _ => reads_off _ (by rintro (a | z) <;> simp [famTwo, h.symm]) T⟩

variable (C : Finset (Fin ω.N)) (ks : Fin ω.N → Key F) (sg : Signs S τ) (pk : S.Γ.PK)

theorem data_congr {cl cl' : ω.CellHost} {hidden : Prop} (hh : ¬ hidden) {mu : Bytes} (B : Finset (Fin ω.N))
    (h : ∀ T, cl (.wrap mu) T = cl' (.wrap mu) T ∧ ∀ i B, cl (.token i (mu, B)) T = cl' (.token i (mu, B)) T) (T : ω.Cells) :
    lawWith (ω.own C ks cl) (ω.dataOf hidden mu B) T = lawWith (ω.own C ks cl') (ω.dataOf hidden mu B) T := by
  rw [ω.dataOf_neg hh, lawWith_call_seq, lawWith_call_seq]
  simp only [own, (h T).1]
  refine congrArg _ (funext fun r => ?_)
  rw [lawWith_seq, lawWith_seq, each_congr (h' := ω.own C ks cl') fun i s => by simp only [own, (h s).2]]; rfl
theorem data_one {hidden : Prop} (hh : ¬ hidden) {mu w tk} (htk : ∀ i ∈ C, ∀ B, tk (i, B) = ω.token (ks i) (mu, B)) (B T) :
    lawWith (ω.own C ks (ω.clOne mu w tk)) (ω.dataOf hidden mu B) T =
      .pure ((ω.wrapKey w fun i => tk (i, B), ω.helper w (fun i => tk (i, B)) B), T) := by
  rw [ω.dataOf_neg hh, lawWith_call_seq]
  simp only [own, clOne_wrap, PMF.pure_bind]
  rw [lawWith_seq, each_still (v := fun i => tk (i, B)) fun i => by
    simp only [own, clOne_token]; split_ifs with hi; exacts [by rw [htk i hi], rfl], PMF.pure_bind, lawWith_pure]
theorem data_two {hidden : Prop} (hh : hidden) (mu tk y) {B} (h : ω.Names B) (T) :
    lawWith (ω.own C ks (ω.clTwo mu tk y)) (ω.dataOf hidden mu B) T = .pure ((0, y ⟨B, h⟩), T) := by
  rw [ω.dataOf_pos hh, lawWith_map, each_still (v := y ⟨B, h⟩) fun e => by simp only [own, ω.clTwo_helper mu tk y B h],
    PMF.pure_map]
theorem blocks_off (bl : Blocks F τ) {hidden : Prop} (hh : ¬ hidden) (wk mu t) :
    lawWith bl (ω.blocksOf hidden wk mu) t = .pure (fun s => ω.stream wk (mu, s), t) := by
  rw [ω.blocksOf_neg hh, each_pure, lawWith_pure]
theorem blocks_key {hidden : Prop} (hh : hidden) (wk wk' mu) (t : τ) :
    lawWith (ω.keyBlocks wk) (ω.blocksOf hidden wk' mu) t = .pure (fun s => ω.stream wk (mu, s), t) := by
  rw [ω.blocksOf_pos hh]; exact each_still fun _ => rfl

/-- With the values at `μ` fixed, the game and the game with a hidden number take the same step. -/
theorem step_eq {j mu w tk} (htk : ∀ i ∈ C, ∀ B, tk (i, B) = ω.token (ks i) (mu, B)) (x : ω.Call) (s : ω.St τ)
    (hs : ∀ msg B, x = .inl (msg, B) → (S.rep pk msg = mu ↔ num s.1 (S.rep pk msg) = j)) :
    ω.top C ks sg noBlocks (ω.clOne mu w tk) none pk x s =
      ω.top C ks sg (ω.keyBlocks (ω.link w tk).1) (ω.clTwo mu tk (ω.link w tk).2) (some j) pk x s := by
  rcases x with ⟨msg, B⟩ | x
  · by_cases h : ω.formed msg ∧ ω.Names B
    · refine ext_mean fun ψ => ?_
      rw [mean_top_out _ _ _ _ _ _ _ _ h, mean_top_out _ _ _ _ _ _ _ _ h]
      have n1 : ¬ (none : Option ℕ) = some (num s.1 (S.rep pk msg)) := by simp
      by_cases hm : S.rep pk msg = mu
      · have p2 : some j = some (num s.1 (S.rep pk msg)) := by rw [(hs msg B rfl).1 hm]
        subst hm
        have ew : (ω.wrapKey w fun i => tk (i, B)) = (ω.link w tk).1 := by
          by_cases hn : ω.named = true
          · simp [link, wrapKey, hn]
          · have : B = ∅ := by simpa [Names, hn] using h.2
            rw [this]; rfl
        rw [ω.data_one C ks n1 htk, ω.data_two C ks p2 _ _ _ h.2, mean_pure, mean_pure]
        simp only [ω.blocks_off _ n1, ω.blocks_key p2, ew]
        rfl
      · have n2 : ¬ some j = some (num s.1 (S.rep pk msg)) := fun e => hm ((hs msg B rfl).2 (Option.some.inj e).symm)
        rw [ω.data_congr C ks n1 B fun T => ω.clOne_off hm w tk T, ω.data_congr C ks n2 B fun T => ω.clTwo_off hm tk _ T,
          ω.dataOf_neg n1, ω.dataOf_neg n2]
        simp only [ω.blocks_off _ n1, ω.blocks_off _ n2]
    · rw [top_refuse _ _ _ _ _ _ _ _ h, top_refuse _ _ _ _ _ _ _ _ h]
  · by_cases h : ω.Gives C x
    · rw [top_token _ _ _ _ _ _ _ _ h, top_token _ _ _ _ _ _ _ _ h]
      by_cases hm : S.rep pk x.2.1 = mu
      · rw [hm, clOne_token, clTwo_token]
      · rw [(ω.clOne_off hm w tk _).2, (ω.clTwo_off hm tk _ _).2]
    · rw [top_deny _ _ _ _ _ _ _ _ h, top_deny _ _ _ _ _ _ _ _ h]

theorem top_fill {ι : Type} [Fintype ι] [DecidableEq ι] {fam : ι → ω.Cell} (hf : Injective fam) (bl : Blocks F τ) (hide : Option ℕ)
    (φ : α × ω.Book → ℝ≥0∞) (p : Prog ω.Call ω.Reply α) (s : ω.St τ) :
    (mean (lawWith (ω.top C ks sg bl (fresh _ _) hide pk) p s) fun r => φ (r.1, r.2.1)) = mean (unif (ι → Key F)) fun v =>
      mean (lawWith (ω.top C ks sg bl (reads fam fun i => (s.2.1 (fam i)).getD (v i)) hide pk) p s) fun r => φ (r.1, r.2.1) := by
  have := fill (ω.low_over C ks sg bl) hf (fun r : (α × ω.Book) × τ => φ r.1) (p.serve (ω.replies hide pk C) s.1) s.2.1 s.2.2
  simpa only [mean_lawWith_serve, top] using this
theorem top_congr {cl cl' : ω.CellHost} (h : ω.own C ks cl = ω.own C ks cl') (bl : Blocks F τ) (hide : Option ℕ) :
    ω.top C ks sg bl cl hide pk = ω.top C ks sg bl cl' hide pk := by
  have : ω.low C ks sg bl cl = ω.low C ks sg bl cl' := by
    funext x u; cases x <;> simp only [low, h]
  rw [top, this, top]
theorem own_reads {ι : Type} {fam : ι → ω.Cell} {v v' : ι → Key F}
    (h : ∀ i, v i = v' i ∨ ∃ k ∈ C, ∃ x, fam i = .token k x) : ω.own C ks (reads fam v) = ω.own C ks (reads fam v') := by
  have e : ∀ c T, (∀ k ∈ C, ∀ x, c ≠ .token k x) → reads fam v c T = reads fam v' c T := fun c T hc => by
    unfold reads
    split_ifs with hi
    · rcases h hi.choose with e | ⟨k, hk, x, e⟩
      · rw [e]
      · exact absurd (hi.choose_spec.symm.trans e) (hc k hk x)
    · rfl
  funext c T
  rcases c with mu | ⟨i, x⟩ | ⟨B, e'⟩
  · exact e _ T (by simp)
  · simp only [own]
    split_ifs with hi
    · rfl
    · exact e _ T fun k hk x hx => hi (by cases hx; exact hk)
  · exact e _ T (by simp)

/-- The places whose tokens the adversary knows at `μ`, pooled over the messages with this value. -/
def known (mu : Bytes) (s : ω.St τ) (z : ω.Place) : Prop := z.1 ∈ C ∨ ∃ m, S.rep pk m = mu ∧ (z.1, m, z.2) ∈ s.1.given
/-- The state before the number `j` is given: no cell was read but for numbered values and for tokens that were given. -/
structure Pre (j : ℕ) (s : ω.St τ) : Prop where
  sound : ω.Sound s.1
  count : s.1.count ≤ j
  wrap : ∀ mu, s.1.kept mu = none → s.2.1 (.wrap mu) = none
  token : ∀ mu, s.1.kept mu = none → ∀ i B, s.2.1 (.token i (mu, B)) ≠ none → ω.known C pk mu s (i, B)
  helper : ∀ B e, s.2.1 (.helper B e) = none

theorem link_law (hω : ω.Sized) (K : ω.Place → Prop) (t : ω.Place → Key F) (hK : ¬ ω.Covers fun i A => K (i, A))
    (a : Key F × ω.Data) : (mean (unif (ω.Place → Key F)) fun v => mean (unif (Key F)) fun w => ind (ω.link w (merge K t v) = a)) =
      unif (Key F × ω.Data) a := by
  have h := hidden S F ω hω (fun i A => K (i, A)) (fun i A => t (i, A)) hK
  rw [← mean_ind_eq, ← h, mean_map, mean_unif_prod, mean_comm]
  refine congrArg _ (funext fun w => ?_)
  rw [← mean_unif_congr (Equiv.curry (Fin ω.N) (Finset (Fin ω.N)) (Key F))]
  rfl

/-- After the step that gives the number `j`, for fixed wrap key and data: the weight of these values is independent of the run. -/
theorem after_number (hω : ω.Sized) {Λ : Stock S} {j mu} (a : Key F × ω.Data) (φ : (Bytes × S.Γ.Sig) × ω.Book → ℝ≥0∞)
    (hφ : ∀ r, ¬ Event Λ C pk j r → φ r = 0) (p : Prog ω.Call ω.Reply (Bytes × S.Γ.Sig)) {s : ω.St τ} (hs : Post j mu s.1)
    {K : ω.Place → Prop} (t : ω.Place → Key F) (hK : ∀ z, K z → ω.known C pk mu s z) :
    (mean (unif (ω.Place → Key F)) fun v => (mean (unif (Key F)) fun w => ind (ω.link w (merge K t v) = a)) *
      mean (lawWith (ω.top C ks sg (ω.keyBlocks a.1) (ω.clTwo mu (merge K t v) a.2) (some j) pk) p s) fun r => φ (r.1, r.2.1)) =
    unif (Key F × ω.Data) a * mean (unif (ω.Place → Key F)) fun v =>
      mean (lawWith (ω.top C ks sg (ω.keyBlocks a.1) (ω.clTwo mu (merge K t v) a.2) (some j) pk) p s) fun r => φ (r.1, r.2.1) := by
  refine hidden_weight (fun v => ω.top C ks sg (ω.keyBlocks a.1) (ω.clTwo mu v a.2) (some j) pk) (ω.known C pk mu)
    (fun K => ω.Covers fun i A => K (i, A)) (fun K K' h ⟨A, hA, hk⟩ => ⟨A, hA, fun i hi => h _ (hk i hi)⟩)
    (fun v => mean (unif (Key F)) fun w => ind (ω.link w v = a)) (unif (Key F × ω.Data) a) (fun K t hK => ω.link_law hω K t hK a)
    (fun s => Post j mu s.1) (fun x s hs => ?_) (fun r => φ (r.1, r.2.1)) (fun r s hs hb => hφ (r, s.1) fun e => ?_) p hs t hK
  · have keep : ∀ v, ∀ r ∈ (ω.top C ks sg (ω.keyBlocks a.1) (ω.clTwo mu v a.2) (some j) pk x s).support,
        Post j mu r.2.1 ∧ ∀ z, ω.known C pk mu s z → ω.known C pk mu r.2 z := fun v r hr =>
      have m := ω.top_move C ks sg _ _ _ pk x s r hr
      ⟨m.post hs, fun z hz => hz.imp id fun ⟨m', h1, h2⟩ => ⟨m', h1, m.given h2⟩⟩
    rcases x with ⟨msg, B⟩ | x
    · refine .inl ⟨_, fun v => ?_, keep 0⟩
      by_cases h : ω.formed msg ∧ ω.Names B
      · refine ext_mean fun ψ => ?_
        rw [mean_top_out _ _ _ _ _ _ _ _ h, mean_top_out _ _ _ _ _ _ _ _ h]
        by_cases hm : S.rep pk msg = mu
        · have p2 : some j = some (num s.1 (S.rep pk msg)) := by rw [(hs.num_iff _).1 hm]
          subst hm
          rw [ω.data_two C ks p2 _ _ _ h.2, ω.data_two C ks p2 _ _ _ h.2]
        · have n2 : ¬ some j = some (num s.1 (S.rep pk msg)) := fun e => hm ((hs.num_iff _).2 (Option.some.inj e).symm)
          rw [ω.data_congr C ks n2 B fun T => ω.clTwo_off hm v _ T, ω.data_congr C ks n2 B fun T => ω.clTwo_off hm 0 _ T]
      · rw [top_refuse _ _ _ _ _ _ _ _ h, top_refuse _ _ _ _ _ _ _ _ h]
    · by_cases h : ω.Gives C x
      · by_cases hm : S.rep pk x.2.1 = mu
        · refine .inr ⟨(x.1, x.2.2), some, (s.1.give x, s.2), fun v => ?_, (Move.give (pk := pk) h).post hs,
            .inr ⟨x.2.1, hm, List.mem_cons_self⟩, fun z hz => hz.imp id fun ⟨m', h1, h2⟩ => ⟨m', h1, List.mem_cons_of_mem _ h2⟩⟩
          rw [top_token _ _ _ _ _ _ _ _ h, hm, clTwo_token, PMF.pure_map]
        · refine .inl ⟨_, fun v => ?_, keep 0⟩
          rw [top_token _ _ _ _ _ _ _ _ h, top_token _ _ _ _ _ _ _ _ h, (ω.clTwo_off hm v _ _).2, (ω.clTwo_off hm 0 _ _).2]
      · exact .inl ⟨_, fun v => by rw [top_deny _ _ _ _ _ _ _ _ h, top_deny _ _ _ _ _ _ _ _ h], keep 0⟩
  · have hm := hs.event_mu (r := (r, s.1)) e
    obtain ⟨A, hA, hk⟩ := hb
    refine e.2.2.2 ⟨A, hA, fun i hi => (hk i hi).imp id fun ⟨m, h1, h2⟩ => ?_⟩
    rw [← e.2.2.1 m (hs.1.seen _ h2) (h1.trans hm.symm)]; exact h2
end Wrap

end LowerBounds.Generic.Dispersed
