import SeedEngine.Keyed.Proof.Eager
import SeedEngine.Keyed.Proof.EachKey
import Common.Tools.CoupledDist
import Common.Tools.OracleTable

/-! # Uniform tables: entries that are replaced, cut into keys, drawn late, or read near uniform -/
noncomputable section
namespace MoulinCores.Run.Streams
open Common Finset Function Classical Common.Prog SeedEngine.Keyed
open scoped ENNReal
variable {O L L' N K α σ : Type} {RO : O → Type} {Y : L → Type} {V : L' → Type} [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)]

/-- The entries of `g'` on `S`, and those of `g` elsewhere. -/
def mix (S : L → Prop) (g g' : (l : L) → Y l) : (l : L) → Y l := fun l => if S l then g' l else g l
omit [∀ l, Fintype (Y l)] in
theorem mean_mix [i : Fintype ((l : L) → Y l)] (S : L → Prop) (φ : ((l : L) → Y l) → ℝ≥0∞) :
    mean (unif _) φ = mean (unif ((l : L) → Y l)) fun g => mean (unif ((l : L) → Y l)) fun g' => φ (mix S g g') := by
  let f (z : ((l : L) → Y l) × ((l : L) → Y l)) := (mix S z.1 z.2, mix S z.2 z.1)
  have inv : Involutive f := fun z => by ext l <;> simp only [f, mix] <;> split_ifs <;> rfl
  have := mean_unif_equiv inv.toPerm fun z => φ z.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm

/-- **Keys that are cut from entries which nothing else reads are uniform, and apart from the rest.** -/
theorem mean_cut [i : Fintype ((l : L) → Y l)] [Fintype N] [Fintype K] [Nonempty K] {lab : N → L} (inj : Injective lab) (cut : (a : N) → Y (lab a) → K)
    (hcut : ∀ a, (unif _).map (cut a) = unif K) (Φ : (N → K) → ((l : L) → Y l) → ℝ≥0∞)
    (hΦ : ∀ k g a v, Φ k (update g (lab a) v) = Φ k g) :
    mean (unif ((l : L) → Y l)) (fun g => Φ (fun a => cut a (g (lab a))) g) = mean (unif (N → K)) fun k => mean (unif _) (Φ k) := by
  have step (s : Finset N) : mean (unif ((l : L) → Y l)) (fun g => Φ (fun a => cut a (g (lab a))) g) =
      mean (unif (N → K)) fun k => mean (unif ((l : L) → Y l)) fun g => Φ (fun a => if a ∈ s then k a else cut a (g (lab a))) g := by
    induction s using Finset.induction_on with
    | empty => simp [mean_const]
    | insert a s ha ih =>
      rw [ih, Proof.mean_unif_update (Y := fun _ : N => K) a (fun k => mean (unif ((l : L) → Y l)) fun g =>
        Φ (fun b => if b ∈ insert a s then k b else cut b (g (lab b))) g), ← hcut a, mean_map, mean_comm (unif (Y (lab a)))]
      refine congrArg _ (funext fun k => ?_)
      rw [Proof.mean_unif_update (lab a)]
      refine congrArg _ (funext fun v => ?_)
      conv_rhs => rw [Proof.mean_unif_update (lab a)]
      rw [← mean_const (unif (Y (lab a))) (mean (unif ((l : L) → Y l)) _)]
      refine congrArg _ (funext fun u => congrArg _ (funext fun g => ?_))
      rw [hΦ, hΦ]
      refine congrArg (Φ · g) (funext fun b => ?_)
      by_cases e : b = a
      · subst e; simp [ha]
      · simp [e, update_of_ne (inj.ne e)]
  simpa using step univ

/-- **A finite table may be drawn at the start.** -/
theorem aside_eager [Fintype L] [i : Fintype ((l : L) → Y l)] (D : Prog (O ⊕ L) (Two RO Y) α) :
    (aside (fun l => unif (Y l)) D).Same (sample (unif ((l : L) → Y l)) >>= fun g => D.via (answering g)) := by
  have e := Proof.mixed_eager (K := Unit) (N := Unit) (fun _ l => Classical.arbitrary (Y l)) (fun _ => ()) univ D
  simp only [mem_univ, if_true] at e
  refine ((Same.sample_const (unif (Unit → Unit)) _).symm.trans (.trans (.of_eq ?_) e)).trans (Same.sample_const _ _)
  refine congrArg (sample _ >>= ·) (funext fun k => congrArg (Prod.fst <$> ·) ?_)
  congr; funext c T
  rcases c with y | l
  · rfl
  · simp only [mixing, mem_univ, if_true]; rfl
/-- With no key replaced, each label is answered under its key. -/
theorem mixed_none [Fintype N] [Fintype K] [Nonempty K] (F : K → (l : L) → Y l) (key : L → N) (D : Prog (O ⊕ L) (Two RO Y) α) :
    mixed F key ∅ D = sample (unif (N → K)) >>= fun k => D.via (answering fun l => F (k (key l)) l) := by
  refine congrArg _ (funext fun k => ?_)
  rw [show mixing (RO := RO) F key ∅ k = fun c t => (·, t) <$> answering (fun l => F (k (key l)) l) c from ?_, serve_still, Functor.map_map, id_map']
  funext c t
  rcases c with y | l
  · rfl
  · simp only [mixing, notMem_empty, if_false]; rfl
/-- With all keys that are asked replaced, each label gets a uniform answer. -/
theorem mixed_all [Fintype N] [Fintype K] [Nonempty K] (F : K → (l : L) → Y l) (key : L → N) (S : Finset N) {D : Prog (O ⊕ L) (Two RO Y) α}
    (h : D.Calls (Sum.elim (fun _ => false) fun l => key l ∉ S) 0) : (mixed F key S D).Same (aside (fun l => unif (Y l)) D) := by
  refine .trans (.of_eq (congrArg (sample (unif (N → K)) >>= ·) (funext fun k => congrArg (Prod.fst <$> ·) ?_))) (Same.sample_const _ _)
  generalize (fun _ => none : (l : L) → Option (Y l)) = T
  induction D generalizing T with
  | ret => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) T)
  | ask c f ih =>
    have e : mixing (RO := RO) F key S k c T = keeps (fun l => unif (Y l)) c T := by
      rcases c with y | l
      · rfl
      · have : key l ∈ S := by simpa using h.1
        simp only [mixing, this, if_true]; rfl
    rw [ask_eq, serve_seq, serve_seq, serve_call, serve_call, e]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using h.2 r.1) r.2)

/-- Each call of the second family is a read of an entry. -/
def reading (lab : L' → L) (rd : (d : L') → Y (lab d) → V d) : (c : O ⊕ L') → Prog (O ⊕ L) (Two RO Y) (Two RO V c)
  | .inl y => call (R := Two RO Y) (.inl y)
  | .inr d => rd d <$> call (R := Two RO Y) (.inr (lab d))
/-- **Values that are read near uniform cost `δ` for each call.** -/
theorem aside_near [∀ d, Fintype (V d)] [∀ d, Nonempty (V d)] {lab : L' → L} (inj : Injective lab) (rd : (d : L') → Y (lab d) → V d) {δ : ℝ} (pos : 0 ≤ δ)
    (near : ∀ d, statDist ((unif _).map (rd d)) (unif _) ≤ δ) (E : Env O RO) {x : Prog (O ⊕ L') (Two RO V) Prop} {n : ℕ} (hx : x.Calls Sum.isRight n) :
    E.Pr (aside (fun l => unif (Y l)) (x.via (reading lab rd))) ≤ E.Pr (aside (fun d => unif (V d)) x) + n * δ := by
  have key := Env.law_le_run (E.served (fun c T => (reading lab rd c).serve (keeps fun l => unif (Y l)) T) fun _ => none)
    (E.served (keeps fun d => unif (V d)) fun _ => none) (Inv := fun _ s t => s.2 = t.2 ∧ ∀ d, t.1 d = (s.1 (lab d)).map (rd d))
    (c := fun c => c.isRight.toNat) (κ := 1) (δ := .ofReal δ) le_rfl (E.start.map fun s => ((fun _ => none, s), (fun _ => none, s)))
    (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl) (n := n) ?_ ?_ (Spent.of_calls hx)
  · rw [aside, aside, serve_via]
    refine (Env.pr_le_of_law (E := E) E (k := 1) (e := n * δ) zero_le_one (by positivity) ?_).trans_eq (by rw [one_mul])
    rw [Env.law_serve, Env.law_serve]
    simpa [ENNReal.ofReal_mul] using key
  · intro u hu
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    exact ⟨rfl, fun _ => rfl⟩
  rintro (y | d) ⟨T, s⟩ ⟨T', _⟩ m - ⟨rfl, h⟩
  · simp only [Env.served, under, reading, serve_call, keeps, lawWith_map, lawWith_call, PMF.map_comp]
    simpa using (Coupled.refl (E.answer y s)).mono (fun a b e => by subst e; exact ⟨rfl, rfl, h⟩) le_rfl le_rfl |>.map
  · have hd : T' d = (T (lab d)).map (rd d) := h d
    simp only [Env.served, under, reading, serve_map, serve_call, keeps, hd]
    rcases e : T (lab d) with _ | v
    · simp only [Option.map_none, lawWith_map, lawWith_sample, PMF.map_comp, Sum.isRight_inr, Bool.toNat_true, pow_one, Nat.cast_one, one_mul]
      refine Coupled.map ((Coupled.of_map (Rel := Eq) (f := rd d) (g := id) (by rw [PMF.map_id]; exact .of_statDist (near d))).mono ?_ le_rfl le_rfl)
      rintro a _ rfl
      refine ⟨rfl, rfl, fun d' => ?_⟩
      by_cases z : d' = d
      · subst z; simp
      · simpa [update_of_ne z, update_of_ne (inj.ne z)] using h d'
    · simp only [Option.map_some, map_pure, lawWith_pure, PMF.pure_map]
      exact Coupled.mono (k := 1) (ε := 0) (Coupled.pure ⟨rfl, rfl, h⟩) (fun _ _ r => r) (by simp) zero_le

end MoulinCores.Run.Streams
