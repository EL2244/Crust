import Common.Tools.Mean
import Rime.Proof.OpenSessions.OnceKeep
open Common.Hop
noncomputable section
namespace Rime.Sess.Once
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {α β : Type}

theorem avg_then (p : PMF α) (f : α → PMF β) (φ : β → ℝ≥0∞) : avg (p.bind f) φ = avg p fun a => avg (f a) φ := avg_bind ..
def eps : ℝ≥0∞ := (2 ^ 384)⁻¹
theorem hit (l : List Seed) : avg (unif Seed) (fun x => ind (x ∈ l)) ≤ l.length * eps := by
  have := mean_unif_set {x : Seed | x ∈ l} l.length (by
    rw [show {x : Seed | x ∈ l} = l.toFinset by ext; simp, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast List.toFinset_card_le l)
  rw [card_Seed, div_eq_mul_inv] at this
  exact this
theorem restrict {ι κ Y : Type} [Fintype κ] [Fintype Y] [Nonempty Y] [Fintype (κ → Y)] [Fintype (ι → Y)] {e : ι → κ}
    (he : Injective e) (g : (ι → Y) → ℝ≥0∞) : avg (unif (κ → Y)) (fun s => g (s ∘ e)) = avg (unif (ι → Y)) g := by
  let E : (κ → Y) ≃ (ι → Y) × ({k // k ∉ Set.range e} → Y) := (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) fun _ => Y).trans
    (.prodCongr (.arrowCongr (Equiv.ofInjective e he).symm (.refl Y)) (.refl _))
  refine (mean_unif_congr E fun y => g y.1).trans ((mean_unif_prod _).trans ?_)
  exact congrArg _ (funext fun y => avg_const _ (g y))
theorem hit_first (l : List Seed) [Fintype (Index ℓ → Seed × Seed)] :
    avg (unif (Index ℓ → Seed × Seed)) (fun s => ind ((s 0).1 ∈ l)) ≤ l.length * eps := by
  refine le_of_eq_of_le ?_ (hit l)
  refine (mean_unif_congr (Equiv.funSplitAt (0 : Index ℓ) (Seed × Seed)) fun y => ind (y.1.1 ∈ l)).trans ?_
  rw [mean_unif_prod, mean_unif_prod]
  simp only [← avg_eq_mean, avg_const]
theorem avg_but {q : PMF α} {F F' : α → ℝ≥0∞} {bad : α → Prop} {c : ℝ≥0∞} (one : ∀ a, F a ≤ 1)
    (h : ∀ a, ¬ bad a → F a ≤ F' a) (b : avg q (fun a => ind (bad a)) ≤ c) : avg q F ≤ avg q F' + c := by
  refine (avg_le_avg (F' := fun a => F' a + ind (bad a)) fun a _ => ?_).trans ?_
  · unfold ind; split
    · exact (one a).trans le_add_self
    · exact (h a ‹_›).trans le_self_add
  · simp only [avg, mul_add, ENNReal.tsum_add] at b ⊢; exact add_le_add le_rfl b
theorem Trip.draw {P : Kept ℓ W → Tab (VL ℓ W) → Prop} (q : PMF α) (bad : α → Prop) {c : ℝ≥0∞}
    (b : avg q (fun a => ind (bad a)) ≤ c) :
    Trip P (up (sample q)) (up (sample q)) (fun a K T => P K T ∧ ¬ bad a) c := fun K T T' F F' k ag one _ le => by
  simp only [left, right, run_up, sample, lazyT_map, lazyT_draw, lazyT_ret, avg_map, avg_then, avg_pure, comp]
  exact avg_but (fun _ => one _) (fun a h => le _ _ _ _ ag ⟨k, h⟩) b

abbrev Log (ℓ : Line) (W : World ℓ.n) := List ((Pt ℓ W ⊕ Bytes) × Dig)
def Made (l : Log ℓ W) (i : Parties ℓ) (u : Dig) (x : Seed) : Prop :=
  ∃ gid list, (.inl (.handle list), u) ∈ l ∧ (.inl (.ns gid i 0 x), (list 0).1) ∈ l
def Read (T : Tab (VL ℓ W)) (i : Parties ℓ) (tau : Dig) : Prop := T (.own i (.dither tau)) ≠ none ∨ T (.own i (.sd tau)) ≠ none ∨
  T (.own i (.rnd tau)) ≠ none ∨ T (.own i (.coins tau)) ≠ none
def Cells (fs xs : List Seed) (Live : Seed → Prop) (K : Kept ℓ W) (T : Tab (VL ℓ W)) : Prop :=
  (∀ i lab, T (.own i (.seeds lab)) ≠ none → ∃ gid, ∃ f ∈ fs, (.inl (.offer gid i f), lab) ∈ K.log) ∧
  ∀ i tau, Read T i tau → ∃ x ∈ xs, ¬ Live x ∧ ∃ gid u salt S, (.inl (.tau gid i u salt S), tau) ∈ K.log ∧ Made K.log i u x
theorem Made.mono {l l' : Log ℓ W} {i u x} (h : Made l i u x) (e : l ⊆ l') : Made l' i u x :=
  let ⟨g, s, a, b⟩ := h; ⟨g, s, e a, e b⟩
variable {fs xs fs' xs' : List Seed} {Live Live' : Seed → Prop} {K K' : Kept ℓ W} {T T' : Tab (VL ℓ W)} {L : Log ℓ W}
theorem Cells.mono (h : Cells fs xs Live K T) (e : K.log ⊆ K'.log) (s : Same T T') (a : fs ⊆ fs') (b : xs ⊆ xs')
    (c : ∀ x ∈ xs, Live' x → Live x) : Cells fs' xs' Live' K' T' := by
  refine ⟨fun i lab r => ?_, fun i tau r => ?_⟩
  · obtain ⟨g, f, m, n⟩ := h.1 i lab (s i _ ▸ r); exact ⟨g, f, a m, e n⟩
  · obtain ⟨x, m, n, g, u, salt, S, p, q⟩ := h.2 i tau (by simpa only [Read, s i] using r)
    exact ⟨x, b m, fun y => n (c x m y), g, u, salt, S, e p, q.mono e⟩
theorem Cells.grow (h : Cells fs xs Live K T) (e : K.log ⊆ K'.log) (s : Same T T') : Cells fs xs Live K' T' :=
  h.mono e s (List.Subset.refl _) (List.Subset.refl _) fun _ _ => id
theorem Agree.put {T' : Tab (Low ℓ W)} (h : Agree T T') {d} (i u v) : Agree (@update _ _ d T (.own i u) v) T' :=
  ⟨fun x => (put_other (by simp)).trans (h.1 x), fun y => (put_other (by simp)).trans (h.2 y)⟩

theorem seeds_cell (few : ℓ.K + 4 ≤ 160) {gid lab : Dig} {i : Parties ℓ} {f : Seed} :
    Trip (fun K T => (L ⊆ K.log ∧ Cells fs xs Live K T) ∧ f ∉ fs ∧ (.inl (.offer gid i f), lab) ∈ K.log)
    (up ((fun s (k : Index ℓ) => s (.ofNat _ k)) <$> call (R := VL ℓ W) (.own i (.seeds lab)))) (up (sample (unif _)))
    (fun s K T => L ⊆ K.log ∧ (s 0).1 ∉ xs ∧ ∃ f, Cells (f :: fs) xs Live K T) (xs.length * eps) := by
  refine Trip.clash (grows_up _ _) fun K T T' F F' ⟨⟨⟨l, c⟩, nf, lg⟩, cl⟩ ag one _ le => ?_
  have e : T (.own i (.seeds lab)) = none := by
    by_contra n
    obtain ⟨g', f', m, lg'⟩ := c.1 i lab n
    have := cl _ lg _ lg' rfl
    simp only [Sum.inl.injEq, Point.offer.injEq] at this
    exact nf (this.2.2 ▸ m)
  have inj : Injective fun k : Index ℓ => (Fin.ofNat 160 k : Fin 160) := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; have := a.2; have := b.2
    simp only [Fin.ofNat] at *; omega)
  simp only [left, right, run_up, sample, call, lazyT_map, lazyT_draw, lazyT_ask_none _ e, lazyT_ret, avg_map,
    avg_then, avg_pure, comp]
  rw [← restrict inj]
  refine avg_but (bad := fun s : Fin 160 → Seed × Seed => (s (Fin.ofNat 160 (0 : Index ℓ))).1 ∈ xs) (fun _ => one _)
    (fun s h => le _ _ _ _ (ag.put ..) ⟨l, h, f, fun i' lab' r => ?_, fun i' tau r => ?_⟩) ?_
  · by_cases z : Dealt.Ora.own (T := Sig ℓ W) i' (.seeds lab') = .own i (.seeds lab)
    · cases z; exact ⟨gid, f, List.mem_cons_self, lg⟩
    · obtain ⟨g', f', m, n⟩ := c.1 i' lab' (by rwa [put_other z] at r); exact ⟨g', f', List.mem_cons_of_mem _ m, n⟩
  · exact c.2 i' tau (by rwa [Read, put_other (by simp), put_other (by simp), put_other (by simp), put_other (by simp)] at r)
  · have := hit_first (ℓ := ℓ) xs
    rw [← restrict inj] at this; exact this
theorem leaves_look {Q : Type} {R : Q → Type} {m : Sim ℓ W R} {x : Pt ℓ W} {P : x.Ans × Kept ℓ W → Prop}
    (h : ∀ v, P (v, (mark x v).elim K (K.note (.inl x)))) : Leaves P (look m x K) := leaves_map _ h
theorem seeds_trip (few : ℓ.K + 4 ≤ 160) (gid : Dig) (i : Parties ℓ) :
    Trip (fun K T => L ⊆ K.log ∧ Cells fs xs Live K T) (real.seeds gid i) ((fresh ℓ W).seeds gid i)
    (fun s K T => L ⊆ K.log ∧ (s 0).1 ∉ xs ∧ ∃ f, Cells (f :: fs) xs Live K T) (fs.length * eps + (0 + xs.length * eps)) := by
  refine Trip.bind (Trip.draw (unif Seed) (· ∈ fs) (hit fs)) (fun f => ?_)
    fun _ => closed_grows.bind (grows_look _ _) fun _ => grows_up _ _
  refine Trip.bind (Trip.keep (fun K => Keep.map _ (keep_s (.offer gid i f))) fun K _ h => ?_)
    (fun lab => seeds_cell (gid := gid) (lab := lab) (f := f) few) fun _ => grows_up _ _
  refine leaves_look fun v T₁ s => ?_
  have e : K.log ⊆ (K.note (.inl (.offer gid i f)) v).log := List.subset_cons_self ..
  exact ⟨⟨List.Subset.trans h.1.1 e, h.1.2.grow e s⟩, h.2, List.mem_cons_self⟩
theorem coins_trip {gid u tau : Dig} {salt S} {i : Parties ℓ} {x : Seed} (live : Live x) (mem : x ∈ xs) :
    Trip (fun K T => L ⊆ K.log ∧ Cells fs xs Live K T ∧ (.inl (.tau gid i u salt S), tau) ∈ K.log ∧ Made K.log i u x)
    (up (real.coins i tau)) (up ((fresh ℓ W).coins i tau))
    (fun _ K T => L ⊆ K.log ∧ Cells fs xs (fun y => Live y ∧ y ≠ x) K T) 0 := by
  refine Trip.clash (grows_up _ _) fun K T T' F F' ⟨⟨l, c, lg, md⟩, cl⟩ ag one _ le => ?_
  have e : ¬ Read T i tau := fun r => by
    obtain ⟨y, -, n, g', u', salt', S', lg', g₂, s₂, a₂, b₂⟩ := c.2 i tau r
    obtain ⟨g₁, s₁, a₁, b₁⟩ := md
    have := cl _ lg _ lg' rfl
    simp only [Sum.inl.injEq, Point.tau.injEq] at this
    obtain ⟨-, -, rfl, -⟩ := this
    have := cl _ a₁ _ a₂ rfl
    simp only [Sum.inl.injEq, Point.handle.injEq] at this
    subst this
    have := cl _ b₁ _ b₂ rfl
    simp only [Sum.inl.injEq, Point.ns.injEq] at this
    exact n (this.2.2.2 ▸ live)
  simp only [Read, not_or, not_not] at e
  rw [add_zero]
  change avg (lazyT _ (.ask (Dealt.Ora.own i (.dither tau)) _) T) F ≤ avg (lazyT _ (.draw (unif Coins) _) T') F'
  rw [lazyT_draw, avg_then, avg_eq_mean (unif Coins), mean_unif_prod, lazyT_ask_none _ e.1, avg_then]
  refine avg_le_avg fun a _ => ?_
  change avg (lazyT _ (.ask (Dealt.Ora.own i (.sd tau)) _) _) F ≤ _
  rw [mean_unif_prod, lazyT_ask_none _ ((put_other (by simp)).trans e.2.1), avg_then]
  refine avg_le_avg fun b _ => ?_
  change avg (lazyT _ (.ask (Dealt.Ora.own i (.rnd tau)) _) _) F ≤ _
  rw [mean_unif_prod, lazyT_ask_none _ ((put_other (by simp)).trans ((put_other (by simp)).trans e.2.2.1)), avg_then]
  refine avg_le_avg fun d _ => ?_
  change avg (lazyT _ (.ask (Dealt.Ora.own i (.coins tau)) _) _) F ≤ _
  rw [lazyT_ask_none _ ((put_other (by simp)).trans ((put_other (by simp)).trans ((put_other (by simp)).trans e.2.2.2))), avg_then]
  refine avg_le_avg fun y _ => ?_
  refine (avg_pure _ _).trans_le ((le (a, b, d, y) K _ T' ((((ag.put ..).put ..).put ..).put ..)
    ⟨l, fun i' lab r => ?_, fun i' tau' r => ?_⟩).trans_eq (avg_pure _ _).symm)
  · exact c.1 i' lab (by rwa [put_other (by simp), put_other (by simp), put_other (by simp), put_other (by simp)] at r)
  · by_cases z : i' = i ∧ tau' = tau
    · obtain ⟨rfl, rfl⟩ := z; exact ⟨x, mem, fun h => h.2 rfl, gid, u, salt, S, lg, md⟩
    · have z' : ¬ (i' = i ∧ tau' = tau) := z
      obtain ⟨y, m, n, r⟩ := c.2 i' tau' (by
        unfold Read at r ⊢
        repeat rw [put_other (by simp [z'])] at r
        exact r)
      exact ⟨y, m, fun h => n h.1, r⟩
end Rime.Sess.Once
