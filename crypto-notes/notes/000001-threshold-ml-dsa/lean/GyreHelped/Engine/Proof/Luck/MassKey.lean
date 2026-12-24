import GyreHelped.Engine.Proof.Luck.MassKeyShape
import GyreHelped.Engine.Proof.Luck.MassSign
/-! # The mass of a key generation

Each honest helper's key generation is the plan on vectors of points read at its own point. An armed coin is then a seen coin of
batch 1, the coin of the test of form, or a seen coin of batch 2 after a beginning that all honest helpers share (`armed_key`). The
caps of `MassBatch` bound the two batches tag by tag, and `Key.FormSound` bounds the test of form. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Finset Function Common Polynomial
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField}

theorem Cut.append_left {κ : ℕ} {V : List (Input κ)} (h : Cut V) (X : List (Input κ)) : Cut (X ++ V) :=
  let ⟨W, e, hV, he⟩ := h; ⟨X ++ W, e, by rw [hV, List.append_assoc], he⟩

section Embedded
variable {S α : Type} [AddCommGroup S] [Module Fq S] {g : Geometry}
/-- An armed coin of a batch that begins after the inputs `X` is seen on the batch's plan. -/
theorem seen_of_armed {B : Batch p g.κ} {P : Plan g.κ S α} {ev : Fin p.M → S →ₗ[Fq] Fq} {X Y V : List (Input g.κ)} {t : Tag}
    (h : B.Armed (X ++ V) t) (hc : ∃ k, P.run V = .coin t k) (hY : ∀ W, B.echoed W → W <+: X ++ Y)
    (hl : ∀ T v k, P.run T = .list v k → ∀ b, b ∉ p.Ch →
      (∃ f ∈ B.plan b, ∃ k', f (X ++ T) = .list (v.map (Prod.map (ev b) id)) k') ∧
      ∀ W ps, B.echoed W → X ++ T ++ [.listed ps] <+: W → Batch.Through b (v.map (Prod.map (ev b) id)) ps) :
    CoinSeen P ev Y V t := by
  obtain ⟨W, hW, -, -, hcut, hlist, -, -⟩ := h.split
  refine ⟨hc, ?_⟩
  rintro V₀ ps Z rfl hV₀ -
  refine ⟨(List.prefix_append_right_inj X).1 ((hcut _ (hV₀.append_left X) ⟨[.echoed, .listed ps] ++ Z, by simp⟩).trans (hY W hW)),
    fun v k hr b hb => ?_⟩
  obtain ⟨⟨f, hf, k', e⟩, h2⟩ := hl _ v k hr b hb
  rcases hlist (X ++ (V₀ ++ [.echoed])) ps ⟨Z, by simp⟩ with h1 | h1
  · exact h2 W ps hW h1
  · have := h1 b hb f hf
    rwa [e] at this
variable {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {n nC : ℕ} {τ τ' : ℕ → S} {c : Circ g.κ S α} {V : List (Input g.κ)}
theorem batch_pass_takes {a : α} (h : (batch g pub n nC τ τ' c).run V = .pass a) : 2 ≤ takesIn V := by
  obtain ⟨V₁, δ, ps, -, -, -, -, rfl, ⟨k, hk⟩, -⟩ := Shape.batch_pass_degree g pub n nC τ τ' c h
  exact (Shape.batch_coin_takes g pub n nC τ τ' c hk).trans (takesIn_le (List.prefix_append _ _))
theorem batch_coin_cut {t : Tag} {k} (h : (batch g pub n nC τ τ' c).run V = .coin t k) : t ≠ .form ∧ ∃ V₀, Cut V₀ ∧ V₀ <+: V := by
  obtain ⟨-, V₀, v, ps, j, K, hcut, -, -, -, ⟨rfl, -, rfl, -⟩ | ⟨rfl, ⟨ρ, rfl⟩, -⟩⟩ := batch_coinAt g pub n τ τ' nC c h <;>
    exact ⟨by simp, V₀, hcut, List.prefix_append _ _⟩
end Embedded

section Vec
variable (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) (r : Run p)
/-- A helper's points of the sharings of its take `k`, at its view. -/
def keyHeld (k : ℕ) (b : Fin p.M) : ℕ → Fq := ((s.keyProc (.inl b) r).map fun y => (y.held ω (.inr ()) y.view k).1).getD 0
/-- A helper's points of the forms, at its view. -/
def keyForms (b : Fin p.M) : Key.Forms Fq p.N p.M L.ℓ sl.d :=
  ((s.keyProc (.inl b) r).map fun y => y.forms sl ω y.view).getD ⟨0, 0, 0, 0⟩
/-- Where a helper's key generation stands at a view. -/
def keyPlans (b : Fin p.M) (V : List (Input 1)) : Plan 1 Fq (KeyOut p L sl) :=
  ((s.keyProc (.inl b) r).map fun y => y.keyAt E sl ω V).getD .stop
/-- All helpers' points of the forms, as vectors. -/
def vecForms {N ℓ d : ℕ} (F : Fin p.M → Key.Forms Fq N p.M ℓ d) : Key.Forms (Fin p.M → Fq) N p.M ℓ d :=
  ⟨fun i e c b => (F b).key i e c, fun l i e c b => (F b).keyAt l i e c, fun a k b => (F b).blind a k,
    fun l a k b => (F b).blindAt l a k⟩
/-- All helpers' points of take `k`, as vectors: at their own views, and at the view `T`. -/
def fTape (k : ℕ) : ℕ → Fin p.M → Fq := fun u b => keyHeld ω s r k b u
@[inherit_doc fTape]
def kTape (T : List (Input 1)) (k : ℕ) : ℕ → Fin p.M → Fq :=
  fun u b => ((s.keyProc (.inl b) r).map fun y => (y.held ω (.inr ()) T k).1).getD 0 u
/-- All helpers' points of the forms at the view `T`. -/
def kForms (T : List (Input 1)) : Key.Forms (Fin p.M → Fq) p.N p.M L.ℓ sl.d :=
  vecForms fun b => ((s.keyProc (.inl b) r).map fun y => y.forms sl ω T).getD ⟨0, 0, 0, 0⟩
/-- Key generation on vectors, as held at the view `T`. -/
abbrev keyVec (T : List (Input 1)) := keyAll sl p.N p.M p.h p.levels E (pubAll p 1) (kForms sl ω s r T) (kTape ω s r T 1)
  (kTape ω s r T 2) (kTape ω s r T 3) (kTape ω s r T 4)
/-- Key generation on vectors, as the helpers hold it at their own views. -/
abbrev keyFull := keyAll sl p.N p.M p.h p.levels E (pubAll p 1) (vecForms (keyForms sl ω s r)) (fTape ω s r 1) (fTape ω s r 2)
  (fTape ω s r 3) (fTape ω s r 4)
/-- Its batch 1. -/
abbrev oneVec := batchOne p.M p.h (pubAll p 1) (fTape ω s r 1) (fTape ω s r 2)
/-- Its batch 2. -/
abbrev twoVec (o : Key.Out1 (Fin p.M → Fq)) (pr : List Fq[X]) :=
  batchTwo sl p.N p.M p.h E (pubAll p 1) (vecForms (keyForms sl ω s r)) (fTape ω s r 3) (fTape ω s r 4) o pr
/-- Every process of a helper in the run has made `m` takes. -/
def Took (m : ℕ) : Prop := ∀ b y, s.keyProc (.inl b) r = some y → m ≤ takesIn y.view

variable {E sl ω s r}
theorem keyAt_vec {b : Fin p.M} {y : Proc p 1} (hy : s.keyProc (.inl b) r = some y) (T : List (Input 1)) :
    y.keyAt E sl ω T = ((keyVec E sl ω s r T).run T).map (evAt b) (Key.Held.map (evAt b)) := by
  have e (k : ℕ) : evAt b ∘ kTape ω s r T k = (y.held ω (.inr ()) T k).1 := by
    funext u; simp [kTape, hy]
  have eF : (kForms sl ω s r T).map (evAt b) = y.forms sl ω T := by
    simp [kForms, vecForms, Key.Forms.map, hy]
  rw [Proc.keyAt, ← Plan.run_map]
  congr 1
  simp only [Proc.keyPlan, (keyProc_mem hy).2.1, keyAll, Plan.map]
  rw [Key.natural.2.2 Check.natural, e, e, e, e, eF]
  rfl
theorem kTape_eq {T : List (Input 1)} {k m : ℕ} (hT : k < takesIn T) (h : Took s r m) (hk : k < m) :
    kTape ω s r T k = fTape ω s r k := by
  funext u b
  unfold kTape fTape keyHeld
  rcases hy : s.keyProc (.inl b) r with _ | y
  · rfl
  · simp only [Option.map_some, Option.getD_some]
    rw [held_eq ω y _ hT (lt_of_lt_of_le hk (h b y hy))]
theorem kForms_eq {T : List (Input 1)} {m : ℕ} (hT : 0 < takesIn T) (h : Took s r m) (hm : 0 < m) :
    kForms sl ω s r T = vecForms (keyForms sl ω s r) := by
  unfold kForms keyForms
  congr 1
  funext b
  rcases hy : s.keyProc (.inl b) r with _ | y
  · rfl
  · simp only [Option.map_some, Option.getD_some]
    unfold Proc.forms
    split
    · rw [if_pos hT, if_pos (lt_of_lt_of_le hm (h b y hy))]
    · rfl
theorem takesIn_start (V : List (Input 1)) : takesIn ([.dealt, .taken] ++ V) = 1 + takesIn V := takesIn_append _ _

/-- A list of batch 1 on vectors is each helper's list. -/
theorem keyAt_one (h3 : Took s r 3) {T : List (Input 1)} {v k} (hl : (oneVec ω s r).run T = .list v k) {b : Fin p.M}
    {y : Proc p 1} (hy : s.keyProc (.inl b) r = some y) :
    ∃ k', y.keyAt E sl ω ([.dealt, .taken] ++ T) = .list (v.map (Prod.map (evAt b) id)) k' := by
  have h2 := Shape.batch_list_takes _ _ _ _ _ _ _ hl
  have hT := takesIn_start T
  rw [keyAt_vec hy, keyVec, keyAll_start, kTape_eq (k := 1) (by omega) h3 (by omega), kTape_eq (k := 2) (by omega) h3 (by omega),
    run_bind_of_ne_stop (by rw [hl]; simp), hl]
  exact ⟨_, rfl⟩
/-- After batch 1's pass, each helper lists its points of the kept coin sharings. -/
theorem keyAt_form (h3 : Took s r 3) {T : List (Input 1)} {o} (hl : (oneVec ω s r).run T = .pass (some o)) {b : Fin p.M}
    {y : Proc p 1} (hy : s.keyProc (.inl b) r = some y) : ∃ k', y.keyAt E sl ω ([.dealt, .taken] ++ T) =
      .list (((List.ofFn o.coins).map (·, p.h)).map (Prod.map (evAt b) id)) k' := by
  have h2 := batch_pass_takes hl
  have hT := takesIn_start T
  rw [keyAt_vec hy, keyVec, keyAll_start, kTape_eq (k := 1) (by omega) h3 (by omega), kTape_eq (k := 2) (by omega) h3 (by omega),
    run_bind_of_ne_stop (by rw [hl]; simp), hl]
  exact ⟨_, rfl⟩
theorem keyVec_eq (h5 : Took s r 5) {T : List (Input 1)} (hT : 5 ≤ takesIn T) : keyVec E sl ω s r T = keyFull E sl ω s r := by
  rw [keyVec, kTape_eq (k := 1) (by omega) h5 (by omega), kTape_eq (k := 2) (by omega) h5 (by omega),
    kTape_eq (k := 3) (by omega) h5 (by omega), kTape_eq (k := 4) (by omega) h5 (by omega), kForms_eq (by omega) h5 (by omega)]
/-- A list of batch 2 on vectors is each helper's list. -/
theorem keyAt_two (h5 : Took s r 5) {X T : List (Input 1)} (hX : 3 ≤ takesIn X) {o pr fin}
    (hpre : (keyFull E sl ω s r).run X = (twoVec E sl ω s r o pr).bind fin) {v k} (hl : (twoVec E sl ω s r o pr).run T = .list v k)
    {b : Fin p.M} {y : Proc p 1} (hy : s.keyProc (.inl b) r = some y) :
    ∃ k', y.keyAt E sl ω (X ++ T) = .list (v.map (Prod.map (evAt b) id)) k' := by
  have h2 := Shape.batch_list_takes _ _ _ _ _ _ _ hl
  rw [keyAt_vec hy, keyVec_eq h5 (by rw [takesIn_append]; omega), Shape.run_append, hpre, run_bind_of_ne_stop (by rw [hl]; simp), hl]
  exact ⟨_, rfl⟩
end Vec

section Armed
variable {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L} {r : Run p}

theorem key_members (hb : Basic E sl ω s) {W : List (Input 1)} (hW : (keyBatch E sl ω s r).echoed W) :
    (∀ b, b ∉ p.Ch → ∃ y, s.keyProc (.inl b) r = some y) ∧ ∀ b y, s.keyProc (.inl b) r = some y → W <+: y.view := by
  have mem : ∀ b, b ∉ p.Ch → ∃ y, s.keyProc (.inl b) r = some y ∧ W <+: y.view := fun b h =>
    let ⟨y, hy, hv, _⟩ := (hb.said b _ (hW b h)).2; ⟨y, hy, hv⟩
  refine ⟨fun b h => (mem b h).imp fun _ h => h.1, fun b y hy => ?_⟩
  obtain ⟨hm, hpa, -⟩ := keyProc_mem hy
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
  have := (hb.keys n y hn).1
  rw [hpa] at this
  obtain ⟨y', hy', hv⟩ := mem b this
  obtain rfl := Option.some.inj (hy.symm.trans hy')
  exact hv

/-- At a list that each helper's plan makes, with degrees below `M`: the helper's plan in the batch, and the list in an echoed
view. -/
theorem key_list (hp : p.Ok) (hb : Basic E sl ω s) (ex : ∀ b, b ∉ p.Ch → ∃ y, s.keyProc (.inl b) r = some y) {T : List (Input 1)}
    {v : List ((Fin p.M → Fq) × ℕ)} (hv : ∀ x ∈ v, x.2 < p.M)
    (hl : ∀ b y, s.keyProc (.inl b) r = some y → ∃ k', y.keyAt E sl ω T = .list (v.map (Prod.map (evAt b) id)) k') (b : Fin p.M)
    (h : b ∉ p.Ch) : (∃ f ∈ (keyBatch E sl ω s r).plan b, ∃ k', f T = .list (v.map (Prod.map (evAt b) id)) k') ∧
      ∀ W ps, (keyBatch E sl ω s r).echoed W → T ++ [.listed ps] <+: W → Batch.Through b (v.map (Prod.map (evAt b) id)) ps := by
  obtain ⟨y, hy⟩ := ex b h
  obtain ⟨k', e⟩ := hl b y hy
  refine ⟨⟨fun V => (y.keyAt E sl ω V).map id fun _ => (), by simp [keyBatch, hy], ?_⟩, fun W ps hW h1 => ?_⟩
  · dsimp only; rw [e]; simp [Plan.map]
  · obtain ⟨v', k'', Ls, hv', ho, rfl⟩ := hb.keyListed r b y _ ps hy (h1.trans ((key_members hb hW).2 b y hy))
    obtain rfl := (Plan.list.inj (hv'.symm.trans e)).1
    refine through_of_opens_mass hp ho fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact hv z hz

theorem h_lt_M (hp : p.Ok) : p.h < p.M := lt_of_lt_of_le hp.h_lt_honest ((card_le_univ _).trans (Fintype.card_fin _).le)

/-- **An armed coin of key generation** is a seen coin of batch 1, the coin of the test of form, or a seen coin of batch 2. -/
theorem armed_key (hp : p.Ok) (hb : Basic E sl ω s) {b₀ : Fin p.M} {y₀ : Proc p 1} (h₀ : b₀ ∉ p.Ch)
    (hy₀ : s.keyProc (.inl b₀) r = some y₀) {V : List (Input 1)} {t : Tag} (h : (keyBatch E sl ω s r).Armed V t) :
    Took s r 3 ∧ (∀ b, b ∉ p.Ch → ∃ y, s.keyProc (.inl b) r = some y) ∧
    ((∃ V', V = [.dealt, .taken] ++ V' ∧ t ≠ .form ∧ (∀ ps, Input.sealed ps ∉ V) ∧
        CoinSeen (g := Key.geo p.M p.h) (oneVec ω s r) evAt (y₀.view.drop 2) V' t) ∨
      (t = .form ∧ (∀ ps, Input.sealed ps ∉ V) ∧ ∃ V₁ o ps, V = [.dealt, .taken] ++ V₁ ++ [.echoed] ++ [.listed ps] ∧
        [.dealt, .taken] ++ V₁ <+: y₀.view ∧ (oneVec ω s r).run V₁ = .echo (.pass (some o)) ∧
        ∀ b, b ∉ p.Ch → Batch.Through b (((List.ofFn o.coins).map (·, p.h)).map (Prod.map (evAt b) id)) ps) ∨
      (t ≠ .form ∧ Took s r 5 ∧ ∃ V₁ o ps δ ps' pr pt V' fin Z, V = preTwo V₁ ps δ ps' pr pt ++ V' ∧
        y₀.view = preTwo V₁ ps δ ps' pr pt ++ Z ∧ (oneVec ω s r).run V₁ = .pass (some o) ∧
        (keyFull E sl ω s r).run (preTwo V₁ ps δ ps' pr pt) = (twoVec E sl ω s r o pr).bind fin ∧
        CoinSeen (g := Key.geo p.M p.h) (twoVec E sl ω s r o pr) evAt Z V' t)) := by
  obtain ⟨W, hW, -, hT, hcut, hlist, hlate, hc⟩ := h.split
  obtain ⟨ex, mem⟩ := key_members hb hW
  have tk : ∀ m, m ≤ takesIn V → Took s r m := fun m hm b y hy => by have := takesIn_le (mem b y hy); omega
  have dM : (Key.geo p.M p.h).D₀ < p.M := h_lt_M hp
  obtain ⟨k, hk⟩ := hc b₀ h₀ (fun V => (y₀.keyAt E sl ω V).map id fun _ => ()) (by simp [keyBatch, hy₀])
  rw [keyAt_vec hy₀, map_map] at hk
  obtain ⟨K, hK, -⟩ := Plan.map_eq_coin hk
  rcases key_coin hK with ⟨V', k, rfl, h1⟩ | ⟨V₁, o, ps, rfl, rfl, h1⟩ | ⟨V₁, o, ps, δ, ps', pr, pt, V', k, fin, rfl, h1, h2, h3⟩
  · have t2 := Shape.batch_coin_takes _ _ _ _ _ _ _ h1
    have t3 := takesIn_start V'
    have took := tk 3 (by omega)
    rw [kTape_eq (k := 1) (by omega) took (by omega), kTape_eq (k := 2) (by omega) took (by omega)] at h1
    obtain ⟨R, hR⟩ := (hcut [.dealt, .taken] ⟨[.dealt], .taken, rfl, trivial⟩ (List.prefix_append _ _)).trans (mem b₀ y₀ hy₀)
    refine ⟨took, ex, .inl ⟨V', rfl, (batch_coin_cut h1).1, fun ps hm => ?_, seen_of_armed (g := Key.geo p.M p.h) h ⟨k, h1⟩
      (fun W' hW' => ?_) fun T v k hl => key_list hp hb ex (fun x hx => ?_) fun b y hy => keyAt_one took hl hy⟩⟩
    · rcases List.mem_append.1 hm with hm | hm
      · simp at hm
      · exact batch_no_sealed (by rw [h1]; simp) ps hm
    · have := (key_members hb hW').2 b₀ y₀ hy₀
      rw [← hR] at this ⊢
      exact this
    · exact lt_of_eq_of_lt (Shape.batch_list_degree _ _ _ _ _ _ _ hl x hx) dM
  · have t2 := batch_pass_takes h1
    have t3 : takesIn ([.dealt, .taken] ++ V₁ ++ [.listed ps]) = 1 + takesIn V₁ := by
      rw [takesIn_append, takesIn_start]; rfl
    have took := tk 3 (by omega)
    rw [kTape_eq (k := 1) (by omega) took (by omega), kTape_eq (k := 2) (by omega) took (by omega)] at h1
    have ns := batch_no_sealed (h1.trans_ne (by simp))
    have hl := key_list hp hb ex (v := (List.ofFn o.coins).map (·, p.h))
      (fun x hx => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx; exact h_lt_M hp) fun b y hy => keyAt_form took h1 hy
    obtain ⟨V₀, δ, pl, -, -, -, -, rfl, -, he⟩ := Shape.batch_pass _ _ _ _ _ _ _ h1
    refine ⟨took, ex, .inr (.inl ⟨rfl, fun ps' hm => ?_, V₀ ++ [.echoed, .coin δ, .listed pl], o, ps, by simp, ?_, he,
      fun b hb' => ?_⟩)⟩
    · simp only [List.mem_append] at hm
      rcases hm with (hm | hm) | hm
      · simp at hm
      · exact ns ps' (List.mem_append.2 hm)
      · simp at hm
    · have := (hlate ([.dealt, .taken] ++ V₀ ++ [.echoed]) δ pl ⟨[.echoed, .listed ps], by simp⟩).trans (mem b₀ y₀ hy₀)
      simpa using this
    · rcases hlist _ ps List.prefix_rfl with h4 | h4
      · exact (hl b hb').2 W ps hW h4
      · obtain ⟨f, hf, k', e⟩ := (hl b hb').1
        have := h4 b hb' f hf
        rwa [e] at this
  · have t1 := batch_pass_takes h1
    have t2 := Shape.batch_coin_takes _ _ _ _ _ _ _ h3
    have t3 : takesIn (preTwo V₁ ps δ ps' pr pt) = 1 + takesIn V₁ := by
      rw [preTwo, takesIn_append, takesIn_append, takesIn_append, takesIn_start]; rfl
    have t5 := takesIn_append (preTwo V₁ ps δ ps' pr pt) V'
    have took := tk 5 (by omega)
    rw [kTape_eq (k := 1) (by omega) took (by omega), kTape_eq (k := 2) (by omega) took (by omega)] at h1 h2
    rw [kTape_eq (k := 3) (by omega) took (by omega), kTape_eq (k := 4) (by omega) took (by omega),
      kForms_eq (by omega) took (by omega)] at h2 h3
    obtain ⟨ht, V₀, hV₀, U, hU⟩ := batch_coin_cut h3
    obtain ⟨Z, hZ⟩ := (List.prefix_append (preTwo V₁ ps δ ps' pr pt) V₀).trans
      ((hcut _ (hV₀.append_left _) ⟨U, by rw [← hU, List.append_assoc]⟩).trans (mem b₀ y₀ hy₀))
    refine ⟨tk 3 (by omega), ex, .inr (.inr ⟨ht, took, V₁, o, ps, δ, ps', pr, pt, V', fin, Z, rfl, hZ.symm, h1, h2,
      seen_of_armed (g := Key.geo p.M p.h) h ⟨k, h3⟩ (fun W' hW' => ?_) fun T v k hl => key_list hp hb ex (fun x hx => ?_)
        fun b y hy => keyAt_two took (by omega) h2 hl hy⟩)⟩
    · rw [hZ]; exact (key_members hb hW').2 b₀ y₀ hy₀
    · exact lt_of_eq_of_lt (Shape.batch_list_degree _ _ _ _ _ _ _ hl x hx) dM
end Armed

section Mass
variable {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L} {r : Run p}

theorem preTwo_sealed {V₁ : List (Input 1)} (h : ∀ ps, Input.sealed ps ∉ V₁) (ps : List Fq[X]) (δ : Ext Fq)
    (ps' pr pt : List Fq[X]) (Z : List (Input 1)) :
    (∃ X, sealedAt (preTwo V₁ ps δ ps' pr pt ++ Z) 0 = some (X, pr)) ∧
      sealedAt (preTwo V₁ ps δ ps' pr pt ++ Z) 1 = some (preTwo V₁ ps δ ps' pr pt, pt) :=
  have := sealedAt_two (X := [.dealt, .taken] ++ V₁ ++ [.listed ps, .coin δ, .echoed, .listed ps']) (Z := Z)
    (fun x => by simpa using h x) pr pt
  ⟨⟨_, this.1⟩, this.2⟩
/-- Two beginnings of batch 2 on one view are one. -/
theorem preTwo_eq {V₁ V₁' Z Z' : List (Input 1)} {ps ps₀ ps' ps₀' pr pr' pt pt' : List Fq[X]} {δ δ' : Ext Fq}
    (h : ∀ x, Input.sealed x ∉ V₁) (h' : ∀ x, Input.sealed x ∉ V₁')
    (e : preTwo V₁ ps δ ps' pr pt ++ Z = preTwo V₁' ps₀ δ' ps₀' pr' pt' ++ Z') :
    preTwo V₁ ps δ ps' pr pt = preTwo V₁' ps₀ δ' ps₀' pr' pt' ∧ V₁ = V₁' ∧ pr = pr' ∧ Z = Z' := by
  have e1 := (preTwo_sealed h ps δ ps' pr pt Z).2
  rw [e, (preTwo_sealed h' ps₀ δ' ps₀' pr' pt' Z').2] at e1
  have e2 := (Prod.mk.inj (Option.some.inj e1)).1.symm
  refine ⟨e2, ?_, ?_, List.append_cancel_left (e2 ▸ e)⟩
  · exact List.append_cancel_left
      (List.append_inj' (List.append_inj' (List.append_inj' e2 rfl).1 rfl).1 rfl).1
  · exact Input.sealed.inj (List.singleton_inj.1 (List.append_inj' (List.append_inj' e2 rfl).1 rfl).2)

theorem keyBad_one {V : List (Input 1)} {t : Tag} (ht : t ≠ .form) (h : ∀ ps, Input.sealed ps ∉ V) :
    keyBad E sl ω s r V t = soundBad (Key.geo p.M p.h) Key.tapeLen Key.showLen (laneTape (κ := 1) (keyHeld ω s r 1))
      (laneTape (κ := 1) (keyHeld ω s r 2)) (Key.circuit LinearMap.id (laneTape (κ := 1) (keyHeld ω s r 1))) (V.drop 2) ∪
      if t = .degree then degreeBad p.h Key.tapeLen (keyHeld ω s r 1) (sentAfter (keyPlans E sl ω s r) V) else ∅ := by
  unfold keyBad
  simp only [if_neg ht, sealedAt_eq, seals_of_none h, List.getElem?_nil]
  rfl
theorem keyBad_two {V₁ : List (Input 1)} (h : ∀ ps, Input.sealed ps ∉ V₁) (ps : List Fq[X]) (δ : Ext Fq)
    (ps' pr pt : List Fq[X]) : ∃ K base, ∀ V t, t ≠ .form → keyBad E sl ω s r (preTwo V₁ ps δ ps' pr pt ++ V) t =
      soundBad (Key.geo p.M p.h) (p.N * 256 * sl.d) (p.N * 256 * sl.d) (laneTape (κ := 1) (keyHeld ω s r 3))
        (laneTape (κ := 1) (keyHeld ω s r 4))
        (Key.products LinearMap.id sl p.N K base (laneTape (κ := 1) (keyHeld ω s r 3))) V ∪
      if t = .degree then degreeBad p.h (p.N * 256 * sl.d) (keyHeld ω s r 3)
        (sentAfter (keyPlans E sl ω s r) (preTwo V₁ ps δ ps' pr pt ++ V)) else ∅ := by
  refine ⟨fun i a c => throughLanes 1 (p.J (p.h + 1)) fun b => (keyForms sl ω s r b).key i a c,
    sl.baseAt (E (Key.rhoOf (Key.atZero 32 pr))) fun i => throughLanes 1 (p.J (p.h + 1)) fun b =>
      ((batch1Out ω s b r).map (·.s1 i)).getD 0, fun V t ht => ?_⟩
  obtain ⟨⟨X, e0⟩, e1⟩ := preTwo_sealed h ps δ ps' pr pt V
  unfold keyBad
  simp only [if_neg ht, e0, e1, List.drop_left]
  rfl

theorem sentAfter_key {T : List (Input 1)} {δ : Ext Fq} {v : List ((Fin p.M → Fq) × ℕ)} {a : Fin p.M} {y : Proc p 1}
    (hy : s.keyProc (.inl a) r = some y) (h : ∃ k', y.keyAt E sl ω (T ++ [.coin δ]) = .list (v.map (Prod.map (evAt a) id)) k') :
    sentAfter (keyPlans E sl ω s r) T δ a = v.map fun x => evAt a x.1 := by
  obtain ⟨k', e⟩ := h
  unfold sentAfter keyPlans
  simp only [hy, Option.map_some, Option.getD_some, e]
  simp

theorem one_budget {S : Type} [AddCommGroup S] [Module Fq S] (M h : ℕ) (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ τ' : ℕ → S)
    (σ σ' : ℕ → Fin 1 → Fq) (V : List (Input 1)) (m : ℕ) :
    ((batchOne M h LinearMap.id σ σ').run V).budget m = ((batchOne M h pub τ τ').run V).budget m := by
  refine budget_eq Check.natural (g := Key.geo M h) LinearMap.id pub _ _ σ σ' τ τ' _ _
    (Option.map (Key.Out1.map (0 : (Fin 1 → Fq) →ₗ[Fq] Unit))) (Option.map (Key.Out1.map (0 : S →ₗ[Fq] Unit))) ?_ V m
  rw [← Key.natural.1, ← Key.natural.1]
  congr 1 <;> exact Subsingleton.elim _ _
theorem two_budget {S : Type} [AddCommGroup S] [Module Fq S] (M h N : ℕ) (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ τ' : ℕ → S)
    (σ σ' : ℕ → Fin 1 → Fq) (K base) (K' base') (V : List (Input 1)) (m : ℕ) :
    ((batch (Key.geo M h) LinearMap.id (N * 256 * sl.d) (N * 256 * sl.d) σ σ'
      (Key.products LinearMap.id sl N K base σ)).run V).budget m =
    ((batch (Key.geo M h) pub (N * 256 * sl.d) (N * 256 * sl.d) τ τ' (Key.products pub sl N K' base' τ)).run V).budget m := by
  refine budget_eq Check.natural (g := Key.geo M h) LinearMap.id pub _ _ σ σ' τ τ' _ _
    (fun x i p c => (0 : (Fin 1 → Fq) →ₗ[Fq] Unit) (x i p c)) (fun x i p c => (0 : S →ₗ[Fq] Unit) (x i p c)) ?_ V m
  rw [← Key.natural.2.1, ← Key.natural.2.1]
  congr 1 <;> exact Subsingleton.elim _ _

/-- The most bad values of a key generation's coins, by whether a sealed list came before and by tag. -/
def keyCap (p : Setup) {L : Layer.LockField} (sl : Key.Slots L) : Bool × Tag → ℕ
  | (false, t) => cap Key.tapeLen t + if t = .form then p.N * L.ℓ * sl.d else 0
  | (true, t) => cap (p.N * 256 * sl.d) t
theorem tsum_keyCap : ∑' x, (keyCap p sl x : ℝ≥0∞) ≤ 2 * (2 ^ 24 + 256) + p.N * L.ℓ * sl.d := by
  rw [ENNReal.tsum_prod', tsum_fintype, Fintype.sum_bool]
  simp only [keyCap, Nat.cast_add, Nat.cast_ite, Nat.cast_zero]
  rw [ENNReal.tsum_add, tsum_ite_eq]
  calc _ ≤ (2 ^ 24 + 256) + ((2 ^ 24 + 256) + ((p.N * L.ℓ * sl.d : ℕ) : ℝ≥0∞)) := by gcongr <;> exact tsum_cap _
    _ = _ := by push_cast; ring
theorem sealed_mem_hashed {κ : ℕ} {V : List (Input κ)} {ps : List Fq[X]} : Input.sealed ps ∈ Input.hashed V ↔ .sealed ps ∈ V := by
  simp [Input.hashed]
end Mass

theorem echo_pass_eq {κ : ℕ} {S α : Type} {c : Plan κ S α} {V V' : List (Input κ)} {a a' : α} (h : c.run V = .echo (.pass a))
    (h' : c.run V' = .echo (.pass a')) (hV : V <+: V') : V = V' := by
  obtain ⟨Z, rfl⟩ := hV
  rw [Shape.run_append, h] at h'
  have stop : ∀ W : List (Input κ), (Plan.stop : Plan κ S α).run W ≠ .echo (.pass a') := fun W => by rw [Shape.run_stop]; simp
  rcases Z with _ | ⟨e, Z⟩
  · simp
  cases e <;> try exact absurd h' (stop Z)
  rcases Z with _ | ⟨e, Z⟩
  · cases h'
  · cases e <;> exact absurd h' (stop Z)

/-- **Mass of a key generation.** -/
theorem keyMass : KeyMass := by
  intro hS hC hF p L sl H E ω s r hp hs
  have hb : Basic E sl ω s := (reaches p L sl H E ω hp).2 s hs
  rcases isEmpty_or_nonempty {x : List (Input 1) × Tag // ArmedIn E sl ω s (.inr (r, x.1), x.2)} with he | ⟨⟨x₁, V₁, h₁, -⟩⟩
  · simp
  obtain ⟨b₀, h₀⟩ := honest_exists hp
  obtain ⟨W₁, hW₁, -⟩ := h₁.split
  obtain ⟨y₀, hy₀⟩ := (key_members hb hW₁).1 b₀ h₀
  have ak := fun {V t} (h : (keyBatch E sl ω s r).Armed V t) => (armed_key hp hb h₀ hy₀ h).2.2
  obtain ⟨took, ex, -⟩ := armed_key hp hb h₀ hy₀ h₁
  have hD : (Key.geo p.M p.h).D₀ < #p.honest := hp.h_lt_honest
  have two : ∀ {V₁ ps δ ps' pr pt V' V : _}, Input.hashed V = Input.hashed (preTwo V₁ ps δ ps' pr pt ++ V') →
      ¬ ∀ x, Input.sealed x ∉ V := fun {_ _ _ _ _ pt _ _} e h =>
    h pt (sealed_mem_hashed.1 (e ▸ sealed_mem_hashed.2 (by simp [preTwo])))
  let φ : List (Input 1) × Tag → Bool × Tag := fun x => (decide (∃ ps, Input.sealed ps ∈ x.1), x.2)
  have bound : ∀ V t, (keyBatch E sl ω s r).Armed V t →
      (BadAt E sl ω s (.inr (r, Input.hashed V), t)).ncard ≤ keyCap p sl (φ (Input.hashed V, t)) := by
    intro V t h
    rcases ak h with ⟨V', rfl, ht, hns, -⟩ | ⟨rfl, hns, -⟩ | ⟨ht, took5, V₁, o, ps, δ, ps', pr, pt, V', fin, Z, rfl, hZ, h1, h2, -⟩
    · rw [show φ (Input.hashed ([.dealt, .taken] ++ V'), t) = (false, t) by
        simp only [φ, sealed_mem_hashed]; rw [decide_eq_false (not_exists.2 hns)]]
      refine le_trans (le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (card_le_cap (g := Key.geo p.M p.h)
        (Y := y₀.view.drop 2) (ev := evAt) (pub := pubAll p 1) (τ := fTape ω s r 1) (τ' := fTape ω s r 2)
        (c := Key.circuit (pubAll p 1) (fTape ω s r 1)) hC hp hD
        (soundBad (Key.geo p.M p.h) Key.tapeLen Key.showLen (laneTape (κ := 1) (keyHeld ω s r 1))
          (laneTape (κ := 1) (keyHeld ω s r 2)) (Key.circuit LinearMap.id (laneTape (κ := 1) (keyHeld ω s r 1))))
        (fun V t _ => (card_soundBad hS _ _ _ _ _ _ V).trans (one_budget _ _ _ _ _ _ _ V _).le)
        (keyHeld ω s r 1) (fun _ _ _ => rfl) (fun V => sentAfter (keyPlans E sl ω s r) ([.dealt, .taken] ++ V))
        (fun V δ v k _ hl a ha => ?_) t)) (Nat.le_add_right _ _)
      · rintro c ⟨V₂, hV₂, e, hc⟩
        rcases ak hV₂ with ⟨V₂', rfl, -, hns₂, seen⟩ | ⟨rfl, -⟩ | ⟨-, -, _, _, _, _, _, _, _, _, _, _, rfl, -⟩
        · rw [keyBad_one ht hns₂] at hc
          exact ⟨V₂', seen, hc⟩
        · exact (ht rfl).elim
        · exact (two e.symm hns).elim
      · obtain ⟨y, hy⟩ := ex a ha
        exact sentAfter_key hy (by rw [List.append_assoc]; exact keyAt_one took hl hy)
    · rw [show φ (Input.hashed V, .form) = (false, .form) by
        simp only [φ, sealed_mem_hashed]; rw [decide_eq_false (not_exists.2 hns)]]
      refine le_trans (Set.ncard_le_ncard (t := ↑(formBad sl (keyForms sl ω s r))) ?_ (Finset.finite_toSet _)) ?_
      · rintro c ⟨V₂, -, -, hc⟩
        exact hc
      · rw [Set.ncard_coe_finset]
        refine le_trans ?_ (Nat.le_add_left _ _)
        rw [if_pos rfl]
        unfold formBad
        dsimp only
        split_ifs with hm
        · exact hF hC _ _ _ _ _ _ _ hm
        · simp
    · rw [show φ (Input.hashed (preTwo V₁ ps δ ps' pr pt ++ V'), t) = (true, t) by
        simp only [φ, sealed_mem_hashed]; rw [decide_eq_true ⟨pt, by simp [preTwo]⟩]]
      have ns := batch_no_sealed (h1.trans_ne (by simp))
      obtain ⟨K, base, hk⟩ := keyBad_two (E := E) (sl := sl) (ω := ω) (s := s) (r := r) ns ps δ ps' pr pt
      have t1 := batch_pass_takes h1
      have t3 : takesIn (preTwo V₁ ps δ ps' pr pt) = 1 + takesIn V₁ := by
        rw [preTwo, takesIn_append, takesIn_append, takesIn_append, takesIn_start]; rfl
      refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (card_le_cap (g := Key.geo p.M p.h)
        (Y := Z) (ev := evAt) (pub := pubAll p 1) (τ := fTape ω s r 3) (τ' := fTape ω s r 4)
        (c := Key.products (pubAll p 1) sl p.N (vecForms (keyForms sl ω s r)).key
          (sl.baseAt (E (Key.rhoOf (Key.atZero 32 pr))) o.s1) (fTape ω s r 3)) hC hp hD
        (soundBad (Key.geo p.M p.h) (p.N * 256 * sl.d) (p.N * 256 * sl.d) (laneTape (κ := 1) (keyHeld ω s r 3))
          (laneTape (κ := 1) (keyHeld ω s r 4)) (Key.products LinearMap.id sl p.N K base (laneTape (κ := 1) (keyHeld ω s r 3))))
        (fun V t _ => (card_soundBad hS _ _ _ _ _ _ V).trans (two_budget _ _ _ _ _ _ _ _ _ _ _ _ V _).le)
        (keyHeld ω s r 3) (fun _ _ _ => rfl) (fun V => sentAfter (keyPlans E sl ω s r) (preTwo V₁ ps δ ps' pr pt ++ V))
        (fun V δ' v k _ hl a ha => ?_) t)
      · rintro c ⟨V₂, hV₂, e, hc⟩
        rcases ak hV₂ with ⟨_, -, -, hns₂, -⟩ | ⟨-, hns₂, -⟩ |
          ⟨-, -, U₁, o', qs, δ', qs', qr, qt, U', -, Z', rfl, hZ', g1, -, seen⟩
        · exact (two e hns₂).elim
        · exact (two e hns₂).elim
        · obtain ⟨e1, rfl, rfl, rfl⟩ := preTwo_eq ns (batch_no_sealed (g1.trans_ne (by simp))) (hZ.symm.trans hZ')
          obtain rfl := Option.some.inj (Plan.pass.inj (h1.symm.trans g1))
          rw [← e1, hk _ _ ht] at hc
          exact ⟨U', seen, hc⟩
      · obtain ⟨y, hy⟩ := ex a ha
        exact sentAfter_key hy (by rw [List.append_assoc]; exact keyAt_two took5 (by omega) h2 hl hy)
  have inj : ∀ V V' t, (keyBatch E sl ω s r).Armed V t → (keyBatch E sl ω s r).Armed V' t →
      ((∃ ps, Input.sealed ps ∈ V) ↔ ∃ ps, Input.sealed ps ∈ V') → Input.hashed V = Input.hashed V' := by
    intro V V' t h h' hf
    have pre : ∀ {V₁ ps δ ps' pr pt V'}, ∃ x, Input.sealed x ∈ preTwo V₁ ps δ ps' pr pt ++ V' :=
      fun {_ _ _ _ _ pt _} => ⟨pt, by simp [preTwo]⟩
    rcases ak h with ⟨U, rfl, ht, hns, seen⟩ | ⟨ht, hns, V₁, o, ps, rfl, hp₁, hr, thru⟩ |
        ⟨ht, -, V₁, o, ps, δ, ps', pr, pt, U, -, Z, rfl, hZ, h1, -, seen⟩ <;>
      rcases ak h' with ⟨U', rfl, ht', hns', seen'⟩ | ⟨ht', hns', V₁', o', qs, rfl, hp₁', hr', thru'⟩ |
        ⟨ht', -, V₁', o', qs, δ', qs', qr, qt, U', -, Z', rfl, hZ', h1', -, seen'⟩
    · have := CoinSeen.hashed_eq hp hD seen seen'
      simp only [Input.hashed, List.filter_append] at this ⊢
      rw [this]
    · exact (ht ht').elim
    · exact (not_exists.2 hns (hf.2 pre)).elim
    · exact (ht' ht).elim
    · obtain rfl : V₁ = V₁' := by
        rcases List.prefix_or_prefix_of_prefix hp₁ hp₁' with e | e
        · exact echo_pass_eq hr hr' ((List.prefix_append_right_inj _).1 e)
        · exact (echo_pass_eq hr' hr ((List.prefix_append_right_inj _).1 e)).symm
      obtain rfl := Option.some.inj (Plan.pass.inj (Plan.echo.inj (hr.symm.trans hr')))
      rw [through_unique hp hp.h_lt_honest (fun b _ x hx => ?_) thru thru']
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      exact le_rfl
    · exact (ht' ht).elim
    · exact (not_exists.2 hns' (hf.1 pre)).elim
    · exact (ht ht').elim
    · obtain ⟨e1, rfl, rfl, rfl⟩ := preTwo_eq (batch_no_sealed (h1.trans_ne (by simp))) (batch_no_sealed (h1'.trans_ne (by simp)))
        (hZ.symm.trans hZ')
      obtain rfl := Option.some.inj (Plan.pass.inj (h1.symm.trans h1'))
      have := CoinSeen.hashed_eq hp hD seen seen'
      simp only [Input.hashed, List.filter_append] at this ⊢
      rw [this, e1]
  calc _ ≤ ∑' x : {x : List (Input 1) × Tag // ArmedIn E sl ω s (.inr (r, x.1), x.2)}, (keyCap p sl (φ x.1) : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum ?_
        rintro ⟨⟨H', t⟩, V, hV, e⟩
        have := bound V t hV
        rw [show Input.hashed V = H' from e] at this
        exact_mod_cast this
    _ ≤ ∑' x, (keyCap p sl x : ℝ≥0∞) := by
        refine ENNReal.tsum_comp_le_tsum_of_injective (f := fun x : {x : List (Input 1) × Tag //
          ArmedIn E sl ω s (.inr (r, x.1), x.2)} => φ x.1) ?_ fun x => (keyCap p sl x : ℝ≥0∞)
        rintro ⟨⟨H₁, t⟩, V, hV, e⟩ ⟨⟨H₂, t'⟩, V', hV', e'⟩ h
        obtain ⟨h1, rfl : t = t'⟩ := Prod.mk.inj h
        refine Subtype.ext (Prod.ext (e.symm.trans ((inj V V' t hV hV' ?_).trans e')) rfl)
        have h2 : (∃ ps, Input.sealed ps ∈ H₁) ↔ ∃ ps, Input.sealed ps ∈ H₂ := decide_eq_decide.1 h1
        rw [← show Input.hashed V = H₁ from e, ← show Input.hashed V' = H₂ from e'] at h2
        simpa only [sealed_mem_hashed] using h2
    _ ≤ _ := tsum_keyCap
end GyreHelped.Engine.Luck
