import Aggregate.Circuit.Proof.Fidelity.FoldSums
import Aggregate.Circuit.Statement.Fidelity.FoldMeaning
import Aggregate.Outer.Proof.ClaimFold.Stack
open Aggregate.Iop.ClaimFold

open Finset Classical

namespace Aggregate.Iop.Fidelity.Fold

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.ClaimFold

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
  {X : Model K R} {σ : ℕ → K}

theorem pureT {α : Type} {a : α} {Φ : Mach K → α → Mach K → Prop}
    (h : ∀ m, σ (stmt 0) = 1 → Φ m a m) : SpecT X σ (pure a) Φ := fun _ => Spec.pure (h _)

theorem bindT {α β : Type} {p : T R α} {f : α → T R β} {Φ : Mach K → α → Mach K → Prop}
    {Ψ : Mach K → β → Mach K → Prop} (Θ : α → Mach K → β → Mach K → Prop) (hp : SpecT X σ p Φ)
    (hf : ∀ a, SpecT X σ (f a) (Θ a))
    (h : ∀ m a m₁ b m₂, σ (stmt 0) = 1 → Φ m a m₁ → Θ a m₁ b m₂ → Ψ m b m₂) :
    SpecT X σ (p >>= f) Ψ := fun t =>
  Spec.bind (hp t) fun r => (hf r.1 r.2).mono fun _ h1 hb ha => h _ _ _ _ _ h1 ha hb

theorem bindE {α β : Type} {p : T R α} {f : α → T R β} {Φ : Mach K → α → Mach K → Prop}
    {Θ : α → Mach K → β → Mach K → Prop} (hp : SpecT X σ p Φ) (hf : ∀ a, SpecT X σ (f a) (Θ a)) :
    SpecT X σ (p >>= f) fun m b m' => ∃ a m₁, Φ m a m₁ ∧ Θ a m₁ b m' :=
  bindT Θ hp hf fun _ a m₁ _ _ _ p q => ⟨a, m₁, p, q⟩

theorem monoT {α : Type} {p : T R α} {Φ Ψ : Mach K → α → Mach K → Prop} (hp : SpecT X σ p Φ)
    (h : ∀ m a m', σ (stmt 0) = 1 → Φ m a m' → Ψ m a m') : SpecT X σ p Ψ :=
  fun t => (hp t).mono fun _ h1 a => h _ _ _ h1 a

theorem spec_snd {α : Type} {p : T R α} {Φ : Mach K → α → Mach K → Prop} (hp : SpecT X σ p Φ)
    (t : Tr R) : Spec X σ (do let r ← p t; pure r.2) fun t' => ∃ a, Φ (view X σ t) a (view X σ t') :=
  (hp t).bind fun r => .pure fun _ h => ⟨r.1, h⟩

theorem liftT {α : Type} {p : M R α} {Φ : α → Prop} (h : Spec X σ p Φ) :
    SpecT X σ (lift p) fun m a m' => Φ a ∧ m' = m := fun _ =>
  Spec.bind h fun _ => .pure fun _ h => ⟨h, rfl⟩

theorem flushT {α : Type} {p : T R α} {Φ : Mach K → α → Mach K → Prop} (h : SpecT X σ p Φ) :
    SpecT X σ (do lift (flush X.O); p) Φ :=
  bindT (fun _ => Φ) (liftT spec_flush) (fun _ => h) fun _ _ _ _ _ _ a b => a.2 ▸ b

theorem seq_moves {ι α β : Type} (f : ι → T R α) (r : ι → α → β → Prop) (g : Mach K → β → Mach K)
    (l : List ι) (h : ∀ i ∈ l, SpecT X σ (f i) fun m a m' => ∃ b, r i a b ∧ m' = g m b) :
    SpecT X σ (seqT f l) fun m as m' => ∃ bs : List β, as.length = l.length ∧
      List.Forall₂ (fun (x : ι × α) b => r x.1 x.2 b) (l.zip as) bs ∧ m' = bs.foldl g m := by
  induction l with
  | nil => exact pureT fun _ _ => ⟨[], rfl, .nil, rfl⟩
  | cons i l ih =>
    refine bindT (fun a m (as : List α) m' => ∃ t, as = a :: t ∧ ∃ bs : List β, t.length = l.length ∧
      List.Forall₂ (fun (x : ι × α) b => r x.1 x.2 b) (l.zip t) bs ∧ m' = bs.foldl g m)
      (h i List.mem_cons_self) (fun a => bindT (fun t m as m' => as = a :: t ∧ m' = m)
        (ih fun j hj => h j (List.mem_cons_of_mem _ hj)) (fun t => pureT fun _ _ => ⟨rfl, rfl⟩)
        fun _ t _ _ _ _ h1 h2 => ⟨t, h2.1, h2.2 ▸ h1⟩) ?_
    rintro m a _ _ _ - ⟨b, hb, rfl⟩ ⟨t, rfl, bs, hl, hr, rfl⟩
    exact ⟨b :: bs, by simp [hl], .cons hb hr, rfl⟩

theorem split_zip {ι α β : Type} {p : ι → β → Prop} {q : ι → α → Prop} {l : List ι} {as : List α}
    {bs : List β} (hl : as.length = l.length)
    (h : List.Forall₂ (fun (x : ι × α) b => p x.1 b ∧ q x.1 x.2) (l.zip as) bs) :
    List.Forall₂ p l bs ∧ List.Forall₂ q l as := by
  induction l generalizing as bs with
  | nil => obtain rfl := List.length_eq_zero_iff.1 hl; cases h; exact ⟨.nil, .nil⟩
  | cons i l ih =>
    cases as with
    | nil => simp at hl
    | cons a as =>
      cases h with
      | cons h1 h2 => exact ⟨.cons h1.1 (ih (by simpa using hl) h2).1, .cons h1.2 (ih (by simpa using hl) h2).2⟩

def Limbs (X : Model K R) (σ : ℕ → K) (x : Lc R) (e : List K) : Prop :=
  e.length = 4 ∧ elem X e = ev σ x

def Same (σ : ℕ → K) (x a : Lc R) : Prop := ev σ x = ev σ a

theorem fold_absorbAll (m : Mach K) (es : List (List K)) :
    es.foldl (fun m e => m.absorbAll X e) m = m.absorbAll X es.flatten := by
  simp [Mach.absorbAll, List.foldl_flatten]

section Steps
variable (St : Steps X σ)
include St

theorem spec_tied (x : Lc R) : SpecT X σ (tied X.O x) fun m a m' =>
    ∃ e, (Limbs X σ x e ∧ Same σ x a) ∧ m' = m.absorbAll X e :=
  bindT (fun w m a m' => a = joined X.O w ∧ ev σ (joined X.O w) = ev σ x ∧ m' = m) (St.readKs 4)
    (fun w => bindT (fun _ m a m' => a = joined X.O w ∧ m' = m) (liftT (spec_assertEq _ _))
      (fun _ => pureT fun _ _ => ⟨rfl, rfl⟩) fun _ _ _ _ _ _ h1 h2 => ⟨h2.1, h1.1, h2.2.trans h1.2⟩)
    fun _ w _ _ _ _ h1 h2 => ⟨w.map (vk σ), ⟨⟨by simpa using h1.1, by rw [← ev_joined h1.1 h1.2.1, h2.2.1]⟩,
      by rw [Same, h2.1, h2.2.1]⟩, h2.2.2.trans h1.2.2⟩

theorem spec_piece (xs : List (Lc R)) : SpecT X σ (piece X.O xs) fun m l m' =>
    ∃ es, (List.Forall₂ (Limbs X σ) xs es ∧ List.Forall₂ (Same σ) xs l) ∧
      m' = (m.absorbAll X es.flatten).boundary X := by
  refine bindT (fun l m a m' => a = l ∧ m' = m.boundary X)
    (seq_moves _ _ (fun m e => m.absorbAll X e) xs fun x _ => spec_tied St x)
    (fun l => bindT (fun _ m a m' => a = l ∧ m' = m) St.boundary (fun _ => pureT fun _ _ => ⟨rfl, rfl⟩)
      fun _ _ _ _ _ _ h1 h2 => ⟨h2.1, h2.2.trans h1⟩) ?_
  rintro m l _ _ _ - ⟨es, hl, hr, rfl⟩ ⟨rfl, rfl⟩
  exact ⟨es, split_zip hl hr, by rw [fold_absorbAll]⟩

def afterList (X : Model K R) (m : Mach K) (l : List (List K)) : Mach K :=
  ((chunks 4 l.length l).map List.flatten).foldl (fun m ws => (m.absorbAll X ws).boundary X) m

theorem spec_list (n : ℕ) (xs : List (Lc R)) :
    SpecT X σ (do
      let got ← seqT (fun xs => do lift (flush X.O); piece X.O xs) (chunks 4 n xs)
      pure got.flatten) fun m a m' => ∃ b : List (List K) × (Mach K → Mach K),
      ((xs.length = n → List.Forall₂ (Limbs X σ) xs b.1 ∧ b.2 = fun m => afterList X m b.1) ∧
        (xs.length = n → List.Forall₂ (Same σ) xs a)) ∧ m' = b.2 m := by
  refine bindT (fun got m a m' => a = got.flatten ∧ m' = m)
    (seq_moves _ _ (fun m (es : List (List K)) => (m.absorbAll X es.flatten).boundary X) _
      fun xs _ => flushT (spec_piece St xs)) (fun _ => pureT fun _ _ => ⟨rfl, rfl⟩) ?_
  rintro m got _ _ _ - ⟨ess, hl, hr, rfl⟩ ⟨rfl, rfl⟩
  obtain ⟨h1, h2⟩ := split_zip hl hr
  refine ⟨(ess.flatten, fun m => ess.foldl _ m), ⟨fun hn => ?_,
    fun hn => (chunks_rel (by norm_num) n xs hn.le got h2).1⟩, rfl⟩
  obtain ⟨a, b⟩ := chunks_rel (by norm_num) n xs hn.le ess h1
  refine ⟨a, funext fun m => ?_⟩
  rw [afterList, ← a.length_eq, hn, ← b, List.foldl_map]

variable [Fintype E] (φ : R →ₐ[K] E)

theorem spec_rounds (n : ℕ) (t : Lc R) : SpecT X σ (rounds X.O n t) fun m x m' =>
    x.2.length = n ∧ ∀ (ι : Type) [Fintype ι] (J : ℕ) (S : Finset ι) (γ : E) (P : Fin J → ι → E)
      (ks : List ι) (Q : ι → E) out m'', ks.length = n →
      Runs X (ClaimFold.rounds S γ P [] (upd Q ks (x.2.map (Walk.val φ σ))) (Walk.val φ σ x.1)) (later X φ 0) m' out m'' →
      Runs X (ClaimFold.rounds S γ P ks Q (Walk.val φ σ t)) (later X φ n) m out m'' := by
  induction n generalizing t with
  | zero =>
    refine flushT (pureT fun m _ => ⟨rfl, fun ι _ J S γ P ks Q out m'' hk h => ?_⟩)
    obtain rfl := List.length_eq_zero_iff.1 hk
    exact h
  | succ n ih =>
    have one : SpecT X σ (Paths.round X.O t) fun m u m' => ∃ e0 e2 er, e0.length = 4 ∧ e2.length = 4 ∧
        ((m.element X e0).element X e2).squeeze X 4 = some (er, m') ∧ ev σ u.2 = elem X er ∧
        ev σ u.1 = ClaimFold.nextClaim (ev σ t) (elem X e0) (elem X e2) (elem X er) := by
      refine bindT (fun c m u m' => u.2 = c.2.2 ∧ m' = m ∧
          ev σ u.1 = ClaimFold.nextClaim (ev σ t) (ev σ c.1) (ev σ c.2.1) (ev σ c.2.2))
        (Φ := fun m c m' => ∃ m₁ m₂, ReadE X σ m c.1 m₁ ∧ ReadE X σ m₁ c.2.1 m₂ ∧ ChalE X σ m₂ c.2.2 m')
        (bindT (fun a m c m' => c.1 = a ∧ ∃ m₂, ReadE X σ m c.2.1 m₂ ∧ ChalE X σ m₂ c.2.2 m') St.readE
          (fun a => bindT (fun b m c m' => c.1 = a ∧ c.2.1 = b ∧ ChalE X σ m c.2.2 m') St.readE
            (fun b => bindT (fun r m c m' => c = (a, b, r) ∧ m' = m) St.chal
              (fun _ => pureT fun _ _ => ⟨rfl, rfl⟩) ?_) ?_) ?_)
        (fun c => bindT (fun w m u m' => u = (w, c.2.2) ∧ m' = m) (liftT (spec_nextClaim _ _ _ _))
          (fun _ => pureT fun _ _ => ⟨rfl, rfl⟩) ?_) ?_
      · rintro _ _ _ _ _ - h ⟨rfl, rfl⟩; exact ⟨rfl, rfl, h⟩
      · rintro _ _ _ _ _ - h ⟨h1, rfl, h3⟩; exact ⟨h1, _, h, h3⟩
      · rintro _ _ _ _ _ - h ⟨rfl, _, h2, h3⟩; exact ⟨_, _, h, h2, h3⟩
      · rintro _ _ _ _ _ - ⟨h, rfl⟩ ⟨rfl, rfl⟩; exact ⟨rfl, rfl, h⟩
      · rintro m c _ u _ - ⟨_, _, ⟨e0, l0, v0, rfl⟩, ⟨e2, l2, v2, rfl⟩, er, hs, vr⟩ ⟨h1, rfl, h2⟩
        exact ⟨e0, e2, er, l0, l2, hs, by rw [h1, vr], by rw [h2, v0, v2, vr]⟩
    refine flushT (bindT (fun u m y m' => ∃ x, y = (x.1, u.2 :: x.2) ∧ _) one
      (fun u => bindT (fun x m y m' => y = (x.1, u.2 :: x.2) ∧ m' = m) (ih u.1)
        (fun _ => pureT fun _ _ => ⟨rfl, rfl⟩) fun _ x _ _ _ _ h1 h2 => ⟨x, h2.1, h2.2 ▸ h1⟩) ?_)
    rintro m u m₁ _ m₂ - ⟨e0, e2, er, l0, l2, hs, vr, vc⟩ ⟨x, rfl, hl, hr⟩
    refine ⟨by simp [hl], fun ι _ J S γ P ks Q out m'' hk h => ?_⟩
    obtain _ | ⟨k, ks⟩ := ks
    · simp at hk
    refine .msg (e0 ++ e2) (by simp [lens, Op.len, l0, l2]) (.draw (ws := er) (m₁ := m₁) ?_ ?_)
    · simp [absorbs, Op.run, Op.len, List.range_succ, squeezes, List.take_of_length_le, l0, l2,
        List.take_left' l0, List.drop_left' l0, hs]
    · have := hr ι J S γ P ks (Function.update Q k (Walk.val φ σ u.2)) out m'' (by simpa using hk) h
      simpa [ahead, squeezes, List.take_left' l0, List.drop_left' l0, el, Walk.val, vr, vc,
        ClaimFold.nextClaim] using this

end Steps

theorem same_getD {xs as : List (Lc R)} (h : List.Forall₂ (Same σ) xs as) (i : ℕ) :
    ev σ (as.getD i []) = ev σ (xs.getD i []) := by
  induction h generalizing i with
  | nil => rfl
  | cons a _ ih => cases i with
    | zero => exact a.symm
    | succ i => exact ih i

omit [Field R] in
theorem asList_getD {c : Claim R} {n : ℕ} (h : c.1.length = n) :
    (∀ k < n, (asList c).getD (n - 1 - k) [] = c.1.getD k []) ∧ (asList c).getD n [] = c.2 := by
  subst h
  refine ⟨fun k hk => ?_, by simp [asList]⟩
  rw [asList, List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
    List.getD_eq_getElem _ _ hk, List.getElem_reverse]
  congr 1; omega

theorem down_getD {α : Type} (g : ℕ → α) (v d : α) (n : ℕ) :
    (∀ k < n, ((down 0 n).map g ++ [v]).getD (n - 1 - k) d = g k) ∧
      ((down 0 n).map g ++ [v]).getD n d = v ∧ ((down 0 n).map g ++ [v]).length = n + 1 := by
  have l : ((down 0 n).map g).length = n := by simp [down]
  refine ⟨fun k hk => ?_, ?_, by simp [down]⟩
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp only [down, List.getElem_map, List.getElem_reverse, List.getElem_range', List.length_range']
    congr 1; omega
  · rw [List.getD_append_right _ _ _ _ l.le, l]; simp

theorem batch_eq (φ : R →ₐ[K] E) {J : ℕ} (g : R) (l : List R) (v : Fin J → E) (hl : l.length = J)
    (h : ∀ j : Fin J, φ (l.getD j 0) = v j) :
    φ (∑ i ∈ range l.length, g ^ i * l.getD i 0) = batch (φ g) v := by
  rw [hl, batch, ← Fin.sum_univ_eq_sum_range (fun i => g ^ i * l.getD i 0), map_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul, map_pow, h]

theorem val_bit (φ : R →ₐ[K] E) (h0 : X.wd 0 = 0) (h1 : σ (stmt 0) = 1) (b : Bool) :
    Walk.val φ σ (const X.O (if b then 1 else 0)) = ClaimFold.bit b := by
  cases b <;> simp [Walk.val, ev_const h1, h0, X.one, ClaimFold.bit]

theorem point_eq (φ : R →ₐ[K] E) (h0 : X.wd 0 = 0) (h1 : σ (stmt 0) = 1) {MU M Cz : ℕ}
    (rs : List (Lc R)) (k : Fin (MU + M + 6)) :
    Walk.val φ σ (point X.O ⟨MU, M, 4⟩ Cz rs k) =
      upd (fill (zOf MU M Cz) ClaimFold.bit fun _ => 0) (order MU M Cz) (rs.map (Walk.val φ σ)) k := by
  rw [upd_eq _ _ _ _ order_nodup, order_map, point, fixed_eq, fill]
  cases h : zOf MU M Cz k with
  | none => cases ((orderFixed ⟨MU, M, 4⟩ Cz).zip rs).lookup k.val <;> simp [Walk.val]
  | some b =>
    have : ((orderFixed ⟨MU, M, 4⟩ Cz).zip rs).lookup k.val = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp
      have := (List.of_mem_zip hp).1
      rw [← order_map] at this
      obtain ⟨j, hj, e⟩ := List.mem_map.1 this
      simp only [bne_iff_ne, ne_eq]
      intro c
      rw [mem_order, ← show k = j from Fin.ext (by omega), h] at hj
      cases hj
    simpa [this] using val_bit φ h0 h1 b

theorem fold_moves (m : Mach K) (bs : List (List (List K) × (Mach K → Mach K)))
    (h : ∀ b ∈ bs, b.2 = fun m => afterList X m b.1) :
    bs.foldl (fun m b => b.2 m) m = ((bs.map Prod.fst).flatMap fun l =>
      (chunks 4 l.length l).map List.flatten).foldl (fun m ws => (m.absorbAll X ws).boundary X) m := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, ih _ fun c hc => h c (List.mem_cons_of_mem _ hc), h b List.mem_cons_self]
    simp [afterList]

theorem spec_last (S : Stack) (xs free g t) (lists : List (List (Lc R))) :
    Spec X σ (do
      tieAcc X.O xs
      let ws ← seq (eqOf X.O free) lists
      flush X.O
      let w ← powers X.O g ws
      assertMul w (accAt X.O (vars S)) t) fun _ =>
      ((∀ i < xs.length, ev σ (accAt X.O i) = ev σ (xs.getD i [])) ∧
        ∀ i, 23 ≤ i → i < 32 → σ (stmt i) = 0) ∧
      let p := lists.map fun l => (free.map fun k => ev σ (l.getD k []) + ev σ (accAt X.O k) + 1).prod
      (∑ i ∈ range p.length, ev σ g ^ i * p.getD i 0) * ev σ (accAt X.O (vars S)) = ev σ t :=
  (spec_tieAcc xs).bind fun _ => (spec_seq _ _ lists fun l _ => spec_eqOf free l).bind fun ws =>
    spec_flush.bind fun _ => (spec_powers g ws).bind fun w => (spec_assertMul _ _ _).mono
      fun _ _ h hw _ hs ha => ⟨ha, by
        have e : ws.map (ev σ) = lists.map fun l =>
            (free.map fun k => ev σ (l.getD k []) + ev σ (accAt X.O k) + 1).prod := by
          clear hw; induction hs with
          | nil => rfl
          | cons a _ ih => simp [a, ih]
        dsimp only
        rw [← e, List.length_map, ← hw, h]⟩

theorem spec_body (St : Steps X σ) [Fintype E] (φ : R →ₐ[K] E) (h0 : X.wd 0 = 0) (MU M Cz : ℕ)
    (key : List (Lc R)) (claims : List (Claim R)) :
    let P (j : Fin claims.length) (k : Fin (MU + M + 6)) := Walk.val φ σ (claims[j].1.getD k [])
    let v (j : Fin claims.length) := Walk.val φ σ claims[j].2
    SpecT X σ (body X.O ⟨MU, M, 4⟩ Cz key claims) fun m _ m' =>
      (∀ a ∈ key, IsWord σ a) ∧ (∀ i, 23 ≤ i → i < 32 → σ (stmt i) = 0) ∧
      ((∀ c ∈ claims, c.1.length = MU + M + 6) → (∀ j, Held (zOf MU M Cz) (P j)) →
        ∃ ls, Spelled X φ P v ls ∧ ∀ S, (∀ k, zOf MU M Cz k = none → k ∈ S) →
          Runs X (foldTree S (zOf MU M Cz) (order MU M Cz) P v) (steps X φ (order MU M Cz).length)
            ((pieces ls).foldl (fun m ws => (m.absorbAll X ws).boundary X)
              ((m.absorbAll X (X.wd claims.length :: key.map (vk σ))).boundary X))
            (acc X φ σ (MU + M + 6)) m') := by
  intro P v
  have two : (2 : E) = 0 := by rw [← map_ofNat φ 2, X.two, map_zero]
  have : CharP E 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero two
  unfold body
  refine monoT (bindE (St.absorb _) fun _ => bindE
    (seq_moves _ (fun a _ b => (IsWord σ a ∧ b = vk σ a) ∧ True) (fun m b => m.absorb X b) key
      fun a _ => monoT (St.absorb a) fun _ _ _ _ h => ⟨_, ⟨⟨h.1, rfl⟩, trivial⟩, h.2⟩)
    fun _ => bindE St.boundary fun _ => bindE
      (seq_moves _ _ (fun m (b : List (List K) × (Mach K → Mach K)) => b.2 m) claims fun c _ =>
        spec_list St _ (asList c))
    fun lists => flushT (bindE St.chal fun g => bindE (liftT (spec_powers g _)) fun t =>
      bindE (spec_rounds St φ _ t) fun x => bindE St.readE fun w => bindE St.boundary fun _ =>
        liftT (spec_last ⟨MU, M, 4⟩ _ _ g x.1 lists))) ?_
  rintro m _ m' h1 ⟨_, _, ⟨-, rfl⟩, us, _, ⟨kw, hu, hk, rfl⟩, _, _, rfl, lists, mo, ⟨bs, hl, hb, emo⟩,
    g, _, ⟨eg, sg, vg⟩, t, m₁, ⟨vt, rfl⟩, x, m₂, ⟨xl, hx⟩, w, _, ⟨e, le, vw, rfl⟩, _, _, rfl,
    ⟨⟨hacc, hpad⟩, hfin⟩, rfl⟩
  replace hk := (split_zip (p := fun a b => IsWord σ a ∧ b = vk σ a) (q := fun _ _ => True) hu hk).1
  have ek : kw = key.map (vk σ) := by
    clear emo hu; induction hk with
    | nil => rfl
    | cons a _ ih => simp [a.2, ih]
  refine ⟨fun a ha => ?_, hpad, fun hlen hheld => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact (List.forall₂_iff_get.1 hk).2 i hi (by have := hk.length_eq; omega) |>.1
  obtain ⟨b1, b2⟩ := split_zip
    (p := fun c (b : List (List K) × (Mach K → Mach K)) => (asList c).length = vars ⟨MU, M, 4⟩ + 1 →
      List.Forall₂ (Limbs X σ) (asList c) b.1 ∧ b.2 = fun m => afterList X m b.1)
    (q := fun c a => (asList c).length = vars ⟨MU, M, 4⟩ + 1 → List.Forall₂ (Same σ) (asList c) a) hl hb
  have al : ∀ c ∈ claims, (asList c).length = vars ⟨MU, M, 4⟩ + 1 := fun c hc => by
    simp [asList, hlen c hc, vars]
  have bl := b1.length_eq
  have g1 (j : Fin claims.length) := (List.forall₂_iff_get.1 b1).2 j j.2 (j.2.trans_eq bl)
    (al _ (List.get_mem _ _))
  have g2 (j : Fin claims.length) := same_getD ((List.forall₂_iff_get.1 b2).2 j j.2 (j.2.trans_eq hl.symm)
    (al _ (List.get_mem _ _)))
  have g3 (j : Fin claims.length) := asList_getD (hlen _ (List.get_mem claims j))
  let ls (j : Fin claims.length) := (bs.get ⟨j, j.2.trans_eq bl⟩).1
  have els : List.ofFn ls = bs.map Prod.fst :=
    List.ext_getElem (by simp [bl]) fun i _ _ => by simp [ls]
  refine ⟨ls, fun j => ?_, fun S hS => ?_⟩
  · have e : (List.ofFn (P j)).reverse ++ [v j] = (asList claims[j]).map (Walk.val φ σ) := by
      have := hlen _ (List.getElem_mem j.2)
      rw [asList, List.map_append, List.map_reverse]
      congr 2
      refine List.ext_getElem (by simpa using this.symm) fun i a b => ?_
      simp only [List.length_map] at b
      rw [List.getElem_ofFn, List.getElem_map]
      exact congrArg (Walk.val φ σ) (List.getD_eq_getElem _ _ b)
    rw [e, List.forall₂_map_left_iff]
    exact (g1 j).1.imp fun _ _ h => ⟨h.1, congrArg φ h.2⟩
  have start : (pieces ls).foldl (fun m ws => (m.absorbAll X ws).boundary X)
      ((m.absorbAll X (X.wd claims.length :: key.map (vk σ))).boundary X) = mo := by
    rw [emo, fold_moves (X := X) _ _ fun b hb => ?_, pieces, els, ek, vk_eq (ev_const h1 _)]; · rfl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact (g1 ⟨i, hi.trans_eq bl.symm⟩).2
  obtain ⟨d1, d2, d3⟩ := down_getD (point X.O ⟨MU, M, 4⟩ Cz x.2) w [] (MU + M + 6)
  have hv : vars ⟨MU, M, 4⟩ = MU + M + 6 := rfl
  rw [hv] at hacc hfin vt
  rw [d3] at hacc
  have eQ : (acc X φ σ (MU + M + 6)).1 =
      upd (fill (zOf MU M Cz) ClaimFold.bit fun _ => 0) (order MU M Cz) (x.2.map (Walk.val φ σ)) := by
    funext k
    rw [← point_eq φ h0 h1, ← d1 k k.2, Walk.val, ← hacc _ (by omega), ev_accAt]; rfl
  have ev' : (acc X φ σ (MU + M + 6)).2 = el X φ e := by
    rw [el, ← vw, ← d2, ← hacc _ (by omega), ev_accAt]; rfl
  have hQ : Held (zOf MU M Cz) (acc X φ σ (MU + M + 6)).1 := fun k b h => by
    rw [eQ, ← point_eq φ h0 h1, point, fixed_eq, h]; exact val_bit φ h0 h1 b
  have eg' : el X φ (eg ++ ahead X [] m₁) = φ (ev σ g) := by simp [ahead, squeezes, el, vg]
  have ord : (order MU M Cz).length = (orderFixed ⟨MU, M, 4⟩ Cz).length := by
    rw [← order_map, List.length_map]
  rw [start]
  refine .draw (ws := eg) (m₁ := m₁) (by simp [squeezes, sg]) ?_
  have et : batch (φ (ev σ g)) v = Walk.val φ σ t := by
    rw [Walk.val, vt, ← List.length_map (f := ev σ)]
    refine (batch_eq φ _ _ v (by simp [hl]) fun j => ?_).symm
    rw [List.map_map, List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map]
    exact congrArg φ ((g2 j _).trans (congrArg _ (g3 j).2))
  rw [eg', afterGamma, et, ord]
  refine hx _ _ S _ P _ _ _ _ ord (.msg e (by simp [lens, Op.len, le]) ?_)
  have last : el X φ e * weight S (φ (ev σ g)) P (acc X φ σ (MU + M + 6)).1 = Walk.val φ σ x.1 := by
    rw [Walk.val, ← hfin, map_mul, mul_comm, ← ev', batch_eq φ _ _
      (fun j => eqOn S (P j) (acc X φ σ (MU + M + 6)).1) (by simp [hl]) fun j => ?_, ev_accAt]; · rfl
    rw [List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map, map_list_prod, List.map_map]
    refine prod_free S hS (hheld j) hQ _ fun k => ?_
    simp only [Function.comp, map_add, map_one]
    rw [ev_accAt, show lists[j.val] = lists.get ⟨j, j.2.trans_eq hl.symm⟩ from rfl, g2, (g3 j).1 k k.2]; rfl
  rw [← eQ, Circuit.Rounds.Prot.check, if_pos last, ← ev']
  simp only [absorbs, Op.run, Op.len, List.range_succ, List.range_zero, List.nil_append,
    List.foldl_cons, List.foldl_nil, mul_zero, mul_one, List.drop_zero, List.take_of_length_le le.le]
  exact .ret _ _

theorem fold_rows (St : ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (X : Model K R) (σ : ℕ → K),
    Steps X σ) : RowsStmt := by
  intro K R E _ _ _ _ _ _ X φ σ MU M Cz level key claims h0 P v
  have St := St K R X σ
  refine (spec_need _).bind fun _ => (spec_need _).bind fun _ => (spec_need _).bind fun _ =>
    (spec_needK _).bind fun _ =>
      (spec_scope (spec_snd (spec_body St φ h0 MU M Cz key claims) _)).mono ?_
  rintro t h1 ⟨_, hk, hpad, hr⟩ hlv hh hJ hc
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  obtain ⟨lv, hlv⟩ := hlv level (by simp)
  have held : ∀ j, Held (zOf MU M Cz) (P j) := fun j k b hb => by
    simp only [held, List.all_eq_true] at hh
    have := hh k (List.mem_range.2 k.2)
    rw [fixed_eq, hb] at this
    simp only [Option.map_some, Option.all_some, List.all_eq_true, List.isEmpty_iff] at this
    have e := ev_add (X := X) (σ := σ) (claims[j].1.getD k []) (const X.O (if b then 1 else 0))
    rw [this claims[j] (List.getElem_mem j.2), ev_nil] at e
    rw [← val_bit φ h0 h1 b]
    exact congrArg φ (by linear_combination -e - ev σ (const X.O (if b then 1 else 0)) * X.two)
  obtain ⟨ls, h2, h3⟩ := hr hc.2 held
  refine ⟨hc.2, ?_, held, hpad, fun S hS => ⟨⟨?_, of_decide_eq_true hJ⟩, ls, h2, ?_⟩⟩
  · simpa [IsWord, vk_eq hlv, hlv] using hk
  · cases claims with
    | nil => simp at hc
    | cons => simp
  · have := h3 S hS
    have e : ev σ (add X.O level (one X.O)) = algebraMap K R (lv + 1) := by rw [ev_add, ev_one h1, hlv]; simp
    rw [St.start _ _ h1 (by rw [IsWord, vk_eq e, e]), vk_eq e] at this
    simp only [salt, vk_eq (ev_var _)] at this
    rw [vk_eq hlv]
    exact this

end Aggregate.Iop.Fidelity.Fold
