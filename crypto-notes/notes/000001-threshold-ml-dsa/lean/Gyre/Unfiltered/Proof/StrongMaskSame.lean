import Gyre.Unfiltered.Proof.MetFree
import Gyre.Unfiltered.StrongStatement
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongMask
open Classical Finset Gyre.Unfiltered.Met
open scoped ENNReal

variable {α β : Type} {c n n' : ℕ} {set set' T T' : Table} {x : Bytes}

def InStep (c : ℕ) (set T set' T' : Table) : Prop := (∀ x, (set x).or (T x) = (set' x).or (T' x)) ∧
  ∃ K : Finset Bytes, K.card ≤ c ∧ ∀ x, 48 < x.length → (set x).or (T x) ≠ none → x ∈ K

theorem InStep.mono {c' : ℕ} (h : InStep c set T set' T') (hc : c ≤ c') : InStep c' set T set' T' :=
  let ⟨e, K, hK, h⟩ := h
  ⟨e, K, hK.trans hc, h⟩

theorem InStep.change (h : InStep c set T set' T') {set₁ T₁ set₁' T₁' : Table} (x : Bytes)
    (hx : (set₁ x).or (T₁ x) = (set₁' x).or (T₁' x))
    (hy : ∀ y, y ≠ x → set₁ y = set y ∧ T₁ y = T y ∧ set₁' y = set' y ∧ T₁' y = T' y) (hn : 48 < x.length → 1 ≤ n) :
    InStep (c + n) set₁ T₁ set₁' T₁' := by
  obtain ⟨e, K, hK, h⟩ := h
  refine ⟨fun y => ?_, ?_⟩
  · by_cases hyx : y = x
    · rwa [hyx]
    · obtain ⟨h1, h2, h3, h4⟩ := hy y hyx
      rw [h1, h2, h3, h4, e]
  · by_cases hl : 48 < x.length
    · refine ⟨insert x K, (card_insert_le _ _).trans (add_le_add hK (hn hl)), fun y hy1 hy2 => ?_⟩
      by_cases hyx : y = x
      · exact hyx ▸ mem_insert_self _ _
      · rw [(hy y hyx).1, (hy y hyx).2.1] at hy2
        exact mem_insert_of_mem (h y hy1 hy2)
    · refine ⟨K, hK.trans (Nat.le_add_right _ _), fun y hy1 hy2 => ?_⟩
      have hyx : y ≠ x := fun e => hl (e ▸ hy1)
      rw [(hy y hyx).1, (hy y hyx).2.1] at hy2
      exact h y hy1 hy2

def put (s : St) (set : Table) : St := { s with set := set }

theorem prob_hash_some {s : St} {o : Out} (h : (set x).or (T x) = some o) (f : Out → Coin.P Bool) :
    prob ((put s set).hash x >>= f) T = prob (f o) T := by
  unfold St.hash put
  rcases hs : set x with _ | o'
  · rw [hs, Option.none_or] at h
    simp only [hs, Option.elim_none, call_bind]
    exact prob_ask_some h
  · rw [hs, Option.some_or] at h
    simp only [hs, Option.elim_some, pure_def, ret_bind, Option.some.inj h]

theorem prob_hash_none {s : St} (h : (set x).or (T x) = none) (f : Out → Coin.P Bool) :
    prob ((put s set).hash x >>= f) T =
      ∑' o, PMF.uniformOfFintype Out o * prob (f o) (Function.update T x (some o)) := by
  unfold St.hash put
  rw [Option.or_eq_none_iff] at h
  simp only [h.1, Option.elim_none, call_bind]
  exact prob_ask_none h.2

def Alike (n : ℕ) (set set' : Table) (p p' : Coin.P α) : Prop :=
  ∀ (f g : α → Coin.P Bool) (T T' : Table) (c : ℕ) (ε : ℝ≥0∞), InStep c set T set' T' →
    (∀ a U U', Leaf p a → InStep (c + n) set U set' U' → prob (f a) U ≤ prob (g a) U' + ε) →
    prob (p >>= f) T ≤ prob (p' >>= g) T' + ε

theorem Alike.noAsk {p : Coin.P α} (hp : NoAsk p) : Alike n set set' p p := fun _ _ T T' _ _ h hf =>
  noAsk_le hp fun a ha => hf a T T' ha (h.mono (Nat.le_add_right _ _))

theorem Alike.pure (a : α) : Alike n set set' (Pure.pure a) (Pure.pure a) := .noAsk (.pure a)

theorem Alike.hash (s : St) (x : Bytes) (hn : 48 < x.length → 1 ≤ n) :
    Alike n set set' ((put s set).hash x) ((put s set').hash x) := by
  intro f g T T' c ε h hf
  have leaf (o : Out) (ho : set x = none ∨ set x = some o) : Leaf ((put s set).hash x) o := by
    unfold St.hash put
    rcases ho with ho | ho <;> simp only [ho]
    · exact .ask o (.ret o)
    · exact .ret o
  rcases ho : (set x).or (T x) with _ | o
  · have ho' := (h.1 x).symm.trans ho
    rw [prob_hash_none ho, prob_hash_none ho']
    rw [Option.or_eq_none_iff] at ho ho'
    refine tsum_le_add _ fun o _ => hf o _ _ (leaf o (.inl ho.1)) (h.change x ?_ (fun y hy => ?_) hn)
    · rw [ho.1, ho'.1, Function.update_self, Function.update_self]
    · exact ⟨rfl, Function.update_of_ne hy .., rfl, Function.update_of_ne hy ..⟩
  · rw [prob_hash_some ho, prob_hash_some ((h.1 x).symm.trans ho)]
    refine hf o _ _ (leaf o ?_) (h.mono (Nat.le_add_right _ _))
    rcases hs : set x with _ | o'
    · exact .inl rfl
    · rw [hs, Option.some_or] at ho
      exact .inr ho

theorem Alike.bind {p p' : Coin.P α} {k k' : α → Coin.P β} (hp : Alike n set set' p p')
    (hk : ∀ a, Leaf p a → Alike n' set set' (k a) (k' a)) : Alike (n + n') set set' (p >>= k) (p' >>= k') := by
  intro f g T T' c ε h hf
  rw [bind_assoc, bind_assoc]
  exact hp _ _ T T' c ε h fun a U U' ha hU => hk a ha f g U U' _ ε hU fun b V V' hb hV =>
    hf b V V' (leaf_bind.2 ⟨a, ha, hb⟩) (hV.mono (Nat.add_assoc ..).le)

theorem alike_next (s : St) {a : Circ Fq α} (ha : Free a) :
    Alike 0 set set' (next (put s set).hash a) (next (put s set').hash a) := by
  rw [(ha.next _).1, (ha.next (put s set').hash).1]
  exact .noAsk (ha.next Coin.call).2.1

theorem free_next {H : Bytes → Coin.P Out} {a : Circ Fq α} (ha : Free a) {r : List Fq × Circ Fq α}
    (h : Leaf (next H a) r) : Free r.2 := (ha.next H).2.2 r ((ha.next H).1 ▸ h)

theorem alike_ahead (s : St) {a : Attempt} (ha : Free a) :
    Alike 0 set set' (ahead (put s set).hash a) (ahead (put s set').hash a) :=
  .bind (n := 0) (n' := 0) (alike_next s ha) fun ⟨_, _⟩ h1 =>
    .bind (n := 0) (n' := 0) (alike_next s (free_next ha h1)) fun ⟨_, _⟩ h2 =>
    .bind (n := 0) (n' := 0) (alike_next s (free_next (free_next ha h1) h2)) fun ⟨_, _⟩ h3 =>
    .bind (n := 0) (n' := 0) (alike_next s (free_next (free_next (free_next ha h1) h2) h3)) fun ⟨_, _⟩ _ => .pure _

theorem take_short (o : Out) : ¬ 48 < (take 48 o).length := by
  rw [take, List.length_take]
  omega

theorem alike_gives (s : St) (A : Mat) (t d : Vec 6 Fq) (m mu : Bytes) {a : Attempt} (ha : Free a) :
    Alike 1 set set' (gives (put s set).hash A t d m mu a) (gives (put s set').hash A t d m mu a) := by
  unfold gives
  refine .bind (n := 0) (n' := 1) (alike_ahead s ha) fun ⟨e, psi, lam⟩ _ => ?_
  dsimp only
  split
  · exact .pure _
  · exact .bind (n := 1) (n' := 0) (.hash s _ fun _ => le_rfl) fun o _ =>
      .bind (n := 0) (n' := 0) (.hash s _ fun h => absurd h (take_short o)) fun _ _ => .pure _

theorem alike_verify (s : St) (rho : Fin 32 → Fin 256) (A : Mat) (t : Vec 6 Fq) (f : Forgery) :
    Alike 4 set set' (verify (put s set).hash rho A t f) (verify (put s set').hash rho A t f) := by
  unfold verify recompute
  have one (x : Bytes) : Alike 1 set set' _ _ := .hash s x fun _ => le_rfl
  refine .bind (n := 3) (n' := 1) (.bind (n := 1) (n' := 2) (one _) fun _ _ => .bind (n := 1) (n' := 1) (one _)
    fun _ _ => .bind (n := 1) (n' := 0) (one _) fun _ _ => .pure _) ?_
  rintro ⟨mu, w1⟩ -
  exact .bind (n := 1) (n' := 0) (one _) fun _ _ => .pure _

theorem wins_le (h : InStep c set T set' T') (s : St) (made : List Forgery) (A : Mat) (rho : Fin 32 → Fin 256)
    (t : Vec 6 Fq) (f : Forgery) (ε : ℝ≥0∞) :
    prob (winsStrongly A rho t f (put s set, made)) T ≤ prob (winsStrongly A rho t f (put s set', made)) T' + ε := by
  refine alike_verify s rho A t f _ _ T T' c ε h fun b U U' _ _ => ?_
  simp only [pure_def, prob_ret]
  exact le_self_add

theorem step_le {s : St} {i : ℕ} (hs : Free (s.attempts i)) {f g : List Fq × St → Coin.P Bool} {ε : ℝ≥0∞}
    (h : ∀ v a, Free a → prob (f (v, put { s with attempts := Function.update s.attempts i a } set)) T ≤
      prob (g (v, put { s with attempts := Function.update s.attempts i a } set')) T' + ε) :
    prob ((put s set).step i >>= f) T ≤ prob ((put s set').step i >>= g) T' + ε := by
  unfold St.step
  rw [map_def, map_def, bind_assoc, bind_assoc, show (put s set).attempts i = s.attempts i from rfl,
    show (put s set').attempts i = s.attempts i from rfl, (hs.next _).1, (hs.next (put s set').hash).1]
  exact noAsk_le (hs.next Coin.call).2.1 fun r hr => h r.1 r.2 (free_next hs hr)

end Gyre.Unfiltered.StrongMask
