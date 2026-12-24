import Rime.Estimates.Repair.Proof.ToolLastKeep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

theorem Read.self {Z : Type} {V : Z → Type} {z : Z} {T T' : Tab V} {v : V z} (h : Read z T v T') : T' z = some v := by
  rcases h with ⟨e, rfl⟩ | ⟨-, rfl⟩
  · exact e
  · exact update_self ..
theorem Read.keep {Z : Type} {V : Z → Type} {z z' : Z} {T T' : Tab V} {v : V z} {w : V z'} (h : Read z T v T')
    (hw : T z' = some w) : T' z' = some w := by
  rcases h with ⟨-, rfl⟩ | ⟨e, rfl⟩
  · exact hw
  · have : z' ≠ z := fun h => by subst h; simp [e] at hw
    rw [update_of_ne this]; exact hw
theorem keep_mono {uf : ℕ → ℕ → Bool} {st : Bool} {x : Lasting K L D} {t : St K L D} {r}
    (hr : r ∈ (world K a b uf st x t).support) : (t.2.2.1 = true → r.2.2.2.1 = true) ∧ ∀ p ∈ t.2.2.2, p ∈ r.2.2.2.2 := by
  obtain ⟨s, T, f, e⟩ := t
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩
  · obtain ⟨h1, -⟩ := mem_key hr; rw [h1]; exact ⟨id, fun p h => h⟩
  · rcases mem_enc hr with h | ⟨-, -, -, x, m, T₁, -, -, -, -, hflag, hslip⟩
    · rw [h]; exact ⟨id, fun p h => h⟩
    · rw [hflag, hslip]
      refine ⟨fun h => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact .inl h, fun p hp => ?_⟩
      split_ifs
      · exact List.mem_cons_of_mem _ hp
      · exact hp
  · obtain ⟨h1, -⟩ := mem_dec hr; rw [h1]; exact ⟨id, fun p h => h⟩
theorem given_some {s : Book K L D} {l : L} {ct : K.CT} {y : Key} (h : s.given l ct = some y) :
    ∃ q ∈ s.made, q.1 = l ∧ q.2.2.1 = ct ∧ q.2.2.2 = y := by
  simp only [Book.given, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  have := List.find?_some hq; simp only [decide_eq_true_eq] at this
  exact ⟨q, List.mem_of_find?_eq_some hq, this.1, this.2, rfl⟩
def Cons (t : St K L D) : Prop :=
  ∀ q ∈ t.1.made, ∃ x : Dig, t.2.1 (.inl q.1) = some x ∧ K.dec (K.gen x).2 q.2.2.1 = q.2.2.2
theorem keep_cons {st : Bool} {x : Lasting K L D} {t : St K L D} (hc : t.2.2.2 = [] → Cons t) {r}
    (hr : r ∈ (world K a b (fun _ _ => false) st x t).support) : r.2.2.2.2 = [] → Cons r.2 := by
  obtain ⟨s, T, f, e⟩ := t
  intro hn
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩
  · obtain ⟨h1, h⟩ := mem_key hr
    rw [h1] at hn; have c := hc hn
    rcases h with ⟨h2, h3⟩ | ⟨-, h2, x, hx, -⟩
    · intro q hq; rw [h2] at hq; rw [h3]; exact c q hq
    · intro q hq; rw [h2] at hq; obtain ⟨y, hy, hd⟩ := c q hq; exact ⟨y, hx.keep hy, hd⟩
  · rcases mem_enc hr with h | ⟨-, -, -, x, m, T₁, h1, h2, -, hbook, -, hslip⟩
    · rw [h] at hn ⊢; exact hc hn
    · rw [hslip] at hn
      split_ifs at hn with g
      have c := hc hn
      intro q hq; rw [hbook] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨y, hy, hd⟩ := c q hq; exact ⟨y, h2.keep (h1.keep hy), hd⟩
      · rw [List.mem_singleton] at hq; subst hq
        refine ⟨x, ?_, ?_⟩
        · rw [h2.other (by simp)]; exact h1.self
        · have g' := (not_or.mp g).2; simp only [ne_eq, not_not] at g'; simpa using g'
  · obtain ⟨h1, h⟩ := mem_dec hr
    rw [h1] at hn; have c := hc hn
    rcases h with ⟨h2, h3⟩ | ⟨-, h2, ⟨-, -, -, -, h3⟩ | ⟨-, x, hx, -⟩⟩
    · intro q hq; rw [h2] at hq; rw [h3]; exact c q hq
    · intro q hq; rw [h2] at hq; rw [h3]; exact c q hq
    · intro q hq; rw [h2] at hq; obtain ⟨y, hy, hd⟩ := c q hq; exact ⟨y, hx.keep hy, hd⟩
theorem host_stored {x : Lasting K L D} {t : St K L D} (hc : Cons t) :
    world K a b (fun _ _ => false) false x t = world K a b (fun _ _ => false) true x t := by
  obtain ⟨s, T, f, e⟩ := t
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩
  · rfl
  · rfl
  · simp only [world]
    by_cases g : l ∈ s.keys
    · rw [if_pos g, if_pos g]
      rcases h : s.given l ct with _ | y
      · simp only [Bool.false_eq_true, ↓reduceIte, h]
      · obtain ⟨q, hq, rfl, rfl, rfl⟩ := given_some h
        obtain ⟨x, hx, hd⟩ := hc q hq
        simp only at hx
        simp only [Bool.false_eq_true, ↓reduceIte, h, tab, hx, Option.elim, PMF.pure_map]
        rw [hd]
    · rw [if_neg g, if_neg g]
theorem dead_slips {uf : ℕ → ℕ → Bool} {st : Bool} {x : Lasting K L D} {t : St K L D} {r}
    (hr : r ∈ (world K a b uf st x t).support) (d : t.2.2.2 ≠ []) : r.2.2.2.2 ≠ [] := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ d
  exact List.ne_nil_of_mem ((keep_mono hr).2 p hp)
theorem couple (p : Prog (Lasting K L D) Lasting.Reply Bool) {t : St K L D} (ht : Good a b t) (hc : t.2.2.2 = [] → Cons t) :
    val (world K a b (fun _ _ => false) false) (fun r t => indB r * indB (decide (t.2.2.2 = []))) p t =
      val (world K a b (fun _ _ => false) true) (fun r t => indB r * indB (decide (t.2.2.2 = []))) p t := by
  refine val_congr_dead (fun t => Good a b t ∧ (t.2.2.2 = [] → Cons t)) (fun t => t.2.2.2 ≠ [])
    (fun x t d r hr => dead_slips hr d) (fun x t d r hr => dead_slips hr d) (fun a t d => by simp [d, indB])
    (fun x t h _ r hr => ⟨keep_good h.1 hr, keep_cons h.2 hr⟩) (fun x t h d F _ => ?_) p ⟨ht, hc⟩
  rw [host_stored (h.2 (not_not.mp d))]
end Rime.Estimates.Repair.Last
