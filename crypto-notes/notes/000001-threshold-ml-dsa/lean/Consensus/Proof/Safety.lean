import Consensus.Proof.Front
import Consensus.Proof.Run
/-! From runs with no forgery and no collision to the bound on safety. -/
noncomputable section
namespace Consensus
open Common Classical
open scoped ENNReal

variable (G : Setting) (n : ℕ)

def Call.key : Call → Option KeyCall
  | .draw => some .draw
  | .vote i T j s _ => some (.sign i (message (S G) T j s))
  | .other i m => some (.sign i m)
  | .corrupt i => some (.leak i)
  | _ => none
def front : Front Call where
  allowed := Allowed G
  shows := Call.shows G
  act := Call.key G
  shown c k hk := by
    cases c <;> simp only [Call.shows, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hk
    · obtain ⟨_, _, _, _, rfl⟩ := hk; exact ⟨_, _, _, rfl⟩
    · obtain ⟨_, _, _, _, rfl⟩ := hk; exact ⟨_, _, _, rfl⟩
    · rcases hk with rfl | rfl <;> exact ⟨_, _, _, rfl⟩
theorem answer_eq : answer G = (front G).answer := by
  funext c log
  cases c <;> rfl
theorem keys_eq (log : Log) : (front G).keys log = keys log := by
  unfold Front.keys keys
  congr 2
  funext ⟨c, r⟩
  cases c <;> simp [front, Call.key]

variable {G n} in
theorem clean_of_inv {log st} (h : (front G).Inv n log st) (hf : ∀ i < n, ¬ Forged (S G) i st) : Clean G log := by
  intro c r early he pk m sig hs hv i hi hc
  rcases h.clean hf he hs hv ((keys_eq G log).symm ▸ hi) with ⟨⟨c', r'⟩, hx, e⟩ | ⟨⟨c', r'⟩, hx, e⟩
  · cases c' <;> simp only [front, Call.key, Option.some.injEq, reduceCtorEq, KeyCall.sign.injEq] at e
    · obtain ⟨rfl, rfl⟩ := e; exact .inl ⟨_, _, _, _, rfl, r', hx⟩
    · obtain ⟨rfl, rfl⟩ := e; exact .inr ⟨r', hx⟩
  · cases c' <;> simp only [front, Call.key, Option.some.injEq, reduceCtorEq, KeyCall.leak.injEq] at e
    subst e; exact absurd ⟨r', hx⟩ hc

/-- Each outcome of the game is sound, and clean unless a key is forged. -/
theorem run_leaves (A : Adversary) :
    Leaves (fun r => Sound G r.1 ∧ ((∀ i < n, ¬ Forged (S G) i r.2) → Clean G r.1))
      ((run G A).serve (store (S G) n) ([], [])) := by
  unfold run
  rw [map_eq, serve_bind, answer_eq]
  exact leaves_bind ((front G).inv_run (S G) n A) fun r hr => ⟨hr.sound, clean_of_inv hr⟩
theorem play_leaves (A : Adversary) : Leaves (Sound G) (play G n A) :=
  leaves_bind (run_leaves G n A) fun _ hr => hr.1

/-- A search among all pairs finds a collision if there is one. -/
theorem find_collision {β γ : Type} (f : β → γ) (xs : List β) (d : β × β)
    (h : ¬ ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    let z := ((xs ×ˢ xs).find? fun x => x.1 ≠ x.2 ∧ f x.1 = f x.2).getD d
    z.1 ≠ z.2 ∧ f z.1 = f z.2 := by
  push Not at h
  obtain ⟨x, hx, y, hy, e, ne⟩ := h
  cases hz : (xs ×ˢ xs).find? fun x => x.1 ≠ x.2 ∧ f x.1 = f x.2 with
  | none =>
    have := List.find?_eq_none.1 hz (x, y) (List.pair_mem_product.2 ⟨hx, hy⟩)
    simp [ne, e] at this
  | some z => simpa using List.find?_some hz

/-- The success of a finder that plays a game and compares a list of inputs. -/
theorem coll_ge {α : Type} (S : Suite) (p : Closed α) (xs : α → List (Bytes × Bytes)) :
    (ex p fun a => ind (¬ ∀ x ∈ xs a, ∀ y ∈ xs a, S.hash x.1 x.2 = S.hash y.1 y.2 → x = y)).toReal ≤
      S.coll (p.bind fun a => .ret (((xs a ×ˢ xs a).find? fun x =>
        x.1 ≠ x.2 ∧ S.hash x.1.1 x.1.2 = S.hash x.2.1 x.2.2).getD (([], []), ([], [])))) := by
  have e : ∀ C : Closed ((Bytes × Bytes) × (Bytes × Bytes)), S.coll C =
      chance (C.bind fun x => .ret (x.1 ≠ x.2 ∧ S.hash x.1.1 x.1.2 = S.hash x.2.1 x.2.2)) := fun _ => rfl
  rw [e, chance_eq, ex_bind, ex_bind]
  refine ENNReal.toReal_mono (ex_ind_ne_top _ _) (ex_mono _ fun a => ind_mono fun h => ?_)
  convert find_collision (fun x : Bytes × Bytes => S.hash x.1 x.2) (xs a) (([], []), ([], [])) h

theorem real_of_le {a c : ℝ≥0∞} {b : ℕ → ℝ≥0∞} {s : Finset ℕ} (h : a ≤ ∑ i ∈ s, b i + c) (hb : ∀ i, b i ≠ ⊤)
    (hc : c ≠ ⊤) : a.toReal ≤ ∑ i ∈ s, (b i).toReal + c.toReal := by
  have hs : ∑ i ∈ s, b i ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => hb i
  rw [← ENNReal.toReal_sum fun i _ => hb i, ← ENNReal.toReal_add hs hc]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hs, hc⟩) h

/-- An event that no sound run without forgery and collision shows. -/
theorem bound_of_core (A : Adversary) (E : Log → Prop)
    (core : ∀ log, Sound G log → Clean G log → Apart G log → ¬ E log) :
    chance (E <$> play G n A) ≤
      ∑ i ∈ Finset.range n, (S G).euf (forger (S G) n i (run G A)) + (S G).coll (finder G n A) := by
  have h := union_bound (S G) n (run G A) E (fun log => ¬ Apart G log)
    (leaves_mono (run_leaves G n A) fun r hr e => by
      by_contra hn
      push Not at hn
      exact core r.1 hr.1 (hr.2 hn.1) hn.2 e)
  have h2 := coll_ge (S G) (play G n A) hashed
  have e1 : ∀ P : Log → Prop, (ex (play G n A) fun a => ind (P a)) =
      ex ((run G A).serve (store (S G) n) ([], [])) fun r => ind (P r.1) := fun P => ex_bind _ _ _
  rw [chance_map, e1]
  refine (real_of_le h (fun _ => wins_ne_top _ _) (ex_ind_ne_top _ _)).trans (add_le_add ?_ ?_)
  · exact Finset.sum_le_sum fun i _ => (euf_eq _ _).ge
  · rw [← e1 fun log => ¬ Apart G log]
    exact h2

theorem safety_of_core (core : Core) : Safety := fun G n A hL =>
  bound_of_core G n A _ fun log a b c e => (core G log hL a b c).elim fun x y => e.elim x y

theorem trusted_of_sound {G : Setting} {log : Log} (hs : Sound G log)
    (few : ∀ T h, Accepted log T h → Few log T) : ∀ early, early <:+ log → ∀ T h, Accepted early T h →
      Trusted log h := by
  intro early
  induction early with
  | nil => rintro _ T h ⟨_, _, hx⟩; cases hx
  | cons x early ih =>
    rintro he T h ⟨why, r, hx⟩
    have he' : early <:+ log := (List.suffix_cons _ _).trans he
    rcases List.mem_cons.1 hx with rfl | hx'
    · have acc : Accepted log T h := ⟨why, r, he.subset hx⟩
      refine .few ?_ acc (few T h acc)
      rcases (hs _ _ _ he).2.1 with e | ⟨T', a⟩
      · obtain ⟨r, hr⟩ := e
        exact .genesis ⟨r, he'.subset hr⟩
      · exact ih he' T' _ a
    · exact ih he' T h ⟨why, r, hx'⟩

theorem all_trusted : AllTrusted := fun G n A log hl few =>
  trusted_of_sound (of_support (play_leaves G n A) hl) few log List.suffix_rfl

end Consensus
