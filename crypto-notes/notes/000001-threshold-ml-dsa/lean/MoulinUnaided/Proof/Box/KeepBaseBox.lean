import MoulinUnaided.Proof.Box.KeepBase
open Common Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Keep
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {D D' : Duo G} {r of no : ℕ} {l : List KeyState} {k : KeyState} {α β : Type}

namespace Keep
def All (p : PMF α) (P : α → Prop) : Prop := ∀ a ∈ p.support, P a
variable {P Q : α → Prop} {p : PMF α}
theorem All.pure {a : α} (h : P a) : All (PMF.pure a) P := fun _ e => (PMF.mem_support_pure_iff ..).1 e ▸ h
theorem All.any (h : ∀ a, P a) : All p P := fun a _ => h a
theorem All.mono (h : All p P) (i : ∀ a, P a → Q a) : All p Q := fun a e => i a (h a e)
theorem All.bind {p : PMF β} {f : β → PMF α} {R : β → Prop} (h : All p R) (h' : ∀ b, R b → All (f b) P) :
    All (p.bind f) P := fun a e => let ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 e; h' b (h b hb) a e
theorem All.bind_any {p : PMF β} {f : β → PMF α} (h : ∀ b, All (f b) P) : All (p.bind f) P :=
  All.bind (All.any fun _ => trivial) fun b _ => h b
theorem All.map {p : PMF β} {f : β → α} (h : All p fun b => P (f b)) : All (p.map f) P :=
  fun _ e => let ⟨b, hb, e⟩ := (PMF.mem_support_map_iff ..).1 e; e ▸ h b hb
theorem keeps_of_all {x : Call G} (h : All (fixed O (both x D)) (·.2.Facts O)) : Keeps O D x :=
  (mean_le _ fun r e => by rw [if_pos (h r e)]).trans zero_le
theorem All.drawn {p : PMF α} {f : α → Boxed β} {P : β × List KeyState → Prop} (h : ∀ a, All (onBox G O (f a) l) P) :
    All (onBox G O (sample p >>= f) l) P := by
  rw [onBox_bind, onBox_sample]
  exact All.bind (All.map (P := (·.2 = l)) (All.any fun _ => rfl)) fun b e => e ▸ h b.1
theorem All.called {z : Ora} {f : z.Ans → Boxed β} {P : β × List KeyState → Prop} (h : All (onBox G O (f (O z)) l) P) :
    All (onBox G O (boxed (call z) >>= f) l) P := by
  rwa [onBox_bind, onBox_boxed, fixed_call, PMF.pure_map, PMF.pure_bind]
theorem All.under (hk : l[of]? = some k) {x : Step} {d : x.Value} {P : x.Value × List KeyState → Prop}
    (h : All (fixed O (Box.step G.caps x k)) fun o => ∃ y ∈ o, P (y.1, l.set of y.2)) :
    All (onBox G O (Box.under of x d) l) P := by
  rw [onBox_under O l hk]
  refine All.map (h.mono ?_)
  rintro _ ⟨y, rfl, h⟩
  exact h
theorem All.each : ∀ (n : ℕ) (f : Fin n → Boxed α) (I : ℕ → List KeyState → Prop),
    (∀ (i : Fin n) l, I i l → All (onBox G O (f i) l) fun y => I (i + 1) y.2) → ∀ l, I 0 l → All (onBox G O (Common.each n f) l) fun y => I n y.2
  | 0, _, _, _, _, h => All.pure h
  | n + 1, f, I, step, l, h => by
    simp only [Common.each, onBox_bind, onBox_pure]
    exact All.bind (step 0 l h) fun y hy => All.bind
      (All.each n _ (fun i => I (i + 1)) (fun i => step i.succ) y.2 hy) fun z hz => All.pure hz

theorem set_at (hk : l[of]? = some k) (k' : KeyState) : (l.set of k')[of]? = some k' :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1
theorem set_cases {k' k'' : KeyState} {i : ℕ} (e : (l.set of k')[i]? = some k'') : i = of ∧ k'' = k' ∨ i ≠ of ∧ l[i]? = some k'' := by
  by_cases h : i = of
  · subst h
    rw [List.getElem?_set] at e
    simp only [if_true] at e
    split_ifs at e
    exact .inl ⟨rfl, (Option.some.inj e).symm⟩
  · exact .inr ⟨h, by rwa [List.getElem?_set_ne (Ne.symm h)] at e⟩
theorem holder_set {k' : KeyState} (e : D'.2 = D.2.set of k') (lt : of < D.2.length) (i : ℕ) :
    D'.holder i = if i = of then k' else D.holder i := by
  split_ifs with h
  · subst h; exact holder_eq (e ▸ List.getElem?_set_self lt)
  · simp only [Duo.holder, e, List.getD, List.getElem?_set_ne (Ne.symm h)]
theorem lookup_last {γ : Type} {x : List (ℕ × γ)} (h : x.lookup no = none) (y : γ) : (x ++ [(no, y)]).lookup no = some y := by
  simp [List.lookup_append, h]
theorem put_last (h : k.runs.lookup no = none) (x y : Moulin.Proof.Box.Run) :
    KeyState.put { k with runs := k.runs ++ [(no, x)] } no y = { k with runs := k.runs ++ [(no, y)] } := by
  simp only [KeyState.put, List.map_append, List.map_cons, List.map_nil, if_true]
  have e : k.runs.map (fun b => if b.1 = no then (no, y) else b) = k.runs.map id := List.map_congr_left fun b hb =>
    if_neg fun e => by simpa [e] using List.lookup_eq_none_iff.1 h b hb
  rw [e, List.map_id]

theorem moveIn_all {id : Dig} (hk : l[of]? = some k) (h1 : k.runs.lookup no = none) (h2 : k.runs.length ≤ G.Rh)
    (h3 : no = 0 ∨ k.live.isSome) : All (onBox G O (moveIn of no id) l) fun y =>
      y.2 = l.set of { k with runs := k.runs ++ [(no, ⟨id, y.1.D, some y.1.ω, some y.1.Xi⟩)] } := by
  unfold moveIn
  rw [onBox_bind]
  refine All.bind (All.under hk (P := fun y => y.2 = l.set of { k with runs := k.runs ++ [(no, ⟨id, y.1, none, none⟩)] }) ?_) ?_
  · rw [Box.step, if_pos ⟨h1, h2, h3⟩, fixed_bind]
    exact All.bind_any fun _ => All.pure ⟨_, rfl, rfl⟩
  rintro ⟨d, _⟩ e
  dsimp only at e ⊢; subst e
  rw [onBox_bind]
  refine All.bind (All.under (set_at hk _)
    (P := fun y => y.2 = l.set of { k with runs := k.runs ++ [(no, ⟨id, d, some y.1, none⟩)] }) ?_) ?_
  · simp only [Box.step, lookup_last h1, fixed_map]
    exact All.map (All.any fun _ => ⟨_, rfl, by rw [List.set_set, put_last h1]⟩)
  rintro ⟨ω, _⟩ e
  dsimp only at e ⊢; subst e
  rw [onBox_bind]
  refine All.bind (All.under (set_at hk _)
    (P := fun y => y.2 = l.set of { k with runs := k.runs ++ [(no, ⟨id, d, some ω, some y.1⟩)] }) ?_) ?_
  · simp only [Box.step, lookup_last h1, fixed_bind]
    exact All.bind_any fun _ => All.bind_any fun _ => All.pure ⟨_, rfl, by rw [List.set_set, put_last h1]⟩
  rintro ⟨xi, _⟩ e
  dsimp only at e ⊢; subst e
  exact All.called (All.pure rfl)
theorem opens_all (hk : l[of]? = some k) {x : Moulin.Proof.Box.Run} {ω} (h1 : k.runs.lookup 0 = some x) (h2 : x.ω = some ω)
    (h3 : k.shown = none) (d) : All (onBox G O (under of .publish d) l) fun y =>
      let A := O (.a (rhoOf ω)); let b := Moulin.Proof.bits k.cls.row k.s
      ∃ qm, let Tz := opened A k.s qm; y = ((b, Tz), l.set of { k with
        shown := some (qm, Tz), live := if Lives b Tz then some (⟨rhoOf ω, A, high (reduced Tz)⟩, reduced Tz) else none }) := by
  refine All.under hk ?_
  obtain ⟨_, _, _, _⟩ := x
  cases h2
  simp only [Box.step, h1, h3, fixed_bind, fixed_call, PMF.pure_bind]
  exact All.bind_any fun qm => All.pure ⟨_, rfl, qm, rfl⟩
theorem block_all (hk : l[of]? = some k) (live : k.live.isSome) (h1 : k.tries.blocks.lookup no = none)
    (h2 : k.tries.blocks.length < 8 * G.B) (a d) : All (onBox G O (under of (.use (.block no a)) d) l) fun y =>
      ∃ τ : Fin 4 → Moulin.Proof.Box.Attempt, (∀ i, (τ i).stage = .made) ∧
        y.2 = l.set of { k with tries := { k.tries with blocks := k.tries.blocks ++ [(no, τ)] } } := by
  refine All.under hk ?_
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 live
  simp only [Box.step, hx, fixed_map]
  rw [Box.use, if_pos ⟨h1, h2⟩, fixed_bind]
  refine All.map (All.bind_any fun _ => ?_)
  rw [fixed_bind]
  exact All.bind_any fun _ => All.pure ⟨_, rfl, _, fun _ => rfl, rfl⟩
end Keep
end MoulinUnaided.Box
