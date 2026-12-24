import Sylvanite.Proof.Math.Oracle.Sim
import Sylvanite.Proof.Math.Oracle.Split
import Sylvanite.Spec.Bridge
/-! Values hashed from secret master keys and distinct labels are as good as fresh coins. -/
open ENNReal PMF
namespace Sylvanite.Final.Kdf
open Privacy Bridge
open Sylvanite.Comp hiding pure
variable {Q A D B : Type} [DecidableEq Q] [Fintype A] [Nonempty A] [DecidableEq B]

/-- Hash queries, and requests for the value of master `j` under a label. -/
abbrev KR (Q A D B : Type) : Q ⊕ ℕ × B → Type := SumR (RB Q A) fun _ => Option D
abbrev Ms (D : Type) := Log ℕ fun _ => D
abbrev Tb (Q A : Type) := Log Q (RB Q A)

variable (μ : PMF D)

noncomputable def oracle (dv : D → B → Comp Q (RB Q A) D) :
    ∀ q : Q ⊕ ℕ × B, (List (ℕ × B) × Ms D) × Tb Q A →
      PMF (KR Q A D B q × (List (ℕ × B) × Ms D) × Tb Q A)
  | .inl b, s => (ro (unif (RB Q A)) b s.2).map fun o => (o.1, s.1, o.2)
  | .inr jl, s => if jl ∈ s.1.1 then PMF.pure (none, s) else
    (ro (fun _ => μ) jl.1 s.1.2).bind fun a => ((dv a.1 jl.2).run (ro (unif (RB Q A))) s.2).map
      fun o => (some o.1, (jl :: s.1.1, a.2), o.2)

/-- The ideal oracle with the masters not drawn. -/
noncomputable def late (ν : PMF D) :
    ∀ q : Q ⊕ ℕ × B, (List (ℕ × B) × List ℕ) × Tb Q A →
      PMF (KR Q A D B q × (List (ℕ × B) × List ℕ) × Tb Q A)
  | .inl b, s => (ro (unif (RB Q A)) b s.2).map fun o => (o.1, s.1, o.2)
  | .inr jl, s => if jl ∈ s.1.1 then PMF.pure (none, s) else
    ν.map fun d => (some d, (jl :: s.1.1, s.1.2.insert jl.1), s.2)

noncomputable def draw : List ℕ → PMF (Ms D)
  | [] => PMF.pure []
  | j :: js => (draw js).bind fun ms => μ.map fun m => ⟨j, m⟩ :: ms

theorem draw_get {js : List ℕ} {ms} (h : ms ∈ (draw μ js).support) (j) :
    ms.get j = none ↔ j ∉ js := by
  induction js generalizing ms with
  | nil => simp [draw] at h; simp [h]
  | cons i js ih =>
    simp only [draw, mem_support_bind_iff, mem_support_map_iff] at h
    obtain ⟨ms, h, m, -, rfl⟩ := h
    by_cases e : j = i
    · subst e; simp
    · rw [Log.get_cons_ne e, ih h]; simp [e]

theorem draw_length {js : List ℕ} {ms} (h : ms ∈ (draw μ js).support) : ms.length = js.length := by
  induction js generalizing ms with
  | nil => simp [draw] at h; simp [h]
  | cons i js ih =>
    simp only [draw, mem_support_bind_iff, mem_support_map_iff] at h
    obtain ⟨ms, h, m, -, rfl⟩ := h
    simp [ih h]

variable (din : D → B → Q)

/-- A master appears in the hash table, or two are equal. -/
def Bad (ms : Ms D) (L : Tb Q A) : Prop :=
  ∃ j m, ms.get j = some m ∧ ((∃ l, L.get (din m l) ≠ none) ∨ ∃ j' ≠ j, ms.get j' = some m)

variable {μ din} {ε : ℝ≥0∞} (hμ : ∀ m, μ m ≤ ε) {w : Q → ℕ} (hw : ∀ m l, 1 ≤ w (din m l))
  (inj : ∀ m ∈ μ.support, ∀ m' ∈ μ.support, ∀ l l', din m l = din m' l' → m = m' ∧ l = l')

theorem pr_one {E : D → Prop} (hμ : ∀ m, μ m ≤ ε)
    (h : ∀ m ∈ μ.support, ∀ m' ∈ μ.support, E m → E m' → m = m') : Pr μ E ≤ ε := by
  by_cases e : ∃ m ∈ μ.support, E m
  · obtain ⟨m, hm, e⟩ := e
    refine (Pr_mono μ (F := (· = m)) fun a ha h' => h a ha m hm h' e).trans ?_
    exact (PMF.toOuterMeasure_apply_singleton μ m).le.trans (hμ m)
  · rw [pr_eq_zero fun a ha h' => e ⟨a, ha, h'⟩]; exact zero_le

def wt (w : Q → ℕ) (L : Tb Q A) : ℕ := (L.map fun e => w e.1).sum

omit [Fintype A] [Nonempty A] [DecidableEq B] in
include hμ hw inj in
theorem pr_table (L : Tb Q A) : Pr μ (fun m => ∃ l, L.get (din m l) ≠ none) ≤ wt w L * ε := by
  induction L with
  | nil => rw [pr_eq_zero (by simp)]; exact zero_le
  | cons e L ih =>
    obtain ⟨q, r⟩ := e
    refine (Pr_mono μ (F := fun m => (∃ l, din m l = q) ∨ ∃ l, Log.get L (din m l) ≠ none)
      fun m _ h => ?_).trans ((Pr_or ..).trans ?_)
    · obtain ⟨l, h⟩ := h
      by_cases e : din m l = q
      · exact .inl ⟨l, e⟩
      · exact .inr ⟨l, by rwa [Log.get_cons_ne e] at h⟩
    · simp only [wt, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
      refine add_le_add ?_ ih
      by_cases e : ∃ m l, din m l = q
      · obtain ⟨m, l, rfl⟩ := e
        refine (pr_one hμ fun a ha b hb ⟨l, h⟩ ⟨l', h'⟩ => (inj a ha b hb _ _ (h.trans h'.symm)).1).trans ?_
        exact le_mul_of_one_le_left zero_le (by exact_mod_cast hw m l)
      · rw [pr_eq_zero fun m _ ⟨l, h⟩ => e ⟨m, l, h⟩]; exact zero_le

include hμ in
theorem pr_values (ms : Ms D) : Pr μ (fun m => ∃ j, ms.get j = some m) ≤ ms.length * ε := by
  induction ms with
  | nil => rw [pr_eq_zero (by simp)]; exact zero_le
  | cons e ms ih =>
    obtain ⟨i, r⟩ := e
    refine (Pr_mono μ (F := fun m => m = r ∨ ∃ j, Log.get ms j = some m)
      fun m _ h => ?_).trans ((Pr_or ..).trans ?_)
    · obtain ⟨j, h⟩ := h
      by_cases e : j = i
      · subst e; exact .inl (by simpa using h.symm)
      · exact .inr ⟨j, by rwa [Log.get_cons_ne e] at h⟩
    · rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact add_le_add ih (pr_one hμ fun a _ b _ h h' => h.trans h'.symm)

omit [Fintype A] [Nonempty A] [DecidableEq B] in
include hμ hw inj in
theorem pr_bad (js : List ℕ) (L : Tb Q A) :
    Pr (draw μ js) (Bad din · L) ≤ ((wt w L + js.length) * js.length : ℕ) * ε := by
  classical
  induction js with
  | nil => rw [pr_eq_zero (by simp [draw, Bad])]; exact zero_le
  | cons i js ih =>
    rw [draw, pr_bind_ex]
    refine (ex_le_add _ (g := fun ms => if Bad din ms L then 1 else 0)
      (c := (wt w L + js.length : ℕ) * ε) fun ms hms => ?_).trans ?_
    · split_ifs with hb
      · exact (Pr_le_one ..).trans le_self_add
      rw [zero_add, Pr_map, Nat.cast_add, add_mul, ← draw_length μ hms]
      refine le_trans (Pr_mono μ fun m _ ⟨j, m', h, h'⟩ => ?_)
        ((Pr_or ..).trans (add_le_add (pr_table hμ hw inj L) (pr_values hμ ms)))
      by_cases e : j = i
      · subst e
        obtain rfl : m = m' := by simpa using h
        exact h'.imp_right fun ⟨j', e, h⟩ => ⟨j', by rwa [Log.get_cons_ne e] at h⟩
      · rw [Log.get_cons_ne e] at h
        rcases h' with h' | ⟨j', e', h'⟩
        · exact (hb ⟨j, m', h, .inl h'⟩).elim
        · by_cases e2 : j' = i
          · subst e2
            obtain rfl : m = m' := by simpa using h'
            exact .inr ⟨j, h⟩
          · exact (hb ⟨j, m', h, .inr ⟨j', e', by rwa [Log.get_cons_ne e2] at h'⟩⟩).elim
    · rw [← pr_eq_ex]
      refine (add_le_add ih le_rfl).trans ?_
      rw [← add_mul, ← Nat.cast_add]
      gcongr
      simp only [List.length_cons]; nlinarith

/-- The masters can be drawn at the end. -/
theorem late_draw (ν : PMF D) {α} (c : Comp (Q ⊕ ℕ × B) (KR Q A D B) α) :
    (c.run (late ν) (([], []), [])).bind (fun o =>
      ((draw μ o.2.1.2).map fun ms => ((o.2.1.1, ms), o.2.2)).map fun t => (o.1, t)) =
    c.run (oracle μ fun _ _ => coin ν) (([], []), []) := by
  refine (run_kernel (h' := oracle μ fun _ _ => coin ν) (fun s : (List (ℕ × B) × List ℕ) × Tb Q A =>
    (draw μ s.1.2).map fun ms => ((s.1.1, ms), s.2)) (fun _ => True) (by simp) ?_ c _ trivial).trans
    (by simp [draw, PMF.pure_map])
  rintro (b | jl) ⟨⟨lab, js⟩, L⟩ -
  · simp only [late, oracle, PMF.bind_map, PMF.map_comp, Function.comp_def]
    exact PMF.bind_comm ..
  · simp only [late, oracle, PMF.bind_map, Function.comp_def]
    split_ifs with h
    · simp only [PMF.pure_bind, PMF.map_comp]; rfl
    simp only [PMF.bind_map, Function.comp_def, run_coin, PMF.map_comp]
    by_cases hj : jl.1 ∈ js
    · rw [List.insert_of_mem hj]
      refine Eq.trans (PMF.bind_comm ..) (bind_congr_support _ fun ms hms => ?_)
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 fun e => (draw_get μ hms _).1 e hj
      rw [ro_of_some _ hm, PMF.pure_bind]; rfl
    · rw [List.insert_of_not_mem hj, draw]
      simp only [PMF.map_bind, PMF.map_comp]
      refine Eq.trans (PMF.bind_comm ..) (bind_congr_support _ fun ms hms => ?_)
      rw [ro_of_none _ ((draw_get μ hms _).2 hj), PMF.bind_map]
      exact PMF.bind_comm ..

variable (μ din) in
/-- The derivations and masters are the same, the masters lie in the support of `μ`, and the tables agree
outside the points at which values were derived. -/
def Rel (s t : (List (ℕ × B) × Ms D) × Tb Q A) : Prop :=
  s.1 = t.1 ∧ (∀ j m, t.1.2.get j = some m → m ∈ μ.support) ∧ ∀ b, s.2.get b = t.2.get b ∨
    ∃ j l m, (j, l) ∈ t.1.1 ∧ t.1.2.get j = some m ∧ b = din m l

omit [Fintype A] [Nonempty A] [DecidableEq B] in
theorem Bad.mono {ms ms' : Ms D} {L L' : Tb Q A} (h : ms.Le ms') (h' : L.Le L') :
    Bad din ms L → Bad din ms' L' := by
  rintro ⟨j, m, e, k⟩
  refine ⟨j, m, h _ _ e, k.imp (fun ⟨l, k⟩ => ⟨l, ?_⟩) fun ⟨j', a, k⟩ => ⟨j', a, h _ _ k⟩⟩
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 k
  rw [h' _ _ hr]; simp

include inj in
theorem until_bad (f : A → D) {α} (c : Comp (Q ⊕ ℕ × B) (KR Q A D B) α) :
    Lift (fun o o' => Bad din o'.2.1.2 o'.2.2 ∨ o.1 = o'.1) 0
      (c.run (oracle μ fun m l => f <$> ask (R := RB Q A) (din m l)) (([], []), []))
      (c.run (oracle μ fun _ _ => coin ((uniformOfFintype A).map f)) (([], []), [])) := by
  refine (run_until_bad (Rel μ din) (fun _ => False) (fun t => Bad din t.1.2 t.2) (by simp) ?_ ?_ c
    ⟨rfl, by simp, fun _ => .inl rfl⟩).mono (fun a b h => (h.resolve_left id).imp_right And.left) le_rfl
  · rintro (b | jl) t h o ho
    · obtain ⟨o, ho', rfl⟩ := (mem_support_map_iff ..).1 ho
      exact h.mono (.refl _) (ro_le _ ho')
    · simp only [oracle] at ho
      split_ifs at ho
      · simp at ho; subst ho; exact h
      · simp only [mem_support_bind_iff, mem_support_map_iff, run_coin] at ho
        obtain ⟨a, ha, _, ⟨d, -, rfl⟩, rfl⟩ := ho
        exact h.mono (ro_le _ ha) (.refl _)
  rintro (b | jl) ⟨_, L⟩ ⟨⟨lab, ms⟩, L'⟩ ⟨rfl, hs, hL⟩ - hb
  · rcases hL b with e | ⟨j, l, m, -, hm, rfl⟩
    · simp only [oracle]
      refine Lift.map_iff ?_
      dsimp only at e hL
      cases e' : L'.get b with
      | some r =>
        rw [ro_of_some _ e', ro_of_some _ (e.trans e')]
        exact Lift.pure (.inr (.inr ⟨rfl, rfl, hs, hL⟩))
      | none =>
        rw [ro_of_none _ e', ro_of_none _ (e.trans e')]
        refine Lift.of_map _ _ _ fun r _ => .inr (.inr ⟨rfl, rfl, hs, fun b' => ?_⟩)
        by_cases k : b' = b
        · subst k; exact .inl (by simp)
        · simpa only [Log.get_cons_ne k] using hL b'
    · refine Lift.of_forall fun _ _ o ho => .inr (.inl ?_)
      obtain ⟨o, ho', rfl⟩ := (mem_support_map_iff ..).1 ho
      exact ⟨j, m, hm, .inl ⟨l, by rw [ro_get _ ho']; simp⟩⟩
  · obtain ⟨j, l⟩ := jl
    simp only [oracle]
    split_ifs with h
    · exact Lift.pure (.inr (.inr ⟨rfl, rfl, hs, hL⟩))
    refine Lift.bind_same _ fun a ha => ?_
    have hg := ro_get _ ha
    have hle := ro_le _ ha
    have hs' : ∀ j m, a.2.get j = some m → m ∈ μ.support := by
      cases e : Log.get ms j with
      | some r => rw [ro_of_some _ e] at ha; simp at ha; subst ha; exact hs
      | none =>
        rw [ro_of_none _ e] at ha
        obtain ⟨r, hr, rfl⟩ := (mem_support_map_iff ..).1 ha
        intro j' m e'
        by_cases k : j' = j
        · subst k; obtain rfl : r = m := by simpa using e'
          exact hr
        · exact hs j' m (by rwa [Log.get_cons_ne k] at e')
    by_cases hb' : Bad din a.2 L'
    · refine Lift.of_forall fun _ _ o ho => .inr (.inl ?_)
      simp only [mem_support_map_iff, run_coin] at ho
      obtain ⟨_, ⟨d, -, rfl⟩, rfl⟩ := ho
      exact hb'
    have e : L.get (din a.1 l) = none := by
      rcases hL (din a.1 l) with e | ⟨j', l', m, h1, h2, h3⟩
      · exact e.trans (by_contra fun k => hb' ⟨j, _, hg, .inl ⟨l, k⟩⟩)
      · obtain ⟨rfl, rfl⟩ := inj _ (hs' _ _ hg) _ (hs _ _ h2) _ _ h3
        exact (hb' ⟨j, _, hg, .inr ⟨j', fun k => h (k ▸ h1), hle _ _ h2⟩⟩).elim
    simp only [run_map, run_ask, run_coin, ro_of_none _ e, PMF.map_comp]
    refine Lift.of_map _ _ _ fun r _ => .inr (.inr ⟨rfl, rfl, hs', fun b => ?_⟩)
    by_cases k : b = din a.1 l
    · exact .inr ⟨j, l, a.1, by simp, hg, k⟩
    · refine (hL b).imp (fun e => (Log.get_cons_ne k ..).trans e) fun ⟨j', l', m, h1, h2, h3⟩ =>
        ⟨j', l', m, by simp [h1], hle _ _ h2, h3⟩

include hμ hw inj in
/-- `n` bounds the hash queries of weight `w`, and `u` the requests for derived values. -/
theorem close (f : A → D) {α} {c : Comp (Q ⊕ ℕ × B) (KR Q A D B) α} {n u : ℕ}
    (hn : c.Cost (Sum.elim w fun _ => 0) n) (hu : c.Cost (Sum.elim (fun _ => 0) fun _ => 1) u) :
    Close (((n + u) * u : ℕ) * ε)
      ((c.run (oracle μ fun m l => f <$> ask (R := RB Q A) (din m l)) (([], []), [])).map Prod.fst)
      ((c.run (oracle μ fun _ _ => coin ((uniformOfFintype A).map f)) (([], []), [])).map
        Prod.fst) := by
  refine ((until_bad inj f c).close_bad_right (bad := fun o => Bad din o.2.1.2 o.2.2)
    fun _ _ h => h).mono ?_
  rw [zero_add, ← late_draw]
  refine Pr_bind_le _ _ _ fun o ho => ?_
  rw [Pr_map, Pr_map]
  refine (pr_bad hμ hw inj ..).trans ?_
  have h1 := hn.run_measure (fun s => wt w s.2) (by
    rintro (b | jl) s o ho
    · obtain ⟨o, ho', rfl⟩ := (mem_support_map_iff ..).1 ho
      rcases mem_support_ro _ ho' with e | e
      · dsimp only; rw [e.2]; omega
      · dsimp only; rw [e.2.2]; simp [wt, add_comm]
    · simp only [late] at ho
      split_ifs at ho <;> simp at ho
      · subst ho; simp
      · obtain ⟨_, -, rfl⟩ := ho; simp) _ o ho
  have h2 := hu.run_measure (fun s => s.1.2.length) (by
    rintro (b | jl) s o ho
    · obtain ⟨o, ho, rfl⟩ := (mem_support_map_iff ..).1 ho; simp
    · simp only [late] at ho
      split_ifs at ho <;> simp at ho
      · subst ho; simp
      · obtain ⟨_, -, rfl⟩ := ho
        by_cases k : jl.1 ∈ s.1.2 <;> simp [k]) _ o ho
  simp only [wt, List.map_nil, List.sum_nil, zero_add, List.length_nil] at h1 h2
  gcongr
  exact h1

end Sylvanite.Final.Kdf
