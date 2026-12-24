import Sylvanite.Spec.Final.Quantum
import Sylvanite.Spec.Final.Server
import Sylvanite.Proof.Math.Oracle.Basic
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-! Models in which the hash oracle answers a query the same way each time, and what follows for checks. -/
open ENNReal
namespace Sylvanite.Tok
open Final Final.Model Sylvanite.Comp
variable {Q : Type} {R : Q → Type}

/-- `knows s q r`: from state `s` on, the answer to `q` is `r`. -/
structure Memory (M : Model Q R) where
  knows : M.σ → ∀ q, R q → Prop
  mono : ∀ x s, ∀ o ∈ (M.step x s).support, ∀ q r, knows s q r → knows o.2 q r
  learns : ∀ q s, ∀ o ∈ (M.step (.inr q) s).support, knows o.2 q o.1
  same : ∀ q r s, knows s q r → ∀ o ∈ (M.step (.inr q) s).support, o.1 = r

def Memory.rom [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] : Memory (rom Q R) where
  knows L q r := Log.get (R := R) L q = some r
  mono
    | .inl e, _ => e.elim
    | .inr _, _ => fun _ ho q r h => ro_le (unif R) ho q r h
  learns _ _ _ ho := ro_get (unif R) ho
  same _ _ _ h o ho := by
    have : o ∈ (ro (unif R) _ _).support := ho
    rw [ro_of_some _ h] at this
    simp at this; rw [this]

variable {M : Model Q R} (K : Memory M) {α : Type}

/-- The hash oracle of a model. -/
abbrev hashH (M : Model Q R) : ∀ q, M.σ → PMF (R q × M.σ) := fun q => M.step (.inr q)

theorem Memory.run_mono (c : Comp Q R α) (s : M.σ) : ∀ o ∈ (c.run (hashH M) s).support, ∀ q r,
    K.knows s q r → K.knows o.2 q r := fun o ho q r h =>
  run_inv (h := hashH M) (fun t => K.knows t q r) (fun x t ht o ho => K.mono (.inr x) t o ho q r ht) c s h o ho

def Memory.extend {E τ : Type} {RE : E → Type} (h : ∀ e, τ → Comp Q R (RE e × τ)) (t₀ : τ) (cost : E → ℕ) :
    Memory (M.extend h t₀ cost) where
  knows s := K.knows s.2
  mono
    | .inl e, s => fun o ho q r hk => by
      obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact K.run_mono _ _ o' ho' q r hk
    | .inr x, s => fun o ho q r hk => by
      obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact K.mono _ _ o' ho' q r hk
  learns q s o ho := by
    obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact K.learns _ _ o' ho'
  same q r s hk o ho := by
    obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact K.same _ _ _ hk o' ho'

noncomputable def Memory.qrom [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (X : Quantum.Reg Q) :
    Memory (qrom R X) := Memory.rom.extend _ _ _

/-- The program returns `a` on known answers. -/
inductive Yields (k : ∀ q, R q → Prop) : Comp Q R α → α → Prop
  | pure (a) : Yields k (.pure a) a
  | query (q f r a) : k q r → Yields k (f r) a → Yields k (.query q f) a

theorem Yields.mono {k k' : ∀ q, R q → Prop} (h : ∀ q r, k q r → k' q r) {c : Comp Q R α} {a}
    (hy : Yields k c a) : Yields k' c a := by
  induction hy with
  | pure a => exact .pure a
  | query q f r a hk _ ih => exact .query q f r a (h _ _ hk) ih

theorem Memory.yields_of_run {c : Comp Q R α} (hc : c.Det) (s : M.σ) :
    ∀ o ∈ (c.run (hashH M) s).support, Yields (K.knows o.2) c o.1 := by
  induction hc generalizing s with
  | pure a => intro o ho; simp at ho; subst ho; exact .pure a
  | query q f _ ih =>
    intro o ho
    rw [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨p, hp, ho⟩ := ho
    exact .query q f p.1 _ (K.run_mono _ _ o ho _ _ (K.learns q s p hp)) (ih _ _ o ho)

theorem Memory.run_of_yields {c : Comp Q R α} {a : α} {k} (hy : Yields k c a) (s : M.σ)
    (hk : ∀ q r, k q r → K.knows s q r) : ∀ o ∈ (c.run (hashH M) s).support, o.1 = a := by
  induction hy generalizing s with
  | pure a => intro o ho; simp at ho; rw [ho]
  | query q f r a hr _ ih =>
    intro o ho
    rw [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨p, hp, ho⟩ := ho
    rw [K.same q r s (hk _ _ hr) p hp] at ho
    exact ih p.2 (fun q r h => K.mono (.inr _) s p hp q r (hk q r h)) o ho

variable {Leak : Type} (S : Scheme Q R Leak)

/-- The real servers and the model, as one handler. -/
noncomputable def srvH (M : Model Q R) : ∀ q : (M.E ⊕ Q) ⊕ Srv, S.Servers × M.σ →
    PMF (SumR (SumR M.RE R) (Srv.Ans Leak) q × S.Servers × M.σ)
  | .inl q, s => (M.step q s.2).map fun o => (o.1, s.1, o.2)
  | .inr q, s => ((S.servers q s.1).run (hashH M) s.2).map fun o => (o.1.1, o.1.2, o.2)

theorem run_hon (c : Comp Q R α) (s : M.σ) : (hon (M := M) c).run M.step s = c.run (hashH M) s := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih => simp only [hon, subst_query, run_bind, run_ask, run_query] at ih ⊢; simp only [ih]
  | sample p k ih => simp only [hon, subst_sample, run_sample] at ih ⊢; simp only [ih]

theorem run_serve (A : M.Adv Srv (Srv.Ans Leak) α) (s : S.Servers) (m : M.σ) :
    (serve S.servers A s).run M.step m = (A.run (srvH S M) (s, m)).map fun o => ((o.1, o.2.1), o.2.2) := by
  induction A generalizing s m with
  | pure a => simp [serve, PMF.pure_map]
  | query q k ih =>
    simp only [serve, sim_query, run_query, PMF.map_bind] at ih ⊢
    rw [run_bind]
    rcases q with q | q
    · simp [srvH, PMF.bind_map, Function.comp_def, ih]
    · simp [srvH, PMF.bind_map, Function.comp_def, ih, run_hon]
  | sample p k ih => simp only [serve, sim_sample, run_sample, PMF.map_bind] at ih ⊢; simp only [ih]

theorem real_eq (A : M.Adv Srv (Srv.Ans Leak) α) :
    S.real A = M.init.bind fun m => (A.run (srvH S M) ({}, m)).map Prod.fst := by
  simp only [Scheme.real, Model.run, run_map, run_serve, PMF.map_comp]; rfl

/-- Key `i` exists and accepts `y` for `x` under `t`. -/
def Memory.Good (s : S.Servers × M.σ) (i : ℕ) (t x y : Bytes) : Prop :=
  ∃ k l, s.1.keys[i]? = some (some k) ∧ Yields (K.knows s.2) (S.verify k.1 t x y) (l, true)

theorem onKey_state {β} (s : S.Servers) (i : ℕ) (d : β) (c) (m : M.σ) :
    ∀ o ∈ ((S.onKey s i d c).run (hashH M) m).support, o.1.2 = s := by
  intro o ho
  unfold Scheme.onKey at ho
  split at ho
  · simp at ho; obtain ⟨_, _, _, rfl⟩ := ho; rfl
  · simp at ho; rw [ho]

theorem servers_keys (q : Srv) (s : S.Servers) (m : M.σ) :
    ∀ o ∈ ((S.servers q s).run (hashH M) m).support, s.keys <+: o.1.2.keys := by
  intro o ho
  cases q
  case key src =>
    have h0 : ∀ p ∈ ((S.newSeed src s).run (hashH M) m).support, p.1.2.keys = s.keys := by
      intro p hp
      rcases src with _ | ⟨j, label⟩
      · simp [Scheme.newSeed] at hp; obtain ⟨_, _, rfl⟩ := hp; rfl
      · simp only [Scheme.newSeed] at hp
        split at hp
        · simp at hp; rw [hp]
        · simp at hp; obtain ⟨_, _, _, _, _, _, rfl⟩ := hp; rfl
    simp only [Scheme.servers, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨⟨seed, s'⟩, m'⟩, hp, ho⟩ := ho
    have := h0 _ hp
    dsimp only at this ho
    cases seed
    · simp at ho; rw [ho, ← this]; exact List.prefix_append _ _
    · simp at ho; obtain ⟨_, _, _, _, rfl⟩ := ho; rw [← this]; exact List.prefix_append _ _
  case start i t xs =>
    simp only [Scheme.servers, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨⟨⟨l, r⟩, s'⟩, m'⟩, hp, ho⟩ := ho
    have := onKey_state S _ _ _ _ _ _ hp
    simp at ho this; rw [ho, this]
  case finish j resp =>
    simp only [Scheme.servers] at ho
    split at ho
    · rw [run_map, PMF.mem_support_map_iff] at ho; obtain ⟨_, _, rfl⟩ := ho; rfl
    · simp at ho; rw [ho]
  all_goals simp only [Scheme.servers] at ho; rw [onKey_state S _ _ _ _ _ o ho]

theorem Memory.Good.step {s i t x y} (h : K.Good S s i t x y) (q) :
    ∀ o ∈ (srvH S M q s).support, K.Good S o.2 i t x y := by
  obtain ⟨k, l, h1, h2⟩ := h
  intro o ho
  rcases q with q | q <;> obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  · exact ⟨k, l, h1, h2.mono (K.mono _ _ o' ho')⟩
  · obtain ⟨e, he⟩ := servers_keys S q _ _ o' ho'
    refine ⟨k, l, ?_, h2.mono (K.run_mono _ _ o' ho')⟩
    dsimp only
    rw [← he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1, h1]

theorem Memory.good_of_check (hd : ∀ sk t x y, (S.verify sk t x y).Det) (s i t x y) :
    ∀ o ∈ (srvH S M (.inr (.check i t x y)) s).support, o.1.2 = true → K.Good S o.2 i t x y := by
  intro o ho h
  obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  simp only [Scheme.servers, Scheme.onKey] at ho'
  split at ho'
  · rename_i k hk
    simp only [run_map, PMF.map_comp, PMF.mem_support_map_iff] at ho'
    obtain ⟨⟨⟨l, r⟩, m⟩, hm, rfl⟩ := ho'
    simp at h; subst h
    exact ⟨k, l, hk, K.yields_of_run (hd _ _ _ _) _ _ hm⟩
  · simp at ho'; subst ho'; simp at h

theorem Memory.Good.check {s i t x y} (h : K.Good S s i t x y) :
    ∀ o ∈ (srvH S M (.inr (.check i t x y)) s).support, o.1.2 = true := by
  obtain ⟨k, l, h1, h2⟩ := h
  intro o ho
  obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  simp only [Scheme.servers, Scheme.onKey, h1] at ho'
  simp only [run_map, PMF.map_comp, PMF.mem_support_map_iff] at ho'
  obtain ⟨⟨⟨l', r⟩, m⟩, hm, rfl⟩ := ho'
  have := K.run_of_yields h2 _ (fun _ _ h => h) _ hm
  simp at this; simp [this.2]

theorem Memory.every_check (i : ℕ) (t : Bytes) (l : List (Bytes × Bytes)) (s)
    (h : ∀ io ∈ l, K.Good S s i t io.1 io.2) :
    ∀ o ∈ ((every (l.map fun io => Prod.snd <$> call (M := M) (RG := Srv.Ans Leak) (.check i t io.1 io.2))).run
      (srvH S M) s).support, o.1 = true := by
  induction l generalizing s with
  | nil => intro o ho; simp [every] at ho; rw [ho]
  | cons io l ih =>
    intro o ho
    simp only [List.map_cons, every, run_bind, run_map, call, run_ask, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at ho
    obtain ⟨_, ⟨p, hp, rfl⟩, o', ho', ho⟩ := ho
    have h1 := (h io (by simp)).check K S p hp
    have h2 := ih p.2 (fun io' hio => Memory.Good.step K S (h io' (by simp [hio])) (.inr (.check i t io.1 io.2)) p hp) o' ho'
    simp at ho; rw [ho]; simp [h1, h2]

end Sylvanite.Tok
