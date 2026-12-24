import Seed.Proof.PhasePath
import Seed.Proof.PhasePoly
import Seed.Witness.Run
/-! # An adversary that relays posts, stage by stage -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Seed.Witness Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}
  [hk : Fact (∀ r i j s s', w.Opens r i j s s')]

abbrev Board (w : Game F A K G Col I V Dg Tl Root k f) := F → Option (Post F w.τ)
/-- The delivery to j of the posts P as posts of the step s. -/
def give (s : Step) (P : w.Board) (j : F) : Inbox F w.τ :=
  (fun s' i => if s' = s then (P i).map fun y => (y.1, y.2.1, y.2.2.1 j, y.2.2.2 j) else none, fun _ _ => none)
/-- The same posts as j reads them. -/
def plain (s : Step) (P : w.Board) (j : F) (s' : Step) (i : F) : Option (Got F w.τ) :=
  if s' = s then (P i).map fun y => (y.2.1, y.2.2.1 j, y.2.2.2 j) else none
omit hk in
theorem under_give {s : Step} {P : w.Board} {c} (h : ∀ i u, P i = some u → u.1 = c) (j : F) :
    (under (give s P j) c).1 = plain s P j := funext fun s' => funext fun i => by
  simp only [under, give, plain]
  split_ifs
  · cases e : P i with
    | none => rfl
    | some u => simp [h i u e]
  · rfl
omit hk in
theorem view_give {m : Member F w.τ} {s : Step} {P : w.Board} (h : ∀ i u, P i = some u → u.1 = context w.plan m s)
    (j : F) : (view w.plan m (give s P j)).1 = plain s P j := funext fun s' => by
  by_cases e : s' = s
  · subst e; exact congrFun (under_give h j) s'
  · funext i; simp [view, under, give, plain, e]
/-- Each party of the list takes its delivery, and the adversary notes its post. -/
def stage (x : F → Inbox F w.τ) : List F → w.Board → (w.Board → w.Adversary α) → w.Adversary α
  | [], P, c => c P
  | j :: L, P, c => .ask (.round j (x j)) fun r => stage x L (Function.update P j r.join) c
abbrev host (real : Bool) (z : w.Draws) : (x : w.Call) → w.State → x.Reply × w.State :=
  fun x σ => (reply z σ real x, step z σ real x)
omit hk in
theorem stage_calls (mark : w.Call → Bool) (c : ℕ) (hm : ∀ j x, (mark (.round j x)).toNat = c) (x : F → Inbox F w.τ)
    (n : ℕ) (g : w.Board → w.Adversary α) (hg : ∀ P, (g P).Calls mark n) :
    ∀ (L : List F) P, (stage x L P g).Calls mark (c * L.length + n)
  | [], P => by simpa [stage] using hg P
  | j :: L, P => by
    refine ⟨by rw [hm]; simp [mul_add]; omega, fun r => ?_⟩
    rw [hm]
    convert stage_calls mark c hm x n g hg L _ using 1
    simp [mul_add]; omega

/-- The secret is not set, or holds values. -/
def Sec (_ : w.Draws) (σ : w.State) : Prop := σ.secret = none ∨ ∃ a, σ.secret = some (some a)
def Free (σ : w.State) (j : F) : Prop := j ∈ w.base.committee ∧ j ∉ w.first ∧ j ∉ σ.corrupt ∧ j ∉ σ.wiped
/-- σ' follows σ by one round of each party of L, with the posts O. -/
structure Next (z : w.Draws) (L : List F) (O : w.Board) (σ σ' : w.State) : Prop where
  same : σ'.corrupt = σ.corrupt ∧ σ'.wiped = σ.wiped ∧ σ'.exposed = σ.exposed ∧ σ'.fixed = σ.fixed ∧ σ'.shift = σ.shift
  log : σ.log ⊆ σ'.log
  posted : ∀ j ∈ L, ∀ y ∈ O j, (j, y.1, y.2.1) ∈ σ'.log
  mem : ∀ j ∉ L, σ'.mem j = σ.mem j
  sec : (∀ j ∈ L, (σ'.mem j).went → #((σ'.mem j).out ∪ σ.exposed) ≤ f) → Sec z σ → Sec z σ'
  set : σ.secret ≠ none ∨ (∃ j ∈ L, (σ'.mem j).went) → σ'.secret ≠ none
  keep : (∀ j ∈ L, ¬ (σ'.mem j).went) → σ'.secret = σ.secret

/-- The delivery x to j is timely, if the board holds b or nothing for the step s of the batch n. -/
def Even (σ : w.State) (j : F) (x : Inbox F w.τ) (n : w.τ.Name) (s : Step) (b : F → Option (Body F w.τ))
    (X : Inbox F w.τ) : Prop :=
  let y := (view w.plan (σ.mem j) x).1 s
  nameOf w.plan (σ.mem j) = n ∧ ∀ t ∈ (σ.mem j).last, t = s ∧ (fun i => (y i).map (·.1)) = b ∧
    (∀ i ∈ active w.plan (σ.mem j) \ σ.corrupt, (y i).isSome) ∧
    (∀ i a, y i = some a → (∀ d, a.1 = .deal d → a.2.1 = d.1 j) ∧ ∀ c, a.1 = .spread c → a.2.2 = c j) ∧
    (s = .reveal → x = X ∧ Extends σ n X)
def Kept (n : w.τ.Name) (s : Step) (b : F → Option (Body F w.τ)) (X : Inbox F w.τ) (σ σ' : w.State) : Prop :=
  (∀ c ∈ σ.board n s, c = b) ∧ (∀ u ∈ σ.final n, u = bare X) → σ'.late = σ.late ∧
    ((∀ c ∈ σ'.board n s, c = b) ∧ ∀ u ∈ σ'.final n, u = bare X) ∧
    (∀ n' s', s' ≠ s → σ'.board n' s' = σ.board n' s') ∧ (s ≠ .reveal → σ'.final = σ.final)

theorem out_eq (hc : σ.shift.poly = 0 ∧ σ.shift.tail = none) {j : F} (hj : Free σ j) (x : Inbox F w.τ) :
    out z σ j x = round w.plan (raw z) (env0 z j) (σ.mem j) (filtered σ x) := by
  rw [out, if_pos ⟨mem_sdiff.2 ⟨hj.1, hj.2.1⟩, hj.2.2.1, .inl hj.2.2.2, fun ⟨_, _, _, _, _, _, b⟩ => b (hk.out ..)⟩,
    tables_zero hc.1, env_zero (z := z) hc.2]
theorem round_next (real : Bool) {j : F} {x : Inbox F w.τ} {M o}
    (ho : out z σ j x = some (M, o)) (h : real = true ∨ ¬ M.went) : reply z σ real (.round j x) = some o ∧
      (step z σ real (.round j x)).mem j = M ∧ Next z [j] (fun _ => o) σ (step z σ real (.round j x)) ∧
      ∀ n s b X, filtered σ x = x → Even σ j x n s b X → Kept n s b X σ (step z σ real (.round j x)) := by
  obtain ⟨s, e, h1, h2, h3⟩ : ∃ s, before z σ real j x = { σ with secret := s } ∧
      ((M.went → #(M.out ∪ σ.exposed) ≤ f) → Sec z σ → Sec z { σ with secret := s }) ∧
      (σ.secret ≠ none ∨ M.went → s ≠ none) ∧ (¬ M.went → s = σ.secret) := by
    unfold before
    rw [ho]
    dsimp only
    split_ifs with c
    · obtain rfl := h.resolve_right (not_not.2 c.1)
      unfold goOn
      rw [if_pos (rfl : true = true)]
      split_ifs with d
      · exact ⟨_, rfl, fun a => absurd (a c.1) (not_le.2 d), fun _ => nofun, fun a => absurd c.1 a⟩
      · exact ⟨_, rfl, fun _ _ => .inr ⟨_, rfl⟩, fun _ => nofun, fun a => absurd c.1 a⟩
    · exact ⟨_, rfl, fun _ a => a, fun a b => a.elim (· b) fun a => c ⟨a, b⟩, fun _ => rfl⟩
  have ho' : out z { σ with secret := s } j x = some (M, o) := ho
  simp only [reply, step, e, record, ho']
  refine ⟨rfl, Function.update_self .., ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, List.subset_append_right _ _, fun i hi y hy => ?_,
    fun i hi => Function.update_of_ne (by simpa using hi) .., fun a => h1 ?_, fun a => h2 ?_, fun a => h3 ?_⟩,
    fun n t b X hx ⟨en, ev⟩ ⟨hb, hf⟩ => ?_⟩
  rotate_right
  · have hh : heard { σ with secret := s } j x = (view w.plan (σ.mem j) x).1 :=
      congrArg (fun x => (view w.plan (σ.mem j) x).1) hx
    have hx' : filtered { σ with secret := s } x = x := hx
    have ti : Timely { σ with secret := s } j x := fun u hu _ => by
      obtain ⟨rfl, a1, a2, a3, a4⟩ := ev u hu
      rw [hh, hx']
      exact ⟨fun c hc => (hb c (en ▸ hc)).trans a1.symm, a2, a3, fun e =>
        ⟨fun c hc => (hf c (en ▸ hc)).trans (congrArg bare (a4 e).1.symm), en ▸ (a4 e).1 ▸ (a4 e).2⟩⟩
    have ja : ¬ Jammed { σ with secret := s } j x := fun ⟨_, _, _, _, _, _, _, _, _, a⟩ => a (hk.out ..)
    refine ⟨by simp [ti, ja], ⟨fun c hc => ?_, fun c hc => ?_⟩, fun n' s' hs => if_neg fun a => hs (ev s' a.2).1,
      fun hs => funext fun n' => if_neg fun a => hs (ev _ a.2).1.symm⟩
    rotate_left
    · dsimp only at hc
      split_ifs at hc with a
      · cases e : σ.final n with
        | none =>
          rw [e, hx'] at hc
          exact (Option.some.inj hc).symm.trans (congrArg bare ((ev _ a.2).2.2.2.2 (ev _ a.2).1.symm).1)
        | some d => rw [e] at hc; exact (Option.some.inj hc).symm.trans (hf d e)
      · exact hf c hc
    dsimp only at hc
    split_ifs at hc with a
    · cases e : σ.board n t with
      | none => rw [e, hh] at hc; exact (Option.some.inj hc).symm.trans (ev t a.2).2.1
      | some d => rw [e] at hc; exact (Option.some.inj hc).symm.trans (hb d e)
    · exact hb c hc
  · obtain rfl : i = j := by simpa using hi
    obtain rfl : o = some y := hy
    simp
  all_goals simpa using a

theorem stage_runs (real : Bool) (x : F → Inbox F w.τ) (Q : F → Member F w.τ → Prop) (O : w.Board) :
    ∀ (L : List F) (σ : w.State), L.Nodup → σ.shift.poly = 0 ∧ σ.shift.tail = none → (∀ j ∈ L, Free σ j) →
      (∀ j ∈ L, ∀ σ' : w.State, σ.log ⊆ σ'.log → σ'.exposed = σ.exposed → filtered σ' (x j) = x j) →
      (∀ j ∈ L, ∃ M, round w.plan (raw z) (env0 z j) (σ.mem j) (x j) = some (M, O j) ∧ Q j M) →
      (real = true ∨ ∀ j M, Q j M → ¬ M.went) →
      ∃ σ', Next z L O σ σ' ∧ (∀ j ∈ L, Q j (σ'.mem j)) ∧
        (∀ n s b X, (∀ j ∈ L, Even σ j (x j) n s b X) → (s = .reveal → ∀ j M, Q j M → nameOf w.plan M ≠ n) →
          Kept n s b X σ σ') ∧ ∀ P (c : w.Board → w.Adversary α) r,
        Runs (host real z) (c fun i => if i ∈ L then O i else P i) σ' r → Runs (host real z) (stage x L P c) σ r
  | [], σ, _, _, _, _, _, _ => ⟨σ, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, List.Subset.refl _, nofun, fun _ _ => rfl, fun _ a => a,
      fun a => a.elim id nofun, fun _ => rfl⟩, nofun, 
      fun _ _ _ _ _ _ a => ⟨rfl, a, fun _ _ _ => rfl, fun _ => rfl⟩, fun P c r h => by
          simpa [stage] using h⟩
  | j :: L, σ, hn, hc, hf, hx, hr, hw => by
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨M, hM, hQ⟩ := hr j (by simp)
    have ho : out z σ j (x j) = some (M, O j) := by
      rw [out_eq hc (hf j (by simp)), hx j (by simp) σ (List.Subset.refl _) rfl, hM]
    obtain ⟨e1, e2, n1, kp⟩ := round_next real ho (hw.imp id fun a => a j M hQ)
    generalize hσ : step z σ real (.round j (x j)) = σ₁ at e2 n1 kp
    obtain ⟨s1, s2, s3, s4, s5⟩ := n1.same
    have hm : ∀ i ∈ L, σ₁.mem i = σ.mem i := fun i hi => n1.mem i (by simpa using fun e : i = j => hj (e ▸ hi))
    obtain ⟨σ', n2, hQ', kp', run⟩ := stage_runs real x Q O L σ₁ hn (s5 ▸ hc)
      (fun i hi => by have := hf i (by simp [hi]); rwa [Free, s1, s2])
      (fun i hi σ' a b => hx i (by simp [hi]) σ' (List.Subset.trans n1.log a) (b.trans s3))
      (fun i hi => hm i hi ▸ hr i (by simp [hi])) hw
    obtain ⟨t1, t2, t3, t4, t5⟩ := n2.same
    have hj' : σ'.mem j = σ₁.mem j := n2.mem j hj
    refine ⟨σ', ⟨⟨t1.trans s1, t2.trans s2, t3.trans s3, t4.trans s4, t5.trans s5⟩, List.Subset.trans n1.log n2.log,
      fun i hi y hy => ?_, fun i hi => ?_, fun a b => n2.sec (fun i hi => s3 ▸ a i (by simp [hi])) (n1.sec ?_ b),
      fun a => n2.set ?_, fun a => (n2.keep fun i hi => a i (by simp [hi])).trans (n1.keep ?_)⟩, fun i hi => ?_,
      fun n s b X ev mv hb => ?_, fun P c r h => Runs.ask ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact n2.log (n1.posted i (by simp) y hy)
      · exact n2.posted i hi y hy
    · rw [n2.mem i fun a => hi (by simp [a]), n1.mem i fun a => hi (by simp_all)]
    · simpa [hj'] using a j (by simp)
    · rcases a with a | ⟨i, hi, a⟩
      · exact .inl (n1.set (.inl a))
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact .inl (n1.set (.inr ⟨i, by simp, hj' ▸ a⟩))
        · exact .inr ⟨i, hi, a⟩
    · simpa [hj'] using a j (by simp)
    · rcases List.mem_cons.1 hi with rfl | hi
      · rwa [hj', e2]
      · exact hQ' i hi
    · obtain ⟨a1, a2, a3, a4⟩ := kp n s b X (hx j (by simp) σ (List.Subset.refl _) rfl) (ev j (by simp)) hb
      obtain ⟨b1, b2, b3, b4⟩ := kp' n s b X (fun i hi => by
        obtain ⟨c1, c2⟩ := ev i (by simp [hi])
        rw [Even, hm i hi, s1]
        refine ⟨c1, fun t ht => ⟨(c2 t ht).1, (c2 t ht).2.1, (c2 t ht).2.2.1, (c2 t ht).2.2.2.1, fun e => ?_⟩⟩
        obtain ⟨d1, d2⟩ := (c2 t ht).2.2.2.2 e
        have old : ∀ l, nameOf w.plan (σ₁.mem l) = n → σ₁.mem l = σ.mem l := fun l c => n1.mem l fun d => by
          obtain rfl : l = j := by simpa using d
          exact mv e l M hQ (e2 ▸ c)
        refine ⟨d1, fun l h1 h2 => ?_⟩
        have e3 := old l h2
        obtain ⟨f1, f2⟩ := d2 l (by rwa [Honest, s1] at h1) (e3 ▸ h2)
        exact ⟨e3 ▸ f1, fun l' h3 h4 => by
          rw [e3, old l' h4]; exact f2 l' (by rwa [Honest, s1] at h3) (old l' h4 ▸ h4)⟩) mv a2
      exact ⟨b1.trans a1, b2, fun n' s' c => (b3 n' s' c).trans (a3 n' s' c), fun c => (b4 c).trans (a4 c)⟩
    · dsimp only [host]
      rw [e1, hσ]
      refine run _ c r ?_
      convert h using 2
      funext i
      by_cases a : i ∈ L
      · simp [a]
      · by_cases b : i = j <;> simp [a, b]

theorem filtered_give {s : Step} {P : w.Board} {j : F}
    (h : ∀ i y, P i = some y → y.2.1.step = s ∧ Sig σ i y.1 y.2.1) (σ' : w.State) (a : σ.log ⊆ σ'.log)
    (b : σ'.exposed = σ.exposed) : filtered σ' (give s P j) = give s P j := by
  refine Prod.ext (funext fun s' => funext fun i => ?_) rfl
  simp only [filtered, give]
  split_ifs with e
  · subst e
    cases hP : P i with
    | none => rfl
    | some y => exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true (p := Counts σ' y.1 s' i y.2.1)
        ⟨(h i y hP).1, (h i y hP).2.imp (b ▸ ·) (a ·)⟩⟩
  · rfl
end Seed.Phase.Game
