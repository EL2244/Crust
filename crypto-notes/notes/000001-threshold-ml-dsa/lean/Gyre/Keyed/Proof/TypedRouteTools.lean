import Gyre.Keyed.Proof.TypedTop
/-! # Tools for routes: couplings of short programs, counts of names and entries, and the order of small steps -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped BigOperators ENNReal

section General
variable {Q Q' σ τ α β α' β' γ : Type} {R : Q → Type} {R' : Q' → Type}
  {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)}

/-- Two images of one draw that are related outside a set of mass at most ε. -/
theorem coupled_maps {Rel : α → β → Prop} (μ : PMF γ) (B : γ → Prop) {ε : ℝ≥0∞} (hB : mean μ (fun a => ind (B a)) ≤ ε)
    (f : γ → α) (g : γ → β) (hR : ∀ a, ¬ B a → Rel (f a) (g a)) : Coupled Rel 1 ε (μ.map f) (μ.map g) := fun F F' h1 hF => by
  rw [mean_map, mean_map, one_mul]
  calc mean μ (fun a => F (f a)) ≤ mean μ (fun a => F' (g a) + ind (B a)) := mean_mono μ fun a _ => by
        by_cases hb : B a
        · rw [ind_pos hb]; exact (h1 _).trans le_add_self
        · exact (hF _ _ (hR a hb)).trans le_self_add
    _ ≤ _ := by rw [mean_add]; gcongr

theorem mean_never (μ : PMF γ) : mean μ (fun _ => ind False) ≤ 0 := by rw [mean_const, ind_neg id]

theorem coupled_seq {Rel : α × σ → α' × τ → Prop} {Rel₂ : β × σ → β' × τ → Prop} {ε ε₂ : ℝ≥0∞} {P : Prog Q R α}
    {P' : Prog Q' R' α'} {f : α → Prog Q R β} {f' : α' → Prog Q' R' β'} {s : σ} {t : τ}
    (c : Coupled Rel 1 ε (lawWith h P s) (lawWith h' P' t))
    (c₂ : ∀ r r', Rel r r' → Coupled Rel₂ 1 ε₂ (lawWith h (f r.1) r.2) (lawWith h' (f' r'.1) r'.2)) :
    Coupled Rel₂ 1 (ε + ε₂) (lawWith h (P >>= f) s) (lawWith h' (P' >>= f') t) := by
  rw [lawWith_seq, lawWith_seq]
  simpa using c.bind c₂

theorem spent_zero (P : Prog Q R α) : P.Spent (fun _ => 0) 0 := by
  induction P with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
end General

variable {p : Setup} {π : Primitives}

theorem digest_isSome (x : In p π) (v : x.Out) : (x.digest v).isSome = x.loud := by cases x <;> rfl
theorem card_somes {ι : Type} [Fintype ι] (d : ι → Option Digest) : #(somes d) ≤ Fintype.card ι := by
  have := card_biUnion_le_card_mul univ (fun i => (d i).toFinset) 1 fun i _ => by cases d i <;> simp
  simpa [somes] using this
theorem card_option (d : Option Digest) : #d.toFinset ≤ 1 := by cases d <;> simp
theorem card_gamma (sid) (i : Party p) (d) : #(In.hash (π := π) (.gamma sid i d)).names ≤ p.N + 1 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((List.toFinset_card_le _).trans (List.length_take_le _ _)))
/-- The names that an input reads. -/
theorem card_names (x : In p π) : #x.names ≤ p.N ^ 2 + 3 := by
  have hN : p.N ≤ p.N ^ 2 := Nat.le_self_pow two_ne_zero _
  have two : ∀ a b : Digest, #({a, b} : Finset Digest) ≤ p.N ^ 2 + 3 := fun _ _ => card_le_two.trans (by omega)
  have three : ∀ a b c : Digest, #({a, b, c} : Finset Digest) ≤ p.N ^ 2 + 3 := fun _ _ _ => card_le_three.trans (by omega)
  cases x with
  | tag => exact two ..
  | pad => exact two ..
  | hash y =>
    cases y with
    | task job c k =>
      cases job
      · simp [In.names]
      · exact (card_insert_le _ _).trans (by have := card_option k; omega)
    | list task M o =>
      have := card_somes fun i => (M i).map (·.1)
      exact (card_insert_le _ _).trans (by rw [Fintype.card_fin] at this; omega)
    | gamma sid i d => exact (card_gamma ..).trans (by omega)
    | first sid D h m =>
      have := card_somes fun y : Party p × Party p => (h y.1).bind (·.digests[y.2.val]?)
      have := card_option m
      refine (card_insert_le _ _).trans ((Nat.succ_le_succ (card_union_le _ _)).trans ?_)
      simp only [Fintype.card_prod, Fintype.card_fin, ← sq] at *; omega
    | name => exact three ..
    | statement => exact three ..
    | _ => simp [In.names]
  | _ => simp [In.names]

/-- A new digest falls into a given set with probability at most its size over the number of digests. -/
theorem digest_falls (x : In p π) (S : Finset Digest) :
    mean x.law (fun v => ind (∃ d ∈ x.digest v, d ∈ S)) ≤ #S / 2 ^ 512 := by
  have key : mean (unif Digest) (fun v => ind (v ∈ S)) ≤ #S / 2 ^ 512 := by
    have := mean_ind_mem_le (unif Digest) (ε := (2 ^ 512)⁻¹) (fun a => by
      rw [PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul,
        Nat.cast_pow, Nat.cast_ofNat]) S #S (Set.encard_coe_eq_coe_finsetCard S).le
    simpa [div_eq_mul_inv] using this
  cases x with
  | hash y => simpa [In.digest, In.law] using key
  | nonce n i job ek => simpa [In.digest, In.law] using key
  | _ => simp [In.digest, ind, mean_const]

/-- A routed input has the distribution of its route. -/
theorem law_route {c : Core p π} {x : In p π} {y} (e : c.route x = some y) : (Keyed.In.law y.1).map (cast y.2) = x.law := by
  cases x <;> simp only [Core.route, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq] at e
  case tag => obtain ⟨_, _, _, _, rfl⟩ := e; exact PMF.map_id _
  case pad =>
    obtain ⟨_, _, m, _, e⟩ := e
    cases m <;> simp only [reduceCtorEq] at e
    split_ifs at e; cases e; exact PMF.map_id _
  case coin =>
    obtain ⟨m, _, e⟩ := e
    cases m <;> simp only [reduceCtorEq] at e <;> cases e <;> exact PMF.map_id _
  all_goals obtain ⟨_, _, rfl⟩ := e; exact PMF.map_id _

/-! ## The order of small steps -/
abbrev Small (p : Setup) (π : Primitives) := Prog (In p π × (Party p → Ext Fq)) (fun y => y.1.Out)
/-- The inputs of the challenges of a first view are among `D`. -/
def Due (D : Set (In p π)) : In p π → Prop
  | .hash (.first sid _ h _) => ∀ i, ∀ a ∈ h i, .hash (.gamma sid i a.digests) ∈ D | _ => True
/-- Each step is due, and the steps stay within a budget of steps and one of names. `D` collects the inputs so far. -/
def Orderly {α : Type} : Small p π α → Set (In p π) → ℕ → ℕ → (Set (In p π) → ℕ → ℕ → Prop) → Prop
  | .ret _, D, n, w, P => P D n w
  | .draw .., _, _, _, _ => False
  | .ask y k, D, n, w, P => 1 ≤ n ∧ #y.1.names + 1 ≤ w ∧ Due D y.1 ∧ ∀ v, Orderly (k v) (insert y.1 D) (n - 1) (w - (#y.1.names + 1)) P
theorem Orderly.bind {α β : Type} {c : Small p π α} {f : α → Small p π β} {D n w P₀ P} (h : Orderly c D n w P₀)
    (hf : ∀ a D n w, P₀ D n w → Orderly (f a) D n w P) : Orderly (c >>= f) D n w P := by
  induction c generalizing D n w with
  | ret a => exact hf a D n w h
  | draw => exact h.elim
  | ask y k ih => exact ⟨h.1, h.2.1, h.2.2.1, fun v => ih v (h.2.2.2 v)⟩
theorem orderly_each (sid : Digest) (h : Party p → Option (Head p)) {m : ℕ} (e : Fin m → Party p) (D : Set (In p π)) (n w n' w' : ℕ)
    (hn : n' + 2 * m ≤ n) (hw : w' + (p.N + 4) * m ≤ w) :
    Orderly (each m fun j => (h (e j)).elim (pure 0) fun k => do
      let d : Digest ← call (R := fun y : In p π × (Party p → Ext Fq) => y.1.Out) (.hash (.gamma sid (e j) k.digests), 0)
      call (R := fun y : In p π × (Party p → Ext Fq) => y.1.Out) (.coin d, 0)) D n w
      fun D' a b => D ⊆ D' ∧ n' ≤ a ∧ w' ≤ b ∧ ∀ j, ∀ k ∈ h (e j), .hash (.gamma sid (e j) k.digests) ∈ D' := by
  induction m generalizing D n w with
  | zero => exact ⟨subset_rfl, by omega, by omega, fun j => j.elim0⟩
  | succ m ih =>
    rw [each_succ]
    rw [Nat.mul_succ] at hw
    refine Orderly.bind (P₀ := fun D' a b => D ⊆ D' ∧ n' + 2 * m ≤ a ∧ w' + (p.N + 4) * m ≤ b ∧
      ∀ k ∈ h (e 0), .hash (.gamma sid (e 0) k.digests) ∈ D') ?_ fun _ D₁ a b ⟨s₁, a₁, b₁, c₁⟩ =>
      (ih (fun j => e j.succ) D₁ a b a₁ b₁).bind fun _ D₂ _ _ ⟨s₂, a₂, b₂, c₂⟩ =>
        ⟨s₁.trans s₂, a₂, b₂, Fin.cases (fun k hk => s₂ (c₁ k hk)) c₂⟩
    rcases h (e 0) with _ | k
    · exact ⟨subset_rfl, by omega, by omega, nofun⟩
    · have := card_gamma (π := π) sid (e 0) k.digests
      refine ⟨by omega, by dsimp only; omega, trivial, fun d => ?_⟩
      have one : #(In.coin (p := p) (π := π) d).names = 1 := card_singleton _
      refine ⟨by omega, by dsimp only; omega, trivial, fun _ => ⟨(Set.subset_insert _ _).trans (Set.subset_insert _ _), by omega,
        by dsimp only; omega, fun _ hk => ?_⟩⟩
      cases hk; exact .inr (.inl rfl)
/-- The names that one call may add. -/
def load (p : Setup) : ℕ := 2 * p.N ^ 2 + 4 * p.N + 4
theorem orderly_expand (x : In p π) (n w : ℕ) :
    Orderly (expand x) ∅ (n + (2 * p.N + 1)) (w + load p) fun _ a b => n ≤ a ∧ w ≤ b := by
  have := card_names x
  unfold expand load
  split
  · rename_i sid D h m
    refine (orderly_each sid h id ∅ _ _ (n + 1) (w + (p.N ^ 2 + 4)) (by omega) (le_of_eq (by ring))).bind
      fun γ D' a b ⟨_, a₁, b₁, c₁⟩ => ⟨by omega, by dsimp only; omega, c₁, fun _ => ⟨by omega, by dsimp only; omega⟩⟩
  · rename_i hx
    refine ⟨by omega, by dsimp only; omega, ?_, fun _ => ⟨by omega, by dsimp only; omega⟩⟩
    unfold Due; split
    · exact absurd (by assumption) (hx _ _ _ _)
    · trivial

variable [Inhabited π.kem.CT] {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem wf_empty : Wf mat Γ H E (Rec.empty (p := p) (π := π)).1 Rec.empty.2 :=
  ⟨by simp [Rec.empty], nofun, nofun, mem_singleton_self _, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, Nat.zero_le _⟩
theorem before_size (c : Core p π) (x : In p π) : (c.before x).entries.length ≤ c.entries.length + 1 ∧ (c.before x).seen = c.seen := by
  unfold Core.before; split
  · unfold Core.sight; split_ifs <;> simp
  · simp
end Gyre.Keyed.Typed
