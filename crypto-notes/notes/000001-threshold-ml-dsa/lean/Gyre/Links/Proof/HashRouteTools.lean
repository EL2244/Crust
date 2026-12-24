import Gyre.Links.Proof.HashCoreKeeps
import Gyre.Links.Proof.HashDrawn
/-! # Tools for routes: couplings of short programs, the shape of a noted call, and counts of names and entries -/
noncomputable section
namespace Gyre.Links.Hashed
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

theorem coupled_each {I : σ → τ → Prop} : ∀ (n : ℕ) (f : Fin n → Prog Q R α) (f' : Fin n → Prog Q' R' α),
    (∀ i s t, I s t → Coupled (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) 1 0 (lawWith h (f i) s) (lawWith h' (f' i) t)) →
    ∀ s t, I s t → Coupled (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) 1 0 (lawWith h (each n f) s) (lawWith h' (each n f') t)
  | 0, _, _, _, _, _, hI => Coupled.pure ⟨rfl, hI⟩
  | n + 1, f, f', hf, s, t, hI => by
    rw [each_succ, each_succ, ← add_zero (0 : ℝ≥0∞)]
    refine coupled_seq (hf 0 s t hI) fun a a' ha => ?_
    rw [← add_zero (0 : ℝ≥0∞)]
    refine coupled_seq (coupled_each n _ _ (fun i => hf i.succ) _ _ ha.2) fun v v' hv => ?_
    exact Coupled.pure ⟨by rw [ha.1, hv.1], hv.2⟩

theorem each_still {s : σ} : ∀ (n : ℕ) (f : Fin n → Prog Q R α), (∀ i, ∃ v, lawWith h (f i) s = .pure (v, s)) →
    ∃ v, lawWith h (each n f) s = .pure (v, s)
  | 0, _, _ => ⟨_, rfl⟩
  | n + 1, f, hf => by
    obtain ⟨a, ha⟩ := hf 0
    obtain ⟨v, hv⟩ := each_still n (fun i => f i.succ) fun i => hf i.succ
    exact ⟨Fin.cons a v, by rw [each_succ, lawWith_seq, ha, PMF.pure_bind, lawWith_seq, hv, PMF.pure_bind]; rfl⟩

theorem spent_zero (P : Prog Q R α) : P.Spent (fun _ => 0) 0 := by
  induction P with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
end General

variable {p : Setup} {π : Primitives}

/-- The inputs whose value is a digest with a meaning. -/
def In.hashed : In p π → Bool | .hash _ | .nonce .. => true | _ => false
theorem digest_isSome (x : In p π) (v : x.Out) : (x.digest v).isSome = x.hashed := by cases x <;> rfl

theorem card_somes {ι : Type} [Fintype ι] (d : ι → Option Digest) : #(somes d) ≤ Fintype.card ι := by
  have := card_biUnion_le_card_mul univ (fun i => (d i).toFinset) 1 fun i _ => by cases d i <;> simp
  simpa [somes] using this

/-- The names that an input reads, and its own digest. -/
theorem card_names (x : In p π) : #x.names + x.hashed.toNat ≤ p.N ^ 2 + 3 := by
  have hN : p.N ≤ p.N ^ 2 := Nat.le_self_pow two_ne_zero _
  have two : ∀ a b : Digest, #({a, b} : Finset Digest) ≤ 2 := fun _ _ => card_le_two
  cases x with
  | tag k sid i l y =>
    have : #y.names ≤ 2 := by cases y <;> simp [Claim.names, two]
    have := card_insert_le sid y.names
    simp only [In.names, In.hashed, Bool.toNat_false]; omega
  | pad k sid V G v i l => have := two sid V; simp only [In.names, In.hashed, Bool.toNat_false]; omega
  | deal sid i d =>
    have := card_somes d
    have := card_insert_le sid (somes d)
    simp only [In.names, In.hashed, Bool.toNat_false, Fintype.card_fin] at *; omega
  | hash y =>
    cases y with
    | list job M o =>
      have : #job.names ≤ 1 := by cases job <;> simp [Job.names]
      have := card_somes fun i => (M i).map (·.1)
      have := card_union_le job.names (somes fun i => (M i).map (·.1))
      simp only [In.names, In.hashed, Bool.toNat_true, Fintype.card_fin] at *; omega
    | first sid D hh =>
      have := card_somes fun y : Party p × Party p => (hh y.1).bind (·.digests y.2)
      have := card_insert_le sid (somes fun y : Party p × Party p => (hh y.1).bind (·.digests y.2))
      simp only [In.names, In.hashed, Bool.toNat_true, Fintype.card_prod, Fintype.card_fin, ← sq] at *; omega
    | name sid V rho t => have := two sid V; simp only [In.names, In.hashed, Bool.toNat_true]; omega
    | _ => simp [In.names, In.hashed]
  | _ => simp [In.names, In.hashed]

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
theorem law_route {c : Core p π} {x : In p π} {y} (e : c.route x = some y) : (Links.In.law y.1).map (cast y.2) = x.law := by
  cases x <;> simp only [Core.route, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq] at e
  case tag => obtain ⟨_, _, _, _, rfl⟩ := e; exact PMF.map_id _
  case pad => obtain ⟨_, _, _, _, rfl⟩ := e; exact PMF.map_id _
  case deal => obtain ⟨_, _, _, _, rfl⟩ := e; exact PMF.map_id _
  all_goals obtain ⟨_, _, rfl⟩ := e; exact PMF.map_id _

variable [Inhabited π.kem.CT]
theorem wf_empty : Wf (Rec.empty (p := p) (π := π)).1 Rec.empty.2 :=
  ⟨by simp [Rec.empty], nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, Nat.two_pow_pos _⟩
theorem sight_length (c : Core p π) (sid i d) : (c.sight sid i d).entries.length ≤ c.entries.length + 1 := by
  unfold Core.sight; split_ifs <;> simp

/-- A call adds at most one entry for each party. -/
theorem before_length (c : Core p π) (x : In p π) : (c.before x).entries.length ≤ c.entries.length + p.N := by
  rcases x with _ | _ | _ | _ | _ | _ | ⟨sid, i, d⟩ | _ | (_ | _ | ⟨sid, D, hh⟩ | _ | _ | _) | _
  case deal => exact (sight_length c sid i d).trans (by have := i.pos; omega)
  case first =>
    have key : ∀ (L : List (Party p)) (c : Core p π),
        (L.foldl (fun c i => (hh i).elim c fun k => c.sight sid i k.digests) c).entries.length ≤ c.entries.length + L.length := by
      intro L
      induction L with
      | nil => exact fun _ => le_rfl
      | cons j L ih =>
        intro c
        refine (ih _).trans ?_
        have : ((hh j).elim c fun k => c.sight sid j k.digests).entries.length ≤ c.entries.length + 1 := by
          cases hh j
          · exact Nat.le_succ _
          · exact sight_length ..
        simp only [List.length_cons]; omega
    exact (key (List.finRange p.N) c).trans (by simp)
  all_goals exact Nat.le_add_right _ _

section Note
variable {Q : Type} {R : Q → Type} (back : Core p π → (x : In p π) → Prog Q R x.Out)
/-- The challenges that a first transcript needs. -/
def challenges (c : Core p π) : In p π → Prog Q R (Party p → Ext Fq)
  | .hash (.first sid _ h) => each p.N fun i => (h i).elim (pure 0) fun k => back c (.deal sid i k.digests)
  | _ => pure 0
theorem note_eq (x : In p π) (c : Core p π) : note back x c =
    challenges back (c.before x) x >>= fun γ => back (c.before x) x >>= fun v => pure (v, c.after x γ v) := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) | _ <;> rfl
end Note
end Gyre.Links.Hashed
