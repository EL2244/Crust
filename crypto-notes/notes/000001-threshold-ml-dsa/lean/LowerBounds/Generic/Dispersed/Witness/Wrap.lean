import LowerBounds.Generic.Dispersed.Proof.Core
import LowerBounds.Generic.Dispersed.Witness.Rows
/-! # Controls on the wrap: the terms for the stream and for collisions are needed -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.Witness
open Classical Finset Function Common LowerBounds.Exact Wrap
open scoped ENNReal

/-- A scheme with no key. Its signature is a function of the coins, and its verifier accepts all. -/
abbrev toy (Sig : Type) (sgn : Key Byte → Sig) : Signer where
  Γ := ⟨Unit, Unit, Sig, pure ((), ()), fun _ _ => (fun c => some (sgn c)) <$> sample (unif (Key Byte)), fun _ _ _ => pure True⟩
  Coins := Key Byte
  rep _ msg := msg
  signMu _ c _ := some (sgn c)
variable {Sig : Type} (sgn : Key Byte → Sig)
theorem toy_hedged : (toy Sig sgn).Hedged := fun _ _ _ => by rw [law_map, law_sample]
/-- A run lists no input of the hash. -/
abbrev bare : Stock (toy Sig sgn) := ⟨fun _ _ _ => True, id, fun _ _ _ => []⟩
/-- One approver, threshold 1, and a null stream. -/
abbrev lone (enc : Option Sig → Fin 3309 → Byte) : Wrap (toy Sig sgn) Byte :=
  ⟨1, 1, false, naming, Equiv.refl _, enc, fun _ => True, fun k _ => k, fun k _ => k, fun _ _ => 0⟩
variable (enc : Option Sig → Fin 3309 → Byte) (dec : (Fin 3309 → Byte) → Sig)
/-- The opener asks for one output, asks for no token, and hands in what it reads from the output. -/
def peek : (lone sgn enc).Opener := ⟨∅, fun _ => .ask (.inl ([], ∅)) fun o => .ret ([], dec (o.elim 0 Prod.fst))⟩

theorem lone_sized : (lone sgn enc).Sized := ⟨le_rfl, by show 1 ≤ 255; omega, naming_zero⟩
theorem tests : (lone sgn enc).formed [] ∧ (lone sgn enc).Names ∅ := ⟨trivial, by simp [Names]⟩
theorem peek_values : (lone sgn enc).Values (peek sgn enc dec) 1 := fun v r => by
  show #(∅ ∪ _) ≤ 1
  rw [valueOf, if_pos (tests sgn enc)]; simp
theorem unsigned (msg) : ¬ (lone sgn enc).Signed ∅ [] msg := fun ⟨A, hA, h⟩ => by
  obtain ⟨i, hi⟩ := card_pos.1 hA
  simpa using h i hi

theorem run_peek {τ : Type} (ks sg) (bl : Blocks Byte τ) (hide) (t : τ) (v) (ψ : (Bytes × Sig) × (lone sgn enc).St τ → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ d : (Key Byte × (Fin (lone sgn enc).extra → Key Byte)) × (lone sgn enc).Cells, ∀ a ∈ (sg [] t).support, ∀ b ∈ (lawWith bl ((lone sgn enc).blocksOf
      (hide = some (num (lone sgn enc).start [])) d.1.1 []) a.2).support,
      ψ (([], dec (enc a.1 + Wrap.pad b.1)), (lone sgn enc).start.record [] [] a.1 (enc a.1 + Wrap.pad b.1), d.2, b.2) = c) :
    mean (lawWith ((lone sgn enc).top ∅ ks sg bl (fresh _ _) hide ()) ((peek sgn enc dec).run v)
      ((lone sgn enc).start, fun _ => none, t)) ψ = c := by
  show mean (PMF.bind _ _) ψ = c
  rw [mean_bind, mean_top_out _ _ _ _ _ _ _ _ (tests sgn enc)]
  refine (congrArg _ (funext fun d => ?_)).trans (mean_const _ c)
  refine (mean_congr _ fun a ha => (mean_congr _ fun b hb => ?_).trans (mean_const _ c)).trans (mean_const _ c)
  exact (mean_pure _ _).trans (h d a ha b hb)
theorem avg_peek {τ : Type} (hide) (bl : Blocks Byte τ) (t : τ) (φ : (lone sgn enc).Test) (c : ℝ≥0∞)
    (h : ∀ k u x, φ k (([], dec x), (lone sgn enc).start.record [] [] (some (sgn u)) x) = c) :
    (lone sgn enc).avg (peek sgn enc dec) hide bl t φ = c := by
  refine (congrArg _ (funext fun k => (congrArg _ (funext fun eta => (congrArg _ (funext fun ks => ?_)).trans
    (mean_const _ c))).trans (mean_const _ c))).trans (mean_const _ c)
  refine run_peek sgn enc dec ks _ bl hide t _ _ c fun d a ha b _ => ?_
  obtain ⟨a', ha', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha'
  exact h k u _

theorem game_one : Env.closed.Pr ((lone sgn enc).game (peek sgn enc dec)) = 1 := by
  have : Leaves (fun r : Prop => r) ((lone sgn enc).game (peek sgn enc dec)) := fun key eta =>
    ⟨⟨trivial, trivial⟩, fun h => unsigned sgn enc _ h.1⟩
  rw [pr_closed, mean_congr _ fun r hr => ind_pos (lawWith_leaves this () r hr), mean_const, ENNReal.toReal_one]
theorem hops_zero : (lone sgn enc).hops (peek sgn enc dec) = 0 := by
  have h := (lone sgn enc).hops_eq (peek sgn enc dec) (toy_hedged sgn)
  have l : Env.closed.Pr ((lone sgn enc).last (peek sgn enc dec)) = 1 := by
    rw [pr_closed, ← ENNReal.toReal_one]
    refine congrArg _ (((lone sgn enc).closed_mean _ (toy_hedged sgn) (fun k r => (r.2.kept r.1.1).elim ((toy Sig sgn).Γ.sign k.2 r.1.1)
      (fun e => pure e.sig) >>= fun sg => (lone sgn enc).wins k.1 ∅ r.2.given r.1 sg) ind).trans (avg_peek _ _ _ _ _ _ _ _ fun k u x => ?_))
    rw [law_bind, mean_bind]
    refine (congrArg _ (funext fun a => ?_)).trans (mean_const _ 1)
    exact (congrArg (mean · ind) (law_pure _)).trans ((mean_pure _ _).trans (ind_pos ⟨⟨trivial, trivial⟩, fun h => unsigned sgn enc _ h.1⟩))
  rw [game_one, l] at h; linarith
theorem clash_zero : collision .closed (fun x => pure ((bare sgn).hash x)) ((lone sgn enc).toClash (bare sgn) (peek sgn enc dec)) = 0 := by
  refine le_antisymm ?_ (Env.pr_nonneg _ _)
  rw [collision, pr_closed]
  refine (ENNReal.toReal_mono ENNReal.zero_ne_top (mean_le _ fun r hr => (ind_neg ?_).le)).trans_eq ENNReal.toReal_zero
  simp only [toClash, prog_bind_assoc, prog_pure_bind, mem_lawWith_seq, mem_lawWith_pure] at hr
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hr
  simp [clash]
theorem suf_zero (h : ∀ u, dec (enc (some (sgn u))) = sgn u) :
    (only (toy Sig sgn) (lone sgn enc).formed).suf .closed ((lone sgn enc).toSigner (peek sgn enc dec)) = 0 := by
  let orc : (x : Empty ⊕ Bytes) → List (Bytes × Option Sig) →
      Game (Two (fun _ : Empty => Unit) (fun _ => Option Sig) x × List (Bytes × Option Sig)) :=
    (only (toy Sig sgn) (lone sgn enc).formed).oracle ()
  show Env.closed.Pr (((lone sgn enc).ideal (fun msg => call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (.inr msg))
    (fun _ => pure 0) none (peek sgn enc dec) () >>= fun r => pure (forge () r)).serve orc [] >>= fun r =>
      pure ((True ∧ True) ∧ (r.1.1, some r.1.2) ∉ r.2)) = 0
  rw [pr_closed, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_seq, ideal_mean, ← ENNReal.toReal_zero]
  refine congrArg _ ((congrArg _ (funext fun eta => (congrArg _ (funext fun ks => ?_)).trans (mean_const _ 0))).trans (mean_const _ 0))
  refine run_peek sgn enc dec ks _ _ none _ _ _ 0 fun d a ha b hb => ?_
  have e : orc (.inr []) [] = (fun s => (s, [([], s)])) <$> (toy Sig sgn).Γ.sign () [] :=
    congrArg (fun p : Game (Option Sig) => (fun s => (s, [(([] : Bytes), s)])) <$> p) (if_pos trivial)
  rw [lawWith_call, under, e, lawWith_map, lawWith_map, lawWith_sample] at ha
  simp only [PMF.map_comp, PMF.mem_support_map_iff] at ha
  obtain ⟨u, -, rfl⟩ := ha
  rw [blocks_off _ _ (by simp), PMF.mem_support_pure_iff] at hb
  subst hb
  have e0 : Wrap.pad (fun _ : Fin 25 => (0 : Fin 136 → Byte)) = 0 := rfl
  simp [forge, Book.record, start, ind, e0, h, lawWith]

/-- The first 32 bytes of an output. -/
def front (x : Fin 3309 → Byte) : Key Byte := fun b => x (b.castLE (by omega))
def filled (s : Option (Key Byte)) (u : Fin 3309) : Byte := if h : u.val < 32 then s.getD 0 ⟨u, h⟩ else 0
theorem front_filled (c : Key Byte) : front (filled (some c)) = c := funext fun b => by simp [front, filled]

/-- **Control.** Under a null stream an opener with no token wins surely, and the terms for forgery, collisions, `K'` and
token keys are all zero. So the term for the stream carries the bound there. -/
theorem stream_needed : ∃ (S : Signer) (Λ : Stock S) (ω : Wrap S Byte) (A : ω.Opener), Λ.Fits ∧ ω.Sized ∧ ω.Values A 1 ∧
    Env.closed.Pr (ω.game A) = 1 ∧ (only S ω.formed).suf .closed (ω.toSigner A) = 0 ∧
    collision .closed (fun x => pure (Λ.hash x)) (ω.toClash Λ A) = 0 ∧ ω.hops A = 0 :=
  ⟨_, bare id, lone id filled, peek id filled front,
    ⟨toy_hedged _, fun _ _ _ => rfl, fun _ _ _ _ _ hc h h' => absurd ((Option.some.inj h).trans (Option.some.inj h').symm) hc⟩,
    lone_sized _ _, peek_values _ _ _, game_one _ _ _, suf_zero _ _ _ front_filled, clash_zero _ _ _, hops_zero _ _ _⟩

/-- **Control.** For a signer that ignores its coins and lists no input of the hash, the other premises of `Opens` hold and
its bound is false. -/
theorem tie_needed : ∃ (S : Signer) (Λ : Stock S) (ω : Wrap S Byte) (A : ω.Opener), S.Hedged ∧
    (∀ pk msg σ, S.Γ.verify pk msg σ = pure (Λ.valid pk (S.rep pk msg) σ)) ∧ ω.Sized ∧ ω.Values A 1 ∧
    ω.core Λ A (1 / 16) 1 + ω.hops A < Env.closed.Pr (ω.game A) := by
  let sgn : Key Byte → Unit := fun _ => ()
  let ω := lone sgn fun _ => 0
  let A := peek sgn (fun _ => 0) fun _ => ()
  refine ⟨_, bare sgn, ω, A, toy_hedged _, fun _ _ _ => rfl, lone_sized _ _, peek_values _ _ _, ?_⟩
  have k := ω.keyed_stream A (bare sgn) (ε := 1 / 16) (toy_hedged _) 1
  have c : ∀ {τ : Type} (bl : Blocks Byte τ) t, ω.avg A (some 0) bl t (ω.accept A (bare sgn) (1 / 16) 0) =
      ω.accept A (bare sgn) (1 / 16) 0 ((), ()) (([], ()), ω.start.record [] [] (some ()) 0) := fun bl t =>
    avg_peek _ _ _ _ bl t _ _ fun k u x => by simp [accept, score, Event, Book.Holds, Book.record, start]
  simp only [range_one, sum_singleton, c, mean_const, sub_self, Nat.cast_one, one_mul] at k
  rw [Wrap.core, k, suf_zero _ _ _ fun _ => rfl, clash_zero, hops_zero, game_one]
  norm_num [factor]

end LowerBounds.Generic.Dispersed.Witness
