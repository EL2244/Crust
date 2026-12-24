import Gyre.Async.Quantum.Proof.Attackers.LazyAbove
import Gyre.Async.Quantum.Proof.Attackers.LazyAnswer
import Gyre.Async.Quantum.Proof.Attackers.Tools
open Gyre.Async.Game Gyre.Async.Quantum.Ideal Common Common.Coin Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical Gyre.Async.Digests Gyre.Async.Rule Gyre.Async.Quantum.Ideal
theorem spends_and {Q α : Type} {R : Q → Type} {o : Q → Bool} {q : Common.Prog Q R α} {n} {T T' : α → ℕ → Prop}
    (h : Law.Spends o q n T) (h' : Law.Spends o q n T') : Law.Spends o q n fun a m => T a m ∧ T' a m := by
  induction q generalizing n with
  | ret a => exact ⟨h, h'⟩
  | draw c k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem flat_table {ι Y β : Type} {X : ι → Type} [Zero β] (s : Finset Y) {g : ((i : ι) → X i) → s → β} (h : Flat g) :
    Flat fun t => table s (g t) := fun y => by
  show Rd 1 fun t => if h : y ∈ s then g t ⟨y, h⟩ else 0
  split
  exacts [h _, .const _]
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {p : Game.Setup L} {H : Bytes → Common.Out} {S : Game.Inputs L}
  {u : Public}
theorem flat_field {ι Y : Type} {X : ι → Type} (sid : Y → Sid ℕ (V L)) {g : ((i : ι) → X i) → Y → V L} (h : Flat g) :
    Flat fun t => inField sid (g t) := fun y => (h y).comp fun v => inField sid (fun _ => v) y
theorem flats (S : Game.Inputs L) : Flats (X := Cell.Value (S := S)) (fun g => inField sidOf (table S.1.1 fun z => g (.inl z)))
    (fun g => inField sidOf (table S.1.1 fun z => g (.inr (.inl z))))
    (fun g => inField (·.s) (table S.1.2.1 fun z => g (.inr (.inr (.inl z)))))
    (fun g => bytes S.1.2.2 fun z => g (.inr (.inr (.inr (.inl z))))) fun g => table S.2 fun z => g (.inr (.inr (.inr (.inr z)))) :=
  ⟨flat_field _ (flat_table _ fun _ => .read _), flat_field _ (flat_table _ fun _ => .read _),
    flat_field _ (flat_table _ fun _ => .read _),
    fun y => (flat_table (X := Cell.Value (S := S)) S.1.2.2 (g := fun g z => g (.inr (.inr (.inr (.inl z))))) (fun _ => .read _) y).comp Fin.val,
    flat_table _ fun _ => .read _⟩
theorem named_short {xs} {a b : Act ℕ (V L)} {ℓ} (ha : short ℓ a) (h : named p xs a = some b) : short ℓ b := by
  unfold named at h
  split at h
  · obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · split at h <;> cases h
      rfl
    · cases h
  all_goals cases h
  exacts [rfl, rfl, rfl, ha]
theorem act_of {x : Call₂ (V L)} (hx : ¬ oracle x) : ∃ a, x = .old (.act a) := by
  rcases x with (x | _ | x | x) | x | _ <;> first | exact ⟨_, rfl⟩ | exact absurd rfl hx
theorem host_rd (P : Parts L) (hp : p.Ok) {ℓ x} (s : List (Proc ℕ (V L)) × Rec L) (hx : ¬ oracle x)
    (hg : (oldAct L x).all (short ℓ)) (hs : ∀ x ∈ s.2.σ.procs, Held (Ranged p) x) :
    Rd (2 ^ 53 + 4 * ℓ) fun g => host p H S u g x s := by
  obtain ⟨xs, m⟩ := s
  obtain ⟨a, rfl⟩ := act_of hx
  show Rd _ fun g => _ <$> Coin.Prog.serve _ ((named p xs a).elim _ _) _
  cases hb : named p xs a with
  | none => exact .of_all fun _ _ => rfl
  | some b =>
    refine (answer_rd P hp (flats S) (u := u) (H := H) m b ℓ hs (named_short hg hb)).factor fun t t' e => ?_
    show _ <$> Coin.Prog.bind (answerOn p H S u t (.old (.act b)) m) _ = _ <$> Coin.Prog.bind (answerOn p H S u t' (.old (.act b)) m) _
    rw [show answerOn p H S u t (.old (.act b)) m = answerOn p H S u t' (.old (.act b)) m from e]
    rfl
theorem host_keeps {I : State ℕ (V L) → Prop}
    (hI : ∀ σ σ' m a τ τ' υ ς π, I σ → p.move τ ς (p.play u H τ τ' υ π m) a σ = some σ' → I σ') (g x)
    (s : List (Proc ℕ (V L)) × Rec L) (hx : ¬ oracle x) (hs : I s.2.σ) :
    Cost (host p H S u g x s) (1792 + p.NC) fun r => I r.2.2.σ := by
  obtain ⟨xs, m⟩ := s
  obtain ⟨a, rfl⟩ := act_of hx
  refine Cost.map ?_
  show Cost (Coin.Prog.serve _ ((named p xs a).elim _ _) _) _ _
  cases named p xs a with
  | none => exact hs
  | some b =>
    refine Cost.bind (m := 0) (P := fun r => I r.2.σ) ?_ fun _ h => Cost.pure h
    refine (cost_ahead p u H _ _ _ _ _ m b).bind (m := 0) fun m' e => Cost.pure ?_
    have key (o : Option (State ℕ (V L))) (h : ∀ σ', o = some σ' → I σ') : I (o.getD m'.σ) := by
      cases o with
      | none => exact e ▸ hs
      | some σ' => exact h σ' rfl
    exact key _ fun _ h => hI _ _ _ _ _ _ _ _ _ (e ▸ hs) h
theorem above_lazy (a ℓ : ℕ) {σ : Type} {s₀ : σ} {h : ((z : Ideal.Cell S) → z.Value) → (x : Call₂ (V L)) → σ → Game.Sim (x.Reply × σ)}
    {fin : Forgery → σ → Forgery} {view : σ → List (Proc ℕ (V L)) × Rec L} {F : Adv L → Game.Sim Forgery}
    {I : State ℕ (V L) → Prop}
    (h1 : ∀ g x s, oracle x → ofCoins (h g x s) = (·, s) <$> fixSide g ((kept p S a).ans (dealings (view s).1) x))
    (h2 : ∀ g x s j, ¬ oracle x → Ideal.Inv (view s) j → Cost (h g x s) (1792 + p.NC) fun r => Ideal.Inv (view r.2) (j + 1))
    (h2' : ∀ g x s, ¬ oracle x → I (view s).2.σ → Cost (h g x s) (1792 + p.NC) fun r => I (view r.2).2.σ)
    (h3 : Ideal.Inv (view s₀) 0 ∧ I (view s₀).2.σ)
    (hr : ∀ x s, ¬ oracle x → (oldAct L x).all (short ℓ) → I (view s).2.σ → Rd (2 ^ 53 + 4 * ℓ) fun g => h g x s)
    (h4 : ∀ c, Same (ofCoins (F c)) (.draw (draws S) fun g => ofCoins ((fun r => fin r.1 r.2) <$> (c u).serve (h g) s₀))) :
    Above (kept p S a) oracle (· matches .hash _) 1 ((1792 + p.NC) * a) ((2 ^ 53 + 4 * ℓ) * a)
      (Brief L oracle (oldAct L) a ℓ) (fun 𝒜 u => ofCoins (𝒜 u)) fun 𝒜 => ofCoins (F 𝒜) := by
  have : Fintype (kept p S a).Z := inferInstanceAs (Fintype (Ideal.Cell S))
  refine above_lazily (K := kept p S a) (i := u) (s₀ := s₀) (H := fun g x s => ofCoins (h g x s)) (fin := fin)
    (data := fun s => dealings (view s).1) (Inv := fun s j => Ideal.Inv (view s) j ∧ I (view s).2.σ)
    (good := fun x => (oldAct L x).all (short ℓ)) (draws S).support_nonempty.some (Ideal.whole p S a) (fun g x s => h1 g x s)
    (plain_ans p S a) (fun g x s j hx v => spends_and (h2 g x s j hx v.1) (h2' g x s hx v.2)) h3
    (fun s j h k => ⟨(length_dealings _).trans_le (h.1.1.1.trans k), small_dealings h.1.2.1⟩)
    (fun x s _ hx gx v => (hr x s hx gx v.2).comp ofCoins)
    (fun c h => ⟨calls_ofCoins (h u).1, calls_marks (calls_ofCoins (h u).2) fun x v => (Bool.and_eq_true_iff.1 v).2⟩)
    fun c => (h4 c).trans (.of_eq ?_)
  simp only [ofCoins_serve, ofCoins_map]
  rfl
theorem aboveIdeal (P : Parts L) (K : Kept L) : AboveIdeal L := by
  intro p H S u a ℓ hp sim hs
  obtain ⟨I, i0, held, step⟩ := K p hp
  have hI σ σ' m a τ τ' υ ς π (h : I σ) e : I σ' := (step u H σ σ' m a τ τ' ς π h (.inl ⟨υ, e⟩)).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · refine above_lazy (u := u) a ℓ (s₀ := ([], Ideal.start)) (h := host p H S u) (fin := fun f _ => f) (view := id) (I := I)
      (host_call p H S u a) (host_act p H S u) (host_keeps hI) ⟨inv_start, i0⟩
      (fun x s hx g v => host_rd P hp s hx g (held _ v)) fun c => ?_
    refine (same_draws S fun g => Prod.fst <$> (wrap p c u).serve (answerOn p H S u g) Ideal.start).trans (.of_eq ?_)
    simp only [host, serve_serve, wrap, Functor.map_map, coins_serve_map]
  · refine above_lazy (u := u) a ℓ (s₀ := (([], Ideal.start), [])) (h := fun g => nest (host p H S u g) Strong.noted)
      (fin := fun f s => Strong.mark p u H s.1.2 s.2 f) (view := Prod.fst) (I := I) (noted_call p H S u a)
      (noted_act p H S u) (fun g x s hx v => Cost.map (cost_noted (host_keeps hI g x s.1 hx v) s.2)) ⟨inv_start, i0⟩
      (fun x s hx g v => (host_rd P hp (H := H) (S := S) (u := u) s.1 hx g (held _ v)).factor fun t t' e => by simp only [nest, e])
      fun c => (marker_draws p H S u _).trans (.of_eq ?_)
    simp only [host, serve_serve, wrap, Functor.map_map, coins_serve_map]
end Gyre.Async.Quantum.Lazy
