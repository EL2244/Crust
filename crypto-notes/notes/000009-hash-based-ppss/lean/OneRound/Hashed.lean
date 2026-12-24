import OneRound.Play
import OneRound.Tickets

/-! Numbers of queries, and a PRF built from the random oracle. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {X X' : Type} {Y : X → Type} {Y' : X' → Type} {α β σ : Type}

theorem Alg.Queries.query (x : X) : (Alg.query (Y := Y) x).Queries 1 := fun _ => trivial

theorem Alg.Queries.bind' {A : Alg Y α} {f : α → Alg Y β} {m n : ℕ} (h : A.Queries m) (hf : ∀ a, (f a).Queries n) :
    (A >>= f).Queries (m + n) := h.bind hf

theorem Alg.Queries.fmap {A : Alg Y α} {n : ℕ} (h : A.Queries n) (f : α → β) : (f <$> A).Queries n := h.map f

theorem Alg.Queries.sub {A : Alg Y α} {f : ∀ x, Alg Y' (Y x)} {n c : ℕ} (h : A.Queries n) (hf : ∀ x, (f x).Queries c) :
    (A.sub f).Queries (n * c) := by
  induction A generalizing n with
  | ret a => trivial
  | ask x next ih =>
    match n, h with
    | n + 1, h => rw [Nat.succ_mul, add_comm]; exact (hf x).bind fun y => ih y (h y)

theorem Alg.Queries.play {A : Alg Y Bool} {step : σ → ∀ x, Alg Y' (Y x × σ)} {n c : ℕ} (h : A.Queries n)
    (hs : ∀ s x, (step s x).Queries c) (ok s) : (A.play step ok s).Queries (n * c) := by
  induction A generalizing n s with
  | ret a => trivial
  | ask x next ih =>
    match n, h with
    | n + 1, h =>
      rw [Nat.succ_mul, add_comm]
      exact (hs s x).bind fun r => by split_ifs; exacts [ih _ (h _) _, trivial]

theorem Alg.Queries.left {Z : X' → Type} {A : Alg Y α} {n : ℕ} (h : A.Queries n) : (A.left (Z := Z)).Queries n := by
  exact (h.sub (f := Alg.inl) (c := 1) fun _ _ => trivial).mono (mul_one n).le

/-- A move takes no more queries than one call of a party. -/
theorem Scheme.Game.Parties.queries_step {Server W K : Type} {T : ℕ} {P : Scheme Y Server T W K} {G : P.Game}
    (H : G.Parties Y') {c : ℕ} (ask : ∀ x, (H.ask x).Queries c) (serve : ∀ k n a b r, (H.serve k n a b r).Queries c)
    (next : ∀ i m a r, (H.next i m a r).Queries c) (s x) : (H.step s x).Queries c := by
  cases x <;> simp only [step] <;> (repeat' split) <;>
    first | trivial | exact (ask _).map _ | exact ((serve ..).map _).map _ | exact (next ..).map _

variable [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {R Key In V : Type} [Fintype R] [Fintype Key]
  [Nonempty Key] [Fintype In] [Fintype V] [Nonempty V]

omit [∀ x, Nonempty (Y x)] [Fintype R] [Nonempty Key] [Fintype X] [∀ x, Fintype (Y x)] [Fintype Key] [Fintype In] [Fintype V]
  [Nonempty V] in
theorem Alg.Queries.hybrid {ι : Type} {F : Key → In → Alg Y V} (hF : ∀ k x, (F k x).Queries 1)
    {B : R → Alg (Both Y fun _ : ι × In => V) Bool} {n : ℕ} (h : ∀ r, (B r).Queries n) (J i r) :
    (hybrid F B J i r).Queries n := by
  refine ((h r.1).sub (c := 1) fun x => ?_).mono (mul_one n).le
  rcases x with x | ⟨j, x⟩
  · exact .query _
  · dsimp only
    split_ifs
    exacts [.query _, trivial, (hF ..).left]

theorem prfAdv_hashPRF (B : R → Alg (Both (Both Y fun _ : Key × In => V) fun _ : In => V) Bool) {Q : ℕ}
    (h : ∀ r, (B r).Queries Q) : prfAdv hashPRF B ≤ Q / Fintype.card Key := by
  rcases isEmpty_or_nonempty R with _ | _
  · simp only [prfAdv, Pr, univ_eq_empty, expect_empty, sub_self, abs_zero]
    positivity
  let 𝒪 := Oracle (Both Y fun _ : Key × In => V)
  let put (O : 𝒪) (key : Key) (f : In → V) : 𝒪
    | .inl x => O (.inl x)
    | .inr p => if p.1 = key then f p.2 else O (.inr p)
  let keys (ω : 𝒪 × (In → V) × R) : Finset Key := ((B ω.2.2).queried (ω.1.both ω.2.1)).biUnion fun
    | .inl (.inr p) => {p.1}
    | _ => ∅
  let swap (ω : Key × 𝒪 × (In → V) × R) : Key × 𝒪 × (In → V) × R :=
    (ω.1, put ω.2.1 ω.1 ω.2.2.1, fun x => ω.2.1 (.inr (ω.1, x)), ω.2.2.2)
  have twice : Function.Involutive swap := fun ⟨key, O, f, r⟩ => by
    simp only [swap, put, ite_true, Prod.mk.injEq, true_and, and_true]
    funext x
    rcases x with x | ⟨k, x⟩
    · rfl
    · by_cases e : k = key
      · subst e; simp
      · simp [e]
  have := abs_Pr_sub_le (good := fun ω => ω.1 ∉ keys ω.2)
    (p := fun ω => (B ω.2.2.2).run (ω.2.1.both fun x => ω.2.1 (.inr (ω.1, x))) = true)
    (p' := fun ω => (B ω.2.2.2).run (ω.2.1.both ω.2.2.1) = true) swap twice.injective.injOn fun ⟨key, O, f, r⟩ good => by
      rw [Alg.run_congr (B r) (O := O.both f) fun x hx => ?_]
      rcases x with (x | ⟨k, x⟩) | x
      · rfl
      · exact ite_eq_right fun e : k = key => good (mem_biUnion.2 ⟨_, hx, by simp [e]⟩)
      · exact ite_eq_left rfl
  simp only [not_not] at this
  refine le_trans (le_of_eq ?_) (this.trans (Pr_mem_set_le keys fun ω => ?_))
  · unfold prfAdv
    congr 2
    · exact (Pr_inst ..).trans (Pr_marginal (B := 𝒪 × Key × R) (C := In → V) (A := Key × 𝒪 × (In → V) × R)
        ⟨fun (k, O, f, r) => ((O, k, r), f), fun ((O, k, r), f) => (k, O, f, r), fun _ => rfl, fun _ => rfl⟩ _).symm
    · exact (Pr_inst ..).trans (Pr_marginal (C := Key) (A := Key × 𝒪 × (In → V) × R)
        ⟨fun (k, ω) => (ω, k), fun (ω, k) => (k, ω), fun _ => rfl, fun _ => rfl⟩ _).symm
  · refine (card_biUnion_le_card_mul _ _ 1 fun x _ => ?_).trans ((mul_one _).le.trans ((h _).card_queried _))
    rcases x with (x | x) | x <;> simp

namespace Tickets

variable {Server W : Type} [Fintype Server] [Fintype W] {V : Type} [AddCommGroup V] [Fintype V] {T L B : ℕ}
  {F : Key → Input Server V T L → Alg Y V} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ W}
  {typed : I → D → W}

omit [∀ x, Nonempty (Y x)] in
theorem queries_keys (hF : ∀ k x, (F k x).Queries 1) (A : (game B F M C word typed).Adversary) {n : ℕ}
    (hA : ∀ key st, (A key st).Queries n) (qS qH qU real r) :
    (keys A qS qH qU real r).Queries (1 + (Fintype.card Server).choose T * L * (2 * T + 1) + n) := by
  have members (S : Sets Server T) : ∑ k, (if k ∈ S.1 then 1 else 0) = T := by simp [S.2]
  have setup (pw : W) (r₀) : (setup (Y := Y) (Key := Key) (Server := Server) (V := V) (T := T) (L := L) pw r₀).Queries
      (1 + (Fintype.card Server).choose T * L * (2 * T + 1)) := by
    refine .bind' (.query _) fun _ => (Alg.Queries.map (.each _ (n := fun _ => 2 * T + 1) fun z => ?_) _).mono (by simp)
    refine Alg.Queries.mono (.bind' (.each _ (n := fun k => if k ∈ z.1.1 then 1 else 0) fun k => ?_) fun u =>
      .bind' (.query _) fun d => .map (.each _ (n := fun k => if k ∈ z.1.1 then 1 else 0) fun k => ?_) _)
      (by rw [members]; omega)
    · split_ifs
      exacts [.fmap (.query _) _, trivial]
    · split_ifs
      exacts [.query _, trivial]
  have digest (a pw) : (digest (Y := Y) (Key := Key) (Server := Server) (W := W) (V := V) (T := T) (L := L) a pw).Queries 1 := by
    unfold Tickets.digest
    split_ifs
    exacts [trivial, .map (.query _) _]
  have agree (S p pw) : (agree (Y := Y) (Key := Key) (Server := Server) (W := W) (V := V) (T := T) (L := L) S p pw).Queries 1 := by
    unfold Tickets.agree
    split_ifs
    exacts [digest .., trivial]
  refine .fmap (Alg.Queries.mono (.sub (c := 1) (.bind' (setup _ _) fun set => .play (hA ..)
    (Scheme.Game.Parties.queries_step _ (c := 1) (fun x => .query x) (fun k _ a b req => ?_) fun _ m now r => ?_) _ _)
    fun x => ?_) (by simp)) _
  · cases req <;> simp only [serve] <;> (repeat' split) <;> first | trivial | exact .map (.query _) _
  · cases now <;> simp only [next] <;> (repeat' split) <;>
      first | trivial | exact agree .. | exact digest .. | exact .map (.query _) _
  · cases x <;> dsimp only
    · exact .query _
    · trivial
    · trivial
    · split_ifs
      exacts [.query _, (hF ..).left]

end Tickets

end OneRound
