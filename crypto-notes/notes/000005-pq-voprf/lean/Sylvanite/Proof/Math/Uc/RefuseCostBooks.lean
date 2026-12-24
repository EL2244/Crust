import Sylvanite.Proof.Math.Uc.Ghost
/-! Amortised costs, and the cost of the bookkeeper. -/
namespace Sylvanite.Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type} {w : Q → ℕ} {w' : Q' → ℕ}

/-- From a budget `n`, every path stays within it and leaves a remainder that satisfies `Φ`. -/
def Spend (w : Q → ℕ) : Comp Q R α → (α → ℕ → Prop) → ℕ → Prop
  | .pure a, Φ, n => Φ a n
  | .query q k, Φ, n => w q ≤ n ∧ ∀ r, Spend w (k r) Φ (n - w q)
  | .sample _ k, Φ, n => ∀ b, Spend w (k b) Φ n

namespace Spend
theorem mono {c : Comp Q R α} {Φ Ψ n} (h : Spend w c Φ n) (e : ∀ a k, Φ a k → Ψ a k) :
    Spend w c Ψ n := by
  induction c generalizing n with
  | pure a => exact e _ _ h
  | query q k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  | sample p k ih => exact fun b => ih b (h b)

theorem bind {c : Comp Q R α} {f : α → Comp Q R β} {Φ n}
    (h : Spend w c (fun a k => Spend w (f a) Φ k) n) : Spend w (c >>= f) Φ n := by
  induction c generalizing n with
  | pure a => exact h
  | query q k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  | sample p k ih => exact fun b => ih b (h b)

theorem map {c : Comp Q R α} {f : α → β} {Φ n} (h : Spend w c (fun a k => Φ (f a) k) n) :
    Spend w (f <$> c) Φ n := bind h

theorem cost {c : Comp Q R α} {Φ n} (h : Spend w c Φ n) : c.Cost w n := by
  induction c generalizing n with
  | pure a => exact .pure ..
  | query q k ih => exact Cost.query' (fun r => ih r (h.2 r)) (by have := h.1; omega)
  | sample p k ih => exact .sample _ _ _ fun b => ih b (h b)

theorem of_cost {c : Comp Q R α} {m n} {Φ : α → ℕ → Prop} (h : c.Cost w m) (hn : m ≤ n)
    (e : ∀ a k, n ≤ k + m → Φ a k) : Spend w c Φ n := by
  induction h generalizing n with
  | pure a m => exact e _ _ (by omega)
  | query q k m _ ih => exact ⟨by omega, fun r => ih r (by omega) fun a j _ => e a j (by omega)⟩
  | sample p k m _ ih => exact fun b => ih b hn e

/-- A handler with an invariant and a potential. -/
theorem sim {h : ∀ q, σ → Comp Q' R' (R q × σ)} (J : σ → Prop) (φ : σ → ℕ)
    (hh : ∀ q s k n, J s → w q + k + φ s ≤ n →
      Spend w' (h q s) (fun o j => J o.2 ∧ k + φ o.2 ≤ j) n)
    {c : Comp Q R α} {Φ N} (hc : Spend w c Φ N) {s n} (hs : J s) (hn : N + φ s ≤ n) :
    Spend w' (c.sim h s) (fun o j => J o.2 ∧ ∃ N', Φ o.1 N' ∧ N' + φ o.2 ≤ j) n := by
  induction c generalizing N s n with
  | pure a => exact ⟨hs, N, hc, hn⟩
  | query q k ih =>
    exact bind ((hh q s (N - w q) n hs (by have := hc.1; omega)).mono
      fun o j e => ih o.1 (hc.2 _) e.1 e.2)
  | sample p k ih => exact fun b => ih b (hc b) hs hn

/-- A handler with fixed costs. -/
theorem sim' {h : ∀ q, σ → Comp Q' R' (R q × σ)} (hh : ∀ q s, (h q s).Cost w' (w q))
    {c : Comp Q R α} {Φ N} (hc : Spend w c Φ N) (s) :
    Spend w' (c.sim h s) (fun o j => ∃ N', Φ o.1 N' ∧ N' ≤ j) N :=
  (sim (fun _ => True) (fun _ => 0) (fun q s k n _ e => of_cost (hh q s) (by omega)
    fun _ _ _ => ⟨trivial, by omega⟩) hc trivial le_rfl).mono fun _ _ e => e.2
end Spend
end Sylvanite.Comp

namespace Sylvanite.Final.Uc
set_option linter.unusedSectionVars false
open Model
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {bytes : O → Bytes}

/-- Bounds on a weight of the bookkeeper's queries. -/
structure OpBound (P : Shape S C O F) (W : ((Rom Q A).E ⊕ Q) ⊕ Op Q F → ℕ)
    (a pv ke up ev lo st fi te ou : ℕ) : Prop where
  hash : ∀ q, W (.inl (.inr q)) ≤ a
  last : ∀ q n, W (.inr (.last q n)) ≤ a
  permit : ∀ r t n, (pub (P.permit r t n) : BProg Q A O F Leak _).Cost W pv
  verdict : ∀ r t n m b, (pub (P.verdict r t n m b) : BProg Q A O F Leak _).Cost W pv
  key : ∀ s, W (.inr (.srv (.key s))) ≤ ke
  corrupt : ∀ i, W (.inr (.srv (.corrupt i))) = 0
  upkeep : ∀ i, W (.inr (.srv (.upkeep i))) ≤ up
  eval : ∀ i t r, W (.inr (.srv (.eval i t r))) ≤ ev
  load : ∀ l, W (.inr (.cli (.load l))) ≤ lo
  cstart : ∀ k t x, W (.inr (.cli (.start k t x))) ≤ st
  start : ∀ i pk k t l, W (.inr (.start i pk k t l)) ≤ st
  cfinish : ∀ j r, W (.inr (.cli (.finish j r))) ≤ fi
  finish : ∀ j r, W (.inr (.finish j r)) ≤ fi
  test : ∀ p r v, W (.inr (.test p r v)) ≤ te
  out : ∀ p δ n, W (.inr (.out p δ n)) ≤ ou

variable {W} {a pv ke up ev lo st fi te ou : ℕ} (h : OpBound P W a pv ke up ev lo st fi te ou)

omit [Field F] [DecidableEq F] [Fintype O] [Nonempty O] in
theorem cost_op {q : Op Q F} {n} (e : W (.inr q) ≤ n) : (op q : BProg Q A O F Leak _).Cost W n :=
  (Cost.ask ..).mono e

theorem length_at' (l : List (Triple × F)) (p) : (at' l p).length ≤ l.length := by
  rw [at', List.length_map]; exact List.length_filter_le ..

include h
theorem OpBound.ask (q : Q) : (pub (Comp.ask q) : BProg Q A O F Leak _).Cost W a :=
  (Cost.ask ..).mono (h.hash q)

theorem OpBound.search (p ref g) (l : List F) :
    (search p ref g l : BProg Q A O F Leak _).Cost W (l.length * te) := by
  induction l with
  | nil => exact .pure ..
  | cons x l ih =>
    refine Cost.bind' (cost_op (h.test ..)) (m := l.length * te) (fun b => ?_) (by simp [add_mul, add_comm])
    cases b; exacts [ih, .pure ..]

/-- The part of the books that the costs depend on. -/
def CostSame (s s' : Books F) (d : ℕ) : Prop :=
  s'.known = s.known ∧ s'.mauled = s.mauled ∧ s'.devs.length ≤ s.devs.length + d

theorem OpBound.bookOut {n p ref δ} {s : Books F} {N} (d : ℕ) (hd : δ ≠ 1 → d = 1)
    {Φ : Bytes × Books F → ℕ → Prop} (hN : ou + d * (n * te) ≤ N)
    (e : ∀ o k, CostSame s o.2 d → N ≤ k + (ou + d * (n * te)) → Φ o k) :
    Spend W (bookOut P bytes n p ref δ s : BProg Q A O F Leak _) Φ N := by
  have o : ∀ nm (s' : Books F) M, ou ≤ M → CostSame s s' d → N ≤ M + d * (n * te) → Spend W
      ((fun y => (bytes y, s')) <$> (op (.out p δ nm) : BProg Q A O F Leak _)) Φ M :=
    fun nm s' M h1 h2 h3 => .map (.of_cost (cost_op (h.out ..)) h1 fun _ _ _ => e _ _ h2 (by omega))
  have s0 : CostSame s s d := ⟨rfl, rfl, by omega⟩
  unfold Uc.bookOut
  dsimp only
  split_ifs with h1 h2 h3
  · exact o _ _ _ (by omega) s0 (by omega)
  · split
    · exact o _ _ _ (by omega) s0 (by omega)
    · exact o _ _ _ (by omega) s0 (by omega)
  · exact o _ _ _ (by omega) s0 (by omega)
  · obtain rfl := hd h1
    have : ((at' s.asked p).take n).length * te ≤ n * te :=
      Nat.mul_le_mul_right _ (List.length_take_le ..)
    refine .bind (.of_cost (h.search ..) (by omega) fun v k hk => ?_)
    cases v
    · exact o _ _ _ (by omega) ⟨rfl, rfl, by simp⟩ (by omega)
    · exact o _ _ _ (by omega) s0 (by omega)

theorem OpBound.bookOuts {n i ref t} (d : ℕ) {l : List (Bytes × F)} (hd : ∀ x ∈ l, x.2 ≠ 1 → d = 1)
    {s : Books F} {N} {Φ : List Bytes × Books F → ℕ → Prop}
    (hN : l.length * (ou + d * (n * te)) ≤ N)
    (e : ∀ o k, CostSame s o.2 (l.length * d) → N ≤ k + l.length * (ou + d * (n * te)) → Φ o k) :
    Spend W (bookOuts P bytes n i ref t l s : BProg Q A O F Leak _) Φ N := by
  induction l generalizing s N Φ with
  | nil => exact e _ _ ⟨rfl, rfl, by simp⟩ (by simp)
  | cons x l ih =>
    simp only [List.length_cons, add_mul, one_mul] at hN e
    refine .bind (h.bookOut d (hd x (by simp)) (by omega) fun o k h1 h2 => ?_)
    refine .map (ih (fun y hy => hd y (by simp [hy])) (by omega) fun o' k' h3 h4 => ?_)
    exact e _ _ ⟨h3.1.trans h1.1, h3.2.1.trans h1.2.1, by
      have := h1.2.2; have := h3.2.2; dsimp only [Prod.map, id] at *; omega⟩ (by omega)

theorem OpBound.bookValue {i ref t x} {s : Books F} {N}
    {Φ : (Leak × Option Bytes) × Books F → ℕ → Prop} (hN : pv + ou ≤ N)
    (e : ∀ o k, CostSame s o.2 0 → N ≤ k + (pv + ou) → Φ o k) :
    Spend W (bookValue P bytes i ref t x s) Φ N := by
  refine .bind (.of_cost (h.permit ..) (by omega) fun o k hk => ?_)
  obtain ⟨l, ok⟩ := o
  cases ok
  · exact e _ _ ⟨rfl, rfl, le_rfl⟩ (by omega)
  · exact .map (h.bookOut 0 (by simp) (by omega) fun o j h1 h2 => e _ _ h1 (by omega))

variable {free : Q → Prop}

omit h in
/-- The weight of a call of the environment. -/
def callW (n m κ a pv ke up ev lo st fi te ou : ℕ) : ((Rom Q A).E ⊕ Q) ⊕ Call free → ℕ
  | .inl _ => a + κ + (m + 1) * te
  | .inr (.hash ..) => a
  | .inr (.key _) => ke + lo
  | .inr (.corrupt _) => 0
  | .inr (.upkeep _) => up
  | .inr (.eval ..) => ev
  | .inr (.value ..) => 2 * pv + ou
  | .inr (.check ..) => 2 * pv + ou
  | .inr (.cli (.load _)) => lo
  | .inr (.cli (.start ..)) => st
  | .inr (.cli (.finish ..)) => fi + n * ou

theorem OpBound.step {lim n m κ} (q) (s : Books F) (k N)
    (hs : s.devs.length ≤ s.mauled ∧ s.mauled ≤ m)
    (hN : callW (max S.nOut 1) m κ a pv ke up ev lo st fi te ou q + k +
      (s.known.length * κ + (m - s.mauled) * (n * te)) ≤ N) :
    Spend W (bookStep P bytes (free := free) lim n m q s) (fun o j =>
      (o.2.devs.length ≤ o.2.mauled ∧ o.2.mauled ≤ m) ∧
      k + (o.2.known.length * κ + (m - o.2.mauled) * (n * te)) ≤ j) N := by
  have fin : ∀ (s' : Books F) j, CostSame s s' 0 → k + (s.known.length * κ + (m - s.mauled) * (n * te)) ≤ j →
      (s'.devs.length ≤ s'.mauled ∧ s'.mauled ≤ m) ∧
      k + (s'.known.length * κ + (m - s'.mauled) * (n * te)) ≤ j := by
    rintro s' j ⟨h1, h2, h3⟩ e; rw [h1, h2]; exact ⟨⟨by omega, hs.2⟩, e⟩
  have s0 : CostSame s s 0 := ⟨rfl, rfl, le_rfl⟩
  rcases q with (e | q) | q
  · exact e.elim
  · simp only [callW, add_mul, one_mul] at hN
    rw [bookStep]
    split_ifs
    · exact fin _ _ s0 (by omega)
    have pl := Spend.map (f := (·, s)) (Φ := fun o j => (o.2.devs.length ≤ o.2.mauled ∧ o.2.mauled ≤ m) ∧
      k + (o.2.known.length * κ + (m - o.2.mauled) * (n * te)) ≤ j)
      (.of_cost (h.ask q) (n := N) (by omega) fun _ _ _ => fin _ _ s0 (by omega))
    unfold bookHash
    split
    rotate_left
    · exact pl
    split
    rotate_left
    · exact pl
    refine .bind (.of_cost (cost_op (h.test ..)) (by omega) fun b j hj => ?_)
    cases b
    · have : ∀ p, (at' s.devs p).length * te ≤ m * te := fun _ =>
        Nat.mul_le_mul_right _ ((length_at' ..).trans (hs.1.trans hs.2))
      refine .bind (.of_cost ((h.search ..).mono (this _)) (by omega) fun v j' hj' => ?_)
      exact .map (.of_cost (cost_op (h.last ..)) (by omega) fun _ _ _ => fin _ _ s0 (by omega))
    · refine .map (.of_cost (cost_op (h.last ..)) (by omega) fun _ _ _ => ?_)
      dsimp only
      split_ifs
      · exact fin _ _ s0 (by omega)
      · split <;> exact ⟨hs, by simp only [List.length_cons, add_mul]; omega⟩
  rw [bookStep]
  split_ifs
  · exact fin _ _ s0 (by omega)
  cases q with
  | hash q _ => exact .map (.of_cost (h.ask q) (by simp only [callW] at hN; omega) fun _ _ _ =>
      fin _ _ s0 (by simp only [callW] at hN; omega))
  | key src =>
    simp only [callW] at hN
    refine .bind (.of_cost (cost_op (h.key _)) (by omega) fun r j hj => ?_)
    dsimp only
    split
    · exact .bind (.of_cost (cost_op (h.load _)) (by omega) fun _ _ _ => fin _ _ s0 (by omega))
    · exact fin _ _ s0 (by omega)
  | corrupt i =>
    simp only [callW] at hN
    simp only [bookCall]
    split_ifs
    · exact fin _ _ s0 (by omega)
    · exact .map (.of_cost (cost_op (h.corrupt _).le) (by omega) fun _ _ _ => fin _ _ s0 (by omega))
  | upkeep i =>
    simp only [callW] at hN
    exact .map (.of_cost (cost_op (h.upkeep _)) (by omega) fun _ _ _ => fin _ _ s0 (by omega))
  | eval i t r =>
    simp only [callW] at hN
    refine .map (.of_cost (cost_op (h.eval ..)) (by omega) fun r _ _ => ?_)
    obtain ⟨l, _ | r⟩ := r <;> exact fin _ _ s0 (by omega)
  | value i t x =>
    simp only [callW] at hN
    simp only [bookCall]
    split
    · exact fin _ _ s0 (by omega)
    · exact .map (h.bookValue (by omega) fun _ _ e _ => fin _ _ e (by omega))
  | check i t x y =>
    simp only [callW] at hN
    simp only [bookCall]
    split
    · exact fin _ _ s0 (by omega)
    · refine .bind (h.bookValue (by omega) fun o _ e _ => ?_)
      exact .map (.of_cost (h.verdict ..) (by omega) fun _ _ _ => fin _ _ e (by omega))
  | cli q =>
    cases q with
    | load l =>
      simp only [callW] at hN
      simp only [bookCall]
      split_ifs
      · exact fin _ _ s0 (by omega)
      · exact .map (.of_cost (cost_op (h.load _)) (by omega) fun _ _ _ => fin _ _ s0 (by omega))
    | start k' t xs =>
      simp only [callW] at hN
      simp only [bookCall]
      split
      · split
        · exact .bind (.of_cost (cost_op (h.start ..)) (by omega) fun _ _ _ => fin _ _ s0 (by omega))
        · exact .bind (.of_cost (cost_op (h.cstart ..)) (by omega) fun _ _ _ => fin _ _ s0 (by omega))
      · exact fin _ _ s0 (by omega)
    | finish j r =>
      simp only [callW] at hN
      have m1 : S.nOut * ou ≤ max S.nOut 1 * ou := Nat.mul_le_mul_right _ (le_max_left ..)
      have m2 : 1 * ou ≤ max S.nOut 1 * ou := Nat.mul_le_mul_right _ (le_max_right ..)
      simp only [bookCall]
      split
      rotate_left
      · exact fin _ _ s0 (by omega)
      split
      · exact fin _ _ s0 (by omega)
      split
      · refine .map (.of_cost (cost_op (h.cfinish ..)) (by omega) fun r _ _ => ?_)
        dsimp only
        split_ifs <;> exact fin _ _ s0 (by omega)
      refine .bind (.of_cost (cost_op (h.finish ..)) (by omega) fun o j' hj => ?_)
      obtain ⟨l, _ | d⟩ := o
      · exact fin _ _ s0 (by omega)
      dsimp only
      split
      · rename_i h1
        split
        · exact fin _ _ s0 (by omega)
        · have : ∀ l : List (Bytes × F), (l.take S.nOut).length * ou ≤ S.nOut * ou :=
            fun l => Nat.mul_le_mul_right _ (List.length_take_le ..)
          refine .map (h.bookOuts 0 (fun x hx e => absurd
            (h1 _ (List.of_mem_zip (List.mem_of_mem_take hx)).2) e)
            (by simp only [zero_mul, add_zero]; exact (this _).trans (by omega)) fun o _ e e' => ?_)
          simp only [zero_mul, add_zero, mul_zero] at e e'
          replace e' := e'.trans (Nat.add_le_add_left (this _) _)
          exact fin _ _ e (by omega)
      split
      · exact fin _ _ s0 (by omega)
      · have e1 : (m - s.mauled) * (n * te) = (m - (s.mauled + 1)) * (n * te) + n * te := by
          rw [← add_one_mul]; congr 1; omega
        have : ∀ (l : List (Bytes × F)) c, (l.take 1).length * c ≤ c := fun l c =>
          (Nat.mul_le_mul_right _ (List.length_take_le ..)).trans (one_mul _).le
        refine .map (h.bookOuts 1 (fun _ _ _ => rfl) ((this ..).trans (by omega)) fun o _ e e' => ?_)
        obtain ⟨e2, e3, e4⟩ := e
        replace e4 := e4.trans (Nat.add_le_add_left (this ..) _)
        replace e' := e'.trans (Nat.add_le_add_left (this ..) _)
        dsimp only [Prod.map, id] at *
        rw [e2, e3]
        omega

omit h in
/-- The total weight of the bookkeeper's queries. -/
def tBooks (n m κ a pv ke up ev lo st fi te ou qH u qU qE qV qL qS qF : ℕ) : ℕ :=
  qH * (a + κ) + qV * (2 * pv + ou) + u * (ke + lo) + qU * up + qE * ev + qL * lo + qS * st +
    qF * (fi + n * ou) + qH * (2 * m + 1) * te

theorem OpBound.spend {lim m α} {Z : Env (Rom Q A) free Leak α} {qH u qU qE qV qL qS qF}
    (hZ : Bound Z qH u qU qE qV qL qS qF) (κ : ℕ) :
    Spend W (books P bytes lim qH m Z) (fun b j => b.known.length * κ ≤ j)
      (tBooks (max S.nOut 1) m κ a pv ke up ev lo st fi te ou qH u qU qE qV qL qS qF) := by
  have c := (((((((hZ.hash.smul (a + κ + (m + 1) * te)).add (Cost.smul (ke + lo) hZ.key)).add
    (Cost.smul up hZ.upkeep)).add (Cost.smul ev hZ.eval)).add (Cost.smul (2 * pv + ou) hZ.value)).add
    (Cost.smul lo hZ.load)).add (Cost.smul st hZ.start)).add (Cost.smul (fi + max S.nOut 1 * ou) hZ.finish)
  have c' := c.mono_weight (v := callW (max S.nOut 1) m κ a pv ke up ev lo st fi te ou) (by
    rintro ((e | q) | q)
    · exact e.elim
    · simp [callW]
    · rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) <;>
        simp [callW, Cli.wLoad, Cli.wStart, Cli.wFinish] <;> omega)
  refine .map ((Spend.sim _ _ (h.step (lim := lim) (n := qH) (m := m) (κ := κ))
    (Spend.of_cost (Φ := fun _ _ => True) c' le_rfl fun _ _ _ => trivial) (s := {}) ⟨le_rfl, Nat.zero_le _⟩
    (le_of_eq ?_)).mono fun o j e => by obtain ⟨_, _, _, e⟩ := e; omega)
  simp only [tBooks, List.length_nil]; ring_nf; simp; ring

theorem OpBound.cost {lim m α} {Z : Env (Rom Q A) free Leak α} {qH u qU qE qV qL qS qF}
    (hZ : Bound Z qH u qU qE qV qL qS qF) : (books P bytes lim qH m Z).Cost W
      (tBooks (max S.nOut 1) m 0 a pv ke up ev lo st fi te ou qH u qU qE qV qL qS qF) :=
  (h.spend hZ 0).cost

end Sylvanite.Final.Uc
