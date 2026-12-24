import SeedEngine.Specified.Proof.DealerBase
import SeedEngine.Setup.Proof.MarksTools
/-! The game for the solvers against the function under the keys of the dealer: each key serves one block of calls. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Classical Common
open Function hiding eval
open GyreHelped.Links (eachOf Nil)
open SeedEngine.Keyed (fetch)
open Setup Setup.Setting Setup.Proof Dealing
open Common.Prog (Calls)
namespace Deals

section Blocks
variable {N Λ K α β : Type} {Y : Λ → Type} [PartialOrder N]

/-- Names do not fall. The name `c` has `j` calls left, and each later name has `m`. -/
def Blocks (m : ℕ) : Prog (N × Λ) (fun y => Y y.2) α → N → ℕ → Prop
  | .ret _, _, _ => True
  | .draw _ k, c, j => ∀ b, Blocks m (k b) c j
  | .ask y k, c, j => (y.1 = c ∧ 1 ≤ j ∧ ∀ r, Blocks m (k r) c (j - 1)) ∨ (c < y.1 ∧ 1 ≤ m ∧ ∀ r, Blocks m (k r) y.1 (m - 1))

variable {m : ℕ}
theorem Blocks.earlier {p : Prog (N × Λ) (fun y => Y y.2) α} {c c' : N} (l : c < c') (h : Blocks m p c' m) (j : ℕ) : Blocks m p c j := by
  induction p with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b (h b)
  | ask y k ih =>
    rcases h with ⟨a, b, d⟩ | ⟨a, b, d⟩
    · exact .inr ⟨a ▸ l, b, a ▸ d⟩
    · exact .inr ⟨l.trans a, b, d⟩
theorem Blocks.bind {p : Prog (N × Λ) (fun y => Y y.2) α} {f : α → Prog (N × Λ) (fun y => Y y.2) β} {c : N} {j : ℕ}
    (a : Asks (·.1 = c) p) (n : p.Calls (fun _ => true) j) (h : ∀ x j, Blocks m (f x) c j) : Blocks m (p >>= f) c j := by
  induction p generalizing j with
  | ret x => exact h x j
  | draw μ k ih => exact fun b => ih b (a b) (n b)
  | ask y k ih => exact .inl ⟨a.1, n.1, fun r => ih r (a.2 r) (n.2 r)⟩

variable [Fintype K] [Nonempty K] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] (F : K → (l : Λ) → Y l) (n : ℕ)
theorem fetch_bind {Q Z : Type} {R : Q → Type} {V : Z → Type} {o : Q → Bool} (ν : (z : Z) → PMF (V z)) (z T) {g : V z × Tab V → α}
    {f : α → Prog Q R β} {k : ℕ} (h : ∀ r, (f (g r)).Calls o k) : ((g <$> fetch ν z T).bind f).Calls o k := by
  unfold fetch; split
  exacts [h _, fun _ => h _]

theorem Blocks.calls {p : Prog (N × Λ) (fun y => Y y.2) α} {c : N} {j : ℕ} (h : Blocks m p c j) (l : j ≤ m) (s : Mixed N K Y)
    (hs : ∀ x ∈ s.1, x ≤ c) :
    (p.serve (around F n) s).Calls Sum.isRight (if n < s.1.length then if c ∈ s.1 ∧ s.1.idxOf c = n then j else 0 else m) := by
  induction p generalizing c j s with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b (h b) l s hs
  | ask y k ih =>
    obtain ⟨c', j', h', l', e, lt, le⟩ : ∃ c' j', (∀ r, Blocks m (k r) c' j') ∧ j' < m ∧ y.1 = c' ∧ (c' = c → j' < j) ∧ c ≤ c' := by
      rcases h with ⟨a, b, d⟩ | ⟨a, b, d⟩
      exacts [⟨c, j - 1, d, by omega, a, fun _ => by omega, le_rfl⟩, ⟨y.1, m - 1, d, by omega, rfl, fun e => absurd e a.ne', a.le⟩]
    subst e
    simp only [Prog.serve, around]
    by_cases mem : y.1 ∈ s.1
    · have e : y.1 = c := le_antisymm (hs _ mem) le
      have i := List.idxOf_lt_length_of_mem mem
      have go (r t) := ih r (h' r) l'.le (s.1, t) fun x hx => (hs x hx).trans le
      simp only [if_pos mem]
      rw [← e]
      have := lt e
      split
      · exact fetch_bind _ _ _ fun r => (go _ _).mono (by dsimp only; split_ifs <;> omega)
      · split
        · rename_i a b
          rw [if_pos (b ▸ i), if_pos ⟨mem, b⟩]
          refine ⟨by show 1 ≤ j; omega, fun r => (go r s.2).mono ?_⟩
          rw [if_pos (b ▸ i), if_pos ⟨mem, b⟩]
          show j' ≤ j - 1; omega
        · rename_i a b
          exact fetch_bind _ _ _ fun r => (go _ _).mono (by simp only [b, and_false, if_false, le_refl])
    · have i : (s.1 ++ [y.1]).idxOf y.1 = s.1.length := by rw [List.idxOf_append_of_notMem mem]; simp
      have go (r t) := ih r (h' r) l'.le (s.1 ++ [y.1], t) fun x hx =>
        (List.mem_append.1 hx).elim (fun a => (hs x a).trans le) fun a => (List.mem_singleton.1 a).le
      simp only [List.length_append, List.length_singleton, i] at go
      simp only [if_neg mem, i]
      split
      · exact fetch_bind _ _ _ fun r => (go _ _).mono (by split_ifs <;> omega)
      · split
        · rename_i a b
          rw [if_neg b.le.not_gt]
          refine ⟨by show 1 ≤ m; omega, fun r => (go r s.2).mono ?_⟩
          show _ ≤ m - 1
          split_ifs <;> omega
        · rename_i a b
          exact fetch_bind _ _ _ fun r => (go _ _).mono (by simp only [b, and_false, if_false]; split_ifs <;> omega)
end Blocks

variable {P : Setup.Setting} (D : Dealing P) {α : Type}

/-- Programs that ask for keys by the number of the deal. -/
abbrev Keying (P : Setup.Setting) := Prog (ℕ × P.Dg × Dealt P) fun _ => P.K
/-- The keys of deal `d` under the name `n`. -/
def block (d : ℕ) (n : P.Dg) : Keying P (Dealt P → P.K) := eachOf fun y => .ask (d, n, y) .ret
/-- The answers to deals and hashes in the game of the solvers. -/
def keying : (c : (ℕ × P.Terms) ⊕ D.Hash) → Tab (Hash.Ans D) → Keying P (Two (fun _ => Lot P) (Hash.Ans D) c × Tab (Hash.Ans D))
  | .inl y, T => sample (unif P.Dg) >>= fun n => (fun k => ((n, k), T)) <$> block y.1 n
  | .inr z, T => fetch (Hash.law D) z T

theorem masters_eq (A : D.Network Prop) : masters D A = Prod.fst <$> (opened D A).serve (keying D) fun _ => none := by
  rw [masters, dealing_via, aside, serve_via]
  congr 2
  funext c T
  rcases c with y | z
  · have e (n : P.Dg) : (eachOf fun a => (.ask (.inl (y.1, n, a)) .ret :
        Prog ((ℕ × P.Dg × Dealt P) ⊕ D.Hash) (Two (fun _ => P.K) (Hash.Ans D)) P.K)) =
        (block y.1 n).via fun x => .ask (.inl x) .ret := by
      rw [block, Marking.via_eachOf]; rfl
    simp only [both, keying, serve_seq, serve_sample, bind_map_left, serve_map, e, serve_via]
    refine congrArg _ (funext fun n => ?_)
    have := serve_still (call (R := fun _ : ℕ × P.Dg × Dealt P => P.K)) (block y.1 n) T
    rw [via_self] at this
    refine (congrArg _ this).trans ?_
    rw [Functor.map_map]
  · simp only [both, Prog.serve, keeps, keying, fetch]
    cases T z <;> rfl

theorem block_asks (d : ℕ) (n : P.Dg) : Asks (·.1 = d) (block d n) := .eachOf fun _ => ⟨rfl, fun _ => trivial⟩
theorem block_calls (d : ℕ) (n : P.Dg) : (block d n).Calls (fun _ => true) (Fintype.card (Dealt P)) := by
  exact (calls_eachOf (a := 1) (o := fun _ => true) (f := fun y : Dealt P => (.ask (d, n, y) .ret : Keying P P.K))
    fun _ => ⟨le_rfl, fun _ => trivial⟩).mono (mul_one _).le

theorem keying_blocks {B} {p : Asker P.Terms (Lot P) (Hash.Ans D) α} {c : ℕ} (h : Numbered B p c) (T) :
    Blocks (Y := fun _ => P.K) (Fintype.card (Dealt P)) (Prod.fst <$> p.serve (keying D) T) c (Fintype.card (Dealt P)) := by
  induction p generalizing c T with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b (h b) T
  | ask x k ih =>
    rcases x with ⟨_, τ⟩ | z
    · obtain ⟨rfl, -, h⟩ := h
      rw [Prog.ask_eq, serve_seq, serve_call, _root_.map_bind, keying, LawfulMonad.bind_assoc]
      intro n
      show Blocks _ (Prog.ret n >>= _) _ _
      rw [Prog.ret_seq, bind_map_left]
      exact .bind (block_asks ..) (block_calls ..) fun x j => (ih _ (h _) T).earlier (Nat.lt_succ_self _) j
    · rw [Prog.ask_eq, serve_seq, serve_call, _root_.map_bind, keying, fetch]
      split
      exacts [ih _ (h _) T, fun _ => ih _ (h _) _]

theorem keying_asks {d} {p : Asker P.Terms (Lot P) (Hash.Ans D) α} {c : ℕ} (h : Numbered (· < d) p c) (T) :
    Asks (·.1 ∈ range d) (p.serve (keying D) T) := by
  induction p generalizing c T with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b (h b) T
  | ask x k ih =>
    rcases x with ⟨_, τ⟩ | z
    · obtain ⟨rfl, b, h⟩ := h
      refine Asks.bind (fun n => .map _ (.eachOf fun _ => ⟨mem_range.2 b, fun _ => trivial⟩)) fun r => ih _ (h _) _
    · refine Asks.bind ?_ fun r => ih _ (h _) _
      simp only [keying, fetch]; split
      exacts [trivial, fun _ => trivial]

/-- With at most `d` deals the game uses at most `d` keys. -/
theorem masters_handles {A : D.Network Prop} {d : ℕ} (h : A.Calls (Sum.elim Post.deals fun _ => false) d) :
    Many.Handles (Y := fun _ => P.K) d (masters D A) ∅ := by
  rw [masters_eq]
  exact handles_bind (E := fun _ => True) (f := fun r => .ret (Prod.fst r)) (card_range d).le
    (keying_asks D ((numbered D A).below (opened_deals D h) (Nat.zero_add d).le) _)
    (by simpa using leaves_seq (E := fun _ => True) _ (f := pure) fun _ => trivial) (fun _ _ _ _ => trivial) (empty_subset _)
end Deals
open Deals

theorem dealtCalls : DealtCalls := fun P D A n => by
  have := (keying_blocks D (numbered D A) fun _ => none).calls D.derive n le_rfl ([], fun _ => none, fun _ => none) nofun
  rw [← masters_eq] at this
  exact this.map

end SeedEngine.Specified.Proof
