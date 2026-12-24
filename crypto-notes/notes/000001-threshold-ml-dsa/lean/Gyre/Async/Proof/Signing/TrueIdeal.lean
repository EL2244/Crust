import Gyre.Async.Proof.Forms.Next
import Gyre.Async.Proof.Signing.Run
open Gyre.Async.Arith Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical

section General
variable {S α β : Type} [AddCommGroup S] [Module Fq S] (φ : S →ₗ[Fq] Fq) (H : Bytes → Common.Out) (sup : ℕ → S)

theorem trueAns_cons {c : Arith.Circ S α} {u u' : ℕ} {op : Op S} {K : List Fq → Arith.Circ S α}
    (h0 : opens H sup c u [] = [op]) (h1 : ∀ a ans, opens H sup c u (a :: ans) = op :: opens H sup (K a) u' ans) :
    ∀ n, trueAns φ H sup c u (n + 1) = value φ op :: trueAns φ H sup (K (value φ op)) u' n
  | 0 => by simp [trueAns, h0]
  | n + 1 => by
    rw [trueAns, trueAns_cons h0 h1 n, h1, List.getElem?_cons_succ]
    rfl

theorem trueAns_nil {c : Arith.Circ S α} {u : ℕ} (h : ∀ ans, opens H sup c u ans = []) :
    ∀ n, trueAns φ H sup c u n = []
  | 0 => rfl
  | n + 1 => by simp [trueAns, trueAns_nil h n, h]

theorem nextOn_image {ψ : α → β} {c : Arith.Circ S α} {c' : Arith.Circ Fq β} (hI : Image φ ψ c c') : ∀ u,
    (∃ a u', nextOn H (φ ∘ sup) c' u = ([], .ret (ψ a), u') ∧ (∀ ans, opens H sup c u ans = []) ∧
      ∀ ans, ends H sup c u ans = ends H sup (.ret a) u' ans) ∨
    ∃ (op : Op S) (K : List Fq → Arith.Circ S α) (u' : ℕ) (d : Arith.Circ Fq β),
      nextOn H (φ ∘ sup) c' u = (value φ op, d, u') ∧ opens H sup c u [] = [op] ∧
      (∀ a ans, opens H sup c u (a :: ans) = op :: opens H sup (K a) u' ans) ∧
      (∀ a ans, ends H sup c u (a :: ans) = ends H sup (K a) u' ans) ∧ Image φ ψ (K (value φ op)) d := by
  induction hI with
  | ret a => exact fun u => .inl ⟨a, u, rfl, fun _ => rfl, fun _ => rfl⟩
  | @fresh n k k' _ ih => exact fun u => ih (fun i => sup (u + i)) (u + n)
  | @hash x k k' _ ih => exact fun u => ih (H x) u
  | @reveal n v k k' h _ =>
    refine fun u => .inr ⟨.reveal n v, fun a => k fun i => a.getD i 0, u, _, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    show Image φ ψ (k fun i => (List.ofFn (φ ∘ v)).getD i 0) _
    rw [getD_ofFn]; exact h _
  | @multiply n x y l k k' h _ =>
    refine fun u => .inr ⟨.multiply n x y l, fun a => k fun i => a.getD i 0, u, _, rfl, rfl, fun _ _ => rfl,
      fun _ _ => rfl, ?_⟩
    show Image φ ψ (k fun i => (List.ofFn ((φ ∘ x) * (φ ∘ y) - φ ∘ l)).getD i 0) _
    rw [getD_ofFn]; exact h _

omit [AddCommGroup S] [Module Fq S] in
theorem stepsOn_ret (sup : ℕ → Fq) (b : β) (u : ℕ) : ∀ n, stepsOn H sup n (.ret b, u) = (List.replicate n [], .ret b, u)
  | 0 => rfl
  | n + 1 => by simp only [stepsOn, nextOn, stepsOn_ret sup b u n, List.replicate_succ]

theorem stepsOn_image {ψ : α → β} : ∀ (n : ℕ) {c : Arith.Circ S α} {c' : Arith.Circ Fq β}, Image φ ψ c c' → ∀ u,
    (∀ i, (stepsOn H (φ ∘ sup) n (c', u)).1.getD i [] = (trueAns φ H sup c u n).getD i []) ∧
    ∃ d u', Image φ ψ d (stepsOn H (φ ∘ sup) n (c', u)).2.1 ∧ ends H sup c u (trueAns φ H sup c u n) = ends H sup d u' []
  | 0, c, _, hI, u => ⟨fun _ => rfl, c, u, hI, rfl⟩
  | n + 1, c, c', hI, u => by
    rcases nextOn_image φ H sup hI u with ⟨a, u', h1, h2, h3⟩ | ⟨op, K, u', d, h1, h2, h3, h4, h5⟩
    · simp only [stepsOn, h1, stepsOn_ret, trueAns_nil φ H sup h2]
      refine ⟨fun i => ?_, .ret a, u', .ret a, h3 _⟩
      rw [← List.replicate_succ]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, List.getElem?_nil]
      split_ifs <;> rfl
    · obtain ⟨ih1, e, u'', ih2, ih3⟩ := stepsOn_image n h5 u'
      simp only [stepsOn, h1, trueAns_cons φ H sup h2 h3]
      refine ⟨fun i => ?_, e, u'', ih2, by rw [h4, ih3]⟩
      cases i with
      | zero => rfl
      | succ i => simpa only [List.getD_cons_succ] using ih1 i

omit [AddCommGroup S] [Module Fq S] in
theorem nextOn_follows {early : β → Prop} {c : Arith.Circ Fq β} {Ls : List Forms.Sig} (h : Follows early c Ls)
    {sup sup' : ℕ → Fq} : ∀ u, (∀ i < freshTotal Ls, sup (u + i) = sup' (u + i)) → nextOn H sup c u = nextOn H sup' c u ∧
      ((∃ b, (nextOn H sup c u).2.1 = .ret b) ∨ ∃ Ls', Follows early (nextOn H sup c u).2.1 Ls' ∧
        (openSigs Ls).length = (openSigs Ls').length + 1 ∧ (EndsOpen Ls → EndsOpen Ls') ∧
        (nextOn H sup c u).2.2 + freshTotal Ls' = u + freshTotal Ls ∧ u ≤ (nextOn H sup c u).2.2) := by
  induction h with
  | done a => exact fun u _ => ⟨rfl, .inl ⟨a, rfl⟩⟩
  | stop Ls _ => exact fun u _ => ⟨rfl, .inl ⟨_, rfl⟩⟩
  | @ask x k Ls hk ih =>
    intro u hs
    cases x with
    | fresh n =>
      have e : (fun i : Fin n => sup (u + i)) = fun i : Fin n => sup' (u + i) :=
        funext fun i => hs i (by have := i.2; simp only [sig, freshTotal]; omega)
      obtain ⟨h1, h2⟩ := ih (fun i => sup (u + i)) (u + n) fun i hi => by
        rw [Nat.add_assoc]; exact hs _ (by simp only [sig, freshTotal]; omega)
      refine ⟨by simp only [nextOn]; rw [← e]; exact h1, h2.imp id fun ⟨Ls', a, b, c, d⟩ => ⟨Ls', a, b, fun z => c z.2, ?_⟩⟩
      simp only [sig, freshTotal, nextOn] at d ⊢; omega
    | hash y =>
      obtain ⟨h1, h2⟩ := ih (H y) u hs
      exact ⟨h1, h2.imp id fun ⟨Ls', a, b, c, d⟩ => ⟨Ls', a, b, fun z => c z.2, d⟩⟩
    | reveal n v => exact ⟨rfl, .inr ⟨Ls, hk _, rfl, id, rfl, le_rfl⟩⟩
    | multiply n x y l => exact ⟨rfl, .inr ⟨Ls, hk _, rfl, id, rfl, le_rfl⟩⟩

omit [AddCommGroup S] [Module Fq S] in
theorem stepsOn_congr {early : β → Prop} {sup sup' : ℕ → Fq} : ∀ (n : ℕ) {c : Arith.Circ Fq β} {Ls : List Forms.Sig},
    Follows early c Ls → ∀ u, (∀ i < freshTotal Ls, sup (u + i) = sup' (u + i)) →
      stepsOn H sup n (c, u) = stepsOn H sup' n (c, u)
  | 0, _, _, _, _, _ => rfl
  | n + 1, c, Ls, h, u, hs => by
    obtain ⟨h1, h2⟩ := nextOn_follows H h u hs
    simp only [stepsOn, ← h1]
    rcases h2 with ⟨b, hb⟩ | ⟨Ls', hf, -, -, hu⟩
    · have e : (nextOn H sup c u).2 = (.ret b, (nextOn H sup c u).2.2) := Prod.ext hb rfl
      rw [e, stepsOn_ret, stepsOn_ret]
    · have e : stepsOn H sup n (nextOn H sup c u).2 = stepsOn H sup' n (nextOn H sup c u).2 :=
        stepsOn_congr n hf (nextOn H sup c u).2.2 fun i hi => by
          have := hs ((nextOn H sup c u).2.2 + i - u) (by omega)
          rwa [show u + ((nextOn H sup c u).2.2 + i - u) = (nextOn H sup c u).2.2 + i by omega] at this
      rw [e]

omit [AddCommGroup S] [Module Fq S] in
theorem stepsOn_ends {early : β → Prop} (sup : ℕ → Fq) : ∀ (n : ℕ) {c : Arith.Circ Fq β} {Ls : List Forms.Sig},
    Follows early c Ls → EndsOpen Ls → (openSigs Ls).length = n → ∀ u,
      ∃ b, (stepsOn H sup n (c, u)).2.1 = .ret b
  | 0, c, Ls, h, he, hn, u => by
    cases h with
    | done a => exact ⟨a, rfl⟩
    | stop _ _ => exact ⟨_, rfl⟩
    | @ask x k Ls _ =>
      exfalso
      have key : ∀ Ls : List Forms.Sig, EndsOpen Ls → Ls ≠ [] → (openSigs Ls).length ≠ 0 := fun Ls => by
        induction Ls with
        | nil => simp
        | cons y Ls ih => cases y <;> simp_all [EndsOpen, openSigs]
      exact key _ he (by simp) hn
  | n + 1, c, Ls, h, he, hn, u => by
    rcases (nextOn_follows H h (sup := sup) (sup' := sup) u fun _ _ => rfl).2 with ⟨b, hb⟩ | ⟨Ls', hf, hl, hE, -⟩
    · have e : (nextOn H sup c u).2 = (.ret b, (nextOn H sup c u).2.2) := Prod.ext hb rfl
      exact ⟨b, by simp only [stepsOn]; rw [e, stepsOn_ret]⟩
    · exact stepsOn_ends sup n hf (hE he) (by omega) _

omit [AddCommGroup S] [Module Fq S] in
theorem opens_place {early : α → Prop} {c : Arith.Circ S α} {Ls : List Forms.Sig} (h : Follows early c Ls) :
    (∀ n, Sig.fresh n ∉ Ls) → ∀ (u u' : ℕ) (ans : List (List Fq)), opens H sup c u ans = opens H sup c u' ans := by
  induction h with
  | done a => intro _ u u' ans; rfl
  | stop Ls _ => intro _ u u' ans; rfl
  | @ask x k Ls _ ih =>
    intro hL u u' ans
    have hL' : ∀ n, Sig.fresh n ∉ Ls := fun n hn => hL n (List.mem_cons_of_mem _ hn)
    cases x with
    | fresh n => exact absurd List.mem_cons_self (hL n)
    | hash x => exact ih _ hL' u u' ans
    | reveal n v => cases ans with
      | nil => rfl
      | cons a ans => exact congrArg (_ :: ·) (ih _ hL' u u' ans)
    | multiply n x y l => cases ans with
      | nil => rfl
      | cons a ans => exact congrArg (_ :: ·) (ih _ hL' u u' ans)

theorem trueAns_place {c : Arith.Circ S α} {u u' : ℕ} (h : ∀ ans, opens H sup c u ans = opens H sup c u' ans) :
    ∀ n, trueAns φ H sup c u n = trueAns φ H sup c u' n
  | 0 => rfl
  | n + 1 => by simp only [trueAns, trueAns_place h n, h]

theorem stepsOn_end [One S] {ψ : α → β} {early : α → Prop} {early' : β → Prop} {c : Arith.Circ S α}
    {c' : Arith.Circ Fq β} {Ls : List Forms.Sig} (hF : Follows early c Ls) (hF' : Follows early' c' Ls)
    (hE : EndsOpen Ls) (hI : Image φ ψ c c') {n : ℕ} (hn : (openSigs Ls).length = n) (u : ℕ) :
    ∃ z, ends H sup c u (trueAns φ H sup c u n) = some z ∧ (stepsOn H (φ ∘ sup) n (c', u)).2.1 = .ret (ψ z) := by
  obtain ⟨-, d, u', h2, h3⟩ := stepsOn_image φ H sup n hI u
  obtain ⟨z, hz⟩ := trueAns_ends φ H sup c u hF hI
  obtain ⟨b, hb⟩ := stepsOn_ends H (φ ∘ sup) n hF' hE hn u
  rw [hn] at hz
  refine ⟨z, hz, ?_⟩
  rw [hb] at h2 ⊢
  generalize hc : (Coin.Prog.ret b : Arith.Circ Fq β) = e at h2
  cases h2 with
  | ret a => rw [Option.some.inj (h3.symm.trans hz)]
  | _ => cases hc
end General

end Gyre.Async.Base
