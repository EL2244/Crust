import Refine.Flat203.Proof.Game.RegModel
import Refine.Aggregate.Proof.Check.MathOpen
/-! # An acceptance by the model's registration and check passes each test of the code -/
noncomputable section
namespace Refine.Registration
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Compile Refine.Flat
open Aggregate.Registered (Coins In Claim Pairs frame checked keyed register countOf Tests)
open Aggregate.Flat3 (Val cv)
open Aggregate.Flat (Addr addr)
open Aggregate.Flat.Ring (Stream)
open Aggregate.Iop.Fields (K)
open Aggregate.Reader (wordsOf cut)

theorem accepts_after {C V α : Type} {G : C → V} {a : α} {f : α → Prog C (fun _ => V) Prop} :
    ∀ {p : Prog C (fun _ => V) α}, Accepts G ((· = a) <$> p) → Accepts G (p.bind f) → Accepts G (f a)
  | .ret _, h, h' => by
    have h : _ = a := h
    rw [← h]; exact h'
  | .draw l k, h, h' => let ⟨b, _⟩ := l.support_nonempty; accepts_after (p := k b) (h b) (h' b)
  | .ask x k, h, h' => accepts_after (p := k (G x)) h h'
theorem of_accepts_ask {C V : Type} {G : C → V} {x : C} {k : V → Prog C (fun _ => V) Prop} (h : Accepts G (.ask x k)) :
    Accepts G (k (G x)) := h

variable {E : Type} [Field E] [Algebra K E] [Fintype E] {c : Coins E} [Fact (c.hw ≤ 8)]
  {G : In c → Val} {T : Addr → Stream} {keys : List Bytes} {cb : List Word} {message o header : Bytes}

theorem words_id (cb : List Word) : (fun j : Fin 8 => (wordsOf (idOf c G cb)).getD j 0) = cv (G (none, .keys (cut (1 :: cb)))) := by
  rw [idOf, wordsOf_bytesOf]
  exact funext fun j => by rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

set_option linter.constructorNameAsVariable false in
theorem checked_of {x : Claim} {π} (hl : Listable x.keys) (hr : Registers c G T x.keys cb)
    (h : Accepts G (Aggregate.Registered.verify c (pairsOf T, x) π)) :
    Accepts G (checked c (cv (G (none, .keys (cut (1 :: cb))))) (x.seen π.1) π) := by
  obtain ⟨root, hroot, e₀⟩ := hr
  have e₁ : x.hashes = (listOf x.keys).hashes := rfl
  have e₂ : x.n = (listOf x.keys).n := rfl
  have e₃ : x.header = (listOf x.keys).header := rfl
  rw [verify_eq x _ π hl, listed_congr (P' := pairsOf T) rfl fun _ _ => rfl, e₁, e₂, e₃] at h
  rw [e₀]
  generalize register (F := frame c) (((listOf x.keys).listed (pairsOf T)).leaf (listOf x.keys).n) 23 0 = q at hroot h
  replace h := of_accepts_ask h
  replace h := accepts_after (a := root) hroot h
  exact of_accepts_ask h

theorem tests_of {id : Fin 8 → Word} {v : Claim} {π} (h : Accepts G (checked c id v π)) :
    Tests c v π.1 ∧ cv (G (none, .keys (cut (1 :: π.1)))) = id := by
  unfold checked at h
  cases e : c.systems.lookup (Aggregate.Registered.byte c v).val with
  | none => rw [e] at h; exact h.elim
  | some y =>
    rw [e] at h
    replace h := of_accepts_ask h
    by_contra hn
    rw [if_neg hn] at h
    exact h

theorem outcome_laid {id : Bytes} (h : outcome c message o G id header = .accepted) :
    8 ∣ header.length ∧ Laid (countOf (wordsOf header)) o := by
  unfold outcome at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  exact ⟨⟨_, h1.2.2.2.1⟩, h3⟩

theorem accepted_of (hl : Listable keys) (hr : Registers c G T keys cb) (h8 : 8 ∣ header.length)
    (ho : Laid (countOf (wordsOf header)) o) (h : Accepts G (Aggregate.Registered.verify c
      (pairsOf T, (claimOf keys (wordsOf header) message o).1) (wordsOf header, (claimOf keys (wordsOf header) message o).2))) :
    outcome c message o G (idOf c G cb) header = .accepted := by
  have a := checked_of (x := (claimOf keys (wordsOf header) message o).1) (π := (wordsOf header, _)) hl hr h
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, -, t8⟩, e⟩ := tests_of a
  have hk : ((claimOf keys (wordsOf header) message o).1.seen (wordsOf header)).keys.length = countOf (wordsOf header) :=
    List.length_replicate
  rw [hk] at t1 t3 t5
  have hw := Refine.Aggregate.Math.Check.length_wordsOf header
  have one : 1 ≤ countOf (wordsOf header) := by
    obtain ⟨i, hi⟩ := t4
    have := mem_range.1 (t5 hi)
    omega
  have hd : Headed c G (idOf c G cb) header := by
    refine ⟨one, t1, t2, ?_, by rw [idOf, idOf, e]⟩
    have e8 : header.length = 8 * (wordsOf header).length := by omega
    exact e8.trans (congrArg (8 * ·) t3)
  unfold outcome
  dsimp only
  rw [words_id]
  exact (if_neg (not_not.2 hd)).trans ((if_neg (not_lt.2 t6)).trans ((if_neg (not_not.2 ho)).trans
    ((if_neg t4.ne_empty).trans ((if_neg (not_not.2 t8)).trans (if_pos a)))))
theorem rel_holds {P : Pairs} {x : Claim} {w} (h : (Aggregate.Registered.system c).rel (P, x) w) :
    x.Sized ∧ x.Holds P w := h

end Refine.Registration
