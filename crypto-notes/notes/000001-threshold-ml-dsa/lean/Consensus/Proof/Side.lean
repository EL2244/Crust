import Consensus.Proof.Safety
import Consensus.Proof.Core
import Consensus.Statement.Side
/-! Headers that were trusted at any time lie on the true chain, and so does a header on which a test passed. -/
noncomputable section
namespace Consensus
open Common Classical
open scoped ENNReal

section
variable {G : Setting} {L : Log} (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) (hL : 2 ≤ G.length)
include hS hC hA hL

theorem Once.line {h : Header} (ho : Once L h) : Line G L h := by
  obtain ⟨early, he, ht⟩ := ho
  induction ht with
  | genesis hl => exact Or.inl (hl.mono he)
  | @few T h _ hacc hF ih =>
    obtain ⟨why, hd⟩ := hacc
    obtain ⟨hT, -⟩ := accept_facts hS (hd.mono he)
    obtain ⟨k, hk⟩ := Line.root hT ih
    exact Or.inr ⟨k, T, early, hk, hT, he, hF,
      (accepted_on hS hC hA he hF hT.1 hL early (List.suffix_refl _) h ⟨why, hd⟩).1⟩
  | @settled T h c _ hd hq hset ih =>
    obtain ⟨hT, -⟩ := accept_facts hS (hd.mono he)
    obtain ⟨k, hk⟩ := Line.root hT ih
    obtain ⟨first, hf, hF, hR⟩ := hset
    exact Or.inr ⟨k, T, first, hk, hT, hf.trans he, hF,
      settled_on hS hC hA hL (hd.mono he) hq (hf.trans he) hF hR⟩
  | parent _ hf ih => exact Line.parent hS hA ih (hf.mono he)

theorem Once.not_off {h : Header} (ho : Once L h) : ¬ Off G L h := by
  rintro (a | a | ⟨x, hx, a, b⟩)
  · exact a ho
  · exact a (Line.final hL (ho.line hS hC hA hL))
  · exact (Line.cmp hS hC hA hL (hx.line hS hC hA hL) (ho.line hS hC hA hL)).elim a b
end

theorem lasting : Lasting := fun G n A hL =>
  bound_of_core G n A _ fun _ hS hC hA ⟨_, _, hx, hy, a, b⟩ =>
    (Line.cmp hS hC hA hL (hx.line hS hC hA hL) (hy.line hS hC hA hL)).elim a b

/-- A test that passes while the premises hold names a trusted header that an honest party has hashed. -/
theorem trusted_of_held {G : Setting} {log : Log} {d : Digest} (hh : Held G log d) (hc : Covered G log d) :
    ∃ h, digest (S G) h = d ∧ Trusted log h ∧ hd h ∈ hashed log := by
  have strict : ∀ h, Strict log h → Trusted log h := strict_trusted log hc.1
  have seen : ∀ h, Strict log h → hd h ∈ hashed log := by
    intro h hs
    cases hs with
    | genesis hl => obtain ⟨r, hr⟩ := hl; exact mem_hashed hr (by simp [Call.inputs])
    | turn _ ha _ => obtain ⟨r, hr⟩ := ha; exact mem_hashed hr (by simp [Call.inputs])
  obtain ⟨h, e, hs | ⟨T, hs, ha⟩⟩ := hh
  · exact ⟨h, e, strict h hs, seen h hs⟩
  · rcases hc.2 T h e hs ha with hs' | hF
    · exact ⟨h, e, strict h hs', seen h hs'⟩
    · obtain ⟨why, r, hr⟩ := ha
      exact ⟨h, e, .few (strict _ hs) ⟨why, r, hr⟩ hF, mem_hashed hr (by simp [Call.inputs])⟩

theorem leaves_and {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)

theorem Front.answer_grows {C : Type} (F : Front C) (S : Suite) (n : ℕ) (c : C) (log : List (C × Option Bytes))
    (st : Store) : Leaves (fun r => log <:+ r.1.2) ((F.answer c log).serve (store S n) st) := by
  unfold Front.answer
  split
  · rw [bind_eq, serve_bind, Front.serve_shows S n _ (F.shown c), ret_bind, bind_eq, serve_bind]
    exact leaves_bind (leaves_true _) fun r _ => List.suffix_cons _ _
  · exact List.suffix_rfl

variable (G : Setting) (n : ℕ) {ι α : Type}
def SideInv (s : Record ι) (st : Store) : Prop :=
  (front G).Inv n s.1 st ∧ ∀ a d early, (a, d, early) ∈ s.2 → early <:+ s.1 ∧ Held G early d

theorem side_step (x : Ask ι) (s : Record ι) (st : Store) (h : SideInv G n s st) :
    Leaves (fun r => SideInv G n r.1.2 r.2) ((sideAnswer G x s).serve (store (S G) n) st) := by
  obtain ⟨log, tests⟩ := s
  rcases x with c | ⟨a, d⟩
  · simp only [sideAnswer, map_eq, serve_bind]
    have h1 := (front G).inv_step (S G) n c log st h.1
    have h2 := (front G).answer_grows (S G) n c log st
    rw [← answer_eq] at h1 h2
    exact leaves_bind (leaves_and h1 h2) fun r hr =>
      ⟨hr.1, fun a d early he => ⟨(h.2 a d early he).1.trans hr.2, (h.2 a d early he).2⟩⟩
  · simp only [sideAnswer, pure_eq, serve_ret]
    show SideInv G n _ st
    split
    · refine ⟨h.1, fun a' d' early he => ?_⟩
      rcases List.mem_cons.1 he with e | he
      · cases e; exact ⟨List.suffix_rfl, ‹_›⟩
      · exact h.2 _ _ _ he
    · exact h

theorem side_client : SideClient := by
  intro G n ι α A hL
  let xs (r : (Header × α) × Record ι) : List (Bytes × Bytes) := hd r.1.1 :: r.2.1.flatMap (·.1.inputs)
  let B (r : (Header × α) × Record ι) : Prop :=
    ¬ ∀ x ∈ xs r, ∀ y ∈ xs r, (S G).hash x.1 x.2 = (S G).hash y.1 y.2 → x = y
  have inv := leaves_serve₂ (I := SideInv G n) (side_step G n) A ([], []) ([], [])
    ⟨(front G).inv_nil n, by simp⟩
  have h := union_bound (S G) n (sideRun G A) (fun r => Tested G r.1.1 r.2.2 ∧ Off G r.2.1 r.1.1) B
    (leaves_mono inv fun r hr ⟨⟨a, early, ht, hc⟩, off⟩ => by
      by_contra hn
      push Not at hn
      have apart : ∀ x ∈ xs r.1, ∀ y ∈ xs r.1, (S G).hash x.1 x.2 = (S G).hash y.1 y.2 → x = y := hn.2
      obtain ⟨he, hh⟩ := hr.2 _ _ _ ht
      obtain ⟨h', e, htr, hm⟩ := trusted_of_held hh hc
      have hm' : hd h' ∈ hashed r.1.2.1 := by
        obtain ⟨x, hx, hi⟩ := List.mem_flatMap.1 hm
        exact List.mem_flatMap.2 ⟨x, he.subset hx, hi⟩
      have : h' = r.1.1.1 := Header.input_inj (congrArg Prod.snd
        (apart _ (List.mem_cons_of_mem _ hm') _ List.mem_cons_self e))
      subst this
      exact Once.not_off hr.1.sound (clean_of_inv hr.1 hn.1)
        (fun x hx y hy => apart x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hL ⟨early, he, htr⟩ off)
  have h2 := coll_ge (S G) (sidePlay G n A) xs
  have e1 : ∀ P : (Header × α) × Record ι → Prop, (ex (sidePlay G n A) fun a => ind (P a)) =
      ex ((sideRun G A).serve (store (S G) n) ([], [])) fun r => ind (P r.1) := fun P => ex_bind _ _ _
  rw [chance_map, e1]
  refine (real_of_le h (fun _ => wins_ne_top _ _) (ex_ind_ne_top _ _)).trans (add_le_add ?_ ?_)
  · exact Finset.sum_le_sum fun i _ => (euf_eq _ _).ge
  · rw [← e1 B]
    exact h2

end Consensus
