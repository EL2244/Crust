import NistP.Arith.Net
import NistP.Arith.Link
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
/-! # Soundness of `Net.check` -/
namespace NistP.Arith
open Isa Isa.Sym

/-- `f` maps words in the ranges of `i` to words in the ranges of `o`, and the residues are related by `R`. -/
def Meets (m : Nat) (i o : Side) (f : List W → List W) (R : List (ZMod m) → List (ZMod m) → Prop) : Prop :=
  ∀ x, i.InRange x → o.InRange (f x) ∧ R (i.res m x) (o.res m (f x))

theorem Refines.meets {m i o f P g} (h : Refines m i o f P g) : Meets m i o f (fun a b => b = g a) :=
  fun x hx => (h x hx).2

theorem Meets.mono {m i o f} {R S : List (ZMod m) → List (ZMod m) → Prop} (h : Meets m i o f R)
    (hi : ∀ a b, a.length = i.elems.length → b.length = o.elems.length → R a b → S a b) : Meets m i o f S :=
  fun x hx => ⟨(h x hx).1, hi _ _ (Side.length_res ..) (Side.length_res ..) (h x hx).2⟩

namespace Net

def linSum {m : Nat} (v : Nat → ZMod m) : List (Nat × Int) → ZMod m
  | [] => 0
  | (i, c) :: r => (c : ZMod m) * v i + linSum v r

def Lin.eval {m : Nat} (v : Nat → ZMod m) (l : Lin) : ZMod m := linSum v l.terms + l.c

@[simp] theorem Lin.eval_var {m : Nat} (v : Nat → ZMod m) (i : Nat) : (Lin.var i).eval v = v i := by
  simp [Lin.eval, Lin.var, linSum]

def FStep.Holds {m : Nat} (R : Nat → List (ZMod m) → List (ZMod m) → Prop) (v : Nat → ZMod m) (s : FStep) : Prop :=
  R s.id (s.args.map (·.eval v)) ((List.range' s.base s.n).map v)

variable {σ : Nat → W}

def RngOk (σ : Nat → W) (t : Trie Rng) : Prop := ∀ k, dec (rngOf t k).lo (σ k) ≤ (rngOf t k).hi

structure Inv (σ : Nat → W) (s : St) : Prop where
  rng : RngOk σ s.rng
  rels : ∀ e ∈ s.rels, e.2.lo ≤ e.1.val σ ∧ e.1.val σ ≤ e.2.hi
  dvds : ∀ e ∈ s.dvds, e.2 ∣ e.1.val σ
  sums : ∀ e ∈ s.sums, e.2.lo ≤ e.1.val σ ∧ e.1.val σ ≤ e.2.hi

theorem le_dec (lo : Int) (w : W) : lo ≤ dec lo w := by unfold dec; omega

theorem dec_eq {lo lo' hi : Int} {w : W} (h : dec lo w ≤ hi) (h1 : lo' ≤ lo) (h2 : hi < lo' + 2 ^ 64) :
    dec lo' w = dec lo w := by unfold dec at *; omega

theorem getD_map (at' : List Atom) (j : Nat) : (at'.map (·.eval σ)).getD j 0 = (at'.getD j (.c 0)).eval σ := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases at'[j]? <;> rfl

theorem toNF_val {t at' rs} (ht : RngOk (vext σ) t) : ∀ {e : Fe} {a}, toNF t at' rs e = some a →
    a.val (vext σ) = e.val rs (at'.map (·.eval σ))
  | [], a, h => by cases h; rfl
  | (j, w) :: r, a, h => by
    unfold toNF at h
    split at h
    · cases h
    · rename_i b hb
      have ih := toNF_val ht hb
      rw [Fe.val, ← ih, Ranges.int]
      split at h
      · cases h
      · rename_i v hv; cases h; rw [listAt_eval hv]; simp only [NF.val, Atom.eval]; ring
      · rename_i k hk
        split at h
        · rename_i hc; cases h
          rw [listAt_eval hk]; simp only [NF.val, termsVal, Atom.eval]
          rw [dec_eq (ht k) hc.1 hc.2]; ring
        · cases h

theorem toNFs_val {t at' rs} (ht : RngOk (vext σ) t) : ∀ {e : List Fe} {l}, toNFs t at' rs e = some l →
    l.map (·.val (vext σ)) = e.map (·.val rs (at'.map (·.eval σ)))
  | [], a, h => by cases h; rfl
  | e :: r, a, h => by
    unfold toNFs at h
    split at h
    · rename_i b l hb hl; cases h
      simp [toNF_val ht hb, toNFs_val ht hl]
    · cases h

theorem toRE_val {t at' rs} (ht : RngOk (vext σ) t) : ∀ {e : Expr} {a}, toRE t at' rs e = some a →
    a.val (vext σ) = relVal (rs.int (at'.map (·.eval σ))) e := by
  intro e
  induction e with
  | var j =>
    intro a h; obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [RE.val, toNF_val ht hx, Fe.val, relVal]
  | const c => intro a h; cases h; simp [RE.val, NF.val, termsVal, relVal]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    intro r h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [RE.val, RE.scale, NF.val, termsVal, relVal, iha hx, ihb hy, sub_eq_add_neg]
  | neg a iha | smul c a iha | sq a iha =>
    intro r h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [RE.val, RE.scale, NF.val, termsVal, relVal, iha hx]

theorem learnRels_ok {t at' rs} (ht : RngOk (vext σ) t) : ∀ {l : List (Expr × Rng)},
    (∀ e ∈ l, e.2.lo ≤ relVal (rs.int (at'.map (·.eval σ))) e.1 ∧ relVal (rs.int (at'.map (·.eval σ))) e.1 ≤ e.2.hi) →
    ∀ e ∈ learnRels t at' rs l, e.2.lo ≤ e.1.val (vext σ) ∧ e.1.val (vext σ) ≤ e.2.hi
  | [], _ => by simp [learnRels]
  | (e, r) :: l, h => by
    unfold learnRels
    have ih := learnRels_ok ht fun e he => h e (List.mem_cons_of_mem _ he)
    split
    · rename_i a ha
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [toRE_val ht ha]; exact h _ (List.mem_cons_self ..)
      · exact ih x hx
    · exact ih

theorem learnDvds_ok {t at' rs} (ht : RngOk (vext σ) t) : ∀ {l : List (Expr × Int)},
    (∀ e ∈ l, e.2 ∣ relVal (rs.int (at'.map (·.eval σ))) e.1) → ∀ e ∈ learnDvds t at' rs l, e.2 ∣ e.1.val (vext σ)
  | [], _ => by simp [learnDvds]
  | (e, r) :: l, h => by
    unfold learnDvds
    have ih := learnDvds_ok ht fun e he => h e (List.mem_cons_of_mem _ he)
    split
    · rename_i a ha
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [toRE_val ht ha]; exact h _ (List.mem_cons_self ..)
      · exact ih x hx
    · exact ih

theorem const?_val {a : RE} {c} (h : a.const? = some c) : a.val σ = c := by
  unfold RE.const? at h
  split at h
  · cases h; simp [RE.val, NF.val, termsVal]
  · cases h

theorem addTerm_val (k lo w) : ∀ l, termsVal σ (addTerm k lo w l) = termsVal σ l + w * dec lo (σ k)
  | [] => by simp [addTerm, termsVal]
  | (k', lo', w') :: r => by
    unfold addTerm
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp only [termsVal]; ring
    · simp only [termsVal, addTerm_val k lo w r]; ring

theorem addTerms_val (c) : ∀ l acc, termsVal σ (addTerms c l acc) = termsVal σ acc + c * termsVal σ l
  | [], acc => by simp [addTerms, termsVal]
  | (k, lo, w) :: r, acc => by simp only [addTerms, addTerms_val c r, addTerm_val, termsVal]; ring

def Agree {m : Nat} (σ : Nat → W) (vars : List NF) (v : Nat → ZMod m) : Prop :=
  ∀ i b, vars[i]? = some b → v i = (b.val σ : Int)

theorem subLin_val {m : Nat} {vars} {v : Nat → ZMod m} (hv : Agree σ vars v) : ∀ {l a d}, subLin vars l a = some d →
    ((d.val σ : Int) : ZMod m) = (a.val σ : Int) - linSum v l
  | [], a, d, h => by cases h; simp [linSum]
  | (i, c) :: r, a, d, h => by
    unfold subLin at h
    split at h
    · cases h
    · rename_i b hb
      rw [subLin_val hv h, linSum, hv i b hb]
      simp only [NF.val, addTerms_val]; push_cast; ring

theorem terms_zero {m : Nat} : ∀ {l : List (Nat × Int × Int)}, l.all (·.2.2 % m == 0) = true →
    ((termsVal σ l : Int) : ZMod m) = 0
  | [], _ => by simp [termsVal]
  | (k, lo, w) :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have : ((w : Int) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero h.1)
    simp only [termsVal]; push_cast
    rw [this, terms_zero h.2]; simp

theorem isLin_val {m : Nat} {vars} {v : Nat → ZMod m} (hv : Agree σ vars v) {a l} (h : isLin m vars a l = true) :
    ((a.val σ : Int) : ZMod m) = l.eval v := by
  unfold isLin at h
  split at h
  · cases h
  · rename_i d hd
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have e := subLin_val hv hd
    have hc : ((d.c : Int) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero h.1)
    simp only [NF.val, addTerms_val, termsVal] at e ⊢
    push_cast at e ⊢
    rw [terms_zero h.2, hc] at e
    rw [Lin.eval]; linear_combination -e

theorem areLin_val {m : Nat} {vars} {v : Nat → ZMod m} (hv : Agree σ vars v) : ∀ {a : List NF} {l : List Lin},
    areLin m vars a l = true → (a.map (·.val σ)).map (Int.cast : Int → ZMod m) = l.map (·.eval v)
  | [], [], _ => rfl
  | a :: r, l :: s, h => by
    simp only [areLin, Bool.and_eq_true] at h
    simp only [List.map_cons, isLin_val hv h.1, areLin_val hv h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem hull_val {t} (ht : RngOk σ t) : ∀ {l a b}, hull t l = some (a, b) → a ≤ termsVal σ l ∧ termsVal σ l ≤ b
  | [], a, b, h => by cases h; simp [termsVal]
  | (k, lo, w) :: r, a, b, h => by
    unfold hull at h
    split at h
    · cases h
    · rename_i a' b' hr
      have ih := hull_val ht hr
      split at h
      · rename_i hl
        have h1 := le_dec lo (σ k)
        have h2 := ht k
        rw [← hl] at h2
        simp only [termsVal]
        split at h <;> cases h <;> constructor <;> nlinarith
      · cases h

theorem need_sound {m : Nat} {s d at' args} {v : Nat → ZMod m} (hs : Inv (vext σ) s) (hv : Agree (vext σ) s.vars v)
    (h : need m s d at' args = true) :
    d.InRange (at'.map (·.eval σ)) ∧ d.res m (at'.map (·.eval σ)) = args.map (·.eval v) := by
  simp only [need, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, hr⟩, hd⟩, h3⟩ := h
  refine ⟨⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩, ?_⟩
  · have := h1 e he
    unfold wordOk at this
    rw [Ranges.int]
    split at this
    · cases this
    · rename_i w hw; rw [listAt_eval hw]; simpa [Atom.eval] using this
    · rename_i k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      rw [listAt_eval hk, Atom.eval, dec_eq (hs.rng k) this.1.1 this.2]
      exact (hs.rng k).trans this.1.2
  · have := h2 e he
    split at this
    · rename_i a ha
      rw [← toNF_val hs.rng ha]
      simp only [sumOk, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with ⟨x, hx, ⟨rfl, h4⟩, h5⟩ | this
      · have := hs.sums x hx; omega
      · split at this
        · rename_i lo hi hh
          have := hull_val hs.rng hh
          simp only [Bool.and_eq_true, decide_eq_true_eq, NF.val] at *; omega
        · cases this
    · cases this
  · have := hr e he
    split at this
    · rename_i a ha
      rw [← toRE_val hs.rng ha]
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      obtain ⟨x, hx, ⟨rfl, h4⟩, h5⟩ := this
      have := hs.rels x hx; omega
    · cases this
  · have := hd e he
    split at this
    · rename_i a ha
      rw [← toRE_val hs.rng ha]
      simp only [dvdOk, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at this
      rcases this with ⟨x, hx, rfl, h4⟩ | ⟨c, hc, h4⟩
      · exact (Int.dvd_of_emod_eq_zero h4).trans (hs.dvds x hx)
      · rw [const?_val hc]; exact Int.dvd_of_emod_eq_zero h4
    · cases this
  · split at h3
    · rename_i l hl
      rw [Side.res, Side.vals, ← toNFs_val hs.rng hl]; exact areLin_val hv h3
    · cases h3

theorem learnWords_ok {at' : List Atom} {rs : Ranges} : ∀ {l : Ranges} {t}, RngOk (vext σ) t →
    (∀ e ∈ l, rs.int (at'.map (·.eval σ)) e.1 ≤ (rs.get e.1).hi) → RngOk (vext σ) (learnWords at' rs l t)
  | [], t, ht, _ => ht
  | (j, _) :: r, t, ht, h => by
    unfold learnWords
    have hr := fun e he => h e (List.mem_cons_of_mem _ he)
    split
    · rename_i k hk
      refine learnWords_ok ?_ hr
      split
      · intro k'
        have := h _ (List.mem_cons_self ..)
        rw [Ranges.int, listAt_eval hk] at this
        by_cases e : k' = k
        · subst e; simpa [rngOf, Trie.get_set, Atom.eval] using this
        · have := ht k'; simpa [rngOf, Trie.get_set, e, Ne.symm e] using this
      · exact ht
    · exact learnWords_ok ht hr

theorem learnSums_ok {t at' rs} (ht : RngOk (vext σ) t) : ∀ {l : List (Fe × Rng)},
    (∀ e ∈ l, e.2.lo ≤ e.1.val rs (at'.map (·.eval σ)) ∧ e.1.val rs (at'.map (·.eval σ)) ≤ e.2.hi) →
    ∀ e ∈ learnSums t at' rs l, e.2.lo ≤ e.1.val (vext σ) ∧ e.1.val (vext σ) ≤ e.2.hi
  | [], _ => by simp [learnSums]
  | (e, r) :: l, h => by
    unfold learnSums
    have ih := learnSums_ok ht fun e he => h e (List.mem_cons_of_mem _ he)
    split
    · rename_i a ha
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [toNF_val ht ha]; exact h _ (List.mem_cons_self ..)
      · exact ih x hx
    · exact ih

theorem learn_sound {s s' d at'} (hs : Inv (vext σ) s) (hd : d.InRange (at'.map (·.eval σ))) (h : learn s d at' = some s') :
    Inv (vext σ) s' ∧ ∃ l, s'.vars = s.vars ++ l ∧ l.map (·.val (vext σ)) = d.vals (at'.map (·.eval σ)) := by
  unfold learn at h
  simp only at h
  split at h
  · rename_i l hl; cases h
    have ht := learnWords_ok hs.rng hd.1
    refine ⟨⟨ht, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩, l, rfl, toNFs_val ht hl⟩
    · rcases List.mem_append.1 he with he | he
      · exact learnRels_ok ht hd.2.2.1 e he
      · exact hs.rels e he
    · rcases List.mem_append.1 he with he | he
      · exact learnDvds_ok ht hd.2.2.2 e he
      · exact hs.dvds e he
    rcases List.mem_append.1 he with he | he
    · exact learnSums_ok ht hd.2.1 e he
    · exact hs.sums e he
  · cases h

theorem Agree.left {m : Nat} {a b : List NF} {v : Nat → ZMod m} (h : Agree σ (a ++ b) v) : Agree σ a v :=
  fun i x hx => h i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx)

theorem Agree.right {m : Nat} {a b : List NF} {v : Nat → ZMod m} (h : Agree σ (a ++ b) v) :
    (List.range' a.length b.length).map v = (b.map (·.val σ)).map Int.cast := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range'] at h1
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
  exact h _ _ (by rw [List.getElem?_append_right (by omega)]; simp [h1])

theorem run_prefix {m sides} : ∀ {steps s s'}, run m sides steps s = some s' → ∃ l, s'.vars = s.vars ++ l
  | [], s, s', h => by cases h; exact ⟨[], by simp⟩
  | x :: r, s, s', h => by
    unfold run at h
    split at h
    · cases h
    · split at h
      · split at h
        · rename_i s1 h1
          obtain ⟨l, hl⟩ := run_prefix h
          unfold learn at h1
          simp only at h1
          split at h1
          · cases h1; exact ⟨_, by rw [hl, List.append_assoc]⟩
          · cases h1
        · cases h
      · cases h

theorem run_sound {m : Nat} {sides} {G : Nat → List W → List W} {R} {v : Nat → ZMod m}
    (hm : ∀ id i o, sides[id]? = some (i, o) → Meets m i o (G id) (R id)) :
    ∀ {steps s s'}, (∀ x ∈ steps, x.outs.map (·.eval σ) = G x.f.id (x.ins.map (·.eval σ))) → Inv (vext σ) s →
      run m sides steps s = some s' → Agree (vext σ) s'.vars v → Inv (vext σ) s' ∧ ∀ x ∈ steps, x.f.Holds R v
  | [], s, s', _, hs, h, _ => by cases h; exact ⟨hs, by simp⟩
  | x :: r, s, s', hx, hs, h, hv => by
    unfold run at h
    split at h
    · cases h
    · rename_i i o hi
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        split at h
        · rename_i s1 h1
          obtain ⟨l', hl'⟩ := run_prefix h
          have hv1 : Agree (vext σ) s1.vars v := (hl' ▸ hv).left
          obtain ⟨l0, hl0⟩ : ∃ l, s1.vars = s.vars ++ l := by
            unfold learn at h1; simp only at h1
            split at h1
            · cases h1; exact ⟨_, rfl⟩
            · cases h1
          obtain ⟨n1, n2⟩ := need_sound hs (hl0 ▸ hv1).left hc.1.1
          obtain ⟨m1, m2⟩ := hm _ i o hi _ n1
          rw [← hx x (List.mem_cons_self ..)] at m1 m2
          obtain ⟨hs1, l, hl, hl2⟩ := learn_sound hs m1 h1
          obtain ⟨a, b⟩ := run_sound hm (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hs1 h hv
          refine ⟨a, fun y hy => ?_⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · have hlen : l.length = o.elems.length := by simpa [Side.vals] using congrArg List.length hl2
            have hv2 : Agree (vext σ) (s.vars ++ l) v := by rw [← hl]; exact hv1
            rw [FStep.Holds, ← n2, hc.1.2, hc.2, ← hlen, hv2.right, hl2]; exact m2
          · exact b y hy
        · cases h
      · cases h

/-- STATUS: if `Net.check` accepts a sequence of stages, each of which meets its relation on residues, then the
results lie in their ranges and there are residues for all intermediate elements that satisfy every stage's relation. -/
theorem check_sound {m : Nat} {sides i o ins outs steps res} {G : Nat → List W → List W}
    {R : Nat → List (ZMod m) → List (ZMod m) → Prop} (h : check m sides i o ins outs steps res = true)
    (hm : ∀ id i o, sides[id]? = some (i, o) → Meets m i o (G id) (R id))
    (hx : ∀ x ∈ steps, x.outs.map (·.eval σ) = G x.f.id (x.ins.map (·.eval σ)))
    (hi : i.InRange (ins.map (·.eval σ))) :
    o.InRange (outs.map (·.eval σ)) ∧ ∃ v : Nat → ZMod m,
      i.res m (ins.map (·.eval σ)) = (List.range i.elems.length).map v ∧
      (∀ x ∈ steps.map (·.f), x.Holds R v) ∧ o.res m (outs.map (·.eval σ)) = res.map (·.eval v) := by
  unfold check at h
  split at h
  · cases h
  · rename_i s0 h0
    split at h
    · cases h
    · rename_i s hs
      have i0 : Inv (vext σ) ⟨Trie.empty, [], [], [], []⟩ := ⟨fun k => by
        have := (vext σ k).isLt
        simp only [rngOf, Trie.get_empty, Option.getD_none, Rng.full, dec]; omega, by simp, by simp, by simp⟩
      obtain ⟨i1, l, hl, hl2⟩ := learn_sound i0 hi h0
      let v : Nat → ZMod m := fun k => (((s.vars[k]?).getD default).val (vext σ) : Int)
      have hv : Agree (vext σ) s.vars v := fun k b hb => by simp [v, hb]
      obtain ⟨i2, hh⟩ := run_sound hm hx i1 hs hv
      obtain ⟨n1, n2⟩ := need_sound i2 hv h
      refine ⟨n1, v, ?_, by simpa using hh, n2⟩
      obtain ⟨l', hl'⟩ := run_prefix hs
      have hv0 : Agree (vext σ) (([] : List NF) ++ l) v := by
        have := (hl' ▸ hv).left; rwa [hl] at this
      have hlen : l.length = i.elems.length := by simpa [Side.vals] using congrArg List.length hl2
      rw [Side.res, ← hl2, ← hv0.right, ← hlen, List.range_eq_range']; rfl

theorem feVal_congr {n rs} {x y : List W} (h : ∀ j, j < n → x.getD j 0 = y.getD j 0) :
    ∀ {e : Fe}, e.all (·.1 % vbase < n) = true → e.val rs x = e.val rs y
  | [], _ => rfl
  | (j, w) :: r, he => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at he
    simp only [Fe.val, Ranges.int, vword_congr (h _ he.1), feVal_congr h he.2]

theorem relVal_congr {n} {f g : Nat → Int} (h : ∀ j, j % vbase < n → f j = g j) :
    ∀ {e : Expr}, exprBelow n e = true → relVal f e = relVal g e := by
  intro e
  induction e with
  | var j => intro he; exact h j (by simpa [exprBelow] using he)
  | const c => intro _; rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    intro he; simp only [exprBelow, Bool.and_eq_true] at he; simp only [relVal, iha he.1, ihb he.2]
  | neg a iha | smul c a iha | sq a iha => intro he; simp only [relVal, iha he]

theorem side_congr {n} {d : Side} (hd : sideBelow n d = true) {x y : List W}
    (h : ∀ j, j < n → x.getD j 0 = y.getD j 0) (m : Nat) : (d.InRange x → d.InRange y) ∧ d.res m x = d.res m y := by
  simp only [sideBelow, Bool.and_eq_true, List.all_eq_true (l := d.words), List.all_eq_true (l := d.sums),
    List.all_eq_true (l := d.elems), List.all_eq_true (l := d.rels), List.all_eq_true (l := d.dvds), decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hd
  have hi : ∀ j, j % vbase < n → d.words.int x j = d.words.int y j := fun j hj => by
    simp only [Ranges.int, vword_congr (h _ hj)]
  refine ⟨fun ⟨a, b, c, c'⟩ => ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩, ?_⟩
  · rw [← hi _ (h1 e he)]; exact a e he
  · rw [← feVal_congr h (h2 e he)]; exact b e he
  · rw [← relVal_congr hi (h4 e he)]; exact c e he
  · rw [← relVal_congr hi (h5 e he)]; exact c' e he
  · simp only [Side.res, Side.vals]
    congr 1
    exact List.map_congr_left fun e he => feVal_congr h (h3 e he)

def pad (n : Nat) (x : List W) : List W := (List.range n).map (x.getD · 0)

theorem pad_getD {n j} (h : j < n) (x : List W) : x.getD j 0 = (pad n x).getD j 0 := by
  simp [pad, List.getD_eq_getElem?_getD, h]

theorem appSteps_sound {F : Calls} {lens} : ∀ {body i fs steps}, appSteps lens i body fs = some steps → Sat F σ i body →
    steps.map (·.f) = fs ∧
      ∀ x ∈ steps, x.outs.map (·.eval σ) = pad (lens.getD x.f.id 0) (F.fn x.f.id (x.ins.map (·.eval σ)))
  | [], i, [], steps, h, _ => by cases h; simp
  | [], i, _ :: _, steps, h, _ => by cases h
  | s :: r, i, fs, steps, h, hs => by
    cases s with
    | app f args k =>
      unfold appSteps at h
      split at h
      · cases h
      · rename_i x fs
        split at h
        · rename_i hc
          obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨a, b⟩ := appSteps_sound hl hs.2
          refine ⟨by simp [a], fun y hy => ?_⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · simp only [hc.1, hc.2, pad, List.map_map]
            exact List.map_congr_left fun j hj => hs.1 j (List.mem_range.1 hj)
          · exact b y hy
        · cases h
    | op o a b c => exact appSteps_sound (by simpa [appSteps] using h) hs.2
    | cat l => exact appSteps_sound (by simpa [appSteps] using h) hs.2
    | sel x l => exact appSteps_sound (by simpa [appSteps] using h) hs.2
    | assert a => exact appSteps_sound (by simpa [appSteps] using h) hs.2

theorem sidesBelow_get : ∀ {sides lens}, sidesBelow sides lens = true → ∀ {id i o}, sides[id]? = some (i, o) →
    sideBelow (lens.getD id 0) o = true
  | [], _, _, _, _, _, h => by simp at h
  | d :: r, l, hb, id, i, o, h => by
    simp only [sidesBelow, Bool.and_eq_true] at hb
    cases id with
    | zero => simp at h; subst h; cases l <;> simpa using hb.1
    | succ id =>
      have := sidesBelow_get hb.2 (id := id) (by simpa using h)
      cases l <;> simpa using this

/-- The relation that a sequence of steps defines. -/
def Rel {m : Nat} (R : Nat → List (ZMod m) → List (ZMod m) → Prop) (fs : List FStep) (res : List Lin)
    (a b : List (ZMod m)) : Prop :=
  ∃ v : Nat → ZMod m, a = (List.range a.length).map v ∧ (∀ x ∈ fs, x.Holds R v) ∧ b = res.map (·.eval v)

/-- STATUS: a word function whose calls pass `checkFn`, each callee meeting its relation on residues, meets the
relation that the sequence of calls defines. -/
theorem checkFn_sound {m : Nat} {sides lens i o g fs res} {F : Calls}
    {R : Nat → List (ZMod m) → List (ZMod m) → Prop} (h : checkFn m sides lens i o g fs res = true)
    (hm : ∀ id i o, sides[id]? = some (i, o) → Meets m i o (F.fn id) (R id)) :
    Meets m i o (g.eval F) (Rel R fs res) := by
  simp only [checkFn, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hw, hi⟩, hb⟩, h⟩ := h
  split at h
  · rename_i steps hs
    intro x hx
    obtain ⟨e, hst⟩ := appSteps_sound hs (g.nodes_sat F x hw)
    have hin := side_congr hi (x := x) (y := ((List.range g.nIn).map Atom.n).map (·.eval (g.nodes F.fn x))) (fun j hj => by
      simp [List.getD_eq_getElem?_getD, hj, Atom.eval, g.nodes_in F x j hj]) m
    obtain ⟨a, v, b, c, d⟩ := check_sound (G := fun id y => pad (lens.getD id 0) (F.fn id y)) (R := R) h
      (fun id i o hio y hy => by
        have := side_congr (sidesBelow_get hb hio) (fun j hj => pad_getD hj (F.fn id y)) m
        exact ⟨this.1 (hm id i o hio y hy).1, this.2 ▸ (hm id i o hio y hy).2⟩) hst (hin.1 hx)
    exact ⟨a, v, by rw [Side.length_res, hin.2]; exact b, e ▸ c, d⟩
  · cases h

end Net
end NistP.Arith
