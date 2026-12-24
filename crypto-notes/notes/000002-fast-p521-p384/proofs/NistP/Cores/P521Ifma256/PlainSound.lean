import NistP.Kernel.EitherSound
import NistP.Cores.P521Ifma256.Plain
import NistP.Word.OutlineSound
import NistP.Word.NormSound
/-! # Soundness of `plain` -/
namespace NistP.Cores.P521Ifma256
open Isa Isa.Sym NistP.Word Std

theorem callsAt_sat {F : Calls} {σ base} : ∀ (r : List (Nat × List Atom × List Atom)) (t : Trie Stmt),
    (∀ s ∈ r, s.2.2.map (·.eval σ) = F.fn (base + s.1) (s.2.1.map (·.eval σ))) →
    (∀ x s, t.get x = some s → s.Sat F σ x) → ∀ x s, (callsAt base r t).get x = some s → s.Sat F σ x
  | [], _, _, h => h
  | (id, ins, outs) :: r, t, hr, h => by
    have hr' := fun s hs => hr s (List.mem_cons_of_mem _ hs)
    unfold callsAt
    split
    · rename_i e; cases e
    · rename_i e
      cases e
      refine callsAt_sat r _ hr' fun x s e => ?_
      rw [Trie.get_set] at e
      split at e
      · cases e; subst x
        intro j hj
        obtain rfl : j = 0 := by omega
        have := hr _ (List.mem_cons_self ..)
        simp only [List.map_cons, List.map_nil] at this
        rw [← this]; rfl
      · exact h x s e
    · rename_i e; cases e; exact callsAt_sat r _ hr' h

def replaced (t : Trie Stmt) : List Stmt → Nat → List Stmt
  | [], _ => []
  | s :: r, i =>
    (match t.get i with
     | some s' => bif Nat.beq s.width s'.width then s' else s
     | none => s) :: replaced t r (i + s.width)

theorem replaceBody_eq (t : Trie Stmt) : ∀ (l : List Stmt) (i : Nat) (acc : List Stmt),
    replaceBody t l i acc = acc.reverse ++ replaced t l i
  | [], _, _ => by simp [replaceBody, replaced]
  | s :: r, i, acc => by
    unfold replaceBody replaced
    cases t.get i <;> simp [replaceBody_eq t r]

theorem replaced_sat {F : Calls} {σ t} (h : ∀ x s, Trie.get t x = some s → Stmt.Sat F σ x s) :
    ∀ (l : List Stmt) (i : Nat), Sat F σ i l → Sat F σ i (replaced t l i)
  | [], _, _ => trivial
  | s :: r, i, hs => by
    have ih := replaced_sat h r _ hs.2
    unfold replaced
    split
    · rename_i s' e
      cases w : Nat.beq s.width s'.width
      · exact ⟨hs.1, ih⟩
      · exact ⟨h _ _ e, Nat.eq_of_beq_eq_true w ▸ ih⟩
    · exact ⟨hs.1, ih⟩

/-- STATUS: replacing occurrences of small functions by calls of equal functions does not change a word function. -/
theorem abstractAt_sound {F : Calls} {g g' : Fn} {hs base l} (e : abstractAt g hs base l = some g')
    (hf : ∀ id u, hs[id]? = some u → ∀ x, F.fn (base + id) x = u.eval F x) (x : List W) :
    g'.eval F x = g.eval F x := by
  unfold abstractAt at e
  split at e
  · cases e
  rename_i r hr
  dsimp only at e
  cases hb : (g.wf && Fn.wf ⟨g.nIn, replaceBody (callsAt base r .nil) g.body g.nIn [], g.outs⟩) <;> rw [hb] at e
  · cases e
  cases e
  simp only [Bool.and_eq_true] at hb
  have w : wfBody g.nIn g.body = true := by have := hb.1; simp only [Fn.wf, Bool.and_eq_true] at this; exact this.1
  have s := g.nodes_sat F x w
  have c := callsAt_sat (base := base) r .nil (fun t ht => by
    obtain ⟨u, hu, e⟩ := sitesOf_sound hr s t ht
    rw [hf _ u hu, e]) (fun _ _ h => by simp at h)
  have s' := replaced_sat c _ _ s
  rw [show replaced (callsAt base r .nil) g.body g.nIn = replaceBody (callsAt base r .nil) g.body g.nIn [] by
    simp [replaceBody_eq]] at s'
  have key := Fn.eval_of_sat _ hb.2 s'
  refine Eq.trans ?_ key
  simp only [Fn.eval, Fn.nodes]
  have : (List.range g.nIn).map (((List.range g.nIn).map (g.nodes F.fn x)).getD · 0) = (List.range g.nIn).map (x.getD · 0) := by
    apply List.map_congr_left
    intro i hi
    have hi : i < g.nIn := by simpa using hi
    simp [hi, g.nodes_in F x i hi]
  simp only [Fn.nodes] at this
  rw [this]

theorem plainTable_get : ∀ (l : List Pattern) (base i : Nat) (f : Fn), (plainTable base l).get i = some f →
    base ≤ i ∧ ∃ p, l[i - base]? = some p ∧ p.h' = f
  | [], _, _, _, h => by simp [plainTable] at h
  | p :: r, base, i, f, h => by
    rw [plainTable, Trie.get_set] at h
    split at h
    · cases h; subst i; exact ⟨Nat.le_refl _, p, by simp, rfl⟩
    · obtain ⟨h1, q, h2, h3⟩ := plainTable_get r _ _ _ h
      refine ⟨by omega, q, ?_, h3⟩
      rw [show i - base = i - (base + 1) + 1 by omega]; exact h2

theorem eval_below {F G : Calls} {k : Nat} {f : Fn} (h : callsBelow k f.body = true)
    (e : ∀ g, g < k → F.fn g = G.fn g) (x : List W) : f.eval F x = f.eval G x := by
  simp only [Fn.eval, Fn.nodes, exec_congr e f.body _ h]

theorem lts_zero (a c : W) : Op.eval .lts a 0#64 c = Op.eval .shr a 63 c := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [Op.eval, W.ofBool, BitVec.toInt_eq_toNat_cond]
  by_cases h : 2 * a.toNat < 2 ^ 64
  · have : ¬ ((a.toNat : Int) < 0) := by omega
    simp [h, this, Nat.shiftRight_eq_div_pow]; omega
  · have : (a.toNat : Int) - 18446744073709551616 < 0 := by omega
    simp [h, this, Nat.shiftRight_eq_div_pow]; omega

theorem sign_same (F : Calls) (x : List W) : sign.h.eval F x = sign.h'.eval F x :=
  congrArg (· :: []) (lts_zero (x.getD 0 0) 0)

theorem unsign_same (F : Calls) (f : Fn) (x : List W) : (unsign f).eval F x = f.eval F x := by
  have e : (fun v s => Stmt.exec F.fn v (unsignStmt s)) = Stmt.exec F.fn := by
    funext v s
    unfold unsignStmt
    split
    · simp only [Stmt.exec, Atom.eval, lts_zero]
    · rfl
  simp only [Fn.eval, Fn.nodes, unsign, List.foldl_map, e]

theorem choice_same (F : Calls) (p q r : Bool) (x : List W) : (choice p q r).h.eval F x = (choice p q r).h'.eval F x := by
  have e : (choice p q r).h.eval F x =
      let d := bif p then x.getD 1 0 ^^^ x.getD 2 0 else x.getD 2 0 ^^^ x.getD 1 0
      let w := bif q then d &&& x.getD 0 0 else x.getD 0 0 &&& d
      [bif r then x.getD 2 0 ^^^ w else w ^^^ x.getD 2 0] := by
    cases p <;> cases q <;> cases r <;> rfl
  rw [e]
  show [_] = [Op.eval (.tern 0xca) (x.getD 0 0) (x.getD 1 0) (x.getD 2 0)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [tern_bit _ _ _ _ _ hj]
  cases p <;> cases q <;> cases r <;> simp only [cond, BitVec.getLsbD_and, BitVec.getLsbD_xor] <;>
    cases (x.getD 0 0).getLsbD j <;> cases (x.getD 1 0).getLsbD j <;> cases (x.getD 2 0).getLsbD j <;> decide

theorem Pattern.same {F : Calls} {p : Pattern} (h : (p.isOrAnd || (p.isKnown || _root_.NistP.Word.Lanes.sameEither (unsign p.h) p.h' p.groups)) = true) (x : List W) :
    p.h.eval F x = p.h'.eval F x := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · unfold Pattern.isOrAnd at h
    split at h
    · rename_i v _
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, h.2]
      have s := (orAnd v).h.nodes_sat F x rfl
      have s' := (orAnd v).h'.nodes_sat F x rfl
      have i := (orAnd v).h.nodes_in F x
      have i' := (orAnd v).h'.nodes_in F x
      simp only [Fn.eval]
      generalize (orAnd v).h.nodes F.fn x = σ at s i
      generalize (orAnd v).h'.nodes F.fn x = τ at s' i'
      simp only [orAnd, Sat, Stmt.Sat, Stmt.width, Atom.eval, List.map_cons, List.map_nil, Nat.reduceAdd] at s s' i i' ⊢
      rw [s.1, s'.2.1, s'.1, i 0 (by omega), i 1 (by omega), i' 0 (by omega), i' 1 (by omega)]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [tern_bit _ _ _ _ _ hj]
      simp only [Op.eval, BitVec.getLsbD_and, BitVec.getLsbD_or]
      cases (x.getD 0 0).getLsbD j <;> cases (x.getD 1 0).getLsbD j <;> cases v.getLsbD j <;> decide
    · cases h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [Pattern.isKnown, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, known, List.mem_cons, List.mem_flatMap, List.mem_map] at h
    obtain ⟨k, rfl | ⟨a, -, b, -, c, -, rfl⟩, h1, h2⟩ := h <;> rw [h1, h2]
    · exact sign_same F x
    · exact choice_same F a b c x
  · exact (unsign_same F p.h x).symm.trans (_root_.NistP.Word.Lanes.sameEither_sound h x)

/-- STATUS: the plain form of a word function, with selections in place of permutations and masks, is the same function. -/
theorem plain_sound {F : Calls} {g r : Fn} {base l occs} (e : plain g base l occs = some r) (x : List W) :
    r.eval F x = g.eval F x := by
  unfold plain at e
  cases c : (patternsOk l && l.all (fun p => noCalls p.h && noCalls p.h') && callsBelow base g.body) <;> rw [c] at e
  · cases e
  simp only [Bool.and_eq_true, List.all_eq_true, patternsOk] at c
  obtain ⟨⟨c1, c2⟩, c3⟩ := c
  simp only [Bool.cond_true] at e
  split at e
  · cases e
  rename_i a ha
  split at e
  · cases e
  rename_i r' hr
  cases c4 : callsBelow base r'.body <;> rw [c4] at e <;> cases e
  have low : ∀ i, i < base → F.fn i = (withPlain F base l).fn i := fun i hi => by
    funext x; simp [withPlain, hi]
  have high : ∀ i p, l[i]? = some p → ∀ x, (withPlain F base l).fn (base + i) x = p.h'.eval (withPlain F base l) x :=
    fun i p hp x => by
      have := (c2 p (List.mem_of_getElem? hp)).2
      simp only [withPlain, show ¬ (base + i < base) by omega, ite_false, Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD, hp, Option.getD_some]
      exact eval_below this (fun _ h => by omega) x
  rw [eval_below c4 low, eval_below c3 low, flatten_sound (F := withPlain F base l) ?_ hr, abstractAt_sound ha]
  · intro id u hu x
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    rw [high id p hp, Pattern.same (c1 p (List.mem_of_getElem? hp))]
  · intro i f hf x
    obtain ⟨h1, p, h2, rfl⟩ := plainTable_get _ _ _ _ hf
    have := high _ p h2 x
    rwa [show base + (i - base) = i by omega] at this

end NistP.Cores.P521Ifma256
