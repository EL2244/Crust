import NistP.Small.Check.Values
import NistP.Small.Way
import NistP.Kernel.FlatSound
import Isa.Sym.RelSound
/-! # The values of the nodes that do not depend on the inputs -/
namespace NistP.Small.Values
open Isa Isa.Sym
variable {F : Calls} {σ : Nat → W} {t : Trie W} {call : Nat → List W → Option (List W)}

def Agree (σ : Nat → W) (t : Trie W) : Prop := ∀ j v, t.get j = some v → σ j = v

theorem known_eval (h : Agree σ t) : ∀ {l}, known t l = true → ∀ a ∈ l, a.eval (at' t) = a.eval σ
  | [], _ => nofun
  | .c _ :: _, k => List.forall_mem_cons.2 ⟨rfl, known_eval h k⟩
  | .n i :: _, k => by
    cases e : t.get i <;> simp only [known, e, Option.isSome_none, Option.isSome_some, cond_false, cond_true, reduceCtorEq] at k
    exact List.forall_mem_cons.2 ⟨by simp [Atom.eval, at', e, h i _ e], known_eval h k⟩
theorem Agree.put (h : Agree σ t) {i v} (e : σ i = v) : Agree σ (put t i v) := fun j w k => by
  rw [Values.put, Kernel.Flat.force_eq, Trie.get_set] at k
  split at k
  · cases k; subst_vars; simp
  · exact h j w k
theorem Agree.putAll : ∀ {k t i r}, Agree σ t → (∀ j < k, σ (i + j) = List.getD r j 0) → Agree σ (putAll t i k r)
  | 0, _, _, _, h, _ => h
  | k + 1, _, i, r, h, e => Agree.putAll (k := k) (i := i.succ) (r := r.tail) (h.put (i := i) (v := r.headD 0) ((e 0 k.succ_pos).trans (by cases r <;> rfl))) fun j hj => by
    rw [show i.succ + j = i + (j + 1) by omega, e _ (by omega)]; cases r <;> simp
theorem Agree.through (c : ∀ f x r, call f x = some r → F.fn f x = r) (h : Agree σ t) {i s} (S : Stmt.Sat F σ i s) : Agree σ (through call t i s) := by
  unfold Values.through
  cases k : known t s.atoms
  · exact h
  have a := known_eval h k
  cases s <;> simp only [cond_true, Stmt.atoms, List.forall_mem_cons] at a ⊢
  · exact h.put (by rw [a.1, a.2.1, a.2.2.1]; exact S)
  · exact h.put (S.trans (congrArg _ (catNat_eq _ fun s hs => (a _ (List.mem_map_of_mem hs)).symm)))
  · refine h.put (S.trans ?_)
    rw [a.1, List.getD_eq_getElem?_getD]
    rename_i x l
    cases e : l[(x.eval σ).toNat]?
    · rfl
    · exact (a.2 _ (List.mem_of_getElem? e)).symm
  · split
    · rename_i e; rw [List.map_congr_left a] at e; exact h.putAll fun j hj => c _ _ _ e ▸ S j hj
    · exact h
  · exact h
theorem Agree.body (c : ∀ f x r, call f x = some r → F.fn f x = r) : ∀ {l i t}, Agree σ t → Sat F σ i l → Agree σ (body call l i t)
  | [], _, _, h, _ => h
  | _ :: l, _, _, h, S => Agree.body c (l := l) (h.through c S.1) S.2

theorem run_sound {T} (I : Word.Inlines F T) (w : T.all (fun g => wfBody g.nIn g.body) = true) : ∀ d f x r, run T d f x = some r → F.fn f x = r
  | d + 1, f, x, r, e => by
    obtain ⟨g, eg, e⟩ := Option.bind_eq_some_iff.1 e
    have A : Agree (g.nodes F.fn x) _ := Agree.body (run_sound I w d) (Agree.putAll (t := .nil) (i := 0) (k := g.nIn) (r := x) (by simp [Agree]) fun j hj => by rw [Nat.zero_add, Fn.nodes_in F g x j hj])
      (g.nodes_sat F x (have := Trie.all_get w eg; this))
    simp only [Bool.cond_eq_ite] at e
    split at e <;> cases e
    rw [I f g eg, Fn.eval]
    exact (List.map_congr_left (known_eval A ‹_›)).symm

theorem gives_sound {T r n l v} (I : Word.Inlines F T) (w : T.all (fun g => wfBody g.nIn g.body) = true) (S : Sats F σ r) (h : gives T r n l v = true) : l.map (·.eval σ) = v := by
  obtain ⟨s, e, h⟩ := (Option.any_eq_true ..).1 h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  suffices ∀ n r t, Sats F σ r → Agree σ t → Isa.Kernel.iter (advance T) n (r, t) = some s → Agree σ s.2 from
    (List.map_congr_left (known_eval (this n r _ S (by simp [Agree]) e) h.1)).symm.trans h.2
  intro n
  induction n with
  | zero => intro _ _ _ a e; cases e; exact a
  | succ n ih =>
    rintro (_ | ⟨x, r⟩) t S a e
    · cases e
    · exact ih r _ (fun y hy => S y (.tail _ hy)) (a.through (run_sound I w 9) (S x (.head _))) e

end NistP.Small.Values
