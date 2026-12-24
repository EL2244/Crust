import Refine.Pingo.Proof.Plays.Trees
import Refine.Pingo.Proof.Steps.Read
import Refine.Pingo.Proof.Wire
/-! # Reading what was written, and what a read shows -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later Shared)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Prog call sample each Two)
open Common.Threshold (onOracles)
open List (ofFn)
namespace Pl
variable {α β γ : Type}

/-- p reads the value a from the bytes x, whatever follows. -/
def Fwd (p : P β) (a : β) (x : Bytes) : Prop := ∀ r, (p (x ++ r)).run = some (.ok (a, r))
theorem Fwd.next {p : P β} {a x} (h : Fwd p a x) (f : β → P γ) (r : Bytes) : ((p >>= f) (x ++ r)).run = (f a r).run := by
  rw [run_bind, h]; rfl
theorem Fwd.last {p : P β} {a x} (h : Fwd p a x) (f : β → P γ) : ((p >>= f) x).run = (f a []).run := by
  simpa using h.next f []
theorem Fwd.ret (a : β) : Fwd (pure a) a [] := fun _ => rfl
theorem Fwd.seq {p : P β} {f : β → P γ} {a x c y} (h : Fwd p a x) (h' : Fwd (f a) c y) : Fwd (p >>= f) c (x ++ y) := fun r => by
  rw [List.append_assoc, h.next, h']
theorem Fwd.to {p : P β} {a a' x x'} (h : Fwd p a x) (ha : a = a') (hx : x = x') : Fwd p a' x' := ha ▸ hx ▸ h
theorem fwd_take {n x} (h : List.length x = n) : Fwd (take n) x x := fun r => by
  subst h; rw [run_take, if_pos (by simp)]; simp
theorem number_two {k : ℕ} (h : k < 2 ^ 16) : number (two k) = k := by rw [two, number_le]; exact Nat.mod_eq_of_lt h
theorem fwd_num {k : ℕ} (h : k < 2 ^ 16) : Fwd num k (two k) := fun r => by
  rw [num, run_map, fwd_take (two_length k)]; simp [number_two h]
theorem fwd_need {c : Prop} (h : c) (e) : Fwd (need c e) () [] := fun r => by rw [run_need, if_pos h]; rfl
theorem fwd_some (e) (a : β) : Fwd (orElse e (some a)) a [] := fun _ => rfl
theorem fwd_score {o : ℕ} (h : o < 2 ^ 13) : Fwd score' o (two o) :=
  fun r => by rw [score', (fwd_num (k := o) (by omega)).next, run_bind, run_need, if_pos h]; rfl
theorem putF_length (x : F) : (putF x).length = 32 := le_length ..
theorem fwd_element (x : F) : Fwd element' x (putF x) := by
  refine ((fwd_take (putF_length x)).seq (f := fun b => orElse .Malformed (getF b)) (c := x) (y := []) ?_).to rfl (by simp)
  rw [((oneForm [] _).2.2 x (putF_length x)).2 rfl]; exact fwd_some _ _
theorem fwd_signed {w : List ℕ} {v : List ℤ} (hw : ∀ n ∈ w, 1 ≤ n) (hl : v.length = w.length) (hf : ∀ i < w.length, Relation.Fits w[i]! v[i]!) :
    Fwd (signed w) v (putSigned w v) := by
  refine ((fwd_take (putSigned_length w v)).seq (f := fun b => orElse .Malformed (getSigned w b)) (c := v) (y := []) ?_).to rfl (by simp)
  rw [(getSigned_iff w _ v hw).2 ⟨hl, hf, rfl⟩]; exact fwd_some _ _
theorem fwd_mapM (g : α → P β) (a : α → β) (x : α → Bytes) : ∀ l : List α, (∀ i ∈ l, Fwd (g i) (a i) (x i)) →
    Fwd (l.mapM g) (l.map a) (l.flatMap x)
  | [], _ => Fwd.ret _
  | i :: l, h => by
    rw [List.mapM_cons]
    intro r
    rw [List.flatMap_cons, List.append_assoc, (h i (by simp)).next, (fwd_mapM g a x l fun j hj => h j (by simp [hj])).next]; rfl
theorem fwd_fin {n : ℕ} (g : Fin n → P β) (a : Fin n → β) (x : Fin n → Bytes) (h : ∀ i, Fwd (g i) (a i) (x i)) :
    Fwd ((List.finRange n).mapM g) (ofFn a) (ofFn x).flatten :=
  (fwd_mapM g a x _ fun i _ => h i).to (List.ofFn_eq_map ..).symm (by rw [List.ofFn_eq_map, List.flatMap_def])
theorem fwd_many (p : P β) (x : β → Bytes) : ∀ l : List β, (∀ a ∈ l, Fwd p a (x a)) → Fwd (many l.length p) l (l.flatMap x)
  | [], _ => Fwd.ret _
  | a :: l, h => by
    rw [many, List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
    intro r
    rw [List.flatMap_cons, List.append_assoc, (h a (by simp)).next]
    exact (fwd_many p x l fun j hj => h j (by simp [hj])).next _ r
theorem fwd_manyFn {n : ℕ} (p : P β) (a : Fin n → β) (x : β → Bytes) (h : ∀ i, Fwd p (a i) (x (a i))) :
    Fwd (many n p) (ofFn a) (ofFn fun i => x (a i)).flatten := by
  have := fwd_many p x (ofFn a) fun y hy => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy; exact h i
  rw [List.length_ofFn] at this
  exact this.to rfl (by rw [List.flatMap_def, List.map_ofFn]; rfl)
theorem fwd_within {p : P β} {a b} (h : Fwd p a b) : Fwd (within b p) a [] := fun r => by
  have := h []
  rw [List.append_nil] at this
  rw [run_within, this]; rfl
theorem done_nil (f : Unit → P γ) : ((done >>= f) []).run = (f () []).run := by rw [run_bind, run_done]; rfl
theorem done_more (f : Unit → P γ) {s : Bytes} (h : s ≠ []) : ((done >>= f) s).run = some (.error .Malformed) := by
  rw [run_bind, run_done, if_neg h]; rfl
theorem need_yes {c : Prop} (h : c) (e) (f : Unit → P γ) (s) : ((need c e >>= f) s).run = (f () s).run := (fwd_need h e).next f s
theorem need_no {c : Prop} (h : ¬ c) (e) (f : Unit → P γ) (s) : ((need c e >>= f) s).run = some (.error e) := by
  rw [run_bind, run_need, if_neg h]; rfl
theorem some_next (e) (a : β) (f : β → P γ) (s) : ((orElse e (some a) >>= f) s).run = (f a s).run := rfl
theorem none_next (e) (f : β → P γ) (s) : ((orElse e none >>= f) s).run = some (.error e) := rfl
theorem ends_next (a : β) (f : β → P γ) (s) : ((ends (some a) >>= f) s).run = (f a s).run := rfl
theorem ends_none (f : β → P γ) (s) : ((ends none >>= f) s).run = none := rfl
theorem get_next (f : Bytes → P γ) (s) : (((get : P Bytes) >>= f) s).run = (f s s).run := rfl

/-! ## What a read shows -/
theorem bind_ok {p : P β} {f : β → P γ} {s y} (h : ((p >>= f) s).run = some (.ok y)) :
    ∃ a s', (p s).run = some (.ok (a, s')) ∧ (f a s').run = some (.ok y) := by
  rw [run_bind] at h
  rcases e : (p s).run with _ | _ | v <;> rw [e] at h
  · cases h
  · cases h
  · exact ⟨v.1, v.2, rfl, h⟩
theorem take_ok {n s a r} (h : (take n s).run = some (.ok (a, r))) : a.length = n ∧ s = a ++ r := by
  obtain ⟨h1, rfl, rfl, -⟩ := take_length h; exact ⟨h1, by simp⟩
theorem two_number {a : Bytes} (h : a.length = 2) : two (number a) = a ∧ number a < 2 ^ 16 :=
  ⟨by rw [two, ← h, le_number], by simpa [h] using number_lt a⟩
theorem num_ok {s k r} (h : (num s).run = some (.ok (k, r))) : k < 2 ^ 16 ∧ s = two k ++ r := by
  rw [run_num] at h
  split at h <;> cases h
  have := two_number (a := s.take 2) (by simp; omega)
  exact ⟨this.2, by rw [this.1]; simp⟩
theorem need_ok {c : Prop} {e s u r} (h : (need c e s).run = some (.ok (u, r))) : c ∧ s = r := by
  rw [run_need] at h
  split at h <;> cases h
  exact ⟨‹_›, rfl⟩
theorem done_ok {s u r} (h : (done s).run = some (.ok (u, r))) : s = [] ∧ r = [] := by
  rw [run_done] at h
  split at h <;> cases h
  exact ⟨‹_›, ‹_›⟩
theorem orElse_ok {e} {x : Option β} {s a r} (h : (orElse e x s).run = some (.ok (a, r))) : x = some a ∧ s = r := by
  cases x <;> cases h; exact ⟨rfl, rfl⟩
theorem pure_ok {a : β} {s c r} (h : ((pure a : P β) s).run = some (.ok (c, r))) : a = c ∧ s = r := by cases h; exact ⟨rfl, rfl⟩
theorem score_ok {s o r} (h : (score' s).run = some (.ok (o, r))) : o < 2 ^ 13 ∧ s = two o ++ r := by
  obtain ⟨k, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  obtain ⟨c, rfl⟩ := need_ok h2
  exact ⟨c, (num_ok h1).2⟩
theorem element_ok {s x r} (h : (element' s).run = some (.ok (x, r))) : s = putF x ++ r := by
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨e, rfl⟩ := orElse_ok h
  obtain ⟨l, rfl⟩ := take_ok h1
  rw [((oneForm [] b).2.2 x l).1 e]
theorem signed_ok {w s v r} (hw : ∀ n ∈ w, 1 ≤ n) (h : (signed w s).run = some (.ok (v, r))) :
    (v.length = w.length ∧ ∀ i < w.length, Relation.Fits w[i]! v[i]!) ∧ s = putSigned w v ++ r := by
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨e, rfl⟩ := orElse_ok h
  obtain ⟨l, rfl⟩ := take_ok h1
  obtain ⟨a, c, rfl⟩ := (getSigned_iff w b v hw).1 e
  exact ⟨⟨a, c⟩, rfl⟩
theorem within_ok {b} {p : P β} {s a r} (h : (within b p s).run = some (.ok (a, r))) : (p b).run = some (.ok (a, [])) ∧ s = r := by
  rw [run_within] at h
  rcases e : (p b).run with _ | _ | ⟨c, t⟩ <;> rw [e] at h
  · cases h
  · cases h
  · simp only [Option.map_some, Option.some.injEq] at h
    split at h <;> cases h
    subst_vars; exact ⟨rfl, rfl⟩
theorem mapM_ok (g : α → P β) (C : α → β → Prop) (x : α → β → Bytes) : ∀ (l : List α),
    (∀ i ∈ l, ∀ s a r, (g i s).run = some (.ok (a, r)) → C i a ∧ s = x i a ++ r) → ∀ s vs r, (l.mapM g s).run = some (.ok (vs, r)) →
    List.Forall₂ C l vs ∧ s = (List.zipWith x l vs).flatten ++ r
  | [], _, s, vs, r, h => by obtain ⟨rfl, rfl⟩ := pure_ok h; simp
  | i :: l, hg, s, vs, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨a, s1, h1, h⟩ := bind_ok h
    obtain ⟨t, s2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨c, rfl⟩ := hg i (by simp) _ _ _ h1
    obtain ⟨c', rfl⟩ := mapM_ok g C x l (fun j hj => hg j (by simp [hj])) _ _ _ h2
    exact ⟨.cons c c', by simp⟩
/-- Reads along the numbers below n give a function on them. -/
theorem fin_ok {n : ℕ} (g : Fin n → P β) (C : Fin n → β → Prop) (x : Fin n → β → Bytes)
    (hg : ∀ i s a r, (g i s).run = some (.ok (a, r)) → C i a ∧ s = x i a ++ r) {s vs r}
    (h : ((List.finRange n).mapM g s).run = some (.ok (vs, r))) :
    ∃ a : Fin n → β, vs = ofFn a ∧ (∀ i, C i (a i)) ∧ s = (ofFn fun i => x i (a i)).flatten ++ r := by
  obtain ⟨c, e⟩ := mapM_ok g C x _ (fun i _ => hg i) _ _ _ h
  have l : vs.length = n := by simpa using c.length_eq.symm
  subst l
  refine ⟨vs.get, (List.ofFn_get vs).symm, fun i => by simpa using c.get (i := i.val) (by simp) i.2, ?_⟩
  rw [e]; congr 2
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp
theorem many_ok (p : P β) (C : β → Prop) (x : β → Bytes) (hp : ∀ s a r, (p s).run = some (.ok (a, r)) → C a ∧ s = x a ++ r) {n s vs r}
    (h : (many n p s).run = some (.ok (vs, r))) : ∃ a : Fin n → β, vs = ofFn a ∧ (∀ i, C (a i)) ∧ s = (ofFn fun i => x (a i)).flatten ++ r := by
  rw [many, ← mapM_finRange (fun _ : Fin n => p) (fun _ => p) fun _ => rfl] at h
  exact fin_ok _ (fun _ => C) (fun _ => x) (fun _ => hp) h
end Pl

end Refine.Pingo
