import Twins.LogJudge
/-! Runs during which other parties call the oracle. -/
open Classical
namespace LazyTwins
section
variable {C V α β : Type}
/-- P runs from D, perhaps not to its end, while others add cells; it adds n cells itself; E is the log then -/
inductive Mix : Prog C V α → Log C V → ℕ → Log C V → Prop
  | halt {P D} : Mix P D 0 D
  | other {P c v D n E} : get D c = none → Mix P ((c, v) :: D) n E → Mix P D n E
  | old {c k v D n E} : get D c = some v → Mix (k v) D n E → Mix (.call c k) D n E
  | new {c k v D n E} : get D c = none → Mix (k v) ((c, v) :: D) n E → Mix (.call c k) D (n + 1) E
variable {P : Prog C V α} {D E G : Log C V} {n : ℕ}
theorem Mix.suf (h : Mix P D n E) : D <:+ E ∧ D.length + n ≤ E.length ∧ ∀ c v, get D c = some v → get E c = some v := by
  induction h with
  | halt => exact ⟨List.suffix_rfl, le_rfl, fun _ _ => id⟩
  | old _ _ ih => exact ih
  | other g _ ih | new g _ ih => exact ⟨(List.suffix_cons _ _).trans ih.1, by have := ih.2.1; simp at this; omega,
      fun c v e => ih.2.2 c v (get_cons_new g e)⟩
theorem ends_ex [Nonempty V] (P : Prog C V α) (D) : ∃ r E, Ends P D r E := by
  induction P generalizing D with
  | ret => exact ⟨_, _, .ret⟩
  | fail => exact ⟨_, _, .fail⟩
  | call c k ih =>
    cases g : get D c with
    | none => exact let ⟨r, E, x⟩ := ih (Classical.arbitrary V) _; ⟨r, E, .new g x⟩
    | some v => exact let ⟨r, E, x⟩ := ih v D; ⟨r, E, .old g x⟩
/-- a run alone, from less knowledge, adds no fewer cells -/
theorem Mix.solo [Nonempty V] (h : Mix P D n E) (le : ∀ c v, get G c = some v → get D c = some v) :
    ∃ r F, Ends P G r F ∧ G.length + n ≤ F.length := by
  induction h generalizing G with
  | halt => exact let ⟨r, F, x⟩ := ends_ex _ G; ⟨r, F, x, x.suf.length_le⟩
  | other g _ ih => exact ih fun c v e => get_cons_new g (le c v e)
  | @old c k v D _ _ g _ ih =>
    cases e : get G c with
    | some w => cases g.symm.trans (le _ _ e); exact let ⟨r, F, x, l⟩ := ih le; ⟨r, F, .old e x, l⟩
    | none =>
      obtain ⟨r, F, x, l⟩ := ih (G := (c, v) :: G) fun y w q => by
        unfold get at q; split_ifs at q with i
        exacts [i ▸ q ▸ g, le _ _ q]
      exact ⟨r, F, .new e x, by simp at l; omega⟩
  | @new c k v D _ _ g _ ih =>
    obtain ⟨r, F, x, l⟩ := ih (G := (c, v) :: G) fun y w q => by
      unfold get at q ⊢; split_ifs at q ⊢
      exacts [q, le _ _ q]
    refine ⟨r, F, .new ?_ x, by simp at l; omega⟩
    cases e : get G c with
    | some w => rw [le _ _ e] at g; cases g
    | none => rfl
theorem Mix.of_bind {f : α → Prog C V β} (h : Mix (P.bind f) D n E) : Mix P D n E ∨
    ∃ a D1 i j, n = i + j ∧ Mix P D i D1 ∧ run (get D1) P = some a ∧ Mix (f a) D1 j E := by
  generalize e : P.bind f = Q at h
  induction h generalizing P with
  | halt => exact .inl .halt
  | other g _ ih => exact (ih e).imp (.other g) fun ⟨a, D1, i, j, x, y, z⟩ => ⟨a, D1, i, j, x, .other g y, z⟩
  | old g h ih =>
    cases P with
    | ret a => exact .inr ⟨a, _, 0, _, (Nat.zero_add _).symm, .halt, rfl, (show f a = _ from e) ▸ .old g h⟩
    | fail => cases e
    | call c k =>
      cases e
      exact (ih rfl).imp (.old g) fun ⟨a, D1, i, j, x, y, z, w⟩ =>
        ⟨a, D1, i, j, x, .old g y, by simp [y.suf.2.2 _ _ g, z], w⟩
  | @new c' _ v _ _ _ g h ih =>
    cases P with
    | ret a => exact .inr ⟨a, _, 0, _, (Nat.zero_add _).symm, .halt, rfl, (show f a = _ from e) ▸ .new g h⟩
    | fail => cases e
    | call c k =>
      cases e
      exact (ih rfl).imp (.new g) fun ⟨a, D1, i, j, x, y, z, w⟩ =>
        ⟨a, D1, i + 1, j, by omega, .new g y, by simp [y.suf.2.2 c' v (by simp [get]), z], w⟩
end
/-- All parties, with runs of TV that are started, advanced by one call and reordered at will. -/
inductive WorldInterleaved (T : Ty)
  | stop | call (c : T.C) (k : T.V → WorldInterleaved T)
  | start (M : Finset (Tag T)) (u : Node T) (Rs : Log (Link T) (Rcd T)) (k : WorldInterleaved T)
  | turn (k : WorldInterleaved T) | tick (k : Option (Option (Finset (Tag T))) → WorldInterleaved T)
noncomputable def WorldInterleaved.prog {T} (S : Sys T) (b : Com T) : WorldInterleaved T → List (Sys.P T (Finset (Tag T))) → Sys.P T Unit
  | .stop, _ => .ret ()
  | .call c k, l => .call c fun v => (k v).prog S b l
  | .start M u Rs k, l => k.prog S b (S.TVBoth b M u Rs :: l)
  | .turn k, l => k.prog S b (l.rotate 1)
  | .tick k, .call c j :: l => .call c fun v => (k none).prog S b (j v :: l)
  | .tick k, .ret M :: l => (k (some (some M))).prog S b l
  | .tick k, l => (k (some none)).prog S b l.tail
def WorldInterleaved.Bound {T} : WorldInterleaved T → ℕ → ℕ → Prop
  | .stop, _, _ => True
  | .call _ k, q, n => 0 < q ∧ ∀ v, (k v).Bound (q - 1) n
  | .start _ _ _ k, q, n => 0 < n ∧ k.Bound q (n - 1)
  | .turn k, q, n => k.Bound q n
  | .tick k, q, n => ∀ x, (k x).Bound q n
namespace Sys
variable {T : Ty} {S : Sys T} {b : Com T} {D E : L T} {α : Type} {ev : L T → T.C → T.V → Prop} {n : ℕ}
theorem mix_tight {P : P T α} (x : Mix P D n E) (t : ∀ D', D <:+ D' → Free ev D' → Tight ev D' P) (f : Free ev E.tail) :
    n ≤ 1 := by
  induction x with
  | halt => omega
  | other _ _ ih => exact ih (fun D' s => t D' ((List.suffix_cons _ _).trans s)) f
  | old g _ ih => exact ih (fun D' s h r F y => t D' s h r F (.old (h.get_mono s _ _ g) y)) f
  | @new c k v D n E g y _ =>
    have : Nonempty T.V := ⟨v⟩
    rcases suffix_tail y.suf.1 with e | s
    · have := y.suf.2.1; rw [e] at this; omega
    obtain ⟨r, F, z, l⟩ := y.solo fun _ _ => id
    rcases t D List.suffix_rfl (f.suffix s).tail r F (.new g z) with rfl | ⟨p, a, ⟨rfl, -⟩ | q⟩
    · simp at l; omega
    · simp at l; omega
    · cases (List.suffix_of_suffix_length_le a z.suf (by simp)).eq_of_length (by simp)
      exact absurd (f.suffix s) q
theorem len_ver_all {k} (h : ∀ i t, 2 + (S.len i + 1) + (((S.qs i t).map (·.1)).toFinset.card +
    ((S.qs i t).map fun q => q.2.2.length + 1).sum) ≤ k) (u) : Len (S.ver S.reg u) k := by
  refine Len.le (n := 1 + (1 + (S.len u.id + 1 + (k - (2 + (S.len u.id + 1)))))) ?_ (by have := h u.id []; omega)
  refine Len.key.bind fun _ => Len.stm.bind fun _ => .test_bind fun e => (Len.chain.le e.1.le).bind fun o => ?_
  refine Len.le (Len.bind (m := 0) (Len.opns _) fun _ => Len.test_bind fun _ => ?_) ?_
  · exact .ret
  · have := h u.id o.2; omega
end Sys
end LazyTwins
