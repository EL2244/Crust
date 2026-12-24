import Frm.Joins
import Base.Meets
namespace Frm.Ev
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Out HX HY A C : Type}

/-- Threshold T: the parties of Cs are corrupt, and the allowed sets are those of at least T parties. -/
noncomputable def thr (Cs : List Pt) (T : Nat) : Pol Pt := ⟨fun i => decide (i ∈ Cs), fun W => W.Nodup ∧ T ≤ W.length⟩

section levels
variable (Cs : List Pt) (T : Nat) (l : List (Appr Pt In)) (m : In)
/-- An honest party is a signer of m once it has approved m. -/
def Signer (i : Pt) : Prop := i ∉ Cs ∧ ∃ o, (i, m, o) ∈ l
/-- The trivial forgeries of TS-UF-0: m has a signer. -/
def tf0 : Prop := ∃ i, Signer Cs l m i
/-- TS-UF-1: m has T − |Cs| signers. -/
def tf1 : Prop := ∃ V : List Pt, V.Nodup ∧ T - Cs.length ≤ V.length ∧ ∀ i ∈ V, Signer Cs l m i
/-- TS-UF-4: for one set W, all honest members approved m for W, and they are at least T − |Cs|. -/
def tf4 : Prop := ∃ W : List Pt, W.Nodup ∧ T - Cs.length ≤ (W.filter (· ∉ Cs)).length ∧ ∀ i ∈ W, i ∉ Cs → (i, m, some W) ∈ l
/-- All approvals are for all sets. -/
def Free : Prop := ∀ a ∈ l, a.2.2 = none
/-- Every approval names its set. -/
def Named : Prop := ∀ a ∈ l, a.2.2 ≠ none
end levels

/-- The forgery game in which tf says which forgeries are trivial, from the list of approvals. -/
noncomputable def forgeTf (tf : List (Appr Pt In) → In → Prop) (vf : Pb → In → Out → Prog HX HY Bool)
    (R : Res (SH Pt In HX) (SB Pb HY) A C) (T : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) (Pt × In × Out)) : Rat :=
  (((T.via note []).bind fun r => .ask (.inl (.key r.1.1)) fun a => match a with
    | .inl (.key (some k)) => if tf r.2 r.1.2.1 then .ret false else viaHash (vf k r.1.2.1 r.1.2.2)
    | _ => .ret false).out R.sys).Pr id

theorem forgeTf_le {tf : List (Appr Pt In) → In → Prop} {P : Pol Pt} {once : Bool} (h : ∀ l m, P.Signed once l m → tf l m)
    (vf : Pb → In → Out → Prog HX HY Bool) (R : Res (SH Pt In HX) (SB Pb HY) A C) (T) :
    forgeTf tf vf R T ≤ forge P once vf R T := by
  unfold forgeTf forge game Pr
  rw [E_out, E_out]
  refine E_mono _ fun s => ?_
  rw [E_run_bind, E_run_bind]
  refine E_mono _ fun r => ?_
  rw [E_ask, E_ask]
  refine E_mono _ fun a => ?_
  rcases a with ⟨(_ | _ | (_ | k)) | _, s⟩ <;> try exact Rat.le_refl
  dsimp only
  by_cases c : tf r.1.2 r.1.1.2.1
  · rw [if_pos c, E_ret]; exact E_nonneg _ fun _ => ind_nonneg _
  · rw [if_neg c, if_neg fun x => c (h _ _ x)]; exact Rat.le_refl

variable {Cs : List Pt} {T : Nat} {l : List (Appr Pt In)} {m : In}
theorem thr_hon {i : Pt} : (thr Cs T).cor i = false ↔ i ∉ Cs := by simp [thr]
theorem honest_count {W : List Pt} (h : (thr Cs T).ok W) : T - Cs.length ≤ (W.filter (· ∉ Cs)).length := by
  have a := Late.len_split W (fun i => decide (i ∈ Cs))
  have b := Late.len_le (m := Cs) (h.1.filter fun i => decide (i ∈ Cs)) fun i hi => of_decide_eq_true (List.mem_filter.1 hi).2
  have c : (W.filter fun x => !decide (x ∈ Cs)) = W.filter (· ∉ Cs) := by congr 1; funext x; simp
  have := h.2; rw [c] at a; omega
theorem signed_tf0 (h : (thr Cs T).Signed false l m) : tf0 Cs l m :=
  let ⟨i, o, c, a⟩ := signed_free _ h; ⟨i, thr_hon.1 c, o, a⟩
theorem signed_tf1 (h : (thr Cs T).Signed true l m) : tf1 Cs T l m := by
  obtain ⟨W, o, g⟩ := h
  refine ⟨_, o.1.filter _, honest_count o, fun i hi => ?_⟩
  have ⟨x, y⟩ := List.mem_filter.1 hi
  have y := of_decide_eq_true y
  exact ⟨y, (g i x (thr_hon.2 y)).elim (fun a => ⟨_, a⟩) fun a => ⟨_, a⟩⟩
theorem signed_tf4 (n : Named l) (h : (thr Cs T).Signed true l m) : tf4 Cs T l m := by
  obtain ⟨W, o, g⟩ := h
  exact ⟨W, o.1, honest_count o, fun i x y => (g i x (thr_hon.2 y)).elim (fun a => absurd rfl (n _ a)) id⟩

/-- **Reusable slots: accepted is trivial for TS-UF-0**, if approvals are for all sets and each party is in an allowed set. -/
theorem level0 (f : Free l) (hN : ∀ i, ∃ W, (thr Cs T).ok W ∧ i ∈ W) : (thr Cs T).Signed false l m ↔ tf0 Cs l m := by
  refine ⟨signed_tf0, fun ⟨i, c, o, a⟩ => ?_⟩
  obtain ⟨W, w, x⟩ := hN i
  cases (f _ a : o = none)
  exact ⟨W, w, i, x, thr_hon.2 c, .inl a⟩
/-- **One-time slots: accepted is trivial for TS-UF-1**, if approvals are for all sets and Cs has no repeats. -/
theorem level1 (f : Free l) (hC : Cs.Nodup) : (thr Cs T).Signed true l m ↔ tf1 Cs T l m := by
  refine ⟨signed_tf1, fun ⟨V, n, c, s⟩ => ⟨V ++ Cs, ⟨List.nodup_append.2 ⟨n, hC, fun a ha b hb e => (s a ha).1 (e ▸ hb)⟩, ?_⟩,
    fun i hi x => ?_⟩⟩
  · rw [List.length_append]; omega
  · obtain ⟨_, o, a⟩ := s i ((List.mem_append.1 hi).resolve_right (thr_hon.1 x))
    cases (f _ a : o = none)
    exact .inl a
/-- **One-time slots: accepted is trivial for TS-UF-4**, if every approval names a set of at least T parties and fewer than T are
corrupt. -/
theorem level4 (n : Named l) (hW : ∀ i m W, (i, m, some W) ∈ l → T ≤ W.length) (hT : Cs.length < T) :
    (thr Cs T).Signed true l m ↔ tf4 Cs T l m := by
  refine ⟨signed_tf4 n, fun ⟨W, d, c, s⟩ => ⟨W, ⟨d, ?_⟩, fun i x y => .inr (s i x (thr_hon.1 y))⟩⟩
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := W.filter (· ∉ Cs)) (by omega)
  have ⟨x, y⟩ := List.mem_filter.1 hi
  exact hW i m W (s i x (of_decide_eq_true y))
/-- With fewer than T corrupt parties, nothing is trivial before the first approval. -/
theorem level_empty (hT : Cs.length < T) : ¬ tf0 Cs [] m ∧ ¬ tf1 Cs T [] m ∧ ¬ tf4 Cs T [] m := by
  refine ⟨fun ⟨_, _, _, a⟩ => (nomatch a), fun ⟨V, _, c, s⟩ => ?_, fun ⟨W, _, c, s⟩ => ?_⟩
  · obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := V) (by omega)
    obtain ⟨_, _, a⟩ := s i hi; cases a
  · obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := W.filter (· ∉ Cs)) (by omega)
    have ⟨x, y⟩ := List.mem_filter.1 hi
    cases s i x (of_decide_eq_true y)

/-- **Levels of unforgeability.** For a threshold policy, a bound on forgery bounds the game of TS-UF-0 on reusable slots, and on
one-time slots the games of TS-UF-1 and of TS-UF-4, in which an approval for all sets loses. -/
theorem levels (Cs : List Pt) (T : Nat) (vf : Pb → In → Out → Prog HX HY Bool) (R : Res (SH Pt In HX) (SB Pb HY) A C) (Z) :
    forgeTf (tf0 Cs) vf R Z ≤ forge (thr Cs T) false vf R Z ∧ forgeTf (tf1 Cs T) vf R Z ≤ forge (thr Cs T) true vf R Z ∧
      forgeTf (fun l m => Named l → tf4 Cs T l m) vf R Z ≤ forge (thr Cs T) true vf R Z :=
  ⟨forgeTf_le (fun _ _ => signed_tf0) .., forgeTf_le (fun _ _ => signed_tf1) .., forgeTf_le (fun _ _ h n => signed_tf4 n h) ..⟩

/-- The levels differ: one approval of two that are needed, and two approvals for different sets. -/
theorem levels_differ :
    (tf0 [2] [(0, (), none)] () ∧ ¬ tf1 [2] 3 [(0, (), none)] ()) ∧
    (tf1 [2] 3 [(0, (), some [0, 1, 2]), (1, (), some [1, 2, 3])] () ∧ ¬ tf4 [2] 3 [(0, (), some [0, 1, 2]), (1, (), some [1, 2, 3])] ()) := by
  refine ⟨⟨⟨0, by simp, none, by simp⟩, fun ⟨V, n, c, s⟩ => ?_⟩, ⟨[0, 1], by simp, by simp, by simp [Signer]⟩, fun ⟨W, _, c, s⟩ => ?_⟩
  · have := Late.len_le (m := [0]) n fun i hi => by obtain ⟨_, o, a⟩ := s i hi; simp at a; simp [a.1]
    simp at this c; omega
  · obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide) c)
    have ⟨x, y⟩ := List.mem_filter.1 hi
    have := s i x (by simpa using y)
    simp at this
    rcases this with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simpa using s 1 (by simp) (by simp)
    · simpa using s 3 (by simp) (by simp)

end Frm.Ev
