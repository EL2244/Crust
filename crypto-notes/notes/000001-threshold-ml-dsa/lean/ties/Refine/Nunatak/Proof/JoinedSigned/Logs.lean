import Refine.Nunatak.Proof.JoinedSigned.Move
/-! # What the callers have signed when a reply is forged -/
noncomputable section
namespace Refine.Nunatak.Joined.Signed
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen (third)
open _root_.Nunatak.Engine.Keygen.Signed (Scheme Valid)
open _root_.Nunatak.Engine.Keygen.Signed renaming shut → quiet
open Refine.Nunatak.Keygen
open Refine.Nunatak.Keygen.Bound (hashed headOf_length)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Wire (world)

variable {Γ : Scheme} {c : Party} {α β : Type}
variable (c) in
/-- On all draws and signatures the program ends in P, with the list of what was signed, and party c signs nothing. -/
def Logs (P : α → List (Party × Bytes) → Prop) : Signing Γ α → List (Party × Bytes) → Prop
  | .ret a, L => P a L
  | .draw _ k, L => ∀ b, Logs P (k b) L
  | .ask y k, L => y.1 ≠ c ∧ ∀ σ, Logs P (k σ) (y :: L)
theorem Logs.bind {P : α → _ → Prop} {P' : β → _ → Prop} {p : Signing Γ α} {f : α → Signing Γ β} {L} (h : Logs c P p L)
    (hf : ∀ a L, P a L → Logs c P' (f a) L) : Logs c P' (p >>= f) L := by
  induction p generalizing L with
  | ret a => exact hf a L h
  | draw l k ih => exact fun b => ih b (h b)
  | ask y k ih => exact ⟨h.1, fun σ => ih σ (h.2 σ)⟩
theorem Logs.map {P : β → _ → Prop} {p : Signing Γ α} {f : α → β} {L} (h : Logs c (fun a => P (f a)) p L) : Logs c P (f <$> p) L :=
  h.bind fun _ _ x => x
theorem Logs.mono {P P' : α → _ → Prop} {p : Signing Γ α} {L} (h : Logs c P p L) (i : ∀ a L, P a L → P' a L) : Logs c P' p L := by
  simpa using h.bind (f := pure) i
theorem Logs.shut {P : α → _ → Prop} {q : world.Prog α} {L} (h : Leaves (P · L) q) : Logs c P (quiet q : Signing Γ α) L := by
  induction q with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x => exact x.elim
theorem Logs.serve {Q σ : Type} {R : Q → Type} {I : σ → _ → Prop} {h : (x : Q) → σ → Signing Γ (R x × σ)}
    (step : ∀ x s L, I s L → Logs c (fun r => I r.2) (h x s) L) (p : Prog Q R α) {s L} (i : I s L) :
    Logs c (fun r => I r.2) (p.serve h s) L := by
  induction p generalizing s L with
  | ret a => exact i
  | draw l k ih => exact fun b => ih b i
  | ask x k ih => exact (step x s L i).bind fun r L i => ih r.1 i

variable {B : Keygen.Hashes} {C : Linked.Outside B} {T : Game.Tables B × Whole.Tables} {keys : Identity} {pk : Party → Γ.PK}
/-- Each reply of round 1 stays on record. -/
def Grows (w w' : Keygen.Bound.World B) : Prop := ∀ j y, (∃ u ∈ w.runs, u.sent 1 j = some y) → ∃ u ∈ w'.runs, u.sent 1 j = some y
theorem Grows.set {w : Keygen.Bound.World B} {k t t'} (a : w.runs[k]? = some t) (h : ∀ j y, t.sent 1 j = some y → t'.sent 1 j = some y) :
    Grows w { w with runs := w.runs.set k t' } := by
  rintro j y ⟨u, hu, e⟩
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hu
  by_cases x : k = m
  · subst x
    obtain rfl := Option.some.inj (a.symm.trans hm)
    exact ⟨t', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 a).1), h j y e⟩
  · exact ⟨u, List.mem_of_getElem? ((List.getElem?_set_ne x).trans hm), e⟩
variable (C T c keys) in
/-- Nothing is forged, and each signed string has no label, is a reply of a run, or was signed abroad. -/
def Open (s : Signed.State B Γ) (L : List (Party × Bytes)) : Prop := s.forged = none ∧ Sound C T c keys s.w ∧ (∀ x ∈ s.abroad, ¬ Home keys x) ∧
  ∀ y ∈ L, ¬ label y.1 <+: y.2 ∨ (∃ u ∈ s.w.runs, u.sent 1 y.1 = some y.2) ∨ ∃ x ∈ s.abroad, ∃ cts, y.2 = lent B y.1 x cts
variable (c keys pk) in
/-- The forged reply verifies, and was not signed unless two digests clash. -/
def Done (s : Signed.State B Γ) (L : List (Party × Bytes)) : Prop := ∃ j y σ, s.forged = some (j, y, σ) ∧ j ≠ c ∧ Valid (pk j) y σ ∧
  ((j, y) ∉ L ∨ Clash keys s)
theorem Open.grow {s : Signed.State B Γ} {L w} (h : Open c C T keys s L) (I : Sound C T c keys w) (g : Grows s.w w) :
    Open c C T keys (Γ := Γ) ⟨w, s.abroad, none⟩ L := ⟨rfl, I, h.2.2.1, fun y hy => (h.2.2.2 y hy).imp_right (.imp_left (g _ _))⟩
theorem home_hashed (n i) : Home keys (hashed B keys n i) := ⟨n.roles, by
  unfold hashed runInput
  exact (List.prefix_append_right_inj _).2 (by rw [List.flatMap_eq_nil_iff.2 fun _ _ => rfl]; exact List.nil_prefix)⟩
theorem leaves_both {P P' : α → Prop} {p : world.Prog α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x => exact x.elim
variable (g : Game.Coded) (G : Generates) (D : Keygen.Bound) (W : Words64) {F : Prf B} (P : Game.Points B T.1) (K : Game.Takes B)
  (E : Game.Expands B F) (ks : Keyed keys) (V : ∀ pk m σ, NoDraw (Γ.verify pk m σ))
include g G D W P K E ks V
theorem deliver_logs {s : Signed.State B Γ} {L} (h : Open c C T keys s L) {k : ℕ} {t : Keygen.Bound.Table B} {i x z} (signed)
    (a : s.w.runs[k]? = some t) (l : t.phase i = .live x) (ok : ¬ (i = c ∨ 2 ^ 30 ≤ z.length)) :
    Logs c (fun r L => Open c C T keys r.2 L ∨ Done c keys pk r.2 L) (deliver C T c pk keys s k t i x z signed) L := by
  have ne := (not_or.1 ok).1
  obtain ⟨-, -, -, -, early, -⟩ := h.2.1.live a ne l
  rcases deliver_cases (pk := pk) (fun n cs => (@G W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).2.1)
    (fun n cs => (@D W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).1) ks V h.2.1 signed (fun _ _ => False) a l ok rfl with
    ⟨y, r, ends, e₁, e₂⟩ | ⟨y, σ, o, u, v, new, ⟨d, hd, head, sha⟩, e⟩
  · have I := h.2.1.next g G D W P K E ks (fun _ _ => False) (.deliver k i z (source s.w (third i c) (took (pk (third i c)) signed)))
    rw [e₁] at I
    have o := h.grow I (Grows.set a fun j y e => by
      rcases ends with rfl | ⟨-, _, rfl⟩ | ⟨x', w, d, rfl, -⟩
      · exact e
      · exact e
      show update t.sent x.step.val (update (t.sent x.step.val) i (some w)) 1 j = _
      by_cases s1 : 1 = x.step.val
      · rw [← s1, update_self, update_of_ne, e]
        rintro rfl
        cases (early (by omega)).symm.trans e
      · rw [update_of_ne s1, e])
    rw [e₂]
    refine .map ?_
    split
    swap; · exact .inl o
    rename_i s1
    rcases ends with rfl | ⟨n, -⟩ | ⟨x', w, d, rfl, -⟩
    · exact .inl o
    · omega
    refine ⟨ne, fun _ => .inl ⟨o.1, o.2.1, o.2.2.1, List.forall_mem_cons.2 ⟨.inr (.inl ⟨_, List.mem_of_getElem?
      (List.getElem?_set_self (List.getElem?_eq_some_iff.1 a).1), ?_⟩), o.2.2.2⟩⟩⟩
    show update t.sent x.step.val (update (t.sent x.step.val) i (some w)) 1 i = _
    rw [s1, update_self, update_self]
  rw [e]
  refine .inr ⟨_, y, σ, rfl, (by decide : ∀ i c : Party, i ≠ c → third i c ≠ c) i c ne, v, (Classical.em _).symm.imp_right fun m => ?_⟩
  rcases h.2.2.2 _ m with n | ⟨u, hu, n⟩ | ⟨b, hb, cts, n⟩
  · refine absurd (List.IsPrefix.trans ?_ (List.take_prefix 85 y)) n
    rw [head]
    exact List.prefix_append ..
  · exact absurd n (new u hu)
  refine ⟨b, hb, _, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 a).1), i, by rw [show t.note.digest i = _ from hd]; rfl,
    fun x => h.2.2.1 b hb (x ▸ home_hashed ..), ?_⟩
  dsimp only at n ⊢
  rw [n, lent, List.take_left' (by rw [headOf_length, str64_length]), headOf, headOf] at head
  rw [← sha, read64_str64', str64_injective (List.append_cancel_left head)]
theorem runs_logs (cl) (m : Run B Γ) (s : Signed.State B Γ) (L) (h : Open c C T keys s L ∨ Done c keys pk s L) :
    Logs c (fun r L => Open c C T keys r.2 L ∨ Done c keys pk r.2 L) (runs C T c pk keys cl m s) L := by
  rcases h with h | h
  swap
  · have f : s.forged.isSome = true := let ⟨_, _, _, e, _⟩ := h; by rw [e]; rfl
    cases m <;> simp only [runs, f, true_or, if_true] <;> (repeat' split) <;> exact .inr h
  have f : (s.forged.isSome = true) = False := by rw [h.1]; simp
  have keep {w} (I : Sound C T c keys w) (gr : Grows s.w w) : Open c C T keys { s with w := w } L := h.1 ▸ h.grow I gr
  cases m with
  | start ρ =>
    simp only [runs, f, if_false]
    refine .map (.shut (Code.leaves_mono (leaves_both (h.2.1.next g G D W P K E ks cl (.start ρ)) (P' := fun r => Grows s.w r.2) ?_)
      fun r x => .inl (keep x.1 x.2)))
    exact fun _ _ j y ⟨u, hu, e⟩ => ⟨u, List.mem_append_left _ hu, e⟩
  | deliver k i z signed =>
    simp only [runs, f, false_or]
    split
    · exact .inl h
    split
    swap; · exact .inl h
    split
    · exact .inl h
    · exact deliver_logs g G D W P K E ks V h signed ‹_› ‹_› ‹_›
  | oracle z => exact .inl h
  | opens k i =>
    simp only [runs, f, if_false]
    refine .map (.shut (Code.leaves_mono (leaves_both (h.2.1.next g G D W P K E ks cl (.opens k i)) (P' := fun r => Grows s.w r.2) ?_)
      fun r x => .inl (keep x.1 x.2)))
    simp only [Bound.runs, Keygen.Bound.host]
    split
    · exact fun _ _ x => x
    show Grows s.w _
    split
    · exact fun _ _ x => x
    split
    · exact fun _ _ x => x
    · rename_i t ht _
      exact Grows.set (t := t) ht fun _ _ x => x
  | other i m =>
    simp only [runs, f, false_or]
    split
    · exact .inl h
    rename_i n
    exact ⟨(not_or.1 n).1, fun _ => .inl ⟨h.1, h.2.1, h.2.2.1, List.forall_mem_cons.2 ⟨.inl (not_or.1 n).2, h.2.2.2⟩⟩⟩
  | abroad i x cts =>
    simp only [runs, f, false_or]
    split
    · exact .inl h
    rename_i n
    exact ⟨(not_or.1 n).1, fun _ => .inl ⟨h.1, h.2.1, List.forall_mem_cons.2 ⟨(not_or.1 n).2, h.2.2.1⟩, List.forall_mem_cons.2
      ⟨.inr (.inr ⟨x, List.mem_cons_self, cts, rfl⟩), fun y hy => (h.2.2.2 y hy).imp_right (.imp_right
        fun ⟨b, hb, e⟩ => ⟨b, List.mem_cons_of_mem _ hb, e⟩)⟩⟩⟩
theorem play_logs (O : Whole.Outside) (J strong) (A : Stages B Γ) :
    Logs c (fun r L => Open c C T keys r.2 L ∨ Done c keys pk r.2 L) (play C O T c pk keys J strong A) [] := by
  have one := runs_logs (c := c) (C := C) (pk := pk) g G D W P K E ks V
  let I (s : Signed.State B Γ) (L : List (Party × Bytes)) := Open c C T keys s L ∨ Done c keys pk s L
  unfold play
  refine (Logs.serve (I := I) (one _) _ (.inl ⟨rfl, .start, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩)).bind ?_
  rintro ⟨⟨k, x⟩, s⟩ L h
  dsimp only at h ⊢
  split
  · exact h
  split
  · split
    · exact h
    refine (Logs.serve (I := fun (s : Signed.State B Γ × Code.State) L => I s.1 L) ?_ _ (s := (s, _)) h).bind fun _ _ h => by exact h
    rintro (m | m) s L h
    exacts [.map (one _ m s.1 L h), .map (.shut (Code.leaves_mono (Code.leaves_true _) fun _ _ => h))]
  iterate 2
    split
    · exact h
    refine (Logs.serve (I := I) ?_ _ h).bind fun _ _ h => by exact h
    rintro (m | m) s L h
    · exact one _ m s L h
    · exact h
  exact h

end Refine.Nunatak.Joined.Signed
