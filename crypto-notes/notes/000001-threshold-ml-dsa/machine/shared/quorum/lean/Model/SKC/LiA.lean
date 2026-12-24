import Model.SKC.Defs
import Model.SK.All
namespace E2E.SKC.Li
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SR E2E.SK
variable {K : Kem1} {α : Type}

def tieC (p : TP) : Call K := .pub (.tie p.1 p.2.1 p.2.2)
def TE (a b : ISt K) : Prop := ∀ p : TP, look b.ro (tieC p) = look a.ro (tieC p)
def isTie : BQ K → Nat | .ro (.pub (.tie ..)) => 1 | _ => 0
theorem TE.refl (a : ISt K) : TE a a := fun _ => rfl
theorem TE.cons {a b : ISt K} (h : TE a b) {c : Call K} (hc : ∀ p, c ≠ tieC p) (z : Big) (l : List Y) :
    TE a { b with ro := (c, z) :: b.ro, seen := l } := fun p => by
  show look ((c, z) :: b.ro) _ = _
  simp only [look, if_neg (hc p)]; exact h p
theorem allF (p : α → Prop) : All p (Prog.fail : KP K α) := fun b => b.elim

variable {a s : ISt K} {p : α → Prop}
theorem t_under (h : TE a s) (n c) {f : ISt K → Big → KP K α} (hf : ∀ t z, TE a t → All p (f t z)) : All p (s.under n c f) :=
  fun _ => hf _ _ h
theorem t_call (h : TE a s) {c : Call K} (hc : ∀ p, c ≠ tieC p) {f : ISt K → Big → KP K α} (hf : ∀ t z, TE a t → All p (f t z)) :
    All p (s.call c f) := by
  unfold ISt.call; split
  · exact t_under h _ _ hf
  · exact hf _ _ h
  · intro b; dsimp only; split
    · exact allF _
    · exact hf _ _ (h.cons hc _ _)
  · intro b; dsimp only; split
    · exact allF _
    · exact hf _ _ (h.cons hc _ _)
  · exact fun b => hf _ _ (h.cons hc _ s.seen)
theorem key_ne (v : Bytes) (c : KCall K) (p : TP) : (Call.key v c : Call K) ≠ tieC p := nofun
theorem t_half (h : TE a s) (n c) {f : ISt K → KN K → KP K α} (hf : ∀ t z, TE a t → All p (f t z)) : All p (s.half n c f) := by
  unfold ISt.half; split
  · exact t_call h (key_ne _ _) fun _ _ g => hf _ _ g
  · exact hf _ _ h
theorem t_reveal {f : ISt K → KP K α} (hf : ∀ t, TE a t → All p (f t)) : ∀ (l) (s : ISt K), TE a s → All p (ISt.reveal l s f)
  | [], _, h => hf _ h
  | _ :: l, s, h => by
    unfold ISt.reveal; split
    · exact allF _
    · exact t_reveal hf l _ h
theorem t_expose (h : TE a s) (n) {f : ISt K → KP K α} (hf : ∀ t, TE a t → All p (f t)) : All p (s.expose n f) := by
  unfold ISt.expose; split
  · exact hf _ h
  · exact fun _ => t_reveal hf _ _ h
theorem t_exposeAll {f : ISt K → KP K α} (hf : ∀ t, TE a t → All p (f t)) : ∀ (l) (s : ISt K), TE a s → All p (ISt.exposeAll l s f)
  | [], _, h => hf _ h
  | _ :: l, _, h => t_expose h _ fun t g => t_exposeAll hf l t g
theorem t_tie (h : TE a s) (u v) {f : ISt K → Bytes → KP K α} (hf : ∀ t z, TE a t → All p (f t z)) : All p (s.tie u v f) := by
  unfold ISt.tie; split
  · exact hf _ _ h
  · split
    · exact fun _ => hf _ _ h
    · exact t_expose h _ fun _ g => t_expose g _ fun _ g => hf _ _ g
theorem t_tieAll : ∀ (l) (s : ISt K) {f : ISt K → List Bytes → KP K α}, TE a s → (∀ t z, TE a t → All p (f t z)) →
    All p (ISt.tieAll l s f)
  | [], _, _, h, hf => hf _ _ h
  | _ :: l, _, _, h, hf => t_tie h _ _ fun t _ g => t_tieAll l t g fun _ _ g => hf _ _ g
theorem t_comps (th i w) : ∀ (l) (s : ISt K) {f : ISt K → List (Id × KN K) → KP K α}, TE a s → (∀ t z, TE a t → All p (f t z)) →
    All p (ISt.comps th i w l s f)
  | [], _, _, h, hf => hf _ _ h
  | (j, n) :: l, s, _, h, hf => by
    cases n with
    | val v => exact t_call h (key_ne _ _) fun t _ g => t_comps th i w l t g fun _ _ g => hf _ _ g
    | _ => exact t_comps th i w l s h fun _ _ g => hf _ _ g
theorem t_unlock (cd) (h : TE a s) (n) {f : ISt K → KP K α} (hf : ∀ t, TE a t → All p (f t)) : All p (s.unlock cd n f) := by
  unfold ISt.unlock; split
  · refine t_exposeAll (fun t g => ?_) _ _ h
    split
    · exact allF _
    · refine hf _ fun q => ?_
      show look (_ ++ t.ro) _ = _
      cases t.oldest _ with
      | none => exact g q
      | some e => simp only [Option.map, Option.toList, List.cons_append, List.nil_append, look, if_neg (key_ne _ _ q)]; exact g q
  · exact hf _ h
theorem t_unlockAll (cd) {f : ISt K → KP K α} (hf : ∀ t, TE a t → All p (f t)) : ∀ (l) (s : ISt K), TE a s →
    All p (ISt.unlockAll cd l s f)
  | [], _, h => hf _ h
  | _ :: l, _, h => t_unlock cd h _ fun t g => t_unlockAll cd hf l t g
theorem t_send (cd) (h : TE a s) (n c) {f : ISt K → Big → KP K α} (hf : ∀ t z, TE a t → All p (f t z)) : All p (s.send cd n c f) := by
  unfold ISt.send; split
  · exact hf _ _ h
  · exact fun _ => t_reveal (fun t g => t_unlockAll cd (fun _ g => hf _ _ g) _ t g) _ _ h
theorem t_sendAll (cd) {f : ISt K → KP K α} (hf : ∀ t, TE a t → All p (f t)) : ∀ (l) (s : ISt K), TE a s →
    All p (ISt.sendAll cd l s f)
  | [], _, h => hf _ h
  | _ :: l, _, h => t_send cd h _ _ fun t _ g => t_sendAll cd hf l t g

theorem t_boxI (cd : Codec) (s : ISt K) (q : BQ K) (hq : isTie q = 0) : All (fun r => TE s r.2) (boxI cd true s q) := by
  have h := TE.refl s
  cases q with
  | hash x => exact fun _ => h
  | ro c => exact t_call h (fun p e => by rw [e] at hq; cases hq) fun _ _ g => g
  | ek p => intro r; cases r <;> first | exact h | exact allF _
  | mention y => exact h
  | hedge p => exact h
  | derive k c =>
    simp only [boxI]; split
    · exact t_call h (key_ne _ _) fun _ _ g => g
    · exact h
    · split <;> exact h
    · exact h
  | enc sv tk i j p =>
    simp only [boxI]; split
    · exact h
    · intro r; dsimp only; split
      · split
        · exact allF _
        · exact h
      · exact allF _
  | encTo sv tk i j e =>
    simp only [boxI]; split
    · exact h
    · exact fun _ => h
  | dec p ct => intro r; dsimp only; split <;> first | exact h | exact allF _
  | pair a b i j cx lo hi =>
    simp only [boxI]
    refine t_half h _ _ fun _ _ g => ?_
    refine t_half g _ _ fun _ _ g => ?_
    split <;> exact g
  | eval k c =>
    simp only [boxI]; split
    · exact t_call h (key_ne _ _) fun _ _ g => g
    · exact t_send cd h _ _ fun _ _ g => g
    · split
      · exact h
      · intro z; dsimp only; split
        · exact allF _
        · exact h
    · exact t_under h _ _ fun _ _ g => g
  | check k c n tag =>
    simp only [boxI]; split
    · exact t_call h (key_ne _ _) fun _ _ g => g
    · exact h
  | vkey th i w l =>
    refine t_comps th i w _ s h fun t r g => ?_
    dsimp only; split
    · exact g
    · split
      · exact g
      · refine t_sendAll cd (fun _ g => ?_) _ _ g
        exact g
  | «seal» sk th i w m hs =>
    simp only [boxI]; split
    · refine t_exposeAll (fun _ g => ?_) _ _ h
      refine t_call g (key_ne _ _) fun _ _ g => ?_
      exact g
    · exact h
    · exact fun _ => h
    · split
      · exact t_tieAll _ _ h fun _ _ g => g
      · refine t_exposeAll (fun _ g => ?_) _ _ h
        exact g
  | sum sk b => exact h
  | tell k => exact h

theorem all_supp {Q A γ τ : Type} {p : γ → Prop} {T : Prog Q A γ} (h : All p T) {st : Step τ Q A} {t : τ} {r : γ × τ}
    (hr : (T.run st t).Supp r) : p r.1 := by
  induction T generalizing t with
  | ret x => rw [supp_pure hr]; exact h
  | ask q f ih => obtain ⟨u, _, hr⟩ := supp_bind hr; exact ih u.1 (h u.1) hr
  | coin d f ih => obtain ⟨b, _, hr⟩ := supp_bind hr; exact ih b (h b) hr
theorem kst_keep {cd nk cm} {x : SB K} {q : BQ K} (hq : isTie q = 0) {r} (hr : (kst K cd nk cm x q).Supp r) : TE x.1 r.2.1 := by
  obtain ⟨u, hu, e⟩ := supp_map hr
  rw [e]; exact all_supp (t_boxI cd x.1 q hq) hu
attribute [local irreducible] unifT in
theorem kst_tie (cd nk cm) (x : SB K) (p : TP) (F : BA K × SB K → Rat) : (kst K cd nk cm x (.ro (tieC p))).E F =
    match look x.1.ro (tieC p) with
    | some b => F (.big b, x)
    | none => (unifT Big).E fun b => if b.y ∈ x.1.seen then 0 else
        F (.big b, ({ x.1 with ro := (tieC p, b) :: x.1.ro, seen := b.y :: x.1.seen }, x.2)) := by
  refine (E_map _ _ _).trans ?_
  simp only [boxI]
  unfold ISt.call tieC
  cases e : look x.1.ro (.pub (.tie p.1 p.2.1 p.2.2)) with
  | some b => simp only [run, E_pure]; rfl
  | none =>
    simp only [run, E_bind]
    refine E_congr _ fun b => ?_
    split
    · exact E_run_fail _ _ _
    · simp only [run, E_pure]; rfl

end E2E.SKC.Li
