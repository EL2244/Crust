import Model.S2.Store
import Model.SK.All
namespace E2E.S2.Pb
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB E2E.S2 E2E.SK
variable {K : Kem1} {α : Type} {p : α → Prop} {s₀ s : ISt K}

def ApEq (s t : ISt K) : Prop := ∀ c, isApart c → look t.ro c = look s.ro c
theorem ApEq.cons (h : ApEq s₀ s) {c : Call K} (hc : ¬ isApart c) (b : Big) {t : ISt K} (e : t.ro = (c, b) :: s.ro) : ApEq s₀ t :=
  fun x hx => by rw [e, SB.look_cons, if_neg fun (a : c = x) => hc (a ▸ hx)]; exact h x hx
theorem ap_under (h : ApEq s₀ s) (n c) {f : ISt K → Big → KP K α} (hf : ∀ t b, ApEq s₀ t → All p (f t b)) : All p (s.under n c f) :=
  fun _ => hf _ _ h
theorem ap_call (h : ApEq s₀ s) (c : Call K) (hc : ¬ isApart c ∨ (own s c).isSome ∨ look s.ro c ≠ none) {f : ISt K → Big → KP K α}
    (hf : ∀ t b, ApEq s₀ t → All p (f t b)) : All p (s.call c f) := by
  cases c with
  | pub u =>
    obtain ⟨b, e⟩ := Option.ne_none_iff_exists'.1 ((hc.resolve_left fun a => a trivial).resolve_left nofun)
    unfold ISt.call; simp only [e]; exact hf _ _ h
  | key v u =>
    cases e1 : s.owner v u with
    | some n => unfold ISt.call; simp only [e1, Option.map_some]; exact ap_under h _ _ hf
    | none =>
      cases e2 : look s.ro (.key v u) with
      | some b => unfold ISt.call; simp only [e1, e2, Option.map_none]; exact hf _ _ h
      | none =>
        have na : ¬ isApart (Call.key v u) :=
          (hc.resolve_right fun a => a.elim (fun a => by simp only [own, e1, Option.map_none] at a; cases a) fun a => a e2)
        unfold ISt.call; simp only [e1, e2, Option.map_none]
        cases u <;> first | exact (na trivial).elim | exact fun b => hf _ b (h.cons na b rfl)
theorem ap_half (h : ApEq s₀ s) (n) {c : KCall K} (hc : ∀ v, ¬ isApart (Call.key v c)) {f : ISt K → KN K → KP K α}
    (hf : ∀ t m, ApEq s₀ t → All p (f t m)) : All p (s.half n c f) := by
  unfold ISt.half
  split
  · exact ap_call h _ (.inl (hc _)) fun t b a => hf t _ a
  · exact hf s _ h
theorem ap_reveal (l) (h : ApEq s₀ s) {f : ISt K → KP K α} (hf : ∀ t, ApEq s₀ t → All p (f t)) : All p (ISt.reveal l s f) := by
  induction l generalizing s with
  | nil => exact hf s h
  | cons x l ih =>
    unfold ISt.reveal; split
    · exact All.fail _
    · exact ih (s := { s with opened := x :: s.opened }) h
theorem ap_expose (h : ApEq s₀ s) (n) {f : ISt K → KP K α} (hf : ∀ t, ApEq s₀ t → All p (f t)) : All p (s.expose n f) := by
  unfold ISt.expose; split
  · exact hf s h
  · exact fun _ => ap_reveal _ h hf
theorem ap_exposeAll (l) (h : ApEq s₀ s) {f : ISt K → KP K α} (hf : ∀ t, ApEq s₀ t → All p (f t)) : All p (ISt.exposeAll l s f) := by
  induction l generalizing s with
  | nil => exact hf s h
  | cons x l ih => exact ap_expose h x fun t a => ih a
theorem ap_tie (h : ApEq s₀ s) (a b) {f : ISt K → Bytes → KP K α} (hf : ∀ t d, ApEq s₀ t → All p (f t d)) : All p (s.tie a b f) := by
  unfold ISt.tie; split
  · exact hf s _ h
  · split
    · exact fun _ => hf _ _ h
    · exact ap_expose h _ fun t x => ap_expose x _ fun t x => hf t _ x
theorem ap_tieAll (l) (h : ApEq s₀ s) {f : ISt K → List Bytes → KP K α} (hf : ∀ t d, ApEq s₀ t → All p (f t d)) :
    All p (ISt.tieAll l s f) := by
  induction l generalizing s f with
  | nil => exact hf s _ h
  | cons x l ih => exact ap_tie h _ _ fun t d a => ih a fun t r a => hf t _ a
theorem ap_comps (th i w l) (h : ApEq s₀ s) {f : ISt K → List (Id × KN K) → KP K α} (hf : ∀ t d, ApEq s₀ t → All p (f t d)) :
    All p (ISt.comps th i w l s f) := by
  induction l generalizing s f with
  | nil => exact hf s _ h
  | cons x l ih =>
    obtain ⟨j, m⟩ := x
    cases m <;> first
      | exact ap_call h _ (.inl id) fun t a x => ih x fun t r x => hf t _ x
      | exact ih h fun t r x => hf t _ x
theorem ap_unlock (cd) (h : ApEq s₀ s) (n) {f : ISt K → KP K α} (hf : ∀ t, ApEq s₀ t → All p (f t)) : All p (s.unlock cd n f) := by
  cases n with
  | vk th i w ids l =>
    unfold ISt.unlock
    refine ap_exposeAll _ h fun t a => ?_
    split
    · exact All.fail _
    · refine hf _ ?_
      cases t.oldest (.vk th i w ids l) with
      | none => exact a
      | some e => exact a.cons (c := .key _ (.stream th i w)) id _ rfl
  | _ => exact hf s h
theorem ap_unlockAll (cd l) (h : ApEq s₀ s) {f : ISt K → KP K α} (hf : ∀ t, ApEq s₀ t → All p (f t)) : All p (ISt.unlockAll cd l s f) := by
  induction l generalizing s with
  | nil => exact hf s h
  | cons x l ih => exact ap_unlock cd h x fun t a => ih a
theorem ap_send (cd) (h : ApEq s₀ s) (n c) {f : ISt K → Big → KP K α} (hf : ∀ t b, ApEq s₀ t → All p (f t b)) : All p (s.send cd n c f) := by
  unfold ISt.send; split
  · exact hf s _ h
  · exact fun x => ap_reveal (s := { s with priv := ((n, c), x) :: s.priv }) _ h fun t a => ap_unlockAll cd _ a fun t a => hf t x a
theorem ap_sendAll (cd l) (h : ApEq s₀ s) {f : ISt K → KP K α} (hf : ∀ t, ApEq s₀ t → All p (f t)) : All p (ISt.sendAll cd l s f) := by
  induction l generalizing s with
  | nil => exact hf s h
  | cons x l ih => exact ap_send cd h _ _ fun t _ a => ih a

theorem boxI_ap (cd : Codec) (s : ISt K) (q : BQ K) (hq : ∀ c ∈ need s q, (own s c).isSome ∨ look s.ro c ≠ none) :
    All (fun r => ApEq s r.2) (boxI cd true s q) := by
  have h : ApEq s s := fun _ _ => rfl
  cases q with
  | hash x => exact fun _ => h
  | ro c => exact ap_call h c (.inr (hq c List.mem_cons_self)) fun _ _ a => a
  | ek p => intro a; cases a <;> first | exact All.fail _ | exact h
  | mention y => exact h
  | tell a => exact h
  | hedge p => exact h
  | sum sk b => exact h
  | derive a c =>
    simp only [boxI]; split
    · next e => exact ap_call h _ (.inr (hq _ (by simp only [need, e, valPt]; exact List.mem_cons_self))) fun _ _ a => a
    · exact h
    · split <;> exact h
    · exact h
  | enc sv tk i j p =>
    simp only [boxI]; split
    · exact h
    · intro a; cases a <;> try exact All.fail _
      dsimp only; split
      · exact All.fail _
      · exact h
  | encTo sv tk i j e =>
    simp only [boxI]; split
    · exact h
    · exact fun _ => h
  | dec p ct => intro a; dsimp only; split <;> first | exact All.fail _ | exact h
  | pair a b i j cx lo hi =>
    simp only [boxI]
    refine ap_half h _ (fun _ => id) fun t u ht => ap_half ht _ (fun _ => id) fun t v ht => ?_
    split <;> exact ht
  | eval a c =>
    simp only [boxI]; split
    · next e => exact ap_call h _ (.inr (hq _ (by simp only [need, e]; exact List.mem_cons_self))) fun _ _ a => a
    · exact ap_send cd h _ _ fun _ _ a => a
    · split
      · exact h
      · intro x; dsimp only; split
        · exact All.fail _
        · exact h
    · exact ap_under h _ _ fun _ _ a => a
  | check a c n tag =>
    simp only [boxI]; split
    · next e => exact ap_call h _ (.inr (hq _ (by simp only [need, e, valPt]; exact List.mem_cons_self))) fun _ _ a => a
    · exact h
  | vkey th i w l =>
    refine ap_comps th i w _ h fun t r a => ?_
    dsimp only; split
    · exact a
    · split
      · exact a
      · exact ap_sendAll cd _ a fun _ a => a
  | «seal» sk th i w m hs =>
    simp only [boxI]; split
    · exact ap_exposeAll _ h fun t a => ap_call a _ (.inl id) fun _ _ a => a
    · exact h
    · exact fun _ => h
    · split
      · exact ap_tieAll _ h fun _ _ a => a
      · exact ap_exposeAll _ h fun _ a => a
theorem all_supp {Q A γ τ : Type} {p : γ → Prop} {T : Prog Q A γ} (h : All p T) {st : Step τ Q A} {t : τ} {r : γ × τ}
    (hr : (T.run st t).Supp r) : p r.1 := by
  induction T generalizing t with
  | ret x => rw [supp_pure hr]; exact h
  | ask q f ih => obtain ⟨u, _, hr⟩ := supp_bind hr; exact ih u.1 (h u.1) hr
  | coin d f ih => obtain ⟨b, _, hr⟩ := supp_bind hr; exact ih b (h b) hr
theorem istep_ap {cd : Codec} {nk cm : Nat} {k : SB.KS K} {q : BQ K} (hq : ∀ c ∈ need s q, (own s c).isSome ∨ look s.ro c ≠ none)
    {y : BA K × RS K} (hy : (istep cd nk cm (s, k) q).Supp y) : ApEq s y.2.1 := by
  obtain ⟨z, hz, rfl⟩ := supp_map hy
  exact all_supp (boxI_ap cd s q hq) hz

end E2E.S2.Pb
