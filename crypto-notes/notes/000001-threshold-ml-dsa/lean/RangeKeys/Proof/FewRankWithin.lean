import RangeKeys.Proof.FewRankSim
/-! # Few sessions asked, few sessions touched -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Q K α β : Type} {R : Q → Type} [DecidableEq K]

theorem leavesAnd {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw _ k ih => exact fun b => ih b (h b) (h' b)
  | ask _ k ih => exact fun b => ih b (h b) (h' b)
theorem onlyMono {ok ok' : Q → Prop} {p : Prog Q R α} (h : Only ok p) (i : ∀ x, ok x → ok' x) : Only ok' p := by
  induction p with
  | ret => trivial
  | draw _ k ih => exact fun x => ih x (h x)
  | ask x k ih => exact ⟨i x h.1, fun r => ih r (h.2 r)⟩
section Generic
variable (touch : Q → Option K) (u : ℕ)
/-- `RankWithin`, with a test `P` of the result and the order at the end. -/
def WThen : List K → Prog Q R α → (α → List K → Prop) → Prop
  | o, .ret a, P => P a o
  | o, .draw _ k, P => ∀ b, WThen o (k b) P
  | o, .ask x k, P => (grow touch o x).length ≤ u ∧ ∀ r, WThen (grow touch o x) (k r) P
variable {touch u}
theorem wthen_mono {o : List K} {q : Prog Q R α} {P P' : α → List K → Prop} (h : WThen touch u o q P)
    (i : ∀ a o', P a o' → P' a o') : WThen touch u o q P' := by
  induction q generalizing o with
  | ret a => exact i a o h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem within_bind {o : List K} {q : Prog Q R α} {f : α → Prog Q R β} (h : WThen touch u o q fun a o' => RankWithin touch u o' (f a)) :
    RankWithin touch u o (q >>= f) := by
  induction q generalizing o with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem grow_sub {S : Finset K} {o : List K} {x : Q} (hx : ∀ κ, touch x = some κ → κ ∈ S) (ho : ∀ κ ∈ o, κ ∈ S) (nd : o.Nodup) :
    (grow touch o x).Nodup ∧ ∀ κ ∈ grow touch o x, κ ∈ S := by
  unfold grow; split
  · rename_i κ e; split
    · exact ⟨nd, ho⟩
    · rename_i n
      exact ⟨nd.append (List.nodup_singleton κ) (by simpa using n), fun c hc => by
        rcases List.mem_append.1 hc with h | h
        · exact ho c h
        · rw [List.mem_singleton.1 h]; exact hx κ e⟩
  · exact ⟨nd, ho⟩
theorem length_le {S : Finset K} {o : List K} (nd : o.Nodup) (ho : ∀ κ ∈ o, κ ∈ S) : o.length ≤ #S := by
  rw [← List.toFinset_card_of_nodup nd]; exact card_le_card fun κ h => ho κ (List.mem_toFinset.1 h)
theorem then_of {S : Finset K} (hS : #S ≤ u) {q : Prog Q R α} (hq : Only (fun y => ∀ κ, touch y = some κ → κ ∈ S) q) :
    ∀ {o : List K}, o.Nodup → (∀ κ ∈ o, κ ∈ S) → WThen touch u o q fun _ o' => o'.Nodup ∧ ∀ κ ∈ o', κ ∈ S := by
  induction q with
  | ret a => exact fun nd ho => ⟨nd, ho⟩
  | draw l k ih => exact fun nd ho b => ih b (hq b) nd ho
  | ask x k ih =>
    intro o nd ho
    obtain ⟨g1, g2⟩ := grow_sub hq.1 ho nd
    exact ⟨(length_le g1 g2).trans hS, fun r => ih r (hq.2 r) g1 g2⟩
end Generic

section Names
variable {Q : Type} {R : Q → Type} (session : Q → Option (Fin G.U))
def noting (x : Q) (S : Finset (Fin G.U)) : Prog Q R (R x × Finset (Fin G.U)) := (·, (session x).elim S (insert · S)) <$> call x
theorem noting_grows (p : Prog Q R α) (S : Finset (Fin G.U)) : Leaves (fun r => S ⊆ r.2) (p.serve (noting session) S) := by
  induction p generalizing S with
  | ret a => exact subset_refl _
  | draw l k ih => exact fun b => ih b S
  | ask x k ih =>
    have sub : S ⊆ (session x).elim S (insert · S) := by cases session x <;> simp [Option.elim]
    exact fun r => leaves_mono (ih r _) fun y h => subset_trans sub h
theorem leaves_some [∀ x, Nonempty (R x)] {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : ∃ a, P a := by
  induction p with
  | ret a => exact ⟨a, h⟩
  | draw l k ih => exact ih l.support_nonempty.some (h _)
  | ask x k ih => exact ih (Classical.arbitrary _) (h _)
end Names

instance replyNonempty (x : RangeKeys.Move G) : Nonempty x.Reply := by cases x <;> exact ⟨default⟩
theorem host_touch (a : Rho × Mat) (x : RangeKeys.Move G) (s : RangeKeys.State G) :
    Only (fun y => ∀ κ, touchQ y = some κ → asked x = some κ) (RangeKeys.host a x s) := by
  cases x with
  | hash y => exact only_map _ (only_call fun κ h => by cases h)
  | commit e op => exact only_map _ (only_call fun κ h => by cases h)
  | ask κ l y =>
    simp only [RangeKeys.host]; split
    · trivial
    · refine only_via (act_here a s κ l y).1 fun z hz => only_call fun c h => ?_
      cases z with
      | openings c' π w l' => simp only [touchQ, sess, Option.some.injEq] at h; subst h; exact congrArg some (show c' = κ from hz).symm
      | response c' π v l' d => simp only [touchQ, sess, Option.some.injEq] at h; subst h; exact congrArg some (show c' = κ from hz).symm
      | _ => cases h
  | sign i m => simp only [RangeKeys.host]; split; exacts [only_map _ (only_call fun κ h => by cases h), trivial]
theorem within_serve (a : Rho × Mat) (u : ℕ) (P : Prog (RangeKeys.Move G) RangeKeys.Move.Reply β) :
    ∀ (s : RangeKeys.State G) (o : List (Fin G.U)) (S : Finset (Fin G.U)), o.Nodup → (∀ κ ∈ o, κ ∈ S) →
      Leaves (#·.2 ≤ u) (P.serve (noting asked) S) → RankWithin touchQ u o (P.serve (RangeKeys.host a) s) := by
  induction P with
  | ret b => exact fun _ _ _ _ _ _ => trivial
  | draw l k ih => exact fun s o S nd ho h b => ih b s o S nd ho (h b)
  | ask x k ih =>
    intro s o S nd ho h
    let S' := (asked x).elim S (insert · S)
    have sub : S ⊆ S' := by cases e : asked x <;> simp [S', e, Option.elim]
    have lS : #S' ≤ u := by
      obtain ⟨r, hr1, hr2⟩ := leaves_some (R := RangeKeys.Move.Reply)
        (leavesAnd (h (Classical.arbitrary x.Reply)) (noting_grows asked (k (Classical.arbitrary x.Reply)) S'))
      exact (card_le_card hr2).trans hr1
    have hx : Only (fun y => ∀ κ, touchQ y = some κ → κ ∈ S') (RangeKeys.host a x s) :=
      onlyMono (host_touch a x s) fun y hy κ e => by
        have := hy κ e; simp [S', this, Option.elim]
    show RankWithin touchQ u o (RangeKeys.host a x s >>= fun r => (k r.1).serve (RangeKeys.host a) r.2)
    refine within_bind (wthen_mono (then_of lS hx nd fun κ hκ => sub (ho κ hκ)) fun r o' ⟨n1, n2⟩ => ih r.1 r.2 o' S' n1 n2 (h r.1))
theorem within_names (a : Rho × Mat) (u : ℕ) (P : Prog (RangeKeys.Move G) RangeKeys.Move.Reply β)
    (h : Names asked P u) (s) : RankWithin touchQ u [] (P.serve (RangeKeys.host a) s) :=
  within_serve a u P s [] ∅ List.nodup_nil (fun _ h => by cases h) h
end RangeKeys.Lists
