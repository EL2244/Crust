import LateApproval.Proof.Tops.Along

/-! # Approvals at the last moment follow List, so an approved message is signed -/
noncomputable section
namespace LateApproval
open Common Finset Function Classical
open MoulinTables (Profile Listing Name)
variable {p : Profile} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem Along.symm {T : α → β → Prop} {c : Prog Q R α} {c' : Prog Q R β} (h : Along T c c') : Along (fun b a => T a b) c' c := by
  induction h with
  | ret h => exact .ret h
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih

/-- **An invariant under approvals at the last moment.** Only lists that a party has joined are approved. -/
theorem Door.prompt_keeps (d : Door p R) {I : Gate p → σ → Prop} {h : (x : Bytes ⊕ Q) → σ → Prog Q' R' (Two (fun _ => Out) R x × σ)}
    (hash : ∀ z G s, I G s → Leaves (fun r => I G r.2) (h (.inl z) s))
    (give : ∀ j n l G s, I G s → G.joined j n = some l → I { G with given := insert ⟨j, l, l.msg⟩ G.given } s)
    (move : ∀ x G s, I G s → Leaves (fun r => I (G.join (d.joins x r.1)) r.2) (h (.inr x) s))
    (A : Mover R α) {s : σ} (i : I {} s) : Leaves (fun r => I r.1.2 r.2) ((d.gated (d.prompt A)).serve h s) := by
  rw [Door.gated, Door.prompt_eq]
  suffices ∀ (G G' : Gate p) s, G.joined = G'.joined → I G s →
      Leaves (fun r => I r.1.2 r.2) (((Prod.fst <$> A.serve d.prompter G').serve d.step G).serve h s) from this _ _ _ rfl i
  induction A using Prog.induction_do with
  | hp a => exact fun _ _ _ _ i => i
  | hs β l k ih => exact fun G G' s e i b => ih b G G' s e i
  | hc x k ih =>
    intro G G' s e i
    rw [serve_seq, serve_call, map_bind, serve_seq, serve_seq]
    rcases x with z | x
    · simp only [Door.prompter, Door.step, serve_map, serve_call, bind_map_left, Functor.map_map]
      exact Ends.after (hash z G s i) fun r e' => by simpa only [serve_map, Functor.map_map] using ih r.1 G G' r.2 e e'
    · rw [d.prompter_step x e, serve_map, serve_call, bind_map_left]
      refine Ends.after (move x (d.primed x G) s ?_) fun r e' => ih _ _ _ _ (Gate.join_joined ((d.primed_joined x G).trans e) _) e'
      unfold Door.primed
      cases n : d.needs x G with
      | none => exact i
      | some a =>
        obtain ⟨y, -, n⟩ := Option.bind_eq_some_iff.1 n
        obtain ⟨l, u, rfl⟩ := Option.map_eq_some_iff.1 n
        exact give _ _ l G s i u

variable {C : Finset p.Party} {G : Gate p} {L L' : p.Party → Listing p → Prop} {S S' : List Bytes}
/-- With `L j l` for "party `j` has sent List on `l`": the gate knows such lists alone, and a list that all honest signers have sent is signed. -/
structure Full (C : Finset p.Party) (G : Gate p) (L : p.Party → Listing p → Prop) (S : List Bytes) : Prop where
  joined : ∀ j n l, G.joined j n = some l → L j l
  given : ∀ a ∈ G.given, L a.party a.list
  complete : ∀ l : Listing p, (l.signers \ C).Nonempty → (∀ j ∈ l.signers \ C, L j l) → l.msg ∈ S
/-- What one call does, where `x` is the List that it answers, if any. -/
structure Grows (C : Finset p.Party) (x : Option (p.Party × Listing p)) (L L' : p.Party → Listing p → Prop) (S S' : List Bytes) : Prop where
  listed : ∀ j l, L' j l ↔ x = some (j, l) ∨ L j l
  stay : ∀ m ∈ S, m ∈ S'
  completes : ∀ j l, x = some (j, l) → (∀ k ∈ l.signers \ C, L' k l) → l.msg ∈ S'
theorem Full.first (h : ∀ j l, ¬ L j l) : Full C {} L S := ⟨nofun, nofun, fun l ⟨j, hj⟩ a => (h j l (a j hj)).elim⟩
theorem Full.give (h : Full C G L S) {j n l} (e : G.joined j n = some l) : Full C { G with given := insert ⟨j, l, l.msg⟩ G.given } L S :=
  ⟨h.joined, fun a ha => ha.elim (fun z => z ▸ h.joined j n l e) (h.given a), h.complete⟩
theorem Full.grow (h : Full C G L S) {x} (g : Grows C x L L' S S') : Full C (G.join x) L' S' := by
  have old {j l} (e : L j l) : L' j l := (g.listed j l).2 (.inr e)
  refine ⟨fun j n l e => ?_, fun a e => old (h.given a (G.join_given x ▸ e)), fun l ne a => ?_⟩
  · rcases x with _ | ⟨k, t⟩
    · exact old (h.joined j n l e)
    · by_cases z : j = k
      · subst z
        by_cases y : n = t.coin
        · subst y
          simp only [Gate.join, update_self, Option.some.injEq] at e
          exact (g.listed j l).2 (.inl (by rw [e]))
        · simp only [Gate.join, update_self, update_of_ne y] at e
          exact old (h.joined j n l e)
      · simp only [Gate.join, update_of_ne z] at e
        exact old (h.joined j n l e)
  · by_cases z : ∃ j, x = some (j, l)
    · exact z.elim fun j e => g.completes j l e a
    · exact g.stay _ (h.complete l ne fun j hj => ((g.listed j l).1 (a j hj)).resolve_left fun e => z ⟨j, e⟩)
/-- **An approved message is signed,** since each set of `T` preparers has an honest member. -/
theorem Full.signed (h : Full C G L S) (overlap : #p.preparers + p.f < 2 * p.T) (hC : #C ≤ p.f) {msg} (a : G.Approved C msg) : msg ∈ S := by
  obtain ⟨l, rfl, sub, size, a⟩ := a
  refine h.complete l (sdiff_nonempty.2 fun e => ?_) fun j hj => h.given _ (a j hj)
  have := card_le_card sub; have := card_le_card e
  omega

end LateApproval
