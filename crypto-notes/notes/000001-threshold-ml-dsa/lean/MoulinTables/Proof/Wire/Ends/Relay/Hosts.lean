import MoulinTables.Proof.Wire.Ends.Relay.Records
import MoulinTables.Proof.Wire.Ends.Relay.Runs

/-! # What the outcomes of a call keep, the hosts below the two sides, and the walk along released positions -/
noncomputable section
namespace MoulinTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinCores.Wire.Relay (both byG)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {B B' : Book p} {V V' : Vault p} {α : Type}

theorem goes_sound (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (h : B.Sound C C') {ans x r} (e : Goes g key ans C C' Q B V x r B' V') :
    B'.Sound C C' := by
  have grow {B' : Book p} a b c d e f : B'.Sound C C' := h.fades (.grow h.toLocal a b c d e f)
  cases e with
  | refused | known | plus => exact h
  | key => exact grow rfl rfl rfl rfl (fun _ e => e) fun _ e => e
  | nonce | kit | coin => exact grow rfl rfl rfl rfl (Set.subset_insert ..) fun _ e => e
  | commit => exact grow rfl rfl rfl rfl (fun _ e => e) (Set.subset_insert ..)
  | hold _ a b c => exact h.fades (Fades.one h.toLocal B.took ⟨(mem_sdiff.1 a).2, b⟩ (by simp [In, c]) (by simp [c]) (by rintro a rfl; simp))
  | take a b => exact h.fades (Fades.one h.toLocal _ (h.honest _ _ (by simp [a])) (by simp [In, a]) (by simp [a]) (by rintro a ⟨⟩ _; exact b))
  | list t a => exact h.list t a
  | complete t a => exact h.completed ok hC hf t a _ _
  | shut | close | spendIn => exact h.fades (.close h.toLocal ..)
  | step ho hd _ hc _ a => exact h.step ho hd.2.1 hc a.symm
  | masks ho hd _ hc _ hr a d =>
    refine h.masks ho hd.2.1 hc hr a ?_ _
    have u := hd.2.1; have w := d.length_eq
    rw [List.length_zip, List.length_take, List.length_drop, min_eq_left (Nat.le_sub_of_add_le' u), hc, min_self] at w
    rw [List.length_zip, hc]; exact min_eq_left w.le
  | ask hr _ _ a b => exact h.ask hr a b _
  | reclaim ho _ a => exact h.fades (.reclaim h.toLocal ho a)
  | spend a b => exact h.fades (Fades.one h.toLocal B.took (h.honest _ _ a) b (fun _ => rfl) (by simp))
  | restart => exact h.fades (.restart h.toLocal _)
/-- The reply shows a value of a complete step. -/
def Loud : (x : Call p) → x.Reply → Prop | .list .., some (some _) | .step .., some (some _) | .ask _, some _ => True | _, _ => False
theorem goes_keeps {ans x r F} (e : Goes g key ans C F Q B V x r B' V') : B.made ⊆ B'.made ∧ Keeps' B V V' ∧ (B.key ≠ none → B'.key = B.key) ∧
    ((∀ a s, x ≠ .commit a s) → B'.committed = B.committed) := by
  have s : Keeps' B V V := .grown (.refl V)
  cases e with
  | key a => exact ⟨fun _ e => e, s, fun e => (e a).elim, fun _ => rfl⟩
  | nonce _ a => exact ⟨Set.subset_insert .., ⟨s.1, fun _ e => update_of_ne (by rintro rfl; exact a e) .., s.3, s.4⟩, fun _ => rfl, fun _ => rfl⟩
  | kit _ a => exact ⟨Set.subset_insert .., ⟨s.1, s.2, fun _ e => update_of_ne (by rintro rfl; exact a e) .., s.4⟩, fun _ => rfl, fun _ => rfl⟩
  | coin _ a => exact ⟨Set.subset_insert .., ⟨fun _ e => update_of_ne (by rintro rfl; exact a e) .., s.2, s.3, s.4⟩, fun _ => rfl, fun _ => rfl⟩
  | commit => exact ⟨fun _ e => e, s, fun _ => rfl, fun e => (e _ _ rfl).elim⟩
  | plus _ a => exact ⟨fun _ e => e, .grown a, fun _ => rfl, fun _ => rfl⟩
  | shut _ _ a | step _ _ a | masks _ _ a => exact ⟨fun _ e => e, .grown a, fun _ => rfl, fun _ => rfl⟩
  | _ => exact ⟨fun _ e => e, s, fun _ => rfl, fun _ => rfl⟩
theorem goes_quiet (h : B.Sound C C') {ans x r} (e : Goes g key ans C C' Q B V x r B' V') (q : ¬ Loud x r) {M : Notes R} {t}
    (k : Known g C key B V M t) : Known g C key B' V' M t := by
  have f := goes_keeps e
  suffices B'.records = B.records ∧ ∀ n r, B.records n = some r → ∀ v, v.list = r.list → (B'.Agreed C v ↔ B.Agreed C v) from
    k.quiet this.1 f.1 this.2 f.2.1 ⟨rfl, rfl, rfl⟩ rfl
  have one {j f n o} (a : ∀ m r, B.records m = some r → o.view.list = r.list → ¬ ((B.setMarks j f).send j n o).Agreed C o.view) :
      ∀ m r, B.records m = some r → ∀ v, v.list = r.list → (((B.setMarks j f).send j n o).Agreed C v ↔ B.Agreed C v) := fun m r b v c => by
    by_cases z : v = o.view
    · subst z; exact iff_of_false (a m r b c) fun u => a m r b c (Agreed.send (B := B.setMarks j f) u)
    · exact agreed_send (B := B.setMarks j f) z
  cases e with
  | complete | masks | ask => exact (q trivial).elim
  | list _ a => exact ⟨rfl, one fun _ _ _ _ => a⟩
  | step ho _ _ _ _ a =>
    refine ⟨rfl, one fun m r b c => a.resolve_left fun u => ?_⟩
    rw [← (h.opened _ _ _ ho).2.1, show _ = r.list from c, (h.records m r b).1, b] at u; cases u
  | _ => exact ⟨rfl, fun _ _ _ _ _ => Iff.rfl⟩

variable (g C C' Q key)
theorem below_post (z : Bytes) (t) : lawWith (below (R := R) g C C') (post (.inl z)) t = .pure (g z, t) :=
  (lawWith_call ..).trans (below_hash g C C' z t)
theorem below_early (c : Code p α) (V : Vault p) (t) : lawWith (below (R := R) g C C') (c.serve (early (fun z => post (.inl z)) key) V) t =
    (lawWith (beside g (half key)) c V).map (·, t) := by
  induction c using Prog.induction_do generalizing V with
  | hp a => simp only [serve_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z k ih =>
    rw [serve_seq, serve_call, lawWith_seq, lawWith_call_seq, PMF.map_bind]
    rcases z with z | z
    · simp only [early, lawWith_map]; erw [below_post]; simp only [beside, PMF.pure_map, PMF.pure_bind]; exact ih _ _
    · simp only [early, beside, half]
      split_ifs
      · simp only [lawWith_sample, PMF.bind_map, comp_def, ih]
      · simp only [lawWith_pure, PMF.pure_bind, ih]
theorem below_call (x : Post R) (t) : lawWith (below g C C') (post (.inr x)) t =
    (lawWith (both Table.law (byG g)) (lockBoard C C' x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem above_hash (z : Bytes) (u) : lawWith (above (R := R) g C C' Q key) (pass (.inl z)) u = .pure (g z, u) := by
  simp only [pass, lawWith_call, above, both, ideal', PMF.pure_map]
theorem above_call (x : Call p) (u) : lawWith (above (R := R) g C C' Q key) (pass (.inr x)) u =
    (lawWith (beside g (Vault.answer key)) (Book.step C C' Q x u.2.1) u.2.2).map fun o => (o.1.1, u.1, o.1.2, o.2) := by
  simp only [pass, lawWith_call, above, both, ideal', PMF.map_comp]; rfl
theorem above_via (x : Call p) (r : x.Reply) (c : Code p α) (T B V) (hk : B.key ≠ none) :
    lawWith (above (R := R) g C C' Q key) (c.via fun | .inl z => pass (.inl z) | .inr z => echo x r z) (T, B, V) =
      (lawWith (beside g (echoed key x r)) c V).map fun o => (o.1, T, B, o.2) := by
  induction c using Prog.induction_do generalizing V with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z k ih =>
    rw [via_bind, via_call, lawWith_seq, lawWith_call_seq, PMF.map_bind]
    rcases z with z | z
    · erw [above_hash]; simp only [beside, PMF.pure_bind]; exact ih _ _
    · have : lawWith (above (R := R) g C C' Q key) (echo x r z) (T, B, V) = (echoed key x r z V).map fun o => (o.1, T, B, o.2) := by
        have pl (κ l i) : lawWith (above (R := R) g C C' Q key) (pass (.inr (.plus κ l i))) (T, B, V) =
            (Vault.answer key (.plus κ l i) V).map fun o => (o.1, T, B, o.2) := by
          obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk
          rw [above_call]; simp only [Book.step, e, act, lawWith_map, PMF.map_comp]; erw [law_vault]; rfl
        cases z with
        | plus => rw [echoed_plus]; cases x <;> exact pl ..
        | _ => cases x <;> simp only [echo, echoed, lawWith_pure, PMF.pure_map]
      exact (congrArg (PMF.bind · _) this).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun o => ih _ _)))
theorem above_copy (F) (x : Call p) (r : x.Reply) (D : Book p) (T B V) (hk : D.key ≠ none → B.key ≠ none) :
    lawWith (above (R := R) g C C' Q key) (copy C Q F x r D) (T, B, V) =
      (lawWith (beside g (echoed key x r)) (Book.step C F Q x D) V).map fun o => (o.1, T, B, o.2) := by
  by_cases e : D.key = none
  · simp only [copy, Book.step, e]
    cases x with
    | key =>
      dsimp only; split_ifs
      · simp only [via_pure, lawWith_pure, PMF.pure_map]
      · simp only [via_map, vault, via_call, lawWith_map, lawWith_call, beside, echo, echoed, lawWith_pure, PMF.pure_map]
    | _ => simp only [via_pure, lawWith_pure, PMF.pure_map]
  · exact above_via g C C' Q key x r _ T B V (hk e)

end MoulinTables.Wire.Ends.Relay
