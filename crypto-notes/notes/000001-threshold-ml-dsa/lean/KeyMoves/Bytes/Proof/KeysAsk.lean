import KeyMoves.Bytes.Proof.KeysSlots

/-! # Bytes and symbols: requests and salts of loads -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

theorem ite_bind' {α β : Type} (c : Prop) [Decidable c] (o : Option α) (g : α → Option β) :
    (if c then o.bind g else none) = o.bind fun a => if c then g a else none := by split <;> simp
/-- The end of an act that signs nothing and binds no cell. -/
theorem Case.Post.unsigned {X : Case F} {C i k u v s s' tr y S a c} (b : X.Base C k u s s' tr) (le : u.book ≤ v.book) (signed : v.signed = u.signed) (vals : a.1 = c.1)
    (rel : X.Rel v.book a.2.2 c.2) (bound : c.2.bound = s'.bound) (sigs : c.2.logs.sigs = s'.logs.sigs) (sound : ∀ σ, S c σ → X.Sound c.2 (s' :: tr) σ)
    (linked : (∀ k, ¬ S c (.cap k)) ∨ X.Linked c.2 v) (out : a.2.1 = Tr.join y a.2.1 []) (form : ∀ e, (∀ σ, u.book.Has σ → Prompt σ → e.book.Has σ) →
      X.Says C i v.book c.2 e (Tr.form X.G s'.veil c.2.veil y) fun l' e' => l' = a.2.1 ∧ ∀ σ, S c σ → v.book.Has σ → Prompt σ → e'.book.Has σ) :
    X.Post C i u s' tr y S v a c := by
  have d : c.2.logs.sigs.drop s'.logs.sigs.length = [] := by rw [sigs, List.drop_length]
  exact ⟨vals, rel, fun z m => le.2 ((b.sealed z).2 (bound ▸ m)), sound, linked, by rw [d]; nofun, by rw [d]; exact signed, a.2.1, by rw [d]; exact out, form⟩

theorem step_drawSalt' (p R d) : X.StepOk C i (.drawSalt p R d) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le m => by
  have f := b.fine
  have hR : X.Name u₁.book R (b₀.name X.G R) := (st.kept.mono (by simp [Act.strings])).name.up le
  have hd : X.Name u₁.book d (b₀.name X.G d) := (st.kept.mono (by simp [Act.strings])).name.up le
  have L := b.rel.place p
  refine ⟨fun _ _ => False, .of ?_⟩
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, drawSalt, KeyMoves.drawSalt, val_bind, val_guard, val_pure]
  refine .bind (member_sim b.rel) fun u₂ a c _ n₂ h₂ => .bind (admitted_sim b.rel f hd) fun u₃ ⟨a₁, a₂, a₃⟩ ⟨c₁, c₂, c₃⟩ _ n₃ h₃ => ?_
  refine .bind (Sim.guard ?_) fun u₄ _ _ _ n₄ _ => .given (nonce_gives h₂.2.2.1.lt) fun u₅ n₅ q => .pure ?_
  · have := lookup_rel L.rows f hR
    rw [h₃.2.2.2.1.kind]
    revert this; generalize (s.place p).rows.lookup R = x, (s'.place p).rows.lookup (b₀.name X.G R) = y
    rintro (_ | _) <;> simp
  have n := (n₂.trans n₃).trans (n₄.trans n₅)
  have L' := L.up n.fine n.le
  refine .unsigned b n.le n.signed rfl ((b.rel.up n.fine n.le).put { L' with
    count := congrArg (· + 1) L.count, salt := .some ⟨by rw [L.count]; exact stays_nonce q n.wf.fit, hR.up n.le, hd.up n.le⟩ }) rfl rfl nofun (.inl nofun) (by simp [Tr.join]) fun e _ => ?_
  simp only [Tr.form, veil_count, L.count]
  exact (Says.get n.fine q (by simp [Open]) nofun).map fun _ _ _ r => ⟨by rw [r.1], nofun⟩

theorem step_ask' (p K j l) : X.StepOk C i (.ask p K j l) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le m => by
  have f := b.fine
  have L := b.rel.place p
  have hl : X.Stays u₁.book (fun c => l.map (c.name X.G)) (l.map (b₀.name X.G)) := fun c l' g =>
    List.map_congr_left fun d e => (st.kept.mono (by simpa [Act.strings] using e)).name c (le.trans l') g
  obtain ⟨n, hn⟩ : ∃ n, n = ((s.place p).kept K j).getD (s.place p).count := ⟨_, rfl⟩
  refine ⟨fun _ σ => σ = .cap (.kept p (X.G.com K) j n) ∨ σ = .sec (.kept p (X.G.com K) j n), ?_⟩
  simp only [Book.act, Tr.Capped, step, KeyMoves.step, askLine, KeyMoves.ask, val_bind, val_guard, val_pure, ite_bind', veil_kept, veil_count, L.kept, L.count, ← hn]
  refine .bind (member_sim b.rel) fun u₂ ⟨own, a₂, a₃⟩ ⟨c₁, c₂, c₃⟩ _ n₂ ⟨e₁, e₂, sits, _⟩ => ?_
  dsimp only at e₁ e₂ sits; subst e₁ e₂
  refine .bind (Sim.guard (and_congr X.G.com_ok.symm (by simp))) fun u₃ _ _ _ n₃ ⟨⟨ok, line⟩, ok', line'⟩ => ?_
  by_cases cap : F.cap ≤ n
  · rw [if_neg (not_not.2 cap)]; exact .of (.bind (o := (none : Option Unit)) (g := fun _ => none) (R := fun _ _ _ => True) (encaps_capped cap) nofun)
  rw [if_pos cap]
  have n₃ := n₂.trans n₃
  have mode : u₁.mode.toward = towardOf X.G s p K := by rw [m]; rfl
  refine .sure (.given (encaps_gives sits.lt (not_le.1 cap) (aimed_of b sits mode (n₃.toGrows.mono fun _ => .inl) n₃.wf n₃.fine (.inr rfl) ok hn
    ⟨.inr (.inl rfl), .inr (.inr rfl)⟩)) fun u₄ n₄ q₄ => .given (nonce_gives sits.lt) fun u₅ n₅ q₅ => .pure ?_)
  have g := ((n₃.toGrows.mono fun _ => .inl).trans n₄.toGrows).trans n₅.toGrows
  have q₄ := q₄.up n₅.le
  have L' := L.up n₅.fine g.le
  have j128 : j < 256 := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 line
    have := mem_Icc.1 (Com.mem_all_of_line hx); have := ok.2.1; omega
  have lt : n < (s.place p).count + 1 := by
    rcases d : (s.place p).kept K j with _ | n' <;> rw [d] at hn <;> subst hn
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (L.count ▸ (b.sound _ (L.caps _ _ _ ((L.kept K j).trans d)) _ _ _ _ rfl).1)
  refine .unsigned b g.le ((n₅.signed.trans n₄.signed).trans n₃.signed) rfl ((b.rel.up n₅.fine g.le).put { L' with
    count := congrArg (· + 1) L.count, kept := fun K' j' => ?_, asked := fun a => ?_, caps := fun K' j' a e => ?_ }) rfl rfl (fun σ e => ?_)
    (.inr (linked_after b sits mode g n₅.wf n₅.fine (fun q => ?_) (fun q => ?_) fun q K' j' a e => ?_)) (by simp [Tr.join]) fun e _ => ?_
  · simp only [Local.keep, List.mem_singleton, Prod.mk.injEq, X.G.com_inj.eq_iff, L.kept, L.count]
  · by_cases c : a = (s.place p).count
    · subst c; simp only [update_self]
      refine .some ⟨by simp; omega, fun c l' e => ?_, ?_, by rw [show (256 * n + j) / 256 = n by omega]; omega⟩
      · simp only [Book.request, hl c (g.le.trans l') e, stays_nonce q₅ n₅.wf.fit c l' e, stays_ct q₄ n₅.wf.fit c l' e, X.G.com_inj.eq_iff, Local.toward, L.kept,
          L.count, ← hn]
      · simp only [Local.toward, L.kept, L.count, ← hn, show (256 * n + j) / 256 = n by omega]
    · simp only [update_of_ne c]; exact L'.asked a
  · simp only [Local.keep, List.mem_singleton, Prod.mk.injEq] at e
    split at e
    · next c => obtain ⟨rfl, rfl⟩ := c; rw [L.kept, L.count, ← hn] at e; cases e; exact q₄
    · exact L'.caps _ _ _ e
  · rcases e with rfl | rfl <;> rintro _ _ _ _ ⟨⟩ <;> exact ⟨by simpa [Local.keep, L.count] using lt, ok', by simp [Local.keep, sits.seat'], line'⟩
  · rw [State.put_place]; split
    · next c => rw [c]; rfl
    · rfl
  · rw [State.put_place]; split
    · next c => rw [c]; exact Nat.le_succ _
    · rfl
  · rcases e with e | e | e
    · exact (e.2.1 trivial).elim
    · cases e; simpa [Local.keep, L.count] using lt
    · cases e
  · simp only [Tr.form, veil_count, veil_asked, L.count, State.put_self, update_self, Option.elim_some, Local.toward, L.kept, ← hn]
    refine (Says.get n₅.fine q₅ (by simp [Open, Local.keep, L.count]) nofun).bind fun _ e₁ _ r₁ => (Says.get n₅.fine q₄ trivial nofun).bind fun _ e₂ _ r₂ =>
      .pure fun e₃ l₃ => ⟨by rw [r₁.1, r₂.1]; rfl, ?_⟩
    rintro _ (rfl | rfl) _ pr
    exacts [r₂.2.up l₃, pr.elim]

end KeyMoves.Bytes
