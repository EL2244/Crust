import HelpersCores.Wire.Statement.Game
import HelpersCores.Proof.Join
/-! # What a step of the book keeps -/
noncomputable section
namespace HelpersCores.Wire
open Classical Function Common Common.KeyOnly
open NunatakCores (Profile Parties Item Plan Vault Name Request)
open NunatakCores.Plain (Widths Ask Seen Safe truly draw_stays direct_arc)
variable {p : Profile} {Γ : Parties} {L : Locks} {ω : Widths} {Q : ℕ} {g : Bytes → Out} {key : Key} {B B' : Book p Γ} {c : Cells Γ L} {s : Seen p} {V : Vault p}
  {α β : Type}

/-- Each result meets `P`, whatever the replies. -/
def Ends {X : Type} {R : X → Type} (P : α → Prop) : Prog X R α → Prop
  | .ret a => P a | .draw _ f => ∀ b, Ends P (f b) | .ask _ f => ∀ r, Ends P (f r)
theorem Ends.ite {X : Type} {R : X → Type} {P : α → Prop} {C : Prop} {_ : Decidable C} {a b : Prog X R α} (ha : C → Ends P a) (hb : ¬ C → Ends P b) :
    Ends P (if C then a else b) := by split_ifs with h; exacts [ha h, hb h]
theorem Ends.lift {x : Prog (Ask p) Ask.Reply (β × NunatakCores.Plain.Book p Γ)} {P : β × Book p Γ → Prop} (h : Ends (fun r => P (r.1, { B with toBook := r.2 })) x) :
    Ends P (B.lift (L := L) x) := by
  induction x with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask y f ih => exact fun r => ih r (h r)
theorem goes_and {Φ : α → Cells Γ L → Seen p → Vault p → Prop} {P : α → Prop} {x : Code p Γ L α} (h : Goes ω Q g key Φ x c s V) (h' : Ends P x) :
    Goes ω Q g key (fun a c s V => Φ a c s V ∧ P a) x c s V := by
  induction x generalizing c s V with
  | ret a => exact ⟨h, h'⟩
  | draw l f ih => exact fun b => ih b (h b) (h' b)
  | ask y f ih => cases y with
    | old x => exact ⟨h.1, fun r hr => ih _ (h.2 r hr) (h' _)⟩
    | stored π κ => exact ⟨h.1, ih _ h.2 (h' _)⟩
    | lock y => exact fun r hr => ih _ (h r hr) (h' _)

/-! ## The secrets -/
variable (ω key s V) in
structure Stable (s' : Seen p) (V' : Vault p) : Prop where
  tried : ∀ a, (s.tries a).number ≠ none → (s'.tries a).number ≠ none ∧ (s'.tries a).plan = (s.tries a).plan ∧ s'.draw V' a = s.draw V a
  scene : ∀ a, (s.tries a).number ≠ none → (s.births (s.tries a).plan.nonce).arc ≠ none →
    (s'.births (s.tries a).plan.nonce).arc ≠ none ∧ ∀ ν, s'.scene ω key.1.2 a ν = s.scene ω key.1.2 a ν
  nonce : ∀ m, s.hold (.nonce m) ≠ .unborn → s'.hold (.nonce m) ≠ .unborn ∧ V'.nonces m = V.nonces m
theorem Stable.refl : Stable ω key s V s V := ⟨fun _ h => ⟨h, rfl, rfl⟩, fun _ _ h => ⟨h, fun _ => rfl⟩, fun _ h => ⟨h, rfl⟩⟩
theorem Stable.trans {s' s'' V' V''} (h : Stable ω key s V s' V') (h' : Stable ω key s' V' s'' V'') : Stable ω key s V s'' V'' where
  tried a e := let ⟨x, y, z⟩ := h.tried a e; let ⟨x', y', z'⟩ := h'.tried a x; ⟨x', y'.trans y, z'.trans z⟩
  scene a e e' := by
    obtain ⟨x, y, -⟩ := h.tried a e
    obtain ⟨u, v⟩ := h.scene a e e'
    obtain ⟨u', v'⟩ := h'.scene a x (y ▸ u)
    exact ⟨y ▸ u', fun ν => (v' ν).trans (v ν)⟩
  nonce m e := let ⟨x, y⟩ := h.nonce m e; let ⟨x', y'⟩ := h'.nonce m x; ⟨x', y'.trans y⟩
theorem Stable.note (w : s.Wf ω Q) (cp : ∀ a, V.copies a = none) {x : Ask p} (h : s.Allows ω Q x) {r} (hr : r ∈ (truly ω g key x s V).support) :
    Stable ω key s V (s.note x r.1) r.2 where
  tried a e := let ⟨x1, x2, _⟩ := Seen.note_entered h r.1 e; ⟨x1.trans_ne e, x2, (draw_stays w cp h hr).2 a e⟩
  scene a e e' := by
    obtain ⟨-, x2, x3, -⟩ := Seen.note_entered h r.1 e
    have := NunatakCores.Plain.Late.start_note w h r.1 e (by rintro v U rfl; exact e' h.2.1)
    simp only [Seen.start, NunatakCores.Plain.Start.mk.injEq] at this
    exact ⟨this.1 ▸ e', fun ν => by simp only [Seen.scene, x2, x3, this.1, this.2]⟩
  nonce m e := by
    refine ⟨?_, ?_⟩
    · cases x <;> simp only [Seen.note, Seen.mark] <;> first | exact e | (split_ifs <;> simp [e])
    cases x with
    | showNonce | showBlock | spoil | release | settle => rw [(PMF.mem_support_pure_iff _ _).1 hr]
    | low | resp | block | enter => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
    | arc n v U => rw [truly, direct_arc, if_pos (cp _)] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
    | nonce n => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact update_of_ne (by rintro rfl; exact e h.1) ..
    | early n => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact update_of_ne (by rintro rfl; exact e h) ..
theorem wf_shown (w : s.Wf ω Q) {P : Item p → Prop} (hP : ∀ y, P y → s.Takes y) : (s.mark P .shown).Wf ω Q := by
  have old {y k} (e : (s.mark P .shown).hold y = k) (hk : k ≠ .shown) : s.hold y = k := by
    simp only [Seen.mark] at e; split_ifs at e
    exacts [absurd e.symm hk, e]
  refine { w with
    held := fun y a e => w.held y a (old e nofun), read := fun y a c e => w.read y a c (old e nofun), spoiled := fun y a e => ?_, born := fun a y n hy => ?_ }
  · obtain ⟨a1, a2, a3⟩ := w.spoiled y a (old e nofun)
    refine ⟨a1, a2, fun z hz => (if_neg fun u => ?_).trans (a3 z hz)⟩
    rcases (hP z u).cases with u | ⟨_, u⟩ <;> simp [a3 z hz] at u
  · simp only [Seen.mark]; split_ifs
    exacts [by simp, w.born a y n hy]
theorem goes_stable {Φ : α → Cells Γ L → Seen p → Vault p → Prop} {x : Code p Γ L α} (h : Goes ω Q g key Φ x c s V) (w : s.Wf ω Q) (cp : ∀ a, V.copies a = none) :
    Goes ω Q g key (fun a c s' V' => Φ a c s' V' ∧ Stable ω key s V s' V') x c s V := by
  induction x generalizing c s V with
  | ret a => exact ⟨h, .refl⟩
  | draw l f ih => exact fun b => ih b (h b) w cp
  | ask y f ih => cases y with
    | old x => exact ⟨h.1, fun r hr => (ih _ (h.2 r hr) (w.note h.1.1 _) ((draw_stays w cp h.1.1 hr).1 ▸ cp)).mono fun _ _ _ _ e =>
        ⟨e.1, (Stable.note w cp h.1.1 hr).trans e.2⟩⟩
    | stored π κ => exact ⟨h.1, (ih _ h.2 (wf_shown w h.1) cp).mono fun _ _ _ _ e => ⟨e.1, Stable.trans (s' := s.mark π.Names .shown) (V' := V)
        ⟨fun _ h => ⟨h, rfl, rfl⟩, fun _ _ h => ⟨h, fun _ => rfl⟩, fun _ h => ⟨by simp only [Seen.mark]; split_ifs <;> simp [h], rfl⟩⟩ e.2⟩⟩
    | lock y => exact fun r hr => ih _ (h r hr) w cp

/-! ## The book -/
variable (B B') in
/-- `T` holds for the Take, `T'` for the step 3 and `T''` for the `V` that the call asks for. -/
structure Grows (T : Γ.Party → ℕ → Prop) (T' : Name → Prop) (T'' : Name → Prop) : Prop where
  «at» : ∀ n r, B.At n r → B'.At n r := by exact fun _ _ => id
  rounds : ∀ a κ, B.rounds a = some κ → B'.rounds a = some κ := by exact fun _ _ => id
  tops : ∀ a j m, B.tops a j = some m → B'.tops a j = some m := by exact fun _ _ _ => id
  replies : ∀ a j v, B.replies a j = some v → B'.replies a j = some v := by exact fun _ _ _ => id
  answers : ∀ a j u, B.answers a j = some u → B'.answers a j = some u := by exact fun _ _ _ => id
  third : ∀ a, ∀ j ∈ B.third a, j ∈ B'.third a := by exact fun _ _ => id
  spent : ∀ a j, ∀ y ∈ B.spentFor a j, y ∈ B'.spentFor a j := by exact fun _ _ _ => id
  opened : ∀ a, ∀ y ∈ B.opened a, y ∈ B'.opened a := by exact fun _ _ => id
  passed : ∀ n ∈ B.passed, n ∈ B'.passed := by exact fun _ => id
  made : ∀ y ∈ B'.made, y ∈ B.made ∨ ∃ r, B'.At y.batch r ∧ r.New y.batch y := by exact fun _ => .inl
  taken : ∀ l n, B'.status l n = .passed → B.status l n = .passed ∨ T l n := by exact fun _ _ => .inl
  newThird : ∀ a, ∀ j ∈ B'.third a, j ∈ B.third a ∨ T' a := by exact fun _ _ => .inl
  newSpent : ∀ a j, ∀ y ∈ B'.spentFor a j, y ∈ B.spentFor a j ∨ T' a := by exact fun _ _ _ => .inl
  bared : ∀ a ∈ B'.bared, a ∈ B.bared ∨ T'' a := by exact fun _ => .inl
  closed : ∀ a j, B'.answers a j ≠ none → B'.phase j a = none
theorem Grows.trans {B'' T T' T''} (h : Grows B B' T T' T'') (h' : Grows B' B'' T T' T'') : Grows B B'' T T' T'' where
  «at» n r e := h'.at n r (h.at n r e)
  rounds a κ e := h'.rounds a κ (h.rounds a κ e)
  tops a j m e := h'.tops a j m (h.tops a j m e)
  replies a j m e := h'.replies a j m (h.replies a j m e)
  answers a j m e := h'.answers a j m (h.answers a j m e)
  third a j e := h'.third a j (h.third a j e)
  spent a j y e := h'.spent a j y (h.spent a j y e)
  opened a y e := h'.opened a y (h.opened a y e)
  passed n e := h'.passed n (h.passed n e)
  made y e := (h'.made y e).elim (fun e => (h.made y e).imp_right fun ⟨r, a, b⟩ => ⟨r, h'.at _ r a, b⟩) .inr
  taken l n e := (h'.taken l n e).elim (h.taken l n) .inr
  newThird a j e := (h'.newThird a j e).elim (h.newThird a j) .inr
  newSpent a j y e := (h'.newSpent a j y e).elim (h.newSpent a j y) .inr
  bared a e := (h'.bared a e).elim (h.bared a) .inr
  closed := h'.closed
theorem Grows.mono {T₁ T₁' T₁'' T T' T''} (h : Grows B B' T₁ T₁' T₁'') (a : ∀ l n, T₁ l n → T l n) (b : ∀ a, T₁' a → T' a) (c : ∀ a, T₁'' a → T'' a) :
    Grows B B' T T' T'' := { h with
  taken := fun l n e => (h.taken l n e).imp_right (a l n), newThird := fun x j e => (h.newThird x j e).imp_right (b x)
  newSpent := fun x j y e => (h.newSpent x j y e).imp_right (b x), bared := fun x e => (h.bared x e).imp_right (c x) }
/-- What a move that the book takes leaves in it. -/
def Took (B : Book p Γ) (n : ℕ) (r : Request p Γ) : HelpersCores.Move p Γ → Prop
  | .same (.top i j msg) => B.tops (n, i) j = some msg
  | .bits i j b => .block ((r.plan n i).block b) ∈ B.spentFor (n, i) j
  | .third i j => j ∈ B.third (n, i)
  | _ => True

theorem grows_move (i : Whole ω Q g key B c s V) (closed : ∀ a j, B.answers a j ≠ none → B.phase j a = none) {n r} (hr : B.At n r) (x : HelpersCores.Move p Γ) :
    Ends (fun o => Grows B o.2 (fun l m => m = n ∧ x = .take l) (fun a => a.1 = n ∧ o.1 ≠ none ∧ ∃ j, x = .third a.2 j ∨ ∃ b, x = .bits a.2 j b) (fun a => a.1 = n ∧ x = .stored a.2 ∧ o.1 ≠ none) ∧
      (o.1 ≠ none → Took o.2 n r x)) (B.move (L := L) ω g Q key.pub n r x) := by
  have still {T T' T''} : Grows B B T T' T'' := { closed }
  have set {j a v} (h : B.phase j a ≠ none) (a' l) (e : B.answers a' l ≠ none) : (B.toBook.setPhase j a v).phase l a' = none := by
    rw [NunatakCores.Plain.Book.setPhase_phase, if_neg (by rintro ⟨rfl, rfl⟩; exact h (closed _ _ e))]; exact closed _ _ e
  have shut (j a a' l) (e : B.answers a' l ≠ none) : (B.toBook.close j a).phase l a' = none := by
    rw [NunatakCores.Plain.Book.close, NunatakCores.Plain.Book.setPhase_phase]; split_ifs; exacts [rfl, closed _ _ e]
  have fail {T T' T''} (j) : Grows B { B with toBook := (B.toBook.mark j (B.kept j · = some (.locked n)) .dropped).setStatus j n .failed } T T' T'' :=
    { closed, taken := fun l m e => .inl (by rw [NunatakCores.Plain.Book.setStatus_status] at e; split_ifs at e; exact e) }
  have spend {T} {T' : Name → Prop} {T''} (j a P) (h : T' a) : Grows B (B.spend j a P) T T' T'' := by
    have e (a' l) : (B.spend j a P).spentFor a' l = if a' = a ∧ l = j then B.spentFor a j ∪ {y | P y} else B.spentFor a' l := update₂ ..
    refine { closed, spent := fun a' l y u => ?_, newSpent := fun a' l y u => ?_ } <;> rw [e] at * <;> split_ifs at * with z
    exacts [.inl (z.1 ▸ z.2 ▸ u), u, .inr (z.1 ▸ h), .inl u]
  have made {T T' T''} {y} (new : r.New n y) (arcs) : Grows B { B with made := insert y B.made, arcs } T T' T'' :=
    { closed, made := by rintro z (rfl | e); exacts [.inr ⟨r, new.batch ▸ hr, new.batch ▸ new⟩, .inl e] }
  cases x with
  | same x =>
    refine .ite (fun h => .lift ?_) fun _ => ⟨still, absurd rfl⟩
    cases x with
    | join | pass | spoil | hear | openBlock | tell | openNonce | finish => exact h.elim
    | fail j => exact .ite (fun _ => ⟨fail j, fun _ => trivial⟩) fun _ => ⟨still, fun _ => trivial⟩
    | close k j => exact ⟨{ closed := shut j _ }, fun _ => trivial⟩
    | nonce | early | block => exact .ite (fun h o => ⟨by cases o; exacts [still, made h.2.1 _], fun _ => trivial⟩) fun _ => ⟨still, fun _ => trivial⟩
    | arc | enter | showNonce | showBlock | showAttempt =>
      exact .ite (fun h o => ⟨by cases o; exacts [still, { closed }], fun _ => trivial⟩) fun _ => ⟨still, fun _ => trivial⟩
    | round k ν =>
      simp only [NunatakCores.Plain.Book.act]
      split
      · exact .ite (fun u => ⟨{ closed, rounds := fun a κ e => (update_of_ne (by rintro rfl; simp [u.1] at e) ..).trans e }, fun _ => trivial⟩)
          fun _ => ⟨still, fun _ => trivial⟩
      · exact ⟨still, fun _ => trivial⟩
    | top k j msg =>
      simp only [NunatakCores.Plain.Book.act]
      split
      next v κ h1 h2 =>
        have fresh := (i.base.sound.ready (a := (n, k)) h1 hr).2.2.1
        have keeps {T T' T''} (t S) : Grows B { B with toBook := { B.toBook.topped j (n, k) msg with truth := t, signed := S } } T T' T'' := {
          closed := set (by simp [h1])
          tops := fun a l m u => ((B.toBook.topped_tops ..).trans (if_neg (by rintro ⟨rfl, rfl⟩; simp [fresh] at u))).trans u }
        exact .ite (fun _ o => by cases o; exacts [⟨still, absurd rfl⟩, ⟨keeps _ _, fun _ => by simp [Took]⟩]) fun _ => ⟨keeps _ _, fun _ => by simp [Took]⟩
      next => exact ⟨still, absurd rfl⟩
  | vouch j =>
    refine .ite (fun _ => ⟨{
      taken := fun l m e => .inl (by
        have := (NunatakCores.Plain.Book.setStatus_status ..).symm.trans e
        split_ifs at this; exact this)
      closed := fun a l e => ?_ }, fun _ => trivial⟩) fun _ => ⟨still, fun _ => trivial⟩
    show update B.phase j _ l a = none
    by_cases z : l = j
    · subst z; rw [update_self]; split_ifs; exacts [rfl, closed _ _ e]
    · rw [update_of_ne z]; exact closed _ _ e
  | pass => exact .ite (fun _ => ⟨{ closed, passed := fun _ => Or.inr }, fun _ => trivial⟩) fun _ => ⟨still, fun _ => trivial⟩
  | take j =>
    refine .ite (fun _ => .ite (fun h => ⟨{
      taken := fun l m e => by
        have := (NunatakCores.Plain.Book.setStatus_status ..).symm.trans e
        split_ifs at this with z; exacts [.inr ⟨z.2, z.1 ▸ rfl⟩, .inl this]
      closed := fun a l e => ?_ }, fun _ => trivial⟩) fun _ => ⟨still, fun _ => trivial⟩)
      fun _ => .lift (.ite (fun _ => ⟨fail j, fun _ => trivial⟩) fun _ => ⟨still, fun _ => trivial⟩)
    show update B.phase j _ l a = none
    by_cases z : l = j
    · subst z; rw [update_self, if_neg, closed _ _ e]
      rintro ⟨rfl, -⟩
      obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 e
      obtain ⟨v, -, e, -⟩ := i.extra.answers _ _ u e
      simpa [h] using i.replied (a := a) (j := l) (by simp [e])
    · rw [update_of_ne z]; exact closed _ _ e
  | spoil => exact .ite (fun _ => ⟨{ closed }, fun _ => trivial⟩) fun _ => ⟨still, fun _ => trivial⟩
  | reply k j w =>
    simp only [Book.move]
    split
    next v h =>
      refine ⟨{ closed := set (by simp [h]), replies := fun a l u e => (update₂ ..).trans ((if_neg (c := a = (n, k) ∧ l = j) ?_).trans e) }, fun _ => trivial⟩
      rintro ⟨rfl, rfl⟩; cases (i.extra.replies _ _ u e).2.2 _ _ h
    next => exact ⟨still, fun _ => trivial⟩
  | bits k j b =>
    simp only [Book.move]
    split
    · exact .ite (fun _ => ⟨spend _ _ _ ⟨rfl, nofun, j, .inr ⟨b, rfl⟩⟩, fun _ => by simp [Took, Book.spend]⟩) fun _ => ⟨still, absurd rfl⟩
    · exact ⟨still, absurd rfl⟩
  | third k j =>
    simp only [Book.move]
    split
    · refine .ite (fun _ => ⟨?_, fun _ => by simp [Took]⟩) fun _ => ⟨still, absurd rfl⟩
      have := spend (T := fun l m => m = n ∧ HelpersCores.Move.third (p := p) k j = .take l) (T'' := fun _ => False)
        (T' := fun a => a.1 = n ∧ some () ≠ none ∧ ∃ l, HelpersCores.Move.third (p := p) k j = .third a.2 l ∨ ∃ b : p.Slot, HelpersCores.Move.third k j = .bits a.2 l b)
        j (n, k) (r.Names n k) ⟨rfl, nofun, j, .inl rfl⟩
      exact { this with
        third := fun a l e => mem_grow.2 (.inr e), bared := fun _ => .inl
        newThird := fun a l e => (mem_grow.1 e).elim (fun z => .inr ⟨z.1 ▸ rfl, nofun, j, .inl (z.1 ▸ rfl)⟩) .inl }
    · exact ⟨still, absurd rfl⟩
  | fourth k j u =>
    simp only [Book.move]
    split
    next st v κ h1 h2 =>
      refine ⟨?_, fun _ => trivial⟩
      dsimp only; split_ifs
      · refine { answers := fun a l u' e => (update₂ ..).trans ((if_neg (c := a = (n, k) ∧ l = j) ?_).trans e), closed := fun a l e => ?_ }
        · rintro ⟨rfl, rfl⟩; simpa [h1] using closed _ _ (e.trans_ne nofun)
        · by_cases z : a = (n, k) ∧ l = j
          · obtain ⟨rfl, rfl⟩ := z; exact (NunatakCores.Plain.Book.setPhase_phase ..).trans (if_pos ⟨rfl, rfl⟩)
          · exact shut j _ a l (((update₂ ..).trans (if_neg z)).symm.trans_ne e)
      · exact { closed := shut j _ }
    next => exact ⟨still, fun _ => trivial⟩
  | low k b =>
    simp only [Book.move]
    cases Book.common (Γ.honest r.crew) (B.replies (n, k)) with
    | none => exact ⟨still, fun _ => trivial⟩
    | some v =>
      refine .ite (fun _ => ?_) fun _ => ⟨still, fun _ => trivial⟩
      exact fun o => ⟨by cases o; exacts [still, { closed, opened := fun _ _ e => mem_grow.2 (.inr e) }], fun _ => trivial⟩
  | resp k =>
    simp only [Book.move]
    cases Book.common (Γ.honest r.crew) (B.replies (n, k)) with
    | none => exact ⟨still, fun _ => trivial⟩
    | some v =>
      refine .ite (fun _ => ?_) fun _ => ⟨still, fun _ => trivial⟩
      exact fun o => ⟨by cases o; exacts [still, { closed, opened := fun _ _ e => mem_grow.2 (.inr e) }], fun _ => trivial⟩
  | stored k =>
    simp only [Book.move]
    cases B.rounds (n, k) with
    | none => exact ⟨still, fun _ => trivial⟩
    | some κ =>
      refine .ite (fun _ => ?_) fun _ => ⟨still, fun _ => trivial⟩
      exact fun o => ⟨{ closed, bared := by rintro a (rfl | e); exacts [.inr ⟨rfl, rfl, nofun⟩, .inl e] }, fun _ => trivial⟩
  | locks k j =>
    simp only [Book.move]
    refine .ite (fun _ => ?_) fun _ => ⟨still, fun _ => trivial⟩
    split
    · exact .ite (fun _ _ => ⟨still, fun _ => trivial⟩) fun _ => ⟨still, fun _ => trivial⟩
    · exact fun _ => ⟨still, fun _ => trivial⟩
  | uncover k j => exact fun o => ⟨by dsimp only; split_ifs; exacts [{ closed }, still], fun _ => trivial⟩
  | release k => exact .ite (fun _ _ => ⟨still, fun _ => trivial⟩) fun _ => ⟨still, fun _ => trivial⟩
theorem grows_other (closed : ∀ a j, B.answers a j ≠ none → B.phase j a = none) {x : Call p Γ L} (hx : ∀ n y, x ≠ .move n y) {T T' T''} :
    Ends (fun o => Grows B o.2 T T' T'') (Book.step ω g Q key.pub x B) := by
  cases x with
  | move n y => exact absurd rfl (hx n y)
  | propose r => exact { closed, «at» := fun n r e => (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e }
  | cover => exact fun _ => { closed }
  | drop j y =>
    refine .lift ?_
    show Grows ..
    dsimp only; split
    · refine { closed := fun a l e => (NunatakCores.Plain.Book.setPhase_phase ..).trans ?_ }
      split_ifs; exacts [rfl, closed _ _ e]
    all_goals exact { closed }
  | restart j =>
    refine { taken := fun l n e => .inl ?_, closed := fun a l e => ?_ }
    · by_cases z : l = j
      · subst z; simp only [update_self] at e; split_ifs at e; exact e
      · simpa only [update_of_ne z] using e
    · by_cases z : l = j
      · subst z; simp only [update_self]
      · simp only [update_of_ne z]; exact closed _ _ e
end HelpersCores.Wire
