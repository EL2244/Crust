import Block.Requests.Proof.Aside
/-! # The larger board outside the requests -/
noncomputable section
namespace Block.Requests
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Block.Many
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {Q : Caps} {bad : ℕ → Prop} {i n : ℕ} {B' : Board rounds'} {B : Board rounds}

structure Wide (B' : Board rounds') (B : Board rounds) : Prop where
  sent : ∀ p S j, B'.sent (.inl p, S) j = if p.attempt = none then (B.sent (p, S) j).map (·, 0) else none
  vowed : ∀ p S, B'.vowed (.inl p, S) = B.vowed (p, S)
  counted : ∀ p S, B'.counted (.inl p, S) = B.counted (p, S)
  used : B'.used = B.used
  offer : ∀ i, B.offer i = (B'.offer i).bind fun x => (narrow x.1).map (·, x.2)
  leave : ∀ i, B.leave i = (B'.leave i).bind narrow
theorem put_yes {A M : Type} {f : A → ℕ → Option M} {p : A} {v} : put f p i v p i = some v := by
  unfold put; rw [@update_self _ _ (_), @update_self _ _ (_)]
theorem put_no {A M : Type} {f : A → ℕ → Option M} {p p' : A} {v j} (h : ¬ (p' = p ∧ j = i)) : put f p i v p' j = f p' j := by
  unfold put
  by_cases e : p' = p
  · subst e; rw [@update_self _ _ (_), @update_of_ne _ _ (_) _ _ fun e => h ⟨rfl, e⟩]
  · rw [@update_of_ne _ _ (_) _ _ e]
theorem put_wide {M : Type} {f' : rounds'.At → ℕ → Option M} {f : rounds.At → ℕ → Option M} (h : ∀ p S, f' (.inl p, S) = f (p, S)) (a : rounds.At) (v p S) :
    put f' (Sum.inl a.1, a.2) i v (.inl p, S) = put f a i v (p, S) := funext fun j => by
  by_cases c : (p, S) = a ∧ j = i
  · obtain ⟨rfl, rfl⟩ := c; rw [put_yes, put_yes]
  · rw [put_no c, put_no fun x => c ⟨Prod.ext (Sum.inl.inj (Prod.mk.inj x.1).1) (Prod.mk.inj x.1).2, x.2⟩, h]
section
variable {ρ : Rounds ℕ} {b : Board ρ} {a : ρ.At}
theorem send_yes {x} (c : ρ.Member i a ∧ b.sent a i = none) : (b.act bad i (.send a x)).2.sent = put b.sent a i x := if_pos c
theorem send_no {x} (c : ¬ (ρ.Member i a ∧ b.sent a i = none)) : (b.act bad i (.send a x)).2.sent = b.sent := if_neg c
theorem send_other {x p j} (c : ¬ (p = a ∧ j = i)) : (b.act bad i (.send a x)).2.sent p j = b.sent p j := by
  by_cases e : ρ.Member i a ∧ b.sent a i = none
  exacts [by rw [send_yes e, put_no c], by rw [send_no e]]
theorem commit_yes {x} (c : ρ.Member i a ∧ ¬ b.used i (ρ.ctx a.1)) : (b.act bad i (.commit a x)).2.vowed = put b.vowed a i x := if_pos c
theorem commit_no {x} (c : ¬ (ρ.Member i a ∧ ¬ b.used i (ρ.ctx a.1))) : (b.act bad i (.commit a x)).2.vowed = b.vowed := if_neg c
theorem release_yes {σ} (o : b.offer i = some (a, σ)) (c : (b.vowed a i).isSome ∧ b.counted a i = none) : b.act bad i (.release a) =
    (True, { b with counted := put b.counted a i σ, heads := b.heads ++ [.release a] }) := by simp only [Board.act, o, c, and_self, if_true]
theorem release_no (c : ¬ ∃ σ, b.offer i = some (a, σ) ∧ (b.vowed a i).isSome ∧ b.counted a i = none) : b.act bad i (.release a) = (False, b) := by
  simp only [Board.act]; split
  · rename_i o; exact if_neg fun x => c ⟨_, x.1 ▸ o, x.2⟩
  · rfl
theorem passes_yes (c : b.leave i = some a ∧ b.Passes bad a) : b.act bad i (.passes a) = (True, { b with heads := b.heads ++ [.passes a] }) := if_pos c
theorem passes_no (c : ¬ (b.leave i = some a ∧ b.Passes bad a)) : b.act bad i (.passes a) = (False, b) := if_neg c
end
theorem Wide.check (W : Wide B' B) (p S) : B'.check bad (.inl p, S) = B.check bad (p, S) := by simp only [Board.check, W.vowed, W.counted]
theorem narrow_eq {x : rounds'.At} {a : rounds.At} : narrow x = some a ↔ x = (Sum.inl a.1, a.2) := by
  obtain ⟨_ | _, S⟩ := x <;> simp [narrow, Prod.ext_iff]
/-- The cells of the requests, on each board. -/
def Spared (B₀' B' : Board rounds') (B₀ B : Board rounds) : Prop :=
  (∀ ρ S, B'.sent (.inr ρ, S) = B₀'.sent (.inr ρ, S) ∧ B'.counted (.inr ρ, S) = B₀'.counted (.inr ρ, S)) ∧
    ∀ p : rounds.At, p.1.attempt ≠ none → B.sent p = B₀.sent p
abbrev PCall' := (Oracle ⊕ Ask) ⊕ Act rounds' rounds'.V F
abbrev World' := (Prep × Pair) × Board rounds'
def host' (Q : Caps) (bad : ℕ → Prop) (i : ℕ) : (c : PCall') → World' → Ora (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds') c × World')
  | .inl (.inl z), w => (·, w) <$> call z
  | .inl (.inr y), w => (fun r => (r.1, r.2, w.2)) <$> (protocol Q).ideal bad (some i) y w.1
  | .inr y, w => pure ((w.2.act bad i y).1, w.1, (w.2.act bad i y).2)
theorem lists_link (hon : ¬ bad i) (x s z) :
    ((lists Q).step i n x () s).serve ((lists Q).link bad i) z = (step i n s x).serve (host' Q bad i) z := by
  refine (serve_via ..).trans (congrArg (fun h => Prog.serve h _ _) (funext₂ fun c s => ?_))
  rcases c with (y | y) | y
  · exact (serve_call ..).trans rfl
  · exact (serve_call ..).trans rfl
  · show Prog.ret (if bad i then _ else _) = _
    rw [if_neg hon]; rfl
def Beside (nm : Names) (w₀ : World') (z₀ : World Pair) (w : World') (z : World Pair) : Prop := w.1 = z.1 ∧ z.1.1.named = nm ∧ Wide w.2 z.2 ∧
  Spared w₀.2 w.2 z₀.2 z.2 ∧ w.2.heads = w₀.2.heads ++ z.2.heads.map (widen id)
theorem wide_call (hon : ¬ bad i) {nm w₀ z₀} (c w z) (l : Calm c) (h : Beside nm w₀ z₀ w z) : Sim (fun r r' => r.1 = r'.1 ∧ Told nm i c r.1 ∧ Beside nm w₀ z₀ r.2 r'.2)
    ((wide c).serve (host' Q bad i) w) (host (one Q bad) Q bad i c z) := by
  obtain ⟨b, B'⟩ := w; obtain ⟨_, B⟩ := z; obtain ⟨rfl, nm, W, ⟨s', s⟩, hd⟩ := h
  dsimp only at nm W s s' hd
  have more {y} {U' : Board rounds'} {U : Board rounds} (a : U'.heads = B'.heads ++ [widen id y]) (b : U.heads = B.heads ++ [y]) :
      U'.heads = w₀.2.heads ++ U.heads.map (widen id) := by rw [a, b, hd, List.map_append, List.append_assoc]; rfl
  rcases c with (y | y) | y
  · exact .ask y fun _ => .ret ⟨rfl, trivial, rfl, nm, W, ⟨s', s⟩, hd⟩
  · cases y with
    | name | coin => cases l
    | join sid =>
      show Sim _ (Prog.ret ((), (if ∃ j ∈ some i, ¬ bad j then _ else _, _), _)) _
      rw [if_pos ⟨i, rfl, hon⟩]; exact .ret ⟨rfl, trivial, rfl, nm, W, ⟨s', s⟩, hd⟩
    | fetch sid t new =>
      obtain ⟨b, k⟩ := b
      show Sim _ (Prog.bind (_ <$> (b.may bad i sid t new).elim _ _) _) (_ <$> (b.may bad i sid t new).elim _ _)
      cases e : b.may bad i sid t new with
      | none => exact .ret ⟨rfl, nofun, rfl, nm, W, ⟨s', s⟩, hd⟩
      | some N =>
        have told {f} : Told b.named i (.inl (.inr (.fetch sid t new))) (some f) := fun _ => ⟨⟨N, (may_some e).1⟩, (may_some e).2⟩
        simp only [Option.elim]
        cases b.drawn sid
        exacts [.draw _ fun _ => .draw _ fun _ => .ret ⟨rfl, nm ▸ told, rfl, nm, W, ⟨s', s⟩, hd⟩, .ret ⟨rfl, nm ▸ told, rfl, nm, W, ⟨s', s⟩, hd⟩]
  cases y with
  | send a x =>
    have l : a.1.attempt = none := l
    have e : B'.sent (Sum.inl a.1, a.2) i = none ↔ B.sent a i = none := by rw [W.sent, if_pos l, Option.map_eq_none_iff]
    refine .ret ⟨rfl, trivial, rfl, nm, ⟨fun p S j => ?_, W.2, W.3, W.4, W.5, W.6⟩, ⟨fun ρ S => ⟨.trans (funext fun j => send_other (bad := bad) fun x => nomatch x.1) (s' ρ S).1,
      (s' ρ S).2⟩, fun p c => .trans (funext fun j => send_other (bad := bad) fun x => c (x.1 ▸ l)) (s p c)⟩, more rfl rfl⟩
    show (B'.act bad i (.send (Sum.inl a.1, a.2) (x, 0))).2.sent _ _ = if _ then ((B.act bad i (.send a x)).2.sent _ _).map _ else _
    by_cases d : (p, S) = a ∧ j = i
    swap; · rw [send_other (b := B) d, send_other (b := B') fun x => d ⟨Prod.ext (Sum.inl.inj (Prod.mk.inj x.1).1) (Prod.mk.inj x.1).2, x.2⟩, W.sent]
    obtain ⟨rfl, rfl⟩ := d
    by_cases c : rounds.Member j (p, S) ∧ B.sent (p, S) j = none
    · rw [send_yes c, send_yes (b := B') (a := (Sum.inl p, S)) (i := j) ⟨c.1, e.2 c.2⟩, put_yes, put_yes, if_pos l]; rfl
    · rw [send_no c, send_no (b := B') (a := (Sum.inl p, S)) (i := j) fun x => c ⟨x.1, e.1 x.2⟩, W.sent]
  | commit a x =>
    refine .ret ⟨rfl, trivial, rfl, nm, ⟨W.1, fun p S => ?_, W.3, ?_, W.5, W.6⟩, ⟨s', s⟩, more rfl rfl⟩
    · show (B'.act bad i (.commit (Sum.inl a.1, a.2) x)).2.vowed _ = (B.act bad i (.commit a x)).2.vowed _
      by_cases c : rounds.Member i a ∧ ¬ B.used i (rounds.ctx a.1)
      · rw [commit_yes c, commit_yes (W.used ▸ c), put_wide W.vowed]
      · rw [commit_no c, commit_no (W.used ▸ c), W.vowed]
    · show (fun j c => B'.used j c ∨ (rounds.Member i a ∧ ¬ B'.used i (rounds.ctx a.1)) ∧ _) = _
      rw [W.used]; rfl
  | release a =>
    refine .ret ?_
    have o {σ} : B.offer i = some (a, σ) ↔ B'.offer i = some ((Sum.inl a.1, a.2), σ) := by
      simp only [W.offer, Option.bind_eq_some_iff, Option.map_eq_some_iff, narrow_eq]
      exact ⟨by rintro ⟨⟨_, _⟩, h, _, rfl, ⟨⟩⟩; exact h, fun h => ⟨_, h, a, rfl, rfl⟩⟩
    show (B'.act bad i (.release (Sum.inl a.1, a.2))).1 = (B.act bad i (.release a)).1 ∧ _ ∧
      Beside _ _ _ (b, (B'.act bad i (.release (Sum.inl a.1, a.2))).2) (b, (B.act bad i (.release a)).2)
    by_cases c : ∃ σ, B.offer i = some (a, σ) ∧ (B.vowed a i).isSome ∧ B.counted a i = none
    · obtain ⟨σ, c, d⟩ := c
      rw [release_yes c d, release_yes (o.1 c) (by rwa [W.vowed, W.counted])]
      exact ⟨rfl, trivial, rfl, nm, ⟨W.1, W.2, put_wide W.counted _ _, W.4, W.5, W.6⟩,
        ⟨fun ρ S => ⟨(s' ρ S).1, .trans (funext fun j => put_no fun x => nomatch x.1) (s' ρ S).2⟩, s⟩, more rfl rfl⟩
    · rw [release_no c, release_no fun ⟨σ, x, y⟩ => c ⟨σ, o.2 x, by rwa [W.vowed, W.counted] at y⟩]
      exact ⟨rfl, trivial, rfl, nm, W, ⟨s', s⟩, hd⟩
  | passes a =>
    refine .ret ?_
    have e : B'.leave i = some (Sum.inl a.1, a.2) ∧ B'.Passes bad (Sum.inl a.1, a.2) ↔ B.leave i = some a ∧ B.Passes bad a :=
      and_congr (by simp [W.leave, Option.bind_eq_some_iff, narrow_eq]) (by simp only [Board.Passes, W.check, W.counted])
    show (B'.act bad i (.passes (Sum.inl a.1, a.2))).1 = (B.act bad i (.passes a)).1 ∧ _ ∧
      Beside _ _ _ (b, (B'.act bad i (.passes (Sum.inl a.1, a.2))).2) (b, (B.act bad i (.passes a)).2)
    by_cases c : B.leave i = some a ∧ B.Passes bad a
    · rw [passes_yes c, passes_yes (e.2 c)]; exact ⟨rfl, trivial, rfl, nm, ⟨W.1, W.2, W.3, W.4, W.5, W.6⟩, ⟨s', s⟩, more rfl rfl⟩
    · rw [passes_no c, passes_no (e.not.2 c)]; exact ⟨rfl, trivial, rfl, nm, W, ⟨s', s⟩, hd⟩
  | follow => exact .ret ⟨rfl, trivial, rfl, nm, ⟨W.1, W.2, W.3, W.4, W.5, W.6⟩, ⟨s', s⟩, more rfl rfl⟩
end Block.Requests
