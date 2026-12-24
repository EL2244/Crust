import KeyMoves.Proof.EngineActs

/-! # The front makes the same calls whatever key is handed to the ideal moves -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical Common.Prog

section Twins
variable {Y Y' α β γ δ : Type} {A : Y → Type} {A' : Y' → Type}
/-- The same draws and calls, with related results. -/
inductive Twin (R : α → β → Prop) : Prog Y A α → Prog Y A β → Prop
  | ret {a b} : R a b → Twin R (.ret a) (.ret b)
  | draw {ι : Type} (l : PMF ι) {k k'} : (∀ c, Twin R (k c) (k' c)) → Twin R (.draw l k) (.draw l k')
  | ask (x) {k k'} : (∀ c, Twin R (k c) (k' c)) → Twin R (.ask x k) (.ask x k')
namespace Twin
variable {R : α → β → Prop} {R' : γ → δ → Prop} {p : Prog Y A α} {p' : Prog Y A β}
theorem refl (p : Prog Y A α) : Twin Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw l k ih => exact .draw l ih
  | ask x k ih => exact .ask x ih
theorem bind {f : α → Prog Y A γ} {f' : β → Prog Y A δ} (h : Twin R p p') (i : ∀ a b, R a b → Twin R' (f a) (f' b)) : Twin R' (p >>= f) (p' >>= f') := by
  induction h with
  | ret r => exact i _ _ r
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem map {f : α → γ} {f' : β → δ} (h : Twin R p p') (i : ∀ a b, R a b → R' (f a) (f' b)) : Twin R' (f <$> p) (f' <$> p') :=
  h.bind (f := fun a => .ret (f a)) (f' := fun b => .ret (f' b)) fun a b r => .ret (i a b r)
theorem same (p : Prog Y A α) {f : α → γ} {f' : α → δ} (i : ∀ a, R' (f a) (f' a)) : Twin R' (f <$> p) (f' <$> p) :=
  (refl p).map fun a _ e => e ▸ i a
theorem via (h : Twin R p p') (k : (x : Y) → Prog Y' A' (A x)) : Twin R (p.via k) (p'.via k) := by
  induction h with
  | ret r => exact .ret r
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact (refl (k x)).bind fun a _ e => e ▸ ih a
theorem dite {c : Prop} {_ : Decidable c} {a : c → Prog Y A α} {a' : c → Prog Y A β} {b : ¬ c → Prog Y A α} {b' : ¬ c → Prog Y A β}
    (i : ∀ h, Twin R (a h) (a' h)) (j : ∀ h, Twin R (b h) (b' h)) : Twin R (dite c a b) (dite c a' b') := by
  by_cases h : c
  · rw [dif_pos h, dif_pos h]; exact i h
  · rw [dif_neg h, dif_neg h]; exact j h
theorem eq {p p' : Prog Y A α} (h : Twin Eq p p') : p = p' := by
  induction h with
  | ret r => rw [r]
  | draw l _ ih => exact congrArg _ (funext ih)
  | ask x _ ih => exact congrArg _ (funext ih)
end Twin
end Twins

variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {Q : ℕ} {key : KeyOnly.Key} {H : Bytes → Out} {α : Type}
/-- Reads of the signer give the same state under any keys. -/
theorem asks_twin {x : Act T} (hx : Act.asks x = true) (k k' z) :
    Twin (fun o o' => o.map (·.2) = o'.map (·.2)) (idealStep D C k x z).run (idealStep D C k' x z).run := by
  have seq {β : Type} (c : Code T β) {f f' : β → Code T (List (Val T) × State T × Named T)}
      (i : ∀ a, Twin (fun o o' => o.map (·.2) = o'.map (·.2)) (f a).run (f' a).run) :
      Twin (fun o o' => o.map (·.2) = o'.map (·.2)) (c >>= f).run (c >>= f').run := by
    rw [run_bind, run_bind]
    refine (Twin.refl c.run).bind ?_
    rintro (_ | a) _ rfl
    exacts [.ret rfl, i a]
  have same (c : Code T (List (Val T) × State T × Named T)) : Twin (fun o o' => o.map (·.2) = o'.map (·.2)) c.run c.run := by
    have := Twin.same (R' := fun o o' => o.map (·.2) = o'.map (·.2)) c.run (f := id) (f' := id) fun _ => rfl
    rwa [id_map] at this
  cases x <;> cases hx
  · exact seq _ fun _ => seq _ fun _ => .ret rfl
  · exact seq _ fun _ => seq _ fun _ => seq _ fun _ => seq _ fun _ => .ret rfl
  · exact same _
  · exact same _
namespace Plan
variable (C π Q key H) in
/-- `fronted`, where key number `g` is `v` in the moves. -/
def frontedBy (v : T.V) (A : π.Player α) : π.Mid α := (·.1.1) <$> (A.serve (π.gates Q v key.pub) {}).serve (π.frontAt C key H) ((({}, {}), 0), ∅)
/-- The states agree but for the keys. -/
def Beside (s s' : Moves T × Set (Serving D g)) : Prop := s.1.1 = s'.1.1 ∧ s.2 = s'.2
variable {s s' : Moves T × Set (Serving D g)}
theorem act_loose {x x' : Act T} {E : Prop} (hx : ∀ k w, x ≠ .look k w) (hx' : ∀ k w, x' ≠ .look k w) (b : Beside s s')
    (e : Twin (fun o o' => o.map (·.2) = o'.map (·.2) ∧ (E → o = o')) (idealStep D C (x.handed s.1.2) x s.1.1).run (idealStep D C (x'.handed s'.1.2) x' s'.1.1).run) :
    Twin (fun r r' => (r.1 : Reply T).isSome = (r'.1 : Reply T).isSome ∧ (E → r.1 = r'.1) ∧ Beside r.2 r'.2)
      (π.frontAt C key H (.inl (.inr x)) s) (π.frontAt C key H (.inl (.inr x')) s') := by
  simp only [frontAt, keyed_ideal, via_map, bind_map_left]
  refine (e.via _).bind fun o o' ⟨c, d⟩ => ?_
  rw [dif_neg fun ⟨_, _, _, a, _⟩ => hx _ _ a, dif_neg fun ⟨_, _, _, a, _⟩ => hx' _ _ a]
  rcases o with _ | o <;> rcases o' with _ | o' <;> try cases c
  · exact .ret ⟨rfl, fun _ => rfl, b⟩
  · exact .ret ⟨rfl, fun h => by cases d h; rfl, Option.some.inj c, b.2⟩
theorem act_same {x : Act T} (hx : Act.asks x = false ∨ ∃ p su U use, x = .stream p su U use) (hb : x.bears = false) (b : Beside s s') :
    Twin (fun r r' => r.1 = r'.1 ∧ Beside r.2 r'.2) (π.frontAt C key H (.inl (.inr x)) s) (π.frontAt C key H (.inl (.inr x)) s') := by
  obtain ⟨⟨z, k⟩, S⟩ := s; obtain ⟨⟨z', k'⟩, S'⟩ := s'
  obtain ⟨rfl, rfl⟩ : z = z' ∧ S = S' := b
  have e : idealStep D C (x.handed k') x z = idealStep D C (x.handed k) x z := by
    rcases hx with hx | ⟨_, _, _, _, rfl⟩
    exacts [(ideal_other hx).trans (ideal_other hx).symm, rfl]
  simp only [frontAt, keyed_ideal, via_map, bind_map_left, e]
  refine (Twin.refl _).bind ?_
  rintro (_ | o) _ rfl <;> exact Twin.dite (fun _ => Twin.same _ fun _ => ⟨rfl, rfl, rfl⟩) fun _ => .ret ⟨rfl, rfl, rfl⟩
theorem ask_twin {x : Act T} (hx : Act.asks x = true) (b : Beside s s') :
    Twin (fun r r' => (r.1 : Reply T).isSome = (r'.1 : Reply T).isSome ∧ Beside r.2 r'.2)
      ((π.act x).serve (π.frontAt C key H) s) ((π.act x).serve (π.frontAt C key H) s') := by
  have n : ∀ k w, x ≠ .look k w := by rintro _ _ rfl; cases hx
  have := (act_loose (π := π) (key := key) (H := H) (E := False) n n b (by
    have := (asks_twin (D := D) (C := C) hx (x.handed s.1.2) (x.handed s'.1.2) s.1.1).map (f := id) (f' := id)
      (R' := fun o o' => o.map (·.2) = o'.map (·.2) ∧ (False → o = o')) fun _ _ r => ⟨r, False.elim⟩
    rwa [id_map, id_map, show idealStep D C (x.handed s'.1.2) x s.1.1 = idealStep D C (x.handed s'.1.2) x s'.1.1 by rw [b.1]] at this)).map (f := id) (f' := id)
      (R' := fun r r' => (r.1 : Reply T).isSome = (r'.1 : Reply T).isSome ∧ Beside r.2 r'.2) fun _ _ r => ⟨r.1, r.2.2⟩
  rwa [id_map, id_map, ← serve_call (π.frontAt C key H), ← serve_call (π.frontAt C key H)] at this
theorem all_twin (w j) {x : Finset ℕ → (π.at' w).G.Sets → Act T} (hx : ∀ X U, Act.asks (x X U) = true) (b : Beside s s') :
    Twin (fun r r' => r.1.isSome = r'.1.isSome ∧ Beside r.2 r'.2) ((π.all w j x).serve (π.frontAt C key H) s) ((π.all w j x).serve (π.frontAt C key H) s') := by
  unfold all
  generalize hr : (some fun _ => [] : Option ((π.at' w).G.Sets → List (Val T))) = r
  conv => enter [3]; rw [← hr]
  generalize hr' : (some fun _ => [] : Option ((π.at' w).G.Sets → List (Val T))) = r'
  have e : r.isSome = r'.isSome := by rw [← hr, ← hr']
  clear hr hr'
  induction (π.at' w).without j generalizing r r' s s' with
  | nil => exact .ret ⟨e, b⟩
  | cons U l ih =>
    simp only [List.foldlM_cons, serve_seq, bind_map_left]
    refine (ask_twin (hx _ U) b).bind fun y y' ⟨c, d⟩ => ih d _ _ ?_
    obtain ⟨y, _⟩ := y; obtain ⟨y', _⟩ := y'
    cases r <;> cases r' <;> cases y <;> cases y' <;> first | rfl | (cases c; done) | cases e
/-- Loads that the front cannot tell apart. -/
def Alike {w : Serving D g} (y y' : π.Loaded w) : Prop := y = y' ∨ ∃ j d d', y = (j, .inl d) ∧ y' = (j, .inl d')
theorem load_twin (gs w j) (b : Beside s s') : Twin (fun r r' => Option.Rel Alike r.1 r'.1 ∧ Beside r.2 r'.2)
    ((π.load gs w j).serve (π.frontAt C key H) s) ((π.load gs w j).serve (π.frontAt C key H) s') := by
  simp only [load, serve_seq]
  refine (all_twin w j (fun _ _ => rfl) b).bind ?_
  rintro ⟨_ | f, t⟩ ⟨_ | f', t'⟩ ⟨c, d⟩ <;> try cases c
  · exact .ret ⟨.none, d⟩
  simp only [Option.isNone_some, Bool.false_eq_true, if_false]
  split
  · rw [serve_map, serve_map]
    refine (ask_twin rfl d).map ?_
    rintro ⟨_ | y, u⟩ ⟨_ | y', u'⟩ ⟨c, d⟩ <;> try cases c
    · exact ⟨.none, d⟩
    · refine ⟨?_, d⟩
      cases gs.named w <;> simp only [Option.bind_some, Option.map]
      exacts [.none, .some (.inl rfl)]
  · rw [serve_map, serve_map]
    refine (all_twin w j (fun _ _ => rfl) d).map ?_
    rintro ⟨_ | y, u⟩ ⟨_ | y', u'⟩ ⟨c, d⟩ <;> try cases c
    exacts [⟨.none, d⟩, ⟨.some (.inr ⟨_, _, _, rfl, rfl⟩), d⟩]
theorem order_twin (w x) {y y' : Option (π.Loaded w)} (e : Option.Rel Alike y y') (b : Beside s s') : Twin (fun r r' => r.1 = r'.1 ∧ Beside r.2 r'.2)
    (π.frontAt C key H (.inr ⟨⟨w, x⟩, y⟩) s) (π.frontAt C key H (.inr ⟨⟨w, x⟩, y'⟩) s') := by
  obtain ⟨⟨z, k⟩, S⟩ := s; obtain ⟨⟨z', k'⟩, S'⟩ := s'
  obtain ⟨rfl, rfl⟩ : z = z' ∧ S = S' := b
  rcases e with (rfl | ⟨j, d, d', rfl, rfl⟩) | _ <;> simp only [frontAt] <;> split
  all_goals first | exact Twin.same _ fun _ => ⟨rfl, rfl, rfl⟩ | exact (Twin.refl _).bind fun _ _ _ => Twin.same _ fun _ => ⟨rfl, rfl, rfl⟩
theorem bear_twin (g' bi a a') (b : Beside s s') : Twin (fun r r' => r.1 = r'.1 ∧ Beside r.2 r'.2)
    ((π.act (.bear g' bi a)).serve (π.frontAt C key H) s) ((π.act (.bear g' bi a')).serve (π.frontAt C key H) s') := by
  have e : idealStep D C ((Act.bear g' bi a').handed s'.1.2) (.bear g' bi a') s'.1.1 = idealStep D C ((Act.bear g' bi a).handed s.1.2) (.bear g' bi a) s.1.1 := by
    rw [ideal_other rfl, ideal_other rfl, b.1]; rfl
  have := (act_loose (π := π) (key := key) (H := H) (E := True) (x := .bear g' bi a) (x' := .bear g' bi a') (fun _ _ e => by cases e) (fun _ _ e => by cases e) b (by
    have := Twin.same (R' := fun o o' => o.map (·.2) = o'.map (·.2) ∧ (True → o = o')) (idealStep D C ((Act.bear g' bi a).handed s.1.2) (.bear g' bi a) s.1.1).run
      (f := id) (f' := id) fun _ => ⟨rfl, fun _ => rfl⟩
    rw [e]; rwa [id_map] at this)).map (f := id) (f' := id) (R' := fun r r' => r.1 = r'.1 ∧ Beside r.2 r'.2) fun _ _ r => ⟨r.2.1 trivial, r.2.2⟩
  rwa [id_map, id_map, ← serve_call (π.frontAt C key H), ← serve_call (π.frontAt C key H)] at this
theorem gates_twin (v v' : T.V) (pub x gs) (b : Beside s s') : Twin (fun r r' => r.1 = r'.1 ∧ Beside r.2 r'.2)
    ((π.gates Q v pub x gs).serve (π.frontAt C key H) s) ((π.gates Q v' pub x gs).serve (π.frontAt C key H) s') := by
  rcases x with (z | x) | ⟨w, x⟩
  · exact .ret ⟨rfl, b⟩
  · cases hx : x.bears
    · have e (v) : π.gates Q v pub (.inl (.inr x)) gs = if π.Barred gs x then pure (none, gs) else (·, gs) <$> π.act x := by
        cases x <;> first | rfl | cases hx
      rw [e, e]
      split_ifs with bar
      · exact .ret ⟨rfl, b⟩
      simp only [serve_map, act, serve_call]
      refine (act_same ?_ hx b).map fun _ _ r => ⟨by rw [r.1], r.2⟩
      cases x <;> first | exact .inl rfl | exact .inr ⟨_, _, _, _, rfl⟩ | exact (bar trivial).elim
    · cases x <;> cases hx
      simp only [gates, serve_map]
      exact Twin.map (bear_twin _ _ _ _ b) fun _ _ r => ⟨by rw [r.1], r.2⟩
  have rest (u : (π.at' w).Reply x → Finset (Serving D g × ℕ)) (e : ∀ v, π.gates Q v pub (.inr ⟨w, x⟩) gs =
      let pass (y : Option (π.Loaded w)) : π.Gated ((π.at' w).Reply x) := call (R := Call.Reply π) (.inr ⟨⟨w, x⟩, y⟩)
      match (π.at' w).gate x with
      | none => (·, gs) <$> pass none
      | some (none, no) => if w ∈ gs.served then (·, gs) <$> pass none else pure (no, gs)
      | some (some j, no) => if gs.born ∧ ∀ i a, x = .commit i a → (w, a) ∈ gs.used ∨ #gs.used < Q then do
          match ← π.load gs w j with
          | none => pure (no, gs)
          | some y => (fun r => (r, { gs with served := insert w gs.served, used := u r })) <$> pass (some y)
        else pure (no, gs)) : Twin (fun r r' => r.1 = r'.1 ∧ Beside r.2 r'.2)
      ((π.gates Q v pub (.inr ⟨w, x⟩) gs).serve (π.frontAt C key H) s) ((π.gates Q v' pub (.inr ⟨w, x⟩) gs).serve (π.frontAt C key H) s') := by
    have free : Twin (fun r r' => r.1 = r'.1 ∧ Beside r.2 r'.2) (((·, gs) <$> call (R := Call.Reply π) (.inr ⟨⟨w, x⟩, none⟩)).serve (π.frontAt C key H) s)
        (((·, gs) <$> call (R := Call.Reply π) (.inr ⟨⟨w, x⟩, none⟩)).serve (π.frontAt C key H) s') := by
      simp only [serve_map, serve_call]
      exact (order_twin w x .none b).map fun _ _ r => ⟨by rw [r.1], r.2⟩
    rw [e, e]
    dsimp only
    split
    · exact free
    · split_ifs
      exacts [free, .ret ⟨rfl, b⟩]
    · split_ifs
      swap; · exact .ret ⟨rfl, b⟩
      rw [serve_seq, serve_seq]
      refine (load_twin gs w _ b).bind ?_
      rintro ⟨_, t⟩ ⟨_, t'⟩ ⟨a | _, d⟩
      · simp only [serve_map, serve_call]
        exact (order_twin w x (.some a) d).map fun _ _ r => ⟨by rw [r.1], r.2⟩
      · exact .ret ⟨rfl, d⟩
  cases x
  case key | fix | read => exact .ret ⟨rfl, b⟩
  case hash => exact rest (fun _ => ∅) fun _ => rfl
  all_goals exact rest _ fun _ => rfl
theorem frontedBy_eq (v : T.V) (A : π.Player α) : π.frontedBy C Q key H v A = π.fronted C Q key H A := by
  suffices ∀ gs s s', Beside s s' → Twin (fun r r' => r.1.1 = r'.1.1) ((A.serve (π.gates Q v key.pub) gs).serve (π.frontAt C key H) s)
      ((A.serve (π.gates Q 0 key.pub) gs).serve (π.frontAt C key H) s') from ((this _ _ _ ⟨rfl, rfl⟩).map fun _ _ r => r).eq
  induction A with
  | ret a => exact fun _ _ _ _ => .ret rfl
  | draw l k ih => exact fun gs s s' b => .draw l fun c => ih c gs s s' b
  | ask x k ih =>
    intro gs s s' b
    show Twin _ (Prog.serve _ (_ >>= _) s) (Prog.serve _ (_ >>= _) s')
    rw [serve_seq, serve_seq]
    refine (gates_twin v 0 key.pub x gs b).bind ?_
    rintro ⟨r, t⟩ ⟨_, t'⟩ ⟨rfl, d⟩
    exact ih r.1 r.2 t t' d
end Plan

end KeyMoves.OnEngine
