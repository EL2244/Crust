import MoulinCores.Proof.Wire.PledgedSteps
import MoulinCores.Proof.Hash.Ruled

/-! # A rounding at the pledge: moves beside the state that runs ahead -/
noncomputable section
namespace MoulinCores.Wire.Pledges
open Common Common.KeyOnly Finset Function Classical Outer Joined.Second
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {N : Counts} {key : Key} {ν : Vec 5 Short → PMF Pair} {π : Open p}
  {W : Desk R} {V : Vault p} {y : Name → p.Party → Vec 5 Fq}

variable (C C' key) in
/-- The part of a move after the step of the book. -/
def tail (x : Call p) (named : ℕ → R.Holds) (marks : R.Marks) (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (o : (x.Reply × Book p) × Vault p) :
    With (R := R) Bytes (fun _ => Out) ((x.Reply × Option (Message R)) × State (R := R)) :=
  let y := noiseAfter V o.2 y x; let u := W.note named marks o.1.2 x o.1.1
  match u.2.bind fun m => (o.1.2.requests[m.2.attempt.1]?).map (m, ·) with
  | some ((j, l), req) => do
    let m ← send C C' (u.1.setting req l) (values key u.1 o.2 l.attempt l.kit) (y l.attempt j) j l
    pure ((o.1.1, some ⟨l, m⟩), u.1, o.2, y)
  | none => pure ((o.1.1, none), u.1, o.2, y)
theorem move_call {x : Call p} (e : ∀ n i j E δ, x ≠ .act n (.enter i j E δ)) (named marks) : moveWith ν C C' N key (.call x named marks) (W, V, y) =
    if W.Admits N x then (Book.step C N x W.book).serve (hostBy (Vault.answer key)) V >>= tail C C' key x named marks W V y
    else pure ((Call.refuse x, none), W, V, y) := by
  have : moveWith ν C C' N key (.call x named marks) (W, V, y) = Wire.move C C' N key (.call x named marks) (W, V, y) := by
    rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
    cases x <;> first | rfl | exact (e _ _ _ _ _ rfl).elim
  rw [this, Wire.move]
  refine ite_congr rfl (fun _ => congrArg₂ _ (congrArg (fun g => Prog.serve g _ V) (funext₂ ?_)) (funext fun o => ?_)) fun _ => rfl
  · rintro (x | x) s <;> rfl
  · rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
    cases x <;> rfl
theorem move_enter' (n i j E δ named marks) : moveWith ν C C' N key (.call (.act n (.enter i j E δ)) named marks) (W, V, y) =
    (Book.step C N (.act n (.enter i j E δ)) W.book).serve (hostBy (Vault.sampled ν key)) V >>= tail C C' key _ named marks W V y := by
  rw [moveWith, ← bind_pure_comp]
  refine congrArg₂ _ ?_ (funext fun o => ?_)
  · simp only [Book.step]
    split
    · simp only [Book.act]
      split_ifs
      · simp only [serve_map, vault, serve_call]; rfl
      · rfl
    · rfl
  · obtain ⟨⟨r, B⟩, V'⟩ := o; cases r <;> rfl

variable {K : Patch p}
/-- The state of the game with no pledges. -/
def fwd (π : Open p) (K : Patch p) (s : State (R := R)) : State (R := R) :=
  (ahead {a | π a ≠ none} K.late (pending π s.1.book) s.1, fore (pending π s.1.book) (grow K s.2.1), noisy K s.2.2)
theorem note_ahead {φ : Open p} {P S} {x : Call p} (u : ∀ n i J υ v, x = .act n (.round i J υ v) → φ (n, i) = none) (named marks B r) :
    (ahead P S φ W).note named marks (up P S B) x r = (ahead P S φ (W.note named marks B x r).1, (W.note named marks B x r).2) := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
  cases x <;> cases r <;> try rfl
  simp only [Desk.note, ahead]
  congr 2; funext a
  by_cases e : a = (n, ‹ℕ›)
  · subst e; simp only [update_self, u _ _ _ _ _ rfl, Option.elim]
  · simp only [update_of_ne e]
theorem note_sender {x : Call p} {named marks B r j l} (e : (W.note named marks B x r).2 = some (j, l)) : sender x r = some l.attempt := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try cases e
  cases x <;> cases r <;> try cases e
  any_goals rfl
  simp only [Desk.note] at e
  split at e <;> cases e
  rfl
theorem noise_fore (φ : Open p) (V V' : Vault p) {x B} (u : Usual π K.late B x) :
    noiseAfter (fore φ (grow K V)) (fore φ (grow K V')) (noisy K y) x = noisy K (noiseAfter V V' y x) := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
  cases x <;> try rfl
  rename_i i j E δ
  obtain ⟨_, _, a⟩ := fore_tries φ (grow K V) (n, i); obtain ⟨_, _, b⟩ := fore_tries φ (grow K V') (n, i)
  simp only [noiseAfter, a, b]
  simp only [grow, grown, Prod.fst_add, add_sub_add_right_eq_sub]
  funext c l
  by_cases e : c = (n, i)
  · subst e
    by_cases z : l = j
    · subst z; simp only [noisy, update_self, if_neg (show l ∉ K.late (n, i) from u)]
    · simp only [noisy, update_self, update_of_ne z]
  · simp only [noisy, update_of_ne e]
theorem Inv.done (h : Inv C π W.book V) {a} (m : a ∈ W.book.rounded) : lag π V a = ∅ := by
  obtain ⟨st, r, a₁, a₂⟩ := h.tidy.rounded a m
  obtain ⟨b₁, -, b₃, -⟩ := h.tied a st r a₁
  unfold lag; split_ifs
  exacts [rfl, by rw [b₁, b₃, a₂, sdiff_self]; rfl]
theorem tail_fwd (h : Inv C π W.book V) (k : Fits K π V) {x : Call p} (u : Usual π K.late W.book x) (named marks) {o : (x.Reply × Book p) × Vault p}
    (same : ∀ a, π a ≠ none → (a ∈ o.1.2.rounded ↔ a ∈ W.book.rounded)) (se : ∀ a, sender x o.1.1 = some a → a ∈ o.1.2.rounded) :
    tail C C' key x named marks (ahead {a | π a ≠ none} K.late (pending π W.book) W) (fore (pending π W.book) (grow K V)) (noisy K y)
      ((o.1.1, up {a | π a ≠ none} K.late o.1.2), fore (pending π W.book) (grow K o.2)) = (fun r => (r.1, fwd π K r.2)) <$> tail C C' key x named marks W V y o ∧
    Ends (fun r => r.2.1.book = o.1.2 ∧ r.2.2.1 = o.2) (tail C C' key x named marks W V y o) := by
  have same' : pending π (W.note named marks o.1.2 x o.1.1).1.book = pending π W.book := by
    rw [note_book]; funext a
    by_cases e : π a = none
    · rw [pending_none (.inl e), pending_none (.inl e)]
    · simp only [pending, same a e]
  simp only [tail]
  rw [note_ahead (by rintro n i J υ v rfl; exact pending_none (.inl u)), noise_fore _ _ _ u]
  simp only [show (up {a | π a ≠ none} K.late o.1.2).requests = o.1.2.requests from rfl]
  split
  · rename_i j l req e
    refine ⟨?_, (Ends.seq_iff _ _).2 (Ends.all (fun _ => ⟨note_book .., rfl⟩) _)⟩
    obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    have ro := se _ (note_sender hm)
    have free : pending π W.book l.attempt = none := by rw [← same', note_book]; exact pending_none (.inr ro)
    have none' : K.late l.attempt = ∅ := by
      by_cases e : π l.attempt = none
      exacts [(k.free e).1, k.1 ▸ h.done ((same _ e).1 ro)]
    simp only [_root_.map_bind, map_pure, fwd, same']
    congr 2
    · simp only [Desk.setting, ahead, free, Option.elim]; rfl
    · simp only [values, ahead, free, fore_none free, Option.elim]; rfl
    · simp only [noisy, none', notMem_empty, if_false]
  · exact ⟨by simp only [map_pure, fwd, same'], note_book .., rfl⟩

variable (C) in
/-- The invariant stays, and no pledged attempt changes. -/
def Calm (π : Open p) (B : Book p) (V : Vault p) (s : State (R := R)) : Prop :=
  Inv C π s.1.book s.2.1 ∧ (∀ a, π a ≠ none → (a ∈ s.1.book.rounded ↔ a ∈ B.rounded)) ∧ Still π V s.2.1
theorem usual (h : Inv C π W.book V) (k : Fits K π V) {x : Call p} (u : Usual π K.late W.book x) (named marks) :
    ((fun r => (r.1, fwd π K r.2)) <$> moveWith ν C C' N key (.call x named marks) (W, V, y)).Same (moveWith ν C C' N key (.call x named marks) (fwd π K (W, V, y))) ∧
    Ends (fun r => Calm C π W.book V r.2) (moveWith ν C C' N key (.call x named marks) (W, V, y)) := by
  have main {g} (w : Walks g (fun V => fore (pending π W.book) (grow K V)) (Left C π W.book V x) (Book.step C N x W.book) V) :
      ((fun r => (r.1, fwd π K r.2)) <$> ((Book.step C N x W.book).serve (hostBy g) V >>= tail C C' key x named marks W V y)).Same
        ((Book.step C N x (up {a | π a ≠ none} K.late W.book)).serve (hostBy g) (fore (pending π W.book) (grow K V)) >>=
          tail C C' key x named marks (ahead {a | π a ≠ none} K.late (pending π W.book) W) (fore (pending π W.book) (grow K V)) (noisy K y)) ∧
      Ends (fun r => Calm C π W.book V r.2) ((Book.step C N x W.book).serve (hostBy g) V >>= tail C C' key x named marks W V y) := by
    obtain ⟨a, b⟩ := (w.and (booked h.tidy x)).run (R := R)
    have same {o : x.Reply × Book p} (g : Grew W.book o.2 x) (a) (m : π a ≠ none) := g.rounded a (by rintro J υ v rfl; exact m u)
    refine ⟨?_, (Ends.seq_iff _ _).2 (b.mono fun o z => (tail_fwd (y := y) h k u named marks (same z.2.2.1) z.2.2.2).2.mono fun r e => ?_)⟩
    · rw [step_up u fun a m => (k.free m).1, serve_map, bind_map_left, _root_.map_bind]
      refine .symm ((a.left _).trans ?_)
      rw [bind_map_left]
      exact b.same fun o z => .of_eq (tail_fwd h k u named marks (same z.2.2.1) z.2.2.2).1
    · rw [Calm, e.1, e.2]
      exact ⟨⟨z.2.1, z.1.1 z.2.2.1, fun a m => ⟨z.2.2.1.key (h.pledged a m).1, z.2.2.1.started.1 (h.pledged a m).2⟩⟩, same z.2.2.1, z.1.2⟩
  by_cases e : ∃ n i j E δ, x = .act n (.enter i j E δ)
  · obtain ⟨n, i, j, E, δ, rfl⟩ := e
    rw [fwd, move_enter', move_enter']
    exact main (walks_enter h k u)
  · have e : ∀ n i j E δ, x ≠ .act n (.enter i j E δ) := fun n i j E δ z => e ⟨n, i, j, E, δ, z⟩
    rw [fwd, move_call e, move_call e]
    by_cases c : W.Admits N x
    · rw [if_pos c, if_pos (show (ahead _ _ _ W).Admits N x from c)]
      exact main (walks h k u e (by rintro n i rfl; exact c))
    · rw [if_neg c, if_neg (show ¬ (ahead _ _ _ W).Admits N x from c)]
      exact ⟨.refl _, h, fun _ _ => .rfl, .refl⟩

/-! ## Roundings and entries, written out -/
variable (C) in
/-- All honest signers have entered the attempt, and it is not rounded. -/
def Entered (B : Book p) (a : Name) : Prop :=
  B.key ≠ none ∧ ∃ r, B.requests[a.1]? = some r ∧ a ∈ B.started ∧ B.entered a = p.signers r.crew \ C ∧ a ∉ B.rounded
def roundAt (a : Name) (J : Vec 6 ℕ) (υ : High) (v : p.Named) (s : State (R := R)) : State (R := R) :=
  ({ s.1 with book := { s.1.book with rounded := insert a s.1.book.rounded }, lead := update s.1.lead a (lead (p := p) J) },
    { s.2.1 with tries := update s.2.1.tries a (rounded s.2.1 a J υ v) }, s.2.2)
/-- A rounding, written out. -/
theorem move_round (n i J υ v named marks) (c : With (R := R) Bytes (fun _ => Out) _) (o)
    (hc : c = moveWith ν C C' N key (.call (.act n (.round i J υ v)) named marks) (W, V, y))
    (ho : o = if Entered C W.book (n, i) ∧ p.OnGrid J then ((some (), none), roundAt (n, i) J υ v (W, V, y)) else ((none, none), W, V, y)) :
    c.Same (pure o) ∧ Ends (· = o) c := by
  rw [hc, ho, move_call (by intro _ _ _ _ _ z; cases z), if_pos (by trivial)]
  simp only [Book.step]
  split
  · rename_i k r hk hr
    have e : (Entered C W.book (n, i) ∧ p.OnGrid J) ↔ (n, i) ∈ W.book.started ∧ W.book.entered (n, i) = p.signers r.crew \ C ∧ (n, i) ∉ W.book.rounded ∧ p.OnGrid J :=
      ⟨fun ⟨⟨_, r', a, b, c, d⟩, g⟩ => by cases hr.symm.trans a; exact ⟨b, c, d, g⟩, fun ⟨b, c, d, g⟩ => ⟨⟨by simp [hk], r, hr, b, c, d⟩, g⟩⟩
    simp only [Book.act]
    by_cases c : Entered C W.book (n, i) ∧ p.OnGrid J
    · rw [if_pos c, if_pos (e.1 c)]
      simp only [serve_map, vault, serve_call, bind_map_left]
      refine ⟨Prog.Same.sample_pure ((), (roundAt (n, i) J υ v (W, V, y)).2.1) _, fun o ho => ?_⟩
      rw [mem_pure ho]; rfl
    · rw [if_neg c, if_neg (mt e.2 c)]; exact ⟨.refl _, rfl⟩
  · rename_i no
    rw [if_neg fun ⟨⟨a, r, b, _⟩, _⟩ => let ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 a; no k r hk b]; exact ⟨.refl _, rfl⟩
/-- The signer may enter. -/
def Opens (B : Book p) (a : Name) (j : p.Party) : Prop := B.key ≠ none ∧ B.requests[a.1]? ≠ none ∧ B.status j a.1 ≠ .idle ∧ a ∈ B.started ∧ j ∉ B.entered a
def enterAt (a : Name) (j : p.Party) (z : Pair) (d : Vec 6 Fq) (s : State (R := R)) : State (R := R) :=
  let t := s.2.1.tries a
  ({ s.1 with book := { s.1.book with entered := update s.1.book.entered a (insert j (s.1.book.entered a)) } },
    { s.2.1 with tries := update s.2.1.tries a { t with entered := insert j t.entered, noise := t.noise + z, terms := t.terms + d } },
    update s.2.2 a (update (s.2.2 a) j (s.2.2 a j + modq z.1)))
variable (key) in
/-- What the terms that are still to come add up to, less the images of their noises. -/
def base (V : Vault p) (a : Name) : Vec 6 Fq := let t := V.tries a
  image key.1.2 t.noise + (fun i => (t.dither.modq i - (V.cores (t.plan.block i)).residue i) * 16⁻¹) - t.terms
variable (ν) in
def noiseOf (V : Vault p) (a : Name) (j : p.Party) : PMF Pair := ν ((V.tries a).plan.split.share (V.nonces (V.tries a).plan.nonce).x j)
theorem move_entry {a : Name} {j} (h : Opens W.book a j) (E δ named marks) (c : With (R := R) Bytes (fun _ => Out) _)
    (hc : c = moveWith ν C C' N key (.call (.act a.1 (.enter a.2 j E δ)) named marks) (W, V, y)) :
    c.Same (sample (noiseOf ν V a j) >>= fun z => sample (if insert j (V.tries a).entered = (V.tries a).plan.honest then
      .pure (base key V a + image key.1.2 z + E) else unif (Vec 6 Fq)) >>= fun d => pure ((some d, none), enterAt a j z d (W, V, y))) ∧
    Ends (fun o => ∃ z d, o.2 = enterAt a j z d (W, V, y)) c := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 h.1
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h.2.1
  simp only [hc, moveWith, Book.step, hk, hr, Book.act, if_pos h.2.2, serve_map, vault, serve_call, sampling, Functor.map_map]
  have e : Vault.sampled ν key (.enter a j E δ) V = (noiseOf ν V a j).bind fun z => (if insert j (V.tries a).entered = (V.tries a).plan.honest then
      .pure (base key V a + image key.1.2 z + E) else unif (Vec 6 Fq)).map fun d => (d, (enterAt a j z d (W, V, y)).2.1) := by
    simp only [Vault.sampled, bind, pure, noiseOf]
    refine congrArg _ (funext fun z => ?_)
    split_ifs
    · rw [PMF.pure_map, PMF.pure_bind, base, image_add, show ∀ a b c d e : Vec 6 Fq, a + b + c + d - e = a + c - e + b + d from fun _ _ _ _ _ => by abel]; rfl
    · rfl
  have f (z d) : noted y a j V (enterAt a j z d (W, V, y)).2.1 = (enterAt a j z d (W, V, y)).2.2 := by
    simp only [noted, enterAt, update_self, Prod.fst_add, add_sub_cancel_left]
  rw [e]
  refine ⟨Prog.Same.trans (Prog.Same.sample_bind _ _ _) (.right _ fun z => Prog.Same.trans (Prog.Same.sample_map _ _ _) (.right _ fun d => .of_eq ?_)),
    (Ends.map_iff _ _).2 fun o ho => ?_⟩
  · simp only [comp, f, ← hk]; rfl
  · obtain ⟨z, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact ⟨z, d, by simp only [f, ← hk]; rfl⟩
theorem move_shut {a : Name} {j} (h : ¬ Opens W.book a j) (E δ named marks) :
    moveWith ν C C' N key (.call (.act a.1 (.enter a.2 j E δ)) named marks) (W, V, y) = pure ((none, none), W, V, y) := by
  have f : noted y a j V V = y := by simp [noted, modq_zero]
  simp only [moveWith, Book.step]
  split
  · rename_i k r hk hr
    simp only [Book.act]
    rw [if_neg fun c => h ⟨by simp [hk], by simp [hr], c⟩, serve_pure, map_pure, f]
  · rw [serve_pure, map_pure, f]

end MoulinCores.Wire.Pledges
