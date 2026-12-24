import Aggregate.Counted.Proof.Host
/-! # The last step, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace Aggregate.Forgers
open Classical Common Cost Cost.Val Form Function
open Cost.Data (code)
variable {X : Ctx} {v : Val} {c c' c'' : Code} {a b m m' m'' U : ℕ}

/-- The charge for one call of the check. -/
def Ctx.each (X : Ctx) : ℕ := X.p.draw + 4 * X.s + 61 + X.p.index * (4 * X.s + X.v + 3)
theorem hosts : Hosts X.E 0 (byCodes (fun _ : X.F.proof.In => X.F.proof.Out) X.s X.each) X.J
    (fun k T t => ∃ a, logAt X a T t ∧ X.p.index * a ≤ k) cell cell_made.code where
  call x w T t k hx := fun ⟨a, hT, hk⟩ => by
    obtain rfl : w = code x := Sum.inl.inj hx.1
    refine (cell_made.spec X _ _ X.J a X.s x T _ t ⟨rfl, hx.2⟩ hT).out.mono fun y z g ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨h1.1, _, ⟨_, h2, le_rfl⟩, ?_⟩
    change _ ≤ X.each + k
    unfold Ctx.each; ring_nf at *; omega
  pass x z s hx := nomatch hx.1
theorem ex_check (y : X.Y) : Ex X.E 0 (byCodes (fun _ : X.F.proof.In => X.F.proof.Out) X.s X.each) (code y) (check X.said y) (sized 2) (.box 3)
    (X.p.check + X.p.bit * (code y).size + 1 + X.c * X.each) := ⟨by
  change Sim _ _ _ _ (Prog.bind (Prog.via _ (boxed (check X.said) (code y))) _)
  rw [boxed_code]
  refine (sim_coded _ _ (X.fits.calls y) (X.fits.cells y)).right _ ?_
  rintro ok _ g ⟨rfl, hg⟩
  exact ⟨⟨rfl, Small.out ok⟩, Nat.add_le_add_left hg _⟩⟩
theorem ev_pairs {y : X.Y} (h : Ev X.E v y (sized (code y).size) c m) : Ev X.E v (X.F.asserts (X.said y).1)
    (many (sized (2 * (code y).size + 1)) (code y).size) (.comp (.box 4) c) (m + (X.p.check + X.p.bit * (code y).size + 1) + 1) :=
  ev_box h fun w ⟨e, _⟩ => by
    subst e
    refine ⟨code (X.F.asserts (X.said y).1), ?_, (many_code fun x hx => ⟨rfl, (X.fits.pairs y).2 x hx⟩).le (X.fits.pairs y).1, le_rfl⟩
    exact boxed_code (fun y => (pure (X.F.asserts (X.said y).1) : Closed _)) y
theorem size_forged (y : X.Y) (e : Option (X.Γ.PK × Bytes)) (T) (h : (code e).size ≤ b) :
    (code (forged X.said y e T)).size ≤ b + 2 ^ 16 + 3 := by
  have h2 := X.fits.read y e T
  change (code (forged X.said y e T).1).size + (code (forged X.said y e T).2).size + 1 ≤ _
  cases e with
  | none => have : (code (forged X.said y none T).1).size = 2 := by change (code ([] : Bytes)).size = 2; decide
            omega
  | some e =>
    have : (num 1).size + ((code e.1).size + (code e.2).size + 1) + 1 ≤ b := h
    change (code e.2).size + _ + 1 ≤ _; omega
theorem ev_forged {y : X.Y} {e T} (h : Ev X.E v (y, e) (sized b) c m) (h' : Ev X.E v T (logAt X a) c' m') :
    Ev X.E v (forged X.said y e T) (sized (b + 2 ^ 16 + 3)) (.comp (.box 5) (.pair c c'))
      (m + m' + 1 + (X.p.decode + X.p.bit * b + X.p.index * a + 1) + 1) :=
  ev_box (h.two h') fun w ⟨_, t, e₀, ⟨e₁, h1⟩, h2⟩ => by
    subst e₀ e₁
    refine ⟨code (forged X.said y e T), ?_, ⟨rfl, size_forged y e T (le_pair h1).2⟩,
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _) (Nat.mul_le_mul_left _ h2.2)⟩
    rw [← show logOf X.F t = T from logOf_eq h2]
    exact boxed_code (fun z : X.Y × _ => (pure (forged X.said z.1 z.2 (logOf X.F t)) : Closed _)) (y, e)
theorem ev_elim {α β : Type} {E : Library} {o : Option α} {x : β} {f : α → β} {r : Rep α} {r' : Rep β} (h : Ev E v o (maybe r) c m)
    (h' : Ev E v x r' c' m') (h'' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) r' c'' m'') :
    Ev E v (o.elim x f) r' (onSome c c' c'') (m + max m' m'' + 11) := Ev.caseOption (fun o => o.elim x f) h h' h''
theorem ev_some {α : Type} {E : Library} {x : α} {r : Rep α} (h : Ev E v x r c m) : Ev E v (some x) (maybe r) (.pair (.num 1) c) (m + 3) :=
  inferInstance
theorem ev_none {α : Type} {E : Library} {r : Rep α} : Ev E v (none : Option α) (maybe r) (.num 0) 1 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem pick_made : Made 150 fun c => ∀ (X : Ctx) pk signed l w d k,
    both (sized (2 ^ 16)) (both (table (sized 2)) (many (sized d) k)) (pk, signed, l) w →
    Ev X.E w (pick (Γ := X.Γ) pk signed l) (maybe (sized d)) c (k * (3 * d + 2 ^ 16 + k.size + 100) + 30) :=
  ⟨_, fun X pk signed l w d k hw =>
    have e := ev_id (E := X.E) hw
    (Ev.foldl (maybe (sized d)) (ev_right (ev_right e)) ev_none fun z => ev_elim (ev_left (ev_snd z.ok))
      (ev_ite (ev_and (ev_eq (ev_one (ev_right (ev_snd z.ok))) (ev_left e).inRound)
        (ev_not (ev_get (ev_left (ev_right e)).inRound (ev_other (ev_right (ev_snd z.ok)))))) (ev_some (ev_right (ev_snd z.ok))) ev_none)
      fun z' => ev_some (ev_snd z'.ok)).le (by
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left k
          (show _ ≤ 3 * d + 2 ^ 16 + k.size + 100 by omega)) _) _) (by omega)),
    Sized.out.trans (by decide +kernel)⟩
theorem close_made (u : Fin U) : Made (300 + U.size) fun c => ∀ (X : Ctx) (y : X.Y) s t a a' (r : Prop × Log X.F) w, held X U a s t →
    both (sized 2) (logAt X a') r w → Ev X.E (pair (pair (code y) t) w)
      (forged X.said y (if r.1 ∧ ¬ s.2.2.1 then pick (s.1 u).1 s.2.1 (X.F.asserts (X.said y).1) else none) r.2)
      (sized (3 * (code y).size + 2 ^ 16 + 8)) c (X.p.check + X.p.decode + X.p.index * a' + X.p.bit * (4 * (code y).size + 5) +
        (code y).size * (7 * (code y).size + 2 ^ 16 + 103) + 3 * U.size + 120) :=
  ⟨_, fun X y s t a a' r w hs hr =>
    have e₁ : Ev X.E (pair (pair (code y) t) w) y (sized (code y).size) (.comp .fst .fst) 3 := ⟨_, 3, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
    have e₂ := (ev_state (w := code y) hs).inRound (s := w)
    have e₃ := ev_snd (E := X.E) (v := pair (code y) t) hr
    (ev_wide (ev_forged (ev_coded e₁ ((ev_ite (ev_and (ev_left e₃) (ev_not (ev_left (ev_right (ev_right e₂)))))
      ((ev_both (ev_left (ev_get (ev_left e₂) (ev_place u))) (ev_both (ev_left (ev_right e₂)) (ev_pairs e₁))).comp
        (pick_made.spec X _ _ _ · _ _)) ev_none).encoded (s := encodesMaybe))) (ev_right e₃)) (by omega)).le (by
      have : (code y).size * (code y).size.size ≤ (code y).size * (code y).size :=
        Nat.mul_le_mul_left _ (Nat.size_le.2 Nat.lt_two_pow_self)
      simp only [wd_eq]; ring_nf at *; omega),
    have := sized_place u; Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one, show Nat.size 4 = 3 from rfl, show Nat.size 5 = 3 from rfl]; omega)⟩
def lastCode (u : Fin U) : Code := .comp (close_made u).code (.pair .id (.comp (.serve (.box 3) cell_made.code) withLog))
theorem lastCode_size (u : Fin U) : (lastCode u).size ≤ 450 + U.size := by
  unfold lastCode; exact Sized.out.trans (by simp only [show Nat.size 3 = 2 from rfl]; omega)
/-- The charge for an output of o bits. -/
def Ctx.ends (X : Ctx) (U o : ℕ) : ℕ := X.c * X.each + (2 * X.p.check + X.p.decode + (o + 1) * (5 * X.p.bit + 2 ^ 4 * o + 2 ^ 18)) + 3 * U.size
theorem last_sim (u : Fin U) (y : X.Y) (s t k) (h : credited X U k s t) :
    Sim 0 X.J (fun b (z : Val × ℕ) g => z.1 = code b ∧ z.2 + (code y).size + z.1.size + g ≤ X.ends U (code y).size + k)
      (last X.said u y s) (run X.E (lastCode u) (pair (code y) t)) := by
  obtain ⟨a, hs, hk⟩ := h
  refine sim_then (sim_after (u := pair (code y) t.snd.snd.snd) (k := 9) rfl (Ex.serve hosts (ex_check y) ⟨a, hs.2.2.2, hk⟩)) ?_
  rintro r _ g ⟨z, ⟨h1, k', ⟨a', h2, h3⟩, h4⟩, rfl⟩
  obtain ⟨w, m, h5, h6, h7⟩ := ((close_made u).spec X y s t a a' r z.1 hs ⟨h1, h2⟩).out
  refine ⟨w, m, h5, h6.1, ?_⟩
  have h8 := h6.2
  unfold Ctx.ends; ring_nf at *; omega
end Aggregate.Forgers
