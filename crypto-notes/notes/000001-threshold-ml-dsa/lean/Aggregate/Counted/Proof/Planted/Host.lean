import Aggregate.Counted.Proof.Planted.Code
/-! # The answers to moves, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Aggregate.Planted
open Classical Common Cost Cost.Val Form Function
open Cost.Data (code)
open Forgers hiding cell first host last Move Reply State Log Low Ctx logAt held keysAt library check Prices Caps Player cell_made
  first_made sign_made corrupt_made hash_made hostCode hostCode_size host_sim credited ev_state ev_read ev_write ex_sign ex_keygen
  ev_blank ev_unsigned ex_request logOf asks

variable {C : Ctx} {v : Val} {c c' : Code} {a a' b m m' U : ℕ}

theorem sign_made (u : Fin U) (cr : Code) : Made (150 + U.size + cr.size) fun c => ∀ (C : Ctx) I (W : Below C.ρ U I C.R) cs cg g,
    Coded C W cr cs cg g → ∀ a a' b (x : Fin U × Bytes) s w t, sized b x w → held C U a a' s t →
    Ex C.E 0 C.J (pair w t) (host W u (.inl (.inl (.inl x))) s) (both (sized (α := Option C.X.Γ.Sig) C.κ) (held C U a a')) c
      (C.p.sign + (asks (X := C.X) u (.inl (.inl (.inl x)))).toNat * g.2.1 + C.p.bit * (C.κ + b + 1) + 6 * b + 2 * U.size + 120) :=
  ⟨_, fun C I W cs cg g H a a' b x s w t hx hs =>
    have e₁ : Ev C.E (pair w t) x (sized b) .fst 1 := ⟨w, 1, rfl, hx, le_rfl⟩
    have e₂ := ev_state (w := w) hs
    have e₃ := ev_right (ev_get (ev_left (ev_left e₂)) (ev_one e₁))
    ex_le (ex_branch (ev_eq (ev_one e₁) (ev_place u))
      (ex_map (ex_on (e₃.two (ev_other e₁)) fun _ ⟨_, _, e, h1, h2⟩ => e ▸ H.request _ _ _ _ _ _ h1 h2) fun z =>
        ev_both (ev_snd z.ok) (ev_both (ev_left e₂).inRound (ev_both (ev_both
          (ev_put (ev_left (ev_left (ev_right e₂))).inRound (ev_other e₁).inRound (ev_true trivial))
          (ev_right (ev_left (ev_right e₂))).inRound) (ev_right (ev_right e₂)).inRound)))
      (ex_map (ex_sign (ev_coded e₃ (ev_other e₁))) fun z => ev_both (ev_snd z.ok) e₂.inRound))
      (by by_cases e : x.1 = u <;> simp only [wd_eq, asks, e, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, if_true, if_false] <;> omega),
    have := sized_place u; have : Sized cr cr.size := ⟨le_rfl⟩
    Sized.out.trans (by simp only [Nat.size_one, show Nat.size 2 = 2 from rfl]; omega)⟩
theorem corrupt_made (u : Fin U) : Made (100 + U.size) fun c => ∀ (C : Ctx) I (W : Below C.ρ U I C.R) a a' b (i : Fin U) s w t,
    sized b i w → held C U a a' s t → Ex C.E 0 C.J (pair w t) (host W u (.inl (.inl (.inr (.inl i)))) s)
      (both (sized (α := C.X.Γ.SK) C.κ) (held C U a a')) c (3 * b + 2 * U.size + 100) :=
  ⟨_, fun C I W a a' b x s w t hx hs =>
    have e₁ : Ev C.E (pair w t) x (sized b) .fst 1 := ⟨w, 1, rfl, hx, le_rfl⟩
    have e₂ := ev_state (w := w) hs
    have e₃ := ev_left (ev_right e₂)
    ex_le (Ex.pure (h := ev_both (ev_right (ev_get (ev_left (ev_left e₂)) e₁)) (ev_both (ev_left e₂) (ev_both (ev_both (ev_left e₃)
      (ev_both (ev_or (ev_left (ev_right e₃)) (ev_eq e₁ (ev_place u))) (ev_right (ev_right e₃)))) (ev_right (ev_right e₂))))))
      (by simp only [wd_eq]; omega),
    have := sized_place u; Sized.out.trans (by simp only [Nat.size_one]; omega)⟩
theorem ev_salts {l : List (C.X.F.List' × C.X.F.Salt)} (h : Ev C.E v l (listsAt C a) c m) :
    Ev C.E v (fun x => l.lookup x) (table (maybe (sized C.v))) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun w u => ⟨w.fst, 1, rfl, u.1, le_rfl⟩
theorem ev_record {l : List (C.X.F.List' × C.X.F.Salt)} (h : Ev C.E v l (listsAt C a) c m) : Ev C.E v l (sized a) (.comp .snd c) (m + 1 + 1) :=
  h.comp fun w u => ⟨w.snd, 1, rfl, u.2, le_rfl⟩
theorem ev_listed {l : List (C.X.F.List' × C.X.F.Salt)} {x y} {c'' m''} (h : Ev C.E v l (listsAt C a) c m) (h' : Ev C.E v x (sized b) c' m')
    (h'' : Ev C.E v y (sized C.v) c'' m'') : Ev C.E v ((x, y) :: l) (listsAt C (a + b + C.v + 2))
      (.pair (ap .put (.comp .fst c) (.pair c' (.pair (.num 1) c''))) (.pair (.pair c' c'') (.comp .snd c)))
      (2 * (m + m' + m'') + 2 * b + 13) :=
  (((ev_put (ev_salts h) h' (ev_some h'')).two ((ev_coded h' h'').two (ev_record h))).as fun _ ⟨_, _, e, h1, _, _, e', h2, h3⟩ => by
    subst e e'
    refine ⟨fun z => ?_, by rw [h2.1, h3.1]; rfl, ?_⟩
    · have := h1 z
      by_cases k : z = x
      · subst k; simpa [Val.fst] using this
      · have k' : (z == x) = false := by simpa using k
        simpa only [update_of_ne k, List.lookup_cons, k', Val.fst] using this
    · have h4 := h2.2; have h5 := h3.2
      change Val.size _ + Val.size _ + 1 ≤ _; omega).le (by omega)
theorem listsAt_le {l w} (h : listsAt C a l w) (e : a ≤ b) : listsAt C b l w := ⟨h.1, sized_le e h.2⟩
theorem listing_made (cs : Code) : Made (150 + cs.size) fun c => ∀ U (u : Fin U) (C : Ctx) I (W : Below C.ρ U I C.R) cr cg g,
    Coded C W cr cs cg g → ∀ a a' b l s w t, sized b l w → held C U a a' s t →
    Ex C.E 0 C.J (pair w t) (host W u (.inl (.inl (.inr (.inr l)))) s)
      (both (sized (α := C.X.F.Salt) C.v) (held C U a (a' + b + C.v + 2))) c (C.p.draw + g.2.2 + C.p.index * b + 5 * b + 150) :=
  ⟨_, fun U u C I W cr cg g H a a' b x s w t hx hs =>
    have e₁ : Ev C.E (pair w t) x (sized b) .fst 1 := ⟨w, 1, rfl, hx, le_rfl⟩
    have e₂ := ev_state (w := w) hs
    ex_le (ex_elim (ev_ite (ev_hashed e₁) (ev_get (f := fun x => s.2.2.lookup x) (ev_salts (ev_right (ev_right e₂))) e₁) ev_none)
      (ex_map (ex_on e₁ (H.salt x b)) fun z => ev_both (ev_snd z.ok) (ev_both (ev_left e₂).inRound (ev_both (ev_left (ev_right e₂)).inRound
        (ev_listed (ev_right (ev_right e₂)).inRound e₁.inRound (ev_snd z.ok)))))
      fun z => Ex.pure (h := ev_both (ev_snd z.ok) (e₂.inRound.as fun _ h => ⟨h.1, h.2.1, listsAt_le h.2.2 (by omega)⟩))) (by omega),
    have : Sized cs cs.size := ⟨le_rfl⟩; Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one, show Nat.size 12 = 4 from rfl]; omega)⟩
theorem entry_made (cg : Code) : Made (110 + cg.size) fun c => ∀ U (u : Fin U) (C : Ctx) I (W : Below C.ρ U I C.R) cr cs g,
    Coded C W cr cs cg g → ∀ a a' β s w t, sized C.κ β w → held C U a a' s t →
    Ex C.E 0 C.J (pair w t) (host W u (.inl (.inr β)) s) (both (sized (α := C.X.D.Entry) C.κ) (held C U a a')) c
      (g.1 + 2 * C.p.entry + 4 * C.κ + 110) :=
  ⟨_, fun U u C I W cr cs g H a a' x s w t hx hs =>
    have e₁ : Ev C.E (pair w t) x (sized C.κ) .fst 1 := ⟨w, 1, rfl, hx, le_rfl⟩
    have e₂ := ev_state (w := w) hs
    have e₃ := ev_right (ev_right (ev_left e₂))
    ex_le (ex_map (ex_on (ev_both (ev_left e₃) (ev_both (ev_right e₃) e₁)) ((read_made cg).spec C U I W cr cs g H _ _ _)) fun z =>
      ev_both (ev_snd z.ok) e₂.inRound) (by omega), Sized.out.trans (by omega)⟩
theorem hash_made : Made 190 fun c => ∀ U (u : Fin U) (C : Ctx) I (W : Below C.ρ U I C.R) a a' b x s w t, sized b x w → held C U a a' s t →
    Ex C.E 0 C.J (pair w t) (host W u (.inr x) s)
      (both (sized (α := C.X.F.proof.Out) C.κ) (held C U (a + 4 * b + C.v + 3) a')) c (C.p.draw + 4 * b + 150) :=
  ⟨_, fun U u C I W a a' b x s w t hx hs =>
    have e₁ : Ev C.E (pair w t) x (sized b) .fst 1 := ⟨w, 1, rfl, hx, le_rfl⟩
    have e₂ := ev_state (w := w) hs
    have e₃ := ev_left (ev_right e₂)
    ex_le (ex_map (ex_on (e₁.two (ev_right (ev_right e₃))) fun _ ⟨_, _, e, h1, h2⟩ => e ▸ cell_made.spec C _ _ C.J a b x _ _ _ h1 h2) fun z =>
      ev_both ((ev_left (ev_snd z.ok)).as fun _ ⟨k, _⟩ => ⟨k, k ▸ C.fits.short.1.2 _⟩) (ev_both (ev_left e₂).inRound (ev_both (ev_both (ev_left e₃).inRound
        (ev_both (ev_left (ev_right e₃)).inRound (ev_right (ev_snd z.ok)))) (ev_right (ev_right e₂)).inRound)))
      (by omega), Sized.out.trans (by decide +kernel)⟩
/-- Runs t or e on the rest of a tagged input, by its tag. -/
abbrev byTag (t e : Code) : Code := .ite (.comp .fst .fst) (.comp t (.pair (.comp .snd .fst) .snd)) (.comp e (.pair (.comp .snd .fst) .snd))
theorem tag_left {Q β : Type} {R : Q → Type} {J : Port Q R} {E : Library} {p : Prog Q R β} {r : Rep β} {w t : Val} {n : ℕ}
    (h : Ex E 0 J (pair w t) p r c' n) : Ex E 0 J (pair (pair (num 0) w) t) p r (byTag c c') (n + 10) :=
  ex_zero (k := 3) rfl (h.after (k := 5) rfl)
theorem tag_right {Q β : Type} {R : Q → Type} {J : Port Q R} {E : Library} {p : Prog Q R β} {r : Rep β} {w t : Val} {n : ℕ}
    (h : Ex E 0 J (pair w t) p r c n) : Ex E 0 J (pair (pair (num 1) w) t) p r (byTag c c') (n + 10) :=
  ex_one (k := 3) rfl (h.after (k := 5) rfl)
def hostCode (u : Fin U) (cr cs cg : Code) : Code := byTag hash_made.code (byTag (entry_made cg).code
  (byTag (byTag (listing_made cs).code (corrupt_made u).code) (sign_made u cr).code))
theorem hostCode_size (u : Fin U) (cr cs cg : Code) : (hostCode u cr cs cg).size ≤ 800 + 2 * U.size + cr.size + cs.size + cg.size := by
  unfold hostCode; exact Sized.out.trans (by omega)
/-- The charge for a move, beside its bits. -/
def Ctx.base (C : Ctx) {U : ℕ} (u : Fin U) (g : ℕ × ℕ × ℕ) : Move C.X U → ℕ
  | .inl (.inl (.inr (.inr _))) => C.p.draw + C.p.index * (C.v + 3) + 2 ^ 8 + g.2.2
  | .inl (.inl x) => C.p.sign + C.p.bit * (C.κ + 1) + 2 ^ 3 * U.size + 2 ^ 8 +
      (asks (X := C.X) u (.inl (.inl x))).toNat * g.2.1
  | .inl (.inr _) => g.1 + 2 * C.p.entry + 4 * C.κ + 2 ^ 8
  | .inr _ => C.p.draw + C.p.index * (C.v + 3) + 2 ^ 8
/-- The whole charge for a move. -/
abbrev Ctx.fare (C : Ctx) {U : ℕ} (u : Fin U) (g : ℕ × ℕ × ℕ) (x : Move C.X U) : ℕ := C.base u g x + (code x).size * (4 * C.p.index + 8) +
  (signs x).toNat * (code x).size * C.p.bit
/-- The state is held, with a credit for each bit of the log and of the record. -/
def credited (C : Ctx) (U k : ℕ) : Rep (State C.ρ U) := fun s t => ∃ a a', held C U a a' s t ∧ C.p.index * (a + a') ≤ k
theorem host_sim {I : Type} {W : Below C.ρ U I C.R} {cr cs cg g} (H : Coded C W cr cs cg g) (u : Fin U) (x : Move C.X U) (s t k)
    (h : credited C U k s t) : Sim 0 C.J (fun y (z : Val × ℕ) j => sized C.κ y.1 z.1.fst ∧ ∃ k', credited C U k' y.2 z.1.snd ∧
      z.2 + (code x).size + j + k' ≤ C.fare u g x + k)
      (host W u x s) (run C.E (hostCode u cr cs cg) (pair (code x) t)) := by
  obtain ⟨a, a', hs, hk⟩ := h
  rcases x with ((x | x | x) | x) | x
  · refine (tag_left (tag_left (tag_left ((sign_made u cr).spec C I W cs cg g H a a' _ x s _ t ⟨rfl, le_rfl⟩ hs)))).out.mono
      fun y z j ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, k, ⟨a, a', h2, hk⟩, ?_⟩
    unfold Ctx.fare
    rw [show (code (.inl (.inl (.inl x)) : Move C.X U)).size = (code x).size + 6 by change 1 + (1 + (1 + _ + 1) + 1) + 1 = _; omega]
    simp only [Ctx.fare, Ctx.base, signs, Bool.toNat_true, Bool.toNat_false]; ring_nf at *; omega
  · refine (tag_left (tag_left (tag_right (tag_left ((corrupt_made u).spec C I W a a' _ x s _ t ⟨rfl, le_rfl⟩ hs))))).out.mono
      fun y z j ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, k, ⟨a, a', h2, hk⟩, ?_⟩
    unfold Ctx.fare
    rw [show (code (.inl (.inl (.inr (.inl x))) : Move C.X U)).size = (code x).size + 9 by
      change 1 + (1 + (2 + (1 + _ + 1) + 1) + 1) + 1 = _; omega]
    simp only [Ctx.fare, Ctx.base, signs, Bool.toNat_true, Bool.toNat_false]; ring_nf at *; omega
  · refine (tag_left (tag_left (tag_right (tag_right ((listing_made cs).spec U u C I W cr cg g H a a' _ x s _ t ⟨rfl, le_rfl⟩ hs))))).out.mono
      fun y z j ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1.1, h1.1 ▸ C.fits.short.2.2.2.1.2 _⟩, _, ⟨_, _, h2, le_rfl⟩, ?_⟩
    unfold Ctx.fare
    rw [show (code (.inl (.inl (.inr (.inr x))) : Move C.X U)).size = (code x).size + 10 by
      change 1 + (1 + (2 + (2 + _ + 1) + 1) + 1) + 1 = _; omega]
    simp only [Ctx.fare, Ctx.base, signs, Bool.toNat_true, Bool.toNat_false]; ring_nf at *; omega
  · refine (tag_left (tag_right ((entry_made cg).spec U u C I W cr cs g H a a' x s _ t ⟨rfl, C.fits.short.2.1.2 x⟩ hs))).out.mono
      fun y z j ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, k, ⟨a, a', h2, hk⟩, ?_⟩
    simp only [Ctx.fare, Ctx.base, signs, Bool.toNat_true, Bool.toNat_false]; ring_nf at *; omega
  · refine (tag_right (hash_made.spec U u C I W a a' _ x s _ t ⟨rfl, le_rfl⟩ hs)).out.mono
      fun y z j ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, _, ⟨_, _, h2, le_rfl⟩, ?_⟩
    unfold Ctx.fare
    rw [show (code (.inr x : Move C.X U)).size = (code x).size + 3 by change 2 + _ + 1 = _; omega]
    simp only [Ctx.fare, Ctx.base, signs, Bool.toNat_true, Bool.toNat_false]; ring_nf at *; omega
end Aggregate.Planted
