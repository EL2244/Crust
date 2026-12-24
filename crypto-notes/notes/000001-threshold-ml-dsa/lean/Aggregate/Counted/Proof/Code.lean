import Aggregate.Counted.Proof.Boxes
import Aggregate.Counted.Proof.Layer
/-! # The three steps as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace Aggregate.Forgers
open Classical Common Cost Cost.Val Form Function
open Cost.Data (code)

/-- All that is chosen after the programs. -/
structure Ctx where
  Γ : Scheme
  [i₁ : Inhabited Γ.Sig]
  F : Form Γ (noDigest Γ.Sig)
  [i₂ : Unique F.Salt]
  Y : Type
  said : Y → F.Sub × F.proof.Pf
  [d₁ : Data Γ.PK] [d₂ : Data Γ.SK] [d₃ : Data Γ.Sig] [d₄ : Data F.proof.In] [d₅ : Data F.proof.Out] [d₆ : Data Y]
  [n₁ : Nonempty Y] [n₂ : Nonempty Γ.PK] [n₃ : Nonempty Γ.SK]
  (c s v : ℕ)
  fits : Fits said c s v
  p : Prices
attribute [instance] Ctx.i₁ Ctx.i₂ Ctx.d₁ Ctx.d₂ Ctx.d₃ Ctx.d₄ Ctx.d₅ Ctx.d₆ Ctx.n₁ Ctx.n₂ Ctx.n₃
variable (X : Ctx)
instance : Inj X.Γ.PK := ⟨X.fits.codes.1⟩
instance : Inj X.Γ.SK := ⟨X.fits.codes.2.1⟩
instance : Inj X.Γ.Sig := ⟨X.fits.codes.2.2.1⟩
instance : Inj X.F.proof.In := ⟨X.fits.codes.2.2.2.1⟩
instance : Inj X.F.proof.Out := ⟨X.fits.codes.2.2.2.2.1⟩
instance : Inj X.Y := ⟨X.fits.codes.2.2.2.2.2⟩
def Ctx.E : Library := library X.said X.p
/-- Requests to the signer below. -/
def Ctx.J : Port (Empty ⊕ Bytes) (Signs X.Γ) :=
  ⟨fun x u => u = .inl (code x), fun x r w => w = code r ∧ w.size ≤ 2 ^ 16, fun _ => X.p.request⟩
/-- A table of at most a bits that holds the log. -/
def logAt (a : ℕ) : Rep (Log X.F) := fun T t => table (maybe (sized X.v)) T t ∧ t.size ≤ a
abbrev keysAt (U : ℕ) : Rep (Fin U → X.Γ.PK × X.Γ.SK) := table (both (sized (2 ^ 16)) (sized (2 ^ 16)))
def held (U a : ℕ) : Rep (State X.F U) := both (keysAt X U) (both (table (sized 2)) (both (sized 2) (logAt X a)))
variable {X} {v : Val} {c c' c'' : Code} {a b m m' m'' : ℕ}
theorem logAt_le {T t} (h : logAt X a T t) (e : a ≤ b) : logAt X b T t := ⟨h.1, h.2.trans e⟩
theorem logOf_eq {T t} (h : logAt X a T t) : logOf X.F t = T := funext fun x => by
  have := h.1 x
  unfold logOf
  cases e : T x with
  | none => rw [e] at this; exact if_neg fun z => z.1 this
  | some y =>
    rw [e] at this
    refine (if_pos ⟨fun z => by have h1 := this.1; rw [z] at h1; simp [Val.fst] at h1, y, this.2.1.symm⟩).trans ?_
    rw [this.2.1, decode_code]
theorem ev_read {T : Log X.F} {x} (h : Ev X.E v T (logAt X a) c m) (h' : Ev X.E v x (sized b) c' m') :
    Ev X.E v (T x) (maybe (sized X.v)) (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ hu hu' =>
  ⟨hu'.1 ▸ hu.1 x, Nat.mul_le_mul_left 2 hu'.2⟩
theorem ev_write {T : Log X.F} {x y} (h : Ev X.E v T (logAt X a) c m) (h' : Ev X.E v x (sized b) c' m')
    (h'' : Ev X.E v y (sized X.v) c'' m'') : Ev X.E v (update T x (some y)) (logAt X (a + 4 * b + X.v + 3))
      (ap .put c (.pair c' (.pair (.num 1) c''))) (m + (m' + (m'' + 3) + 1) + 1 + 2 * b + 1) := by
  have k : Ev X.E v (some y) (fun _ w => w = pair (num 1) (code y) ∧ (code y).size ≤ X.v) (.pair (.num 1) c'') (m'' + 3) :=
    (h''.tag 1 fun _ u => ⟨by rw [u.1], u.1 ▸ u.2⟩).le (by simp; omega)
  refine h.op .put (h'.two k) ?_
  rintro t _ ht ⟨_, _, rfl, ⟨rfl, hx⟩, rfl, hy⟩
  refine ⟨⟨fun z => ?_, ?_⟩, Nat.mul_le_mul_left 2 hx⟩
  · change maybe _ _ ((t.put (code x).path _).get _)
    rw [get_put]
    by_cases e : z = x
    · subst e; rw [if_pos rfl, update_self]; exact ⟨rfl, rfl, hy⟩
    · rw [if_neg fun h => e (Inj.out h), update_of_ne e]; exact ht.1 z
  · have h1 := size_put (pair (num 1) (code y)) (code x).path t
    have h2 := (code x).length_path
    have h3 := ht.2
    have h4 : (code x).size ≤ b := hx
    change (t.put (code x).path (pair (num 1) (code y))).size ≤ _
    simp only [Val.size, Nat.size_one] at h1
    omega
instance : Listed X.E (unif X.F.proof.Out) 0 0 (sized X.v) X.p.draw := ⟨rfl, fun y _ => ⟨rfl, X.fits.values.2 y⟩, le_rfl⟩

theorem cell_made : Made 100 fun c => ∀ (X : Ctx) (Q : Type) (R : Q → Type) (J : Port Q R) a b x T w t, sized b x w → logAt X a T t →
    Ex X.E 0 J (pair w t) (cell x T) (both (sized X.v) (logAt X (a + 4 * b + X.v + 3))) c (X.p.draw + 4 * b + 60) :=
  ⟨_, fun X Q R J a b x T w t hx hT =>
    have e₁ : Ev X.E (pair w t) x (sized b) .fst 1 := ⟨w, 1, rfl, hx, le_rfl⟩
    have e₂ : Ev X.E (pair w t) T (logAt X a) .snd 1 := ev_snd hT
    ex_le (ex_elim (ev_read e₂ e₁) (ex_map Ex.sample fun z => ev_both (ev_snd z.ok) (ev_write e₂.inRound e₁.inRound (ev_snd z.ok)))
      fun z => Ex.pure (h := ev_both (ev_snd z.ok) (e₂.inRound.as fun _ h => logAt_le h (by omega))))
      (by simp only [Nat.size_zero]; omega), Sized.out.trans (by decide +kernel)⟩

/-! ## The first step -/
theorem ex_keygen {Q : Type} {R : Q → Type} {J : Port Q R} : Ex X.E 0 J v (inside X.Γ.keygen) (both (sized (2 ^ 16)) (sized (2 ^ 16)))
    (.comp (.box 1) (.num 0)) (X.p.keygen + 3) :=
  Ex.mono (ex_closed (x := ()) (a := 1) (φ := X.p.keygen) inferInstance (boxed_code (fun _ : Unit => X.Γ.keygen) ()) (fun _ => le_rfl) X.fits.keys)
    Sub.out (by omega)
theorem ev_place {U : ℕ} (u : Fin U) {E : Library} {v : Val} : Ev E v u (sized (wd U)) (.num u) (wd U) :=
  ⟨_, _, rfl, size_fin u le_rfl, (size_fin u le_rfl).2⟩
theorem up_all (U : ℕ) {E : Library} {v : Val} : Up E v U U (.num U) (wd U) := ⟨⟨_, _, rfl, ⟨rfl, le_rfl⟩, (wd_eq U).ge⟩⟩
theorem ev_blank : Ev X.E v (fun _ => none : Log X.F) (logAt X 1) (.num 0) 1 :=
  ⟨_, _, rfl, ⟨fun _ => get_zero _, le_rfl⟩, le_rfl⟩
theorem ev_unsigned : Ev X.E v (fun _ : Bytes => False) (table (sized 2)) (.num 0) 1 :=
  ⟨_, _, rfl, fun _ => by rw [get_zero]; exact ⟨by simp [code], by decide⟩, le_rfl⟩
theorem sized_place {U : ℕ} (u : Fin U) : Sized (.num u) (U.size + 1) := ⟨Nat.succ_le_succ (Nat.size_le_size u.isLt.le)⟩
theorem first_made (U : ℕ) (u : Fin U) : Made (600 + 8 * U.size) fun c => ∀ (X : Ctx) (k : Held (sized (2 ^ 16) : Rep X.Γ.PK)),
    Ex X.E 0 X.J k.w (first X.F u k.a) (both (sized ((U + 1) * 2 ^ 17)) (held X U 1)) c
      ((U + 1) * (X.p.keygen + 2 ^ 10 + 2 ^ 5 * U.size)) :=
  ⟨_, fun X k => ex_le (ex_map (r := keysAt X U) (Ex.each (s := fun _ => _) (hk := up_all U) (h := fun _ => ex_keygen) (e := ⟨rfl⟩)) fun z =>
      (ev_put (ev_snd z.ok) (ev_place u) (ev_both (ev_id k.ok).inRound (ev_right (ev_get (ev_snd z.ok) (ev_place u))))).comp fun w hw =>
        ev_both (ev_wide ((evTable (s := fun _ => sized (2 ^ 16)) (hn := up_all U)
          (h := fun i => ev_left (ev_get (ev_id hw).inRound (ev_snd i.ok))) (e₀ := ⟨rfl⟩)).written
          (hn := up_all U) (s := encodesMany)) (by omega)) (ev_both (ev_id hw) (ev_both ev_unsigned (ev_both (ev_false id) ev_blank))))
    (by simp only [wd_eq]; ring_nf; omega),
    have := sized_place u; Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one]; omega)⟩
end Aggregate.Forgers
