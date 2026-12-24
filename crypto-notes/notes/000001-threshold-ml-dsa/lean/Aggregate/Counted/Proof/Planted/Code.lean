import Aggregate.Counted.Proof.Last
import Aggregate.Counted.Proof.Planted.Layer
import Cost.Proof.SoundBase
/-! # Tables, the first step and the answers to moves, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
namespace Aggregate.Planted
open Classical Common Cost Cost.Val Form Function
open Cost.Data (code)
open Forgers hiding cell first host last Move Reply State Log Low Ctx logAt held keysAt library check Prices Caps Player cell_made
  first_made sign_made corrupt_made hash_made hostCode hostCode_size host_sim credited ev_state ev_read ev_write ex_sign ex_keygen
  ev_blank ev_unsigned ex_request logOf asks

/-! ## Tables that grow -/
section
variable {α β : Type} [Data α] [Data β] {E : Library} {v : Val} {c c' c'' : Code} {κ a b m m' m'' : ℕ}
/-- A table of at most a bits, with cells of at most κ bits. -/
def grown (κ a : ℕ) : Rep (α → Option β) := fun T t => table (maybe (sized κ)) T t ∧ t.size ≤ a
theorem grown_le {T : α → Option β} {t} (h : grown κ a T t) (e : a ≤ b) : grown κ b T t := ⟨h.1, h.2.trans e⟩
theorem grown_cell [Nonempty β] [Inj β] {T : α → Option β} {t} (h : grown κ a T t) (x : α) :
    (if t.get (code x).path ≠ num 0 ∧ Codes β (t.get (code x).path).snd then some (decode (t.get (code x).path).snd) else none) = T x := by
  have := h.1 x
  cases e : T x with
  | none => rw [e] at this; exact if_neg fun z => z.1 this
  | some y =>
    rw [e] at this
    refine (if_pos ⟨fun z => by have h1 := this.1; rw [z] at h1; simp [Val.fst] at h1, y, this.2.1.symm⟩).trans ?_
    rw [this.2.1, decode_code]
theorem ev_read {T : α → Option β} {x} (h : Ev E v T (grown κ a) c m) (h' : Ev E v x (sized b) c' m') :
    Ev E v (T x) (maybe (sized κ)) (ap .get c c') (m + m' + 1 + 2 * b + 1) := ev_get (h.as fun _ u => u.1) h'
theorem ev_write [Inj α] [DecidableEq α] {T : α → Option β} {x y} (h : Ev E v T (grown κ a) c m) (h' : Ev E v x (sized b) c' m')
    (h'' : Ev E v y (sized κ) c'' m'') : Ev E v (update T x (some y)) (grown κ (a + 4 * b + κ + 3))
      (ap .put c (.pair c' (.pair (.num 1) c''))) (m + (m' + (m'' + 3) + 1) + 1 + 2 * b + 1) := by
  have k : Ev E v (some y) (fun _ w => w = pair (num 1) (code y) ∧ (code y).size ≤ κ) (.pair (.num 1) c'') (m'' + 3) :=
    (h''.tag 1 fun _ u => ⟨by rw [u.1], u.1 ▸ u.2⟩).le (by simp; omega)
  refine h.op .put (h'.two k) ?_
  rintro t _ ht ⟨_, _, rfl, ⟨rfl, hx⟩, rfl, hy⟩
  refine ⟨⟨fun z => ?_, ?_⟩, Nat.mul_le_mul_left 2 hx⟩
  · change maybe _ _ ((t.put (code x).path _).get _)
    rw [get_put]
    by_cases e : z = x
    · subst e; rw [if_pos rfl, update_self]; exact ⟨rfl, rfl, hy⟩
    · rw [if_neg fun h => e (Inj.out h), update_of_ne e]; exact ht.1 z
  · have h1 := Cost.size_put (pair (num 1) (code y)) (code x).path t
    have h2 := (code x).length_path
    have h3 := ht.2
    have h4 : (code x).size ≤ b := hx
    change (t.put (code x).path (pair (num 1) (code y))).size ≤ _
    simp only [Val.size, Nat.size_one] at h1
    omega
theorem ev_blank : Ev E v (fun _ => none : α → Option β) (grown κ 1) (.num 0) 1 := ⟨_, _, rfl, ⟨fun _ => get_zero _, le_rfl⟩, le_rfl⟩
theorem ev_unsigned : Ev E v (fun _ : Bytes => False) (table (sized 2)) (.num 0) 1 :=
  ⟨_, _, rfl, fun _ => by rw [get_zero]; exact ⟨by simp [code], by decide⟩, le_rfl⟩
end

/-- All that is chosen after the programs. -/
structure Ctx where
  X : Setting
  ρ : Role X
  (κ c s v ω : ℕ)
  fits : X.Fits κ c s v
  role : ρ.Fits κ ω
  p : Prices
  Q : Type
  R : Q → Type
  [d₁ : Data Q] [d₂ : ∀ x, Data (R x)]
  E : Library := library ρ p
  agrees : (∀ j < 13, E.law j = (library ρ p).law j ∧ E.box j = (library ρ p).box j ∧ E.fee j = (library ρ p).fee j) ∧
    E.toll = (library ρ p).toll := by exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, rfl⟩
attribute [instance] Ctx.d₁ Ctx.d₂
variable (C : Ctx)
instance : Inj C.X.Γ.PK := ⟨C.fits.codes.1⟩
instance : Inj C.X.Γ.SK := ⟨C.fits.codes.2.1⟩
instance : Inj C.X.Γ.Sig := ⟨C.fits.codes.2.2.1⟩
instance : Inj C.X.Y := ⟨C.fits.codes.2.2.2.1⟩
instance : Inj C.X.F.List' := ⟨C.fits.codes.2.2.2.2⟩
instance : Inj C.X.F.proof.Out := ⟨C.fits.short.1.1⟩
instance : Inj C.X.Place := ⟨C.fits.short.2.1.1⟩
instance : Inj C.X.D.Entry := ⟨C.fits.short.2.2.1.1⟩
instance : Inj C.X.F.Salt := ⟨C.fits.short.2.2.2.1.1⟩
instance : Inj C.X.F.proof.In := ⟨C.fits.short.2.2.2.2⟩
instance : Inj C.ρ.Seed := ⟨C.role.short.1.1⟩
instance : Inj C.ρ.Coins := ⟨C.role.short.2.1.1⟩
instance : Inj C.ρ.Got := ⟨C.role.short.2.2.1⟩
instance : Inj C.ρ.Out := ⟨C.role.codes⟩
theorem Ctx.law (j : ℕ) (v : Val) (h : j < 13 := by decide) : C.E.law j v = (library C.ρ C.p).law j v := congrFun (C.agrees.1 j h).1 v
theorem Ctx.box (j : ℕ) (v : Val) (h : j < 13 := by decide) : C.E.box j v = (library C.ρ C.p).box j v := congrFun (C.agrees.1 j h).2.1 v
theorem Ctx.fee (j : ℕ) (v : Val) (h : j < 13 := by decide) : C.E.fee j v = (library C.ρ C.p).fee j v := congrFun (C.agrees.1 j h).2.2 v
theorem Ctx.toll (u) : C.E.toll u = (library C.ρ C.p).toll u := congrFun C.agrees.2 u
def Ctx.J : Port (C.Q ⊕ C.X.Place) (Two C.R fun _ => C.ρ.Coins) :=
  Port.base C.E C.R (fun _ : C.X.Place => unif C.ρ.Coins) C.κ fun β => (8, code β)
abbrev keysAt (U : ℕ) : Rep (Fin U → C.X.Γ.PK × C.X.Γ.SK) := table (both (sized C.κ) (sized C.κ))
/-- The record of registrations, as a table of salts and as its own code of at most a bits. -/
def listsAt (a : ℕ) : Rep (List (C.X.F.List' × C.X.F.Salt)) := fun l w =>
  table (maybe (sized C.v)) (fun x => l.lookup x) w.fst ∧ sized a l w.snd
abbrev parts (U a a' : ℕ) : Rep (State C.ρ U) := both (both (keysAt C U) (both (sized C.κ) (both (sized C.κ) (sized C.κ))))
  (both (both (table (sized 2)) (both (sized 2) (grown C.v a))) (listsAt C a'))
def held (U a a' : ℕ) : Rep (State C.ρ U) := parts C U a a'
/-- Code for what a role does below, with g steps for the value of an entry, and prices for the calls below. -/
structure Coded {U : ℕ} {I : Type} (W : Below C.ρ U I C.R) (cr cs cg : Code) (g : ℕ × ℕ × ℕ) : Prop where
  request : ∀ sk m a b w w', sized a sk w → sized b m w' → Ex C.E 0 C.J (pair w w') (W.request sk m) (sized C.κ) cr
    (C.p.sign + g.2.1 + C.p.bit * (a + b + 1) + b + 20)
  salt : ∀ l b w, sized b l w → Ex C.E 0 C.J w (W.salt l) (sized C.v) cs (C.p.draw + g.2.2 + b + 20)
  got : ∀ β w, sized C.κ β w → Ex C.E 0 C.J w (W.got β) (sized C.κ) cg g.1
variable {C} {v : Val} {c c' : Code} {a a' b m m' U : ℕ}
theorem ev_state {s : State C.ρ U} {w t : Val} (h : held C U a a' s t) : Ev C.E (pair w t) s (parts C U a a') .snd 1 := ev_snd h
instance : Listed C.E (unif C.X.F.proof.Out) 0 0 (sized C.v) C.p.draw :=
  ⟨C.law 0 _, fun y _ => ⟨rfl, C.fits.values.1 y⟩, (C.fee 0 _).le⟩
theorem ex_salt {Q : Type} {R : Q → Type} {J : Port Q R} (h : ∀ y : C.X.F.Salt, (code y).size ≤ b) :
    Ex C.E 0 J v (sample (unif C.X.F.Salt)) (sized b) (.comp (.draw 6) (.num 0)) (C.p.draw + 3) :=
  ex_le (Ex.sample (j := 6) (u := 0) (f := C.p.draw) (h := ⟨C.law 6 _, fun y _ => ⟨rfl, h y⟩, (C.fee 6 _).le⟩)) (by simp)
theorem ex_seed {Q : Type} {R : Q → Type} {J : Port Q R} :
    Ex C.E 0 J v (sample (unif C.ρ.Seed)) (sized C.κ) (.comp (.draw 7) (.num 0)) (C.p.entry + 3) :=
  ex_le (Ex.sample (j := 7) (u := 0) (f := C.p.entry) (h := ⟨C.law 7 _, fun y _ => ⟨rfl, C.role.short.1.2 y⟩, (C.fee 7 _).le⟩)) (by simp)
theorem ex_keygen {Q : Type} {R : Q → Type} {J : Port Q R} : Ex C.E 0 J v (inside C.X.Γ.keygen) (both (sized C.κ) (sized C.κ))
    (.comp (.box 1) (.num 0)) (C.p.keygen + 3) :=
  Ex.mono (ex_closed (x := ()) (a := 1) (φ := C.p.keygen) inferInstance
    ((C.box 1 _).trans (boxed_code (fun _ : Unit => C.X.Γ.keygen) ())) (fun _ => (C.fee 1 _).le)
    C.fits.keys) Sub.out (by omega)
theorem ex_sign {Q : Type} {R : Q → Type} {J : Port Q R} {sk : C.X.Γ.SK} {x : Bytes} (h : Ev C.E v (sk, x) (sized b) c m) :
    Ex C.E 0 J v (inside (C.X.Γ.sign sk x)) (sized C.κ) (.comp (.box 2) c) (m + (C.p.sign + C.p.bit * b) + 2) :=
  ex_closed h ((C.box 2 _).trans (boxed_code (fun x : C.X.Γ.SK × Bytes => C.X.Γ.sign x.1 x.2) (sk, x)))
    (fun e => (C.fee 2 _).trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _)) (C.fits.signed sk x)
theorem ex_coins {β : C.X.Place} (h : Ev C.E v β (sized C.κ) c m) : Ex C.E 0 C.J v
    (call (R := Two C.R fun _ => C.ρ.Coins) (.inr β)) (sized (α := C.ρ.Coins) C.κ) (.comp (.keep 8) c) (m + 2 * C.κ + C.p.entry + 1) :=
  Ex.keepAt (J := C.J) h (KeepsAt.base fun w u => ⟨by rw [u.1], u.2, by rw [C.fee 8, C.toll]; exact le_rfl⟩) (Replies.own fun y _ => C.role.short.2.1.2 y)
theorem ev_make {z} (h : Ev C.E v z (sized b) c m) : Ev C.E v (C.ρ.make z) (sized C.κ) (.comp (.box 9) c) (m + (C.p.entry + 1) + 1) :=
  ev_box h fun w ⟨e, _⟩ => by
    subst e
    refine ⟨code (C.ρ.make z), ?_, ⟨rfl, C.fits.short.2.2.1.2 _⟩, (C.fee 9 _).le⟩
    exact (C.box 9 _).trans (boxed_code (fun a => (pure (C.ρ.make a) : Closed _)) z)
theorem ev_addr {k} (h : Ev C.E v k (sized b) c m) : Ev C.E v (C.X.addr k) (sized C.κ) (.comp (.box 11) c) (m + (C.p.bit * b + 1) + 1) :=
  ev_box h fun w ⟨e, g⟩ => by
    subst e
    refine ⟨code (C.X.addr k), ?_, ⟨rfl, C.fits.short.2.1.2 _⟩, (C.fee 11 _).trans_le (Nat.mul_le_mul_left _ g)⟩
    exact (C.box 11 _).trans (boxed_code (fun a => (pure (C.X.addr a) : Closed _)) k)
theorem ev_hashed {l} (h : Ev C.E v l (sized b) c m) : Ev C.E v (C.X.F.hashed l) (sized 2) (.comp (.box 12) c) (m + (C.p.index * b + 1) + 1) :=
  ev_box h fun w ⟨e, g⟩ => by
    subst e
    refine ⟨code (C.X.F.hashed l), ?_, ⟨rfl, Small.out _⟩, (C.fee 12 _).trans_le (Nat.mul_le_mul_left _ g)⟩
    exact (C.box 12 _).trans (boxed_code (fun a => (pure (C.X.F.hashed a) : Closed _)) l)
/-- A program on a value that code computes first. -/
theorem ex_on {Q α β : Type} {R : Q → Type} {J : Port Q R} {E : Library} {x : α} {p : Prog Q R β} {r : Rep α} {r' : Rep β}
    (h : Ev E v x r c m) (h' : ∀ w, r x w → Ex E 0 J w p r' c' m') : Ex E 0 J v p r' (.comp c' c) (m' + m + 1) :=
  let ⟨w, _, h1, h2, h3⟩ := h.out; ex_le ((h' w h2).after h1) (by omega)
theorem ex_bind {Q α β : Type} {R : Q → Type} {J : Port Q R} {E : Library} {p : Prog Q R α} {k : α → Prog Q R β} {r : Rep α} {r' : Rep β}
    (h : Ex E 0 J v p r c m) (h' : ∀ z : Held r, Ex E 0 J (pair v z.w) (k z.a) r' c' m') :
    Ex E 0 J v (p >>= k) r' (.comp c' (.pair .id c)) (m + m' + 3) := Ex.bind (f := fun _ => r') (e := ⟨rfl⟩)

theorem cell_made : Made 100 fun c => ∀ (C : Ctx) (Q : Type) (R : Q → Type) (J : Port Q R) a b x T w t, sized b x w → grown C.v a T t →
    Ex C.E 0 J (pair w t) (cell (X := C.X) x T) (both (sized C.v) (grown C.v (a + 4 * b + C.v + 3))) c (C.p.draw + 4 * b + 60) :=
  ⟨_, fun C Q R J a b x T w t hx hT =>
    have e₁ : Ev C.E (pair w t) x (sized b) .fst 1 := ⟨w, 1, rfl, hx, le_rfl⟩
    have e₂ : Ev C.E (pair w t) T (grown C.v a) .snd 1 := ev_snd hT
    ex_le (ex_elim (ev_read e₂ e₁) (ex_map Ex.sample fun z => ev_both (ev_snd z.ok) (ev_write e₂.inRound e₁.inRound (ev_snd z.ok)))
      fun z => Ex.pure (h := ev_both (ev_snd z.ok) (e₂.inRound.as fun _ h => grown_le h (by omega))))
      (by simp only [Nat.size_zero]; omega), Sized.out.trans (by decide +kernel)⟩
theorem read_made (cg : Code) : Made (70 + cg.size) fun c => ∀ (C : Ctx) U I (W : Below C.ρ U I C.R) cr cs g, Coded C W cr cs cg g →
    ∀ k a β w, both (sized C.κ) (both (sized C.κ) (sized C.κ)) (k, a, β) w →
    Ex C.E 0 C.J w (read W k a β) (sized C.κ) c (g.1 + 2 * C.p.entry + 4 * C.κ + 70) :=
  ⟨_, fun C U I W cr cs g H k a β w hw =>
    have e := ev_id (E := C.E) hw
    ex_le (ex_bind (ex_on (ev_right (ev_right e)) (H.got β)) fun z => ex_map (ex_coins (ev_right (ev_right e)).inRound) fun y =>
      ev_make (ev_coded (ev_left e).inRound.inRound (ev_coded (ev_eq (ev_right (ev_right e)) (ev_left (ev_right e))).inRound.inRound
        (ev_coded (ev_snd z.ok).inRound (ev_snd y.ok))))) (by omega),
    have : Sized cg cg.size := ⟨le_rfl⟩; Sized.out.trans (by simp only [show Nat.size 8 = 4 from rfl, show Nat.size 9 = 4 from rfl]; omega)⟩
theorem first_made (U : ℕ) (u : Fin U) (co : Code) : Made (600 + 8 * U.size + co.size) fun c => ∀ (C : Ctx) I (W : Below C.ρ U I C.R) i w n,
    Ex C.E 0 C.J w (W.opening i) (both (keysAt C U) (both (sized C.κ) (sized C.κ))) co n →
    Ex C.E 0 C.J w (first W u i) (both (sized ((U + 2) * (C.κ + 1))) (held C U 1 1)) c
      (n + C.p.bit * C.κ + (U + 1) * (2 ^ 9 + 2 ^ 5 * U.size)) :=
  ⟨_, fun C I W i w n h => ex_le (ex_map h fun z =>
      have e := ev_snd (E := C.E) (v := w) z.ok
      ev_both (ev_wide (ev_coded ((evTable (s := fun _ => sized C.κ) (hn := up_all U)
          (h := fun i => ev_left (ev_get (ev_left e).inRound (ev_snd i.ok))) (e₀ := ⟨rfl⟩)).written
          (hn := up_all U) (s := encodesMany)) (ev_left (ev_right e))) (by ring_nf; omega))
        (ev_both (ev_both (ev_left e) (ev_both (ev_left (ev_right e)) (ev_both (ev_right (ev_right e))
          (ev_addr (ev_left (ev_get (ev_left e) (ev_place u))))))) (ev_both (ev_both ev_unsigned (ev_both (ev_false id) ev_blank))
          (⟨_, 3, rfl, ⟨fun _ => get_zero _, rfl, le_rfl⟩, le_rfl⟩ : Ev C.E _ [] (listsAt C 1) (.pair (.num 0) (.num 0)) 3))))
    (by simp only [wd_eq]; ring_nf; omega),
    have := sized_place u; have : Sized co co.size := ⟨le_rfl⟩
    Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one, show Nat.size 11 = 4 from rfl]; omega)⟩
end Aggregate.Planted
