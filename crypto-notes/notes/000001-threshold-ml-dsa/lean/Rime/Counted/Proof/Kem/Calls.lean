import Rime.Counted.Proof.Kem.Act
open Cost Rime.Counted.KeyBox Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
namespace Rime.Counted.Kem
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Prog call Pair)
open Cost.Data (code)
open Rime.Counted.Library.Programs (asking size_le_of_lt)
open Rime.Counted.Library.Programs.Safe
open Rime.Counted.KeyBox (boxAt key dig)
open scoped ENNReal
variable {x : Caps} {Q α : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ℝ≥0∞} {θ : Ghost x} {φ : Fees} {a t v w : Val} {b j m m' n : ℕ}
  {c c' : Code} {s : Box' x.T}

theorem exElim {β : Type} {o : Option α} {p : Prog Q R β} {k : α → Prog Q R β} (r : _root_.Cost.Rep α) {r' : _root_.Cost.Rep β} {c'' n'} (h : Ev E v o (maybe r) c m)
    (h' : _root_.Cost.Ex E δ J v p r' c' n) (h'' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (k z.a) r' c'' n') :
    _root_.Cost.Ex E δ J v (o.elim p k) r' (orElse c c'' c') (m + max n n' + 11) := Ex.elim (f := fun _ => r') (h := h) (h' := h') (h'' := h'')
theorem exInto {p : Prog Q R α} {r r' : _root_.Cost.Rep α} (e : ∀ y w, r y w → r' y w) (h : _root_.Cost.Ex E δ J v p r c n) : _root_.Cost.Ex E δ J v p r' c n := h.mono e le_rfl

theorem ex_hash {z : Point x.G} {r : _root_.Cost.Rep z.Ans} {f : ℕ} (h : Ev E v z (sized b) c m) (hr : ∀ y, r y (code y)) (few : Few (x := x) 10 (.h z) := by trivial)
    (hb : back θ (.h z) = .h z ∧ ∀ p, z ≠ .description p := by exact ⟨rfl, nofun⟩) (hf : (if Heavy (x := x) (.h z) then φ.big else φ.call) = f := by rfl)
    (l : b + 2 ≤ 2 ^ 23 := by norm_num) :
    _root_.Cost.Ex E δ (lowPort θ φ) v (base (.h z)) r (.comp .ask (.pair (.num 0) (.pair (.num 0) c))) (m + b + 9 + f + (b + 2) * φ.bit) := by
  have e : (code (Ora.h z : Ora x.T)).size = (code z).size + 2 := by change 1 + (code z).size + 1 = _; omega
  obtain ⟨_, -, -, ⟨rfl, g⟩, -⟩ := h.out
  refine (asked (J := lowPort θ φ) (x := .inl (.h z)) (s := b + 4) (f := f + (b + 2) * φ.bit) ((h.tag 0 (y := ()) (r' := fun _ w => w = code (Ora.h z : Ora x.T))
    fun _ u => by rw [u.1]; rfl).tag 0 (y := ()) (r' := fun _ w => w = pair (num 0) (code (Ora.h z : Ora x.T))) fun _ u => by rw [u])
    fun _ u => ⟨⟨_, congrArg Sum.inl u, ⟨by rw [hb.1], by omega⟩, fun p q => absurd (Ora.h.inj q) (hb.2 p), few⟩, by
      rw [u, Val.size, e]; change 1 + _ + 1 ≤ _; omega, ?_⟩).mono (fun y _ u => u ▸ hr y) (by simp only [Nat.size_zero]; omega)
  have := Nat.mul_le_mul_left φ.bit (show (code z).size + 2 ≤ b + 2 by omega)
  simp only [lowPort, oraFee, hb.1, hf, e, mul_comm (b + 2)]; omega
section
variable [Lends E x φ] {K : Key} {V d : Dig} {i i' : ℕ} {ct : B 1568} {l : List Key} {k : ℕ}
scoped instance exPair [h : Ev E v (Point.pair K V i i' ct : Point x.G) (sized b) c m] [u : Library.Programs.Le b 14000] : _root_.Cost.Ex E δ (lowPort θ φ) v (base (.h (.pair K V i i' ct))) _root_.Cost.dig
    (.comp .ask (.pair (.num 0) (.pair (.num 0) c))) (m + b + 9 + φ.call + (b + 2) * φ.bit) :=
  ex_hash h (fun _ => tight rfl) (l := by have := u.out; omega)
scoped instance exPad [h : Ev E v (Point.pad d : Point x.G) (sized b) c m] [u : Library.Programs.Le b 14000] : _root_.Cost.Ex E δ (lowPort θ φ) v (base (.h (.pad d)))
    (sized (α := Fin x.G.width → Key) 3886) (.comp .ask (.pair (.num 0) (.pair (.num 0) c))) (m + b + 9 + φ.big + (b + 2) * φ.bit) :=
  have := rowed E
  ex_hash h (fun y => ⟨rfl, (Met.fun_size (b := 258) y fun _ => Small.out _).trans (by have := KeyBox.width_le (x := x); omega)⟩) (l := by have := u.out; omega)
scoped instance exTag {r c' m'} [g : Ev E v l (many r k) c' m'] [e : Library.Programs.Le k 10] [h : Ev E v (Point.tag d l : Point x.G) (sized b) c m] [u : Library.Programs.Le b 14000] :
    _root_.Cost.Ex E δ (lowPort θ φ) v (base (.h (.tag d l))) _root_.Cost.dig (.comp .ask (.pair (.num 0) (.pair (.num 0) c))) (m + b + 9 + φ.call + (b + 2) * φ.bit) :=
  ex_hash h (fun _ => tight rfl) (g.long.trans e.out) (l := by have := u.out; omega)
scoped instance exSeed {C : PieceSet x.G} [h : Ev E v k cnt c m] [h' : Ev E v C (sized b) c' m'] : _root_.Cost.Ex E δ (lowPort θ φ) v (Keygen.cell (.deal k (.seed C))) key
    (.comp .ask (.pair (.num 1) (.pair (.num 2) (.pair c (.pair (.num 2) c'))))) (m + m' + 40 * φ.cell + 350) := by
  have := rowed E
  obtain ⟨_, -, -, ⟨rfl, g⟩, -⟩ := h.out
  have s : (pair (num 2) (pair (code k) (pair (num 2) (code C)))).size ≤ 320 := (size_tagged 2 _).trans (by
    have := size_tagged 2 (code C); have : (code C).size ≤ 6 := Small.out C; simp only [Val.size] at *; omega)
  refine (asked (J := lowPort θ φ) (x := .inr (.deal k (.seed C))) (s := 323) (f := 40 * φ.cell) (((h.two (h'.tag 2 (y := ()) (r' := fun _ w => w = pair (num 2) (code C)) fun _ u => by rw [u.1])).tag 2
    (y := ()) (r' := fun _ w => w = pair (num 2) (pair (code k) (pair (num 2) (code C)))) fun _ ⟨_, _, e, p, p'⟩ => by rw [e, p.1, p']).tag 1
    (y := ()) (r' := fun _ w => w = pair (num 1) (code (Cell.deal (G := x.G) k (.seed C)))) fun _ u => by rw [u]; rfl)
    fun _ u => ⟨⟨congrArg Sum.inl u, s.trans (by norm_num), trivial⟩, u ▸ size_tag le_rfl s, le_rfl⟩).mono (fun _ _ => tight) ?_
  norm_num [size_lit]; omega
end

section
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (s : Box' T)
theorem pair_three (i i' : Party G) (V : Dig) (k : ℕ) : (Keygen.pairOf 3 s i i' V k).run =
    (s.sent i i').elim (pure none) fun y => some <$> base (.h (.pair y.2.1 V k (number i') y.1)) := by
  unfold Keygen.pairOf; cases s.sent i i' <;> rfl
theorem take_eq (i' i : Party G) (V ct) : (kemAct C' ld s (.take i' i V ct)).run = (starAt s i').elim (pure none) fun k =>
    if (s.kem k).isSome ∧ ¬ Honest i then (fun o => o.map (·, { s with taken := i' :: s.taken })) <$>
      ((parties G).find? fun y => Honest y ∧ (s.sent y i').map (·.1) = some ct).elim
        (call (Sum.inl (KemAsk.dec k ct)) >>= fun o : Option Key => o.elim (pure none) fun K =>
          kemSide (some <$> base (.h (.pair K V (number i) (number i') ct))))
        fun y => kemSide ((s.sent y i').elim (pure none) fun y => some <$> base (.h (.pair y.2.1 V (number i) (number i') y.1)))
    else pure none := by
  dsimp only [kemAct]
  cases starAt s i' with
  | none => rfl
  | some k =>
    dsimp only [Option.elim]
    split_ifs
    · rw [OptionT.run_map]
      cases (parties G).find? fun y => Honest y ∧ (s.sent y i').map (·.1) = some ct with
      | none => exact congrArg _ (congrArg (Prog.ask _) (funext fun o => by cases o <;> rfl))
      | some y => exact congrArg _ (congrArg kemSide (pair_three s y i' V _))
    · rfl
theorem send_eq (m : ℕ) (i i' : Party G) (V rest y) : (sendRest C' ld s m i i' V rest y).run =
    base (.h (.pair y.2 V (number i) (number i') y.1)) >>= fun p =>
      (if i = ld ∧ C' ∈ sent ld i' then (s.made m).elim (pure none) fun _ => (fun K => some (rest.set (slot C' ld i') K)) <$> Keygen.cell (.deal m (.seed C'))
        else pure (some rest)) >>= fun o => o.elim (pure none) fun l => base (.h (.pad p)) >>= fun pad => pure (hide l pad) >>= fun l' =>
          (fun d => some (((y.1, l'), d), { s with sent := update s.sent i (update (s.sent i) i' (some (y.1, y.2, V))) })) <$> base (.h (.tag p l')) := by
  simp only [sendRest, OptionT.run_bind, pair_three, update_self, Option.elim]
  refine congrArg (Prog.ask _) (funext fun p => ?_)
  split_ifs
  · unfold dealOf; cases s.made m <;> rfl
  · rfl
end
theorem found_made (x : Caps) : Made 400 fun c => ∀ E φ [Lends E x φ] a j (s : Box' x.T) (i' : Party x.G) (ct : B 1568) t, boxAt a j s t →
    Ev E (pair (pair t (code i')) (code ct)) ((parties x.G).find? fun y => Honest y ∧ (s.sent y i').map (·.1) = some ct) (maybe party) c 130000 := by
  apply Exists.intro; refine ⟨fun E φ L a j s i' ct t hs => ?_, ?_⟩
  · have F := rowed E
    have : Has _ s t := ⟨hs⟩
    have : Has party i' (code i') := ⟨tight rfl⟩
    have : Has (sized 12546) ct (code ct) := ⟨tight rfl⟩
    exact Ev.le Ev.want (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem hashed_made (x : Caps) : Made 200 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ (i i' : Party x.G) (V : Dig) (K : Key) (ct : B 1568),
    _root_.Cost.Ex E δ (lowPort θ φ) (pair (pair (pair (code i) (code i')) (code V)) (pair (code K) (code ct)))
                  (base (.h (.pair K V (number i) (number i') ct))) _root_.Cost.dig c (φ.call + 13340 * φ.bit + 13500) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ i i' V K ct => ?_, ?_⟩
  · have F := rowed E
    have : Has party i' (code i') := ⟨tight rfl⟩
    have : Has party i (code i) := ⟨tight rfl⟩
    have : Has _root_.Cost.dig V (code V) := ⟨tight rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Key × B 1568, z = (K, ct) := ⟨_, rfl⟩
    have : Has (both key (sized 12546)) z (pair (code K) (code ct)) := ⟨hz ▸ ⟨tight rfl, tight rfl⟩⟩
    have H : _root_.Cost.Ex E δ (lowPort θ φ) (pair (pair (pair (code i) (code i')) (code V)) (pair (code K) (code ct)))
      (base (.h (.pair z.1 V (number i) (number i') z.2))) _root_.Cost.dig _ _ := inferInstance
    subst hz
    exact exLe H (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ex_hashed (L : Lends E x φ) {i i' : Party x.G} {V : Dig} {K : Key} {ct : B 1568} [h : WantCode E v (((i, i'), V), K, ct) b c m] :
    _root_.Cost.Ex E δ (lowPort θ φ) v (base (.h (.pair K V (number i) (number i') ct))) _root_.Cost.dig (.comp (hashed_made x).code c) (m + (φ.call + 13340 * φ.bit + 13500) + 1) :=
  Ex.from h.out fun _ u => u.1 ▸ (hashed_made x).spec E φ θ δ i i' V K ct
theorem take_made (x : Caps) : Made 1500 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j (s : Box' x.T) (i' i : Party x.G) (V : Dig) (ct : B 1568) t, boxAt a j s t →
    _root_.Cost.Ex E δ (actPort θ φ) (pair (pair (pair (pair t (code i')) (code i)) (code V)) (code ct)) (kemAct (T := x.T) x.U x.dl s (.take i' i V ct)).run
                  (maybe (both _root_.Cost.dig (boxAt a j))) c (askFee φ + φ.call + 13340 * φ.bit + 260000) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ a j s i' i V ct t hs => ?_, ?_⟩
  · have F := rowed E
    have : Has _ s t := ⟨hs⟩
    have : Has party i' (code i') := ⟨tight rfl⟩
    have : Has party i (code i) := ⟨tight rfl⟩
    have : Has _root_.Cost.dig V (code V) := ⟨tight rfl⟩
    have : Has (sized 12546) ct (code ct) := ⟨tight rfl⟩
    rw [take_eq]
    apply exLe
    · apply exElim (cnt) Ev.want (exPure evNone)
      intro k
      apply exIte inferInstance
      on_goal 2 => exact fun _ => exPure evNone
      intro _
      apply exMap (r := maybe _root_.Cost.dig)
      on_goal 2 => exact fun z => Ev.want
      apply exElim (party) (Ev.comp (e := ()) (r := fun _ w => w = pair (pair t (code i')) (code ct))
        (c := .pair (.comp .fst (.comp .fst (.comp .fst .fst))) (.comp .snd .fst)) ⟨_, _, rfl, rfl, le_rfl⟩
        fun _ e => by subst e; convert (found_made x).spec E φ a j s i' ct t hs)
      · apply exBind inferInstance
        intro o
        apply exElim (key) (ev_snd o.ok) (exPure evNone)
        exact fun K => ex_side (exMap (ex_hashed (lends_inner (lends_inner L 0) 0)) fun z => Ev.want)
      · intro y
        apply ex_side
        apply exElim (both (sized 12546) (both key _root_.Cost.dig)) Ev.want (exPure evNone)
        exact fun K => exMap (ex_hashed (lends_inner (lends_inner L 0) 0)) fun z => Ev.want
    · (conv_lhs => norm_num only [wd_eq, size_lit, inner, ↓reduceIte]); simp -implicitDefEqProofs only [← Nat.add_max_add_left, ← Nat.add_max_add_right, Nat.max_le]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Kem
