import Rime.Counted.Proof.Kem.Calls
open Cost Rime.Counted.KeyBox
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
variable {x : Caps} {Q α : Type} {E : Library} {δ : ℝ≥0∞} {θ : Ghost x} {φ : Fees} {a t v w : Val} {b j m m' n : ℕ}
  {c c' : Code} {s : Box' x.T}

theorem set_made : Made 600 fun c => ∀ E (l : List Key) (i : ℕ) (y : Key) u w w', many key 9 l u → sized 5 i w → key y w' →
    Ev E (pair (pair u w) w') (l.set i y) (many key 9) c 3000 := by
  apply Exists.intro; refine ⟨fun E l i y u w w' hl hi hy => ?_, ?_⟩
  · have : Has _ l u := ⟨hl⟩
    have : Has _ i w := ⟨hi⟩
    have : Has _ y w' := ⟨hy⟩
    have H : Ev E (pair (pair u w) w') (if i < l.length then l.take i ++ y :: l.drop (i + 1) else l) (many key _) _ _ := inferInstance
    rw [← List.set_eq_take_append_cons_drop] at H
    exact H.mono (fun _ g => g.le (by simpa using hl.1)) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
scoped instance evSet {l : List Key} {i : ℕ} {y : Key} {c'' m''} [h : Ev E v l (many key 9) c m] [h' : Ev E v i (sized 5) c' m'] [h'' : Ev E v y key c'' m''] :
    Ev E v (l.set i y) (many key 9) (.comp set_made.code (.pair (.pair c c') c'')) (m + m' + 1 + m'' + 1 + 3000 + 1) :=
  ((h.two h').two h'').comp fun _ ⟨_, w', e, ⟨u, w, e', p, p'⟩, p''⟩ => e ▸ e' ▸ set_made.spec E l i y u w w' p p' p''
theorem evCertified {β γ : Type} {y : α} {y' : γ} {z : β} {r r' r₁} (h : Ev E v y' r₁ c m) (e : ∀ w, r₁ y' w → r y w) (h' : Ev E v z r' c' m') :
    Ev E v (some (y, z)) (maybe (both r r')) (.pair (.num 1) (.pair c c')) (m + m' + 4) :=
  ((evPair h h' e fun _ => id).tag 1 fun _ g => ⟨rfl, g⟩).le (by simp only [Nat.size_one]; omega)
abbrev parcel : _root_.Cost.Rep (Parcel x.G × Dig) := coded fun y => y.1.2.length ≤ 15
theorem rest_made (x : Caps) : Made 3300 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j (s : Box' x.T) k (i i' : Party x.G) (V : Dig) (l : List Key)
    (y : B 1568 × Key) t u u' w, boxAt a j s t → cnt k u → many key 9 l u' → both (sized 12546) key y w →
    _root_.Cost.Ex E δ (lowPort θ φ) (pair (pair (pair (pair (pair (pair t u) (code i)) (code i')) (code V)) u') w) (sendRest (T := x.T) x.U x.dl s k i i' V l y).run
                  (maybe (both parcel (boxAt a j))) c (2 * φ.call + φ.big + 40 * φ.cell + 16800 * φ.bit + 1200000) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ a j s k i i' V l y t u u' w hs hk hl hy => ?_, ?_⟩
  · have F := rowed E
    have : Has _ s t := ⟨hs⟩
    have : Has _ k u := ⟨hk⟩
    have : Has _ l u' := ⟨hl⟩
    have : Has _ y w := ⟨hy⟩
    have : Has party i' (code i') := ⟨tight rfl⟩
    have : Has party i (code i) := ⟨tight rfl⟩
    have : Has _root_.Cost.dig V (code V) := ⟨tight rfl⟩
    rw [send_eq]
    apply exLe
    · apply exBind (ex_hashed L)
      intro p
      apply exBind (r := maybe (many key 9))
      · apply exIte inferInstance
        on_goal 2 => exact fun _ => exPure Ev.want
        intro _
        apply exElim (both party key) Ev.want (exPure evNone)
        exact fun _ => exMap inferInstance fun _ => Ev.want
      intro o
      apply exElim (many key 9) (ev_snd o.ok) (exPure evNone)
      intro l'
      apply exBind inferInstance
      intro pad
      apply exBind (r := many key 9) (exPure Ev.want)
      intro h
      apply exMap inferInstance
      intro d
      apply evCertified (Ev.wantCode (e := ((y.1, h.a), d.a))) fun _ g => ⟨g.1, h.ok.1.trans (by decide)⟩
      exact Ev.want
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem send_act {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (s : Box' T) (i i' : Party G) (V l) :
    (kemAct C' ld s (.send i i' V l)).run = (starAt s i).elim (pure none) fun k => (starAt s i').elim (pure none) fun k' =>
      if (s.kem k').isSome ∧ i < i' ∧ s.sent i i' = none ∧ i' ∉ s.taken ∧ l.length = (sent i i').length then
        call (Sum.inl (KemAsk.enc k' i i')) >>= fun o : Option (G.W.kem.CT × Key) => o.elim (pure none) fun y => kemSide (sendRest C' ld s k i i' V l y).run
      else pure none := by
  dsimp only [kemAct]
  cases starAt s i <;> cases starAt s i' <;> try rfl
  dsimp only [Option.elim]
  split_ifs
  · exact congrArg (Prog.ask _) (funext fun o => by cases o <;> rfl)
  · rfl
theorem length_made (x : Caps) : Made 400 fun c => ∀ E φ [Lends E x φ] (i i' : Party x.G) (l : List Key) t u w w' z, party i w → party i' w' → many key 9 l u →
    Ev E (pair (pair (pair (pair t w) w') z) u) (l.length = (sent i i').length) (sized 2) c 1000 := by
  apply Exists.intro; refine ⟨fun E φ L i i' l t u w w' z hi hi' hl => ?_, ?_⟩
  · have : Has _ l u := ⟨hl⟩
    have : Has _ i w := ⟨hi⟩
    have : Has _ i' w' := ⟨hi'⟩
    have A : Ev E (pair (pair (pair (pair t w) w') z) u) l.length (upto 9) _ _ := Ev.want
    have B : Ev E (pair (pair (pair (pair t w) w') z) u) (sent i i').length (sized 5) _ _ := Ev.want
    generalize l.length = p at A ⊢
    generalize (sent i i').length = q at B ⊢
    exact Ev.le inferInstance (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem send_made (x : Caps) : Made 4900 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j (s : Box' x.T) (i i' : Party x.G) (V : Dig) (l : List Key) t,
    l.length ≤ 9 → boxAt a j s t → _root_.Cost.Ex E δ (actPort θ φ) (pair (pair (pair (pair t (code i)) (code i')) (code V)) (code l))
      (kemAct (T := x.T) x.U x.dl s (.send i i' V l)).run (maybe (both parcel (boxAt a j))) c
      (askFee φ + 2 * φ.call + φ.big + 40 * φ.cell + 16800 * φ.bit + 1510000) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ a j s i i' V l t hl hs => ?_, ?_⟩
  · have F := rowed E
    have : Has _ s t := ⟨hs⟩
    have l9 : many key 9 l (code l) := many_tight hl
    have : Has _ l (code l) := ⟨l9⟩
    have : Has party i' (code i') := ⟨tight rfl⟩
    have : Has party i (code i) := ⟨tight rfl⟩
    have : Has _root_.Cost.dig V (code V) := ⟨tight rfl⟩
    rw [send_act]
    apply exLe
    · apply exElim cnt Ev.want (exPure evNone)
      intro k
      apply exElim cnt Ev.want (exPure evNone)
      intro k'
      have A := ((length_made x).spec E φ i i' l t _ _ _ (code V) (tight rfl) (tight rfl) l9).inRound (s := k.w) |>.inRound (s := k'.w)
      apply exIte (Ev.test (p := ((s.kem k'.a).isSome ∧ i < i' ∧ s.sent i i' = none ∧ i' ∉ s.taken) ∧ l.length = (sent i i').length)
        (Ev.andThen inferInstance fun _ => A) (by simp only [and_assoc]))
      on_goal 2 => exact fun _ => exPure evNone
      intro _
      apply exBind inferInstance
      intro o
      apply exElim (both (sized 12546) key) (ev_snd o.ok) (exPure evNone)
      intro y
      apply ex_side
      exact Ex.from (((((((Ev.want (e := s) (r := boxAt a j)).two (Ev.want (e := k.a) (r := cnt))).two (Ev.want (e := i) (r := party))).two
        (Ev.want (e := i') (r := party))).two (Ev.want (e := V) (r := _root_.Cost.dig))).two (Ev.want (e := l) (r := many key 9))).two (ev_snd y.ok))
        fun _ ⟨_, w, e₁, ⟨_, u', e₂, ⟨_, _, e₃, ⟨_, _, e₄, ⟨_, _, e₅, ⟨t', u, e₆, g₁, g₂⟩, g₃⟩, g₄⟩, g₅⟩, g₆⟩, g₇⟩ => by
          rw [e₁, e₂, e₃, e₄, e₅, e₆, g₃.1, g₄.1, g₅.1]
          exact @Made.spec _ _ (rest_made x) E _ (lends_inner (lends_inner L 0) 0) θ δ a j s k.a i i' V l y.a t' u u' w g₁ g₂ g₆ g₇
    · conv_lhs => norm_num only [wd_eq, size_lit, inner, Nat.size_one, ↓reduceIte]
      simp -implicitDefEqProofs only [← Nat.add_max_add_left, ← Nat.add_max_add_right, Nat.max_le]
      omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Kem
