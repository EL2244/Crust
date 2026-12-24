import Rime.Counted.Proof.Kem.Ask
import Rime.Counted.Proof.KeyBox.Set
import Rime.Counted.Proof.Protocol.Opt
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
variable {x : Caps} {Q α : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ℝ≥0∞} {θ : Ghost x} {φ : Fees} {a t v w : Val} {b j m m' n : ℕ}
  {c c' : Code} {s : Box' x.T}

theorem exact_of_maybe [_root_.Cost.Data α] {P : α → Prop} : ∀ {o : Option α} {w}, maybe (coded P) o w → coded (fun o => ∀ y ∈ o, P y) o w
  | none, _, h => ⟨h, nofun⟩
  | some y, .pair _ _, h => ⟨congrArg₂ pair h.1 h.2.1, fun _ e => Option.some.inj e ▸ h.2.2⟩
theorem refuse_made : Made 100 fun d => ∀ (x : Caps) E (α : Type) (r : _root_.Cost.Rep α) a j (s : Box' x.T) w t (o : Option (α × Box' x.T)) u,
    boxAt a j s t → maybe (both r (boxAt a j)) o u → Ev E (pair (pair w t) u) (o.map (·.1), (o.map (·.2)).getD { s with lost := true })
      (both (maybe r) (boxAt a j)) d 70 := by
  apply Exists.intro; refine ⟨fun x E α r a j s w t o u hs ho => ?_, ?_⟩
  · have : Has _ s t := ⟨hs⟩
    apply Ev.le
    · apply Ev.caseOption (fun o : Option (α × Box' x.T) => (o.map (·.1), (o.map (·.2)).getD { s with lost := true })) (ev_snd ho)
      · change Ev E _ (none, { s with lost := true }) _ _ _
        exact Ev.want
      · intro z
        change Ev E _ (some z.a.1, z.a.2) _ _ _
        exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem over_made : Made 60 fun d => ∀ (x : Caps) E a j (s : Box' x.T) w t, boxAt a j s t → Ev E (pair w t) (s.lost ∨ s.won) (sized 2) d 50 := by
  apply Exists.intro; refine ⟨fun x E a j s w t hs => ?_, ?_⟩
  · have : Has _ s t := ⟨hs⟩
    exact Ev.le inferInstance (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev refuseCode (c : Code) : Code := .ite over_made.code (.pair (.num 0) .snd) (.comp refuse_made.code (.pair .id c))
theorem ex_refuse {r : _root_.Cost.Rep α} {p : Prog Q R (Option (α × Box' x.T))} (hs : boxAt a j s t) (h : _root_.Cost.Ex E δ J (pair w t) p (maybe (both r (boxAt a j))) c n) :
    _root_.Cost.Ex E δ J (pair w t) (if s.lost ∨ s.won then pure (none, s) else
                  (fun o => (o.map (·.1), (o.map (·.2)).getD { s with lost := true })) <$> p) (both (maybe r) (boxAt a j)) (refuseCode c) (n + 124) :=
  exLe (exIte (over_made.spec x E a j s w t hs) (fun _ => exPure (evPair (evNone (α := Unit) (r := never)) (ev_snd hs) (fun _ => id) fun _ => id))
    fun _ => exMap h fun z => refuse_made.spec x E α r a j s w t z.a z.w hs z.ok) (by omega)
theorem star_made (x : Caps) : Made 200 fun c => ∀ E φ [Lends E x φ] a j (s : Box' x.T) (i : Party x.G) t u, boxAt a j s t → party i u →
    Ev E (pair t u) (starAt s i) (maybe cnt) c 800 := by
  apply Exists.intro; refine ⟨fun E φ _ a j s i t u hs hi => ?_, ?_⟩
  · have : Has _ s t := ⟨hs⟩
    have : Has _ i u := ⟨hi⟩
    unfold starAt
    exact Ev.le Ev.want (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
scoped instance evStar [Lends E x φ] {i : Party x.G} [h : Ev E v s (boxAt a j) c m] [h' : Ev E v i (sized b) c' m'] :
    Ev E v (starAt s i) (maybe cnt) (.comp (star_made x).code (.pair c c')) (m + m' + 1 + 800 + 1) :=
  have := rowed E
  (h.two h').comp fun _ ⟨t, u, e, g, g'⟩ => e ▸ (star_made x).spec E φ a j s i t u g (tight g'.1)

abbrev actPort (θ : Ghost x) (φ : Fees) := asking (kemPort x φ) (lowPort θ (inner φ 0))
theorem cnt_lt {k : ℕ} (h : cnt k w) : k < 2 ^ 300 := Library.Programs.lt_of_size (h.1 ▸ h.2)
theorem maybe_exact [_root_.Cost.Data α] {o : Option α} [_root_.Cost.Small α b] (h : exact o w) : maybe (sized b) o w := by
  subst h; exact maybe_code fun _ _ => tight rfl
section
variable {k : ℕ} [h : Ev E v k cnt c m]
scoped instance exKey : _root_.Cost.Ex E δ (actPort θ φ) v (call (Sum.inl (KemAsk.key k))) (maybe (α := B 1568) (sized 12546))
    (.comp .ask (.pair (.num 0) (.pair (.num 1) c))) (m + askFee φ + 312) :=
  (below (U := kemPort x φ) (z := .key k) (s := 304) (f := askFee φ) (h.tag 1 (y := ()) (r' := fun _ w => ∃ u, w = pair (num 1) u ∧ cnt k u)
    fun u g => ⟨u, rfl, g⟩) fun _ ⟨_, e, g⟩ => ⟨⟨by rw [e, g.1]; rfl, cnt_lt g⟩, e ▸ size_tag le_rfl g.2, le_rfl⟩).mono
    (fun _ _ => maybe_exact) (by simp only [Nat.size_one]; omega)
scoped instance exEnc {i i' : Party x.G} : _root_.Cost.Ex E δ (actPort θ φ) v (call (Sum.inl (KemAsk.enc k i i'))) (maybe (α := B 1568 × Key) (both (sized 12546) key))
    (.comp .ask (.pair (.num 0) (.pair (.num 2) c))) (m + askFee φ + 320) :=
  (below (U := kemPort x φ) (z := .enc k i i') (s := 307) (f := askFee φ) (h.tag 2 (y := ()) (r' := fun _ w => ∃ u, w = pair (num 2) u ∧ cnt k u)
    fun u g => ⟨u, rfl, g⟩) fun _ ⟨u, e, g⟩ => ⟨⟨by rw [e, g.1]; rfl, cnt_lt g⟩, e ▸ (size_tagged 2 u).trans (by have := g.2; omega), le_rfl⟩).mono
    (fun _ _ g => g ▸ maybe_code fun _ _ => ⟨tight rfl, tight rfl⟩) (by norm_num [size_lit]; omega)
scoped instance exDec {ct : B 1568} [h' : Ev E v ct (sized b) c' m'] : _root_.Cost.Ex E δ (actPort θ φ) v (call (Sum.inl (KemAsk.dec k ct))) (maybe (α := Key) key)
    (.comp .ask (.pair (.num 0) (.pair (.num 3) (.pair c c')))) (m + m' + askFee φ + 12870) :=
  (below (U := kemPort x φ) (z := .dec k ct) (s := 12854) (f := askFee φ) ((h.two h').tag 3 (y := ())
    (r' := fun _ w => w = pair (num 3) (pair (code k) (code ct)) ∧ k < 2 ^ 300) fun _ ⟨_, _, e, g, g'⟩ => ⟨by rw [e, g.1, g'.1], cnt_lt g⟩)
    fun _ g => ⟨⟨congrArg Sum.inl g.1, g.2⟩, g.1 ▸ (size_tagged 3 _).trans (by
      have := size_le_of_lt g.2; have : (code ct).size ≤ 12546 := Small.out ct; simp only [Val.size]; omega), le_rfl⟩).mono
    (fun _ _ => maybe_exact) (by norm_num [size_lit]; omega)
end
theorem ek_made (x : Caps) : Made 400 fun c => ∀ E φ [Lends E x φ] θ δ a j (s : Box' x.T) k (V : Dig) t, k < 2 ^ 300 → boxAt a j s t →
    _root_.Cost.Ex E δ (actPort θ φ) (pair (code (k, V)) t) (kemAct (T := x.T) x.U x.dl s (.ek k V)).run (maybe (both (sized (α := B 1568) 12546) (boxAt a j))) c
                  (askFee φ + 3000) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ a j s k V t hk hs => ?_, ?_⟩
  · have : Has _ s t := ⟨hs⟩
    have : Has cnt k (code k) := ⟨rfl, size_le_of_lt hk⟩
    have : Has _root_.Cost.dig V (code V) := ⟨tight rfl⟩
    change _root_.Cost.Ex _ _ _ (pair (pair (code k) (code V)) t) _ _ _ _
    dsimp only [kemAct]
    exact Ex.mono inferInstance Sub.out (by norm_num [wd_eq, size_lit]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem dec_act (x : Caps) : Made 600 fun c => ∀ E φ [Lends E x φ] θ δ a j (s : Box' x.T) k (ct : B 1568) t, k < 2 ^ 300 → boxAt a j s t →
    _root_.Cost.Ex E δ (actPort θ φ) (pair (code (k, ct)) t) (kemAct (T := x.T) x.U x.dl s (.dec k ct)).run (maybe (both (sized (α := Key) 258) (boxAt a j))) c
                  (askFee φ + 19000) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ a j s k ct t hk hs => ?_, ?_⟩
  · have : Has _ s t := ⟨hs⟩
    have : Has cnt k (code k) := ⟨rfl, size_le_of_lt hk⟩
    have : Has (sized 12546) ct (code ct) := ⟨tight rfl⟩
    change _root_.Cost.Ex _ _ _ (pair (pair (code k) (code ct)) t) _ _ _ _
    dsimp only [kemAct]
    exact Ex.mono inferInstance Sub.out (by norm_num [wd_eq, size_lit]; omega)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Kem
