import Cost.Proof.StepCase
import Moulin.Counted.BytesSig
import Moulin.Counted.Limit
import MoulinMajority.Counted.Proof.Programs.Rep
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Programs.Safe
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {I Q α γ I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {E : Library} {v : Val} {c c' : Code} {b m m' n s f β π : ℕ}
  {G : Setup} {k : Kit G}

theorem size_lit {n : ℕ} [n.AtLeastTwo] : Nat.size (no_index (OfNat.ofNat n)) = Nat.log 2 (OfNat.ofNat n) + 1 := by
  have : (OfNat.ofNat n : ℕ) ≠ 0 := by have := Nat.AtLeastTwo.prop (n := n); change n ≠ 0; omega
  rw [size_log', if_neg this]
theorem asked {J : Port Q R} {x : Q} {y : γ} {r : _root_.Cost.Rep γ} (h : Ev E v y r c n)
    (H : ∀ w, r y w → J.call x (.inl w) ∧ w.size ≤ s ∧ J.fee x ≤ f) : _root_.Cost.Ex E δ J v (call x) (J.reply x) (.comp .ask c) (n + s + f + 1) :=
  Ex.call (r := fun _ => r y) (h := h.as fun _ => id) (a := ⟨H⟩)
theorem onAsk {J : Port Q R} {x : Q} {p : R x → Prog Q R α} {r : _root_.Cost.Rep (R x)} {r' : _root_.Cost.Rep α} (h : _root_.Cost.Ex E δ J v (call x) r c n)
    (h' : ∀ z : Held r, _root_.Cost.Ex E δ J (pair v z.w) (p z.a) r' c' m) : _root_.Cost.Ex E δ J v (.ask x p) r' (.comp c' (.pair .id c)) (n + m + 3) :=
  Ex.bind (k := p) (f := fun _ => r') (h := h) (h' := h')
section
variable {J : Port Q R} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep γ} {c'' : Code} {n' : ℕ}
theorem evAs (e : γ) {e' : α} [h : Ev E v e r' c m] (hr : ∀ w, r' e w → r e' w) : Ev E v e' r c m := h.as hr
theorem evSub {e : α} {r₁ : _root_.Cost.Rep α} [h : Ev E v e r₁ c m] [u : _root_.Cost.Sub r₁ r] : Ev E v e r c m := h.as (u.out _)
theorem evCode [Data α] {e : α} [h : WantCode E v e b c m] (l : b ≤ s := by norm_num [wd_eq, size_lit]) : Ev E v e (sized s) c m :=
  h.out.as fun _ => sized_le l
theorem evTab {g : Fin n → α} {N : ℕ} [hn : Up E v n N c' m'] (h : ∀ i : Held (sized (wd N) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (g i.a) r c m) :
    Ev E v g (table r) (upToBy c' (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst))))
      (N * (m + 4 * N.size + 28) + m' + 10) := (evTable (h := h) (e₀ := ⟨rfl⟩)).le (by ring_nf; omega)
theorem evIte {P : Prop} {d : Decidable P} {x y : α} (h : Ev E v P (sized b) c m) (h' : P → Ev E v x r c' m')
    (h'' : ¬ P → Ev E v y r c'' n) : Ev E v (ite P x y) r (.ite c c' c'') (m + max m' n + 1) :=
  h.branch (fun _ => test_zero) (fun e => (if_pos e).symm ▸ h' e) fun e => (if_neg e).symm ▸ h'' e
theorem exLe {p : Prog Q R α} (h : _root_.Cost.Ex E δ J v p r c n) (e : n ≤ n') : _root_.Cost.Ex E δ J v p r c n' := h.mono (fun _ _ => id) e
theorem exAs (p' : Prog Q R α) {p : Prog Q R α} (e : p = p') (h : _root_.Cost.Ex E δ J v p' r c n) : _root_.Cost.Ex E δ J v p r c n := e ▸ h
theorem exPure {a : α} (h : Ev E v a r c n) : _root_.Cost.Ex E δ J v (pure a) r c n := Ex.pure
theorem exRet {a : α} (h : Ev E v a r c n) : _root_.Cost.Ex E δ J v (.ret a) r c n := Ex.pure
theorem exBind {p : Prog Q R α} {q : α → Prog Q R γ} (h : _root_.Cost.Ex E δ J v p r c n)
    (h' : ∀ z : Held r, _root_.Cost.Ex E δ J (pair v z.w) (q z.a) r' c' m) : _root_.Cost.Ex E δ J v (p >>= q) r' (.comp c' (.pair .id c)) (n + m + 3) :=
  Ex.bind (f := fun _ => r')
theorem exMap {p : Prog Q R α} {g : α → γ} (h : _root_.Cost.Ex E δ J v p r c n)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (g z.a) r' c' m) : _root_.Cost.Ex E δ J v (g <$> p) r' (.comp c' (.pair .id c)) (n + m + 3) :=
  Ex.map (s := fun _ => r')
theorem exDite {P : Prop} {d : Decidable P} {p : P → Prog Q R α} {p' : ¬ P → Prog Q R α} (h : Ev E v P (sized b) c n)
    (h' : ∀ e, _root_.Cost.Ex E δ J v (p e) r c' m) (h'' : ∀ e, _root_.Cost.Ex E δ J v (p' e) r c'' m') :
    _root_.Cost.Ex E δ J v (dite P p p') r (.ite c c' c'') (n + max m m' + 1) :=
  Ex.diteAny (d := ⟨d⟩) (f := fun _ => r) (f' := fun _ => r) (h' := fun e => h' e.down) (h'' := fun e => h'' e.down)
theorem exIte {P : Prop} {d : Decidable P} {p p' : Prog Q R α} (h : Ev E v P (sized b) c n)
    (h' : P → _root_.Cost.Ex E δ J v p r c' m) (h'' : ¬ P → _root_.Cost.Ex E δ J v p' r c'' m') :
    _root_.Cost.Ex E δ J v (ite P p p') r (.ite c c' c'') (n + max m m' + 1) := exDite h h' h''
end
theorem certTo {M : Reduction} {o : Q → Bool} {N start u : ℕ} {L : Layer I R α I' R' α'} {U : Port Q R}
    {J : Port (Q' ⊕ L.Z) (Two R' L.V)} (S : ℕ → _root_.Cost.Rep L.σ) {rI : _root_.Cost.Rep I} {rα : _root_.Cost.Rep α} {rI' : _root_.Cost.Rep I'} {rα' : _root_.Cost.Rep α'}
    (first : ∀ i w, rI' i w → _root_.Cost.Ex E δ J w (L.first i) (_root_.Cost.both rI (S 0)) M.first start)
    (ans : ∀ x v s t, o x → U.call x (.inl v) →
      ∃ p, L.host x s = (·, s) <$> p ∧ _root_.Cost.Ex E 0 J (pair v t) p (U.reply x) M.ans (U.fee x))
    (host : ∀ j < N, ∀ x v s t, ¬ o x → U.call x (.inl v) → S j s t →
      _root_.Cost.Ex E δ J (pair v t) (L.host x s) (_root_.Cost.both (U.reply x) (S (j + 1))) M.host (U.fee x))
    (last : ∀ a w s t, rα a w → _root_.Cost.Ex E δ J (pair w t) (L.last a s) rα' M.last 16) :
    CertTo' E δ M o N L U J (fun j _ => S j) rI rα rI' rα' start (fun _ => u + 16) fun _ => u where
  first i w h := (first i w h).out.mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, g.2⟩
  ans _ _ x v s t _ ho hc _ := by
    obtain ⟨p, e, h⟩ := ans x v s t ho hc
    rw [e]; exact h.out.left _ fun _ _ _ g => ⟨g.1, rfl, g.2⟩
  host j hj x v s t _ ho hc hS := (host j hj x v s t ho hc hS).out.mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, by have := g.2; omega⟩
  last _ _ a w s t _ h _ := (last a w s t h).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; omega⟩
theorem passed {J : Port Q R} {r : _root_.Cost.Rep α} {a : α} {w t : Val} (h : r a w) : _root_.Cost.Ex E δ J (pair w t) (pure a) r .fst 16 :=
  (Ex.pure (h := ⟨_, _, rfl, h, le_rfl⟩)).mono (fun _ _ => id) (by omega)

theorem ev_key {y : Bytes} (h : Ev E v y (sized b) c m) (l : y.length ≤ 4096) : Ev E v y (sized 32770) c m :=
  h.as fun _ e => e.1 ▸ sized_pack.2 ⟨rfl, by omega⟩
variable [L : Lends E G k β π]
include L
theorem seats_lt : G.n < 2 ^ 256 := by have := L.caps; omega
theorem seat_sized (j : Party G) : sized 257 j (code j) :=
  ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (j.isLt.trans (seats_lt (E := E))))⟩
theorem ev_seat {j : Party G} (h : Ev E v j (sized b) c m) :
    Ev E v (G.committee j, G.point j, j ∈ G.corrupt, k.host j) (sized 1024) (.comp (.box 7) c) (m + π + 1) := h.comp fun _ e => e.1 ▸ L.seat j
scoped instance {j : Party G} [h : Ev E v j (sized b) c m] :
    Ev E v (k.host j) (sized 257) (.comp (.comp .snd (.comp .snd .snd)) (.comp (.box 7) c)) (m + π + 7) :=
  ((ev_seat h).comp (m' := 5) (c' := .comp .snd (.comp .snd .snd)) fun _ e => ⟨_, _, rfl, by rw [e.1]; exact seat_sized (E := E) _, le_rfl⟩).le (by omega)
scoped instance {x : Dig} [h : Ev E v x (sized b) c m] : Ev E v (k.K.gen x) (sized (2 ^ 17)) (.comp (.box 9) c) (m + π + 1) :=
  h.comp fun _ e => e.1 ▸ L.gen x
theorem ev_enc {y : Bytes} {x : Coins} (h : Ev E v y (sized b) c m) (h' : Ev E v x (sized s) c' m') (e : b ≤ 32770) :
    Ev E v (k.K.enc y x) (sized (2 ^ 14)) (.comp (.box 10) (.pair c c')) (m + m' + 1 + π + 1) :=
  (h.two h').comp fun _ ⟨_, _, e₀, u, u'⟩ => by
    rw [e₀, u.1, u'.1]; exact L.enc y x (u.1 ▸ u.2.trans e)
theorem ev_dec {y ct : Bytes} (h : Ev E v y (sized 32770) c m) (h' : Ev E v ct (sized (2 ^ 14)) c' m') :
    Ev E v (k.K.dec y ct) (sized 258) (.comp (.box 11) (.pair c c')) (m + m' + 1 + π + 1) :=
  (h.two h').comp fun _ ⟨_, _, e₀, u, u'⟩ => by
    rw [e₀, u.1, u'.1]; exact L.dec y ct (u.1 ▸ u.2) (u'.1 ▸ u'.2)
end MoulinMajority.Counted.Programs.Safe
