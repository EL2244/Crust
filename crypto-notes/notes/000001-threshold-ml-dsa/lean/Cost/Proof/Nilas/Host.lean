import Cost.Proof.Nilas.Shown
import Cost.Proof.StepPick
/-! # Nilas on the machine: the game's host -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Short (ev_up ev_sf ev_ff ev_both ev_at ev_fst)
variable {Q Q' Q'' α β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {E : Library} {v w : Val} {c c' : Code} {b k m m' n g L U : ℕ} {σ : ℕ → ℕ}
  {P : Params} {s : State P (stock L)}

/-! ## Steps under the host -/
theorem via_twice (f : (x : Q) → Prog Q' R' (R x)) (h : (x : Q') → Prog Q'' R'' (R' x)) :
    ∀ p : Prog Q R α, (p.via f).via h = p.via fun x => (f x).via h
  | .ret _ => rfl
  | .draw _ k => congrArg _ (funext fun x => via_twice f h (k x))
  | .ask x k => (Cost.via_bind ..).trans (congrArg _ (funext fun y => via_twice f h (k y)))
def liftFee (g j : ℕ) : ℕ := 2 ^ 33 + 2 ^ 27 + 2 ^ 8 * toll g (2 ^ 11) + 4 * toll g (j + 2 ^ 19) + 2 ^ 12 * j
theorem toll_add (g n : ℕ) : toll (g + 2 ^ 11) n = toll g n + 2 ^ 11 * (n / 1088 + 61) := by
  change (g + 2 ^ 11) * (n / 1088 + 2 ^ 16 / 1088 + 1) = g * (n / 1088 + 2 ^ 16 / 1088 + 1) + _; norm_num; ring
abbrev inlCode : Code := .comp .ask (.pair (.num 0) .snd)
theorem ex_lift [Ok P] {p : _root_.Nilas.Code (stock L).PK P.b α} {r : Rep α} {j : ℕ}
    (h : Ex lib 0 (points L (Ok.b (P := P)).2 (g + 2 ^ 11)).port v (p.via onO) r c (stepFee (g + 2 ^ 11) j)) :
    Ex lib 0 (fullPort P.b L g σ) v ((lift P (stock L) p).via onFull) r (viaCode c (.num 0) inlCode) (liftFee g j) := by
  have e : (lift P (stock L) p).via onFull = (p.via onO).via fun y => call (R := Asks P.b L) (.inl y) := by
    rw [lift, via_twice, via_twice]; exact congrArg (Prog.via · p) (funext fun x => Sim.bind_ret _)
  have H : Via lib 0 (fullPort P.b L g σ) v (fun y => call (R := Asks P.b L) (.inl y)) (points L (Ok.b (P := P)).2 (g + 2 ^ 11)).port
      (.num 0) inlCode 1 := ⟨num 0, 1, rfl, le_rfl, Vias.of (fun _ _ => nofun) fun x u hu => by
    obtain rfl : u = code x := Sum.inl.inj hu
    have : Cost.Asks (fullPort P.b L g σ) (.inl x) (fun _ w => w = pair (num 0) (code x)) ((code x).size + 2) (toll g (code x).size) :=
      ⟨fun _ e => ⟨congrArg _ e, by rw [e]; simp [Val.size]; omega, le_rfl⟩⟩
    have : Ev lib (pair (num 0) (code x)) (Sum.inl x : _ ⊕ ℕ × Bytes) (fun _ w => w = pair (num 0) (code x)) (.pair (.num 0) .snd) 3 :=
      ⟨_, _, rfl, rfl, le_rfl⟩
    exact ⟨_, Ex.call.mono (fun _ _ u => u.1) le_rfl, by
      change _ ≤ toll (g + 2 ^ 11) (code x).size; rw [toll_add]; omega⟩⟩
  rw [e]
  refine (Ex.via (H := H) (h := h)).mono (fun _ _ => id) ?_
  unfold stepFee liftFee; rw [toll_add, toll_add]; omega
theorem ex_sign {p : ℕ} {y : Bytes} {a : ℕ} (hσ : Monotone σ) (h : Ev lib v p (sized 33) c m) (h' : Ev lib v y (sized a) c' m') (hk : a + 34 ≤ k) :
    Ex lib 0 (fullPort P.b L g σ) v ((signBy P (stock L) p y).via onFull) (sized (2 ^ 16)) (.comp .ask (.pair (.num 1) (.pair c c')))
      (m + m' + σ (a + 34) + 2 * toll g k + 33 * a + 1200) := by
  have h1 := (sized_of_code (b := a + 34) (code_pair (code_of_sized h) (code_of_sized h')) (by
    have := h.bound; have := h'.bound; change (code p).size + (code y).size + 1 ≤ _; omega))
  have : Cost.Asks (fullPort P.b L g σ) (.inr (p, y)) (sized (a + 37)) (a + 37) (σ (a + 34) + 2 * toll g k + 2 ^ 5 * (a + 34)) := ⟨fun _ e => ⟨congrArg _ e.1, e.2, by
    have b1 := h1.bound; have := toll_mono g (b1.trans hk); have := hσ b1
    change σ (code (p, y)).size + 2 * toll g (code (p, y)).size + 2 ^ 5 * (code (p, y)).size ≤ _; omega⟩⟩
  have h2 : Ev lib v (Sum.inr (p, y) : (Bytes ⊕ Point (stock L).PK P.b) ⊕ ℕ × Bytes) (sized (a + 37)) _ _ :=
    h1.tag 1 fun u t => ⟨by rw [t.1]; rfl, size_tag le_rfl t.2⟩
  exact (show (signBy P (stock L) p y).via onFull = call (R := Asks P.b L) (.inr (p, y)) from Sim.bind_ret _) ▸
    Ex.call.mono (fun _ _ => id) (by simp only [Nat.size_one]; omega)

/-! ## The state -/
theorem ev_keys (h : Ev E v s (state U) c m) : Ev E v (fun p : ℕ => s.keys[p]?) (table (maybe keyPair)) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1.1, le_rfl⟩
theorem ev_corrupt (h : Ev E v s (state U) c m) : Ev E v s.corrupt asSet (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.2.1, le_rfl⟩
theorem ev_runs (h : Ev E v s (state U) c m) : Ev E v s.runs (table (maybe party)) (.comp (.comp .fst (.comp .snd .snd)) c) (m + 5 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.2.2.1, le_rfl⟩
theorem ev_next (h : Ev E v s (state U) c m) (hU : U < 2 ^ 64) : Ev E v (min s.next U) (sized 65) (.comp (.comp .snd (.comp .snd .snd)) c) (m + 5 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, ⟨u.2.2.2.1, u.2.2.2.1 ▸ size_nat ((min_le_right ..).trans_lt hU)⟩, le_rfl⟩
theorem ev_state {x runs next log} {c₁ c₂ c₃ : Code} {m₁ m₂ m₃ j : ℕ} (h : Ev E v s (state U) c m) (h₁ : Ev E v x asSet c₁ m₁)
    (h₂ : Ev E v runs (table (maybe party)) c₂ m₂) (h₃ : Ev E v (min next U) (sized j) c₃ m₃) (e : ∀ ℓ, U ≤ ℓ → runs ℓ = none) :
    Ev E v (⟨s.keys, x, runs, next, log⟩ : State P (stock L)) (state U) (.pair (.comp .fst c) (.pair c₁ (.pair c₂ c₃))) (m + m₁ + m₂ + m₃ + 5) :=
  (((h.comp fun w u => (⟨_, _, rfl, u.1, le_rfl⟩ : Ev E w s.keys keyring .fst 1)).two (h₁.two (h₂.two h₃))).as
    fun _ ⟨_, _, e₁, p, _, _, e₂, p₁, _, _, e₃, p₂, p₃⟩ => by subst e₁ e₂ e₃; exact ⟨p, p₁, p₂, p₃.1, e⟩).le (by omega)
theorem put_run {ℓ j : ℕ} {r : Party P L} {c₁ c₂ m₁ m₂} (h : Ev E v s (state U) c m) (h₁ : Ev E v ℓ (sized j) c₁ m₁) (h₂ : Ev E v r party c₂ m₂) :
    Ev E v (update s.runs ℓ (some r)) (table (maybe party)) (ap .put (.comp (.comp .fst (.comp .snd .snd)) c) (.pair c₁ (.pair (.num 1) c₂)))
      (m + m₁ + m₂ + 2 * j + 12) := by
  have := ev_runs h
  exact (Ev.want (r := table (maybe party))).le (by omega)
theorem small_party {p : ℕ} {x} (u : state U s w) (h : s.keys[p]? = some x) : p < 2 ^ 32 :=
  (List.getElem?_eq_some_iff.1 h).1.trans u.1.2
variable [Ok P]
omit [Ok P] in
theorem onRun_eq (ℓ : ℕ) (f : Party P L → _root_.Nilas.Code (stock L).PK P.b (Result (stock L).PK P.b α)) : onRun P (stock L) ℓ s f =
    (s.runs ℓ).elim (pure (.error .state, s)) fun r => if r.p ∈ s.corrupt then pure (.error .state, s) else
      lift P (stock L) (f r) >>= fun x => pure (x.1, { s with runs := update s.runs ℓ (some x.2) }) := by
  unfold onRun; split <;> rename_i h <;> conv_rhs => rw [h]
  all_goals rfl
abbrev onRunCode (cl cs c : Code) : Code := orElse (ap .get (.comp (.comp .fst (.comp .snd .snd)) cs) cl)
  (.ite (ap .get (.comp (.comp .fst .snd) (.comp cs .fst)) (.comp (.comp .fst .fst) .snd)) (.pair (.pair (.num 0) (.num 0)) (.comp cs .fst))
    (.comp (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp (.comp cs .fst) .fst)) (.pair (.comp (.comp .fst .snd) (.comp (.comp cs .fst) .fst))
      (.pair (ap .put (.comp (.comp .fst (.comp .snd .snd)) (.comp (.comp cs .fst) .fst)) (.pair (.comp (.comp cl .fst) .fst) (.pair (.num 1) (.comp .snd .snd))))
        (.comp (.comp .snd (.comp .snd .snd)) (.comp (.comp cs .fst) .fst)))))) (.pair .id (viaCode c (.num 0) inlCode))))
  (.pair (.pair (.num 0) (.num 0)) cs)
/-- A request to a run. The step gets the input beside the run. -/
theorem ex_onRun [Data α] {ℓ j : ℕ} {f : Party P L → _root_.Nilas.Code (stock L).PK P.b (Result (stock L).PK P.b α)} {cl cs : Code} (hU : U < 2 ^ 64)
    (hl : Ev lib v ℓ (sized j) cl 20) (hs : Ev lib v s (state U) cs 20) (hb : 8 ≤ b) (h : ∀ r w, party r w →
      Ex lib 0 (points L (Ok.b (P := P)).2 (g + 2 ^ 11)).port (pair v w) ((f r).via onO) (both (sized b) party) c (stepFee (g + 2 ^ 11) j)) :
    Ex lib 0 (fullPort P.b L g σ) v ((onRun P (stock L) ℓ s f).via onFull) (both (sized b) (state U)) (onRunCode cl cs c) (liftFee g j + 4 * j + 500) := by
  obtain ⟨_, _, -, u, -⟩ := hs.out
  rw [onRun_eq]
  exact (via_opt (ev_at (ev_runs hs) hl) (fun _ => via_pure (refuse inferInstance hs hb)) fun r hr => by
    have a := ev_corrupt (ev_up (u := r.w) hs)
    exact via_if (Ev.want (r := sized 2)) (fun _ => via_pure (refuse inferInstance (ev_up hs) hb)) fun _ => via_then (ex_lift (h _ _ r.ok)) fun x => by
      have S := ev_up (u := x.w) (ev_up (u := r.w) hs)
      exact via_pure (ev_both (⟨_, _, rfl, x.ok.1, le_rfl⟩ : Ev lib _ x.a.1 _ (.comp .fst .snd) 3) (ev_state S (ev_corrupt S)
        (put_run S (ev_up (ev_up hl)) (⟨_, _, rfl, x.ok.2, le_rfl⟩ : Ev lib _ x.a.2 _ (.comp .snd .snd) 3)) (ev_next S hU) fun i hi => by
          have : i ≠ ℓ := by rintro rfl; rw [u.2.2.2.2 i hi] at hr; cases hr
          exact (update_of_ne this ..).trans (u.2.2.2.2 i hi)))).mono (fun _ _ => id) (by omega)
end Cost.Nilas
