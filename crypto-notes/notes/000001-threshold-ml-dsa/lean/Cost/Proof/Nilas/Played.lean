import Cost.Proof.Nilas.Lasts
import Cost.Proof.Nilas.Queries
import Cost.Proof.Nilas.Laws
/-! # The game's host inside the solver of MSIS and inside the forger -/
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
variable {P : Params} {L g U : ℕ} {Q' β : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] [Data β] {ζ : ℕ → ℕ}

abbrev Fix (L : ℕ) (β : Type) := (Rho × Mat) × Keys L × β
/-- The world, the keys, one more value and the state of the game. -/
def kept (U : ℕ) : Rep (Fix L β × State P (stock L)) := fun s w =>
  world s.1.1 w.fst ∧ keyring s.1.2.1 w.snd.fst ∧ w.snd.snd.fst = code s.1.2.2 ∧ state U s.2 w.snd.snd.snd
/-- On (the code of a move, the state): c plays the host, and c' answers its calls from the keys. -/
def wrapCode (c c' : Code) : Code :=
  .comp (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .fst (.comp .snd (.comp .snd .fst)))
    (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) (.comp .snd .snd)))))
    (.pair .id (viaCode (.comp c (.pair .fst (.pair (.comp .fst .snd) (.comp .snd (.comp .snd (.comp .snd .snd)))))) (.comp .fst (.comp .snd .snd)) c'))
instance {c c' : Code} {a b : ℕ} [Sized c a] [Sized c' b] : Sized (wrapCode c c') (a + b + 100) := ⟨by unfold wrapCode; exact Sized.out.trans (by omega)⟩
theorem wrap_ex {g' B n : ℕ} {σ : ℕ → ℕ} {c c' : Code} {x : Move P (stock L)} {s : Fix L β × State P (stock L)} {w : Val} (h : kept U s w)
    {G : (y : (Bytes ⊕ Point (stock L).PK P.b) ⊕ ℕ × Bytes) → Prog Q' R' (Asks P.b L y)} (hG : Vias lib 0 (fullPort P.b L g' σ) (wired R' g ζ) w.snd.fst G c')
    {p : Prog _ (Asks P.b L) (x.Reply × State P (stock L))} (hp : Ex lib 0 (fullPort P.b L g' σ) (pair (code x) (pair w.fst w.snd.snd.snd)) p
      (fun y z => sized B (seen x y.1) z.fst ∧ state U y.2 z.snd) c n) :
    Ex lib 0 (wired R' g ζ) (pair (code x) w) ((fun y => (seen x y.1, s.1, y.2)) <$> p.via G) (both (sized B) (kept U)) (wrapCode c c') (n + 70) :=
  (Ex.mapBy (Ex.via (H := ⟨_, 5, rfl, le_rfl, hG⟩) (h := hp.after (k := 13) rfl)) fun y =>
    (⟨pair y.w.fst (pair w.fst (pair w.snd.fst (pair w.snd.snd.fst y.w.snd))), _, rfl, ⟨y.ok.1, h.1, h.2.1, h.2.2.1, y.ok.2⟩, le_rfl⟩ :
      Ev lib (pair (pair (code x) w) y.w) (seen x y.a.1, s.1, y.a.2) (both (sized B) (kept U)) _ 31)).mono
    (fun _ _ => id) (by omega)
theorem ask_wired (y : Q') : Ex lib 0 (wired R' g ζ) (code y) (call (R := R') y) (fun r w => w = code r ∧ w.size ≤ 2 ^ 16) .ask
    ((code y).size + toll g (code y).size + extra ζ (code y)) :=
  ⟨Sim.ask (J := wired R' g ζ) (x := y) rfl fun r u hu => Sim.ret ⟨hu, by change (code y).size + (0 + (toll g (code y).size + extra ζ (code y))) ≤ _; omega⟩⟩
theorem ask_free (y : Q') (h : extra ζ (code y) = 0) : Ex lib 0 (wired R' g ζ) (code y) (call (R := R') y) (fun r w => w = code r ∧ w.size ≤ 2 ^ 16) .ask
    ((code y).size + toll g (code y).size) := (ask_wired y).mono (fun _ _ => id) (by omega)
theorem ask_wire (y : Q') : Ex lib 0 (wire R' g) (code y) (call (R := R') y) (fun r w => w = code r ∧ w.size ≤ 2 ^ 16) .ask ((code y).size + toll g (code y).size) :=
  ask_free y (extra_zero _)
theorem extra_left (v : Val) : extra ζ (pair (num 0) v) = 0 := if_neg (by simp [Val.fst])
/-- On (the keys, the code of a request): the key signs by the code c, on (the secret key, the message). -/
abbrev signed (c : Code) : Code := orElse (ap .get .fst (.comp .fst (.comp .snd .snd))) (.comp c (.pair (.comp .snd .snd) (.comp .snd (.comp .snd (.comp .snd .fst))))) (.num 0)
theorem signed_ex {keys : Keys L} {u : Val} (h : keyring keys u) (p : ℕ) (m : Bytes) {c : Code} {n : ℕ} {f : (stock L).SK → Prog Q' R' (Option Sig)}
    (hc : ∀ k : (stock L).SK, Little 12 k.2 → Ex lib 0 (wired R' g ζ) (pair (code k) (code m)) (f k) (sized (2 ^ 16)) c n) :
    Ex lib 0 (wired R' g ζ) (pair u (pair (num 1) (code (p, m)))) ((keys[p]?).elim (pure none) fun k => f k.2) (sized (2 ^ 16)) (signed c) (n + 2 * (code p).size + 40) :=
  (Ex.caseOption (r := keyPair) (fun o : Option ((stock L).PK × (stock L).SK) => o.elim (pure none) fun k => f k.2) (n := 2 * (code p).size + 9)
    ⟨_, _, rfl, h.1 p, by change 1 + 5 + 1 + 2 * (code p).size + 1 ≤ _; omega⟩ (n' := 1) (Ex.pure (h := ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩))
    (n'' := n + 12) fun z => by
      obtain ⟨k, _, rfl, hz⟩ := z
      exact (hc k.2 hz).after (k := 11) rfl).mono (fun _ _ => id) (by omega)
variable [Ok P]

/-! ## With all keys at hand -/
def onPlain (keys : Keys L) : (y : (Bytes ⊕ Point (stock L).PK P.b) ⊕ ℕ × Bytes) → Prog _ (Plain L P.b) (Asks P.b L y)
  | .inl y => call (R := Plain L P.b) y
  | .inr y => (keys[y.1]?).elim (pure none) fun k => Stock.sign (onPoints P L 0).hash 55 L k.2.1 k.2.2 y.2
theorem onFull_plain (keys : Keys L) (x) : (onFull x).via (onPlain keys) = plainly P (stock L) keys x := by
  rcases x with x | ⟨p, m⟩
  · cases x <;> rfl
  · refine (Common.via_call ..).trans ?_
    unfold onPlain plainly
    dsimp only
    cases keys[p]? with
    | none => rfl
    | some k => exact ((Common.via_sign' ..).trans (congrArg (Stock.sign · 55 L k.2.1 k.2.2 m) (funext fun y => Common.via_call ..))).symm
def plainCode (c : Code) : Code := .ite (.comp .fst .snd) (signed c) (.comp .ask (.comp .snd .snd))
theorem fee_sign (g p : ℕ) (m : Bytes) : toll g ((code m).size + 2 ^ 10) + 2 ^ 4 * (code m).size + 2 * (code p).size ≤
    2 * toll g (code (p, m)).size + 2 ^ 5 * (code (p, m)).size := by
  have e : (code (p, m)).size = (code p).size + (code m).size + 1 := rfl
  have f : toll g ((code m).size + 2 ^ 10) ≤ 2 * toll g (code (p, m)).size := by
    rw [toll_is, toll_is, ← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  omega
theorem toll_le_above (g n : ℕ) : toll g n ≤ toll (above g) n := Nat.mul_le_mul_right _ (show g ≤ 3 * g + 2 ^ 14 by omega)
theorem plain_vias (hL : L < 2 ^ 16) {keys : Keys L} {u : Val} (h : keyring keys u) :
    Vias lib 0 (fullPort P.b L (above g) fun _ => signFee g L + 2 ^ 10) (wire (Plain L P.b) g) u (onPlain keys) (plainCode (signCode L hL).code) :=
  Vias.of (fun _ _ => nofun) fun x w e => by
    obtain rfl : w = code x := Sum.inl.inj e
    rcases x with y | ⟨p, m⟩
    · exact ⟨_, ex_zero (k := 3) rfl ((ask_wire y).after (c' := .comp .snd .snd) (k := 3) rfl), by
        have := toll_over g (code y).size; have := toll_up g (Nat.le_add_right (code y).size 1088); change _ ≤ toll (above g) (code y).size; omega⟩
    · refine ⟨_, ex_pos (w := num 1) (k := 3) rfl (by simp) (signed_ex h p m fun k hk => ex_wire (O := onPoints P L g) rfl ((signCode L hL).spec (onPoints P L g) rfl k m hk)), ?_⟩
      have := fee_sign g p m; have := toll_le_above g (code (p, m)).size
      change 3 + (signFee g L + toll g ((code m).size + 2 ^ 10) + 2 ^ 4 * (code m).size + 2 * (code p).size + 40) + 1 + 7 ≤ signFee g L + 2 ^ 10 + 2 * toll (above g) (code (p, m)).size + 2 ^ 5 * (code (p, m)).size; omega

/-! ## With one key behind the signing oracle -/
def lifted (y : Bytes ⊕ Point (stock L).PK P.b) : Prog _ (Signs L P.b) (Plain L P.b y) := call (R := Signs L P.b) (.inl y)
def onSigns (p : ℕ) (keys : Keys L) : (y : (Bytes ⊕ Point (stock L).PK P.b) ⊕ ℕ × Bytes) → Prog _ (Signs L P.b) (Asks P.b L y)
  | .inl y => lifted y
  | .inr y => if y.1 = p then call (R := Signs L P.b) (.inr y.2)
    else (keys[y.1]?).elim (pure none) fun k => (Stock.sign (onPoints P L 0).hash 55 L k.2.1 k.2.2 y.2).via lifted
/-- The forger's calls, with the private points beside H. -/
def shuffle : (x : (Bytes ⊕ Bytes) ⊕ Point (stock L).PK P.b) → Prog _ (Signs L P.b) (Two (Two (fun _ => Out) fun _ => Option (stock L).Sig) Point.Ans x)
  | .inl (.inl y) => lifted (.inl y) | .inl (.inr m) => call (R := Signs L P.b) (.inr m) | .inr x => lifted (.inr x)
theorem onFull_signs (p : ℕ) (keys : Keys L) (x) : (onFull x).via (onSigns p keys) = (byOracle P (stock L) p keys x).via shuffle := by
  rcases x with x | ⟨i, m⟩
  · cases x <;> rfl
  · refine (Common.via_call ..).trans ?_
    unfold onSigns byOracle
    dsimp only
    split_ifs
    · rfl
    cases keys[i]? with
    | none => rfl
    | some k => 
      change _ = ((Stock.sign World.rom.hash 55 L k.2.1 k.2.2 m).via _).via shuffle
      exact (Common.via_sign' ..).trans ((congrArg (Prog.via shuffle) (Common.via_sign' _ World.rom.hash 55 L k.2.1 k.2.2 m)).trans
        (Common.via_sign' shuffle (fun x => call (R := Two (Two (fun _ => Out) fun _ => Option (stock L).Sig) Point.Ans) (.inl (.inl x))) 55 L k.2.1 k.2.2 m)).symm
abbrev liftCode : Code := .comp .ask (.pair (.num 0) .snd)
theorem lift_vias (t : Val) : Vias lib 0 (onPoints P L (above g)).port (wired (Signs L P.b) g ζ) t lifted liftCode :=
  Vias.of (fun _ _ => nofun) fun x w e => by
    obtain rfl : w = code x := Sum.inl.inj e
    refine ⟨_, ((ask_free (R' := Signs L P.b) (.inl x) (extra_left _)).after (k := 3) rfl).mono (fun _ _ u => u.1) le_rfl, ?_⟩
    have := toll_over g (code x).size; have := toll_up g (show 1 + (code x).size + 1 ≤ (code x).size + 1088 by omega)
    change 1 + (code x).size + 1 + toll g (1 + (code x).size + 1) + 3 + 1 + 7 ≤ toll (above g) (code x).size; omega
def signsCode (p : ℕ) (c : Code) : Code := .ite (.comp .fst .snd) (.ite (ap .eq (.comp .fst (.comp .snd .snd)) (.num p))
  (.comp .ask (.pair (.num 1) (.comp .snd (.comp .snd .snd)))) (signed (viaCode c (.num 0) liftCode))) (.comp .ask .snd)
theorem signs_vias (hL : L < 2 ^ 16) (hζ : Monotone ζ) {p : ℕ} (hp : p < 2 ^ 32) {keys : Keys L} {u : Val} (h : keyring keys u) :
    Vias lib 0 (fullPort P.b L (above g) fun j => signFee (above g) L + 2 ^ 10 + ζ (j + 1)) (wired (Signs L P.b) g ζ) u (onSigns p keys) (signsCode p (signCode L hL).code) :=
  Vias.of (fun _ _ => nofun) fun x w e => by
    obtain rfl : w = code x := Sum.inl.inj e
    have s : p.size ≤ 32 := Nat.size_le.2 hp
    rcases x with y | ⟨i, m⟩
    · exact ⟨_, ex_zero (k := 3) rfl ((ask_free (R' := Signs L P.b) (.inl y) (extra_left _)).after (c' := .snd) (k := 1) rfl), by
        have := toll_over g (code y).size; have := toll_up g (show 1 + (code y).size + 1 ≤ (code y).size + 1088 by omega)
        change 3 + (1 + (code y).size + 1 + toll g (1 + (code y).size + 1) + 1 + 1) + 1 + 7 ≤ toll (above g) (code y).size; omega⟩
    · have e : (code (i, m)).size = i.size + 1 + (code m).size + 1 := rfl
      have f := fee_sign (above g) i m
      have test : run lib (ap .eq (.comp .fst (.comp .snd .snd)) (.num p)) (pair u (pair (num 1) (code (i, m)))) =
        pure (num (if num i = num p then 1 else 0), 5 + (p.size + 1) + 1 + (i.size + 1 + (p.size + 1)) + 1) := rfl
      by_cases b : i = p
      · rw [if_pos (congrArg num b)] at test
        refine ⟨_, ex_pos (w := num 1) (k := 3) rfl (by simp) (ex_pos test (by simp) (by
          rw [onSigns, if_pos b]; exact (ask_wired (R' := Signs L P.b) (.inr m)).after (k := 8) rfl)), ?_⟩
        have := toll_le_above g (code (i, m)).size; have := toll_up g (show 2 + (code m).size + 1 ≤ (code (i, m)).size + 1 by omega)
        have := toll_over g (code (i, m)).size; have := toll_up g (show (code (i, m)).size + 1 ≤ (code (i, m)).size + 1088 by omega)
        have : extra ζ (pair (num 1) (code m)) ≤ ζ ((code (i, m)).size + 1) := (if_pos rfl).trans_le (hζ (show 2 + (code m).size + 1 ≤ _ by omega))
        change _ + (_ + (2 + (code m).size + 1 + toll g (2 + (code m).size + 1) + extra ζ (pair (num 1) (code m)) + 8 + 1) + 1) + 1 + 7 ≤
          signFee (above g) L + 2 ^ 10 + ζ ((code (i, m)).size + 1) + 2 * toll (above g) (code (i, m)).size + 2 ^ 5 * (code (i, m)).size; omega
      · rw [if_neg fun x => b (num.inj x)] at test
        refine ⟨_, ex_pos (w := num 1) (k := 3) rfl (by simp) (ex_zero test (by
          rw [onSigns, if_neg b]
          exact signed_ex h i m fun k hk => Ex.via (H := ⟨num 0, 1, rfl, le_rfl, lift_vias _⟩) (h := (signCode L hL).spec (onPoints P L (above g)) rfl k m hk))), ?_⟩
        change _ + (_ + (signFee (above g) L + toll (above g) _ + _ + 1 + 6 + 2 * (i.size + 1) + 40) + 1) + 1 + 7 ≤
          signFee (above g) L + 2 ^ 10 + ζ ((code (i, m)).size + 1) + 2 * toll (above g) (code (i, m)).size + 2 ^ 5 * (code (i, m)).size
        have f' : toll (above g) ((code m).size + 2 ^ 10) ≤ 2 * toll (above g) (code (i, m)).size := by
          rw [toll_is, toll_is, ← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
        omega
end Cost.Nilas
