import Fips204.Proof.Derived.Hide
import Fips204.Proof.Derived.Normal
/-! # First step: the seed and the key K are hidden

A host draws the seed xi and its expansion at the start. It shows rho and rho', and answers the reads under K from a private
oracle. In world true a call at the seed's point or under K gets the host's answer, which is Game 0. In world false it does not. -/
noncomputable section
namespace Fips204.Derived.Hops
open Common Function Classical
open scoped ENNReal
variable {N a n a' n' : ℕ}

/-! ## Parts of an answer -/

/-- The answer with the bytes k in place of its n bytes from place a on. -/
def putAt (a n : ℕ) (o : Long) (k : Fin n → Fin 256) : Long := fun i =>
  if h : a ≤ i ∧ i < a + n then k ⟨i - a, by omega⟩ else o i
theorem bytesAt_putAt (h : a + n ≤ 1024) (o : Long) (k : Fin n → Fin 256) : bytesAt a n (putAt a n o k) = k := by
  funext i
  have := i.isLt
  rw [bytesAt, stream, dif_pos (by omega), putAt, dif_pos (by simp)]
  exact congrArg k (Fin.ext (by simp))
theorem putAt_putAt (o : Long) (k : Fin n → Fin 256) : putAt a n (putAt a n o k) (bytesAt a n o) = o := by
  funext i
  have := i.isLt
  unfold putAt
  split
  · rw [bytesAt, stream, dif_pos (by dsimp only; omega)]; exact congrArg o (Fin.ext (by dsimp only; omega))
  · rfl
theorem bytesAt_putAt_of (h : a' + n' ≤ a ∨ a + n ≤ a') (o : Long) (k : Fin n → Fin 256) :
    bytesAt a' n' (putAt a n o k) = bytesAt a' n' o := by
  funext i
  have := i.isLt
  unfold bytesAt stream
  split
  · exact dif_neg (by dsimp only; omega)
  · rfl
theorem mean_putAt (h : a + n ≤ 1024) (F : Long → ℝ≥0∞) :
    mean (unif Long) F = mean (unif Long) fun o => mean (unif (Fin n → Fin 256)) fun k => F (putAt a n o k) :=
  unif_lens (bytesAt a n) (putAt a n) (bytesAt_putAt h) putAt_putAt F
theorem guess_le {E : (Fin n → Fin 256) → Prop} (h : ∀ k k', E k → E k' → k = k') :
    mean (unif (Fin n → Fin 256)) (fun k => ind (E k)) ≤ .ofReal (1 / 2 ^ (8 * n)) := by
  refine (mean_unif_set {k | E k} 1 (Set.encard_le_one_iff.2 h)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), pow_mul]
  simp; norm_num

/-! ## The host -/

inductive MsgA | seed | key (rnd : Seed32) (mu : Name) | pub (y : Bytes)
abbrev MsgA.Reply : MsgA → Type | .seed => Rho × Name | .key .. => Long | .pub _ => Long
variable (N) in
def opsA : Ops (Hide.Call MsgA Bytes) (Ask MsgA.Reply) N Name where
  ask y := call (Hide.Call.ask y)
  look y := if Safe y then call (R := Ask MsgA.Reply) (.send (.pub y)) else call (R := Ask MsgA.Reply) (.look y)
  start := call (R := Ask MsgA.Reply) (.send .seed)
  opn _ mu := sample (unif Seed32) >>= fun rnd => bytesAt 0 64 <$> call (R := Ask MsgA.Reply) (.send (.key rnd mu))
  cell n i := call (R := Ask MsgA.Reply) (.send (.pub (cellPoint n i)))
abbrev Both := Prog (Bytes ⊕ Bytes) fun _ => Long
def UnderK (o : Long) (p : Bytes) : Prop := p.length = 128 ∧ p.take 32 = List.ofFn (bytesAt 96 32 o)
def placeA (o : Long) (p : Bytes) : Bytes ⊕ Bytes := if UnderK o p then .inr (p.drop 32) else .inl p
def preA (s : Seed32 × Long) (p : Bytes) : Option Long := if p = seedPoint (List.ofFn s.1) then some s.2 else none
def sendA (x : Rho × Name) : (m : MsgA) → Both m.Reply
  | .seed => pure x
  | .key rnd mu => call (Sum.inr (List.ofFn rnd ++ List.ofFn mu))
  | .pub y => call (Sum.inl y)
abbrev hostA : Still MsgA.Reply fun _ : Bytes ⊕ Bytes => Long where
  σ := Seed32 × Long
  ω := (unif Seed32).bind fun xi => (unif Long).map (xi, ·)
  ν _ := unif Long
  send s := sendA (bytesAt 0 32 s.2, bytesAt 32 64 s.2)
  read w s p := if w then (preA s p).elim (call (placeA s.2 p)) pure else call (Sum.inl p)
  hit s p := p = seedPoint (List.ofFn s.1) ∨ UnderK s.2 p
variable (N) in
/-- The routines in a world whose calls of H are answered by rd. -/
def opsM (rd : Bytes → Both Long) (o : Long) : Ops (Bytes ⊕ Bytes) (fun _ => Long) N Name where
  ask := rd
  look := rd
  start := pure (bytesAt 0 32 o, bytesAt 32 64 o)
  opn _ mu := sample (unif Seed32) >>= fun rnd => bytesAt 0 64 <$> call (Sum.inr (List.ofFn rnd ++ List.ofFn mu))
  cell n i := call (Sum.inl (cellPoint n i))

theorem length_seedPoint (xi : Seed32) : (seedPoint (List.ofFn xi)).length = 34 := by simp [seedPoint, integerToBytes_one]
theorem length_cellPoint (n : Name) (i : ℕ) : (cellPoint n i).length = 66 := by simp [cellPoint, length_two]
theorem readA_off (w : Bool) (s : Seed32 × Long) {p : Bytes} (h : ¬ hostA.hit s p) : hostA.read w s p = call (Sum.inl p) := by
  obtain ⟨h1, h2⟩ := not_or.1 h
  cases w
  · rfl
  · simp only [if_true, preA, placeA, if_neg h1, if_neg h2, Option.elim_none]
theorem off_of_length (s : Seed32 × Long) {p : Bytes} (h : p.length ≠ 34 ∧ p.length ≠ 128) : ¬ hostA.hit s p := by
  rintro (rfl | e)
  exacts [h.1 (length_seedPoint _), h.2 e.1]
theorem standsA (w : Bool) (s : Seed32 × Long) : Stands (hostA.answer w s) id (opsA N) (opsM N (hostA.read w s) s.2) where
  ask y := .of_eq (via_call ..)
  look y := .of_eq (by
    show (if Safe y then _ else _ : Prog _ _ Long).via _ = _
    split
    · next h => exact (via_call ..).trans (readA_off w s (off_of_length s ⟨h.1, h.2.2⟩)).symm
    · exact via_call ..)
  start := .refl _
  opn _ _ := .refl _
  cell _ _ := .refl _
theorem stands0 (s : Seed32 × Long) : Stands (hostA.read true s) id (opsOf N call s.2) (opsM N (hostA.read true s) s.2) where
  ask y := .of_eq (via_call ..)
  look y := .of_eq (via_call ..)
  start := .refl _
  opn _ mu := .of_eq (congrArg (Prog.draw _) (funext fun rnd => by
    have l : (keyPoint (bytesAt 96 32 s.2) rnd mu).length = 128 := by simp [keyPoint]
    have u : UnderK s.2 (keyPoint (bytesAt 96 32 s.2) rnd mu) := ⟨l, by simp [keyPoint]⟩
    have e : hostA.read true s (keyPoint (bytesAt 96 32 s.2) rnd mu) = call (Sum.inr (List.ofFn rnd ++ List.ofFn mu)) := by
      simp only [if_true, preA, placeA, if_pos u]
      rw [if_neg fun e => by have := length_seedPoint s.1; rw [← e] at this; omega]
      simp [keyPoint]
    show id <$> (bytesAt 0 64 <$> call _ : Prog Bytes (fun _ => Long) _).via _ = _
    rw [via_map, via_call, e]; rfl))
  cell n i := .of_eq ((via_call ..).trans (readA_off true s (off_of_length s (by simp [length_cellPoint]))))
theorem placeA_injective (o : Long) : Injective (placeA o) := by
  intro p p' e
  unfold placeA at e
  split_ifs at e with h h'
  · rw [← List.take_append_drop 32 p, ← List.take_append_drop 32 p', h.2, h'.2, Sum.inr.inj e]
  · exact Sum.inl.inj e

variable (strong : Option Bool) (full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (B : RealForger) (φ : Bool → Bool)
theorem trueA : odd φ (fun _ => unif Long) (plainGame N strong full G b call B) =
    mean hostA.ω fun s => odd φ hostA.ν ((playN strong full G b (opsA N) B).via (hostA.answer true s)) := by
  simp only [mean_bind, mean_map]
  refine (mean_bind ..).trans (congrArg _ (funext fun xi => ?_))
  refine (congrArg (mean · _) (lazy_ask_none _ rfl)).trans ((mean_bind ..).trans (congrArg _ (funext fun o => ?_)))
  refine congrArg (mean · _) (Eq.trans ?_ (((stands0 (xi, o)).play strong full G b B).trans
    ((standsA true (xi, o)).play strong full G b B).symm |>.lazy_eq _ _))
  refine (lazy_route _ (preA (xi, o)) (placeA_injective o) _ fun z => ?_).symm
  by_cases h : z = seedPoint (List.ofFn xi)
  · subst h; simp [preA]
  · rw [preA, if_neg h]; exact @update_of_ne _ _ (_) _ _ h _ _
variable (N) in
/-- The game after the first step. -/
def oddM : ℝ≥0∞ := mean (unif Long) fun o =>
  odd φ (fun _ => unif Long) (playN strong full G b (opsM N (fun p => call (Sum.inl p)) o) B)
theorem falseA : (mean hostA.ω fun s => odd φ hostA.ν ((playN strong full G b (opsA N) B).via (hostA.answer false s))) =
    oddM N strong full G b B φ := by
  simp only [mean_bind, mean_map]
  refine Eq.trans (congrArg _ (funext fun xi => congrArg _ (funext fun o => ?_))) (mean_const _ _)
  exact congrArg (mean · _) (((standsA false (xi, o)).play strong full G b B).lazy_eq _ _)
theorem hiddenA (P : Prog (Hide.Call MsgA Bytes) (Ask MsgA.Reply) (Option Bytes)) : mean hostA.ω (fun s =>
    mean (lazy hostA.ν (P.via (hostA.answer false s)) fun _ => none) fun a => ind (∃ p ∈ a, hostA.hit s p)) ≤
      .ofReal (1 / 2 ^ 256) := by
  simp only [mean_bind, mean_map]
  rw [mean_comm, mean_putAt (a := 96) (n := 32) (by decide)]
  refine mean_le _ fun o _ => ?_
  have e (xi k) : hostA.answer false (xi, putAt 96 32 o k) = hostA.answer false (0, o) := by
    funext x; cases x with
    | send m => simp only [Still.answer, bytesAt_putAt_of (a := 96) (.inl (by decide) : 0 + 32 ≤ 96 ∨ _),
        bytesAt_putAt_of (a := 96) (.inl (by decide) : 32 + 64 ≤ 96 ∨ _)]
    | ask p => rfl
    | look p => rfl
  simp only [e, UnderK, bytesAt_putAt (a := 96) (n := 32) (by decide)]
  rw [congrArg (mean _) (funext fun k => mean_comm ..), mean_comm]
  refine mean_le _ fun a _ => ?_
  rcases a with _ | p
  · simp
  by_cases h : p.length = 128
  · refine le_trans (mean_mono _ fun k _ => mean_le _ fun xi _ => ind_mono ?_)
      (guess_le (E := fun k : Seed32 => p.take 32 = List.ofFn k) fun k k' e e' => List.ofFn_injective (e.symm.trans e'))
    rintro ⟨_, ⟨⟩, e | e⟩
    · have := length_seedPoint xi; rw [← e] at this; omega
    · exact e.2
  · refine mean_le _ fun k _ => le_trans (mean_mono _ fun xi _ => ind_mono ?_)
      (guess_le (E := fun xi : Seed32 => p = seedPoint (List.ofFn xi)) fun k k' e e' =>
        List.ofFn_injective (List.append_cancel_right (List.append_cancel_right (e.symm.trans e'))))
    rintro ⟨_, ⟨⟩, e | e⟩
    exacts [e, absurd e.1 h]

variable {B}
theorem stepKey {v : Gains} (hv : v.Bounds Sum.isLeft B) (hB : Sends Sum.isLeft B N) :
    Near (odd φ (fun _ => unif Long) (plainGame N strong full G b call B)).toReal (oddM N strong full G b B φ).toReal
      (v.hideX 1 (N + 2) (1 / 2 ^ 256)) (v.hideE 1 (N + 2) (1 / 2 ^ 256)) := by
  have cost (m : Hide.Call MsgA Bytes → Bool) (c : ℕ) (h1 : ∀ x, m (.send x) = false) (h2 : ∀ y, (m (.look y)).toNat ≤ c) :
      Costs m c 0 (opsA N) :=
    ⟨fun y => .ite (.call_zero (h1 _) _) ((Prog.Calls.call _).mono (h2 y)),
      fun y h => by rw [show (opsA N).look y = _ from if_pos h]; exact .call_zero (h1 _) _,
      .call_zero (h1 _) _, fun _ _ _ => .map (.call_zero (h1 _) _), fun _ _ => .call_zero (h1 _) _⟩
  rw [trueA, ← falseA]
  refine hostA.near (resists_play strong full G b (opsA N) (fun _ => rfl) (cost _ 0 (fun _ => rfl) fun _ => le_rfl)
    (cost _ 1 (fun _ => rfl) fun _ => le_rfl) hv hB (by positivity)) (by positivity) (fun w s p => ?_)
    (fun s p h => readA_off true s h) hiddenA φ
  cases w
  · exact fun _ => trivial
  · show NoDraw ((preA s p).elim _ pure)
    cases preA s p
    exacts [fun _ => trivial, trivial]

end Fips204.Derived.Hops
