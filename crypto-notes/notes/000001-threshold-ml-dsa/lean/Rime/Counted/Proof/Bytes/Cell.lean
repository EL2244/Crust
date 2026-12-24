import Cost.Proof.StepPick
import Rime.Counted.Proof.Bytes.Ask
import Rime.Counted.Proof.Bytes.Key
import Rime.Counted.Proof.Bytes.Read
open Cost Rime.Counted.Witness Rime.Encoding
noncomputable section
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Rime.Counted.Strings
open Classical Function Cost.Val Rime.Keygen
open Rime
open Common (Bytes Prog)
open Cost.Data (code)
variable {β : Type} {x : Caps} {E : Library} {θ : Ghost x} {φ t : Fees} {v k : Val} {c c' d : Code} {a j m n s : ℕ} {f : Encoding.Stream → β} {r : _root_.Cost.Rep β}

theorem bits_ex (K : Gives E v k c m) (D : Gives E v (num (8 * n)) d j) (hk : k.size ≤ s) (hn : n < 2 ^ 16) (ha : s + 21 ≤ a) {m' : ℕ}
    (H : ∀ o N, Shows n o N → Ev E (pair v (num N)) N (sized (8 * n + 2)) .snd 1 → Ev E (pair v (num N)) (f o) r c' m') :
    Ex E 0 (piecePort θ a t) v (f <$> readStr x (.bits k n)) r (askThen (.pair (.num 1) (.pair c d)) c')
      (m + j + s + (n / 136 + 2) * t.cell + t.bit * s + m' + 40) := by
  have : (8 * n).size ≤ 19 := Nat.size_le.2 (by omega)
  refine (read_ex (p := .bits k n) (s := s + 21) (g := (n / 136 + 2) * t.cell + t.bit * s) (((ev_num 1 2).two (K.two D)).as ?_) ha ?_
    fun o N g u => H o N g (ev_snd (sized_num.2 ⟨rfl, u⟩))).mono (fun _ _ => id) (by omega)
  · rintro _ ⟨_, _, rfl, u, _, _, rfl, rfl, rfl⟩
    exact ⟨by rw [u.1]; rfl, by simp only [pieceAt, Val.size]; omega, hn⟩
  · change (8 * n / 1088 + 2) * t.cell + t.bit * k.size ≤ _
    rw [show 8 * n / 1088 = n / 136 by omega]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _
abbrev Reads (E : Library) (n : ℕ) (f : Encoding.Stream → β) (r : _root_.Cost.Rep β) (c : Code) (m : ℕ) : Prop :=
  ∀ v o N, Shows n o N → Ev E (pair v (num N)) N (sized (8 * n + 2)) .snd 1 → Ev E (pair v (num N)) (f o) r c m
theorem r32 : Reads E 64 (·.cut 0 32) exact c32 3000 := fun _ _ _ g P => (head_ev (M := 32) P g (by decide) le_rfl).le (by decide)
theorem r48 : Reads E 64 (·.cut 0 48) exact c48 3000 := fun _ _ _ g P => (head_ev (M := 48) P g (by decide) le_rfl).le (by decide)
theorem r64 : Reads E 64 (·.cut 0 64) exact c64 3000 := fun _ _ _ g P => (head_ev (M := 64) P g (by decide) le_rfl).le (by decide)
theorem rTwo : Reads E 64 (fun o => (o.cut 0 32, o.cut 32 32)) exact (.pair c32 (someBytes 32 32 .snd)) 4000 := fun _ _ _ g P =>
  (Ev.pairs (head_ev (M := 32) P g (by decide) le_rfl) (some_ev P g le_rfl)).le (by decide)
theorem tagged (j : ℕ) (hj : j < 4) : Gives E v (pair (num j) v) (.pair (.num j) .id) 5 :=
  ⟨_, _, rfl, rfl, by have := Nat.size_le.2 (show j < 2 ^ 2 from hj); omega⟩
theorem tagged_size {j : ℕ} (hj : j < 4) (h : v.size ≤ s) : (pair (num j) v).size ≤ s + 4 := by
  have := Nat.size_le.2 (show j < 2 ^ 2 from hj); simp only [Val.size]; omega
theorem short_ex {p : Piece} (ha : 2 ^ 24 ≤ a) (hs : v.size ≤ 2 ^ 15) (e : p = .bits (pair (num 0) v) 64) (H : Reads E 64 f r c m) :
    Ex E 0 (piecePort θ a t) v (f <$> readStr x p) r (askThen (.pair (.num 1) (.pair (.pair (.num 0) .id) (.num 512))) c)
      (m + 2 * t.cell + 32772 * t.bit + 33000) :=
  e ▸ (bits_ex (tagged 0 (by decide)) (j := 11) ⟨_, _, rfl, rfl, by decide⟩ (tagged_size (by decide) hs) (by decide) (by omega) (H v)).mono
    (fun _ _ => id) (by omega)
theorem box_ex (h : x.ρ ∈ Rime.rows) (ha : 2 ^ 24 ≤ a) (hs : v.size ≤ 2 ^ 15) :
    Ex E 0 (piecePort θ a t) v ((·.cut 0 (32 * x.G.width)) <$> readStr x (.bits (pair (num 0) v) (32 * x.G.width))) exact
      (askThen (.pair (.num 1) (.pair (.pair (.num 0) .id) (konst (8 * (32 * x.G.width))))) (headBytes (32 * x.G.width) .snd))
      (5 * t.cell + 32772 * t.bit + 50000) := by
  have := reach_ge h
  have := Nat.mul_le_mul_right t.cell (show 32 * x.G.width / 136 + 2 ≤ 5 by omega)
  exact (bits_ex (tagged 0 (by decide)) (j := 13) ⟨_, _, rfl, rfl, size_lt.2 (by omega)⟩ (tagged_size (by decide) hs) (by omega) (by omega)
    fun o N g P => (head_ev (M := 480) P g le_rfl (by omega)).le (n := 16000) (by omega)).mono (fun _ _ => id) (by omega)

theorem use_size (u : Use) (h : UseFits u) : (code u).size ≤ 560 := by
  have one (i : ℕ) (l : Dig) (e : i < 16) : (pair (num i) (code l)).size ≤ 560 := by
    have := Nat.size_le.2 (show i < 2 ^ 4 from e); simp only [Val.size, b_size]; omega
  have two (i c : ℕ) (l : Dig) (e : i < 2) (e' : c < 2 ^ 32) : (pair (num i) (pair (num c) (code l))).size ≤ 560 := by
    have := Nat.size_le.2 (show i < 2 ^ 1 from e); have := Nat.size_le.2 e'; simp only [Val.size, b_size]; omega
  cases u with
  | id c l => exact two 0 c l (by decide) h
  | mask c l => exact two 1 c l (by decide) (lt_trans h (by decide))
  | tag => exact h.elim
  | _ l => exact one _ l (Nat.le_of_ble_eq_true rfl)
abbrev lenCode (d : Code) : Code :=
  .comp (pick .fst [.num 512, .num 107712, .num 348160, .num 384, .num 256, .num 10240, .num 348160, .num 122880, .num 348160, .num 640] 0) d
theorem len_ev (u : Use) (e : run E d v = pure (code u, j)) : Gives E v (num (8 * useLen u)) (lenCode d) (j + 230) := by
  refine (evAfter (n := 229) ?_ e).le (by omega)
  cases u <;> exact Ev.le (Ev.pick (m := 1) (n := 20) rfl rfl ⟨_, _, rfl, rfl, by decide⟩) (by dsimp only; decide)
theorem use_ex {u : Use} {i : ℕ} (hi : i < 4) (ha : 2 ^ 24 ≤ a) (hs : v.size ≤ 896) (e : run E d v = pure (code u, j)) :
    Ex E 0 (piecePort θ a t) v ((useRead · u) <$> readStr x (.bits (pair (num i) v) (useLen u))) exact
      (askThen (.pair (.num 1) (.pair (.pair (.num i) .id) (lenCode d))) (.comp use_at.code (.pair (.comp d .fst) .snd)))
      ((useLen u / 136 + 2) * t.cell + 900 * t.bit + blocks u * 37000 + 2 * j + 1230) := by
  refine (bits_ex (tagged i hi) (len_ev u e) (tagged_size hi hs) (by cases u <;> simp only [useLen, blocks] <;> decide) (by omega)
    (m' := blocks u * 37000 + (1 + j + 1 + 1 + 1) + 1) fun o N g P => evAfter (use_at.spec E u o N g ?_) ?_).mono (fun _ _ => id) (by omega)
  · obtain ⟨_, _, q, p, -⟩ := P.out
    cases q; exact (sized_num.1 p).2
  · simp only [run]; change ((run E d v).bind _).bind _ = _; rw [e]; rfl
theorem use_pays {α : Type} {p : Own x α} {r : _root_.Cost.Rep α} {u : Use} {J} (P : Pays φ t) (h : Ex E 0 J v p r c n)
    (e : n ≤ (useLen u / 136 + 2) * t.cell + 900 * t.bit + blocks u * 37000 + 3000) : ∃ n, Ex E 0 J v p r c n ∧ n + 100 ≤ blocks u * φ.cell := by
  refine ⟨n, h, ?_⟩
  have := P.cell
  unfold cellWork at this
  cases u <;> simp only [useLen, blocks] at * <;> omega

theorem shown_ev {i s₁ s₂ s₃ j₁ j₂ j₃ : ℕ} {c₁ c₂ c₃ : Code} {g : Dig} {y : Bytes} (h₁ : Ev E v g (sized s₁) c₁ j₁) (h₂ : Ev E v m (sized s₂) c₂ j₂)
    (h₃ : Ev E v y (sized s₃) c₃ j₃) (e : s₂ + s₃ ≤ 36000 := by decide +kernel) (hi : i < 16 := by decide) :
    Ev E v (.long (shownKey i g m y)) (holds θ 36864) (.pair (.num 3) (.pair (.num 0) (.pair (.num i) (.pair c₁ (.pair c₂ c₃)))))
      (j₁ + j₂ + j₃ + 14) := by
  refine (((ev_num 3 3).two ((ev_num 0 1).two ((ev_num i 5 (size_lt.2 hi)).two (h₁.two (h₂.two h₃))))).as ?_).le (by omega)
  rintro _ ⟨_, _, rfl, ⟨rfl, -⟩, _, _, rfl, ⟨rfl, -⟩, _, _, rfl, ⟨rfl, p⟩, _, _, rfl, ⟨rfl, -⟩, _, _, rfl, ⟨rfl, p₂⟩, rfl, p₃⟩
  refine ⟨rfl, ?_, trivial⟩
  change 1 + ((code i).size + ((code g).size + ((code m).size + (code y).size + 1) + 1) + 1) + 1 ≤ _
  rw [b_size]; simp only at p p₂ p₃; omega
theorem long_ex (h : x.ρ ∈ Rime.rows) (K : Ev E v (.long k) (holds θ 36864) c m) (ha : 2 ^ 24 ≤ a) {m' : ℕ}
    (H : ∀ o N, Shows x.L o N → Ev E (pair v (num N)) N (sized 5136002) .snd 1 → Ev E (pair v (num N)) (f o) r c' m') :
    Ex E 0 (piecePort θ a t) v (f <$> readStr x (.long k)) r (askThen c c') (m + m' + t.big + 36864 * t.bit + 37000) := by
  obtain ⟨_, _, -, ⟨-, l, -⟩, -⟩ := K.out
  have := reach_le x h
  exact (read_ex (g := t.big + t.bit * 36864) K (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _) fun o N g u =>
    H o N g (ev_snd (sized_num.2 ⟨rfl, by change _ < 8 * x.L + 2 at u; omega⟩))).mono (fun _ _ => id) (by omega)
theorem cell_at (h : x.ρ ∈ Rime.rows) : Made 60000 fun k => ∀ E (φ t : Fees) θ a (c : Cell x.G), Pays φ t → 2 ^ 24 ≤ a →
    (lowPort θ φ).call (.inr c) (.inl (pair (num 1) (code c))) →
    ∃ n, Ex E 0 (piecePort θ a t) (code c) (cellWay x c) exact k n ∧ n + 100 ≤ cellFee φ c := by
  obtain ⟨s₁, s₂, s₃, s₄⟩ := read_sizes h
  have := reach_ge h
  have : Known (8 * (32 * x.G.width)) 13 := .of 12 (by omega)
  apply Exists.intro (pick .fst [pick (.comp .fst (.comp .snd .snd)) [_, _, _, _] 0,
    pick (.comp .fst (.comp .snd (.comp .snd .snd))) [_, _, _, _, _] 0,
    pick (.comp .fst (.comp .snd .snd)) [_, _, _, _] 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] 0)
  refine ⟨fun E φ t θ a c P ha ⟨_, hs, hc⟩ => ?_, ?_⟩
  · obtain ⟨l₁, -, -, -, hL, -⟩ := reach_ge h
    have hn := (row_small h).1
    have := hasParty h
    have ⟨p₁, ⟨p₂, _⟩, p₃, p₄⟩ := P
    unfold lightWork heavyWork cellWork bitWork at *
    have : glue 5 258 ≤ 50000 ∧ glue 5 514 ≤ 90000 ∧ glue 10 258 ≤ 170000 := by unfold glue; decide +kernel
    cases c with
    | seed i u => cases u with
      | host => exact ⟨_, Ex.pick (k := 0) (m := 1) rfl rfl (Ex.pick (k := 0) (m := 5) rfl rfl (short_ex ha hs rfl r32)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
      | run => exact ⟨_, Ex.pick (k := 0) (m := 1) rfl rfl (Ex.pick (k := 1) (m := 5) rfl rfl (short_ex ha hs rfl r64)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
      | mac => exact ⟨_, Ex.pick (k := 0) (m := 1) rfl rfl (Ex.pick (k := 2) (m := 5) rfl rfl (short_ex ha hs rfl r64)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
      | box => exact ⟨_, Ex.pick (k := 0) (m := 1) rfl rfl (Ex.pick (k := 3) (m := 5) rfl rfl (box_ex h ha hs)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | draw _ _ u => cases u with
      | nonce => exact ⟨_, Ex.pick (k := 1) (m := 1) rfl rfl (Ex.pick (k := 0) (m := 7) rfl rfl (short_ex ha hs rfl r32)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
      | role => exact ⟨_, Ex.pick (k := 1) (m := 1) rfl rfl (Ex.pick (k := 1) (m := 7) rfl rfl (short_ex ha hs rfl r64)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
      | kem => exact ⟨_, Ex.pick (k := 1) (m := 1) rfl rfl (Ex.pick (k := 2) (m := 7) rfl rfl (short_ex ha hs rfl r64)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
      | sig => exact ⟨_, Ex.pick (k := 1) (m := 1) rfl rfl (Ex.pick (k := 3) (m := 7) rfl rfl (short_ex ha hs rfl r32)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
      | m => exact ⟨_, Ex.pick (k := 1) (m := 1) rfl rfl (Ex.pick (k := 4) (m := 7) rfl rfl (short_ex ha hs rfl r32)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | deal _ u => cases u with
      | coin => exact ⟨_, Ex.pick (k := 2) (m := 1) rfl rfl (Ex.pick (k := 0) (m := 5) rfl rfl (short_ex ha hs rfl r32)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
      | root => exact ⟨_, Ex.pick (k := 2) (m := 1) rfl rfl (Ex.pick (k := 1) (m := 5) rfl rfl (short_ex ha hs rfl r32)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
      | seed => exact ⟨_, Ex.pick (k := 2) (m := 1) rfl rfl (Ex.pick (k := 2) (m := 5) rfl rfl (short_ex ha hs rfl r32)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
      | opening => exact ⟨_, Ex.pick (k := 2) (m := 1) rfl rfl (Ex.pick (k := 3) (m := 5) rfl rfl (short_ex ha hs rfl r48)), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | kem => exact ⟨_, Ex.pick (k := 3) (m := 1) rfl rfl (short_ex ha hs rfl r64), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | enc => exact ⟨_, Ex.pick (k := 4) (m := 1) rfl rfl (short_ex ha hs rfl r32), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | root => exact ⟨_, Ex.pick (k := 5) (m := 1) rfl rfl (short_ex ha hs rfl r32), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | si => exact ⟨_, Ex.pick (k := 6) (m := 1) rfl rfl (short_ex ha hs rfl r48), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | coin => exact ⟨_, Ex.pick (k := 7) (m := 1) rfl rfl (short_ex ha hs rfl r32), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | rootKey => exact ⟨_, Ex.pick (k := 8) (m := 1) rfl rfl (short_ex ha hs rfl rTwo), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | pair => exact ⟨_, Ex.pick (k := 9) (m := 1) rfl rfl (short_ex ha hs rfl r64), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | give => exact ⟨_, Ex.pick (k := 12) (m := 1) rfl rfl (short_ex ha hs rfl r64), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | pairKey => exact ⟨_, Ex.pick (k := 13) (m := 1) rfl rfl (short_ex ha hs rfl r32), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | sigma => exact ⟨_, Ex.pick (k := 21) (m := 1) rfl rfl (short_ex ha hs rfl r64), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | key => exact ⟨_, Ex.pick (k := 22) (m := 1) rfl rfl (short_ex ha hs rfl r32), by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | coinDig s =>
      change ∃ n, Ex E 0 _ (pair (num 10) (code s)) _ _ _ n ∧ _
      exact ⟨_, Ex.pick (k := 10) (m := 1) rfl rfl (long_ex h (shown_ev inferInstance inferInstance inferInstance) ha fun o N g P =>
        head_ev (m := 64) (M := 64) P g (by omega) le_rfl),
        by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | rho s t =>
      have := hasFun t (N := 5) hn
      change ∃ n, Ex E 0 _ (pair (num 11) (pair (code s) (code t))) _ _ _ n ∧ _
      exact ⟨_, Ex.pick (k := 11) (m := 1) rfl rfl (long_ex h (shown_ev inferInstance inferInstance inferInstance) ha fun o N g P =>
        two_ev (a := 32) (m := 64) P g (by omega) le_rfl (by omega)),
        by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | dealt s t u r =>
      change Val.size (pair (num 14) (pair (code s) (pair (code t) (pair (code u) (code r))))) ≤ _ at hs; simp only [Val.size] at hs
      have := hasAll s (a := 2 ^ 15) (by omega)
      have := hasList r (k := 10) hc
      change ∃ n, Ex E 0 _ (pair (num 14) (pair (code s) (pair (code t) (pair (code u) (code r))))) _ _ _ n ∧ _
      exact ⟨_, Ex.pick (k := 14) (m := 1) rfl rfl (long_ex h (shown_ev inferInstance inferInstance inferInstance) ha fun o N g P =>
        head_ev (m := 64) (M := 64) P g (by omega) le_rfl),
        by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | pieceKey s t =>
      change Val.size (pair (num 15) (pair (code s) (code t))) ≤ _ at hs; simp only [Val.size] at hs
      have := hasAll s (a := 2 ^ 15) (by omega)
      change ∃ n, Ex E 0 _ (pair (num 15) (pair (code s) (code t))) _ _ _ n ∧ _
      exact ⟨_, Ex.pick (k := 15) (m := 1) rfl rfl (long_ex h (shown_ev inferInstance inferInstance inferInstance) ha fun o N g P =>
        head_ev (m := 32) (M := 32) P g (by omega) le_rfl),
        by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | toss s t =>
      have := hasFun s (N := 5) hn
      have := hasFun t (N := 5) hn
      change ∃ n, Ex E 0 _ (pair (num 18) (pair (code s) (code t))) _ _ _ n ∧ _
      exact ⟨_, Ex.pick (k := 18) (m := 1) rfl rfl (long_ex h (shown_ev inferInstance inferInstance inferInstance) ha fun o N g P =>
        two_ev (a := 32) (m := 64) P g (by omega) le_rfl (by omega)),
        by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | pad s t u =>
      change ∃ n, Ex E 0 _ (pair (num 19) (pair (code s) (pair (code t) (code u)))) _ _ _ n ∧ _
      exact ⟨_, Ex.pick (k := 19) (m := 1) rfl rfl (long_ex h (shown_ev inferInstance inferInstance inferInstance) ha fun o N g P =>
        images_ev h (c := .comp .fst (.comp .snd (.comp .snd .fst))) P g hL t rfl),
        by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | image s t =>
      change ∃ n, Ex E 0 _ (pair (num 20) (pair (code s) (code t))) _ _ _ n ∧ _
      exact ⟨_, Ex.pick (k := 20) (m := 1) rfl rfl (long_ex h (shown_ev inferInstance inferInstance inferInstance) ha fun o N g P =>
        Ev.pairs (head_ev (m := 64) (M := 64) P g (by omega) le_rfl) (images_ev h (c := .comp .snd (.comp .snd .fst)) P g hL t rfl)),
        by simp +ground only [cellFee, Shown, if_true, if_false, wd_eq]; omega⟩
    | own i u =>
      have := use_size u hc; have := (hasParty h i).out.2
      have s : (code (Cell.own i u : Cell x.G)).size ≤ 896 := by
        change Val.size (pair (num 16) (pair (code i) (code u))) ≤ _; simp +ground only [Val.size]; omega
      exact use_pays P (Ex.pick (k := 16) (m := 1) rfl rfl (use_ex (i := 0) (d := .comp .snd .snd) (j := 3) (by decide) ha s rfl))
        (by simp +ground only; omega)
    | both i j u =>
      have := use_size u hc; have := (hasParty h i).out.2; have := (hasParty h j).out.2
      have s : (code (Cell.both i j u : Cell x.G)).size ≤ 896 := by
        change Val.size (pair (num 17) (pair (code i) (pair (code j) (code u)))) ≤ _; simp +ground only [Val.size]; omega
      exact use_pays P (Ex.pick (k := 17) (m := 1) rfl rfl (use_ex (i := 0) (d := .comp .snd (.comp .snd .snd)) (j := 5) (by decide) ha s rfl))
        (by simp +ground only; omega)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Strings
