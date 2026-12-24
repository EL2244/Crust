-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgCoins`.
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgFit
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgHot
import MoulinMajority.Adaptive.Counted.Proof.Code.RunFastEq
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace MoulinMajority.Adaptive.Code.Replay
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Function
open Cost.Data (code)
variable {α β γ : Type} {E : Library} {v u u' : Val} {c c' c'' : Code} {m m' m'' n d d' N M : ℕ}

theorem bit_made : Made 400 fun c => ∀ E (z : Held fp), Ev E z.w (bit z.a) fp c (2 ^ 14) :=
  ⟨_, fun E z => by
    rw [bit_eq, bitF, halfP]; exact Ev.le (ev_fp Ev.wantCode) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance {x : Fp} {a} [h : Ev E v x (sized a) c m] : Ev E v (bit x) fp (.comp bit_made.code c) (m + 2 ^ 14 + 1) :=
  call1 (f := bit) (bit_made.spec E) h
abbrev Signs := ℕ × Fp × Fp × ℕ × (ℕ → Fp)
def tryBits (x : Signs) (i j : ℕ) : Fp := x.2.1 * (x.2.2.1 + x.2.2.2.2 (x.2.2.2.1 + 764 * i + j))
abbrev signs (M : ℕ) : _root_.Cost.Rep Signs := _root_.Cost.both (upto M) (_root_.Cost.both fp (_root_.Cost.both fp (_root_.Cost.both (sized 32) (table fp))))
theorem tryBits_made : Made 700 fun c => ∀ E a b (z : Held (_root_.Cost.both (signs 32) (_root_.Cost.both (sized a) (sized b)))),
    Ev E z.w (tryBits z.a.1 z.a.2.1 z.a.2.2) fp c (2 ^ 14 + 30 * (a + b)) :=
  ⟨_, fun E a b z => by
    have : wd 764 = 11 ∧ wd P = 45 := by decide +kernel
    unfold tryBits; exact Ev.le (ev_fp Ev.wantCode) (by simp only [this]; omega), Sized.out.trans (by decide +kernel)⟩
scoped instance {x i j a b} [h : Ev E v x (signs 32) c m] [h' : Ev E v i (sized a) c' m'] [h'' : Ev E v j (sized b) c'' m''] :
    Ev E v (tryBits x i j) fp (.comp tryBits_made.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + (2 ^ 14 + 30 * (a + b)) + 1) :=
  (h.two (h'.two h'')).comp fun _ ⟨u, _, e₀, g, s, t, e₁, g', g''⟩ => by
    subst e₀; subst e₁; exact tryBits_made.spec E a b ⟨(x, i, j), pair u (pair s t), g, g', g''⟩
abbrev withPairs : _root_.Cost.Rep (Signs × (ℕ → ℕ → Fp)) := _root_.Cost.both (signs 32) (table (table fp))
def gate (x : Signs × (ℕ → ℕ → Fp)) (k : ℕ) : Num Fp :=
  ⟨22, after (676 + 44 * (k % 2)) (tryBits x.1 (k / 2)), after (276 + 22 * (k % 2)) (x.2 (k / 2))⟩
theorem gate_made : Made 3000 fun c => ∀ E (z : Held (_root_.Cost.both withPairs (sized 20))), Ev E z.w (gate z.a.1 z.a.2) number c (2 ^ 22) :=
  ⟨_, fun E z => Ev.le (ev_number (Ev.upto (ev_num 22 6) (by omega)) (fun i => by unfold after; exact Ev.want)
    fun i => by unfold after; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_gate {x k} (h : Ev E v (x, k) (_root_.Cost.both withPairs (sized 20)) c m) :
    Ev E v (gate x k) number (.comp gate_made.code c) (m + 2 ^ 22 + 1) := h.comp fun u e => gate_made.spec E ⟨(x, k), u, e⟩
def test (x : Signs × (ℕ → ℕ → Fp)) (n : ℕ) : Num Fp × ℕ :=
  if n % 15 < 13 then (⟨23, after (46 * min (n % 15) 11) (tryBits x.1 (n / 15)), after (23 * min (n % 15) 11) (x.2 (n / 15))⟩,
    th (.ofNat 13 (n % 15))) else (gate x (2 * (n / 15) + n % 15 - 13), P)
theorem test_made : Made 8000 fun c => ∀ E (z : Held (_root_.Cost.both withPairs (upto 480))),
    Ev E z.w (test z.a.1 z.a.2) (_root_.Cost.both number (sized 64)) c (2 ^ 23) :=
  ⟨_, fun E z => Ev.le (Ev.branch (p := z.a.2 % 15 < 13) Ev.wantCode (fun _ => test_zero) (fun e => by
      rw [test, if_pos e]
      have h1 : Ev E z.w (⟨23, after (46 * min (z.a.2 % 15) 11) (tryBits z.a.1.1 (z.a.2 / 15)),
          after (23 * min (z.a.2 % 15) 11) (z.a.1.2 (z.a.2 / 15))⟩ : Num Fp) number _ _ :=
        ev_number (Ev.upto (ev_num 23 6) (by omega)) (fun i => by unfold after; exact Ev.want) fun i => by unfold after; exact Ev.want
      obtain ⟨e₁, e₂⟩ := (by decide +kernel : ∀ u < 13, th (.ofNat 13 u) = (lit (List.ofFn th)).getD u 0 ∧
        (code ((lit (List.ofFn th)).getD u 0)).size ≤ 64) _ e
      have h2 : Ev E z.w ((lit (List.ofFn th)).getD (z.a.2 % 15) 0) (sized 64) _ _ := Ev.tight Ev.wantCode e₂
      rw [e₁]; exact Ev.want) fun e => by
      rw [test, if_neg e]
      have h1 : Ev E z.w (gate z.a.1 (2 * (z.a.2 / 15) + z.a.2 % 15 - 13)) number _ _ :=
        ev_gate gets
      have h2 : Ev E z.w P (sized 64) _ _ := ev_num P 64 (by decide +kernel)
      exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def noise (x : Signs) (lt : ℕ → Fp) (i : ℕ) : Fp := ∑ u ∈ range 13, (2 : Fp) ^ (31 + min u 11) • lt (15 * i + u) +
    ∑ j ∈ range 124, (2 : Fp) ^ (j % 31) • tryBits x i (552 + j)
theorem noise_made : Made 4000 fun c => ∀ E (z : Held (_root_.Cost.both (signs 32) (_root_.Cost.both (table fp) (sized 20)))),
    Ev E z.w (noise z.a.1 z.a.2.1 z.a.2.2) fp c (2 ^ 25) :=
  ⟨_, fun E z => by unfold noise; exact Ev.le (ev_fp Ev.wantCode) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def tossed : _root_.Cost.Rep (ℕ → Option (ℕ → Fp)) := fun f w => table (maybe (capped 121 fp)) f w ∧ ∀ i, 32 ≤ i → f i = none
theorem chosen_made : Made 2000 fun c => ∀ E (z : Held (_root_.Cost.both (upto 32) (_root_.Cost.both (table fp) (table (capped 121 fp))))),
    Ev E z.w (fun i => if i < z.a.1 then ([2 * i, 2 * i + 1].find? (z.a.2.1 · = 1)).map z.a.2.2 else none) tossed c (2 ^ 16) :=
  ⟨_, fun E z => Ev.le (Ev.as (ev_table (r := maybe (capped 121 fp)) (n := z.a.1) (N := 32) Ev.want (fun i l => by
      have e : ([2 * i.a, 2 * i.a + 1].find? (z.a.2.1 · = 1)).map z.a.2.2 = if z.a.2.1 (2 * i.a) = 1 then some (z.a.2.2 (2 * i.a))
          else if z.a.2.1 (2 * i.a + 1) = 1 then some (z.a.2.2 (2 * i.a + 1)) else none := by
        simp only [List.find?]; split_ifs with a b <;> simp [*]
      have h1 : Ev E (pair z.w i.w) (z.a.2.2 (2 * i.a)) (capped 121 fp) _ _ := Ev.want
      have h2 : Ev E (pair z.w i.w) (z.a.2.2 (2 * i.a + 1)) (capped 121 fp) _ _ := Ev.want
      simp only [if_pos l, e]
      exact Ev.branch (p := z.a.2.1 (2 * i.a) = 1) Ev.wantCode (fun _ => test_zero)
        (fun g => by rw [if_pos g]; exact h1.tag 1 fun _ u => ⟨rfl, u⟩) fun g => by
          rw [if_neg g]
          exact Ev.branch (p := z.a.2.1 (2 * i.a + 1) = 1) Ev.wantCode (fun _ => test_zero)
            (fun g => by rw [if_pos g]; exact h2.tag 1 fun _ u => ⟨rfl, u⟩) fun g => by rw [if_neg g]; exact evNone) fun i l => by rw [if_neg (by omega)]; rfl)
    fun _ u => ⟨u, fun i l => if_neg (by have := z.ok.1.2; omega)⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem all_congr [Zero α] {p q : ℕ → Program Fp α} (h : ∀ i, p i = q i) : all n p = all n q := by rw [funext h]
def tied (a : ℕ → ℕ → Fp) (k : ℕ) (y : Fp) : Program Fp (ℕ → Fp) := maskedOpen true 121 [] fun j => if j = 0 then y else a k (j - 1)
theorem coins_eq (x : Signs) : noiseAndMasks x.1 (tryBits x) =
    (all x.1 fun i => mulShared 320 (fun j => tryBits x i (if 2 * j + 1 < 552 then 2 * j + 1 else 2 * j + 1 + 124))
      fun j => tryBits x i (if 2 * j < 552 then 2 * j else 2 * j + 124)) >>= fun p =>
    (all (15 * x.1) fun n => (test (x, p) n).1.less (test (x, p) n).2).par (all (2 * x.1) fun k => (gate (x, p) k).oneHot) >>= fun a =>
    (revealBits (2 * x.1) fun k => a.1 (15 * (k / 2) + 13 + k % 2)).par (all (2 * x.1) fun k =>
      tied a.2 k (noise x a.1 (k / 2) + (gate (x, p) k).val)) >>= fun y =>
    pure fun i => if i < x.1 then ([2 * i, 2 * i + 1].find? (y.1 · = 1)).map y.2 else none := by
  refine congrArg₂ bind rfl (funext fun p => congrArg₂ bind ?_ (funext fun a => congrArg₂ bind ?_ rfl))
  · refine congrArg₂ Program.par (all_congr fun n => ?_) rfl
    dsimp only [test]; split_ifs <;> rfl
  · refine congrArg₂ Program.par rfl (all_congr fun k => congrArg (maskedOpen (S := Fp) true 121 []) (funext fun j => ?_))
    cases j <;> rfl
theorem Lifted.allUp [Zero α] {p : ℕ → Program Fp α} {r : _root_.Cost.Rep α} [i : Blank r 0] (N : ℕ) (e : M ≤ N) (hN : N < 2 ^ 20) (hn : Ev E v n (upto M) c' m')
    (h : ∀ i : Held (upto N), Lifted E (pair v i.w) (p i.a) r c m d) :
    Lifted E v (MoulinMajority.Adaptive.all n p) (capped N r) (upToBy (.comp c' .fst)
          (.pair (.num 1) (.pair (.pair (.num 1) (.pair (.num 0) (.comp .fst ss))) (.comp .snd ss)))
          (.comp (besideCode c (ap .put fs (.pair sf ss)))
            (.pair (.pair (.pair (.comp .fst ff) sf) (.pair (.comp .fst (.comp .snd ff)) (.comp fs (.comp .snd ff)))) .snd)))
          (M * (m + 350) + m' + 40) (N * d) :=
  (all (by omega) hn fun i => h ⟨i.a, i.w, i.ok.1, i.ok.2.trans e⟩).mono (fun _ _ u => ⟨u.1, fun j l => u.2 j (e.trans l)⟩) le_rfl
    (Nat.mul_le_mul_right d e)
theorem coins_made : Made (2 ^ 18) fun c => ∀ E M (y : Held (signs M)), M ≤ 32 →
    Lifted E y.w (noiseAndMasks y.a.1 (tryBits y.a)) tossed c (M * 2 ^ 30 + 2 ^ 20) (2 ^ 16) := by
  apply Exists.intro; refine ⟨fun E M y hM => ?_, ?_⟩
  · have hK : y.a.1 ≤ M := y.ok.1.2
    obtain ⟨z, e₁, e₂⟩ : ∃ z : Held (signs 32), z.a = y.a ∧ z.w = y.w := ⟨⟨y.a, y.w, ⟨y.ok.1.1, hK.trans hM⟩, y.ok.2⟩, rfl, rfl⟩
    rw [← e₁] at hK ⊢; rw [← e₂, coins_eq]
    exact Lifted.le (Lifted.bind (Lifted.allUp (M := M) 32 hM (by omega) (Ev.le (n := 200) (Ev.upto Ev.wantCode hK) (by decide +kernel)) fun i =>
        Lifted.le (n := 11 * 2 ^ 20) (d' := 320) (Lifted.times (M := 320) (by omega) (ev_fixed 320) fun j _ => Ev.want) (by decide +kernel) le_rfl)
      fun p => Lifted.bind (Lifted.par
        (Lifted.allUp (M := 15 * M) 480 (by omega) (by omega) (Ev.le (n := 200) (Ev.upto Ev.wantCode (by omega)) (by decide +kernel)) fun n =>
          Lifted.le (n := 13 * 2 ^ 21) (d' := 48) (Lifted.less (Ev.comp (e := ((z.a, p.a), n.a))
          (r := _root_.Cost.both withPairs (upto 480)) gets fun w e => test_made.spec E ⟨_, w, e⟩)) (by decide +kernel) le_rfl)
        (Lifted.allUp (M := 2 * M) 64 (by omega) (by omega) (Ev.le (n := 200) (Ev.upto Ev.wantCode (by omega)) (by decide +kernel)) fun k =>
          Lifted.le (n := 99 * 2 ^ 21) (d' := 210) (Lifted.hot (ev_gate gets)) (by decide +kernel) le_rfl))
      fun a => Lifted.bind (Lifted.par (Lifted.le (n := 9 * 2 ^ 16) (d' := 64) (Lifted.good (Ev.upto Ev.wantCode (by omega)) fun k => Ev.want) (by decide +kernel) le_rfl)
        (Lifted.allUp (M := 2 * M) 64 (by omega) (by omega) (Ev.le (n := 200) (Ev.upto Ev.wantCode (by omega)) (by decide +kernel)) fun k =>
          Lifted.le (n := 3 * 2 ^ 24) (d' := 121) (Lifted.keep (s := fp) (f := tied a.a.2 k.a) (by
            have h1 : Ev E (pair (pair (pair z.w p.w) a.w) k.w) (gate (z.a, p.a) k.a) number _ _ := ev_gate gets
            have h2 : Ev E (pair (pair (pair z.w p.w) a.w) k.w) (noise z.a a.a.1 (k.a / 2)) fp _ _ :=
              Ev.comp (e := (z.a, a.a.1, k.a / 2)) (r := _root_.Cost.both (signs 32) (_root_.Cost.both (table fp) (sized 20))) gets
                fun w e => noise_made.spec E ⟨_, w, e⟩
            exact gets) fun y => Lifted.masked (M := 121) (by omega) (ev_fixed 121) fun j _ => by
              simp only [List.map_nil]; exact gets) (by decide +kernel) le_rfl))
      fun y => Lifted.done (Ev.le (n := 9 * 2 ^ 13) (Ev.comp (e := (z.a.1, y.a.1, y.a.2)) (r := _root_.Cost.both (upto 32) (_root_.Cost.both (table fp) (table (capped 121 fp)))) gets
        fun w e => chosen_made.spec E ⟨_, w, e⟩) (by decide +kernel))) (by omega) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Replay
