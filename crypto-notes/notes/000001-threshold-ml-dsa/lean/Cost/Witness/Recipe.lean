import Cost.Proof.Recipe.Top
import Common.KeyOnly.Witness.Echo
/-! # A witness for the counted recipe

The signer `echo` shows its key, opens attempts on a uniform commitment and shows the value of the hash there. Its simulator is a
short program that meets the premise at real numbers. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Ladder.Witness
open Classical Common Common.KeyOnly Common.KeyOnly.Witness Val Cost.Mldsa
open Data (code)

/-- At most `2^64` attempts with one candidate each. -/
def caps : Caps := ⟨2 ^ 64, 1, (Fintype.card High : ℝ)⁻¹⟩
instance replyData : ∀ x, Data (Reply x) | none => inferInstanceAs (Data Instance) | some _ => inferInstanceAs (Data (Option Opened))
instance : Coded (echo caps) where
  call := inferInstanceAs (Data (Option Bytes))
  reply := replyData
  some | none => inferInstanceAs (Nonempty Instance) | some _ => ⟨none⟩
  call_standard := .option .bytes
  reply_standard
    | none => .prod (.prod (.octets 32) (.vector 6 (.vector 5 (.vector 256 (.zmod q (by decide)))))) (.vector _ (.zmod q (by decide)))
    | some _ => .option (.list (.prod (.vector _ (.zmod 16 (by decide))) (.octets 256)))
/-- A program of at most 1,000 symbols simulates it in `2^19` steps a call, at all prices. With it the reductions take under
`2^90` steps for `2^64` calls of up to `2^13` bits, at `2^20` steps for a permutation. -/
def EchoMeets : Prop := let B : Bounds := ⟨2 ^ 19, 0, 2 ^ 18, 1, 0, 1⟩
  (∃ c : Code, c.size ≤ 1000 ∧ ∀ O : Oracles, O.Simulates (echo caps) c B) ∧
  ∀ O : Oracles, O.ρ = 2050 → O.g ≤ 2 ^ 20 → O.recipeSteps B (2 ^ 64) (2 ^ 13) ≤ 2 ^ 90
/-- The premise can fail: a program that returns 0 simulates no such signer, and no pair of programs does so in no steps. -/
def PremiseBites : Prop := ∀ O : Oracles, (∀ B, ¬ O.Simulates (echo caps) (.num 0) B) ∧ ∀ c, ¬ O.Simulates (echo caps) (.pair c c) ⟨0, 0, 2 ^ 18, 1, 0, 1⟩

variable {O : Oracles}
theorem allow (n : ℕ) : caps.Allow n KeyOnly.Witness.one ↔ n < 2 ^ 64 := ⟨fun h => h.1, fun h => (premises_met caps).2.2.2 n h le_rfl le_rfl⟩
theorem pair_made : Made 200 fun c => ∀ E (h : High) (y : Fin 1 → Out) u w, table (sized (wd 16)) h u → table (sized (8 * 256 + 2)) y w →
    Ev E (pair u w) (h, y 0) asCode c 200000 :=
  ⟨_, fun E h y u w p p' => by
    have h1 : Ev E (pair u w) h (table (sized (wd 16))) .fst 1 := ⟨_, _, rfl, p, le_rfl⟩
    have h2 : Ev E (pair u w) (y 0) (sized (8 * 256 + 2)) (ap .get .snd (.num 0)) (1 + (Nat.size 0 + 1) + 1 + 2 * (Nat.size 0 + 1) + 1) :=
      ⟨_, _, rfl, p' 0, le_rfl⟩
    have h3 : Ev E (pair u w) (h, y 0) asCode _ _ := (h1.store.two h2).as fun _ ⟨_, _, e, q, q'⟩ => by subst e q; rw [q'.1]; rfl
    exact h3.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem draw_made : Made 500 fun c => ∀ (O : Oracles) w, Ex O.library 0 O.port w
    (sample (unif High) >>= fun h => (fun y : Fin 1 → Out => (h, y 0)) <$> sample (unif (Fin 1 → Out))) asCode c 400000 :=
  ⟨_, fun O w => by
    have d := (inferInstance : Ex O.library 0 O.port w (sample (unif High)) _ _ _)
    have e (v) := (inferInstance : Ex O.library 0 O.port v (sample (unif (Fin 1 → Out))) _ _ _)
    have := Ex.bind (k := fun h => (fun y : Fin 1 → Out => (h, y 0)) <$> sample (unif (Fin 1 → Out))) (f := fun _ => asCode) (r' := asCode) (e := ⟨rfl⟩) (h := d) (h' := fun h =>
      Ex.mapBy (f := fun y : Fin 1 → Out => (h.a, y 0)) (e (pair w h.w)) fun y => evAfter (k := 5) (c' := .pair (.comp .snd .fst) .snd)
        (pair_made.spec _ h.a y.a h.w y.w h.ok y.ok) rfl)
    exact this.mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- On (key, call, count). The key is shown, or a point is drawn and written while the count is under 2^64. -/
def echoCode : Code := .ite (.comp .fst .snd)
  (.ite (ap .shr (.comp .snd .snd) (.num 64)) (.pair (.pair (.num 0) (.num 0)) (.comp .snd .snd))
    (.comp (.pair (.pair (.pair (.num 1) (.pair .snd (.num 0))) (.pair (.pair (.comp .snd (.comp .fst (.comp .snd .fst))) (.pair .snd (.num 0))) (.num 0)))
      (ap .add (.comp .snd (.comp .snd .fst)) (.num 1))) (.pair .id draw_made.code)))
  (.pair (.pair .fst (.num 0)) (.comp .snd .snd))
instance : Sized echoCode 1000 := ⟨by unfold echoCode; exact Sized.out.trans (by decide +kernel)⟩
def held (x : Option Bytes) : Rep ((Reply x × Writes) × Unit × ℕ) := fun a w => w = pair (code a.1) (num a.2.2) ∧ a.2.2 ≤ 2 ^ 64 ∧
  (code a.1.1).size ≤ 2 ^ 18 ∧ a.1.2.length ≤ 1 ∧ ∀ e ∈ a.1.2, (code e.1).size ≤ 0 + (code x).size ∧ e.2.length ≤ 1
theorem echo_ex (k : Public) (x : Option Bytes) (n : ℕ) (hn : n ≤ 2 ^ 64) : Ex O.library 0 O.port (pair (code k) (pair (code x) (num n)))
    (((echo caps).sim k x ((), n)).via fun ct => O.hash (List.ofFn ct)) (held x) echoCode (2 ^ 19) := by
  have s : n.size ≤ 65 := Nat.size_le.2 (by omega)
  have s' : Nat.size 64 = 7 := by decide +kernel
  cases x with
  | none =>
    have e : Ex O.library 0 O.port (pair (code k) (pair (code (none : Option Bytes)) (num n))) (.ret ((k, []), (), n)) (held none)
      (.pair (.pair .fst (.num 0)) (.comp .snd .snd)) 10 :=
      ⟨Sim.ret ⟨⟨rfl, hn, size_instance k, Nat.zero_le _, nofun⟩, show 1 + (Nat.size 0 + 1) + 1 + 3 + 1 + 0 ≤ 10 by simp⟩⟩
    exact (ex_zero (k := 3) rfl e).mono (fun _ _ => id) (by decide)
  | some m =>
    have test : run O.library (ap .shr (.comp .snd .snd) (.num 64)) (pair (code k) (pair (code (some m)) (num n))) =
      pure (num (n / 2 ^ 64), 3 + (Nat.size 64 + 1) + 1 + (n.size + Nat.size 64 + 1) + 1) := rfl
    change Ex _ _ _ _ (Prog.via _ (if caps.Allow n KeyOnly.Witness.one then _ else _)) _ _ _
    by_cases h : n < 2 ^ 64
    · rw [if_pos ((allow n).2 h)]
      rw [Nat.div_eq_of_lt h] at test
      have := Ex.mapBy (f := fun e : High × Out => (((some [e] : Option Opened), ([(m, [e])] : Writes)), (), n + 1)) (r' := held (some m))
        (draw_made.spec O (pair (code k) (pair (code (some m)) (num n)))) (m' := 200)
        (c' := .pair (.pair (.pair (.num 1) (.pair .snd (.num 0))) (.pair (.pair (.comp .snd (.comp .fst (.comp .snd .fst))) (.pair .snd (.num 0))) (.num 0)))
          (ap .add (.comp .snd (.comp .snd .fst)) (.num 1))) fun z => by
        obtain ⟨e, _, rfl⟩ := z
        have a : (code e.1).size ≤ 10753 := (Small.out _).trans (by decide +kernel)
        have b := out_size e.2
        refine ⟨_, _, rfl, ⟨rfl, h, ?_, le_rfl, fun y hy => ?_⟩, ?_⟩
        · change Nat.size 1 + 1 + ((code e.1).size + (code e.2).size + 1 + (Nat.size 0 + 1) + 1) + 1 ≤ _
          simp only [Nat.size_one, Nat.size_zero]; omega
        · obtain rfl := List.mem_singleton.1 hy
          exact ⟨by change (code m).size ≤ 0 + (_ + (code m).size + 1); omega, le_rfl⟩
        · simp only [Val.fst, Val.snd, Val.nat, Nat.size_one, Nat.size_zero]; omega
      exact (ex_pos (k := 3) rfl (show pair (num 1) (code m) ≠ num 0 from nofun) (ex_zero test this)).mono (fun _ _ => id) (by omega)
    · rw [if_neg fun u => h ((allow n).1 u)]
      have e : Ex O.library 0 O.port (pair (code k) (pair (code (some m)) (num n))) (.ret ((none, []), (), n)) (held (some m))
        (.pair (.pair (.num 0) (.num 0)) (.comp .snd .snd)) 10 := ⟨Sim.ret ⟨⟨rfl, hn, show 1 ≤ 2 ^ 18 by decide, Nat.zero_le _, nofun⟩,
          show Nat.size 0 + 1 + (Nat.size 0 + 1) + 1 + 3 + 1 + 0 ≤ 10 by simp⟩⟩
      exact (ex_pos (k := 3) rfl (show pair (num 1) (code m) ≠ num 0 from nofun)
        (ex_pos test (fun e => h ((Nat.div_eq_zero_iff_lt (by positivity)).1 (num.inj e))) e)).mono (fun _ _ => id) (by omega)
theorem echoMeets : EchoMeets := by
  refine ⟨⟨echoCode, Sized.out, fun O => ⟨fun v => ((), v.nat), fun v => ∃ n ≤ 2 ^ 64, v = num n, ⟨0, by decide, rfl⟩, rfl, ?_⟩⟩,
    fun O hρ hg => ?_⟩
  · rintro k x _ ⟨n, hn, rfl⟩
    have h := (echo_ex (O := O) k x n hn).out
    refine ⟨link_eq (R' := O.R) _ _ ▸ open_of_sim h, Ends.mono ?_ (h.ends (grounded O) 0), ?_⟩
    · rintro z j ⟨a, g, ⟨⟨e, p⟩, q⟩, q'⟩
      exact ⟨by change _ ≤ 2 ^ 19 + 0 * _; omega, by rw [e]; exact ⟨⟨_, p.1, rfl⟩, a.1.1, a.1.2, rfl, p.2⟩⟩
    · rw [result_eq, Functor.map_map]
      refine same_of_sim h _ fun a y g ⟨⟨e, _⟩, _⟩ => ?_
      have : Faithful (Reply x) := (Coded.reply_standard (F := echo caps) x).faithful
      have : Nonempty (Reply x) := Coded.some (F := echo caps) x
      rw [e]; exact Prod.ext (decode_faithful (α := Reply x × Writes) a.1) rfl
  · have a : O.toll (0 + 2 ^ 13 + 2 ^ 14) ≤ 24 * 2 ^ 20 := by unfold Oracles.toll; rw [hρ]; norm_num; omega
    have b : O.toll (2 ^ 13 + 2 ^ 14) ≤ 24 * 2 ^ 20 := by simpa using a
    simp only [Oracles.recipeSteps]; omega
theorem premiseBites : PremiseBites := fun O => by
  refine ⟨fun B ⟨_, _, h0, _, h⟩ => ?_, fun c ⟨_, _, h0, _, h⟩ => ?_⟩
  · obtain ⟨-, -, y, l, e, -⟩ := (h ((0, 0), 0) none _ h0).2.1
    exact nomatch e
  · have H := ends_bind.1 (h ((0, 0), 0) none _ h0).2.1
    obtain ⟨r, k, -, H⟩ := Ends.some O.library (fun x => ⟨Classical.arbitrary _, O.reply_fits x _⟩) _ H
    obtain ⟨r', k', -, H⟩ := Ends.some O.library (fun x => ⟨Classical.arbitrary _, O.reply_fits x _⟩) _ (ends_bind.1 H)
    exact absurd (show r.2 + r'.2 + 1 + k' ≤ 0 + 0 * _ from H.1) (by omega)
end Cost.Ladder.Witness
