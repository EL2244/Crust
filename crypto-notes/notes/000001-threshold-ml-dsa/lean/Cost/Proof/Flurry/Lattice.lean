import Cost.Proof.Flurry.Replies
/-! # The lattice solvers: the set-up over the steps of a simulator -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Circuit Shape
open Cost.Range (signCode signFee toll_times ends_of)
open Cost.Nilas (ex_then writes_mono)
variable {F : Form} {σ υ α' : Type} [hF : Fine F]

abbrev price (g : ℕ) : ℕ := 4 * g + 2 ^ 17
theorem toll_price (g n : ℕ) : toll g (n + 2) + 3 * n + 13522 ≤ toll (price g) (n + 2) := by
  unfold toll
  have : n < 1088 * ((n + 2) / 1088 + 1) := by omega
  generalize (n + 2) / 1088 = k at *
  nlinarith
theorem table_look {g n : ℕ} {K : Kept F.G} {v : Val} (h : Tabled n K v) (y : Bytes) : Ex lib 0 (wire (Plain F.G) g (long g)) (pair (code y) v) (readH (toH F.G) y K)
    (sized 2050) tableH (toll (price g) ((code y).size + 2) - 22) := (tableH_ex h y).mono (fun _ _ => id) (by have := toll_price g (code y).size; omega)
theorem up_parties (v : Val) : Up lib v F.N 128 (.num F.N) 9 :=
  ⟨⟨_, _, rfl, ⟨rfl, (parties (F := F)).2⟩, Nat.succ_le_succ (Nat.size_le.2 ((parties (F := F)).2.trans_lt (by decide)))⟩⟩
instance : Sized (.num F.N) 9 := ⟨Nat.succ_le_succ (Nat.size_le.2 ((parties (F := F)).2.trans_lt (by decide)))⟩
/-- The first parts of a table of pairs, as a code and as a table. -/
theorem firsts_made : Made 300 fun c => ∀ (β γ : Type) [Data β] (r : Rep (β × γ)) b, (∀ y w, r y w → sized b y.1 w.fst) → ∀ (f : Party F.G → β × γ) w, table r f w →
    Ev lib w (fun i => (f i).1) (fun x z => sized (F.N * (b + 1) + 1) x z.fst ∧ table (sized b) x z.snd) c 30000 := by
  apply Exists.intro
  refine ⟨fun β γ _ r b hr f w h => ?_, ?_⟩
  · have a : Ev lib w (fun i => (f i).1) (table (sized b)) _ _ := evTable (N := 128) (hn := up_parties w) (s := fun _ => sized b) (f := fun i => (f i).1)
      (h := fun i => (Short.ev_at (Short.ev_fst h) (ev_snd i.ok)).comp (c' := .fst) (m' := 1) fun z u => ⟨_, _, rfl, hr _ _ u, le_rfl⟩)
    refine (a.keep fun u p => ((((ev_snd p).store (hn := up_parties _)).two (ev_snd p)).as ?_)).le (by decide +kernel)
    rintro _ ⟨_, _, rfl, rfl, e⟩
    exact ⟨⟨rfl, Nilas.size_fn fun i => (p i).1 ▸ (p i).2⟩, e⟩
  · exact Sized.out.trans (by decide +kernel)
theorem zeros_made : Made 400 fun c => ∀ v, Ev lib v (0 : Party F.G → PairKey) (table asCode) c 50000 := by
  have s : (code (0 : PairKey)).size ≤ 258 := (Cost.Small.out _).trans (by decide +kernel)
  have : Sized (quote (code (0 : PairKey))) 258 := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun v => (evTable (N := 128) (hn := up_parties v) (s := fun _ => asCode) (f := fun _ : Party F.G => (0 : PairKey))
    (h := fun i => ⟨_, _, run_quote lib _ (code (0 : PairKey)), rfl, s⟩)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- The value at place `k` from the end of a left-nested tuple. -/
def nth' : ℕ → Code | 0 => .id | 1 => .snd | k + 2 => .comp (nth' (k + 1)) .fst
/-- The call of `G` for a pair key. -/
abbrev keyFee (g : ℕ) : ℕ := hashFee g 1000 + 100
omit hF in
theorem keyFee_le (g W : ℕ) : keyFee g ≤ toll g (4 * W + 2 ^ 21) + 2 ^ 17 := by
  have : 146 * g ≤ toll g (4 * W + 2 ^ 21) := by unfold toll; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have : toll g (1000 + 2 ^ 10) = g * 3 := rfl
  unfold keyFee hashFee; omega
def moveFee (F : Form) (g t W φ : ℕ) : ℕ := frontFee F.N W (price g) (stepFee F.N W (hashFee g) (φ + (2 * F.N + 4) * hashFee g (2 * big W) + 2 ^ 8 * (F.N + 1) * big W)
  (hashFee g (2 * big W) + 2 ^ 5 * big W) - 2 ^ 10 + 80) (signFee (price g) F.L (big W + 2 ^ 12) + 100) (t + 100 + keyFee g) + 50
omit hF in
theorem move_sum (N t W φ T H T₂ T₃ P P' X K : ℕ) (hφ : φ ≤ 2 ^ 45) (hN : N ≤ 128) (h : H ≤ 3 * T + 128 * W + 2 ^ 26) (h₂ : T₂ ≤ 4 * T + 2 ^ 8 * W + 2 ^ 27)
    (h₃ : T₃ ≤ 4 * T + 2 ^ 8 * W + 2 ^ 27) (hP : P ≤ P') (hK : K ≤ T + 2 ^ 17) :
    2 * (φ + (2 * N + 4) * H + 2 ^ 8 * (N + 1) * (2 * W + 2 ^ 19) + N * (H + 2 ^ 5 * (2 * W + 2 ^ 19)) + (4 * N + 16) * H + 2 ^ 34 + 2 ^ 10 * (N + 1) * (2 * W + 2 ^ 19) - 2 ^ 10 + 80) +
      (P + 2 ^ 29 + 4 * T₃ + 2 ^ 4 * (2 * W + 2 ^ 19 + 2 ^ 12) + 100) + N * (t + 100 + K + 2 ^ 30 + 8 * T₂ + 2 ^ 8 * (2 * W + 2 ^ 19)) + 2 ^ 20 + 50 ≤
      2 ^ 46 + 2 ^ 43 + (P' + 2 ^ 31 + X) + (N + 2) * (2 * t + 2 ^ 7 * T + 2 ^ 14 * W) := by
  have n₁ := Nat.mul_le_mul_left N h; have n₃ := Nat.mul_le_mul_left N h₂; have n₄ := Nat.mul_le_mul_left N hK
  rw [show N * (T + 2 ^ 17) = N * T + 2 ^ 17 * N by ring] at n₄
  rw [show N * (3 * T + 128 * W + 2 ^ 26) = 3 * (N * T) + 128 * (N * W) + 2 ^ 26 * N by ring] at n₁
  rw [show N * (4 * T + 2 ^ 8 * W + 2 ^ 27) = 4 * (N * T) + 2 ^ 8 * (N * W) + 2 ^ 27 * N by ring] at n₃
  rw [show (2 * N + 4) * H = 2 * (N * H) + 4 * H by ring, show (4 * N + 16) * H = 4 * (N * H) + 16 * H by ring,
    show 2 ^ 8 * (N + 1) * (2 * W + 2 ^ 19) = 2 ^ 9 * (N * W) + 2 ^ 27 * N + 2 ^ 9 * W + 2 ^ 27 by ring,
    show 2 ^ 10 * (N + 1) * (2 * W + 2 ^ 19) = 2 ^ 11 * (N * W) + 2 ^ 29 * N + 2 ^ 11 * W + 2 ^ 29 by ring,
    show N * (H + 2 ^ 5 * (2 * W + 2 ^ 19)) = N * H + 2 ^ 6 * (N * W) + 2 ^ 24 * N by ring,
    show N * (t + 100 + K + 2 ^ 30 + 8 * T₂ + 2 ^ 8 * (2 * W + 2 ^ 19)) = N * t + N * K + (100 + 2 ^ 30 + 2 ^ 27) * N + 8 * (N * T₂) + 2 ^ 9 * (N * W) by ring,
    show (N + 2) * (2 * t + 2 ^ 7 * T + 2 ^ 14 * W) = 2 * (N * t) + 2 ^ 7 * (N * T) + 2 ^ 14 * (N * W) + 4 * t + 2 ^ 8 * T + 2 ^ 15 * W by ring]
  omega
omit hF in
theorem move_le (g t W φ : ℕ) (hφ : φ ≤ 2 ^ 45) (hN : F.N ≤ 128) : moveFee F g t W φ ≤ 2 ^ 46 + 2 ^ 43 + (F.L * (2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13)) + 2 ^ 31 + 2 ^ 7 * toll g (2 ^ 17)) +
    (F.N + 2) * (2 * t + 2 ^ 7 * toll g (4 * W + 2 ^ 21) + 2 ^ 14 * W) := by
  have a := toll_times 4 (2 ^ 17) g (2 ^ 13); have b := toll_times 4 (2 ^ 17) g (2 * W + 2 ^ 19 + 2 ^ 12 + 2 ^ 15); have c := toll_times 4 (2 ^ 17) g (2 * W + 2 ^ 19 + 2 ^ 15)
  have d := toll_mono g (show 2 * W + 2 ^ 19 + 2 ^ 12 + 2 ^ 15 ≤ 4 * W + 2 ^ 21 by omega); have d' := toll_mono g (show 2 * W + 2 ^ 19 + 2 ^ 15 ≤ 4 * W + 2 ^ 21 by omega)
  have e := toll_mono g (show 2 * (2 * W + 2 ^ 19) + 2 ^ 10 ≤ 4 * W + 2 ^ 21 by omega)
  have e' : 140 * g ≤ toll g (4 * W + 2 ^ 21) := by unfold toll; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have f := Nat.mul_le_mul_left F.L (show 2 ^ 30 + 4 * toll (4 * g + 2 ^ 17) (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13) by omega)
  have h : hashFee g (2 * (2 * W + 2 ^ 19)) ≤ 3 * toll g (4 * W + 2 ^ 21) + 128 * W + 2 ^ 26 := by unfold hashFee; omega
  exact move_sum F.N t W φ _ _ (toll (4 * g + 2 ^ 17) (2 * W + 2 ^ 19 + 2 ^ 15)) (toll (4 * g + 2 ^ 17) (2 * W + 2 ^ 19 + 2 ^ 12 + 2 ^ 15)) _ _ _ _ hφ hN h (by omega) (by omega) f (keyFee_le g W)
def signing (F : Form) (g : ℕ) : ℕ := F.L * (2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13)) + 2 ^ 31 + 2 ^ 7 * toll g (2 ^ 17)
variable [Data α'] [Nonempty α'] [Faithful α'] {c : Mat → Vec 6 Fq → _root_.Flurry.Code F.G σ (Plain F.G)} {kept : σ → Kept F.G} {fresh : υ → σ} {U : Rep υ} {φ : ℕ}
  {k : Codes} {start : Code} {S : Mat → Vec 6 Fq → Val → ℕ → ℕ → Mem F.G → Rep σ}
theorem ideal_program (hS : StepCode F (fun _ => True) (2 ^ 18)) (hD : FrontCode F true) (hC : CertifiedCode F) (kit : KitCode F)
    (hq : ∀ A t s, (∀ y, (c A t).h y s = readH (toH F.G) y (kept s)) ∧ ∀ x, (c A t).g x s = readG x (kept s))
    (s₁ : k.light ≤ 2 ^ 13) (s₂ : k.heavy ≤ 2 ^ 21) (s₃ : start.size ≤ 1000) (hφ : φ ≤ 2 ^ 45)
    (begins : ∀ (a : Rho × Mat) u t v e z, world a u → vec 6 t v → U e z → Ev lib (pair u (pair v z)) (fresh e) (S a.2 t (num 0) 0 0 .empty) start 1000)
    (split : ∀ A t w₀ n₀ n m s w, S A t w₀ n₀ n m s w → Tabled n (kept s) w ∧ twin.Writes keyBits w₀ w ((n - n₀) * (2 ^ 20 - 2 ^ 10) + 8) ∧ S A t w n n m s w)
    (parts : ∀ g A t w₀ n₀ W, Parts (c A t) (wire (Plain F.G) g (long g)) (S A t w₀ n₀) k W (hashFee g)
      (φ + (2 * F.N + 4) * hashFee g (2 * big W) + 2 ^ 8 * (F.N + 1) * big W) (hashFee g (2 * big W) + 2 ^ 5 * big W))
    {pre : Instance → Prog _ (Plain F.G) ((Rho × Mat) × Vec 6 Fq × υ)} {a b : Code} (sa : a.size ≤ 2 ^ 20) (sb : b.size ≤ 2 ^ 20)
    {tail : ∀ {w}, Rho × Mat → Vec 6 Fq → Output F.G (stock F.L) w → Mem F.G × σ → Prog _ (Plain F.G) α'}
    (h : ∀ g i, Ex lib 0 (wire (Plain F.G) g (long g)) (code i) (pre i) (fun y z => sized (2 ^ 18) y.1 z.fst.fst ∧ world y.1 z.fst.snd ∧ vec 6 y.2.1 z.snd.fst ∧ U y.2.2 z.snd.snd) a
      (2 ^ 46 + 2 ^ 40))
    (h' : ∀ g w W n (y : Rho × Mat) t r (o : Output F.G (stock F.L) w) s z, n ≤ 2 ^ 65 → stand (S y.2 t (num 0) 0) W y r n s z →
      Ex lib 0 (wire (Plain F.G) g (long g)) (pair (code o) z) (tail y t o s) (sized 50000) b ((w + 1) ^ 2 * (2 ^ 33 - 2 ^ 22 + 2 ^ 14 * (code o).size + 2 ^ 13 * toll g ((code o).size + 2 ^ 16)))) :
    ∃ M : Reduction, M.size ≤ extent F ∧ ∀ g t w x (A : Rival F w), F.kit.Within (price g) t → Capped A x → let E := library g (long g)
      Runs (Plain F.G) E M Instance α' A (steps F w g t x) (fun _ => true) 2 (Reads F (Plain F.G) g E M x) ∧ ∀ i, Ladder.Same
        (pre i >>= fun y => drawRing F ((c y.1.2 y.2.1).h · (fresh y.2.2)) >>= fun r => (A (y.1, r.vk, r.ek)).serve (hostAt (c y.1.2 y.2.1) y.1 r) (r.desk, .empty, fresh y.2.2) >>=
          fun o => ((certified (strings F.G F.kit) o.1).run o.2.1).serve (serverOf (c y.1.2 y.2.1) y.1 r).host o.2.2 >>= fun z => tail y.1 y.2.1 o.1 z.2)
        ((around (Plain F.G) E M Instance α').run A i) := by
  have hN := (parties (F := F)).2
  let lc := lookCode' tableH
  let step := (hS k).code
  let raw := useCode F (signCode F.L hF.out.2.2.2.2).code ringCode lc
  let use := hashedCode raw (lookCode' k.g)
  obtain ⟨fr, hfr, z₅⟩ := hD (coreCode step) lc (.comp (nth 9) (nth 2)) use
  obtain ⟨draw, s₄, drawn⟩ := ring_drawn kit tableH
  have z₁ : step.size ≤ 2 ^ 18 + 32 * k.light + k.heavy := Sized.out
  have z₂ := size_useCode (F := F) (signCode F.L hF.out.2.2.2.2).code ringCode lc
  have z₃ : (signCode F.L hF.out.2.2.2.2).code.size ≤ 52000 := Sized.out
  have z₄ : tableH.size ≤ 100 := Sized.out
  have z₆ : (hC lc).code.size ≤ 2 ^ 16 + 4 * lc.size := Sized.out
  let unpack : Code := .pair .fst (.pair (.comp .fst (.comp .snd .snd)) (.pair (.comp .fst .snd) (.comp .snd (.comp .snd .snd))))
  let M : Reduction := ⟨.comp (.comp (.comp (.comp (.comp (.pair (.pair (.comp .fst (.comp .fst (nth' 5))) (.pair (.comp .fst (nth' 2)) (.comp .fst (nth' 1))))
        (.pair (nth' 4) (.pair (deskCode (.comp .snd (nth' 2)) (.comp .snd (nth' 1)) (zeros_made (F := F)).code) (.pair (.comp .snd (.comp .fst (nth' 5))) (.pair (.num 0) (nth' 3))))))
      (.pair .id (.comp (firsts_made (F := F)).code (.comp .snd (nth' 2))))) (.pair .id (.comp (firsts_made (F := F)).code (.comp .fst .snd)))) (.pair .id (.comp draw .snd)))
      (.pair .id (.comp start (.pair (.comp .snd (.comp .fst .snd)) (.pair (.comp .fst (.comp .snd .snd)) (.comp .snd (.comp .snd .snd))))))) (.pair .id a), tableAns,
    .comp (.pair .fst (.pair (.comp .fst (.comp .snd .snd)) (.pair (.comp .fst .snd) (.comp .snd (.comp .snd .snd))))) (.comp fr unpack),
    .comp (.comp (.comp b (.pair (.comp .fst .fst) (.comp .snd (.comp .snd .fst)))) (.pair .id (hC lc).code)) unpack⟩
  refine ⟨M, ?_, fun g t w x A ht hA => ?_⟩
  · have : (firsts_made (F := F)).code.size ≤ 300 := Sized.out; have : (zeros_made (F := F)).code.size ≤ 400 := Sized.out; have : tableAns.size ≤ 500 := Sized.out
    have y₁ : lc.size ≤ tableH.size + 6 := by simp only [lc, Code.size]; omega
    have y₂ : (coreCode step).size ≤ step.size + 70 := by simp only [coreCode, nth, Code.size]; omega
    have y₃ : (Code.comp (nth 9) (nth 2)).size = 25 := by decide
    have y₄ : ringCode.size = 5 := by decide
    change raw.size ≤ _ at z₂
    have y₅ : use.size ≤ _ := size_hashedCode raw (lookCode' k.g)
    have y₆ : (lookCode' k.g).size ≤ k.light + 6 := by simp only [Code.size, Codes.light]; omega
    simp only [M, Reduction.size, Code.size, unpack, nth', deskCode, Nat.size_zero, extent]; omega
  intro E
  have : Nonempty (Output F.G (stock F.L) w) := Range.some_leaf (A (Classical.arbitrary _))
  let J := wire (Plain F.G) g (long g)
  let Env := (Rho × Mat) × Vec 6 Fq × Ring F
  let T (w₀ : Val) (n₀ n : ℕ) : Rep (Env × Board F × Mem F.G × σ) := fun s z => ∃ v d rest, z = pair v (pair d rest) ∧ Laid x.W n s.1.2.2.ek 0 s.2.1 d ∧
    stand (S s.1.1.2 s.1.2.1 w₀ n₀) x.W s.1.1 s.1.2.2 n s.2.2 (pair v rest)
  have sv (y : Rho × Mat) (u : Vec 6 Fq) (r : Ring F) (w₀ n₀) := serves kit (parts g y.2 u w₀ n₀ x.W) (γ := price g) (by unfold price; omega) ht
    (fun n m b s v h => (hq y.2 u s).1 b ▸ table_look (split _ _ _ _ _ _ _ _ h).1 b)
    (fun n a u' m v s z c l₁ l₂ l₃ l₄ l₅ l₆ => (hS k).spec _ _ _ J _ _ _ _ _ _ (parts g y.2 u w₀ n₀ x.W) n a u' m v s z c l₁ trivial l₂ l₃ l₄ l₅ l₆) y r
  let H (y : Step F) (s : Env × Board F × Mem F.G × σ) := (fun r => (r.1, s.1, r.2)) <$> hostAt (c s.1.1.2 s.1.2.1) s.1.1 s.1.2.2 y s.2
  let sg := signFee (price g) F.L (big x.W + 2 ^ 12) + 100
  let fee (y : Step F) := moveFee F g t x.W φ + if isList y then F.N ^ 2 * (sg + (t + 100 + keyFee g) + 2 ^ 23) else 0
  have move (w₀ n₀ n) (y : Step F) (s) (z : Val) (l : n + 1 < 2 ^ 66) (hy : ¬ y.isHash) (hb : bad x y = false) (hs : T w₀ n₀ n s z) :
      Ex lib 0 J (pair (code y) z) (H y s) (both (sized (wide F)) (T w₀ n₀ (n + 2))) M.host (fee y) := ⟨by
    obtain ⟨v, d, rest, rfl, p₁, p₂⟩ := hs
    have one := hfr _ _ _ J _ _ _ _ _ _ _ (sv s.1.1 s.1.2.1 s.1.2.2 w₀ n₀) hA.1.2.2 n _ 0 s.2.1 d s.2.2 _ y l hy (fits hy hb).2 (fits hy hb).1 p₁ p₂
    rw [show (true = true) = True from eq_self _] at one
    change Sim _ _ _ _ (Prog.bind (Prog.bind (run lib fr (pair (code y) (pair d (pair v rest)))) _) _)
    simp only [H, hostAt]; rw [Functor.map_map]
    refine ((one.out.right' _).right' _).left _ ?_
    rintro r _ e ⟨_, ⟨z, ⟨⟨q₁, q₂, q₃⟩, q₄⟩, rfl⟩, rfl⟩
    obtain ⟨v', u', m', r', e', q₃⟩ := q₃
    refine ⟨⟨q₁, z.1.snd.snd.fst, _, z.1.snd.snd.snd, rfl, q₂, v', u', m', r', by rw [e']; rfl, q₃⟩, ?_⟩
    simp only [fee, moveFee, sg, keyFee]; omega⟩
  let P (i : Instance) : Prog _ (Plain F.G) (Start F × Env × Board F × Mem F.G × σ) := pre i >>= fun y =>
    (fun r : Ring F => ((y.1, r.vk, r.ek), (y.1, y.2.1, r), r.desk, .empty, fresh y.2.2)) <$> drawRing F ((c y.1.2 y.2.1).h · (fresh y.2.2))
  have opening (i : Instance) : Ex lib 0 J (code i) (P i) (both (sized (wide F)) (T (num 0) 0 0)) M.first (2 ^ 46 + 2 ^ 41 + F.N * (2 ^ 29 + t + 400)) :=
    (ex_then (h g i) fun y => Ex.from ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev lib (pair (code i) y.w) () (fun _ u => u = pair (code i) y.w) .id 1).two
      (evAfter (c' := .pair (.comp .snd (.comp .fst .snd)) (.pair (.comp .fst (.comp .snd .snd)) (.comp .snd (.comp .snd .snd)))) (k := 17) (begins y.a.1 y.w.fst.snd y.a.2.1 y.w.snd.fst y.a.2.2 y.w.snd.snd y.ok.2.1 y.ok.2.2.1 y.ok.2.2.2) rfl)) fun _ ⟨_, s, e₁, e₂, hs⟩ => by
      subst e₁ e₂
      exact Ex.mapBy ((drawn _ _ J (price g) t s _ (by unfold price; omega) ht fun b => (hq _ _ _).1 b ▸ (table_look (split _ _ _ _ _ _ _ _ hs).1 b).mono (fun _ _ => id) (by omega)).after
        (c' := .snd) (k := 1) rfl) fun r => (evAfter (c' := .comp .fst .snd) (k := 3) (firsts_made.spec _ _ keyPair (2 ^ 18) (fun y w u => by
          rw [u.1]; exact ⟨rfl, size_instance _⟩) r.a.1 _ r.ok.1) rfl).keep fun vk hv => (evAfter (c' := .comp .snd (nth' 2)) (k := 5) (firsts_made.spec _ _ kemPair (2 ^ 15)
          (fun y w u => by rw [u.1]; exact ⟨rfl, u.2.1⟩) r.a.2 _ r.ok.2) rfl).keep fun ek he => by
        let v := pair (pair (pair (pair (pair (code i) y.w) s) r.w) vk) ek
        have dk := laid_empty (W := x.W) (v := v) (⟨vk.snd, 5, rfl, fun j => (hv.2 j).1, le_rfl⟩ : Ev lib v r.a.vk (table asCode) (.comp .snd (nth' 2)) 5)
          (⟨ek.snd, 3, rfl, fun j => ⟨(he.2 j).1, ((congrArg Val.size (he.2 j).1).symm.trans_le (he.2 j).2 :)⟩, le_rfl⟩ : Ev lib v r.a.ek (table fun e u => u = code e ∧ Small e) (.comp .snd (nth' 1)) 3) (zeros_made.spec v)
        refine ((((⟨pair y.w.fst.fst (pair vk.fst ek.fst), _, rfl, rfl, le_rfl⟩ : Ev lib v () (fun _ u => u = pair y.w.fst.fst (pair vk.fst ek.fst))
            (.pair (.comp .fst (.comp .fst (nth' 5))) (.pair (.comp .fst (nth' 2)) (.comp .fst (nth' 1)))) 23).two
          ((⟨s, _, rfl, rfl, le_rfl⟩ : Ev lib v () (fun _ u => u = s) (nth' 4) 7).two (dk.two
            (⟨pair y.w.fst.snd (pair (num 0) r.w), _, rfl, rfl, le_rfl⟩ : Ev lib v () (fun _ u => u = pair y.w.fst.snd (pair (num 0) r.w))
              (.pair (.comp .snd (.comp .fst (nth' 5))) (.pair (.num 0) (nth' 3))) 21)))).as ?_).le (by omega : _ ≤ 60000))
        rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, d, _, rfl, hd, rfl⟩
        refine ⟨⟨?_, ?_⟩, _, d, _, rfl, hd, _, _, _, _, rfl, hs, y.ok.2.1, holds_empty _, r.ok⟩
        · change pair y.w.fst.fst (pair vk.fst ek.fst) = _; rw [y.ok.1.1, hv.1.1, he.1.1]; rfl
        · have := y.ok.1.2; have := hv.1.2; have := he.1.2; have : F.N + 1 ≤ (F.N + 4) ^ 2 := by nlinarith
          change y.w.fst.fst.size + (vk.fst.size + ek.fst.size + 1) + 1 ≤ (F.N + 4) ^ 2 * 2 ^ 19; omega).mono (fun _ _ => id) (by omega)
  let B (o : Output F.G (stock F.L) w) := (code o).size + x.W
  let out (o : Output F.G (stock F.L) w) := frontFee F.N (B o) (price g) 0 0 0 + (w + 1) ^ 2 * (2 ^ 33 - 2 ^ 22 + 2 ^ 14 * (code o).size + 2 ^ 13 * toll g ((code o).size + 2 ^ 16)) + (code o).size + 50100
  have qS := hA.1.1
  have C : Counted g (long g) M Move.isHash (bad x) P H (fun o s => ((certified (strings F.G F.kit) o).run s.2.1).serve (serverOf (c s.1.1.2 s.1.2.1) s.1.1 s.1.2.2).host s.2.2 >>=
      fun z => tail s.1.1 s.1.2.1 o z.2) (fun n => T (num 0) 0 (2 * n)) _ (wide F) x.qS
      (fun y => 2 * (toll g ((code y).size + 2 ^ 10) + long g (pair (code y).fst (code y))) + 7 * (code y).size + 2 ^ 16) fee out := ⟨fun i _ => opening i,
    fun n y s z hy ⟨v, d, rest, e, _, v', u, m, r, e', hs, _⟩ => by
      obtain ⟨rfl, rfl⟩ := pair.inj e'; subst e
      have tb := (split _ _ _ _ _ _ _ _ hs).1
      obtain (b | b | _) | _ | _ | _ | _ := y <;> try cases hy
      · refine ⟨some <$> readG b (kept s.2.2.2), by simp only [H, (host_query ..).2, (hq ..).2, Functor.map_map], ?_⟩
        have s₀ : (code (.core (.g b) : Step F)).size = Nat.size 1 + 1 + (code b).size + 1 := rfl
        rw [Nat.size_one] at s₀
        have := toll_mono g (show (code b).size + 600 ≤ (code (.core (.g b) : Step F)).size + 2 ^ 10 by omega)
        exact ⟨(ex_pos (w := num 1) (k := 3) rfl (by simp) ((tableG_ex tb b).after (k := 7) rfl)).out.left some fun _ _ _ u => ⟨u.1, u.2.trans (by
          change _ ≤ 2 * (_ + long g (pair (num 1) (code (.g b : Own F.G)))) + _ + _; omega)⟩⟩
      · refine ⟨some <$> readH (toH F.G) b (kept s.2.2.2), by simp only [H, (host_query ..).1, (hq ..).1, Functor.map_map], ?_⟩
        have s₀ : (code (.core (.h b) : Step F)).size = Nat.size 0 + 1 + (code b).size + 1 := rfl
        have := toll_mono g (show (code b).size + 2 ≤ (code (.core (.h b) : Step F)).size + 2 ^ 10 by omega)
        exact ⟨(ansH_ex tb b _).out.left some fun _ _ _ u => ⟨⟨u.1.1, u.1.2.trans (by decide)⟩, u.2.trans (by omega)⟩⟩,
    fun n y s z l hy hb hs => move _ _ (2 * n) y s z (by omega) hy hb hs,
    fun n o s z l ⟨v, d, rest, e, p₁, p₂⟩ => by
      subst e
      have one := (hC lc).spec _ _ _ J _ _ _ _ _ _ _ _ _ _ (sv s.1.1 s.1.2.1 s.1.2.2 (num 0) 0) (2 * n) (B o) _ 0 s.2.1 d s.2.2 _ w o (by simp only [B]; omega)
        (p₁.mono (by simp only [B]; omega) le_rfl) p₂
      refine ((ex_then (f := fun z => tail s.1.1 s.1.2.1 o z.2) one fun y => (h' g w x.W (2 * n) s.1.1 s.1.2.1 s.1.2.2 o y.a.2 (pair v rest) (by omega) (by rw [y.ok.2.2]; exact p₂)).after
        (c' := .pair (.comp .fst .fst) (.comp .snd (.comp .snd .fst))) (k := 9) rfl).after (v := pair (code o) (pair v (pair d rest))) (c' := unpack) (k := 17) rfl).mono (fun _ _ u => ⟨u.1, ?_⟩) ?_
      · have := u.2; simp only [out]; omega
      · simp only [out]; omega,
    reply_inj x⟩
  have D := C.sound (ok := Reads F (Plain F.G) g E M x) (T := steps F w g t x) (fun n s z l hs => by
      have q := C.quick hs
      have mv := fun y hy hb => move z.fst (2 * n) (2 * n) y s z (by omega) hy hb (by
        obtain ⟨v, d, rest, rfl, p₁, v', u, m, r, e', hs, p₂⟩ := hs
        obtain ⟨rfl, rfl⟩ := pair.inj e'
        exact ⟨v, d, _, rfl, p₁, v, u, m, r, rfl, (split _ _ _ _ _ _ _ _ hs).2.2, p₂⟩)
      obtain ⟨v, d, rest, rfl, p₁, v', u, m, r, e', hs, p₂⟩ := hs
      obtain ⟨rfl, rfl⟩ := pair.inj e'
      obtain ⟨tbl, x', t', rest', T', rfl, h₁, -, -, h₄, -, h₆⟩ := (split _ _ _ _ _ _ _ _ hs).1
      have holds := tables_hold (x := x') (rest := rest') (z := pair d (pair u (pair m r))) h₁ h₄
      have cb : cellBits = 32768 := rfl
      refine ⟨fun y hy => Ends.mono (fun r k v => ⟨v.1.trans (by beta_reduce; omega), v.2⟩) (q y hy), passes_table rfl holds, fun a => wired_hash rfl h₁ holds, kept_hash rfl h₁ holds,
        fun j hj a => wired_commit rfl holds hj, ⟨2 * n * cellBits + 2 * n * 2 ^ 18 + 3, by rw [cb]; omega, ⟨2 * n * cellBits + 1, by omega,
          ⟨_, Nat.lt_succ_self _, h₁.2.2.2, trivial⟩, 2 * n * 2 ^ 18, by omega, h₆, trivial⟩, trivial⟩, fun y hy => ?_⟩
      refine Ends.mono ?_ (ends_of (mv y hy.1 (by simp [bad, hy.2.2, hy.2.1])) 0)
      rintro r - ⟨y', ⟨-, v, d, rest, e, -, v', u, m, r', e', hs', -⟩, -⟩
      obtain ⟨rfl, rfl⟩ := pair.inj e'
      exact ⟨_, by beta_reduce; omega, (show r.1.snd.fst = v by rw [e]; rfl) ▸ (show 2 * n + 2 - 2 * n = 2 by omega) ▸ (split _ _ _ _ _ _ _ _ hs').2.1, trivial⟩)
    (K := _) ?_ (capped_charged hA (f := moveFee F g t x.W φ) (C := F.N ^ 2 * (sg + (t + 100 + keyFee g) + 2 ^ 23)) (b := (F.N + (w + 1) ^ 2) *
      (2 ^ 34 + 2 ^ 16 * (x.o + x.W) + 2 ^ 14 * toll g (2 * (x.o + x.W) + 2 ^ 20))) (fun _ _ _ => le_rfl) fun o ho => ?_)
  · refine ⟨⟨D.1, ?_⟩, fun i => .trans (.of_eq ?_) (same_of_close' (D.2 i (size_instance i)))⟩
    · have := M.pointwise_below (E := E) (I := Start F) (R := Move.Reply (G := F.G) (I := stock F.L) (K := F.kit.kem)) (α := Output F.G (stock F.L) w) (I' := Instance)
        (R' := Plain F.G) (α' := α') Move.isHash plain_table (show tableAns.simple by decide)
      exact (show (Sum.isLeft : (Bytes ⊕ Own F.G) ⊕ ℕ × Val → Bool) = Sum.elim (fun _ => true) fun _ => false from funext fun | .inl _ | .inr _ => rfl) ▸ this
    · simp only [P, LawfulMonad.bind_assoc, bind_map_left]
      refine congrArg _ (funext fun y => congrArg _ (funext fun r => ?_))
      rw [show H = _ from rfl, Range.serve_beside (fun e : Env => hostAt (c e.1.2 e.2.1) e.1 e.2.2), bind_map_left]
  · have a := Nat.mul_le_mul_left x.qS (show moveFee F g t x.W φ + ((F.N + 1) * x.W + 2 ^ 26) ≤ 2 ^ 47 + signing F g +
        (F.N + 2) * (2 * t + 2 ^ 7 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 15 * x.W) by
      have := move_le (F := F) g t x.W φ hφ hN
      have := Nat.mul_le_mul_left (F.N + 2) (show 2 * t + 2 ^ 7 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 14 * x.W + x.W ≤ 2 * t + 2 ^ 7 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 15 * x.W by omega)
      rw [Nat.mul_add _ _ x.W] at this
      have := Nat.mul_le_mul_right x.W (show F.N + 1 ≤ F.N + 2 by omega); unfold signing; omega)
    have b := Nat.mul_le_mul_left x.l (Nat.mul_le_mul_left (F.N ^ 2) (show sg + (t + 100 + keyFee g) + 2 ^ 23 ≤ signing F g + 2 * t + 2 ^ 5 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 12 * x.W by
      have kf := keyFee_le g x.W
      have a := toll_times 4 (2 ^ 17) g (2 ^ 13); have b := toll_times 4 (2 ^ 17) g (big x.W + 2 ^ 12 + 2 ^ 15)
      have d := toll_mono g (show big x.W + 2 ^ 12 + 2 ^ 15 ≤ 4 * x.W + 2 ^ 21 by unfold big; omega)
      have f := Nat.mul_le_mul_left F.L (show 2 ^ 30 + 4 * toll (4 * g + 2 ^ 17) (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13) by omega)
      have e : big x.W = 2 * x.W + 2 ^ 19 := rfl
      change signFee (4 * g + 2 ^ 17) F.L (big x.W + 2 ^ 12) + 100 + _ + _ ≤ _
      unfold signFee signing; omega))
    have c := Nat.mul_le_mul_left F.N (show 2 ^ 29 + t + 400 ≤ 2 ^ 31 + 2 * t by omega)
    change _ ≤ 2 ^ 47 + F.N * (2 ^ 31 + 2 * t) + x.qS * (2 ^ 47 + signing F g + (F.N + 2) * (2 * t + 2 ^ 7 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 15 * x.W)) +
      x.l * (F.N ^ 2 * (signing F g + 2 * t + 2 ^ 5 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 12 * x.W)) + _
    omega
  · have a := toll_times 4 (2 ^ 17) g (big (B o) + 2 ^ 15)
    have e : big (B o) = 2 * ((code o).size + x.W) + 2 ^ 19 := rfl
    have d := toll_mono g (show big (B o) + 2 ^ 15 ≤ 2 * (x.o + x.W) + 2 ^ 20 by omega)
    have d' := toll_mono g (show (code o).size + 2 ^ 16 ≤ 2 * (x.o + x.W) + 2 ^ 20 by omega)
    have n₁ := Nat.mul_le_mul_left F.N (show 2 * (0 + 2 ^ 30 + 8 * toll (4 * g + 2 ^ 17) (big (B o) + 2 ^ 15) + 2 ^ 8 * big (B o)) ≤
      2 ^ 34 + 2 ^ 16 * (x.o + x.W) + 2 ^ 14 * toll g (2 * (x.o + x.W) + 2 ^ 20) by omega)
    have one : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have n₂ := Nat.mul_le_mul_left ((w + 1) ^ 2) (show 2 * (2 ^ 33 - 2 ^ 22 + 2 ^ 14 * (code o).size + 2 ^ 13 * toll g ((code o).size + 2 ^ 16)) + (2 ^ 22 + 2 * (code o).size) ≤
      2 ^ 34 + 2 ^ 16 * (x.o + x.W) + 2 ^ 14 * toll g (2 * (x.o + x.W) + 2 ^ 20) by omega)
    have n₃ := Nat.mul_le_mul_right (2 ^ 22 + 2 * (code o).size) one
    rw [Nat.mul_left_comm] at n₁; rw [Nat.mul_add, Nat.mul_left_comm] at n₂
    simp only [out, frontFee, price]; rw [Nat.add_mul]; omega
end Cost.Flurry
