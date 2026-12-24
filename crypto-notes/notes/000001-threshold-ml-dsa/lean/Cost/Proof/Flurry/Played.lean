import Cost.Proof.Flurry.RealParts
import Cost.Proof.Flurry.Lattice
import Cost.Proof.Flurry.Checks
import Cost.Proof.Range.Plain
/-! # Flurry on the machine: a program that plays the parties' own code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Honest
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (rd up_num ev_store signCode signFee toll_times route long_h)
open Cost.Nilas (ex_then ex_pure code_pair)
variable {F : Form} {Q κ τ α' I' : Type} {R : Q → Type}

/-- What a program draws or is given at the start. -/
structure Env (F : Form) (κ : Type) where
  (a : Rho × Mat) (vk : Party F.G → Instance) (ek : Party F.G → Bytes) (own : Party F.G → PairKey) (p : Party F.G → Party F.G → PairKey) (rest : κ)
def Seated (V : Rep κ) : Rep (Env F κ) := fun e w => world e.a (at' 0 w) ∧ table asCode e.vk (at' 1 w) ∧ table (fun y u => u = code y ∧ Small y) e.ek (at' 2 w) ∧
  table asCode e.own (at' 3 w) ∧ at' 4 w = code e.p ∧ V e.rest (at' 5 w)
abbrev Lo (F : Form) (R : Q → Type) := (x : Bytes ⊕ Own F.G) → Prog Q R (Plain F.G x)
abbrev Extra (F : Form) (R : Q → Type) := (x : Ext F.G F.kit.kem) → Prog Q R (x.Ans (stock F.L))
abbrev honest (lo : Lo F R) (A : Mat) : _root_.Flurry.Code F.G (Secrets F.G) R := (real A).via (toLow lo)
def srv (lo : Lo F R) (a : Rho × Mat) (ex : Extra F R) : Server F R (Mem F.G × Secrets F.G) where
  core := stepBy (honest lo a.2) a
  look y s := (honest lo a.2).h y s.2
  extra x s := ex x >>= x.hashed fun p h i j => (honest lo a.2).g (keyAt p h i j) s.2
  shown := Prod.fst
  looks _ _ := rfl
  peeks _ := rfl
def hostOn (strict : Prop) (X : Server F R τ) (ek : Party F.G → Bytes) (own : Party F.G → PairKey) (x : Step F) (s : Board F × τ) : Prog Q R (x.Reply × Board F × τ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((host (strings F.G F.kit) strict ek own x).run s.1).serve X.host s.2
theorem front_served (strict : Prop) (X : Server F R τ) (ek own vk) {w} (A : Rival F w) (a t) : (front (strings F.G F.kit) strict ek own vk A a).serve X.host t =
    (A (a, vk, ek)).serve (hostOn strict X ek own) (⟨none, vk, fun _ _ => none, ∅, [], []⟩, t) >>= fun r =>
      (fun z => ((r.1.f, (z.1.1.isSome : Prop), z.1.2), z.2)) <$> ((certified (strings F.G F.kit) r.1).run r.2.1).serve X.host r.2.2 := by
  rw [front, Common.serve_seq, Common.serve_serve_pair, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  simp only [Common.serve_seq, map_eq_pure_bind]; rfl
def first (named : Bool) (p : Party F.G → Party F.G → PairKey) : Secrets F.G := ⟨if named then Mem.named else (pairKey · p), 0, 0, 0⟩
abbrev Ending (F : Form) (κ α : Type) := ∀ {w}, Env F κ → (o : Output F.G (stock F.L) w) → Prop → Board F → (Fin o.f.m → Prop) × (Fin o.f.m → Read) → Mem F.G → α
/-- The adversary against the parties, the test of the certificate, the verifier's tests, and the result. -/
def closing (lo : Lo F R) (ex : κ → Extra F R) (fin : Ending F κ α') {w} (e : Env F κ) (o : Output F.G (stock F.L) w) (s : Board F × Mem F.G × Secrets F.G) : Prog Q R α' :=
  ((certified (strings F.G F.kit) o).run s.1).serve (srv lo e.a (ex e.rest)).host s.2 >>= fun z =>
    (fun r => fin e o z.1.1.isSome z.1.2 r.1 z.2.1) <$> checks (honest lo e.a.2).callH o.f z.2.2
def plays (named : Bool) (strict : Prop) (lo : Lo F R) (ex : κ → Extra F R) (fin : Ending F κ α') {w} (A : Rival F w) (e : Env F κ) : Prog Q R α' :=
  (A (e.a, e.vk, e.ek)).serve (hostOn strict (srv lo e.a (ex e.rest)) e.ek e.own) (⟨none, e.vk, fun _ _ => none, ∅, [], []⟩, .empty, first named e.p) >>= fun r => closing lo ex fin e r.1 r.2
/-- The query as a call below. -/
def queried (lo : Lo F R) : (y : Step F) → Prog Q R y.Reply
  | .core (.h y) => some <$> lo (.inl y) | .core (.g x) => some <$> lo (.inr (.g x)) | _ => pure (Classical.arbitrary _)
theorem on_query (strict : Prop) (lo : Lo F R) (a ex ek own) (y : Step F) (hy : y.isHash) (s) : hostOn strict (srv lo a ex) ek own y s = (·, s) <$> queried lo y := by
  obtain (b | b | _) | _ | _ | _ | _ := y <;> try cases hy
  all_goals
    simp only [hostOn, host, act_run_bind, get_run, test_run, LawfulMonad.pure_bind, Move.isHash, Call.isHash, or_true, implies_true, if_true, Setup.below, up_run, bind_map_left, need_run,
      bind_pure_comp, Common.serve_map, Common.serve_call, Functor.map_map, queried]
    exact (Functor.map_map ..).trans (congrArg _ (Common.via_call ..))
variable [hF : Fine F] {J : Port Q R} {lo : Lo F R} {ask : Code} {g : ℕ}
abbrev lookBy (ask : Code) : Code := .comp ask (.pair (.num 0) .fst)
omit hF in
theorem look_ex (a : Asking J lo ask g) (y : Bytes) (z : Val) : Ex lib 0 J (pair (code y) z) (lo (.inl y)) (sized (α := Out) 2050) (lookBy ask) (toll (price g) ((code y).size + 2) - 22) := by
  have e : (code (.inl y : Bytes ⊕ Own F.G)).size = 1 + (code y).size + 1 := rfl
  have e' : long g (code (.inl y : Bytes ⊕ Own F.G)) = 0 := if_pos (show num 0 ≠ num 1 from nofun)
  have := toll_price g (code y).size
  have : toll g (1 + (code y).size + 1 + 3) + toll g ((code y).size + 2) ≤ 4 * toll g ((code y).size + 2) := by
    unfold toll; rw [← Nat.mul_add, Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have : toll (price g) ((code y).size + 2) = 4 * toll g ((code y).size + 2) + 2 ^ 17 * (((code y).size + 2) / 1088 + 2) := by simp only [toll, price]; ring
  exact ((a (.inl y)).after (k := 3) rfl).mono (fun r _ p => ⟨p.1, p.1 ▸ (out_size r).le⟩) (by rw [e, e']; omega)
omit hF in
theorem query_ex (a : Asking J lo ask g) (y : Step F) (hy : y.isHash) (t : Val) : Ex lib 0 J (pair (code y) t) (queried lo y) (sized (2 ^ 17)) (.comp ask route)
    (2 * (toll g ((code y).size + 2 ^ 10) + long g (pair (code y).fst (code y))) + 7 * (code y).size + 2 ^ 16) := by
  obtain (b | b | _) | _ | _ | _ | _ := y <;> try cases hy
  · have e : (code (.inr (.g b) : Bytes ⊕ Own F.G)).size = 2 + (code (.core (.g b) : Step F)).size + 1 := rfl
    have := toll_mono g (show (code (.inr (.g b) : Bytes ⊕ Own F.G)).size + 3 ≤ (code (.core (.g b) : Step F)).size + 2 ^ 10 by omega)
    exact ⟨((a (.inr (.g b))).after (k := 3 + 4 + 1) (run_then (x := num 1) rfl (by simp) rfl)).out.left some fun _ _ _ u => ⟨u.1, u.2.trans (by
      change _ ≤ 2 * (_ + long g (code (.inr (.g b) : Bytes ⊕ Own F.G))) + _ + _; omega)⟩⟩
  · have e : (code (.inl b : Bytes ⊕ Own F.G)).size = (code (.core (.h b) : Step F)).size := rfl
    have e' : long g (code (.inl b : Bytes ⊕ Own F.G)) = 0 := if_pos (show num 0 ≠ num 1 from nofun)
    have := toll_mono g (show (code (.inl b : Bytes ⊕ Own F.G)).size + 3 ≤ (code (.core (.h b) : Step F)).size + 2 ^ 10 by omega)
    exact ⟨((a (.inl b)).after (k := 3 + 1 + 1) (run_else rfl rfl)).out.left some fun _ _ _ u => ⟨u.1, u.2.trans (by omega)⟩⟩
/-- The steps with lasting keys, up to the secrets of the KEM, on (what the step reads, a state whose last part holds `k`). -/
def Uses (J : Port Q R) (V : Rep κ) (ex : κ → Extra F R) (use : Code) (W σ ι : ℕ) : Prop := ∀ k z, V k z.snd.snd.snd →
  (∀ i m, (code m).size ≤ big W + 2 ^ 12 → Ex lib 0 J (pair (code (.sign i m : Ext F.G F.kit.kem)) z) (ex k (.sign i m)) (sized (2 ^ 17)) use σ) ∧
  (∀ h i j e, Small e → Ex lib 0 J (pair (encIn i j e) z) (ex k (.encaps h i j e)) (fun r z => z = code (α := Bytes × PairKey) r ∧ Small r.1) use ι) ∧
  ∀ h i j c, Small c → Ex lib 0 J (pair (decIn j c) z) (ex k (.decaps h i j c)) (asCode (α := PairKey)) use ι
def standing (S : Mat → Rep (Secrets F.G)) (V : Rep κ) (W : ℕ) (e : Env F κ) (n : ℕ) : Rep (Mem F.G × Secrets F.G) := fun s z => ∃ v u m r, z = pair v (pair u (pair m r)) ∧
  S e.a.2 s.2 v ∧ world e.a u ∧ memory W n s.1 m ∧ V e.rest r
def finFee (w n o B : ℕ) : ℕ := (w + 1) ^ 2 * (2 ^ 32 + 2 ^ 8 * o) + n * 128 * (4 * big B + 300) + 2 ^ 20
theorem Parts.weaker {G : Setting} {σ : Type} {c : _root_.Flurry.Code G σ R} {S k W η φ φ' ψ ψ'} (P : Parts c J S k W η φ φ') (l : φ ≤ ψ) (l' : φ' ≤ ψ') : Parts c J S k W η ψ ψ' :=
  { P with
    offer := fun n m u grp i s w a b c e f => (P.offer n m u grp i s w a b c e f).mono (fun _ _ => id) l
    «open» := fun n m u o y s w a b c e f g h => (P.open n m u o y s w a b c e f g h).mono (fun _ _ => id) l
    keep := fun n m u κ y r t sum s w a b c e f g h => (P.keep n m u κ y r t sum s w a b c e f g h).mono (fun _ _ => id) l
    enter := fun n m u κ y r t sum x s w a b c e f g h => (P.enter n m u κ y r t sum x s w a b c e f g h).mono (fun _ _ => id) l
    commit := fun n m u y s w a b c e f => (P.commit n m u y s w a b c e f).mono (fun _ _ => id) l
    reveal := fun n m u t y z ct s w a b c e f g h i j o p => (P.reveal n m u t y z ct s w a b c e f g h i j o p).mono (fun _ _ => id) l
    answer := fun n m u t y a ct t' e v β s w b c f g h i j o p => (P.answer n m u t y a ct t' e v β s w b c f g h i j o p).mono (fun _ _ => id) l
    give := fun n m u y j x s w a b c e f g => (P.give n m u y j x s w a b c e f g).mono (fun _ _ => id) l'
    take := fun n m u y j x tag s w a b c e f g => (P.take n m u y j x tag s w a b c e f g).mono (fun _ _ => id) l' }
/-- The price of a request beside its own charge. -/
def request (g : ℕ) : ℕ := toll g (2 ^ 16) + 2 ^ 16
omit hF in
theorem more_sum (A N a b c d e r : ℕ) (h : 1 ≤ N) : A + N * (a + 8 * b + c) + d + e + N * r + r ≤ A + N * (a + 8 * (b + r) + c) + d + e := by
  rw [show N * (a + 8 * (b + r) + c) = N * (a + 8 * b + c) + 8 * (N * r) by ring]; have := Nat.mul_le_mul_right r h; omega
omit hF in
theorem move_more (g t W : ℕ) (h1 : 1 ≤ F.N) (hN : F.N ≤ 128) : moveFee F g t W (2 ^ 37) + F.N * request g + request g ≤ 2 ^ 46 + 2 ^ 43 + signing F g +
    (F.N + 2) * (2 * t + 2 ^ 7 * toll g (4 * W + 2 ^ 21) + 2 ^ 14 * W) := by
  have a := toll_times 4 (2 ^ 17) g (2 ^ 13); have b := toll_times 4 (2 ^ 17) g (2 * W + 2 ^ 19 + 2 ^ 12 + 2 ^ 15); have c := toll_times 4 (2 ^ 17) g (2 * W + 2 ^ 19 + 2 ^ 15)
  have d := toll_mono g (show 2 * W + 2 ^ 19 + 2 ^ 12 + 2 ^ 15 ≤ 4 * W + 2 ^ 21 by omega)
  have d' : toll g (2 * W + 2 ^ 19 + 2 ^ 15) + toll g (2 ^ 16) ≤ toll g (4 * W + 2 ^ 21) := by
    unfold toll; rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have e := toll_mono g (show 2 * (2 * W + 2 ^ 19) + 2 ^ 10 ≤ 4 * W + 2 ^ 21 by omega)
  have e' : 140 * g ≤ toll g (4 * W + 2 ^ 21) := by unfold toll; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have f := Nat.mul_le_mul_left F.L (show 2 ^ 30 + 4 * toll (4 * g + 2 ^ 17) (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13) by omega)
  have h : hashFee g (2 * (2 * W + 2 ^ 19)) ≤ 3 * toll g (4 * W + 2 ^ 21) + 128 * W + 2 ^ 26 := by unfold hashFee; omega
  have rq : request g = toll g (2 ^ 16) + 2 ^ 16 := rfl
  have := move_sum F.N t W (2 ^ 37) _ _ (toll (4 * g + 2 ^ 17) (2 * W + 2 ^ 19 + 2 ^ 15) + request g) (toll (4 * g + 2 ^ 17) (2 * W + 2 ^ 19 + 2 ^ 12 + 2 ^ 15)) _ _
    (2 ^ 7 * toll g (2 ^ 17)) _ (by decide) hN h (by omega) (by omega) f (keyFee_le g W)
  exact (more_sum _ F.N _ _ _ _ _ (request g) h1).trans this
omit hF in
theorem total_le (g t w z z' : ℕ) (x : Caps) (h1 : 1 ≤ F.N) (hN : F.N ≤ 128) : 2 ^ 41 + F.N * (2 ^ 30 + t) + 2 ^ 18 + (x.qS * (moveFee F g t x.W (2 ^ 37) + F.N * request g + request g + z + ((F.N + 1) * x.W + 2 ^ 26)) +
    x.l * (F.N ^ 2 * (signFee (price g) F.L (big x.W + 2 ^ 12) + 100 + request g + (t + 100 + keyFee g + request g) + 2 ^ 23 + z')) + ((F.N + (w + 1) ^ 2) *
      (2 ^ 34 + 2 ^ 16 * (x.o + x.W) + 2 ^ 14 * toll g (2 * (x.o + x.W) + 2 ^ 20)) + (x.qS + 1) * (2 ^ 12 * (x.o + x.W + 2 ^ 19)))) ≤ steps F w g t x + (x.qS * z + x.l * (F.N ^ 2 * z')) := by
  have a := Nat.mul_le_mul_left x.qS (show moveFee F g t x.W (2 ^ 37) + F.N * request g + request g + z + ((F.N + 1) * x.W + 2 ^ 26) ≤ 2 ^ 47 + signing F g +
      (F.N + 2) * (2 * t + 2 ^ 7 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 15 * x.W) + z by
    have := move_more (F := F) g t x.W h1 hN
    have := Nat.mul_le_mul_left (F.N + 2) (show 2 * t + 2 ^ 7 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 14 * x.W + x.W ≤ 2 * t + 2 ^ 7 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 15 * x.W by omega)
    rw [Nat.mul_add _ _ x.W] at this
    have := Nat.mul_le_mul_right x.W (show F.N + 1 ≤ F.N + 2 by omega); omega)
  have b := Nat.mul_le_mul_left x.l (Nat.mul_le_mul_left (F.N ^ 2) (show signFee (price g) F.L (big x.W + 2 ^ 12) + 100 + request g + (t + 100 + keyFee g + request g) + 2 ^ 23 + z' ≤
      signing F g + 2 * t + 2 ^ 5 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 12 * x.W + z' by
    have kf := keyFee_le g x.W
    have a := toll_times 4 (2 ^ 17) g (2 ^ 13); have b := toll_times 4 (2 ^ 17) g (big x.W + 2 ^ 12 + 2 ^ 15)
    have d := toll_mono g (show big x.W + 2 ^ 12 + 2 ^ 15 ≤ 4 * x.W + 2 ^ 21 by unfold big; omega)
    have d' := toll_mono g (show 2 ^ 16 ≤ 4 * x.W + 2 ^ 21 by omega)
    have f := Nat.mul_le_mul_left F.L (show 2 ^ 30 + 4 * toll (4 * g + 2 ^ 17) (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13) by omega)
    have e : big x.W = 2 * x.W + 2 ^ 19 := rfl
    change signFee (4 * g + 2 ^ 17) F.L (big x.W + 2 ^ 12) + 100 + _ + _ + _ + _ ≤ _
    unfold signFee signing request; omega))
  have c := Nat.mul_le_mul_left F.N (show 2 ^ 30 + t ≤ 2 ^ 31 + 2 * t by omega)
  rw [Nat.mul_add x.qS (2 ^ 47 + signing F g + _) z] at a; rw [Nat.mul_add (F.N ^ 2) (signing F g + _ + _ + _) z', Nat.mul_add x.l _ (F.N ^ 2 * z')] at b
  change _ ≤ 2 ^ 47 + F.N * (2 ^ 31 + 2 * t) + x.qS * (2 ^ 47 + signing F g + (F.N + 2) * (2 * t + 2 ^ 7 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 15 * x.W)) +
    x.l * (F.N ^ 2 * (signing F g + 2 * t + 2 ^ 5 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 12 * x.W)) + _ + _
  omega
/-- The steps of the last part, on an output of o bits. -/
def lastFee (N g w qS o W : ℕ) : ℕ := frontFee N (o + W) (price g) 0 0 0 + ((w + 1) * readFee (toll (148 * g + 2 ^ 17)) o + finFee w (2 * qS + 1) o (o + W)) + (2 * big (o + W) + 2 ^ 17 + o + 100)
omit hF in
theorem read_sum (T T' R o o' W : ℕ) (h : R ≤ 148 * T + 121 * o + 2 ^ 23) (h' : T ≤ T') (ho : o ≤ o') :
    2 * (2 ^ 31 + 16 * R + 2 ^ 6 * o) + 2 * (2 ^ 32 + 2 ^ 8 * o) + (2 ^ 24 + 16 * (o' + W)) ≤ 2 ^ 34 + 2 ^ 16 * (o' + W) + 2 ^ 14 * T' := by omega
omit hF in
theorem last_le (N g w qS o o' W : ℕ) (ho : o ≤ o') : 2 * lastFee N g w qS o W ≤ (N + (w + 1) ^ 2) * (2 ^ 34 + 2 ^ 16 * (o' + W) + 2 ^ 14 * toll g (2 * (o' + W) + 2 ^ 20)) +
    (qS + 1) * (2 ^ 12 * (o' + W + 2 ^ 19)) := by
  have a := toll_times 4 (2 ^ 17) g (big (o + W) + 2 ^ 15); have a' := toll_times 148 (2 ^ 17) g (o + 2 ^ 15)
  have e : big (o + W) = 2 * (o + W) + 2 ^ 19 := rfl
  have d := toll_mono g (show big (o + W) + 2 ^ 15 ≤ 2 * (o' + W) + 2 ^ 20 by omega)
  have d' := toll_mono g (show o + 2 ^ 15 ≤ 2 * (o' + W) + 2 ^ 20 by omega)
  have n₁ := Nat.mul_le_mul_left N (show 2 * (0 + 2 ^ 30 + 8 * toll (4 * g + 2 ^ 17) (big (o + W) + 2 ^ 15) + 2 ^ 8 * big (o + W)) ≤
    2 ^ 34 + 2 ^ 16 * (o' + W) + 2 ^ 14 * toll g (2 * (o' + W) + 2 ^ 20) by omega)
  have one : w + 1 ≤ (w + 1) ^ 2 := by nlinarith
  have a'' : toll (148 * g + 2 ^ 17) (o + 2 ^ 15) ≤ 148 * toll g (o + 2 ^ 15) + 121 * o + 2 ^ 23 := by omega
  have n₀ := Nat.mul_le_mul_right (2 ^ 31 + 16 * toll (148 * g + 2 ^ 17) (o + 2 ^ 15) + 2 ^ 6 * o) one
  have n₂ := Nat.mul_le_mul_left ((w + 1) ^ 2) (read_sum _ _ _ _ _ W a'' d' ho)
  have n₃ := Nat.mul_le_mul_right (2 ^ 24 + 16 * (o' + W)) (show 1 ≤ (w + 1) ^ 2 by omega)
  have n₄ := Nat.mul_le_mul (show 2 * ((2 * qS + 1) * 128) ≤ (qS + 1) * 512 by omega) (show 4 * big (o + W) + 300 ≤ 8 * (o' + W + 2 ^ 19) by rw [e]; clear * - ho; omega)
  rw [Nat.mul_left_comm] at n₁; rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm _ 2] at n₂
  rw [Nat.mul_assoc, show (qS + 1) * 512 * (8 * (o' + W + 2 ^ 19)) = (qS + 1) * (2 ^ 12 * (o' + W + 2 ^ 19)) by ring] at n₄
  rw [lastFee, frontFee, finFee, readFee, Nat.add_mul N]
  change 2 * (_ + N * (0 + 2 ^ 30 + 8 * toll (4 * g + 2 ^ 17) (big (o + W) + 2 ^ 15) + 2 ^ 8 * big (o + W)) + _ + _ + _) ≤ _
  linarith
omit hF in
theorem front_more (N W γ s σ κ a b : ℕ) : frontFee N W γ s (σ + a) (κ + b) = frontFee N W γ s σ κ + a + N * b := by simp only [frontFee]; ring
end Cost.Flurry.Honest
