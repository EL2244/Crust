import MoulinUnaided.Proof.Joined.PathKeygen
import MoulinUnaided.Witness.Built
import Moulin.Proof.CoverAlgebra
/-! # A batch, an attempt and the coordinator's last step, on shares that sum to the true values -/
noncomputable section
namespace MoulinUnaided.Joined.Path
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps Relay Shown table mem_pure One com gen set_set set_runs mem_of_eq request pick0 pick_table sig0 accepts_table
  hints_zero lift_zero)

/-- The relay goes on with the public part `pub` of the nonce. Party 0 also coordinates. -/
def sign (key : Key) (pub : Vec 5 Fp × Vec 6 Fp) (msg : Bytes) : Relay Unit := do
  let t := Task.batch 0 ⟨key, com⟩ {0, 1} .small
  let (_, _, d) ← round 1 (.inl (.other (.batch 1 0 {0, 1} .small))) ⟨1, t, none, []⟩
  let y := In.loaded (d .load) (d .dw)
  vow 1 y ⟨1, t, none, [y]⟩; both 1 (.inr .go)
  let (_, _, w) ← round 2 (.inl (.sign (request key msg))) ⟨1, t, some (0, msg), [y]⟩
  let (_, _, v) ← round 2 (.inr (.W (w .W))) ⟨1, t, some (0, msg), [.W (w .W), y]⟩
  let (_, _, s) ← round 2 (.inr (.v (v .v))) ⟨1, t, some (0, msg), [.v (v .v), .W (w .W), y]⟩
  let (_, _, z) ← round 2 (.inr (.sum (s .masked))) ⟨1, t, some (0, msg), [.sum (s .masked), .v (v .v), .W (w .W), y]⟩
  let _ ← go 0 3 (.inl (.coordinate (request key msg))); let _ ← go 0 3 (.inr (.last .small pub (w .W) (z .z)))

/-! ## Rounding is odd, and packing is undone -/
theorem lift_neg (Λ : ℕ) (a : Fp) : Moulin.lift Λ (-a) 0 = -Moulin.lift Λ a 0 := by
  rw [Moulin.lift, Moulin.lift, mul_neg, ZMod.neg_val]
  split_ifs with h
  · rw [h]; norm_num [roundDiv]
  · have := ZMod.val_lt (Λ * a : Fp)
    generalize (Λ * a : Fp).val = v at this
    rw [eq_neg_iff_add_eq_zero, ← Int.cast_add, show roundDiv (q * (Moulin.P - v : ℕ) + 0) + roundDiv (q * v + 0) = q by
      simp only [roundDiv, Moulin.P, q] at *; omega]
    exact (Int.cast_natCast _).trans (ZMod.natCast_self _)
theorem liftVec_neg {n} (Λ : ℕ) (a : Vec n Fp) : liftVec Λ (-a) 0 = -liftVec Λ a 0 := funext fun k => lift_neg Λ (a k)
theorem phase_neg (w : Vec 6 Fq) : phase (-w) + phase w = 0 := funext fun i => by
  simp only [phase, Pi.add_apply, Pi.neg_apply, ZMod.neg_val, Pi.zero_apply]
  split_ifs with h
  · rw [h]; simp [q]
  · have := ZMod.val_lt (w i); have := mt (ZMod.val_eq_zero _).1 h
    generalize (w i).val = v at *
    rw [← Nat.cast_add, show (2 ^ 15 * (q - v) + q) / (2 * q) + (2 ^ 15 * v + q) / (2 * q) = 2 ^ 14 by simp only [q] at *; omega]
    exact ZMod.natCast_self _
theorem unpack_pack (v : Digits) : unpack (pack v) = v := funext fun k => by
  have lt (j) : (v j).val < 2 ^ 14 := ZMod.val_lt _
  have h0 := lt ⟨2 * (k / 2), by omega⟩; have h1 := lt ⟨2 * (k / 2) + 1, by omega⟩
  have e : (pack v ⟨k / 2, by omega⟩).val = (v ⟨2 * (k / 2), by omega⟩).val + 2 ^ 21 * (v ⟨2 * (k / 2) + 1, by omega⟩).val := by
    rw [pack, show ∀ a b : ℕ, (a : Fp) + 2 ^ 21 * b = (a + 2 ^ 21 * b : ℕ) from fun _ _ => by push_cast; rfl, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by show _ < 16476570255361 * 1; dsimp only; omega)]
  simp only [unpack, e]
  split_ifs with h
  · rw [Nat.cast_add, Nat.cast_mul, show ((2 ^ 21 : ℕ) : ZMod (2 ^ 14)) = 0 by decide, zero_mul, add_zero, ZMod.natCast_zmod_val]
    exact congrArg v (Fin.ext (by simp only; omega))
  · rw [show ∀ a b : ℕ, a < 2 ^ 14 → (a + 2 ^ 21 * b) / 2 ^ 21 = b from fun a b _ => by omega, ZMod.natCast_zmod_val]
    exacts [congrArg v (Fin.ext (by simp only; omega)), h0]

/-- The shares of the two parties sum to the values of `X`, whose first attempt has the nonce 0, and pads clear the nonce of party 1. -/
structure Tried (g : ℕ → Fetched) (X : Batch) : Prop where
  load : (g 0).batch.1 + (g 1).batch.1 = X.M
  rows : (g 0).batch.2.1 + (g 1).batch.2.1 = (X.total Size.small.row).2.1
  first : (g 0).batch.2.2 0 + (g 1).batch.2.2 0 = (X.total Size.small.row).2.2 0
  vals : (X.tries 0).x = 0 ∧ (X.tries 0).E = 2 ^ 41 ∧ (X.tries 0).r = 0
  pub : (g 1).pub 0 = (g 0).pub 0
  nonce : (g 0).nonce true 0 = -(g 0).pub 0 ∧ (g 1).nonce false 0 = 0
  rest : ∀ i ≤ 1, (g i).dithers 0 = 0 ∧ (g i).pads.2 = 0
variable {f g : ℕ → Fetched} {x : Keying} {X : Batch} {i : ℕ}
abbrev hold (x : Keying) : Holding τ := ⟨keyOn x, com⟩
abbrev bat (x : Keying) : Task := .batch 0 (hold x) {0, 1} .small
def m1 (f g : ℕ → Fetched) (x : Keying) (i : ℕ) : Machine := fetched (held f x i) 1 false (g i)
def bm (f g : ℕ → Fetched) (x : Keying) (i : ℕ) (L : List In) : Machine := (m1 f g x i).set 1 (Run.batch 1 (bat x) 0 (hold x) L)
variable (D : Auth) (dw : Slot → Fin 768 → Fp) (msg : Bytes)
def lm (f g : ℕ → Fetched) (x : Keying) (i : ℕ) : Machine :=
  { (m1 f g x i).set 1 none with loaded := update (m1 f g x i).loaded 1 (some ⟨bat x, 1, 0, hold x, D, dw⟩) }
def sm (f g : ℕ → Fetched) (x : Keying) (i : ℕ) : Machine := { lm D dw f g x i with spent := insert (1, 0) (m1 f g x i).spent }
def om (f g : ℕ → Fetched) (x : Keying) (i : ℕ) (c : Option Pick) (L : List In) : Machine := (sm D dw f g x i).set 2 (Run.online 1 0 msg c L)
theorem got_1 : (m1 f g x i).got 1 false = g i := by simp [m1, fetched_got]
theorem got_0 : (m1 f g x i).got 0 false = f i := by simp [m1, fetched_got, held, Machine.store, Machine.set]
theorem stored_0 : (held f x i).stored 0 = some ⟨hold x, false, 0, 0⟩ := by simp [held, Machine.store]
theorem stored_1 : (m1 f g x i).stored 0 = some ⟨hold x, false, 0, 0⟩ := stored_0 (f := f) (i := i)
theorem bm_step (L y) : (bm f g x i L).step i 1 (.inr y) = (bm f g x i L).batch i 1 1 (bat x) 0 (hold x) (y :: L) := by
  simp only [Machine.step, bm, set_runs]
theorem om_step (c L y) : (om D dw msg f g x i c L).step i 2 (.inr y) = (om D dw msg f g x i c L).online i 2 1 0 msg c (y :: L) := by
  simp only [Machine.step, om, set_runs]
theorem loaded_1 : (sm D dw f g x i).loaded 1 = some ⟨bat x, 1, 0, hold x, D, dw⟩ := by simp [sm, lm]
abbrev tr (g : ℕ → Fetched) (x : Keying) (i : ℕ) : Attempt := (g i).attempt ((bat x).first i) .small 0 0
abbrev spot (x : Keying) (L : List In) : rounds.At := Place.at ⟨1, bat x, some (0, msg), L ++ [.loaded D dw]⟩
theorem b₀ (i) (z : Prep) {N} (may : z.may clean i 1 (bat x) false = some N) (old : z.drawn 1 = some g) (B) :
    Sends i ((held f x i).step i 1 (.inl (.other (.batch 1 0 {0, 1} .small)))) z (z.give i 1 false g) B none [] (bm f g x i [])
      (Place.at ⟨1, bat x, none, []⟩) ((g i).batch.first ((bat x).weight Fp i • (f i).dealt.1) fun a =>
        packed 0 ((g i).lifted ((bat x).first i) .small a)) := by
  have e (z) : Run i ((m1 f g x i).batch i 1 1 (bat x) 0 (hold x) []) z B = Run i (bm f g x i []).quiet z
      (B.act clean i (.send (Place.at ⟨1, bat x, none, []⟩) ((g i).batch.first ((bat x).weight Fp i • (f i).dealt.1) fun a =>
        packed 0 ((g i).lifted ((bat x).first i) .small a)))).2 := (run_ora ..).trans (run_send _ (by
    rw [got_1, show (m1 f g x i).sh 0 = (f i).dealt.1 by simp [Machine.sh, stored_1, got_0]]; rfl) _)
  refine ⟨B.heads, ?_⟩
  simp only [Machine.step, Machine.start, stored_0, Option.elim]
  exact mem_fetch may old (mem_of_eq (e _))
theorem b₁ (i) (z B) : Run i ((bm f g x i []).step i 1 (.inr (.loaded D dw))) z B = Run i (bm f g x i [.loaded D dw]).quiet z
    (B.act clean i (.commit (Place.at ⟨1, bat x, none, [.loaded D dw]⟩) ((g i).batch.check D))).2 := by
  rw [bm_step, bm, bm, ← set_set (m1 f g x i) 1 (Run.batch 1 (bat x) 0 (hold x) []) (Run.batch 1 (bat x) 0 (hold x) [.loaded D dw])]
  exact run_commit _ (by rw [show ((m1 f g x i).set 1 _).got = (m1 f g x i).got from rfl, got_1]) _
theorem b₂ (y) : (bm f g x i [y]).step i 1 (.inr .committed) =
    (bm f g x i [y]).given (act (.release (Place.at ⟨1, bat x, none, [y]⟩))) (bm f g x i [.committed, y]).quiet := by
  rw [bm_step, bm, bm, ← set_set (m1 f g x i) 1 (Run.batch 1 (bat x) 0 (hold x) [y]) (Run.batch 1 (bat x) 0 (hold x) [.committed, y])]; rfl
theorem b₃ (hi : i = 0 ∨ i = 1) (z B) (p : Passed B (Place.at ⟨1, bat x, none, [.loaded D dw]⟩)) :
    Ends i ((bm f g x i [.committed, .loaded D dw]).step i 1 (.inr .go)) z B none [] (lm D dw f g x i) := ⟨_, mem_of_eq (by
  rw [bm_step]; refine (run_passes hi p).trans ?_
  rw [bm, set_set]; rfl)⟩
theorem o₀ (i) (z B) : Sends i ((lm D dw f g x i).step i 2 (.inl (.sign (request (keyOn x) msg)))) z z B none [.release []]
    (om D dw msg f g x i none []) (spot D dw msg x []) (Field.W.of ((tr g x i).openW ((bat x).first i) (dw 0))) := ⟨B.heads ++ [.follow 1], mem_of_eq (by
  have : (lm D dw f g x i).step i 2 (.inl (.sign (request (keyOn x) msg))) = (sm D dw f g x i).online i 2 1 0 msg none [] :=
    if_pos ⟨⟨_, loaded_1 (f := f) (g := g) (x := x) (i := i) D dw, rfl, rfl⟩, id⟩
  rw [this, Machine.online, loaded_1]
  exact (run_ora ..).trans ((run_act ..).trans (run_send _ (by rw [show (sm D dw f g x i).got = (m1 f g x i).got from rfl, got_1]; rfl) _)))⟩
theorem o₁ (i) (z B W) (hW : unpack W + (tr g x i).pub = 0) : Sends i ((om D dw msg f g x i none []).step i 2 (.inr (.W W))) z z B none []
    (om D dw msg f g x i (pick0 0) [.W W]) (spot D dw msg x [.W W]) (Field.v.of (∑ k, vCoef Size.small.row (pick0 0).c D.1 k * (tr g x i).test k +
      if (bat x).first i then vConst Size.small.row (pick0 0).c D.1 else 0)) := ⟨B.heads, mem_of_eq (by
  rw [om_step, Machine.online, show (om D dw msg f g x i none []).loaded 1 = _ from loaded_1 (f := f) (g := g) (x := x) (i := i) D dw]
  refine (run_ora ..).trans ((law_then (law_digest (fun _ _ => rfl) ..) _).trans ?_)
  simp only [Attempt.openV, LawfulMonad.bind_assoc, pure_bind]
  refine (law_then (law_pick (fun _ _ => rfl) ..) _).trans ?_
  rw [show (om D dw msg f g x i none []).got = (m1 f g x i).got from rfl, got_1, show table (.expandA (hold x).key.1) = 0 from rfl,
    show (bat x).size = .small from rfl, hW, pick_table]
  refine (run_act ..).trans ?_
  rw [om, set_set]; rfl)⟩
theorem o₂ (i) (z B W v p) : Sends i ((om D dw msg f g x i (some p) [.W W]).step i 2 (.inr (.v v))) z z B none []
    (om D dw msg f g x i (some p) [.v v, .W W]) (spot D dw msg x [.v v, .W W])
      (Field.masked.of ((tr g x i).openCheck Size.small.row D.1 p.c (dw 0) W v)) := ⟨B.heads, mem_of_eq (by
  rw [om_step, Machine.online, show (om D dw msg f g x i _ _).loaded 1 = _ from loaded_1 (f := f) (g := g) (x := x) (i := i) D dw]
  exact (run_ora ..).trans ((run_send _ (by rw [show (om D dw msg f g x i _ _).got = (m1 f g x i).got from rfl, got_1]) _).trans
    (by beta_reduce; rw [om, set_set]; rfl)))⟩
theorem o₃ (i) (z B W v σ p) (h : (f i).dealt.2 = 0) (h' : (g i).pads.2 = 0) :
    Sends i ((om D dw msg f g x i (some p) [.v v, .W W]).step i 2 (.inr (.sum σ))) z z B none []
    ((sm D dw f g x i).set 2 none) (spot D dw msg x [.sum σ, .v v, .W W]) (Field.z.of ((tr g x i).respond p.c 0 σ)) := ⟨B.heads, mem_of_eq (by
  have sq : (om D dw msg f g x i (some p) [.v v, .W W]).sq 0 = 0 := by
    simp [Machine.sq, show (om D dw msg f g x i (some p) [.v v, .W W]).stored 0 = _ from stored_1 (f := f) (g := g) (x := x) (i := i),
      show (om D dw msg f g x i _ _).got = (m1 f g x i).got from rfl, got_0, h, modq_zero]
  rw [om_step, Machine.online, show (om D dw msg f g x i _ _).loaded 1 = _ from loaded_1 (f := f) (g := g) (x := x) (i := i) D dw]
  exact (run_ora ..).trans ((run_send _ (by
    simp only [sq, show (om D dw msg f g x i _ _).got = (m1 f g x i).got from rfl, got_1, h', smul_zero, add_zero]; rfl) _).trans
    (by beta_reduce; rw [om, set_set]; rfl)))⟩
theorem hints_any (r k c z) : hintsFor ⟨r, 0, Witness.key0.2⟩ c z (bucket (offsetBy 0 0 k)) = fun _ => false := hints_zero k c z
theorem g₁ {key : Key} (hk : key.2 = Witness.key0.2) (m : Machine) (pub W Z) (hW : unpack W + pubDigits .small 0 pub = 0) (hZ : Moulin.reduce Z + liftVec Size.small.lift₁ pub.1 0 = 0) (z B) :
    Run 0 (m.gather 3 key msg .small pub W Z) z B = .pure (((none, [.signature (sig0 (pick0 0).offset)]), m.set 3 none), z, B) := by
  refine (run_ora ..).trans ((law_then (law_digest (fun _ _ => rfl) ..) _).trans ((law_then (law_pick (fun _ _ => rfl) ..) _).trans ?_))
  rw [show table (.expandA key.1) = 0 from rfl, hW, pick_table]
  refine (law_then (law_plain (g := table) (fun _ _ => rfl) (noDraw_assemble _ _ _ _ _ _ _) (plain_assemble _ _ _ _ _ _ _) _) _).trans ?_
  simp only [assemble, hW, hZ, zero_add, hk, hints_any, Hop.eval_bind, Hop.eval_pure]
  exact congrArg (fun o : Option Sig => PMF.pure (((none, o.toList.map (Note.signature (τ := τ))), m.set 3 none), z, B))
    (if_pos (accepts_table msg (blank table) (ora <| .hash ·) (fun _ => rfl) _ _))
theorem app_zero' (v : Vec 5 Fq) : Mat.app 0 v = 0 := funext fun _ => by simp [Mat.app, ringMul]
theorem cross_zero (ρ y) : cross ρ 0 y = 0 := funext fun _ => by simp [cross, paired, elt, Poly.mul]
def cmd (x : Keying) (msg : Bytes) : ℕ → Command τ
  | 0 => .keygen com (.keygen 0) | 1 => .other (.batch 1 0 {0, 1} .small) | 2 => .sign (request (keyOn x) msg)
  | _ => .coordinate (request (keyOn x) msg)
theorem one : One (cmd x msg) := ⟨(1, 0), fun n _ _ _ ⟨_, _⟩ e => by rcases n with _ | _ | _ | n <;> cases e; rfl⟩
theorem pair1 (a L) : Pair01 ⟨1, bat x, a, L⟩ := ⟨rfl, empty_subset _⟩
theorem first_0 : (bat x).first 0 = true := decide_eq_true fun _ _ => Nat.zero_le _
theorem first_1 : (bat x).first 1 = false := decide_eq_false fun h => absurd (h 0 (mem_insert_self ..)) (by omega)
theorem weights : (bat x).weight Fp 0 + (bat x).weight Fp 1 = 1 := by
  have r₀ : rank {0, 1} 0 = 1 := by decide
  have r₁ : rank {0, 1} 1 = 2 := by decide
  simp only [Task.weight, lagrange, hold, com, show ({0, 1} : Finset ℕ).erase 0 = {1} by decide, show ({0, 1} : Finset ℕ).erase 1 = {0} by decide,
    prod_singleton, r₀, r₁]
  norm_num
theorem admitted : Accepts Size.small.row (2 ^ 41) 0 := by
  unfold Accepts Admitted; decide +kernel
theorem notedOn_add {w : Log (scheme caps)} {p : Session τ} {y o l} (h : ∀ σ, ¬ w.Noted p.i p.run (.signature σ)) :
    Witness.NotedOn (w.add (.step p.i p.run (.inr y) o l)) p y := fun _ _ _ σ m s =>
  (List.mem_cons.1 m).elim (fun e => by cases e; rfl) fun m => (h σ ⟨_, _, _, m, s⟩).elim
theorem chained {sum : List In → Val → Prop} {W v σ Z} (h₁ : sum [] (Field.W.of W)) (h₂ : sum [.W W] (Field.v.of v))
    (h₃ : sum [.v v, .W W] (Field.masked.of σ)) (h₄ : sum [.sum σ, .v v, .W W] (Field.z.of Z)) : Witness.Chained sum W Z :=
  ⟨_, _, _, _, h₁, (Field.of_self .W _).symm, h₂, by rw [Field.of_self]; exact h₃, by rw [Field.of_self, Field.of_self]; exact h₄,
    (Field.of_self .z _).symm⟩
theorem can_sign (K : Keyed f x) (T : Tried g X) {live : Lives} (hl : live 1 0) {c : Config (scheme caps)} {b : Prep} {N B notes}
    (hn : b.named 1 = some (bat x, N)) (hd : b.drawn 1 = some g) (hf : ∀ i, (i, 1, false) ∉ b.fetched) (F : Fresh B 16)
    (A : At (cmd x msg) c (upto 1) notes (two (held f x 0) (held f x 1)) b B) (h₃ : ∀ y, (0, 3, y) ∉ notes) :
    Can live (sign (keyOn x) ((g 0).pub 0) msg) c fun _ c' => (∃ k, Told (cmd x msg) c'.log (update (upto 3) 0 4)
      ((0, 3, .signature (sig0 k)) :: (1, 2, .release []) :: (0, 2, .release []) :: notes)) ∧
      Witness.Built c'.log id c'.state (Witness.shown c'.shared.2 clean msg) 0 ⟨hold x, 0, 3⟩ (request (keyOn x) msg) := by
  let y := X.tries 0; let ρ := Size.small.row; let pub := (g 0).pub 0
  have l₀ : (g 0).lifted true .small 0 = (-liftVec Size.small.lift₁ pub.1 0, -liftVec Size.small.lift₂ pub.2 0) := by
    rw [Fetched.lifted, T.nonce.1, (T.rest 0 (by omega)).1]; exact Prod.ext (liftVec_neg ..) (liftVec_neg ..)
  have l₁ : (g 1).lifted false .small 0 = 0 := by
    rw [Fetched.lifted, T.nonce.2, (T.rest 1 le_rfl).1]; exact Prod.ext (funext fun _ => lift_zero _) (funext fun _ => lift_zero _)
  let W : Fin 768 → Fp := packed 0 ((g 0).lifted true .small 0)
  have hW : unpack W + pubDigits .small 0 pub = 0 := by
    simp only [W, packed, l₀, unpack_pack, pubDigits, app_zero', zero_add]; exact phase_neg _
  have mw : ((g 0).batch.2.2 0).2.2 + ((g 1).batch.2.2 0).2.2 = y.mw := congrArg (·.2.2) T.first
  have ts : ((g 0).batch.2.2 0).2.1 + ((g 1).batch.2.2 0).2.1 = y.test ρ X.M.1 := congrArg (·.2.1) T.first
  have rs : ((g 0).batch.2.2 0).1 + ((g 1).batch.2.2 0).1 = ((X.total ρ).2.2 0).1 := congrArg (·.1) T.first
  refine (two_round (a := none) (one msg) A F nofun
    (fun B _ => b₀ (N := N) 0 b (by simp [Prep.may, hn, hf, clean, Task.S]) hd B)
    (fun B _ => b₀ (N := N) (g := g) 1 _ (by simp [Prep.may, Prep.give, hn, hf, clean, Task.S]) (by simp [Prep.give]) B) (pair1 _ _) rfl
    (fun t e => by cases e; exact ⟨rfl, rfl, rfl⟩) fun _ => trivial).then ?_
  rintro _ c ⟨rfl, B, F, A⟩
  rw [bump_two] at A
  rw [first_0, first_1, (K.wide 0 (by omega)).2, (K.wide 1 le_rfl).2]
  generalize e : (g 0).batch.first _ _ + (g 1).batch.first _ _ = d
  have hD : d .load = x.M - X.M := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.load ≠ .dw by decide), add_zero]
    rw [← add_sub_add_comm, ← add_smul, weights, one_smul, T.load]
  have hw : d .dw 0 = W - y.mw := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.dw ≠ .load by decide), zero_add, l₁,
      Witness.packed_zero]
    rw [← mw]; abel
  dsimp only
  generalize d .load = D at hD
  generalize d .dw = dw at hw
  have hD₁ : D.1 = -X.M.1 := by rw [hD, Prod.fst_sub, K.key, zero_sub]
  refine (two_vow (one msg) A F (b₁ D dw 0 _) (b₁ D dw 1 _) (b₂ _) (b₂ _) (pair1 _ _) rfl rfl (by
    rw [← BatchShare.check_add, BatchShare.check, Prod.snd_add, Prod.fst_add, T.rows]
    refine (Batch.check_total X ρ D).trans (sum_eq_zero fun j _ => ?_)
    simp [keyError, hD, K.key, K.tag])).then ?_
  rintro _ c ⟨B, p, F, A⟩
  refine (two_both (one msg) A F p (b₃ D dw (.inl rfl) _) (b₃ D dw (.inr rfl) _)).then ?_
  rintro _ c ⟨B, F, A⟩
  refine (two_sum (a := none) (j := 25) (one msg) A (F.mono (by norm_num)) nofun (fun B _ => o₀ D dw msg 0 _ B) (fun B _ => o₀ D dw msg 1 _ B)
    (pair1 _ _) rfl (fun t e => by cases e; exact ⟨rfl, rfl, rfl⟩) fun _ => hl).then ?_
  rintro _ c ⟨rfl, B₁, ⟨s₁, -⟩, F, A⟩
  rw [bump_two] at A
  have eW : (tr g x 0).openW ((bat x).first 0) (dw 0) + (tr g x 1).openW ((bat x).first 1) (dw 0) = W := by
    simp only [Attempt.openW, Fetched.attempt, first_0, first_1, hw, if_true, Bool.false_eq_true, if_false, ← mw]; abel
  simp only [← Field.of_add, Field.of_self, eW] at s₁ ⊢
  refine (two_sum (a := none) (one msg) A F nofun (fun B _ => o₁ D dw msg 0 _ B W hW)
    (fun B _ => o₁ D dw msg 1 _ B W (by rw [← hW]; exact congrArg (unpack W + pubDigits _ _ ·) T.pub)) (pair1 _ _) rfl nofun fun _ => trivial).then ?_
  rintro _ c ⟨rfl, B₂, s₂, F, A⟩
  generalize pick0 0 = p at A s₂ ⊢
  have eV : (∑ k, vCoef ρ p.c D.1 k * (tr g x 0).test k + if (bat x).first 0 then vConst ρ p.c D.1 else 0) +
      (∑ k, vCoef ρ p.c D.1 k * (tr g x 1).test k + if (bat x).first 1 then vConst ρ p.c D.1 else 0) =
      vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k := by
    simp only [first_0, first_1, if_true, Bool.false_eq_true, if_false, add_zero, ← ts, Fetched.attempt, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  have v41 : vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k = 2 ^ 41 := by
    have gm : D.1.gamma = -X.M.1.gamma := by
      rw [eq_neg_iff_add_eq_zero, ← KeyVec.gamma_add, hD₁, neg_add_cancel]; exact funext fun _ => congrFun ungroup_zero _
    simp [vConst, Fintype.sum_sum_type, Try.test, y, T.vals.1, T.vals.2.1, T.vals.2.2, gm, modP, cross_zero, vCoef]
    norm_num
  simp only [← Field.of_add, Field.of_self, ρ, eV] at s₂ ⊢
  refine (two_sum (a := none) (one msg) A F nofun (fun B _ => o₂ D dw msg 0 _ B _ _ _) (fun B _ => o₂ D dw msg 1 _ B _ _ _) (pair1 _ _) rfl
    nofun fun _ => trivial).then ?_
  rintro _ c ⟨rfl, B₃, s₃, F, A⟩
  have eM (v) (hv : v = vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k) :
      (tr g x 0).openCheck ρ D.1 p.c (dw 0) W v + (tr g x 1).openCheck ρ D.1 p.c (dw 0) W v = -y.Δ.2.1 := by
    have z : y.errors ρ X.M.1 D.1 p.c (W - dw 0) v = 0 := (Try.errors_eq_zero ..).2
      ⟨by rw [hw, sub_sub_cancel], hv, by rw [hv, v41, T.vals.2.2]; exact admitted⟩
    simp only [Attempt.openCheck, Fetched.attempt]
    rw [← Cover.masked_add, rs, Batch.masked_total, z]; simp [y]
  simp only [← Field.of_add, Field.of_self, ρ, eM _ rfl] at s₃ ⊢
  refine (two_sum (a := none) (one msg) A F nofun
    (fun B _ => o₃ D dw msg 0 _ B _ _ _ _ (congrArg Prod.snd (K.wide 0 (by omega)).2) (T.rest 0 (by omega)).2)
    (fun B _ => o₃ D dw msg 1 _ B _ _ _ _ (congrArg Prod.snd (K.wide 1 le_rfl).2) (T.rest 1 le_rfl).2) (pair1 _ _) rfl nofun fun _ => trivial).then ?_
  rintro _ c ⟨rfl, B, s₄, F, A⟩
  have eZ : Moulin.reduce ((tr g x 0).respond p.c 0 (-y.Δ.2.1) + (tr g x 1).respond p.c 0 (-y.Δ.2.1)) + liftVec Size.small.lift₁ pub.1 0 = 0 := by
    simp only [Attempt.respond, Fetched.attempt, first_0, first_1, l₀, l₁, scale_zero, add_zero, Prod.fst_zero]
    rw [add_add_add_comm, ← Cover.shares_cover_add, rs, Batch.cover_total, add_neg_cancel, Cover.cover_zero, add_zero,
      show embed 0 = 0 from funext fun _ => by simp [embed], add_zero, reduce_embed, neg_add_cancel]
  simp only [← Field.of_add, Field.of_self] at s₄ ⊢
  refine (can_go (x := .inl (.coordinate (request (keyOn x) msg))) (i := 0) (n := 3) (o := none) (l := []) (one msg) A (fun t e => by cases e; exact ⟨rfl, rfl⟩) trivial (mem_pure _)).then fun _ _ ⟨_, A⟩ => ?_
  refine (can_log (x := .inr _) (o := none) (l := [.signature (sig0 (pick0 0).offset)])
    (m' := (((sm D dw f g x 0).set 2 none).set 3 (Run.gathering (keyOn x) msg)).set 3 none) (b' := (b.give 0 1 false g).give 1 1 false g) (B' := B) (one msg) A
    nofun trivial (mem_of_eq (by simp only [update_self, two_zero, Machine.step, set_runs]; exact g₁ msg (keyOn_snd x) _ _ _ _ hW eZ _ _))).then ?_
  rintro _ c' ⟨⟨-, A'⟩, e⟩
  refine .pure ⟨⟨_, A'.told⟩, 1, 0, .small, pub, W, _, rfl, by
    rw [e, add_zero]; exact notedOn_add (p := ⟨hold x, 0, 3⟩) fun σ q => by simpa [h₃] using (A.told.noted ..).1 q, fun i hi _ => ?_⟩
  have st : (c'.state i).loaded 1 = some ⟨bat x, 1, 0, hold x, D, dw⟩ ∧ (c'.state i).got 1 false = g i := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by simpa [request] using hi
    · rw [A'.state, update_self]; exact ⟨loaded_1 (f := f) (g := g) (i := 0) D dw, got_1 (f := f) (x := x)⟩
    · rw [A'.state, update_of_ne one_ne_zero, update_of_ne one_ne_zero, two_one]; exact ⟨loaded_1 (f := f) (g := g) (i := 1) D dw, got_1 (f := f) (x := x)⟩
  refine ⟨_, st.1, rfl, rfl, rfl, ?_, ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by simpa [request] using hi
    exacts [by rw [st.2], by rw [st.2]; exact T.pub]
  rw [A'.shared]
  exact chained ((s₄.2 _ (by simp [Witness.rankOf, Place.at])).trans ((s₃.2 _ (by simp [Witness.rankOf, Place.at])).trans
    ((s₂.2 _ (by simp [Witness.rankOf, Place.at])).trans s₁))) ((s₄.2 _ (by simp [Witness.rankOf, Place.at])).trans
    ((s₃.2 _ (by simp [Witness.rankOf, Place.at])).trans s₂.1)) ((s₄.2 _ (by simp [Witness.rankOf, Place.at])).trans s₃.1) s₄.1
end MoulinUnaided.Joined.Path
