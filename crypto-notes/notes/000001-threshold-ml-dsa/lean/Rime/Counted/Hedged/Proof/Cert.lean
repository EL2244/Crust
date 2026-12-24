import Rime.Counted.Hedged.Proof.Low
import Rime.Counted.Proof.Forgery.Cert
open Cost Rime.Counted.Library.Programs Rime.Counted.Outer Rime.Counted.Protocol Rime.Model Rime.Shake.Identity
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs route pull asked)
open Cost.Data (code)
open Rime.Counted.Library.Programs (split)
open Rime.Counted.Hedged (Hedges)
open scoped ENNReal
open Rime.Counted.Outer
variable {x : Caps} {E : Library} {φ : Fees} {κ : Dues} {δ : ℝ≥0∞} {θ : Ghost x} {v w t : Val} {j : ℕ} {use : Bool} {i : HonestParty x.G}

theorem want_made' (i : HonestParty x.G) : Made 800 fun c => ∀ E φ [Lends E x φ], ∀ δ κ [Scheme E x κ] use j (y : Shake.Want x.ρ.n) s t,
    y.2.1.1.length + y.2.1.2.length ≤ 128 → held use i φ j s t → Cost.Ex E δ (below E x φ) (pair (Cost.Data.code (2, y)) t) ((layer' x use i).host (.inr y) s)
      (Cost.both (sized (α := Option Bytes) (2 ^ 23 + 3)) (held use i φ (j + 1))) c (φ.req + κ.sign + boxed' x φ + 5500) := by
  apply Exists.intro; refine ⟨fun E φ L δ κ _ use j ⟨m, ⟨a, y⟩, rnd⟩ s t hl hs => ?_, ?_⟩
  · have e : (layer' x use i).host (.inr (m, (a, y), rnd)) s = (·, s) <$> if m = i.1 then signer' ((a, y), rnd) else
        if ¬ Honest (G := x.G) m then pure (Outer.whole none) else sample (unif Key) >>= fun r => (x.S.sign (s.1 m) a y r).via hash := by
      refine (split_host (L := forger x.C x.S use i) _ _).trans ?_
      change Prog.via _ (ite _ _ (ite _ _ _)) = _
      have l : ¬ 256 ≤ a.length := by dsimp only at hl; omega
      simp only [Honest, not_not, l, or_false]
      by_cases g : m = i.1
      · simp only [g, if_true]; rfl
      · by_cases g' : m ∈ x.W₀.C
        · simp only [g, g', if_true, if_false]; rfl
        · simp only [g, g', if_false]; exact (via_map _ _ _).trans (congrArg _ (asked_eq _))
    rw [e]
    have := Fact.mk hl
    have {v} : Ev E v i.1 (sized 4) (Protocol.fixed i.1 4) 4 := ev_fixed (party_size L.row _) ⟨rfl, party_size L.row _⟩
    have up := hs.mono
    obtain ⟨vk, -, ht, -⟩ := hs
    let v := pair (Cost.Data.code (2, m, (a, y), rnd)) t
    have := Var.by (v := v) (c := .comp .fst (.comp .fst .snd)) (r := sized _) (a := s.1) (n := 5) (w := Cost.Data.code s.1)
      (fun _ => congrArg (fun u => Prog.ret (Val.fst u, 5)) ht) ⟨rfl, Outer.parties_size s.1⟩
    have := var_code (v := v) (y := m) arg₁ (party_size L.row m) fun _ => rfl
    have := var_code (v := v) (y := a) (.comp .fst arg₂) le_rfl fun _ => rfl
    have := var_code (v := v) (y := y) (.comp .snd arg₂) le_rfl fun _ => rfl
    have s' : (Cost.Data.code ((a, y), rnd)).size ≤ 1290 := by simp only [size_pair, Cost.Met.bytes_size, key_size]; dsimp only at hl; omega
    have : Cost.Ex E δ (below E x φ) v (signer' ((a, y), rnd)) (sized (α := Option Bytes) (2 ^ 23)) _ _ :=
      ex_ask (J := below E x φ) (z := .inl (.inr ((a, y), rnd))) (c := .pair (.num 1) rest₂) (n := 8) (b := 1293) (Ev.by rfl ⟨⟨rfl,
        (size_tag le_rfl s').trans (by unfold most; omega), fun _ e => by cases e; exact hl⟩, size_tag le_rfl s'⟩)
    have : Cost.Ex E δ (below E x φ) v (sample (unif Key) >>= fun r => (x.S.sign (s.1 m) a y r).via hash) (sized (2 ^ 16)) _ _ :=
      Outer.ex_bind ((bytes_fixed 32).spec E δ _ _ _ v) fun r u hr => have : Has (sized 258) r u := ⟨hr⟩; inferInstance
    refine Ex.mono (ex_map inferInstance fun r u hr => ev_keep (ev_id hr) up) (fun _ _ g => ⟨sized_le (by norm_num) g.1, g.2⟩) ?_
    simp only [boxed', Nat.mul_add, Chain.onto, signsPort, wd_eq, show Nat.size 32 = 6 from rfl]; omega
  · exact Sized.out.trans (by simp +ground only [wd_eq])

abbrev lenC : Code := .comp .fst (.comp .fst (.comp .snd (.comp .snd .snd)))
abbrev numC : Code := .comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))
def runC : Code := pick (.comp .fst (.comp .snd (.comp .fst .fst))) [.num 0, lenC, .ite (ap .sub lenC numC) numC (.num 0), .num 0, .num 0, .num 0] 0
instance : Sized runC 200 := ⟨by decide +kernel⟩
theorem run_ev {y : Move x.ρ x.W} {s : Kept x} {lw} (hj : j < 2 ^ 292) (hy : moveCall θ φ y v) (hb : (Cost.Data.code y).size ≤ φ.β) (hs : st θ φ j s t) :
    Ev E (pair (pair (pair (num 1) v) lw) t) () (fun _ w => w = num (runAt y s) ∧ runAt y s < 2 ^ 300) runC (φ.β + 500) := by
  have l : t.snd.snd.fst.fst = num s.2.1.runs.length ∧ s.2.1.runs.length ≤ j := hs.2.2.2.1.1
  have len {u} : Ev E (pair u t) s.2.1.runs.length (sized 293) lenC 9 :=
    Ev.by (w := t.snd.snd.fst.fst) rfl (l.1 ▸ sized_num.2 ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩)
  have none (k : ℕ) (e : v.fst = num (k + 3)) (hk : k ≤ 2) (e' : runAt y s = 0) : Ev E (pair (pair (pair (num 1) v) lw) t) ()
      (fun _ w => w = num (runAt y s) ∧ runAt y s < 2 ^ 300) runC (φ.β + 500) := by
    rw [e']
    have : (k + 3).size ≤ 3 := Nat.size_le.2 (by omega)
    have : (k + 3 + 1) * (7 + 3 * (k + 3).size + 6) ≤ 6 * 22 := Nat.mul_le_mul (by omega) (by omega)
    exact (Ev.pick (k := k + 3) (m := 7) (c := .num 0) (by rw [← e]; rfl) (by interval_cases k <;> rfl) (Ev.by (n := 1) rfl ⟨rfl, by decide⟩)).le (by omega)
  cases y with
  | name p => obtain ⟨u, rfl, -⟩ := hy; exact (Ev.pick (k := 0) (m := 7) rfl rfl (Ev.by (n := 1) rfl ⟨rfl, Nat.two_pow_pos _⟩)).le (by simp +ground only; omega)
  | start a =>
    obtain rfl : v = _ := hy.1
    exact (Ev.pick (k := 1) (m := 7) rfl rfl (len.as fun _ g => ⟨(sized_num.1 g).1, by change s.2.1.runs.length < _; omega⟩)).le (by simp +ground only; omega)
  | deliver m r =>
    obtain rfl : v = _ := hy.1
    have sm : m.size + 1 ≤ φ.β := (le_pair (le_pair hb).2).1
    have M : Ev E (pair (pair (pair (num 1) (Cost.Data.code (Move.deliver m r : Move x.ρ x.W))) lw) t) m (sized φ.β) numC 9 :=
      Ev.by rfl (sized_num.2 ⟨rfl, sm⟩)
    refine (Ev.pick (k := 2) (m := 7) rfl rfl ((Strings.sub_ev len M).branch (p := m < s.2.1.runs.length)
      (fun _ u => by rw [(sized_num.1 u).1]; simp; omega) (fun g => M.as fun _ u => ?_) fun g => Ev.by (n := 1) rfl ?_)).le (by simp +ground only; omega)
    · simp only [runAt, if_pos g]; exact ⟨(sized_num.1 u).1, by omega⟩
    · rw [show runAt (.deliver m r) s = 0 from if_neg g]; exact ⟨rfl, Nat.two_pow_pos _⟩
  | recover => exact none 0 (hy.1 ▸ rfl) (by decide) rfl
  | ack => exact none 1 (hy.1 ▸ rfl) (by decide) rfl
  | request => exact none 2 (hy.1 ▸ rfl) (by decide) rfl
theorem st_same {φ' : Fees} {s} (h : st θ φ j s t) (e : φ'.β = φ.β) : st θ φ' j s t := by
  obtain ⟨⟩ := φ; obtain ⟨⟩ := φ'; cases e; exact h
theorem fresh_at [Lends E x φ] {m : ℕ} (g : w = num m ∧ m < 2 ^ 300) :
    Vias E δ (widePort θ (above' φ)) (widePort θ φ) w (Identity.fresh m) freshCode := by rw [g.1]; exact fresh_vias g.2
theorem call_same {φ' : Fees} {y} (h : moveCall θ φ y v) (e : φ'.β = φ.β) : moveCall θ φ' y v := by
  obtain ⟨⟩ := φ; obtain ⟨⟩ := φ'; cases e; exact h
def moveCode' (x : Caps) : Code := .comp (.pair (.comp .fst (.comp .fst .snd)) (.pair (.comp .fst (.comp .snd .fst))
  (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd .snd)))) (.pair .id (.comp (viaCode (viaCode
    (.serve sendReduction.host (servingCode x)) runC freshCode) (.num 0) (wideCode x)) (prepC x)))
theorem β_with (φ : Fees) (a b c d e f : ℕ) : ({ φ with call := a, big := b, cell := c, op := d, bit := e, long := f } : Fees).β = φ.β := rfl
theorem low_β (φ : Fees) : (lowFees φ).β = φ.β := β_with φ _ _ _ φ.op _ _
theorem above_β (φ : Fees) : (above' φ).β = φ.β := β_with φ _ _ _ φ.op _ _
theorem text_β (φ : Fees) : (textFees φ).β = φ.β := β_with φ _ _ φ.cell _ _ _
theorem move_ex' [L : Lends E x φ] [Tolled E φ] {y : Move x.ρ x.W} {s} (hj : j < 2 ^ 290) (hb : (Cost.Data.code y).size ≤ φ.β) (hs : held use i φ j s t) :
    Cost.Ex E δ (below E x φ) (pair (pair (num 1) (Cost.Data.code y)) t) ((layer' x use i).host (.inl (.inr y)) s) (Cost.both (moveReply y) (held use i φ (j + 1)))
           (moveCode' x) (moveSteps x (above' (lowFees φ)) + φ.β + 630800) := by
  obtain ⟨vk, P, ht, hl, hs⟩ := hs
  have L' := lends_low (h := L)
  have j₂ : 2 * j < 2 ^ 292 := by omega
  have e₁ : (above' (lowFees φ)).β = (lowFees φ).β := above_β _
  have e₂ : (textFees (lowFees φ)).β = (lowFees φ).β := text_β _
  have e₀ : (textFees (above' (lowFees φ))).β = (textFees (lowFees φ)).β := (text_β _).trans (e₁.trans e₂.symm)
  have e₃ : (textFees (lowFees φ)).β = φ.β := e₂.trans (low_β φ)
  have hs' : st ⟨1, vk⟩ (textFees (above' (lowFees φ))) (2 * j) s.2.2.2.2 t.snd.snd := st_same hs e₀
  rw [move_eq']
  refine Ex.mono (ex_map (n' := 21) (Ex.from (prep_ev (φ := lowFees φ) (hb.trans_eq (low_β φ).symm) ht) fun _ ⟨v, e, hy⟩ => e ▸ Ex.via (H := via_low (h := L))
    (h := Ex.via (H := Via.of (run_ev (φ := textFees (lowFees φ)) j₂ (call_same hy e₂) (hb.trans_eq e₃.symm) hs) fun _ g => fresh_at g)
      (h := move_mid (ψ := above' (lowFees φ)) (L := lends_text (h := lends_above (h := L'))) P hj (call_same hy e₁) hl hs')))
    fun a w ⟨⟨g, g'⟩, g''⟩ => Ev.by rfl ⟨g, vk, P, ht, g', st_same (φ := textFees (above' (lowFees φ))) g'' e₀.symm⟩) (fun _ _ => id) ?_
  omega

def handCode : Code := .ite .id (.pair (.comp format_made.code (.comp .fst .snd)) (.comp .snd .snd)) (.pair (.num 1) (.num 1))
instance : Sized handCode 150 := ⟨by
  have : format_made.code.size ≤ 120 := Sized.out
  simp only [handCode, Code.size, Nat.size_one]; omega⟩
theorem hand_ev {o : Option (Signed × Bytes)} {b : ℕ} (hb : b < 2 ^ 259) (h : sized b o w) : Ev E w (handIn o) (sized (b + 20)) handCode (13 * b + 5200) := by
  obtain ⟨rfl, l⟩ := h
  rcases o with _ | ⟨⟨a, y⟩, z⟩
  · exact ⟨pair (num 1) (num 1), 1 + 5 + 1, run_else rfl rfl, ⟨rfl, by change 5 ≤ _; omega⟩, by omega⟩
  · change 2 + ((Cost.Data.code a).size + (Cost.Data.code y).size + 1 + (Cost.Data.code z).size + 1) + 1 ≤ b at l
    obtain ⟨u, n, e, ⟨rfl, q⟩, q'⟩ := (format_made.spec E ((Cost.Data.code a).size + (Cost.Data.code y).size) a y _ _ rfl rfl le_rfl).out
    have := Outer.wd_le (show (Cost.Data.code a).size + (Cost.Data.code y).size < 2 ^ 290 by omega)
    refine ⟨pair (Cost.Data.code (format a y)) (Cost.Data.code z), 1 + (3 + n + 1 + 3 + 1) + 1, ?_, ⟨rfl, by rw [Val.size]; omega⟩, by omega⟩
    refine run_then rfl nofun ?_
    change Prog.bind (Prog.bind (run E format_made.code (pair (Cost.Data.code a) (Cost.Data.code y))) _) _ = _
    rw [e]; rfl

def HedCert (x : Caps) (s : ℕ) (p : Rates) (e : Price) (n n₀ : Uses) : Prop := ∀ use j, Each x false s fun M E φ δ N u => ∀ κ [Scheme E x κ],
  (∀ k, E.toll (.inr (3, pair (num 0) k)) ≤ φ.call + φ.bit * k.size) →
  (∀ k n, n < 2 ^ 32 → E.toll (.inr (1, pair k (num (8 * n)))) ≤ (n / 136 + 2) * φ.cell + φ.bit * k.size) →
  ∃ S, CertTo E δ M (midMark x) N (dropped x (layer' x use j)) (midPort x (signing (p.at φ) (n.at x κ φ)))
    (below' E x φ) S exact (sized φ.β) exact (sized (2 * φ.β + 20)) (e.at φ + n₀.at x κ φ) (fun _ => e.at φ + u) fun _ => u
def shedded (p : Price) : Price := thru p { a := 100, call := 1 } { big := 1 } { cell := 1 } { a := 1, bit := 1 } { β := 1, long := 1 } { op := 1 }
  { a := 17000, req := 1 }
theorem shedded_at (p : Price) (φ : Fees) : (shedded p).at φ = p.at (raised φ) := by
  rw [shedded, thru_at]; congr 1; simp only [raised, Price.at, Fees.mk.injEq, true_and]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
def lifted' (p : Price) : Price := thru (thru (thru p { a := 2 ^ 10, call := 1 } { a := 2 ^ 10, big := 1 } { cell := 1 } { a := 1, bit := 1 }
  { β := 1, long := 1 } { cell := 40 } { req := 1 }) { a := 2 ^ 16, call := 1, cell := 40 } { a := 2 ^ 16, big := 1 } { a := 2 ^ 16, cell := 1 }
  { a := 1, bit := 1 } { β := 1, long := 1 } { op := 1 } { req := 1 })
  { a := lightWork + 2 ^ 23 + 2 ^ 17, call := 1, bit := 2 ^ 15 + 3 } { a := heavyWork + 2 ^ 25, call := 30, bit := 2 ^ 22 + 90 }
  { a := cellWork + 2 ^ 15, cell := 2, bit := 2 ^ 10 } { a := bitWork + 2, bit := 1 } { β := bitWork + 2, long := 1 } { op := 1 } { req := 1 }
theorem lifted_at' (p : Price) (φ : Fees) : (lifted' p).at φ = p.at (textFees (above' (lowFees φ))) := by
  rw [lifted', thru_at, thru_at, thru_at]; congr 1
  simp only [textFees, above', lowFees, Price.at, Fees.mk.injEq, true_and]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
def hedRates (x : Caps) : Rates where
  op := { a := x.b * (x.lam + 83) + x.b * (x.lam + 100) + 22600, req := 1 }
  req := shedded (plus (lifted' (plus (dearest x) { call := 1, bit := 395 })) { a := 4900000, β := 29 })
  call := { a := 80, call := 1 }
  bit₀ := 1
  bit₁ := 1
def hedEnd (x : Caps) : Price := upper { a := 5 * (x.b * (x.lam + 83) + x.b * (x.lam + 100)) + 14100 }
  (plus (shedded (lifted certPrice)) { a := 16700, β := 31 })
def hedSolver (use : Bool) (i : HonestParty x.G) : Reduction where
  first := viaCode (first_made i).code (.num 0) shedCode
  ans := .comp .ask .fst
  host := viaCode (pick tagC [.id, moveCode' x, (want_made' i).code] 0) (.num 0) shedCode
  last := .comp (.comp handCode .snd) (.pair .id (viaCode (eufReduction use i).last (.num 0) shedCode))
theorem first_same (vk) : (layer' x use i).first vk = (layer use i).first vk :=
  (split_first (L := forger x.C x.S use i) _).trans (split_first (L := Shake.forger x.C x.S use i) _).symm
theorem last_same (f s) : (layer' x use i).last f s = (layer use i).last f s :=
  (split_last (L := forger x.C x.S use i) _ _).trans (split_last (L := Shake.forger x.C x.S use i) _ _).symm
theorem boxed_raised : boxed' x (raised φ) = boxed' x φ + x.b * (x.lam + 100) := by simp only [boxed', hashFee, raised]; ring
theorem hed_cert (x : Caps) : HedCert x (2 ^ 23 + 2 ^ 20 + 2 ^ 13) (hedRates x) (hedEnd x) { sign := 1, calls := 1 } { key := 5, calls := 5 } := fun use i => by
  refine ⟨hedSolver use i, ?_, fun E φ L δ _ N u hN κ _ t₁ t₂ => ⟨fun j _ => held use i (raised φ) j, fun vk w hw => ?_, ?_, ?_, ?_⟩⟩
  · have a := Sized.out (c := sendReduction.host) (self := by unfold sendReduction sendMoves; infer_instance)
    have a : sendReduction.host.size ≤ 3000 := a.trans (by simp only [wd_eq]; decide +kernel)
    have : Sized sendReduction.host 3000 := ⟨a⟩
    have b := Sized.out (c := (hedSolver use i).host) (self := by unfold hedSolver moveCode'; infer_instance)
    have c := Sized.out (c := (hedSolver use i).last) (self := by unfold hedSolver eufReduction; infer_instance)
    have d := Sized.out (c := (hedSolver use i).first) (self := by unfold hedSolver; infer_instance)
    have e : (hedSolver use i).ans.size = 3 := rfl
    simp only [Reduction.size, size_small, Nat.reduceAdd] at *; omega
  · obtain rfl : w = Cost.Data.code vk := hw
    have := lends_raised (h := L)
    have a : Cost.Ex E δ (below E x (raised φ)) (Cost.Data.code vk) ((layer' x use i).first vk) (Cost.both exact (held use i (raised φ) 0)) _ _ :=
      first_same (use := use) (i := i) vk ▸ (first_made i).spec E (raised φ) δ κ use vk
    refine (Ex.via (H := via_shed) (h := a)).out.mono fun y z g ⟨h1, h2⟩ => ⟨h1.1, 0, h1.2, ?_⟩
    refine h2.trans (le_trans ?_ (Nat.add_le_add_right (upper_at _ _ φ).1 _))
    simp only [Price.at, Uses.at, boxed_raised]; simp only [boxed']; omega
  · rintro j - ((z | y) | y) v s t k h ⟨_, e, hc, -⟩ - <;> cases h
    obtain rfl := Sum.inl.inj e
    obtain ⟨p, q, rfl⟩ : ∃ p q, v = pair p q := by
      cases v
      exacts [absurd hc.2.1 (by cases z <;> nofun), ⟨_, _, rfl⟩]
    obtain ⟨rfl, rfl, hs⟩ : p = num 0 ∧ q = Cost.Data.code z ∧ q.size ≤ most x φ := hc
    refine .ask (x := Sum.inl (Sum.inl z)) ⟨rfl, by change 1 + (Cost.Data.code z).size + 1 ≤ _; omega⟩ fun r w hr => .ret ⟨by cases z <;> exact hr, rfl, ?_⟩
    change _ + (0 + (hashFee φ (Cost.Data.code z).size + 64 + 6)) ≤ hashFee _ (Cost.Data.code z).size
    simp only [hashFee, signing, hedRates, Rates.at, Price.at, Val.size, Val.fst, size_small]; ring_nf; omega
  · have : Tolled E φ := ⟨t₁, t₂⟩
    have := tolled_raised (E := E) (φ := φ)
    have := lends_raised (h := L)
    rintro j hj ((z | y) | y) v s t k h ⟨_, e, hc, -⟩ hs <;> obtain rfl := Sum.inl.inj e
    · exact absurd rfl h
    · obtain ⟨p, q, rfl⟩ : ∃ p q, v = pair p q := by
        cases v
        exacts [(nomatch hc.1), ⟨_, _, rfl⟩]
      obtain ⟨rfl, rfl, hb⟩ : p = num 1 ∧ q = Cost.Data.code y ∧ q.size ≤ φ.β := hc
      refine (Ex.via (H := via_shed) (h := Ex.pick (k := 1) (m := 3) rfl rfl (move_ex' (δ := δ) (φ := raised φ) (hj.trans hN) hb hs))).out.mono
        fun a z g ⟨h1, h2⟩ => ⟨h1.1, 0, h1.2, ?_⟩
      change _ ≤ (hedRates x).req.at φ + k
      simp only [hedRates, shedded_at, plus_at, lifted_at']
      change _ ≤ _ + _ + _ + 28 * φ.β + _ + _ + φ.β + _ + _ + _ + _ at h2
      generalize (dearest x).at _ = D at *
      have : (raised φ).β = φ.β := rfl
      simp only [Price.at, size_small] at *; omega
    · obtain ⟨rfl, hl⟩ := hc
      refine (Ex.via (H := via_shed) (h := Ex.pick (k := 2) (m := 3) rfl rfl ((want_made' i).spec E (raised φ) δ κ use j y s t hl hs))).out.mono
        fun a z g ⟨h1, h2⟩ => ⟨h1.1, 0, h1.2, ?_⟩
      change _ ≤ (hedRates x).op.at φ + Uses.at x _ κ φ + k
      have : (raised φ).req = φ.req + 17000 := rfl
      simp only [hedRates, Price.at, Uses.at, size_small, boxed_raised] at *; simp only [boxed'] at *; omega
  · have : Tolled E φ := ⟨t₁, t₂⟩
    have := tolled_raised (E := E) (φ := φ)
    have L' := lends_raised (h := L)
    rintro j - f _ s t k ⟨rfl, hb⟩ ⟨vk, P, -, -, hs⟩
    have k := (last_made use i).spec
    have a := (Ex.via (H := via_low (h := L')) (h := @k E _ (lends_text (h := lends_low (h := L'))) _ δ _ _ f.recoveryData _ (Cost.Data.code f.recoveryData) _ rfl P
      ⟨rfl, (le_pair hb).1⟩ hs)).after (c' := .pair (.comp .fst .fst) (.comp .snd (.comp .snd .snd))) (v := pair (Cost.Data.code f) t) (k := 9) rfl
    have a := ((last_same (use := use) (i := i) f s).trans (last_eq f s)).symm ▸ a
    refine (ex_map (Ex.via (H := via_shed) (h := a)) fun o w ho => evAfter (c' := .snd) (hand_ev (b := 2 * φ.β) (by have := L.long.2; omega) ho) rfl).out.mono
      fun a z g ⟨h1, h2⟩ => ⟨h1, ?_⟩
    have := (upper_at { a := 5 * (x.b * (x.lam + 83) + x.b * (x.lam + 100)) + 14100 } (plus (shedded (lifted certPrice)) { a := 16700, β := 31 }) φ).2
    rw [plus_at, shedded_at, lifted_at, ← hedEnd] at this
    change _ ≤ _ + 5 * φ.β + _ + _ + _ + _ + _ + _ + _ + _ + _ at h2
    simp only [show Price.at { a := 16700, β := 31 } φ = 16700 + 31 * φ.β by simp [Price.at]] at this; omega
end Rime.Counted.Forgery
