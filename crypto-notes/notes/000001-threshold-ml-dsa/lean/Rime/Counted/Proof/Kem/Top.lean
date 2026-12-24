import Rime.Counted.Proof.Kem.Four
import Rime.Counted.Proof.Kem.Piece
import Rime.Counted.Proof.KeyBox.Stub
import Rime.Proof.KeyGeneration.KemShape
open Cost Rime.Counted.KeyBox Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
namespace Rime.Counted.Kem
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Prog call Pair)
open Cost.Data (code)
open Rime.Counted.Library.Programs (asking size_le_of_lt)
open Rime.Counted.Library.Programs.Safe
open Rime.Counted.KeyBox (boxAt key dig)
open scoped ENNReal
variable {x : Caps} {Q α : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {θ : Ghost x} {φ : Fees} {a t v w : Val} {b j m m' n : ℕ}
  {c c' : Code} {s : Box' x.T}
open Rime.Counted.KeyBox (rates firstPrice lastPrice le_sup)

abbrev boxUnder (x : Caps) (h : (z : Keygen.Op x.T) → Box' x.T → Prog (Q ⊕ Ora x.T ⊕ Cell x.G) (Two R (Below x.T)) (z.Reply × Box' x.T)) :
    Layer Unit (Keygen.Op.Reply (T := x.T)) (Option Dealt.Output) Unit R Bool :=
  ⟨Box' x.T, _, Below x.T, laws Ora.law Cell.law, fun _ => kemSide (boxFirst x.T), h, fun o s => kemSide (boxLast (Model.claim x.weak) o s)⟩
def paid (a : Val) (j k : ℕ) : Cost.Rep (Box' x.T) := fun s t => boxAt a j s t ∧ 354000 * j ≤ k
def plus (p : Price) (n : ℕ) : Price := { p with a := p.a + n }
theorem plus_at (p : Price) : (plus p n).at φ = p.at φ + n := by simp only [plus, Price.at]; omega
def endPrice : Price := plus ((outer firstPrice 0).sup (outer lastPrice 0)) 7
abbrev reduction (x : Caps) (c c' : Code) : Reduction := ⟨viaCode (first_made x).code .id sendOn, c, c', viaCode (last_made x).code .id sendOn⟩
theorem outer_zero (p : Price) : p.at (inner φ 0) = (outer p 0).at φ := by simpa using outer_at (φ := φ) p 0
theorem outer_one (p : Price) : p.at (inner φ φ.op) = (outer p 1).at φ := by simpa using outer_at (φ := φ) p 1
theorem credit {g f k d : ℕ} (h : m + g ≤ n) (l : n + d ≤ f) (h' : b ≤ k) : m + g + (b + d) ≤ f + k := by omega
theorem op_fee {z : Keygen.Op x.T} (o : ¬ z.isOra) : (opPort θ φ).fee z = if opHeavy z then φ.req else φ.op := by
  cases z <;> first | exact (o rfl).elim | rfl
theorem box_cert [L : Lends E x φ] {h} {U : Port Q R} {p : Fees} {N u : ℕ} {i : Cost.Rep Unit} (hi : ∀ y w, i y w → a = num 0 ∧ ∀ y w, i y w)
    (hN : N < 2 ^ 290) (hβ : p.β = φ.β) (ans : ∀ j z s w t, oraCall θ φ z w.snd → w.fst = num 0 → boxAt a j s t → ∃ q, h (.pub z) s = (·, s) <$> q ∧
      Cost.Ex E 0 (asking U (lowPort θ φ)) (pair w t) q exact c (oraFee θ p z))
    (host : ∀ j < N, ∀ z s w t, ¬ z.isOra → (opPort θ φ).call z (.inl w) → boxAt a j s t → ∃ n, n + 354000 ≤ (opPort θ p).fee z ∧
      Cost.Ex E δ (asking U (lowPort θ φ)) (pair w t) (h z s) (both ((opPort θ φ).reply z) (boxAt a (j + 1))) c' n) :
    CertTo E δ (reduction x c c') Keygen.Op.isOra N (boxUnder x h) (opPort θ p) (asking U (lowPort θ φ)) (paid a) i (maybe (strings φ)) i (sized 2)
      (endPrice.at φ) (fun _ => endPrice.at φ + u) fun _ => u := by
  have F := rowed E
  have e := le_sup (outer firstPrice 0) (outer lastPrice 0) φ
  have call {z w} : (opPort θ p).call z w = (opPort θ φ).call z w := by simp only [opPort, port, oraCall, hβ]
  have reply {z} : (opPort θ p).reply z = (opPort θ φ).reply z := by simp only [opPort, port, hβ]
  refine ⟨fun y w g => ?_, fun j _ z w s t k o g hs => ?_, fun j hj z w s t k o g hs => ?_, fun j hj o w s t k g hs => ?_⟩
  · obtain ⟨rfl, g'⟩ := hi y w g
    refine (ex_side (@Made.spec _ _ (first_made x) E _ (lends_inner L 0) θ δ w)).out.mono fun _ _ _ q => ⟨g' _ _, 0, ⟨q.1.2, le_rfl⟩, ?_⟩
    have := q.2; rw [outer_zero] at this; rw [endPrice, plus_at]; omega
  · cases z <;> first | (cases o; done) | skip
    rw [call] at g
    obtain ⟨_, ⟨⟩, g, -⟩ := g
    obtain ⟨q, e, H⟩ := ans j _ s w t g.2 g.1 hs.1
    change Sim _ _ _ (h _ s) _
    rw [e]; exact H.out.left _ fun _ _ _ g => ⟨g.1, rfl, g.2⟩
  · obtain ⟨n, l, H⟩ := host j hj z s w t o (call ▸ g) hs.1
    exact H.out.mono fun _ _ _ q => ⟨reply ▸ q.1.1, 354000 * j + 354000, ⟨q.1.2, (Nat.mul_succ ..).le⟩, credit q.2 l hs.2⟩
  · refine (ex_side (@Made.spec _ _ (last_made x) E _ (lends_inner L 0) θ δ a j s o w t (hj.trans_lt hN) g hs.1)).out.mono fun _ _ _ q => ⟨q.1, ?_⟩
    have := q.2; have := hs.2; rw [outer_zero] at *; rw [endPrice, plus_at]; omega
abbrev opIs (k : ℕ) : Code := .comp (.op .eq) (.pair (.comp .fst .fst) (.num k))
theorem op_is (k i : ℕ) (w : Val) (hk : k < 32 := by decide) (hi : i < 32 := by decide) :
    Ev E (pair (pair (num i) w) t) (i = k) (sized 2) (opIs k) 24 := by
  have : k.size ≤ 5 := Nat.size_le.2 hk
  have : i.size ≤ 5 := Nat.size_le.2 hi
  exact ⟨_, _, rfl, ⟨by simp [code, fst, snd], by split_ifs <;> decide⟩, by simp only [fst, snd, Val.size]; omega⟩
theorem op_code {z : Keygen.Op x.T} (o : ¬ z.isOra) (g : (opPort θ φ).call z (.inl w)) : w = code z ∧ OpOk z := by
  obtain ⟨_, ⟨⟩, g, -⟩ := g
  cases z <;> first | exact (o rfl).elim | exact ⟨g.1.1, g.2⟩

def kemRates (x : Caps) : Rates :=
  { op := plus ((outer (rates x 3).op 0).sup fourPrice) 354110, req := plus (outer (rates x 3).req 0) 354110, call := { a := 20, call := 1 }
    big := { a := 20, big := 1 }, bit₀ := 1, bit₁ := 1 }
abbrev kemHost (x : Caps) [Fair x] : Code := .ite (opIs 7) (keyed' (x := x) (ek_made x).code (.pair (arg 0) .snd)) (.ite (opIs 8)
  (keyed' (x := x) (dec_act x).code (.pair (arg 0) .snd)) (.ite (opIs 13) (keyed' (x := x) (send_made x).code spread) (.ite (opIs 14)
  (keyed' (x := x) (take_made x).code spread) (viaCode (KeyBox.answer_made x 3).code .id sendOn))))
theorem side_pairing (p : Keygen.Low x.T α) : (kemSide p).via toPairing = kemSide p := Cost.via_via ..
theorem kem_rest [Fair x] [L : Lends E x φ] {z : Keygen.Op x.T} (hj : j < 2 ^ 290) (o : ¬ z.isOra) (g : (opPort θ φ).call z (.inl w)) (hs : boxAt a j s t)
    (S : KeyBox.Served 3 z) : Cost.Ex E δ (kemLow θ φ) (pair w t) ((kemSide (Keygen.answer (T := x.T) x.U x.dl 3 z s)).via toPairing)
      (both ((opPort θ φ).reply z) (boxAt a (j + 1))) (viaCode (KeyBox.answer_made x 3).code .id sendOn)
      ((if opHeavy z then (outer (rates x 3).req 0).at φ else (outer (rates x 3).op 0).at φ) + 7) := by
  rw [side_pairing]
  refine exLe (ex_side (@Made.spec _ _ (KeyBox.answer_made x 3) E _ (lends_inner L 0) θ δ a j s z w t hj o S g hs)) ?_
  rw [← outer_zero, ← outer_zero, op_fee o]; simp only [Rates.at, le_refl]
theorem kem_host [Fair x] [L : Lends E x φ] {z : Keygen.Op x.T} (hj : j < 2 ^ 290) (o : ¬ z.isOra) (g : (opPort θ φ).call z (.inl w)) (hs : boxAt a j s t) :
    ∃ n, n + 354000 ≤ (opPort θ ((kemRates x).at φ)).fee z ∧ Cost.Ex E δ (kemLow θ φ) (pair w t) ((kemAnswer (T := x.T) x.U x.dl z s).via toPairing)
      (both ((opPort θ φ).reply z) (boxAt a (j + 1))) (kemHost x) n := by
  obtain ⟨rfl, k⟩ := op_code o g
  have e := le_sup (outer (rates x 3).op 0) fourPrice φ
  have up {z : Keygen.Op x.T} : ∀ y w, both ((opPort θ φ).reply z) (boxAt (x := x) a j) y w → both ((opPort θ φ).reply z) (boxAt (x := x) a (j + 1)) y w :=
    fun _ _ g => ⟨g.1, g.2.mono j.le_succ⟩
  have fee (z : Keygen.Op x.T) (o : ¬ z.isOra) : (opPort θ ((kemRates x).at φ)).fee z =
      (if opHeavy z then (outer (rates x 3).req 0).at φ else ((outer (rates x 3).op 0).sup fourPrice).at φ) + 354110 := by
    rw [ite_add, ← plus_at, ← plus_at, op_fee o]; simp only [Rates.at, kemRates]
  rw [fee z o]
  cases z with
  | pub => exact (o rfl).elim
  | ek m V => exact ⟨_, by simp only [opHeavy, Bool.false_eq_true, if_false]; omega, ex_branch (m' := 0) (op_is 7 7 _) (fun _ => exInto up (ex_ek k hs)) fun n => (n rfl).elim⟩
  | dec m ct =>
    exact ⟨_, by simp only [opHeavy, Bool.false_eq_true, if_false]; omega, ex_branch (m := 0) (op_is 7 8 _) nofun fun _ =>
      ex_branch (m' := 0) (op_is 8 8 _) (fun _ => exInto up (ex_dec k hs)) fun n => (n rfl).elim⟩
  | send i i' V l =>
    exact ⟨_, by simp only [opHeavy, Bool.false_eq_true, if_false]; omega, ex_branch (m := 0) (op_is 7 13 _) nofun fun _ => ex_branch (m := 0) (op_is 8 13 _) nofun fun _ =>
      ex_branch (m' := 0) (op_is 13 13 _) (fun _ => exInto up (ex_send k hs)) fun n => (n rfl).elim⟩
  | take i' i V ct =>
    exact ⟨_, by simp only [opHeavy, Bool.false_eq_true, if_false]; omega, ex_branch (m := 0) (op_is 7 14 _) nofun fun _ => ex_branch (m := 0) (op_is 8 14 _) nofun fun _ =>
      ex_branch (m := 0) (op_is 13 14 _) nofun fun _ => ex_branch (m' := 0) (op_is 14 14 _) (fun _ => exInto up (ex_take hs)) fun n => (n rfl).elim⟩
  | _ =>
    refine ⟨_, ?_, ex_branch (m := 0) (op_is 7 _ _ (by decide) (by simp)) nofun fun _ => ex_branch (m := 0) (op_is 8 _ _ (by decide) (by simp)) nofun
      fun _ => ex_branch (m := 0) (op_is 13 _ _ (by decide) (by simp)) nofun fun _ => ex_branch (m := 0) (op_is 14 _ _ (by decide) (by simp)) nofun
      fun _ => kem_rest hj o g hs (by simp [KeyBox.Served])⟩
    split_ifs <;> omega
abbrev kemAns : Code := .comp .ask (.pair (.num 1) .fst)
theorem code_ora (z : Ora x.T) : code z = pair (code z).fst (code z).snd := by cases z <;> rfl
theorem kem_cert (x : Caps) : KemCert x (1500000 + 4) (kemRates x) endPrice := each_of fun F => by
  refine ⟨reduction x kemAns (kemHost x), ?_, fun E φ L δ _ N u hN => ⟨paid (num 0), fun θ => ?_⟩⟩
  · simp only [Reduction.size]
    exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  refine box_cert (h := fun z s => (kemAnswer (T := x.T) x.U x.dl z s).via toPairing) (fun _ _ _ => ⟨rfl, fun _ _ => trivial⟩) hN rfl
    (fun j z s w t g g' hs => ⟨call (Sum.inr (Sum.inl z)), ?_, ?_⟩) fun j hj z s w t o g hs => kem_host (hj.trans hN) o g hs
  · change (kemSide ((·, s) <$> Keygen.ask (T := x.T) x.U x.dl 3 s z)).via toPairing = _
    rw [side_pairing, Rime.Keygen.Kem.ask_three]; rfl
  · have e : w = pair (num 0) (code (back θ z)) := by cases w; exacts [(nomatch g.1.1.trans (code_ora _)), congrArg₂ pair g' g.1.1]
    refine exLe (beside (W := lowPort θ φ) (z := .inl z) (s := (code (back θ z)).size + 2) (f := oraFee θ φ z) (y := ()) (r := fun _ u => u = w) (n := 1)
      ⟨_, _, rfl, rfl, le_rfl⟩ fun _ q => ⟨⟨_, congrArg Sum.inl (q.trans e), g.1.1 ▸ g⟩, by rw [q, e]; simp only [Val.size, Nat.size_zero]; omega, le_rfl⟩) ?_
    simp only [oraFee, kemRates, Rates.at, Price.at]; split_ifs <;> ring_nf <;> omega

def prfRates (x : Caps) : Rates := let r := rates x 10
  { op := plus (outer r.op 1) 354040, req := plus ((outer r.req 1).sup (triesPrice x)) 354040, call := plus (outer r.call 1) 20
    big := plus (outer r.big 1) 20, bit₀ := r.bit₀ + r.bit₁, bit₁ := r.bit₁ }
abbrev prfHost (x : Caps) : Code := .ite (opIs 19) (tries_made x).code (viaCode (KeyBox.answer_made x 10).code .id (randomCode x))
abbrev prfAns (x : Caps) : Code := .comp (viaCode (ask_made x 10).code .id (randomCode x)) (.pair (.comp .snd .fst) .snd)
theorem ex_random [L : Lends E x φ] {p : Keygen.Low x.T α} {r : Cost.Rep α} (h : Cost.Ex E δ (lowPort θ (inner φ φ.op)) v p r c n) :
    Cost.Ex E δ (prfLow θ φ) v (p.via toRandom) r (viaCode c .id (randomCode x)) (n + 7) := Ex.via (H := ⟨v, 1, rfl, le_rfl, random_vias⟩) (h := h)
theorem prf_rest [L : Lends E x φ] {z : Keygen.Op x.T} (hj : j < 2 ^ 290) (o : ¬ z.isOra) (g : (opPort θ φ).call z (.inl w)) (hs : boxAt a j s t)
    (S : KeyBox.Served 10 z) : Cost.Ex E δ (prfLow θ φ) (pair w t) ((Keygen.answer (T := x.T) x.U x.dl 10 z s).via toRandom)
      (both ((opPort θ φ).reply z) (boxAt a (j + 1))) (viaCode (KeyBox.answer_made x 10).code .id (randomCode x))
      ((if opHeavy z then (outer (rates x 10).req 1).at φ else (outer (rates x 10).op 1).at φ) + 7) := by
  refine exLe (ex_random (@Made.spec _ _ (KeyBox.answer_made x 10) E _ (lends_inner L φ.op) θ δ a j s z w t hj o S g hs)) ?_
  rw [← outer_one, ← outer_one, op_fee o]; simp only [Rates.at, le_refl]
theorem prf_host [L : Lends E x φ] {z : Keygen.Op x.T} (hj : j < 2 ^ 290) (o : ¬ z.isOra) (g : (opPort θ φ).call z (.inl w)) (hs : boxAt a j s t) :
    ∃ n, n + 354000 ≤ (opPort θ ((prfRates x).at φ)).fee z ∧ Cost.Ex E δ (prfLow θ φ) (pair w t) (prfAnswer (T := x.T) x.U x.dl z s)
      (both ((opPort θ φ).reply z) (boxAt a (j + 1))) (prfHost x) n := by
  obtain ⟨rfl, k⟩ := op_code o g
  have e := le_sup (outer (rates x 10).req 1) (triesPrice x) φ
  have fee (z : Keygen.Op x.T) (o : ¬ z.isOra) : (opPort θ ((prfRates x).at φ)).fee z =
      (if opHeavy z then ((outer (rates x 10).req 1).sup (triesPrice x)).at φ else (outer (rates x 10).op 1).at φ) + 354040 := by
    rw [ite_add, ← plus_at, ← plus_at, op_fee o]; simp only [Rates.at, prfRates]
  rw [fee z o]
  cases z with
  | pub => exact (o rfl).elim
  | tries =>
    exact ⟨_, by simp only [opHeavy, if_true]; omega, ex_branch (m' := 0) (op_is 19 19 _) (fun _ => exInto (fun _ _ g => ⟨g.1, g.2.mono j.le_succ⟩)
      ((tries_made x).spec E φ θ δ a j s _ t hs)) fun n => (n rfl).elim⟩
  | _ =>
    refine ⟨_, ?_, ex_branch (m := 0) (op_is 19 _ _ (by decide) (by simp)) nofun fun _ => prf_rest hj o g hs (by simp [KeyBox.Served])⟩
    split_ifs <;> omega
theorem prf_cert (x : Caps) : PrfCert x (1600000 + 4) (prfRates x) endPrice := each_of fun F => by
  refine ⟨reduction x (prfAns x) (prfHost x), ?_, fun E φ L δ _ N u hN => ⟨paid (num 0), ?_⟩⟩
  · simp only [Reduction.size]
    exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  have C (θ : Ghost x) (a : Val) (i : Cost.Rep Unit) (hi : ∀ y w, i y w → a = num 0 ∧ ∀ y w, i y w) :=
    box_cert (φ := φ) (U := hiddenPort x φ) (c' := prfHost x) (δ := δ) (N := N) (u := u) (θ := θ) (p := (prfRates x).at φ) (c := prfAns x) (h := prfAnswer (T := x.T) x.U x.dl) hi hN rfl
      (fun j z s w t g _ hs => ⟨(Keygen.ask (T := x.T) x.U x.dl 10 s z).via toRandom, Cost.via_bind .., exLe ((ex_random
        (@Made.spec _ _ (ask_made x 10) E _ (lends_inner L φ.op) θ 0 j s z w.snd t g hs.data)).after rfl) (by
          simp only [oraFee, prfRates, Rates.at, plus_at, ← outer_one, inner]; split_ifs <;> ring_nf <;> omega)⟩)
      fun j hj z s w t o g hs => prf_host (hj.trans hN) o g hs
  refine ⟨fun θ => C θ _ any fun _ _ _ => ⟨rfl, fun _ _ => trivial⟩, fun _ _ _ _ _ g => g.1.data, fun θ a => ?_⟩
  have e : (fun j c (s : Box' x.T) t => paid (num 0) j c s t ∧ Library.Tables.Since 258 a t.fst.snd.snd.snd.fst) = paid a := by
    funext j c s t
    have := congrFun (congrFun (congrFun (congrFun (since_iff (x := x) a) j) c) s) t
    exact propext ⟨fun g => ⟨this ▸ ⟨g.1.1, g.2⟩, g.1.2⟩, fun g => ⟨⟨(this ▸ g.1 :).1, g.2⟩, g.1.since⟩⟩
  exact e ▸ C θ a never fun _ _ g => g.elim
end Rime.Counted.Kem
