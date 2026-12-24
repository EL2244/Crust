import Rime.Counted.Proof.Protocol.Load
import Rime.Counted.Witness.Proof.Code
open Cost Rime.Shake
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedSimpArgs false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {α β : Type} {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v : Val} {c c' : _root_.Cost.Code} {a a' b b' e e' k m m' n s N : ℕ}

section
variable [L : Lends E x φ]
instance evGen {d : Dig} [h : Ev E v d (sized a) c m] :
    Ev E v (x.k.gen d) (both (sized 12546) (sized 25346)) (.comp (.box 8) c) (m + φ.μ + 1) :=
  h.comp fun _ u => u.1 ▸ (L.gen d).as fun _ g => g.1 ▸ ⟨fits _, fits _⟩
instance evValid {y : B 1568} [h : Ev E v y (sized a) c m] : Ev E v (x.k.valid y) (sized 2) (.comp (.box 9) c) (m + φ.μ + 1) :=
  h.comp fun _ u => u.1 ▸ L.valid y
instance evEnc {y : B 1568} {K : Key} [h : Field E v (y, K) a c m] :
    Ev E v (x.k.enc y K) (both (sized 12546) (sized 258)) (.comp (.box 10) c) (m + φ.μ + 1) :=
  h.out.comp fun _ u => u.1 ▸ (L.enc y K).as fun _ g => g.1 ▸ ⟨fits _, fits _⟩
instance evDec' {d : B 3168} {y : B 1568} [h : Field E v (d, y) a c m] : Ev E v (x.k.dec d y) (sized 258) (.comp (.box 11) c) (m + φ.μ + 1) :=
  h.out.comp fun _ u => u.1 ▸ L.dec d y
end
instance fieldNil' : Field E v ([] : List (B n)) 1 (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
instance evDeal {y : FirstEntry} {G : Setting} {j k : Party G} {r} [h : Ev E v y.deals[(above j).idxOf k]? r c m] : Ev E v (y.deal j k) r c m := h
theorem bindM {γ Q R} {J : Port Q R} {l : List α} {f : α → OptionT (Prog Q R) β} {g : List β → OptionT (Prog Q R) γ} {r r' r'' c'' m''}
    [h : Ev E v l (many r k) c m] (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a).run (maybe r') c' m')
    (h'' : ∀ z : _root_.Cost.Held (many r' k), _root_.Cost.Ex E δ J (pair v z.w) (g z.a).run (maybe r'') c'' m'') :
    _root_.Cost.Ex E δ J v (l.mapM f >>= g).run (maybe r'') (orFail (mapCode c c') c'') (m + k * (m' + 2 * k.size + 105) + 52 + m'' + 11) :=
  bindO (optMapM' h h') h''
theorem holdBy {Q R} {J : Port Q R} {f : α → OptionT (Prog Q R) β} (r : _root_.Cost.Rep α) {r' : _root_.Cost.Rep β} {y : α} (h : Ev E v y r c m)
    (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a).run (maybe r') c' m') :
    _root_.Cost.Ex E δ J v (pure y >>= f).run (maybe r') (.comp c' (.pair .id c)) (m + m' + 3) := Ex.once (fun y => (f y).run) h h'

theorem start_made' (x : Caps) : Made 2100 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (seed : Key) (i : Party x.G) u,
    named θ φ p u → _root_.Cost.Ex E δ (textPort θ φ) (pair u (code (seed, i))) (start p seed i).run (maybe (both message inst)) c ((startPrice x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ p seed i u g₀ => ?_, ?_⟩
  · have : Has (named θ φ) p u := ⟨g₀⟩
    have : Has (sized 258) seed (code seed) := ⟨fits _⟩
    have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    change _root_.Cost.Ex E δ _ (pair u (pair (code seed) (code i))) _ _ _ _
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      unfold start
      apply bindI; intro pid; apply bindI; intro r; apply bindI; intro sigma; apply bindI; intro rs
      apply bindI; intro nonce; apply bindI; intro coin; apply bindI; intro d; apply bindI; intro l; exact endI
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [startPrice, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps,
        blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;> omega
  · exact Sized.out.trans (by decide +kernel)

def onePrice : Price := { a := 115800, β := 1, long := 1, μ := 1, call := 33, bit := 44821, op := 4 }
def oneTwin (p : Description x.G) (seed : Key) (i : Party x.G) (sigma rs : Dig) (mine : FirstEntry) (f : Party x.G → FirstEntry) :
    Y x.T (Message x.G × Option (Run x.G)) := do
  let pid ← H (.description p)
  test (f i = mine ∧ ∀ j, (f j).deals.length = (above j).length)
  all (parties x.G) fun j => all ((above j).filter (sent j · = [])) fun k => do test ((f j).deal j k = some (← H (.dealDigest pid j k [])))
  let V₁ ← view pid 1 fun j => .one (f j)
  let d : Dig ← H (.draw sigma V₁ .kem); let K : Key ← H (.dealDraw rs .coin)
  let y : SecondEntry x.G ← pure ⟨(x.k.gen d).1, K⟩
  let t ← roundDigest V₁ i y
  let s ← identitySign seed "round" t (← H (.draw sigma V₁ .sig))
  pure (.two (y, s), some (.two sigma rs V₁ f (y, s)))
theorem one_twin (p : Description x.G) (seed : Key) (i : Party x.G) (sigma rs : Dig) (mine : FirstEntry) (f : Party x.G → FirstEntry) :
    Run.step p seed i (.one sigma rs mine) (.one f) = oneTwin p seed i sigma rs mine f := by
  simp only [Run.step, oneTwin, roundDigest, LawfulMonad.bind_assoc, pure_bind]
theorem one_made (x : Caps) : Made 3200 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (seed : Key) (i : Party x.G) sigma rs mine f u b,
    named θ φ p u → OneOk mine → (code f).size ≤ b → _root_.Cost.Ex E δ (textPort θ φ) (pair u (code (seed, i, (.one sigma rs mine : Run x.G), (.one f : Rime.Reply x.G))))
      (Run.step (T := x.T) p seed i (.one sigma rs mine) (.one f)).run (maybe (both message (maybe inst))) c (onePrice.at φ + b) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ p seed i sigma rs mine f u b g₀ g₁ g => ?_, ?_⟩
  · have : Has (named θ φ) p u := ⟨g₀⟩
    have : Has (sized 258) seed (code seed) := ⟨fits _⟩
    have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    have : Has (sized 514) sigma (code sigma) := ⟨fits _⟩
    have : Has (sized 514) rs (code rs) := ⟨fits _⟩
    have : Has one mine (code mine) := ⟨rfl, g₁⟩
    change _root_.Cost.Ex E δ _ (pair u (pair (code seed) (pair (code i) (pair (pair (num 1) (pair (code sigma) (pair (code rs) (code mine))))
      (pair (num 1) (code f)))))) _ _ _ _
    rw [one_twin, oneTwin]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      have h₁ : Has (sized b) f (code f) := ⟨rfl, g⟩
      apply bindI; intro pid; apply testI; intro t; clear h₁
      have : Has (listed one) f (code f) := ⟨listed_code fun j => ⟨rfl, (t.2 j).trans_le (above_le L.row j)⟩⟩
      apply bindI; intro _; apply bindI; intro V₁; apply bindI; intro d; apply bindI; intro K; apply holdI (sized 12805); intro y
      apply bindI; intro t; apply bindI; intro rnd; apply bindI; intro s; exact endI
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [onePrice, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps,
        blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;> omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Protocol
