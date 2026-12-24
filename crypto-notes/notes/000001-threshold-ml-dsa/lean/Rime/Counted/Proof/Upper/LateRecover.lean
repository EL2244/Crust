import Rime.Counted.Proof.Protocol.Stub
import Rime.Counted.Proof.Upper.LateBase
import Rime.Counted.Proof.Upper.Start
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Protocol
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {v : Val} {c c' c'' c₁ c₂ c₃ c₄ : Code} {a a' b k m n n' n'' n₁ n₂ n₃ n₄ s : ℕ}
  {α β : Type} {J : Port (Keygen.Op x.T) Keygen.Op.Reply} [U : Under J θ φ] [L : Lends E x φ] {p : Description x.G} {i j : Party x.G}

def afterName (R : Keygen.Run x.G) : Keygen.Run x.G := { R with named := true }
omit U L in
theorem afterName_made : Made 350 fun c => ∀ (x : Caps) E (R : Keygen.Run x.G) u w, runAt R u → Ev E (pair u w) (afterName R) runAt c 160 :=
  ⟨_, fun x E R u w g => (Ev.as (e' := afterName R) (r' := runAt) (evBoth (ev_cell 0 g.1) <| evBoth (ev_cell 1 g.2.1) <| evBoth (ev_cell 2 g.2.2.1) <| evBoth (ev_cell 3 g.2.2.2.1) <|
    evBoth (ev_cell 4 g.2.2.2.2.1) <| evBoth (ev_cell 5 g.2.2.2.2.2.1) <| evBoth (ev_cell 6 g.2.2.2.2.2.2.1) <| evBoth (ev_cell 7 g.2.2.2.2.2.2.2.1) <|
    evBoth (ev_cell 8 g.2.2.2.2.2.2.2.2.1) <| evBoth (ev_cell 9 g.2.2.2.2.2.2.2.2.2.1)
      (⟨_, 2, rfl, ⟨rfl, by decide⟩, le_rfl⟩ : Ev E (pair u w) true (sized 2) (.num 1) 2)) fun _ => id).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance evAfterName {R : Keygen.Run x.G} [h : Ev E v R runAt c n] :
    Ev E v (afterName R) runAt (.comp afterName_made.code (.pair c (.num 0))) (n + 1 + 1 + 160 + 1) :=
  (h.two (ev_false (p := False) id)).comp fun _ ⟨u, w, e, g, _⟩ => e ▸ afterName_made.spec x E R u w g
instance evVs {g : Group x.G} [h : Ev E v g (sized b) c n] : Ev E v g.vs (sized b) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) c) (n + 7 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, (le_pair (le_pair (le_pair (le_pair g.2).2).2).2).2⟩, le_rfl⟩
omit U L in
theorem claim_eq (s : Keygen.Up x.T) (V P f) (g : Group x.G) : claim s ⟨V, P, f⟩ g = (do
    let d ← pure g.gid
    let o ← pure (s.run.filter fun R => ∃ j, (R.sealed j).map (·.1) = some d)
    o.elim (pure none) fun R => do
      Keygen.keep (∀ j, Honest j → R.sealed j = some (d, V, P, (f j).1))
      (if ¬ R.named then (OptionT.mk (call (Op.name d g.vs)) : W x.T Unit) else pure ())
      pure (some (afterName R))) := by
  unfold claim afterName
  simp only [pure_bind]
  split
  · rename_i e; rw [e]; dsimp only [Option.elim]; refine bind_congr fun _ => ?_; split_ifs <;> simp only [pure_bind]
  · rename_i e; rw [e]; rfl
def claimP (x : Caps) : Price := { a := 6150000, req := 1, op := 1 }
set_option maxHeartbeats 1000000 in
theorem claim_made (x : Caps) : Made 936 fun c => Given x fun E φ θ δ J => ∀ j (s : Keygen.Up x.T) (r : RecoveryData x.G) (g : Group x.G) S G,
    state θ φ j s S → group g G → RecOk r → _root_.Cost.Ex E δ J (pair (pair S G) (code r)) (claim s r g).run (maybe (maybe runAt)) c ((claimP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U j s ⟨V, P, f⟩ g S G hS hG hr => ?_, ?_⟩
  · have := Has.mk hS; have := Has.mk hG
    change _root_.Cost.Ex E δ J (pair _ (pair (code V) (pair (code P) (code f)))) _ _ _ _
    have h₁ : Has (sized 514) V (code V) := ⟨fits _⟩
    have h₂ : Has public' P (code P) := ⟨rfl, hr.1⟩
    have h₃ : Has (listed (both (sized 3333) any)) f (code f) := ⟨Sub.out _ _ (certs_held hr.2 le_rfl)⟩
    generalize code V = w₁, code P = w₂, code f = w₃ at h₁ h₂ h₃ ⊢
    rw [claim_eq]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply holdI (sized 514); intro d; apply holdI (maybe runAt); intro o
      apply elimI
      · exact endI
      intro R; apply keptI; intro _; apply bindI; intro _; exact endI
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [claimP, Price.add_at, Price.times_at, h, wd_eq, sizes,
        Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv, Nat.zero_mul, Nat.add_zero, Nat.zero_add, max_self] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance exClaim {s : Keygen.Up x.T} {r : RecoveryData x.G} {g : Group x.G} [h : Ev E v s (state θ φ k) c n] [h' : Ev E v g group c' n']
    [h'' : Ev E v r (sized a) c'' n''] [t : Fact (RecOk r)] : _root_.Cost.Ex E δ J v (claim s r g).run (maybe (maybe runAt))
      (.comp (claim_made x).code (.pair (.pair c c') c'')) (n + n' + 1 + n'' + 1 + ((claimP x).at φ) + 1) :=
  Ex.from ((h.two h').two h'') fun _ ⟨_, _, e, ⟨S, G, e', g₁, g₂⟩, g₃⟩ => e ▸ e' ▸ g₃.1 ▸ (claim_made x).spec E φ θ δ J k s r g S G g₁ g₂ t.out

def signed (s : Keygen.Up x.T) (o : Option (Keygen.Run x.G)) (y : (Group x.G × Rime.Held x.G) ⊕ Dig × Party x.G) : Keygen.Up x.T :=
  { s with run := o, signers := s.signers ++ [y] }
omit U L in
theorem signer_add (s : Keygen.Up x.T) (o y) : signerAt (signed s o y) = Function.update (signerAt s) s.signers.length (some y) := funext fun n => by
  simp only [signerAt, signed, Function.update_apply, List.getElem?_append]
  split_ifs with a b b
  · omega
  · rfl
  · simp [b]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
omit U L in
theorem signed_made : Made 700 fun c => ∀ (x : Caps) θ φ E j (s : Keygen.Up x.T) o y S O Y, state θ φ j s S → maybe runAt o O → signer y Y → j < 2 ^ 290 →
    Ev E (pair S (pair O Y)) (signed s o y) (state θ φ (j + 1)) c 1200 :=
  ⟨_, fun x θ φ E j s o y S O Y ⟨k, g⟩ hO hY hj => by
    have := Has.mk hY
    have h₈ : Ev E (pair S (pair O Y)) s.signers.length (sized 301) _ _ := ev_cell 8 g.2.2.2.2.2.2.2.2.1
    have h₉ : Ev E (pair S (pair O Y)) (signerAt s) (table (maybe signer)) _ _ := ev_cell 9 g.2.2.2.2.2.2.2.2.2.1
    have a : Ev E (pair S (pair O Y)) (s.signers.length + 1) (sized (max 301 2 + 1)) _ _ := Ev.want
    have b : Ev E (pair S (pair O Y)) (Function.update (signerAt s) s.signers.length (some y)) (table (maybe signer)) _ _ := Ev.want
    have l : (s.signers.length + 1).size ≤ 300 := Nat.size_le.2 (by have := k.2.2.2.2; omega)
    exact ((evBoth (ev_cell 0 g.1) <| evBoth (ev_cell 1 g.2.1) <| evBoth (ev_cell 2 g.2.2.1) <| evBoth (ev_cell 3 g.2.2.2.1) <|
      evBoth (ev_cell 4 g.2.2.2.2.1) <| evBoth (ev_cell 5 g.2.2.2.2.2.1) <| evBoth (ev_cell 6 g.2.2.2.2.2.2.1) <|
      evBoth (⟨_, 3, rfl, hO, le_rfl⟩ : Ev E (pair S (pair O Y)) o _ (.comp .fst .snd) 3) <| evBoth a <| evBoth b <| evBoth (ev_cell 10 g.2.2.2.2.2.2.2.2.2.2.1)
      (ev_tail 11 g.2.2.2.2.2.2.2.2.2.2.2)).as fun _ ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₀, b₁⟩ =>
        ⟨⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1.trans (by omega), by have := k.2.2.2.2; simp only [signed, List.length_append, List.length_singleton]; omega⟩,
          a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, ⟨by rw [a₈.1]; simp [upParts, signed], by rw [a₈.1]; exact Nat.succ_le_succ l⟩, (by change table (maybe signer) (signerAt (signed s o y)) _; rw [signer_add]; exact a₉), b₀,
          b₁.mono (by omega)⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evSigned {s : Keygen.Up x.T} {o y r r'} [h : Ev E v s (state θ φ k) c n] [h' : Ev E v o r c' n'] [t : _root_.Cost.Sub r (maybe runAt)] [h'' : Ev E v y r' c'' n'']
    [t' : _root_.Cost.Sub r' signer] [u : Fact (k < 2 ^ 290)] : Ev E v (signed s o y) (state θ φ (k + 1)) (.comp signed_made.code (.pair c (.pair c' c'')))
      (n + (n' + n'' + 1) + 1 + 1200 + 1) :=
  (h.two (h'.two h'')).comp fun _ ⟨S, _, e, g, O, Y, e', g', g''⟩ => e ▸ e' ▸ signed_made.spec x θ φ E k s o y S O Y g (t.out _ _ g') (t'.out _ _ g'') u.out
omit U L in
theorem recover_eq (s : Keygen.Up x.T) (r : RecoveryData x.G) : Keygen.recover p i s r = (do
    let g ← text i 0 (check p r)
    let o ← claim s r g
    o.elim (Keygen.keep (Other s) >>= fun _ => text i 0 (Rime.recover p 0 i r) >>= fun y => pure (signed s s.run (.inl y)))
      fun R => pure (signed s (some R) (.inr (g.gid, i)))) := by
  unfold Keygen.recover
  refine bind_congr fun _ => bind_congr fun o => ?_
  cases o
  · simp only [← bind_pure_comp]; rfl
  · rfl
include U L in
theorem checked {r : RecoveryData x.G} {f : Group x.G → W x.T β} {r'} [h : Ev E v p (named θ φ) c n] [h' : WantCode E v r b c' n'] [hi : WantCode E v i a c₁ n₁]
    (g : RecOk r → ∀ z : _root_.Cost.Held group, _root_.Cost.Ex E δ J (pair v z.w) (f z.a).run (maybe r') c'' n'') :
    _root_.Cost.Ex E δ J v (text i 0 (check p r) >>= f).run (maybe r')
                  (orFail (viaCode (.comp (Protocol.check_made x).code (.pair c c')) (.pair c₁ (.num 0)) (routing x)) c'')
                  (n + n' + 1 + (checkPrice.at φ + 11 * b) + 1 + (n₁ + 1 + 1) + 6 + n'' + 11) :=
  bindThen (r := fun g w => group g w ∧ RecOk r) (exText (h := exCheck' h'.out) (hi := hi.out)) fun z => g z.ok.2 ⟨z.a, z.w, z.ok.1⟩
def recoverP (x : Caps) : Price := Price.add (Price.add { a := 6160000, β := 22, req := 1, op := 2 } (Price.times (1) checkPrice)) (Price.times (1) (recoverPrice x))
set_option maxHeartbeats 1000000 in
theorem recover_made (x : Caps) : Made 151000 fun c => Given x fun E φ θ δ J => ∀ j (p : Description x.G) (i : Party x.G) (s : Keygen.Up x.T)
    (r : RecoveryData x.G) P I S, named θ φ p P → sized 4 i I → state θ φ j s S → j < 2 ^ 290 → (code r).size ≤ φ.β + 1 →
    _root_.Cost.Ex E δ J (pair (pair P (pair I S)) (code r)) (Keygen.recover p i s r).run (maybe (state θ φ (j + 1))) c ((recoverP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U j p i s r P I S hP hI hS hj hr => ?_, ?_⟩
  · have := Has.mk hP; have := Has.mk hI; have := Has.mk hS; have := Fact.mk hj
    have h : Has (sized (φ.β + 1)) r (code r) := ⟨rfl, hr⟩
    generalize code r = w at h ⊢
    rw [recover_eq]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply checked; intro t g; have := Fact.mk t
      apply bindI; intro o; apply elimI
      · apply keptI; intro _; apply bindI; intro y; exact endI
      intro R; exact endI
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [recoverP, claimP, Price.add_at, Price.times_at, h, wd_eq, sizes,
        Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv, Nat.zero_mul, Nat.add_zero, Nat.zero_add, max_self] <;>
        exact paid₂ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
