import Rime.Counted.Proof.Protocol.Stub
import Rime.Counted.Proof.Upper.Bill
import Rime.Counted.Proof.Upper.LateBase
open Cost Rime.Counted.Protocol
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

def afterFour (R : Keygen.Run x.G) (e : Party x.G → Option Seed) (t : Party x.G → Option (Dig × Dig × Public x.G × Box)) : Keygen.Run x.G :=
  { R with e₄ := some e, sealed := t }
omit U L in
theorem run4_eq (R : Keygen.Run x.G) (s₁ s₂ V₂ V₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party x.G → ThirdEntry x.G) (q : Party x.G → Dig)
    (got : Party x.G → List Key) (mine : Option Seed) (e : Party x.G → Option Seed) :
    onRun (T := x.T) x.U x.dl p i m R (.four s₁ s₂ V₂ V₃ rho sid e₃ q got mine) (.four e) = (do
      text i m (test (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ []))
      (if ¬ R.shown then (OptionT.mk (call (Op.guessSi ((e x.dl).getD 0))) : W x.T Unit) >>= fun _ => failure else pure ())
      Keygen.keep (∀ e' ∈ R.e₄, e' = e)
      let img : PieceSet x.G → Vec 6 Fq ← OptionT.mk (call (Op.opened fun j => (e j).getD 0))
      let P : Public x.G ← pure ⟨rho, sid, fun j => listing (e₃ j), img⟩
      let V₄ ← text i m (view V₃ 4 fun j => .four (e j))
      let gid ← text i m (Shake.named p V₄ P)
      let k ← (parties x.G).mapM fun j => if ¬ Honest j then text i m (H (.pairKey (q j)) : Y x.T Key) else pure 0
      let z : Key × Pair ← pure (0, 0)
      let xs ← (held i).mapM fun C => if C = x.U then pure z else text i m do
        let y ← seedOf i 0 got C
        let o ← piece y sid C
        pure (y, o.2)
      let ks : Party x.G → Key ← pure fun j => k.getD j 0
      let f : PieceSet x.G → Key × Pair ← pure fun C => xs.getD ((held i).idxOf C) z
      discard (OptionT.mk (call (Op.load i (fun C => (f C).2) ks)) : W x.T Bool)
      let b : Box ← OptionT.mk (call (Op.close i gid ks fun C => (f C).1))
      let sig ← text i m do
        let d : Dig ← H (.certify gid (number i) b); let rnd : Key ← H (.draw 0 V₄ .sig)
        identitySign 0 "certify" d rnd
      let y ← pure (gid, V₄, P, b)
      let t ← pure (Function.update R.sealed i (some y))
      pure (.certification V₄ P (b, sig), none, afterFour R e t)) := by
  unfold onRun afterFour listing
  simp only [LawfulMonad.bind_assoc, pure_bind, Shake.named, true_and]
  refine bind_congr fun _ => ?_
  split_ifs
  rotate_left
  · simp only [LawfulMonad.bind_assoc]; rfl
  simp only [pure_bind]
  iterate 5 refine bind_congr fun _ => ?_
  congr 2
  funext C; unfold seedOf; cases dealer C
  · rfl
  · dsimp only [Option.elim]; split_ifs <;> simp only [pure_bind]
omit U L in
theorem afterFour_made : Made 350 fun c => ∀ (x : Caps) E (R : Keygen.Run x.G) e t u w o, runAt R u → sized 1951 e w → table (maybe (sized 403080)) t o →
    Ev E (pair u (pair w o)) (afterFour R e t) runAt c 160 :=
  ⟨_, fun x E R e t u w o g g' g'' => (Ev.as (e' := afterFour R e t) (r' := runAt) (evBoth (ev_cell 0 g.1) <| evBoth (ev_cell 1 g.2.1) <| evBoth (ev_cell 2 g.2.2.1) <| evBoth (ev_cell 3 g.2.2.2.1) <|
    evBoth (ev_cell 4 g.2.2.2.2.1) <| evBoth (ev_cell 5 g.2.2.2.2.2.1) <| evBoth (ev_cell 6 g.2.2.2.2.2.2.1) <| evBoth (ev_cell 7 g.2.2.2.2.2.2.2.1) <|
    evBoth (⟨_, 6, rfl, ⟨rfl, g'⟩, le_rfl⟩ : Ev E (pair u (pair w o)) (some e) (maybe (sized 1951)) (.pair (.num 1) (.comp .fst .snd)) 6) <|
    evBoth (⟨_, 3, rfl, g'', le_rfl⟩ : Ev E (pair u (pair w o)) t (table (maybe (sized 403080))) (.comp .snd .snd) 3) (ev_tail 10 g.2.2.2.2.2.2.2.2.2.2))
      fun _ => id).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evAfterFour {R : Keygen.Run x.G} {e t} [h : Ev E v R runAt c n] [h' : Protocol.Field E v e a c' n'] [l : Le a 1951]
    [h'' : Ev E v t (table (maybe (sized 403080))) c'' n''] :
    Ev E v (afterFour R e t) runAt (.comp afterFour_made.code (.pair c (.pair c' c''))) (n + (n' + n'' + 1) + 1 + 160 + 1) :=
  (h.two (h'.out.two h'')).comp fun _ ⟨u, _, e₁, g, w, o, e₂, g', g''⟩ => e₁ ▸ e₂ ▸ afterFour_made.spec x E R e t u w o g (sized_le l.out g') g''
def run4P (x : Caps) : Price := Price.add { a := 1130000 + 4990 * hold x, op := 4 + hold x, req := 2, call := 16 + hold x, bit := 414000 + 537 * hold x, β := 1, long := 1, big := 1 } (Price.times (hold x) (piecePrice x))
set_option maxHeartbeats 1000000 in
theorem run4_made (x : Caps) : Made 114000 fun c => Given x fun E φ θ δ J => ∀ (p : Description x.G) (i : Party x.G) (m : ℕ) (R : Keygen.Run x.G)
    s₁ s₂ V₂ V₃ rho sid e₃ k got mine e P I M W, named θ φ p P → sized 4 i I → sized 301 m M → runAt R W →
    InstOk (.four s₁ s₂ V₂ V₃ rho sid e₃ k got mine : Run x.G) → (code (Rime.Reply.four e : Rime.Reply x.G)).size ≤ φ.β →
    _root_.Cost.Ex E δ J (pair (pair P (pair I (pair M W))) (pair (code (Run.four s₁ s₂ V₂ V₃ rho sid e₃ k got mine : Run x.G))
                  (code (Rime.Reply.four e : Rime.Reply x.G))))
                  (onRun (T := x.T) x.U x.dl p i m R (.four s₁ s₂ V₂ V₃ rho sid e₃ k got mine) (.four e)).run
                  (maybe (both message (both (maybe inst) runAt))) c ((run4P x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U p i m R s₁ s₂ V₂ V₃ rho sid e₃ q got mine e P I M W hP hI hM hR ha hr => ?_, ?_⟩
  · have := Has.mk hP; have := Has.mk hI; have := Has.mk hM; have := Has.mk hR
    change _root_.Cost.Ex E δ J (pair _ (pair (pair (num 4) (pair (code s₁) (pair (code s₂) (pair (code V₂) (pair (code V₃) (pair (code rho) (pair (code sid)
      (pair (code e₃) (pair (code q) (pair (code got) (code mine))))))))))) (pair (num 4) (code e)))) _ _ _ _
    have h₁ : Has (sized 514) V₃ (code V₃) := ⟨fits _⟩
    have h₂ : Has (sized 258) rho (code rho) := ⟨fits _⟩
    have h₃ : Has (sized 514) sid (code sid) := ⟨fits _⟩
    have h₄ : Has (listed third) e₃ (code e₃) := ⟨Protocol.listed_code fun j => ⟨rfl, (ha j).1⟩⟩
    have h₅ : Has (listed (sized 514)) q (code q) := ⟨Protocol.listed_code fun j => fits _⟩
    have h₆ : Has (listed (many (sized 258) 15)) got (code got) := ⟨Protocol.listed_code fun j => many_snug (E := E) (ha j).2⟩
    have h₇ : Has (sized 389) mine (code mine) := ⟨fits _⟩
    have h₈ : Has (listed (sized 389)) e (code e) := ⟨Protocol.listed_code fun j => fits _⟩
    generalize code s₁ = u₁, code s₂ = u₂, code V₂ = u₃, code V₃ = w₁, code rho = w₂, code sid = w₃, code e₃ = w₄, code q = w₅, code got = w₆,
      code mine = w₇, code e = w₈ at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⊢
    rw [run4_eq]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      unfold seedOf
      apply passI; intro _; apply bindI; intro _; apply keptI; intro _; apply bindI; intro img
      apply holdI public'; intro P; apply bindI; intro V₄; apply bindI; intro gid; apply bindI; intro k
      apply holdBy (both (sized 258) (pairs 9))
      · exact Ev.into inferInstance
      intro z
      apply bindM (r' := both (sized 258) (pairs 9))
      · intro C; apply caseI
        · intro _; exact endI
        intro _; apply inText; apply bindI; intro y; apply bindI; intro o; exact Ex.mono inferInstance Sub.out le_rfl
      intro xs; apply holdList; intro ks; apply holdI (bySets (both (sized 258) (pairs 9))); intro f
      apply bindI; intro _; apply bindI; intro b; apply bindI; intro sig
      apply holdBy (sized 403080)
      · exact (inferInstance : Protocol.Field _ _ _ _ _ _).out.mono (fun _ => sized_le (by decide)) le_rfl
      intro y; apply holdI (table (maybe (sized 403080))); intro t; exact endI
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [run4P, Price.add_at, Price.times_at, h, wd_eq, sizes,
        Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv, Nat.zero_mul, Nat.add_zero, Nat.zero_add, max_self] <;>
        exact paid₁ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
