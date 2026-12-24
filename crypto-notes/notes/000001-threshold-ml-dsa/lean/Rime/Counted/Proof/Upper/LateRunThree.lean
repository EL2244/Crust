import Rime.Counted.Proof.Protocol.Three
import Rime.Counted.Proof.Upper.Bill
import Rime.Counted.Proof.Upper.LateBase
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

local instance (priority := 1100) [h : Ev E v i (sized a) c n] :
    Ev E v (below i) (many (among (below i)) 4) (atParty (Protocol.fixed (below (G := x.G)) 111) c) (n + 111 + 45) := ev_below h
local instance (priority := 1100) [h' : Ev E v j (among (below i)) c' n'] {f : Party x.G → B 1568 × List Key} [t : Fact (Sent i f)]
    [h : Ev E v f (sized a) c n] :
    Ev E v (f j).2 (many (sized 258) 6) (.comp .snd (atParty c c')) (n + n' + 45 + 1 + 1) := ev_keys h h' t.out
local instance (priority := 1050) [h' : Ev E v j (sized b) c' n'] {f : Party x.G → B 1568 × List Key} [h : Ev E v f (sized a) c n] :
    Ev E v (f j).2 (many (sized 258) a) (.comp .snd (atParty c c')) (n + n' + 45 + 1 + 1) := ev_anyKeys h h'
local instance (priority := 1100) [h' : Ev E v j (sized b) c' n'] {f : Party x.G → B 1568 × List Key} [h : Ev E v f (sized a) c n] :
    Ev E v (f j).1 (sized 12546) (.comp .fst (atParty c c')) (n + n' + 45 + 1 + 1) := ev_ct h h'
instance evDeal {y : FirstEntry} {r} [h : Ev E v y.deals[(above i).idxOf j]? r c n] : Ev E v (y.deal i j) r c n := h
def afterThree (R : Keygen.Run x.G) (e : Party x.G → ThirdEntry x.G) (b : Bool) : Keygen.Run x.G := { R with e₃ := some e, shown := b }
omit U L in
theorem run3_eq (R : Keygen.Run x.G) (s₁ s₂ V₁ V₂ : Dig) (e₁ : Party x.G → FirstEntry) (rho : Key) (sid : Dig) (k : Party x.G → Dig) (mine : ThirdEntry x.G)
    (e : Party x.G → ThirdEntry x.G) (f : Party x.G → Parcel x.G) :
    onRun (T := x.T) x.U x.dl p i m R (.three s₁ s₂ V₁ V₂ e₁ rho sid k mine) (.three e f) = (do
      let pid ← text i m (H (.description p))
      text i m (test ((∀ j, (e j).tags.length = (above j).length) ∧ (∀ j ∈ below i, (f j).2.length = (sent j i).length) ∧ e i = mine))
      (parties x.G).forM fun a => if Honest a ∧ R.three a = none then
        (OptionT.mk (call (Op.guessKid a (e a).rootId)) : W x.T Unit) >>= fun _ => failure else pure ()
      Keygen.keep ((∀ a, Honest a → ∀ y ∈ R.three a, y.1 = e a ∧ (a < i → y.2[(above a).idxOf i]? = some (f a))) ∧ ∀ e' ∈ R.e₃, e' = e)
      let got ← (below i).mapM fun j => if Honest j then pure (R.rest j i, (0 : Dig)) else do
        let s : Dig ← OptionT.mk (call (Op.take i j V₂ (f j).1))
        text i m do
          let t : Dig ← H (.tag s (f j).2)
          test ((e j).tags[(above j).idxOf i]? = some t)
          let pad : Fin x.G.width → Key ← H (.pad s)
          let y ← pure (hide (f j).2 pad)
          let d : Dig ← H (.dealDigest pid j i y)
          test ((e₁ j).deal j i = some d)
          let g : Dig ← H (.give s)
          pure (y, g)
      let V₃ ← text i m do
        test (∀ j, Rime.Listed j (e j).pairIds (e j).sessionKey ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
        view V₂ 3 fun j => .three (e j)
      let si : Option Seed ← (if i = x.dl then (OptionT.mk (call (Op.showSi fun j => (e j).images)) : W x.T Seed) >>= fun y => pure (some y)
        else if dealtBy i = [] then pure none else text i m ((H (.dealDraw 0 (.opening V₂)) : Y x.T Seed) >>= fun y => pure (some y)))
      let ps : Party x.G → Dig ← pure fun j => (got[j.val]?.map (·.2)).getD (k j)
      let ys : Party x.G → List Key ← pure fun j => (got[j.val]?.map (·.1)).getD []
      let b : Bool ← pure (R.shown || i = x.dl)
      pure (.four si, some (.four 0 0 V₂ V₃ rho sid e ps ys si), afterThree R e b)) := by
  unfold onRun afterThree
  simp only [LawfulMonad.bind_assoc, pure_bind, ← bind_pure_comp]
  iterate 6 refine bind_congr fun _ => ?_
  split_ifs <;> simp only [LawfulMonad.bind_assoc, pure_bind]
omit U L in
theorem afterThree_made : Made 250 fun c => ∀ (x : Caps) E (R : Keygen.Run x.G) e (b : Bool) u w o, runAt R u → listed third e w → sized 2 b o →
    Ev E (pair u (pair w o)) (afterThree R e b) runAt c 120 :=
  ⟨_, fun x E R e b u w o g g' g'' => (Ev.as (e' := afterThree R e b) (r' := runAt) (evBoth (ev_cell 0 g.1) <| evBoth (ev_cell 1 g.2.1) <| evBoth (ev_cell 2 g.2.2.1) <| evBoth (ev_cell 3 g.2.2.2.1) <|
    evBoth (ev_cell 4 g.2.2.2.2.1) <| evBoth (ev_cell 5 g.2.2.2.2.2.1) <|
    evBoth (⟨_, 6, rfl, ⟨rfl, g'⟩, le_rfl⟩ : Ev E (pair u (pair w o)) (some e) (maybe (listed third)) (.pair (.num 1) (.comp .fst .snd)) 6) <|
    evBoth (⟨_, 3, rfl, g'', le_rfl⟩ : Ev E (pair u (pair w o)) b (sized 2) (.comp .snd .snd) 3) (ev_tail 8 g.2.2.2.2.2.2.2.2)) fun _ => id).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance evAfterThree {R : Keygen.Run x.G} {e b} [h : Ev E v R runAt c n] [h' : Ev E v e (listed third) c' n'] [h'' : Ev E v b (sized 2) c'' n''] :
    Ev E v (afterThree R e b) runAt (.comp afterThree_made.code (.pair c (.pair c' c''))) (n + (n' + n'' + 1) + 1 + 120 + 1) :=
  (h.two (h'.two h'')).comp fun _ ⟨u, _, e₁, g, w, o, e₂, g', g''⟩ => e₁ ▸ e₂ ▸ afterThree_made.spec x E R e b u w o g g' g''
def run3P (x : Caps) : Price := { a := 11600000 + 236 * hold x, β := 13, call := 15, long := 1, bit := 1980000, op := 10, big := 9, req := 1 }
set_option maxHeartbeats 1000000 in
theorem run3_made (x : Caps) : Made 13100 fun c => Given x fun E φ θ δ J => ∀ (p : Description x.G) (i : Party x.G) (m : ℕ) (R : Keygen.Run x.G)
    s₁ s₂ V₁ V₂ e₁ rho sid k mine e parcel P I M W, named θ φ p P → sized 4 i I → sized 301 m M → runAt R W →
    InstOk (.three s₁ s₂ V₁ V₂ e₁ rho sid k mine : Run x.G) → (code (Rime.Reply.three e parcel : Rime.Reply x.G)).size ≤ φ.β →
    _root_.Cost.Ex E δ J (pair (pair P (pair I (pair M W))) (pair (code (Run.three s₁ s₂ V₁ V₂ e₁ rho sid k mine : Run x.G))
                  (code (Rime.Reply.three e parcel : Rime.Reply x.G))))
                  (onRun (T := x.T) x.U x.dl p i m R (.three s₁ s₂ V₁ V₂ e₁ rho sid k mine) (.three e parcel)).run
                  (maybe (both message (both (maybe inst) runAt))) c ((run3P x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U p i m R s₁ s₂ V₁ V₂ e₁ rho sid k mine e parcel P I M W hP hI hM hR ha hr => ?_, ?_⟩
  · have := Has.mk hP; have := Has.mk hI; have := Has.mk hM; have := Has.mk hR
    have hf : (code parcel).size ≤ φ.β := (le_pair (x := code e) (le_pair (x := num 3) hr).2).2
    have he : (code e).size ≤ φ.β := (le_pair (y := code parcel) (le_pair (x := num 3) hr).2).1
    change _root_.Cost.Ex E δ J (pair _ (pair (pair (num 3) (pair (code s₁) (pair (code s₂) (pair (code V₁) (pair (code V₂) (pair (code e₁) (pair (code rho)
      (pair (code sid) (pair (code k) (code mine)))))))))) (pair (num 3) (pair (code e) (code parcel))))) _ _ _ _
    have h₁ : Has (sized 514) V₂ (code V₂) := ⟨fits _⟩
    have h₂ : Has (listed one) e₁ (code e₁) := ⟨Protocol.listed_code fun j => ⟨rfl, ha.1 j⟩⟩
    have h₃ : Has (sized 258) rho (code rho) := ⟨fits _⟩
    have h₄ : Has (sized 514) sid (code sid) := ⟨fits _⟩
    have h₅ : Has (listed (sized 514)) k (code k) := ⟨Protocol.listed_code fun j => fits _⟩
    have h₆ : Has third mine (code mine) := ⟨rfl, ha.2⟩
    have h₇ : Has (sized φ.β) e (code e) := ⟨rfl, he⟩
    have h₈ : Has (sized φ.β) parcel (code parcel) := ⟨rfl, hf⟩
    have h₉ := third_ok (L := L) (e := e)
    generalize code s₁ = u₁, code s₂ = u₂, code V₁ = u₃, code V₂ = w₁, code e₁ = w₂, code rho = w₃, code sid = w₄, code k = w₅, code mine = w₆,
      code e = w₇, code parcel = w₈ at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ ⊢
    rw [run3_eq]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply bindI; intro pid; apply passI; intro g
      have := Fact.mk (p := Sent i parcel) g.2.1
      apply bindI; intro _; apply keptI; intro _
      apply bindM (r' := both keyList (sized 514))
      · intro o; apply caseI
        · intro _; exact Ex.mono inferInstance Sub.out le_rfl
        intro _; apply bindI; intro s; apply inText
        apply bindI; intro t; apply testI; intro _; apply bindI; intro pad; apply holdI (many (sized 258) 6); intro y
        apply bindI; intro d; apply testI; intro _; apply bindI; intro g; exact Ex.mono inferInstance Sub.out le_rfl
      intro got; apply textI; intro g'
      have := Has.mk (h₉ g.1 g')
      apply bindI; intro V₃; apply bindI; intro si
      apply holdList; intro ps; apply holdList; intro ys; apply holdI (sized 2); intro b; exact endI
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [run3P, Price.add_at, Price.times_at, h, wd_eq, sizes,
        Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv, Nat.zero_mul, Nat.add_zero, Nat.zero_add, max_self] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
