import Rime.Counted.Proof.Upper.Piece
import Rime.Counted.Proof.Upper.Two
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

instance exViewTwo {V e₁ y z e} {c₅ n₅} [h : Ev E v p (named θ φ) c n] [h' : Ev E v i (sized 4) c' n'] [h'' : Ev E v V (sized 514) c'' n'']
    [h₁ : Ev E v e₁ (listed one) c₁ n₁] [h₂ : Ev E v y (sized 12805) c₂ n₂] [h₃ : Ev E v z Protocol.mark c₃ n₃] [h₄ : Ev E v e (rounds φ.β) c₅ n₅] :
    _root_.Cost.Ex E δ (textPort θ φ) v (viewTwo p i V e₁ (y, z) e).run (maybe (sized 514))
                  (.comp (viewTwo_made x).code (.pair (.pair (.pair c (.pair c' c'')) (.pair c₁ c₂)) (.pair c₃ c₅)))
                  (n + (n' + n'' + 1) + 1 + (n₁ + n₂ + 1) + 1 + (n₃ + n₅ + 1) + 1 + (viewTwoP x).at φ + 1) :=
  Ex.from (((h.two (h'.two h'')).two (h₁.two h₂)).two (h₃.two h₄))
    fun _ ⟨_, _, e₀, ⟨_, _, e₁', ⟨t, _, e₂, g₁, u, w, e₃, g₂, g₃⟩, o, y', e₄, g₄, g₅⟩, q, z', e₅, g₆, g₇⟩ => e₀ ▸ e₁' ▸ e₂ ▸ e₃ ▸ e₄ ▸ e₅ ▸
    have := Has.mk g₁; have := Has.mk g₂; have := Has.mk g₃; have := Has.mk g₄; have := Has.mk g₅; have := Has.mk g₆; have := Has.mk g₇
    (viewTwo_made x).spec E φ θ δ J p i V e₁ y z e t u w o y' q z'
instance exSend {V ek y} {c₅ n₅} [h : Ev E v i (sized 4) c n] [h' : Ev E v m (sized 301) c' n'] [h'' : Ev E v V (sized 514) c'' n'']
    [h₁ : Ev E v j (sized 4) c₁ n₁] [h₂ : Ev E v ek (sized 12546) c₂ n₂] [h₃ : Ev E v y (many (sized 258) (hold x)) c₅ n₅] :
    _root_.Cost.Ex E δ J v (sendTo i m V j ek y).run (maybe certifiedTo) (.comp (send_made x).code (.pair (.pair c (.pair c' c'')) (.pair c₁ (.pair c₂ c₅))))
                  (n + (n' + n'' + 1) + 1 + (n₁ + (n₂ + n₅ + 1) + 1) + 1 + (sendP x).at φ + 1) :=
  Ex.from ((h.two (h'.two h'')).two (h₁.two (h₂.two h₃)))
    fun _ ⟨_, _, e₀, ⟨t, _, e₁, g₁, u, w, e₂, g₂, g₃⟩, o, _, e₃, g₄, q, z, e₄, g₅, g₆⟩ => e₀ ▸ e₁ ▸ e₂ ▸ e₃ ▸ e₄ ▸
    have := Has.mk g₁; have := Has.mk g₂; have := Has.mk g₃; have := Has.mk g₄; have := Has.mk g₅; have := Has.mk g₆
    (send_made x).spec E φ θ δ J i m V j ek y t u w o q z
instance exImages {V A l} [h : Ev E v i (sized 4) c n] [h' : Ev E v m (sized 301) c' n'] [h'' : Ev E v V (sized 514) c'' n'']
    [h₁ : Ev E v A (sized 192073) c₁ n₁] [h₂ : Ev E v l (many (both (sized 10) (pairs 9)) (hold x)) c₂ n₂] :
    _root_.Cost.Ex E δ J v (imagesOf i m V A l).run (maybe (Protocol.images 10)) (.comp (images_made x).code (.pair (.pair c (.pair c' c'')) (.pair c₁ c₂)))
                  (n + (n' + n'' + 1) + 1 + (n₁ + n₂ + 1) + 1 + (imagesP x).at φ + 1) :=
  Ex.from ((h.two (h'.two h'')).two (h₁.two h₂)) fun _ ⟨_, _, e₀, ⟨t, _, e₁, g₁, u, w, e₂, g₂, g₃⟩, o, q, e₃, g₄, g₅⟩ => e₀ ▸ e₁ ▸ e₂ ▸ e₃ ▸
    have := Has.mk g₁; have := Has.mk g₂; have := Has.mk g₃; have := Has.mk g₄; have := Has.mk g₅
    (images_made x).spec E φ θ δ J i m V A l t u w o q
omit U L in
theorem setSent {R : Keygen.Run x.G} {y f g} (h : Ev E v R runAt c n) (h₁ : Ev E v y (maybe (sized 64031)) c₁ n₁)
    (h₂ : Ev E v f (table (maybe (both third parcels))) c₂ n₂) (h₃ : Ev E v g (table (table keyList)) c₃ n₃) :
    Ev E v ({ R with e₂ := y, three := f, rest := g } : Keygen.Run x.G) runAt (.comp (.pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst))
      (.pair (.comp .fst (.comp .snd (.comp .snd .fst))) (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .snd)) (.pair (.comp .snd (.comp .snd .snd))
      (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))))))) (.pair c (.pair c₁ (.pair c₂ c₃))))
      (n + (n₁ + (n₂ + n₃ + 1) + 1) + 1 + 47 + 1) :=
  (h.two (h₁.two (h₂.two h₃))).comp (m' := 47) fun _ ⟨_, _, e, g, _, _, e₁, g₁, _, _, e₂, g₂, g₃⟩ => by
    subst e e₁ e₂; exact ⟨_, 47, rfl, ⟨g.1, g.2.1, g.2.2.1, g₁, g₂, g₃, g.2.2.2.2.2.2⟩, le_rfl⟩
def runTwo (p : Description x.G) (i : Party x.G) (m : ℕ) (R : Keygen.Run x.G) (V₁ : Dig) (e₁ : Party x.G → FirstEntry) (mine : SecondEntry x.G × Shake.Mark Bytes)
    (e : Party x.G → SecondEntry x.G × Shake.Mark Bytes) : W x.T (Message x.G × Option (Run x.G) × Keygen.Run x.G) := do
  let V₂ ← text i m (viewTwo p i V₁ e₁ mine e)
  let es : Party x.G → SecondEntry x.G ← pure fun j => (e j).1
  Keygen.keep ((∀ j, Honest j → R.two j = some (es j)) ∧ ∀ e' ∈ R.e₂, e' = es)
  let z : Key × Dig × Mat ← OptionT.mk (call (Op.seen fun j => (e j).1.coin))
  let rest ← (above i).mapM fun j => restOf x.U i m j
  let out ← ((above i).zip rest).mapM fun y => sendTo i m V₂ y.1 (e y.1).1.ek y.2
  let ids ← ((above i).zip out).mapM fun o => (if Honest o.1 then OptionT.mk (call (Op.ids i o.1))
    else text i m (do let K : Key ← H (.pairKey o.2.2.2); keyId K z.2.1 i o.1) : W x.T Dig)
  let l ← piecesOf i m z.2.1
  let img ← imagesOf i m V₂ z.2.2 l
  let kid : Dig ← OptionT.mk (call (Op.kid i))
  let y : ThirdEntry x.G ← pure ⟨out.map (·.2.1), kid, ids, none, img⟩
  let ps : List (B 1568 × List Key) ← pure (out.map (·.1))
  let f : Party x.G → List Key ← pure fun j => rest.getD ((above i).idxOf j) []
  pure (.three y ps (l.map (·.1)), some (.three 0 0 V₁ V₂ e₁ z.1 z.2.1 (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) y),
    { R with e₂ := some es, three := Function.update R.three i (some (y, ps)), rest := Function.update R.rest i f })
omit U L in
theorem runTwo_eq (R : Keygen.Run x.G) (s t V₁ e₁ mine e) :
    onRun (T := x.T) x.U x.dl p i m R (.two s t V₁ e₁ mine) (.two e) = runTwo p i m R V₁ e₁ mine e := by
  unfold runTwo viewTwo sendTo imagesOf asCode piecesOf pieceOf ownTry
  simp only [onRun, Shake.roundDigest, LawfulMonad.bind_assoc, pure_bind, if_true, List.map_map, Function.comp_def]
  split_ifs <;> simp only [LawfulMonad.bind_assoc, pure_bind]
def run2P (x : Caps) : Price := Price.add { a := 394000 + 326000000 * hold x, β := 6, call := 45 + 4 * hold x, long := 1, bit := 254000 + 2150 * hold x, μ := 9, req := 2, op := 10 + 4 * hold x, big := 5, ψ := 4 } (Price.times (1) (piecesP x))
set_option maxHeartbeats 800000 in
theorem run2_made (x : Caps) : Made 337000 fun c => Given x fun E φ θ δ J => ∀ (p : Description x.G) (i : Party x.G) m R s t V₁ e₁ mine e P I M Rw,
    named θ φ p P → sized 4 i I → sized 301 m M → runAt R Rw → InstOk (.two s t V₁ e₁ mine : Run x.G) → (code (.two e : Rime.Reply x.G)).size ≤ φ.β →
    _root_.Cost.Ex E δ J (pair (pair P (pair I (pair M Rw))) (pair (code (.two s t V₁ e₁ mine : Run x.G)) (code (.two e : Rime.Reply x.G))))
                  (onRun (T := x.T) x.U x.dl p i m R (.two s t V₁ e₁ mine) (.two e)).run (maybe (both message (both (maybe inst) runAt))) c ((run2P x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U p i m R s t V₁ e₁ ⟨y, k⟩ e P I M Rw g₀ g₁ g₂ g₃ g₄ g₅ => ?_, ?_⟩
  · have := Has.mk g₀; have := Has.mk g₁; have := Has.mk g₂; have := Has.mk g₃
    have : Has (sized 514) V₁ (code V₁) := ⟨fits _⟩
    have : Has (listed one) e₁ (code e₁) := ⟨Protocol.listed_code fun j => ⟨rfl, g₄.1 j⟩⟩
    have : Has (sized 12805) y (code y) := ⟨fits _⟩
    have : Has Protocol.mark k (code k) := ⟨rfl, g₄.2⟩
    have : Has (rounds φ.β) e (code e) := ⟨Protocol.listed_code fun j => ⟨fits _, rfl, (le_pair ((part_le (List.mem_ofFn.2 ⟨j, rfl⟩)).trans
      (show (code (List.ofFn e)).size ≤ φ.β from (le_pair g₅).2))).2⟩⟩
    change _root_.Cost.Ex E δ J (pair _ (pair (pair (num 2) (pair (code s) (pair (code t) (pair (code V₁) (pair (code e₁) (pair (code y) (code k)))))))
      (pair (num 2) (code e)))) _ _ _ _
    generalize code s = u₀, code t = u₁, code V₁ = u₂, code e₁ = u₃, code y = u₄, code k = u₅, code e = u₆ at *
    rw [runTwo_eq, runTwo]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply bindI; intro V₂; apply holdBy (sized 64031) (small Field.out (by decide)); intro es; apply keepI; intro _
      apply bindI; intro z; apply bindI; intro rest; apply bindI; intro out; apply bindI; intro ids
      apply bindI
      intro l; apply bindI; intro img; apply bindI; intro kid; apply holdI third; intro y; apply holdI parcels; intro ps
      apply holdBy (table keyList) (Ev.into evTable); intro f
      exact done (evBoth Ev.want (evBoth Ev.want (setSent inferInstance Ev.want (Ev.into inferInstance) (Ev.into inferInstance))))
    rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [run2P, viewTwoP, restP, sendP, imagesP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps,
        sizes, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.zero_mul, Nat.add_zero, max_self] <;>
        exact paid₁ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
