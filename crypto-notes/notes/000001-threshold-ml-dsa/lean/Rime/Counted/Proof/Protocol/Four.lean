import Rime.Counted.Proof.Protocol.Check
open Cost
noncomputable section
set_option synthInstance.maxSize 20000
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
variable {α β : Type} {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v : Val} {c c' : Code} {a a' b b' e e' k m m' n s N : ℕ}

def fourPrice (x : Caps) : Price := let p := loadPrice x
  { a := p.a + 152900000, β := 1, long := 1, ψ := p.ψ, call := p.call + 18 + hold x, big := 9, bit := p.bit + 427585 + 537 * hold x, op := 7 + hold x }
def padsOf (V₂ : Dig) (e₃ : Party x.G → ThirdEntry x.G) (f : Party x.G → Option Seed) (j : Party x.G) : Y x.T (List Wide) :=
  (f j).elim (pure []) fun si => do
    let z : Dig × (Fin (dealtBy j).length → Wide) ← H (.image V₂ j si); test ((e₃ j).images.map (·.1) = some z.1); pure (List.ofFn z.2)
def opened (e₃ : Party x.G → ThirdEntry x.G) (pads : List (List Wide)) (C : PieceSet x.G) : Option (Vec 6 Fq) :=
  (dealer C).bind fun j => (e₃ j).images.bind fun y => y.2[(dealtBy j).idxOf C]?.bind fun t => pads[j.val]?.bind fun l =>
    l[(dealtBy j).idxOf C]?.bind fun w => Wide.read (Wide.xor t w)
def listing (y : ThirdEntry x.G) : Dig × List Dig × Option (B 2592) := (y.rootId, y.pairIds, y.sessionKey)
instance evListing {y : ThirdEntry x.G} [h : Ev E v y third c m] : Ev E v (listing y) idsOf (.comp (.pair (.comp .fst .snd)
    (.pair (.comp .fst (.comp .snd .snd)) (.comp .fst (.comp .snd (.comp .snd .snd))))) c) (m + 17 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, by obtain rfl := g.1; exact ⟨rfl, g.2.2.1, g.2.2.2.1⟩, le_rfl⟩
def seedOf (i : Party x.G) (rs : Dig) (got : Party x.G → List Key) (C : PieceSet x.G) : Y x.T Key :=
  (dealer C).elim failure fun j => if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
def fourTwin (p : Description x.G) (seed : Key) (i : Party x.G) (sigma rs V₂ V₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party x.G → ThirdEntry x.G)
    (q : Party x.G → Dig) (got : Party x.G → List Key) (mine : Option Seed) (f : Party x.G → Option Seed) :
    Y x.T (Message x.G × Option (Run x.G)) := do
  test (f i = mine ∧ ∀ j, (f j).isSome ↔ dealtBy j ≠ [])
  let pads ← (parties x.G).mapM (padsOf V₂ e₃ f)
  let im : PieceSet x.G → Option (Vec 6 Fq) ← pure fun C => opened e₃ pads C
  test (∀ C, (im C).isSome)
  let P : Public x.G ← pure ⟨rho, sid, fun j => listing (e₃ j), fun C => (im C).getD 0⟩
  let V₄ ← view V₃ 4 fun j => .four (f j)
  let gid ← Shake.named p V₄ P
  let k ← (others i).mapM fun j => (H (.pairKey (q j)) : Y x.T Key)
  let l ← (held i).mapM (seedOf i rs got)
  let root : Key ← H (.dealDraw rs .root)
  let secret ← pure (flat (root :: k ++ l))
  let mac : Dig ← H (.mac seed gid (number i) secret); let pad : B (32 * x.G.width) ← H (.box seed mac)
  let y : Box ← pure (xorBytes secret pad.bytes, mac)
  let t ← unbox seed gid (number i) y
  discard (load P i (keys t)); test (y.1 ≠ secret)
  let d : Dig ← H (.certify gid (number i) y); let rnd : Key ← H (.draw sigma V₄ .sig)
  let s ← identitySign seed "certify" d rnd
  pure (.certification V₄ P (y, s), none)
theorem four_twin (p : Description x.G) (seed : Key) (i : Party x.G) (sigma rs V₂ V₃ : Dig) (rho sid e₃ q got mine f) :
    Run.step p seed i (.four sigma rs V₂ V₃ rho sid e₃ q got mine) (.four f) = fourTwin p seed i sigma rs V₂ V₃ rho sid e₃ q got mine f := by
  unfold fourTwin padsOf opened listing
  simp only [Run.step, Shake.named, LawfulMonad.bind_assoc, pure_bind, if_true, Option.bind_eq_bind]
  iterate 8 refine bind_congr fun _ => ?_
  congr 2
  funext C; unfold seedOf; cases dealer C <;> rfl
set_option maxHeartbeats 800000 in
theorem four_made (x : Caps) : Made 155000 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (seed : Key) (i : Party x.G)
    sigma rs V₂ V₃ rho sid e₃ q got mine f u, named θ φ p u → (∀ j, ThirdOk (e₃ j) ∧ (got j).length ≤ 15) →
    _root_.Cost.Ex E δ (textPort θ φ) (pair u (code (seed, i, (.four sigma rs V₂ V₃ rho sid e₃ q got mine : Run x.G), (.four f : Rime.Reply x.G))))
                  (Run.step (T := x.T) p seed i (.four sigma rs V₂ V₃ rho sid e₃ q got mine) (.four f)).run (maybe (both message (maybe inst))) c ((fourPrice x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ p seed i sigma rs V₂ V₃ rho sid e₃ q got mine f u g₀ g₁ => ?_, ?_⟩
  · have : Has (named θ φ) p u := ⟨g₀⟩
    have : Has (sized 258) seed (code seed) := ⟨fits _⟩
    have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    have : Has (sized 514) sigma (code sigma) := ⟨fits _⟩
    have : Has (sized 514) rs (code rs) := ⟨fits _⟩
    have : Has (sized 514) V₂ (code V₂) := ⟨fits _⟩
    have : Has (sized 514) V₃ (code V₃) := ⟨fits _⟩
    have : Has (sized 514) sid (code sid) := ⟨fits _⟩
    have : Has (sized 258) rho (code rho) := ⟨fits _⟩
    have : Has (listed third) e₃ (code e₃) := ⟨listed_code fun j => ⟨rfl, (g₁ j).1⟩⟩
    have : Has (listed (sized 514)) q (code q) := ⟨listed_code fun j => fits _⟩
    have : Has (listed (many (sized 258) 15)) got (code got) := ⟨listed_code fun j => many_snug (E := E) (g₁ j).2⟩
    have : Has (sized 389) mine (code mine) := ⟨fits _⟩
    have : Has (listed (sized 389)) f (code f) := ⟨listed_code fun j => fits _⟩
    change _root_.Cost.Ex E δ _ (pair u (pair (code seed) (pair (code i) (pair (pair (num 4) (pair (code sigma) (pair (code rs) (pair (code V₂)
      (pair (code V₃) (pair (code rho) (pair (code sid) (pair (code e₃) (pair (code q) (pair (code got) (code mine)))))))))))
      (pair (num 4) (code f)))))) _ _ _ _
    rw [four_twin, fourTwin]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      unfold padsOf opened seedOf
      apply testI; intro _; apply bindI; intro pads; apply holdI (bySets (maybe six)); intro im; apply testI; intro _
      apply holdI public'; intro P; apply bindI; intro V₄; apply bindI; intro gid; apply bindI; intro k; apply bindI; intro l
      apply bindI; intro root; apply bindI; intro secret; apply bindI; intro mac; apply bindI; intro pad
      apply holdI (both (sized 3842) (sized 514)); intro y; apply bindI; intro t; apply bindI; intro _; apply testI; intro _
      apply bindI; intro d; apply bindI; intro rnd; apply bindI; intro s; exact endI
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [fourPrice, loadPrice, redraw, draws, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps,
        blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;>
      (try simp (disch := omega) only [max_eq_left, max_eq_right]) <;> omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Protocol
