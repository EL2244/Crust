import Cost.Proof.ShapeMore
import Rime.Counted.Proof.Protocol.Start
open Common Cost Rime.Shake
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
variable {α β : Type} {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v : Val} {c c' : _root_.Cost.Code} {a a' b b' e e' k m m' n s N : ℕ}

instance (priority := 1100) evZeroWide : Ev E v (0 : Wide) wides (zeroVec_made 6).code 140000 :=
  ((zeroVec_made 6).spec le_rfl E v).as fun _ g => by
    rw [show (0 : Wide) = Wide.of 0 from funext fun _ => rfl]; exact ⟨g.1.trans (code_of 0).symm, g.2⟩
def asCode (y : α) : α := y
instance evAsCode [Data α] {y : α} [h : Ev E v y (sized b) c m] : Ev E v (asCode y) (sized b) c m := h
def twoPrice (x : Caps) : Price :=
  { a := hold x * ((piecePrice x).a + imageSteps + 13600000) + 400000, β := 1, long := 1, ψ := 320 * draws x + 5, μ := 9,
    call := draws x + 48 + 6 * hold x, big := 7, bit := hold x * ((piecePrice x).bit + 2685) + 256417, op := 6 + 5 * hold x }
section
variable (i : Party x.G) (sigma rs V₂ sid : Dig) (f : Party x.G → SecondEntry x.G × Shake.Mark Bytes)
def parcelTo (j : Party x.G) : Y x.T ((B 1568 × List Key) × Dig × Dig) := do
  let ek : B 1568 ← pure (f j).1.ek
  let K : Key ← H (.draw sigma V₂ (.m (number j) ek))
  let q : B 1568 × Key ← pure (x.k.enc ek K)
  let s : Dig ← H (.pair q.2 V₂ (number i) (number j) q.1); let y ← dealSeeds rs i j
  let pad : Fin x.G.width → Key ← H (.pad s)
  let t ← pure (hide y pad)
  test (y = [] ∨ t ≠ y)
  let d : Dig ← H (.tag s t); let g : Dig ← H (.give s); pure ((q.1, t), d, g)
def certImages (A : Mat) (l : List (Fin 64 × Pair)) : Y x.T (Option (Dig × List Wide)) := if dealtBy i = [] then pure none else do
  let si : Seed ← H (.dealDraw rs (.opening V₂)); let z : Dig × (Fin (dealtBy i).length → Wide) ← H (.image V₂ i si)
  test (si ≠ 0 ∧ ∀ k, z.2 k ≠ 0)
  pure (some (z.1, List.zipWith (fun y z => asCode (Wide.xor y z)) (l.map fun y => asCode (Wide.of (Common.image A y.2))) (List.ofFn z.2)))
end
def twoTwin (p : Description x.G) (i : Party x.G) (sigma rs V₁ : Dig) (e₁ : Party x.G → FirstEntry) (mine : SecondEntry x.G × Shake.Mark Bytes)
    (f : Party x.G → SecondEntry x.G × Shake.Mark Bytes) : Y x.T (Message x.G × Option (Run x.G)) := do
  let pid ← H (.description p); test (f i = mine)
  all (others i) fun j => do
    let d ← roundDigest V₁ j (f j).1; test (x.G.W.identity.verify (p.keys j) (context "round") d.bytes (f j).2)
  test (∀ j, x.k.valid (f j).1.ek)
  all (parties x.G) fun j => do let d : Dig ← H (.coin pid j (f j).1.coin); test (d = (e₁ j).coin)
  let V₂ ← view V₁ 2 fun j => .two (f j).1
  let z : Key × Dig ← H (.rho V₁ fun j => (f j).1.coin); let A ← expandA z.1
  let out ← (above i).mapM (parcelTo i sigma rs V₂ f)
  let K : Key ← H (.dealDraw rs .root); let k : Key × Key ← H (.rootKey K)
  let ids ← ((above i).zip out).mapM fun o => do let K : Key ← H (.pairKey o.2.2.2); keyId K z.2 i o.1
  let l ← (dealtBy i).mapM fun C => do let K : Key ← H (.dealDraw rs (.seed C)); piece K z.2 C
  let img ← certImages i rs V₂ A l
  let kid ← keyId k.1 z.2 i i
  let y : ThirdEntry x.G ← pure ⟨out.map (·.2.1), kid, ids, none, img⟩
  pure (.three y (out.map (·.1)) (l.map (·.1)),
    some (.three sigma rs V₁ V₂ e₁ z.1 z.2 (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) y))
theorem two_twin (p : Description x.G) (seed : Key) (i : Party x.G) (sigma rs V₁ : Dig) (e₁ mine f) :
    Run.step p seed i (.two sigma rs V₁ e₁ mine) (.two f) = twoTwin p i sigma rs V₁ e₁ mine f := by
  unfold twoTwin parcelTo certImages asCode
  simp only [Run.step, roundDigest, LawfulMonad.bind_assoc, pure_bind, if_true]
  split_ifs <;> simp only [LawfulMonad.bind_assoc, pure_bind]
set_option maxHeartbeats 800000 in
theorem two_made (x : Caps) : Made 125000 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (seed : Key) (i : Party x.G) sigma rs V₁ e₁ y s f u b,
    named θ φ p u → (∀ j, OneOk (e₁ j)) ∧ MarkOk s → (code f).size ≤ b →
    _root_.Cost.Ex E δ (textPort θ φ) (pair u (code (seed, i, (.two sigma rs V₁ e₁ (y, s) : Run x.G), (.two f : Rime.Reply x.G))))
                  (Run.step (T := x.T) p seed i (.two sigma rs V₁ e₁ (y, s)) (.two f)).run (maybe (both message (maybe inst))) c ((twoPrice x).at φ + 5 * b) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ p seed i sigma rs V₁ e₁ y s f u b g₀ g₁ g => ?_, ?_⟩
  · have : Has (named θ φ) p u := ⟨g₀⟩
    have : Has (sized 258) seed (code seed) := ⟨fits _⟩
    have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    have : Has (sized 514) sigma (code sigma) := ⟨fits _⟩
    have : Has (sized 514) rs (code rs) := ⟨fits _⟩
    have : Has (sized 514) V₁ (code V₁) := ⟨fits _⟩
    have : Has (listed one) e₁ (code e₁) := ⟨listed_code fun j => ⟨rfl, g₁.1 j⟩⟩
    have : Has (sized 12805) y (code y) := ⟨fits _⟩
    have : Has mark s (code s) := ⟨rfl, g₁.2⟩
    have : Has (listed (both (sized 12805) (sized b))) f (code f) := ⟨listed_code fun j => ⟨fits _, rfl,
      (le_pair ((part_le (List.mem_ofFn.2 ⟨j, rfl⟩)).trans (show (code (List.ofFn f)).size ≤ b from g))).2⟩⟩
    change _root_.Cost.Ex E δ _ (pair u (pair (code seed) (pair (code i) (pair (pair (num 2) (pair (code sigma) (pair (code rs) (pair (code V₁)
      (pair (code e₁) (pair (code y) (code s))))))) (pair (num 2) (code f)))))) _ _ _ _
    rw [two_twin, twoTwin]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply bindI; intro pid; apply testI; intro _; apply bindI; intro _; apply testI; intro _; apply bindI; intro _
      apply bindI; intro V₂; apply bindI; intro z; apply bindI; intro A
      apply bindM (r' := both (both (sized 12546) (many (sized 258) (hold x))) (both (sized 514) (sized 514)))
      · intro j; unfold parcelTo
        apply holdI (sized 12546); intro ek; apply bindI; intro K; apply holdI (both (sized 12546) (sized 258)); intro q
        apply bindI; intro s; apply bindI; intro y; apply bindI; intro pad; apply holdI (many (sized 258) (hold x)); intro t
        apply testI; intro _; apply bindI; intro d; apply bindI; intro g; exact endI
      intro out; apply bindI; intro K; apply bindI; intro k; apply bindI; intro ids; apply bindI; intro l
      unfold certImages; apply bindI; intro img; apply bindI; intro kid; apply holdI third; intro y; exact endI
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [twoPrice, piecePrice, redraw, draws, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps,
        blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;>
      (try simp (disch := omega) only [max_eq_left, max_eq_right]) <;> omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Protocol
