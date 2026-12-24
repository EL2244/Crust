import Cost.Proof.ShapeMore
import Rime.Counted.Proof.Protocol.Start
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

theorem many_mem' {r r' : _root_.Cost.Rep α} : ∀ {l : List α} {k w}, many r k l w → (∀ y ∈ l, ∀ u, r y u → r' y u) → many r' k l w
  | [], _, _, h, _ => many_nil.2 (many_nil.1 h)
  | y :: l, _, _, h, g => by
    obtain ⟨u, t, rfl, h₁, h₂⟩ := h.split
    exact (many.cons (g y (by simp) u h₁) (many_mem' h₂ fun z e => g z (by simp [e]))).le h.1
class WantList (E : Library) (v : Val) (f : Fin n → α) (r : outParam (_root_.Cost.Rep α)) (c : outParam Code) (m : outParam ℕ) : Prop where
  out : Ev E v f (listed r) c m
instance {f : Fin n → α} {r} [h : Ev E v f (listed r) c m] : WantList E v f r c m := ⟨h⟩
theorem holdList {Q R} {J : Port Q R} {f : (Fin n → α) → OptionT (Prog Q R) β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} {y} [h : WantList E v y r c m]
    (h' : ∀ z : _root_.Cost.Held (listed r), _root_.Cost.Ex E δ J (pair v z.w) (f z.a).run (maybe r') c' m') :
    _root_.Cost.Ex E δ J v (pure y >>= f).run (maybe r') (.comp c' (.pair .id c)) (m + m' + 3) := holdBy _ h.out h'
def threePrice (x : Caps) : Price :=
  { a := 2455000 + 521000 * hold x, β := 1, long := 1, μ := 5, call := 20, big := 9, bit := 2025394, op := 2 }
def takeFrom (i : Party x.G) (V₂ : Dig) (dk : B 3168) (f : Party x.G → ThirdEntry x.G) (o : Party x.G × B 1568 × List Key) : Y x.T (List Key × Dig) := do
  let s : Dig ← H (.pair (x.k.dec dk o.2.1) V₂ (number o.1) (number i) o.2.1)
  let t : Dig ← H (.tag s o.2.2)
  test ((f o.1).tags[(above o.1).idxOf i]? = some t)
  let pad : Fin x.G.width → Key ← H (.pad s); let g : Dig ← H (.give s)
  pure (hide o.2.2 pad, g)
def threeTwin (p : Description x.G) (i : Party x.G) (sigma rs V₁ V₂ : Dig) (e₁ : Party x.G → FirstEntry) (rho : Key) (sid : Dig) (q : Party x.G → Dig)
    (mine : ThirdEntry x.G) (f : Party x.G → ThirdEntry x.G) (parcel : Party x.G → B 1568 × List Key) : Y x.T (Message x.G × Option (Run x.G)) := do
  let pid ← H (.description p)
  test ((∀ j, (f j).tags.length = (above j).length) ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧ f i = mine)
  let d : Dig ← H (.draw sigma V₁ .kem); let dk : B 3168 ← pure (x.k.gen d).2
  let l ← pure ((below i).map fun j => (j, parcel j))
  let got ← l.mapM (takeFrom i V₂ dk f)
  test (∀ j, Rime.Listed j (f j).pairIds (f j).sessionKey ∧ (f j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
  all ((below i).zip got) fun o => do let d : Dig ← H (.dealDigest pid o.1 i o.2.1); test ((e₁ o.1).deal o.1 i = some d)
  let V₃ ← view V₂ 3 fun j => .three (f j)
  let si : Option Seed ← (if dealtBy i = [] then pure none else (H (.dealDraw rs (.opening V₂)) : Y x.T Seed) >>= fun y => pure (some y))
  let ps : Party x.G → Dig ← pure fun j => (got[j.val]?.map (·.2)).getD (q j)
  let ys : Party x.G → List Key ← pure fun j => (got[j.val]?.map (·.1)).getD []
  pure (.four si, some (.four sigma rs V₂ V₃ rho sid f ps ys si))
theorem three_twin (p : Description x.G) (seed : Key) (i : Party x.G) (sigma rs V₁ V₂ : Dig) (e₁ rho sid q mine f parcel) :
    Run.step p seed i (.three sigma rs V₁ V₂ e₁ rho sid q mine) (.three f parcel) = threeTwin p i sigma rs V₁ V₂ e₁ rho sid q mine f parcel := by
  unfold threeTwin takeFrom
  simp only [Run.step, LawfulMonad.bind_assoc, pure_bind, List.mapM_map, Function.comp_def, ← bind_pure_comp]
  split_ifs <;> simp only [LawfulMonad.bind_assoc, pure_bind]
set_option maxHeartbeats 800000 in
theorem three_made (x : Caps) : Made 7800 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (seed : Key) (i : Party x.G)
    sigma rs V₁ V₂ e₁ rho sid q mine f parcel u b, named θ φ p u → (∀ j, OneOk (e₁ j)) ∧ ThirdOk mine → (code (f, parcel)).size ≤ b →
    _root_.Cost.Ex E δ (textPort θ φ) (pair u (code (seed, i, (.three sigma rs V₁ V₂ e₁ rho sid q mine : Run x.G), (.three f parcel : Rime.Reply x.G))))
                  (Run.step (T := x.T) p seed i (.three sigma rs V₁ V₂ e₁ rho sid q mine) (.three f parcel)).run (maybe (both message (maybe inst))) c ((threePrice x).at φ + b) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ p seed i sigma rs V₁ V₂ e₁ rho sid q mine f parcel u b g₀ g₁ g => ?_, ?_⟩
  · have : Has (named θ φ) p u := ⟨g₀⟩
    have : Has (sized 258) seed (code seed) := ⟨fits _⟩
    have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    have : Has (sized 514) sigma (code sigma) := ⟨fits _⟩
    have : Has (sized 514) rs (code rs) := ⟨fits _⟩
    have : Has (sized 514) V₁ (code V₁) := ⟨fits _⟩
    have : Has (sized 514) V₂ (code V₂) := ⟨fits _⟩
    have : Has (sized 514) sid (code sid) := ⟨fits _⟩
    have : Has (sized 258) rho (code rho) := ⟨fits _⟩
    have : Has (listed one) e₁ (code e₁) := ⟨listed_code fun j => ⟨rfl, g₁.1 j⟩⟩
    have : Has (listed (sized 514)) q (code q) := ⟨listed_code fun j => fits _⟩
    have : Has third mine (code mine) := ⟨rfl, g₁.2⟩
    have : Has (sized b) parcel (code parcel) := ⟨rfl, (le_pair g).2⟩
    change _root_.Cost.Ex E δ _ (pair u (pair (code seed) (pair (code i) (pair (pair (num 3) (pair (code sigma) (pair (code rs) (pair (code V₁)
      (pair (code V₂) (pair (code e₁) (pair (code rho) (pair (code sid) (pair (code q) (code mine))))))))))
      (pair (num 3) (pair (code f) (code parcel))))))) _ _ _ _
    rw [three_twin, threeTwin]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      have h₁ : Has (sized b) f (code f) := ⟨rfl, (le_pair g).1⟩
      apply bindI; intro pid; apply testI; intro t; apply bindI; intro d; apply holdI (sized 25346); intro dk
      apply holdBy (many (both (sized 4) (both (sized 12546) (many (sized 258) (hold x)))) 4)
      · refine (Ev.want (r := many (both (sized 4) (sized b)) 4)).as fun _ g => many_mem' g fun y e w g => ⟨g.1, ?_⟩
        obtain ⟨j, e', rfl⟩ := List.mem_map.1 e
        rw [g.2.1]; exact ⟨fits _, many_snug (E := E) ((t.2.1 j e').trans_le (sent_le L.row j i))⟩
      intro l
      apply bindM (r' := both (many (sized 258) (hold x)) (sized 514))
      · intro o; unfold takeFrom
        apply bindI; intro s; apply bindI; intro t; apply testI; intro _; apply bindI; intro pad; apply bindI; intro g; exact endI
      intro got; apply testI; intro t'; clear h₁
      have : Has (listed third) f (code f) := ⟨listed_code fun j => ⟨rfl, (t.1 j).trans_le (above_le L.row j), (listed_ok L.row (t' j).1).1,
        (listed_ok L.row (t' j).1).2, fun z e => (images_ok L.row (t' j).2 z e).trans (by decide)⟩⟩
      apply bindI; intro _; apply bindI; intro V₃; apply bindI; intro si
      apply holdList; intro ps; apply holdList; intro ys; exact endI
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [threePrice, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps,
        blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;>
      (try simp (disch := omega) only [max_eq_left, max_eq_right]) <;> omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Protocol
