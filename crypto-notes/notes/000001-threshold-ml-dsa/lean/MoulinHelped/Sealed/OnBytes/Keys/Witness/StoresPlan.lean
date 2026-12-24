import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresStatement
import MoulinHelped.Sealed.OnBytes.Witness.RunAsks
import MoulinHelped.Sealed.OnBytes.Witness.Two.Late
/-! # The plan of the runs that store and sign -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.Fast.Witness (mk0D_ok)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)

/-! ## Three parties, one after the other -/
abbrev s0 : Sit := ⟨0, by decide⟩
abbrev s1 : Sit := ⟨1, by decide⟩
abbrev s2 : Sit := ⟨2, by decide⟩
theorem sorted : (univ : Finset Sit).sort (· ≤ ·) = [s0, s1, s2] := (Fin.sort_univ 3).trans rfl
theorem sit (j : Sit) : j = s0 ∨ j = s1 ∨ j = s2 := by simpa [sorted] using (Finset.mem_sort (· ≤ ·)).2 (mem_univ j)
theorem all_rounds {P : ℕ → Finset Sit → Prop} {N : ℕ} (step : ∀ n < N, ∀ D, ∀ j ∉ D, P n D → P n (insert j D))
    (next : ∀ n < N, P n univ → P (n + 1) ∅) (first : P 0 ∅) : ∀ n ≤ N, P n ∅ := by
  intro n
  induction n with
  | zero => exact fun _ => first
  | succ n ih =>
    refine fun u => next n u ?_
    have (D : Finset Sit) : P n D := D.induction_on (ih (by omega)) fun j D m => step n u D j m
    exact this _
def lvl (n : ℕ) (D : Finset Sit) (j : Sit) : ℕ := if j ∈ D then n + 1 else n
theorem lvl_self {n D} (j : Sit) : lvl n (insert j D) j = n + 1 := if_pos (mem_insert_self ..)
theorem lvl_out {n D} {j : Sit} (u : j ∉ D) : lvl n D j = n := if_neg u
theorem lvl_other {n D} {i j : Sit} (u : i ≠ j) : lvl n (insert j D) i = lvl n D i := by simp [lvl, u]
theorem lvl_next (n) (j : Sit) : lvl (n + 1) ∅ j = lvl n univ j := by simp [lvl]

/-! ## Tasks and replies -/
abbrev tK : Task Tri := .keygen 0
abbrev site : Site := ⟨0, zeros 96⟩
abbrev kem : MoulinHelped.Kem := MoulinHelped.ByteMove.Wit.plainKem
abbrev W : Wire Tri := site.wire
abbrev F (n : ℕ) : List (Field Tri) := MoulinHelped.ByteMove.Two.at' tK n
/-- The parts of the two tasks, where the hashes and the name are 0. -/
def parts : List Bytes := site.making (G := Tri) (zeros 64)
def partsB : List Bytes := [text "moulin-h-1", [2], [4], zeros 64, counted [1, 2, 3], zeros 64, counted [1, 2], zeros 64, text "sealed"]
/-- The reply to party i on the messages b of round n + 1. Nonces, ciphertexts, tags, sums and hashes are 0. -/
def replyTo (b : Sit → Message Tri) (n : ℕ) (i : Sit) : Bytes := let c := commonOf tK (F n) b fun _ => zeros 64
  le 4 c.length ++ c ++ privateOf tK (F n) b (fun _ _ => zeros 1568) i ++ (if n ≤ 1 then [] else zeros 48) ++ zeros 192

/-! ## The table -/
/-- The identifier of the batch, and each context of pads. -/
def one : Dig := fun _ => 1
theorem one_ne : one ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
def hashed : Raw → Dig | .rid p _ => if p = partsB then one else 0 | .opening .. | .deposit .. | .context .. => one | _ => 0
/-- The values at the points of OnBytes/Process. A run key is the identifier. The streams and the late pads of the key run come from T, the streams of the batch from T'. -/
structure Valued (γ : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z) (h : Oracles) (T T' : Table Tri) : Prop where
  ora : ∀ z, γ (.inl z) = h z
  hash : ∀ x, γ (.inr (.hash x)) = hashed x
  nonce : ∀ d i p, p < 2 ^ 64 → γ (.inr (.nonce d i p)) = (0 : Dig)
  mark : ∀ k l a b v, γ (.inr (.keyed k (.mark l a b v))) = (0 : Mark)
  echo : ∀ k a b v (x y : Bytes), x.length < 2 ^ 64 → y.length < 2 ^ 64 → γ (.inr (.keyed k (.echo a b v (.inl (x, y))))) = (0 : Mac)
  audit : ∀ r w, γ (.inr (.audit r w)) = (0 : Stream)
  cover : ∀ l s v i, γ (.inr (.cover l s v i)) = (0 : Stream)
  run : ∀ k rid p, γ (.inr (.keyed k (.run rid p))) = rid
  streams : ∀ k a b, γ (.inr (.streams k a b)) = (if k = one then T' else T) a b
  dither : ∀ x y z i c, ditherAt i (γ (.inr (.dither x y z i c))) = 0
  markHash : ∀ v a b y, γ (.inr (.markHash v a b y)) = (0 : Dig)
  pad : ∀ k v p, γ (.inr (.keyed k (.pad v p))) = if v = one then Run.lane p else T p.1 p.2 .online
/-- The answers to party i, whose pair keys and hedge are 0. -/
structure Calm (γ : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z) (T : Table Tri) (i : Sit) (a : (x : Wish Tri) → x.Ans) : Prop where
  (old : ∀ κ x, a (.old κ x) = Run.asks γ i x) (cts : ∀ c, a (.cts c) = (0 : Dig))
  flow : ∀ j h out, a (.flow j h 0 out) = if out then T i j else T j i
  wide : ∀ s th, a (.wide s th) = (0 : Vals)
abbrev Board := Config (onBytes site kem Tri)
abbrev rule : Model (onBytes site kem Tri) := .static fun c => c.T - 1
/-- The seeds of the KEM keys. -/
def seed (i : Sit) : Dig := fun _ => .ofNat 256 i
/-- Nobody is corrupt, spare keys and hedges are 0, the machines know the keys, and each secret that a machine made is 0. -/
structure Clear (c : Board) : Prop where
  (clean : ∀ i, ¬ c.log.Corrupt i) (zero : ∀ i, (c.state i).1.1 = (0, 0)) (pk : ∀ i, (c.state i).2.pk = RealKem.publicKeys kem seed) (made : ∀ i, ∀ y ∈ (c.state i).2.made, y.2 = 0)
def start : Board := ⟨⟨([], ()), []⟩, fun i => (((0, 0), {}), { seed := seed i, pk := RealKem.publicKeys kem seed }), RealKem.publicKeys kem seed⟩
/-- The order that a move of the network gives. -/
def orderOf : Bid → Order Tri | .open p .. => .start p tK (2 ^ 64, 0) parts | .copy p p' => .copy p p' | .feed p y => .feed p y
def orderBy (key : KeyInfo) : Command (types Tri Unit) ⊕ Bid → Command (types Tri Unit) ⊕ Order Tri
  | .inr (.open 1 ..) => .inr (.start 1 (tb key) (2 ^ 64 * 2, 0) partsB) | x => x.map id orderOf
/-- The moves of the two runs. -/
def May (key : KeyInfo) (c : Board) (i : Sit) (x : Command (types Tri Unit) ⊕ Bid) : Prop := x = .inr (.open 0 (encode parts) 0 0) ∨ (∃ p y, x = .inr (.feed p y)) ∨
  x = .inr (.open 1 (encode partsB) 0 0) ∧ (((c.state i).1.2.named.map fun y => (y.1, y.2.1)).lookup (zeros 64) = some key) ∨ (∃ r, x = .inl r) ∧ ∀ t, ¬ c.log.Started i 0 t
/-- Some table answers each party calmly, and a step of the game is the step of the desk at these answers. -/
def TablePart : Prop := ∀ g T T' (key : KeyInfo), ∃ f e, ∀ m, ∃ γ, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans, Valued γ g T T' ∧ (∀ i, Calm γ T i (a i)) ∧
  (∀ p : Prog (Threshold.Move (onBytes site kem Tri)) Threshold.Move.Reply Unit,
    eval (tableAt g f e m) (p.serve rule.answer start) ∈ (fixed (tableAt g f e m) (rule.play Tri.corrupt fun _ => p)).support) ∧
  ∀ (c : Board) i x, Clear c → May key c i x → let y := eval (a i) ((c.state i).1.2.step i W (orderBy key x))
    ∃ u, let c' : Board := ⟨c.log.add (.step i 0 x y.1 []), update c.state i (((0, 0), y.2), u), c.shared⟩
      eval (tableAt g f e m) (rule.answer (.step i 0 x) c) = (some (y.1, []), c') ∧ Clear c'

/-! ## The forms -/
/-- How a party reads the replies of key generation, and what its tags cover. -/
structure FormPart : Prop where
  shape : W.shape parts = some (tK, [])
  first : ∀ (a : Seat Tri) i b, a.proc.t = tK → a.proc.depth = 0 → ∃ cts list own, a.reads i W (.reply (replyTo b 0 i)) = pure (.greet 0 cts list own) ∧
    W.cts tK i own = some cts ∧ list i = 0 ∧ list.row.getD (((everyone tK).sort (· ≤ ·)).idxOf i) 0 = list i
  later : ∀ (a : Seat Tri) i b n, a.proc.t = tK → a.proc.depth = n → 1 ≤ n → n < 31 → lastEntry i a.proc.memory = (b i).entry i →
    ∃ r list own, a.reads i W (.reply (replyTo b n i)) = pure (.layer (.reply r (handOf tK (F n) b i) 0 (if n ≤ 1 then none else some 0) list own)) ∧
      MoulinHelped.ByteMove.Two.Fits tK (F n) b r ∧ r.request = ([], []) ∧ list i = 0
  said : ∀ (f : Face Tri) (b : Sit → Message Tri) i j e, f.task = tK → f.past.length < 31 → (∀ r ∈ f.past, r.request.1 = []) → j ≠ i →
    (e = listOf tK (F f.past.length) b j ∧ (((F f.past.length).find? MoulinHelped.Linking.Field.Tags).isSome ∨ 23 ≤ f.past.length) ∨
      e = handOf tK (F f.past.length) b i false j ∧ 23 ≤ f.past.length) →
    ∃ x, W.said f j e = .inl x ∧ x.1.length < 2 ^ 64 ∧ x.2.length < 2 ^ 64
end MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
