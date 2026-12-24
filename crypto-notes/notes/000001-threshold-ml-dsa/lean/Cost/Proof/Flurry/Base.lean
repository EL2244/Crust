import Cost.Statement.Flurry
import Cost.Proof.Range.Tools
import Cost.Proof.Nilas.Desk
import Cost.Proof.Nilas.Tools
import Flurry.Proof.BaseVia
/-! # Flurry on the machine: the way values are held, and the parts of a step -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
variable {G : Setting} {F : Form} {Q σ τ α : Type} {R : Q → Type}

class Fine (F : Form) : Prop where out : F.Ok
theorem alone_eq (g : ℕ) : alone g = Range.bare g := rfl
/-- The value at place `k` of a right-nested tuple. -/
def at' : ℕ → Val → Val | 0, w => w.fst | k + 1, w => at' k w.snd
theorem run_nth (E : Library) : ∀ k w, run E (nth k) w = pure (at' k w, 2 * k + 1)
  | 0, _ => rfl
  | k + 1, w => by rw [nth, run]; change Prog.bind (run E (nth k) w.snd) _ = _; rw [run_nth E k]; exact congrArg Prog.ret (Prod.ext rfl (by simp only; omega))
theorem ev_nth {E v} {r : Rep α} {r' : Rep σ} {x : α} {y : σ} {c m} (k : ℕ) (h : Ev E v y r' c m) (e : ∀ w, r' y w → r x (at' k w)) :
    Ev E v x r (.comp (nth k) c) (m + (2 * k + 1) + 1) := h.comp fun w u => ⟨_, _, run_nth E k w, e w u, le_rfl⟩
theorem at_setVal : ∀ k j (u x : Val), at' j (setVal k u x) = if j = k then x else at' j u
  | 0, 0, _, _ => rfl | 0, _ + 1, _, _ => rfl | _ + 1, 0, _, _ => rfl
  | k + 1, j + 1, u, x => (at_setVal k j u.snd x).trans (by simp [at'])
/-- A value that is 0 where nothing was written. -/
def zeroOr [Data α] [Zero α] : Rep α := fun a w => (w = num 0 ∧ a = 0) ∨ w = code a
/-- The bits of a stored record or of an input of `G`, where moves have at most `W` bits. -/
abbrev big (W : ℕ) : ℕ := 2 * W + 2 ^ 19

/-! ## The public states -/
instance : Data (Offer G) := ⟨fun a => code (a.grp, a.i, a.sent)⟩
instance : Data (Key G) := ⟨fun k => code (k.toOpening, k.i, k.kid, k.made, k.body, k.sum, k.done, k.checked, k.budget, k.nu)⟩
instance : Data (Token G) := ⟨fun a => code (a.key, a.cm, a.sw, a.bound)⟩
def GoodKey (n : ℕ) (k : Key G) : Prop := k.grp.length ≤ 64 ∧ k.i ∉ G.C ∧ k.i ∈ k.D ∧ G.T ≤ #k.D ∧ ∀ j, k.budget j ≤ (n + 1) * 2 ^ 72
def keyed' (W n : ℕ) : Rep (Key G) := fun k w => w = code k ∧ (code k.toOpening).size ≤ W + 2 ^ 10 ∧ (∀ d ∈ k.done, (code d.1).size ≤ W + 2 ^ 14) ∧ GoodKey n k
/-- The openings under a key id: none, one, or several. -/
def seen (m : Mem G) (kid : Dig) : Option (Option (Opening G)) :=
  (m.opened.find? (·.2.1 = kid)).map fun e => if ∀ x ∈ m.opened, x.2.1 = kid → x.2.2 = e.2.2 then some e.2.2 else none
/-- The public states after at most `n` steps. The lists of the history are held as the sets and counts that programs read. -/
structure Holds (W n : ℕ) (m : Mem G) (w : Val) : Prop where
  next : at' 0 w = num m.next ∧ m.next ≤ n
  offers : table (maybe fun a u => sized (big W) a u ∧ a.grp.length ≤ 64 ∧ a.i ∉ G.C) m.offers (at' 1 w)
  keys : table (maybe (keyed' W n)) m.keys (at' 2 w)
  tokens : table (maybe fun a u => sized (big W) a u ∧ ∀ ct ∈ a.bound, ct.mu.length = 64) m.tokens (at' 3 w)
  named : table zeroOr m.named (at' 4 w)
  count : at' 5 w = num m.opened.length ∧ m.opened.length ≤ n
  opened : table asCode (fun y : Party G × Dig => m.Opened y.2 y.1) (at' 6 w)
  seen : table (sized (big W)) (seen m) (at' 7 w)
  finished : asSet m.finished (at' 8 w)
  head : sized (big W) m.vouched.head? (at' 9 w)
  backs : table asCode m.Backs (at' 10 w)
  bound : table asCode (fun y : Party G × Request G => m.Bound y.2 y.1) (at' 11 w)
  revealed : asSet m.revealed (at' 12 w) ∧ m.revealed.length ≤ n
  complete : table asCode (fun y : Vouch G × Bytes => (complete m y.1 y.2).ncard) (at' 13 w)
  answered : asSet m.answered (at' 14 w)
  invited : asSet m.invited (at' 15 w)
  given : asSet m.given (at' 16 w)
abbrev memory (W n : ℕ) : Rep (Mem G) := Holds W n
/-- The history has only grown. -/
def Grown (m m' : Mem G) : Prop := m.opened <:+ m'.opened ∧ m.revealed <:+ m'.revealed

/-! ## The parts that touch a secret -/
structure Codes where (g h note offer «open» keep enter commit reveal answer give take : Code)
def Codes.light (k : Codes) : ℕ := k.g.size + k.h.size + k.note.size + k.give.size + k.take.size
def Codes.heavy (k : Codes) : ℕ := k.offer.size + k.open.size + k.keep.size + k.enter.size + k.commit.size + k.reveal.size + k.answer.size
/-- A result or a refusal, beside the state. -/
abbrev res [Data α] (b : ℕ) (S : Rep σ) : Rep (Option α × σ) := both (sized b) S
/-- A challenge with entries in -1, 0, 1. -/
def ternary : Rep (Fin 256 → ℤ) := fun c w => ball c w ∧ ∀ i, |c i| ≤ 1
/-- The codes `k` play the parts of `c`. `S n m` holds the secret state after at most `n` steps, beside the public states `m`. A call of a hash on `j` bits,
and its note, take `η j` steps each, Give and Take `φ'`, and the other parts `φ`. A part runs on (its arguments, the public states, the secret state). -/
structure Parts (c : _root_.Flurry.Code G σ R) (J : Port Q R) (S : ℕ → Mem G → Rep σ) (k : Codes) (W : ℕ) (η : ℕ → ℕ) (φ φ' : ℕ) : Prop where
  up : Monotone η
  mono : ∀ n n' m m' s w, S n m s w → n ≤ n' → Grown m m' → S n' m' s w
  g : ∀ n m x s w, S n m s w → Ex lib 0 J (pair (code x) w) (c.g x s) (sized (2 ^ 17)) k.g (η (code x).size)
  h : ∀ n m y s w, S n m s w → Ex lib 0 J (pair (code y) w) (c.h y s) (sized 2050) k.h (η (code y).size)
  note : ∀ n m x d s w, S n m s w → Ev lib (pair (code (x, d)) w) (c.note x d s) (S n m) k.note (η (code (x, d)).size)
  offer : ∀ n m u grp i s w, n < 2 ^ 66 → memory W n m u → S n m s w → grp.length ≤ 64 → i ∉ G.C →
    Ex lib 0 J (pair (code (grp, i)) (pair u w)) ((c.offer m grp i).run s) (res (2 ^ 23) (S n m)) k.offer φ
  «open» : ∀ n m u (o : ℕ) y s w, n < 2 ^ 66 → memory W n m u → S n m s w → (code o).size ≤ W → (code y).size ≤ big W → GoodKey n y → m.opened.length < G.U →
    Ex lib 0 J (pair (code (o, y)) (pair u w)) ((c.open m o y).run s) (fun r z => sized 400 r.1 z.fst ∧
      ∀ m', Grown m m' → (r.1.isSome → m.opened.length < m'.opened.length) → S (n + 1) m' r.2 z.snd) k.open φ
  keep : ∀ n m u (κ : ℕ) y r t sum s w, n < 2 ^ 66 → memory W n m u → S n m s w → (code κ).size ≤ W + 67 → (code y).size ≤ big W → GoodKey n y → (code r).size ≤ big W →
    Ex lib 0 J (pair (code (κ, y, r, t, sum)) (pair u w)) ((c.keep m κ y r t sum).run s) (res 300 (S n m)) k.keep φ
  enter : ∀ n m u (κ : ℕ) y r t sum v s w, n < 2 ^ 66 → memory W n m u → S n m s w → (code κ).size ≤ W + 67 → (code y).size ≤ big W → GoodKey n y → (code r).size ≤ big W →
    Ex lib 0 J (pair (code (κ, y, r, t, sum, v)) (pair u w)) ((c.enter m κ y r t sum v).run s) (res 600 (S n m)) k.enter φ
  commit : ∀ n m u y s w, n < 2 ^ 66 → memory W n m u → S n m s w → (code y).size ≤ big W → GoodKey n y →
    Ex lib 0 J (pair (code y) (pair u w)) ((c.commit m y).run s) (res (2 ^ 17) (S n m)) k.commit φ
  reveal : ∀ n m u (t : ℕ) y a ct s w, n < 2 ^ 66 → memory W n m u → S n m s w → (code t).size ≤ W → (code y).size ≤ big W → GoodKey n y → (code a).size ≤ big W →
    (code ct).size ≤ big W → ct.mu.length = 64 → y.i ∈ ct.S → ct.kid = y.kid →
    Ex lib 0 J (pair (code (t, y, a, ct)) (pair u w)) ((c.reveal m t y a ct).run s) (fun r z => sized 400 r.1 z.fst ∧
      ∀ m', Grown m m' → (r.1.isSome → m'.Bound ct y.i) → S (n + 1) m' r.2 z.snd) k.reveal φ
  answer : ∀ n m u (t : ℕ) y a ct t' e v β s w, n < 2 ^ 66 → memory W n m u → S n m s w → (code t).size ≤ W → (code y).size ≤ big W → GoodKey n y →
    (code a).size ≤ big W → (code ct).size ≤ big W → ternary e v →
    Ex lib 0 J (pair (pair (code (t, y, a, ct, t', β)) v) (pair u w)) ((c.answer m t y a ct t' e β).run s) (res (2 ^ 16) (S n m)) k.answer φ
  give : ∀ n m u y j x s w, n < 2 ^ 66 → memory W n m u → S n m s w → (code y).size ≤ big W → GoodKey n y → (code x).size ≤ 2 ^ 17 →
    Ex lib 0 J (pair (code (y, j, x)) (pair u w)) ((c.give m y j x).run s) (res 300 (S n m)) k.give φ'
  take : ∀ n m u y j x tag s w, n < 2 ^ 66 → memory W n m u → S n m s w → (code y).size ≤ big W → GoodKey n y → (code x).size ≤ 2 ^ 17 →
    Ex lib 0 J (pair (code (y, j, x, tag)) (pair u w)) ((c.take m y j x tag).run s) (res 10 (S n m)) k.take φ'
/-- The calls that the layer of the set-up sends to the steps, beside queries and looks at the memory. -/
def Tame : Call G → Prop
  | .g _ | .h _ | .peek => False | .offer h _ | .enter h .. => h.length ≤ 64 | .give _ _ _ γ => γ < 2 ^ 64 | .take _ _ γ _ => ∀ j, γ j < 2 ^ 64 | _ => True
def stepFee (N W : ℕ) (η : ℕ → ℕ) (φ φ' : ℕ) : ℕ := φ + N * φ' + (4 * N + 16) * η (2 * big W) + 2 ^ 34 + 2 ^ 10 * (N + 1) * big W

/-! ## The layer of the set-up -/
/-- What serves the layer: the steps with their state, `H` as the parties read it, and the steps with lasting keys. -/
structure Server (F : Form) (R : Q → Type) (τ : Type) where
  (core : (x : Call F.G) → τ → Prog Q R (x.Reply × τ)) (look : Bytes → τ → Prog Q R Out)
  (extra : (x : Ext F.G F.kit.kem) → τ → Prog Q R (x.Ans (stock F.L))) (shown : τ → Mem F.G)
  (looks : ∀ y t, core (.h y) t = (some ·, t) <$> look y t) (peeks : ∀ t, core .peek t = pure (some (shown t), t))
def Server.host (X : Server F R τ) : (x : Call F.G ⊕ Ext F.G F.kit.kem) → τ → Prog Q R (Setup.Below F.G (stock F.L) F.kit.kem x × τ)
  | .inl x, t => X.core x t | .inr x, t => (·, t) <$> X.extra x t
/-- What the KEM reads of a step. -/
abbrev encIn (i j : Party G) (e : Bytes) : Val := code (1, i, j, e)
abbrev decIn (j : Party G) (c : Bytes) : Val := code (2, j, c)
/-- A step of the KEM holds the label of `G` for its pair key, and then what the KEM reads. -/
instance : Data (Ext G F.kit.kem) := ⟨fun
  | .sign i m => code (0, i, m) | .encaps h i j e => code (1, (5, h, i, j), 1, i, j, e) | .decaps h i j c => code (2, (5, h, i, j), 2, j, c)⟩
instance : ∀ x : Ext G F.kit.kem, Data (x.Ans (stock F.L))
  | .sign .. => inferInstanceAs (Data (Option Sig)) | .encaps .. => inferInstanceAs (Data (Bytes × PairKey)) | .decaps .. => inferInstanceAs (Data PairKey)
/-- The codes play the server: a step in `s` steps, `H` on `j` bits in `toll γ (j + 3)`, a signature in `σ`, and an algorithm of the KEM with the hash of its secret in `κ`. -/
structure Serves (X : Server F R τ) (J : Port Q R) (T : ℕ → Rep τ) (core look head extra : Code) (W γ s σ κ : ℕ) : Prop where
  price : 16 ≤ γ
  mono : ∀ n n' t w, T n t w → n ≤ n' → T n' t w
  core : ∀ n x t w, n < 2 ^ 66 → Tame x → (code x).size ≤ W → T n t w →
    Ex lib 0 J (pair (code x) w) (X.core x t) (both (sized (2 ^ 23)) (T (n + 1))) core s
  look : ∀ n y t w, T n t w → Ex lib 0 J (pair (code y) w) (X.look y t) (sized 2050) look (toll γ ((code y).size + 2) - 16)
  head : ∀ n t w, T n t w → Ev lib w (X.shown t).vouched.head? (sized (big W)) head 100
  sign : ∀ n i m t w, T n t w → (code m).size ≤ big W + 2 ^ 12 → Ex lib 0 J (pair (code (.sign i m : Ext F.G F.kit.kem)) w) (X.extra (.sign i m) t) (sized (2 ^ 17)) extra σ
  encaps : ∀ n h i j e t w, T n t w → h.length ≤ 64 → Small e → Ex lib 0 J (pair (code (.encaps h i j e : Ext F.G F.kit.kem)) w) (X.extra (.encaps h i j e) t)
    (fun r z => z = code (α := Bytes × PairKey) r ∧ Small r.1) extra κ
  decaps : ∀ n h i j c t w, T n t w → h.length ≤ 64 → Small c → Ex lib 0 J (pair (code (.decaps h i j c : Ext F.G F.kit.kem)) w) (X.extra (.decaps h i j c) t)
    (asCode (α := PairKey)) extra κ
abbrev Board (F : Form) := Desk F.G (stock F.L) F.kit.kem
/-- The name under which a string is kept for vouches or pair messages. -/
def Taken (d : Board F) (h : Bytes) : Prop := ∃ x ∈ d.signed, (strings F.G F.kit).Reserved h x.2
/-- The desk after at most `n` steps, with the public keys of the KEM and the parties' own pair keys. -/
structure Laid (W n : ℕ) (ek : Party F.G → Bytes) (own : Party F.G → PairKey) (d : Board F) (w : Val) : Prop where
  h : at' 0 w = code d.h ∧ ∀ h ∈ d.h, h.length ≤ 64
  vk : table (asCode (α := Instance)) d.vk (at' 1 w)
  sent : table (table (maybe (asCode (α := Bytes × PairKey)))) d.sent (at' 2 w) ∧ ∀ i j, ∀ y ∈ d.sent i j, Small y.1
  joined : asSet d.joined (at' 3 w)
  signed : asSet d.signed (at' 4 w)
  taken : ∀ h : Bytes, h.length ≤ 64 → (at' 5 w).get (code h).path = code (Taken d h)
  passed : many (sized (α := Party F.G × Bytes × Sig) (2 * big W)) (n * 128) d.passed (at' 6 w)
  ek : table (fun e u => u = code e ∧ Small e) ek (at' 7 w)
  own : table asCode own (at' 8 w)
abbrev wide (F : Form) : ℕ := (F.N + 4) ^ 2 * 2 ^ 19
def frontFee (N W γ s σ κ : ℕ) : ℕ := 2 * s + σ + N * (κ + 2 ^ 30 + 8 * toll γ (big W + 2 ^ 15) + 2 ^ 8 * big W) + 2 ^ 20
end Cost.Flurry
