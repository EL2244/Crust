import MoulinUnaided.Whole.Pairwise.Hosts
import MoulinUnaided.Whole.Pairwise.Kem
/-! # Keys of the channels to owners of long-term keys named late, with the encapsulation scheme on the game's oracles

This module defines the layer of keys for the security statement. The encapsulation scheme runs as code that calls the
oracles H and SHAKE128 of the game below. These oracles are ideal cells of that game. The first step computes the key
pairs of all owners of long-term keys from uniform seeds. It also computes all ciphertexts between honest parties,
drawn ahead, from uniform seeds. Beyond the protocol, the adversary may call H and SHAKE128 directly at the points
that the encapsulation scheme uses. -/
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
open Classical Finset
open Common (ofCoins Two laws lazy)
open Common (Layer Game Nothing onBelow)
open Common.Hop (lower)
export MoulinUnaided.Whole.Pairwise.KemCode (Hash Ans law Site Val Code read run Kem Asked all listed marks)
variable {G : Moulin.Engine.Setup} {T : Kinds} {α β ι I Q Q₀ Q' : Type} {R : Q → Type} {R₀ : Q₀ → Type} {R' : Q' → Type} {N : Hosts G}

variable (K : Kem) (Λ : Layer I R₀ α (Public N) Ans Bool)
/-- The layer `Λ` with the oracles H and SHAKE128 made into cells of its own, drawn by their law. The resulting layer
calls nothing below. -/
abbrev closed : Layer I R₀ α (Public N) Nothing Bool :=
  ⟨Λ.σ, Hash ⊕ Λ.Z, Two Ans Λ.V, laws law Λ.ν, fun p => lower (Λ.first p), fun x s => lower (Λ.host x s),
    fun a s => lower (Λ.last a s)⟩
abbrev pinned (τ : Tab Ans) : Layer I R₀ α (Public N) Ans Bool :=
  let fix {γ : Type} (p : Prog (Hash ⊕ Λ.Z) (Two Ans Λ.V) γ) : Prog (Hash ⊕ Λ.Z) (Two Ans Λ.V) γ :=
    p.via fun | .inl z => (τ z).elim (call (Sum.inl z)) pure | .inr z => call (Sum.inr z)
  { Λ with first := fun i => fix (Λ.first i), host := fun x s => fix (Λ.host x s), last := fun a s => fix (Λ.last a s) }
/-- The program that computes the key pairs of the owners of long-term keys from the seeds `w`. It then encapsulates each
ciphertext between honest parties, drawn ahead, from the seeds `m`, to the public key of the owner of its slot. The
map `fix` may change the public keys before the encapsulations. -/
def made (fix : Public N → Public N) (w : Host N → Wide) (m : Slot N → Block) : Code (Drawn N) := do
  let k ← all fun a => K.gen (w a); let pk := fix (k · |>.1)
  pure ⟨pk, (k · |>.2), ← all fun s : Slot N => K.enc (pk s.1) (m s)⟩
/-- The program that draws uniform seeds for the keys and the ciphertexts. It runs `made` on them with the public keys
unchanged and sends each oracle call to `h`. -/
def hosts (h : (s : Site) → Prog Q R (Val s)) : Prog Q R (Drawn N) := do
  let w ← sample (unif ((Host N → Wide) × (Slot N → Block))); (made K id w.1 w.2).via h
def given : Game (I × Drawn N) (Two R₀ Val) α := .on (laws law Λ.ν)
  (do let k ← hosts K (read fun y => call (Sum.inl y)); let y ← Λ.first k.pk; pure ((y.1, k), y.2))
  (fun | .inl x, s => Λ.host x s | .inr z, s => (·, s) <$> read (fun y => call (Sum.inl y)) z) Λ.last

variable {B : Net G T I R₀}
/-- The view of the encapsulation scheme that the steps of the parties get at the call `x`. The view keeps the checks of
`K`. At a message step, it computes the encapsulation beforehand on the listed public keys and seeds. On any other
input, encapsulation returns an empty ciphertext and a zero key. -/
def met : Up B N → Code Pairwise.Kem
  | .go _ e => (fun c : listed e → Bytes × Block => { K.checks with
      enc := fun y m => if h : ∃ i : listed e, (e.pk i, e.seed i) = (y, m) then c h.choose else ([], 0) }) <$>
      all fun i : listed e => K.enc (e.pk i) (e.seed i)
  | _ => pure K.checks
/-- The size bound on a step. A message step fits when it lists at most 255 nonempty public keys and at most 255 nonempty
ciphertexts. Every other step fits. -/
def Fits : Up B N → Prop | .go _ e => #{i | e.pk i ≠ []} ≤ 255 ∧ #{i | e.ct i ≠ []} ≤ 255 | _ => True
/-- The reply to a step that fails `Fits`. It is `none` for `.go`, `.key`, `.ora` and `.aside` calls, zero for an
`.outside` call, and the unit value for the remaining kind of call. -/
def refused : (x : Up B N) → x.Reply | .go .. | .key .. | .ora _ | .aside .. => none | .outside .. => 0 | .seat _ => ()
variable (nb : ℕ) (f : Public N → Prf G T) (S : Sight B Λ.σ)
/-- The programs of a layer above `closed Λ`, which may call H and SHAKE128 as cells of the game. -/
abbrev Cells (T : Kinds) (R' : Q' → Type) := Above (closed Λ) T R'
/-- A call of the oracle H or SHAKE128 of the game at the point `z`. -/
def cell (z : Hash) : Cells Λ T R' (Ans z) := call (Sum.inr (Sum.inl (Sum.inl z)))
/-- The layer that runs the steps of the parties and the coordinator on the view of the encapsulation scheme that `met`
gives. It refuses steps that fail `Fits`. It answers the adversary's direct calls of H and SHAKE128. The keys come
from `start`, and `ora` answers the queries on keys. The hybrid index `level` is passed to the steps. -/
def upon (level : ℕ) (start : ι → Cells Λ T R' (Drawn N)) (ora : Drawn N → (y : Ora N T) → Cells Λ T R' y.Reply) :
    Layer (I × Public N) (Two (Up.Reply B N) Val) α ι R' Bool where
  σ := Drawn N × Notes N T × B.μ × Λ.σ × Vault N T
  Z := (Hash ⊕ Λ.Z) ⊕ Ora N T
  V := Two (Two Ans Λ.V) Ora.Reply
  ν := laws (laws law Λ.ν) fun _ => unif _
  first := (atop K.checks nb f (closed Λ) S level start ora).first
  host
    | .inl x, s => if Fits x then run (cell Λ) (met K x) >>= fun K' => (atop K' nb f (closed Λ) S level start ora).host x s
        else pure (refused x, s)
    | .inr z, s => (·, s) <$> read (cell Λ) z
  last := (atop K.checks nb f (closed Λ) S level start ora).last
/-- The game with real keys. The keys come from uniform seeds through the game's oracles, and decapsulation uses the real
secret keys. A query on a ciphertext between honest parties gets the PRF `f` on the public keys under the shared key
of that ciphertext. A named query gets `f` under the key zero. -/
def keyed : Game (I × Public N) (Two (Up.Reply B N) Val) α :=
  upon K Λ nb f S 0 (fun _ => hosts K (read (cell Λ))) fun k => fun
    | .dec a y => run (cell Λ) (K.dec (k.sk a) y) | .table s x => pure (f k.pk (k.table s).2 x) | .named _ x => pure (f k.pk 0 x)
/-- Routes each call of the program `p` on H or SHAKE128 to the same oracle of the KEM game. All other calls keep their
target. -/
def forward (p : Cells Λ T Asked β) : Cells Λ T Asked β :=
  p.via fun
    | .inr (.inl (.inl z)) => call (Sum.inl (Sum.inr z)) | .inr (.inl (.inr z)) => call (Sum.inr (Sum.inl (Sum.inr z)))
    | .inr (.inr y) => call (Sum.inr (Sum.inr y)) | .inl y => call (Sum.inl y)
/-- The hybrid for the slot `s`. The challenge public key stands for the owner of `s`, the challenge ciphertext and key
stand at `s`, and the keys of the ciphertexts at earlier slots are uniform. Decapsulation for that owner goes to the
decapsulation oracle of the KEM game, with zero for a refused ciphertext. Every call of H and SHAKE128 goes to the KEM
game. -/
def toKem (s : Slot N) : Layer (I × Public N) (Two (Up.Reply B N) Val) α (Bytes × Bytes × Block) Asked Bool :=
  let L := upon (R' := Asked) K Λ nb f S 1 (fun c₀ : Bytes × Bytes × Block => do
    let w ← sample (unif ((Host N → Wide) × (Slot N → Block) × (Slot N → Block)))
    let k ← run (cell Λ) (made K (Function.update · s.1 c₀.1) w.1 w.2.1)
    pure { k with table := fun s' =>
      if s' = s then c₀.2 else ((k.table s').1, if place s' < place s then w.2.2 s' else (k.table s').2) }) fun k => fun
    | .dec a y => if a = s.1 then (fun r : Option Block => r.getD 0) <$> call (Sum.inl (Sum.inl y))
        else run (cell Λ) (K.dec (k.sk a) y)
    | .table s x => pure (f k.pk (k.table s).2 x) | .named _ x => pure (f k.pk 0 x)
  { L with
    first := fun i => forward Λ (L.first i), host := fun x s => forward Λ (L.host x s), last := fun a s => forward Λ (L.last a s) }
/-- The hybrid in which an oracle below replaces the PRF under the keys of the ciphertexts between honest parties. Such a
query calls that oracle on the slot, the public keys and the input. -/
def toTable := upon (R' := fun y : Slot N × Public N × Input G T => y.2.2.Val) K Λ nb f S 1
  (fun _ : Unit => hosts K (read (cell Λ))) fun k => fun
  | .dec a y => run (cell Λ) (K.dec (k.sk a) y) | .table s x => call (Sum.inl (s, k.pk, x)) | .named _ x => pure (f k.pk 0 x)
/-- The hybrid in which an oracle below replaces the PRF under the pairwise keys of honest pairs. A named query calls that
oracle on the name of the key (the pair, the context and both ciphertexts), the public keys and the input. A query on a ciphertext between honest parties gets its value from
a uniform random function that this layer draws as one of its own cells. -/
def toPair := upon (R' := fun y : Known G T × Public N × Input G T => y.2.2.Val) K Λ nb f S 2
  (fun _ : Unit => hosts K (read (cell Λ))) fun k => fun
  | .dec a y => run (cell Λ) (K.dec (k.sk a) y) | .table s x => call (Sum.inr (Sum.inr (Ora.table s x)))
  | .named n x => call (Sum.inl (n, k.pk, x))
variable (A : I × Public N → Prog (Up B N ⊕ Site) (Two (Up.Reply B N) Val) α)
def links : ℝ := Fintype.card (Slot N) * K.fail + #{p : Slot N × Slot N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} * K.clash +
  ∑ s : Slot N, K.cca ((toKem K Λ nb f S s).run A) + prf (joint N f) ((toTable K Λ nb f S).run A) +
  prf (joint N f) ((toPair K Λ nb f S).run A) + nb / 2 ^ 256
/-- The reduction. It takes the keys that the game below draws and runs the steps of the parties and the coordinator on
them. It computes the encapsulation scheme by calls of that game's oracles. It makes no call in its first step. It
forwards the adversary's calls of H and SHAKE128 and refuses steps that fail `Fits`. It answers decapsulations with
the secret keys. -/
def plain (B : Net G T I R₀) : Layer (I × Public N) (Two (Up.Reply B N) Val) α (I × Drawn N) (Two R₀ Val) α where
  σ := Drawn N × Notes N T × B.μ × Vault N T
  Z := Ora N T
  V := Ora.Reply
  ν _ := unif _
  first i := pure ((i.1, i.2.pk), i.2, .init, B.notes i.1, .empty)
  host
    | .inr z, s => (·, s) <$> call (Sum.inl (Sum.inr z))
    | .inl x, s => let k := s.1; let tab := (k.table · |>.1)
      let code {γ : Type} (p : Code γ) : Prog ((Q₀ ⊕ Site) ⊕ Ora N T) (Two (Two R₀ Val) Ora.Reply) γ :=
        p.via fun z => call (Sum.inl (Sum.inr z))
      let low {γ : Type} (p : Coin.Prog Q₀ R₀ γ) : Prog ((Q₀ ⊕ Site) ⊕ Ora N T) (Two (Two R₀ Val) Ora.Reply) γ :=
        (ofCoins p).via fun y => call (Sum.inl (Sum.inl y))
      if ¬ Fits x then pure (refused x, s) else code (met K x) >>= fun K' =>
      (fun r : (x.Reply × Notes N T) × B.μ × Vault N T => (r.1.1, k, r.1.2, r.2)) <$>
      (ofCoins (layer K' nb false k.pk tab x s.2.1)).serve (fun
        | .aim x, w => (·, w) <$> low (B.aim x w.1)
        | .go x v, w => (fun r => (r.1, r.2, w.2)) <$> low (B.go x v w.1)
        | .ora x, w => (·, w) <$> call (Sum.inl (Sum.inl x))
        | .logged .., w => pure (true, w) | .sealed .., w => pure (0, w) | .refit _ _ _ _ r, w => pure (r, w)
        | .svc y, w => (fun r => (r.1, w.1, r.2)) <$> (ofCoins (vault (f k.pk) 3 tab y w.2)).via fun
          | .dec a y => code (K.dec (k.sk a) y) | y => call (Sum.inr y)) s.2.2
  last a _ := pure a

def Linked : Prop := ∀ (G : Moulin.Engine.Setup) (T : Kinds) (I Q₀ α : Type) (R₀ : Q₀ → Type) (N : Hosts G)
  (Λ : Layer I R₀ α (Public N) Ans Bool) (B : Net G T I R₀) (S : Sight B Λ.σ) (K : Kem) nb f A, K.Plain → K.Blank →
  (∀ τ, (∀ p, (τ (.inr p)).isSome) → ∀ p, let Γ := started (closed (pinned Λ τ)) p
    ∃ g : Ghost S.tabled, Lawful (below Γ) 0 g ∧ ∀ a z, g.lost z → Γ.fin a z = 1) →
  (keyed K Λ nb f S).chance A ≤ links K Λ nb f S A + (given K Λ).chance ((plain K nb f B).run A)
def Passing : Prop := ∀ (G : Moulin.Engine.Setup) (T : Kinds) (I Q₀ α : Type) (R₀ : Q₀ → Type) (N : Hosts G) (K : Kem) nb
  (f : Public N → Prf G T) (B : Net G T I R₀) c w m, K.Costs c → K.Blank → B.Costs w m → let L := plain (α := α) K nb f B
    (∃ ans, L.Reads (marks Up.isOra) (marks B.free) (fun _ => ()) ans id) ∧
    L.Steps (marks Up.isOra) (Sum.elim (marks B.free) fun _ => true) (fun _ => True) (2 * w + 1024 + 510 * c) ∧
    L.Steps (marks Up.isOra) (onBelow (!marks B.free ·)) (fun _ => True) (2 * m) ∧
    Law.Calls (fun _ => true) (hosts (N := N) K call) (c * (N.count + Fintype.card (Slot N)))
end MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
