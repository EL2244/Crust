import MoulinMajority.Sealed.Adaptive.Keys.Proof.Eval
import MoulinMajority.Sealed.Adaptive.Keys.Proof.TablesTie
/-! # The service as code over a few reads, the games between the KEM and the private tables, and the steps between them

All games run one code on one chest. They differ in how they answer its reads, and in what they do before a call. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Adaptive.OnBytes (PairPoint)
open MoulinMajority.Linking.Name (rest)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β Z A : Type} {V : Z → Type}

/-! ## The code -/
/-- A call of H, a private cell, the PRF under a key in the open, the oracle under a key, the key behind a name that is not hidden, and a value under a hidden name. -/
inductive Atom (G : Setup)
  | ora (z : Ora) | cell (c : Cell G) | extra (c : Extra G) | half (k y : Bytes) | keyed (y : Dig) (u : Keyed G) | value (z : Named G) | use (z : Named G) (u : Keyed G)
abbrev Atom.Ans : Atom G → Type
  | ora z => z.Ans | cell c => c.Ans | extra c => c.Ans | half .. => Stream | keyed _ u => u.Ans | value _ => Dig | use _ u => u.Ans
abbrev Atoms (G : Setup) := Prog (Atom G) Atom.Ans
def atom (a : Atom G) : Atoms G a.Ans := .ask a .ret
def cell (c : Cell G) : Atoms G c.Ans := atom (.cell c)
def extra (c : Extra G) : Atoms G c.Ans := atom (.extra c)
section
variable {m : Type → Type 1} (rd : (c : Cell G) → m c.Ans) (rx : (c : Extra G) → m c.Ans)
/-- The private value under the name o. -/
def owned (o : Option (Handle G)) : (u : Keyed G) → m u.Ans
  | .run rid p => rx (.run o rid p) | .echo a b v e => rx (.echo o a b v e) | .mark l a b v => rx (.mark o l a b v)
/-- The cells that the vault reads, where values under spare keys lie among the further cells. -/
def spared : (c : Cell G) → m c.Ans
  | .key rid p => rx (.run none rid p) | .echo a b v e => rx (.echo none a b v e) | .mark l a b v => rx (.mark none l a b v) | c => rd c
end
def pub (k : Vault G) : (x : Point G) → Atoms G x.Ans := k.ask (spared cell extra) fun | .keyed y u => atom (.keyed y u) | x => cell (.base x)
def more (k : Vault G) : (x : More G) → Atoms G x.Ans
  | .half k y => atom (.half k y)
  | .coins y t i j => (k.draws.find? (·.secret = y)).elim (extra (.base (.coins y t i j))) fun z =>
      if i = z.i then extra (.coins z.i z.s t j) else extra (.beside z.i z.s (.coins y t i j))
  | x => extra (.base x)
variable (W : Gear G)
def key (s : Chest G) (i j : Party G) (o : Option (Handle G)) (u : Keyed G) : Atoms G u.Ans := (s.found W i j o).elim (owned extra o u) fun z =>
  if z.hidden then atom (.use z u) else atom (.value z) >>= fun y => pub s.vault (.keyed y u)
/-- The chest after the fall of j, with the vault k. -/
def dropped (s : Chest G) (j : Party G) (k : Vault G) : Chest G := { s with
  vault := k
  ring := { s.ring with
    down := s.ring.down ++ [j]
    shown := s.ring.shown ++ (List.range s.ring.made.length).filter fun n => n ∉ s.ring.shown ∧ ∃ c ∈ s.ring.made[n]?, c.sender = j ∨ c.host = j } }
def wishing (i : Party G) (s : Chest G) : (x : Wish G) → Atoms G (x.Ans × Chest G)
  | .old κ x => (·, { s with vault := s.vault.noted i x }) <$> answering i (fun z => atom (.ora z)) (pub s.vault) cell (fun j => key W s i j (κ j)) x
  | .cts c => (·, s) <$> extra (.base (.cts c))
  | .send u t j => s.send W extra i u t j
  | .flow j h rid out => do
    let y ← key W s i j h (.run rid (pairOf i j))
    (·, s.enter W i j h) <$> pub s.vault (.streams y (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2)
  | .wide u th => do (wideOf ·, s) <$> extra (.base (.wide ((← cell (.seeds i u th)) 0)))
def code : (x : Svc G) → Chest G → Atoms G (x.Ans × Chest G)
  | .ora z, s | .side z, s => (·, s) <$> atom (.ora z)
  | .ask x, s => (·, s) <$> pub s.vault x
  | .more x, s => (·, s) <$> more s.vault x
  | .pk j, s => pure (publicKeys W s.ring.seeds j, s)
  | .fall i, s => if i ∈ s.vault.fallen then pure (s.store W i, s) else (fun k => (s.store W i, dropped s i k)) <$> s.vault.fell cell i
  | .wish i x, s => if Refused s.vault i x then pure (x.junk, s) else wishing W i s x
/-- The chest with the name that the call x enters. -/
def ahead (s : Chest G) : Svc G → Chest G
  | .wish i (.flow j h ..) => if i ∈ s.vault.fallen then s else s.enter W i j h
  | _ => s
/-- What a game does before a call, and how it answers reads. -/
structure Way (G : Setup) {Z : Type} (V : Z → Type) (A : Type) where
  pre : Svc G → Chest G → A → Prog Z V A
  run : Chest G → A → (a : Atom G) → Prog Z V a.Ans
def Way.host (c : Way G V A) (x : Svc G) (s : Chest G × A) : Prog Z V (x.Ans × Chest G × A) :=
  c.pre x s.1 s.2 >>= fun a => (fun y => (y.1, y.2, a)) <$> (code W x s.1).via (c.run s.1 a)
def Sound (g : OnBytes.Ring G) : Prop := (g.made.map (·.ct)).Nodup ∧ ∀ c ∈ g.made, (c.host, c.ct) ∉ g.tried
def verdict (b : Bool) (s : Chest G × A) : Bool := b && decide (Sound s.1.ring)
/-- The mean over the keys and seeds of the start. -/
def starts (F : Chest G → ℝ≥0∞) : ℝ≥0∞ :=
  avg (unif (Keys G)) fun k => avg (unif (Party G → Dig)) fun x => F { vault := { keys := k }, ring := { seeds := x } }
def Way.worth (ν : (z : Z) → PMF (V z)) (c : Way G V A) (a : A) (B : Caller (Svc.Ans (G := G))) : ℝ≥0∞ :=
  starts fun s => rest ν (c.host W) verdict (B ()) (s, a) fun _ => none

/-! ## The games on the private oracles -/
/-- The pair and the name. -/
def sign (z : Named G) : (Party G × Party G) × Handle G := (pairOf z.i z.j, z.h)
/-- The hidden names whose keys the fall of j shows. -/
def showing (s : Chest G) (j : Party G) : List (Named G) := s.named.filter fun z => z.hidden ∧ (s.mate j (pairOf z.i z.j)).isSome
abbrev Shown (G : Setup) := List (((Party G × Party G) × Handle G) × Dig)
/-- Keys are used in the open, or (late) the values under hidden names are private. -/
def plain (late : Bool) : Way G (Below G) (Shown G) where
  pre
    | .fall j, s, a => if late ∧ j ∉ s.vault.fallen then (a ++ ·) <$> (showing s j).mapM fun z => (sign z, ·) <$> Chest.value peek z else pure a
    | _, _, a => pure a
  run s a
    | .ora z => .ask (.inr z) .ret | .cell c => look c | .extra c => peek c
    | .half k y => Chest.read peek (s.ring.point true k y)
    | .keyed y u => (a.find? fun z => z.1.1 = u.pair ∧ z.2 = y).elim (look (.base (.keyed y u))) fun z => owned peek (some z.1.2) u
    | .value z => Chest.value peek z
    | .use z u => if late then owned peek (some z.h) u else
        Chest.value peek z >>= fun y => s.vault.ask (spared look peek) (fun x => look (.base x)) (.keyed y u)

/-! ## The layer into the box of hidden names -/
/-- A pair of parties and a number. -/
abbrev Slot (G : Setup) (m : ℕ) := {p : Party G × Party G // p.1 < p.2} × Fin m
variable {m : ℕ}
def may (c : Slot G m) (u : Keyed G) : Prop := c.1.1 = u.pair
/-- The first record of each hidden name with its handle, and the streams that falls have set. -/
structure Aux (G : Setup) (m : ℕ) where (nums : List (Named G × Slot G m) := []) (fixed : List (PairPoint × Stream) := [])
def slot (l : List (Named G × Slot G m)) (x : (Party G × Party G) × Handle G) : Option (Named G × Slot G m) := l.find? (sign ·.1 = x)
def number (l : List (Named G × Slot G m)) (z : Named G) : List (Named G × Slot G m) :=
  if e : z.hidden ∧ slot l (sign z) = none ∧ ∃ c : Slot G m, c.1.1 = pairOf z.i z.j ∧ c ∉ l.map (·.2) then l ++ [(z, e.2.2.choose)] else l
/-- The names in use after the call x. -/
def numbered (s : Chest G) (l : List (Named G × Slot G m)) : Svc G → List (Named G × Slot G m)
  | .wish i (.flow j h ..) => if i ∈ s.vault.fallen then l else (s.found W i j h).elim l (number l)
  | _ => l
/-- The stream u with its first 64 bytes set, so that they add to y with those of v. -/
def plant (u : Stream) (y : Dig) (v : Stream) : Stream := fun p => if h : p.1 < 64 then y ⟨p.1, h⟩ ^^^ v p else u p
section
variable (side : (z : (Cell G ⊕ Extra G) ⊕ Ora) → Prog Z V (Below G z)) (ask : Dig → (u : Keyed G) → Prog Z V u.Ans)
  (eval : (c : Slot G m) → (u : Keyed G) → may c u → Prog Z V u.Ans)
def raw (x : PairPoint) : Prog Z V Stream := Chest.read (fun c => side (.inl (.inr c))) x
def seen (a : Aux G m) (x : PairPoint) : Prog Z V Stream := (a.fixed.lookup x).elim (raw side x) pure
def boxRun (s : Chest G) (a : Aux G m) : (x : Atom G) → Prog Z V x.Ans
  | .ora z => side (.inr z) | .cell c => side (.inl (.inl c)) | .extra c => side (.inl (.inr c))
  | .half k y => seen side a (s.ring.point true k y)
  | .keyed y u => ask y u
  | .value z => do pure (joined (← seen side a z.mine) (← seen side a z.theirs))
  | .use z u => (slot a.nums (sign z)).elim (pure u.law.support_nonempty.some) fun e =>
      if h : may e.2 u then eval e.2 u h else pure u.law.support_nonempty.some
end
abbrev Call' (G : Setup) (m : ℕ) := Hop.Keyed.Call Dig (may (G := G) (m := m))
abbrev Up (G : Setup) (m : ℕ) : Call' G m ⊕ (Cell G ⊕ Extra G) ⊕ Ora → Type := Two (Hop.Keyed.Call.Reply Keyed.Ans may) (Below G)
def boxWay (G : Setup) (W : Gear G) (m : ℕ) : Way G (Up G m) (Aux G m) where
  pre
    | .fall j, s, a => if j ∈ s.vault.fallen then pure a else (showing s j).foldlM (fun a z => (slot a.nums (sign z)).elim (pure a) fun e =>
        .ask (.inl (.show e.2)) fun y => do
          let v ← raw (fun z => .ask (.inr z) .ret) e.1.theirs; let u ← raw (fun z => .ask (.inr z) .ret) e.1.mine
          pure { a with fixed := a.fixed ++ [(e.1.mine, plant u y v)] }) a
    | x, s, a => pure { a with nums := numbered W s a.nums x }
  run := boxRun (fun z => .ask (.inr z) .ret) (fun y u => .ask (.inl (.ask y u)) .ret) fun c u h => .ask (.inl (.eval c u h)) .ret
def toBox (m : ℕ) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Hop.Keyed.Call.Reply (N := Dig) Keyed.Ans (may (G := G) (m := m))) Bool where
  σ := Chest G × Aux G m
  Z := (Cell G ⊕ Extra G) ⊕ Ora
  V := Below G
  ν := belowLaw G
  first _ := .draw (unif (Keys G)) fun k => .draw (unif (Party G → Dig)) fun x => .ret ((), { vault := { keys := k }, ring := { seeds := x } }, {})
  host := (boxWay G W m).host W
  last b s := pure (verdict b s)

/-! ## What the caller has done so far, and what follows for the chest -/
/-- The ciphertexts given, the names used, the draws, and the calls that are left: ciphertexts and flows for each pair, and calls that cost. -/
structure Ghost (G : Setup) where
  (given : List (Party G × Party G × Ct)) (used : List (Party G × Party G × Handle G)) (drew : List (Party G × Source))
  (sends : Party G → Party G → ℕ) (pairs : Party G × Party G → ℕ) (cost : ℕ)
def sendTo (i j : Party G) : Svc G → Bool := fun | .wish a (.send _ _ b) => a = i ∧ b = j | _ => false
def flowIn (p : Party G × Party G) : Svc G → Bool := fun | .wish i (.flow j ..) => pairOf i j = p | _ => false
variable (o : Svc G → Bool) (c : Ghost G)
def Good (p : Served G Bool) (c : Ghost G) : Prop := Owned p c.given c.used ∧ Drew p c.drew ∧ (∀ i j, Law.Calls (sendTo i j) p (c.sends i j)) ∧
  (∀ q, Law.Calls (flowIn q) p (c.pairs q)) ∧ Law.Calls o p c.cost
def Ghost.Rule : Svc G → Prop
  | .wish i (.send u _ j) => j ≠ i ∧ (i, u) ∈ c.drew
  | .wish i (.old κ x) => ∀ j ∈ peers i x, ∀ h ∈ κ j, (i, j, h) ∈ c.used
  | .wish i (.flow j h ..) => ∀ h' ∈ h, j ≠ i ∧ (i, j, h'.from i j) ∈ c.given
  | _ => True
def Ghost.Ok (c : Ghost G) (x : Svc G) : Prop :=
  c.Rule x ∧ (∀ i j, (sendTo i j x).toNat ≤ c.sends i j) ∧ (∀ q, (flowIn q x).toNat ≤ c.pairs q) ∧ (o x).toNat ≤ c.cost
def givenBy : (x : Svc G) → x.Ans → List (Party G × Party G × Ct) | .wish i (.send _ _ j), r => [(i, j, r)] | _, _ => []
def usedBy : Svc G → List (Party G × Party G × Handle G) | .wish i (.flow j h ..) => h.toList.map (i, j, ·) | _ => []
def drewBy : Svc G → List (Party G × Source) | .wish i (.old _ (.nonce s)) => [(i, s)] | _ => []
def Ghost.next (c : Ghost G) (x : Svc G) (r : x.Ans) : Ghost G :=
  ⟨givenBy x r ++ c.given, usedBy x ++ c.used, drewBy x ++ c.drew, fun i j => c.sends i j - (sendTo i j x).toNat, fun q => c.pairs q - (flowIn q x).toNat,
    c.cost - (o x).toNat⟩
theorem good_draw (β : Type) (q : PMF β) (k c) (h : Good o (.draw q k) c) (b) (u : b ∈ q.support) : Good o (k b) c :=
  ⟨h.1 b u, h.2.1 b u, fun i j => h.2.2.1 i j b u, fun p => h.2.2.2.1 p b u, h.2.2.2.2 b u⟩
theorem good_ask (x k c) (h : Good o (.ask x k) c) : Ghost.Ok o c x ∧ ∀ r, Good o (k r) (Ghost.next o c x r) := by
  obtain ⟨a, b, d, e, f⟩ := h
  have : c.Rule x ∧ ∀ r, Owned (k r) (givenBy x r ++ c.given) (usedBy x ++ c.used) ∧ Drew (k r) (drewBy x ++ c.drew) := by
    rcases x with _ | _ | _ | _ | _ | _ | ⟨i, ⟨κ, x⟩ | _ | _ | _ | _⟩
    rotate_left 6
    · cases x <;> exact ⟨a.1, fun r => ⟨a.2 r, b r⟩⟩
    · exact ⟨trivial, fun r => ⟨a r, b r⟩⟩
    · exact ⟨⟨a.1, b.1⟩, fun r => ⟨a.2 r, b.2 r⟩⟩
    · exact ⟨a.1, fun r => ⟨a.2 r, b r⟩⟩
    all_goals exact ⟨trivial, fun r => ⟨a r, b r⟩⟩
  exact ⟨⟨this.1, fun i j => (d i j).1, fun q => (e q).1, f.1⟩, fun r => ⟨(this.2 r).1, (this.2 r).2, fun i j => (d i j).2 r, fun q => (e q).2 r, f.2 r⟩⟩
/-- The points of a name hold its input. A hidden name reads the table of the ciphertext of its party, and a name that is not hidden has a fallen end. -/
structure Fine (s : Chest G) (z : Named G) : Prop where
  (ne : z.i ≠ z.j) (mine : z.mine.2 = W.input z.i z.j z.h) (theirs : z.theirs.2 = W.input z.j z.i z.h)
  sent : z.hidden → ∃ n c, z.mine.1 = .inr n ∧ s.ring.made[n]? = some c ∧ c.sender = z.i ∧ c.host = z.j ∧ c.ct = List.ofFn (z.h.from z.i z.j)
  taken : z.hidden → (z.i, List.ofFn (z.h.from z.j z.i)) ∈ s.ring.tried ∨
    ∃ n c, s.ring.made[n]? = some c ∧ c.ct = List.ofFn (z.h.from z.j z.i) ∧ (c.sender = z.j → z.theirs.1 = .inr n)
  down : ¬ z.hidden → z.i ∈ s.vault.fallen ∨ z.j ∈ s.vault.fallen
structure Inv (s : Chest G) : Prop where
  down : s.ring.down = s.vault.fallen
  given : ∀ x ∈ c.given, x.1 ∉ s.vault.fallen → (s.kept.lookup x).isSome
  posted : ∀ z ∈ s.sends, (s.kept.lookup (z.1.1, z.1.2.2.2, z.2)).isSome
  number : ∀ x n, (x, .inl n) ∈ s.kept → ∃ y, s.ring.made[n]? = some y ∧ y.sender = x.1 ∧ y.host = x.2.1 ∧ y.ct = List.ofFn x.2.2
  secret : ∀ x k, (x, .inr k) ∈ s.kept → x.2.1 ∈ s.vault.fallen
  used : ∀ x ∈ c.used, x.1 ∉ s.vault.fallen → ∃ z ∈ s.named, (z.i, z.j, z.h) = x
  drew : ∀ x ∈ c.drew, x.1 ∉ s.vault.fallen → x ∈ s.vault.sources
  draws : ∀ z ∈ s.vault.draws, z.i ∈ s.vault.fallen
  shown : ∀ n, n ∈ s.ring.shown ↔ ∃ y, s.ring.made[n]? = some y ∧ (y.sender ∈ s.vault.fallen ∨ y.host ∈ s.vault.fallen)
  fine : ∀ z ∈ s.named, Fine W s z
  once : ∀ z ∈ s.named, ∀ z' ∈ s.named, (z.i, z.j, z.h) = (z'.i, z'.j, z'.h) → z = z'
/-- The tags that the call x may read. -/
def Echo (F : List (Party G)) (x : Svc G) (h : Option (Handle G)) (a b : Party G) (v : Dig) (e : Vals) : Prop :=
  a ∈ F ∨ b ∈ F ∨ (∃ κ : Ring G, x = .wish a (.old κ (.tag b v e)) ∧ κ b = h) ∨ ∃ (κ : Ring G) (y : _), x = .wish b (.old κ (.check a v e y)) ∧ κ a = h
/-- The reads of the code for the call x, where s is the chest with the name that x enters. -/
def Fit (s : Chest G) (x : Svc G) : Atom G → Prop
  | .cell (.base (.keyed ..)) => False
  | .extra (.base (.half ..)) | .extra (.table ..) => False
  | .extra (.run h ..) | .extra (.mark h ..) => h = none
  | .extra (.echo h a b v e) => h = none ∧ Echo s.vault.fallen x h a b v e
  | .extra (.coins i u t j) => i ∈ s.vault.fallen ∨ x = .wish i (.send u t j)
  | .value z => z ∈ s.named ∧ ¬ z.hidden
  | .use z u => z ∈ s.named ∧ z.hidden ∧ u.pair = pairOf z.i z.j ∧ ∀ a b v e, u = .echo a b v e → Echo s.vault.fallen x (some z.h) a b v e
  | _ => True
/-- What a call keeps, and what it lets grow. -/
structure Grows (s s' : Chest G) : Prop where
  (keys : s'.vault.keys = s.vault.keys) (seeds : s'.ring.seeds = s.ring.seeds) (fallen : s.vault.fallen ⊆ s'.vault.fallen) (shown : s.ring.shown ⊆ s'.ring.shown)
  (made : s.ring.made <+: s'.ring.made) (tried : s.ring.tried ⊆ s'.ring.tried) (named : s.named ⊆ s'.named)
/-- The chest s' after the call x on s. -/
structure After (s : Chest G) (x : Svc G) (s' : Chest G) : Prop extends Grows (ahead W s x) s' where
  same : s'.named = (ahead W s x).named
  stand : (∀ j, x ≠ .fall j) → s'.vault.fallen = s.vault.fallen
  fell : ∀ j, x = .fall j → ∀ i, i ∈ s'.vault.fallen ↔ i ∈ s.vault.fallen ∨ i = j
/-- The code keeps the rules of the chest and reads what fits. -/
def Keeps : Prop := ∀ (G : Setup) (W : Gear G) o c s x, Ghost.Ok o c x → Inv W c s → Grows s (ahead W s x) ∧ (ahead W s x).vault = s.vault ∧
  Only (Fit (ahead W s x) x) (code W x s) ∧ Leaves (fun r => Inv W (Ghost.next o c x r.1) r.2 ∧ After W s x r.2) (code W x s) ∧
  (∀ z ∈ (ahead W s x).named, Fine W (ahead W s x) z)
/-- No call makes a chest sound again. -/
def Stays : Prop := ∀ (G : Setup) (W : Gear G) s x, Grows s (ahead W s x) ∧ Leaves (fun r => Grows (ahead W s x) r.2) (code W x s)

/-! ## The steps -/
def flows : Svc G → Bool := (· matches .wish _ (.flow ..))
def checks : Svc G → Bool := (· matches .wish _ (.old _ (.check ..)))
/-- The record at the start. -/
def start (P : Finset (Party G × Party G)) (r m n : ℕ) : Ghost G := ⟨[], [], [], fun i j => if (i, j) ∈ P then r else 0, fun _ => m, n⟩
/-- The service over the KEM is the game with open keys. -/
def Opened : Prop := ∀ (G : Setup) (W : Gear G) P r m (B : Caller (Svc.Ans (G := G))), (∀ y m, (W.K.enc y m).1.length = 1568) →
  Good (fun _ => false) (B ()) (start P r m 0) →
  ENNReal.ofReal ((OnBytes.ring (kit W P r) true).chance ((ringing W).run B)) ≤ (plain false).worth W (belowLaw G) [] B
/-- Open keys are names in the box, but for a name that is the spare key of its pair, and private values are those of the box. -/
def Planted : Prop := ∀ (G : Setup) (W : Gear G) P r m n (B : Caller (Svc.Ans (G := G))), Good flows (B ()) (start P r m n) →
  (plain false).worth W (belowLaw G) [] B ≤ ENNReal.ofReal ((Many.boxed may Keyed.law false).chance ((toBox W m).run B)) + n * .ofReal (1 / 2 ^ 512) ∧
  ENNReal.ofReal ((Many.boxed may Keyed.law true).chance ((toBox W m).run B)) ≤ (plain true).worth W (belowLaw G) [] B
/-- A tag between standing parties passes only if it was made. -/
def Guessed : Prop := ∀ (G : Setup) (W : Gear G) P r m n (B : Caller (Svc.Ans (G := G))), Good checks (B ()) (start P r m n) →
  (plain true).worth W (belowLaw G) [] B ≤ ENNReal.ofReal ((tables W).chance B) + n * .ofReal (1 / 2 ^ 256)
end MoulinMajority.Adaptive.Sealed.Keys.Veiled
