import Sylvanite.Witness.TokDesk.Box
/-! The game for a member of the family, fixed runs, and a library that the kernel can run. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Impl.Tok.Cl.Wit Engine Gate Tok.Ind Client Function

/-- No hash function is needed. -/
noncomputable abbrev M₀ : Model Empty (fun _ => Unit) := rom Empty fun _ => Unit
abbrev Plain := M₀.Adv Empty Empty.elim
abbrev Nonce := Fin 32 → Byte
/-- The nonces drawn so far. -/
abbrev Tape := ℕ → Option Nonce

/-- A nonce is drawn when it is first needed. -/
noncomputable def nonce (j : ℕ) (t : Tape) : Plain (Bytes × Tape) :=
  (t j).elim ((fun ν => (List.ofFn ν, update t j (some ν))) <$> Comp.coin (PMF.uniformOfFintype Nonce)) fun ν => pure (List.ofFn ν, t)

def written (v ν : Bytes) : Bytes := headerOf ⟨K.value, ν, (v.drop 40).take 32, (v.drop 8).take 32, []⟩ (v.drop 72)

noncomputable def dress : Option Out → Tape → Plain (Option Out × Tape)
  | some (.header v), t => (fun o => (some (.header (written v o.1)), o.2)) <$> nonce (beVal (v.take 8)) t
  | some (.post u f b n x), t => if f < 8 then pure (some (.post u f b n x), t) else
      (fun o => (some (.post u (f % 8) (b ++ o.1) n x), o.2)) <$> nonce (f / 8 - 1) t
  | o, t => pure (o, t)

open _root_.Classical in
/-- The settings that the game and desk.rs admit, without the test `roomy`, which is a switch of `Mach`. -/
noncomputable def valid (c : accept.Config) : Bool := c.failures.val ≤ 8 ∧ fine c ∧ (Visits.heads c).Nodup ∧ c.period.val = day ∧
  (admitted 3#u8 K c).isSome

variable {B : Lib} (μ : Mach B) (v : accept.Config → Bool)

noncomputable def dressed : ∀ q : Query lists, St B × Tape → Plain (q.Ans × St B × Tape)
  | .start h f j, s => let o := box μ v (.start h f j) s.1; (fun x => (x.1, o.2, x.2)) <$> dress o.1 s.2
  | .go h x, s => let o := box μ v (.go h x) s.1; (fun x => (x.1, o.2, x.2)) <$> dress o.1 s.2
  | q, s => let o := box μ v q s.1; pure (o.1, o.2, s.2)

/-- The game with the client `μ`. -/
noncomputable def game (μ : Mach L) {α} (A : Game M₀ lists α) : PMF α :=
  M₀.run (Prod.fst <$> serve (σ := Unit) nofun (Prod.fst <$> wrap (dressed μ valid) A ({}, fun _ => none)) ())

abbrev Kind' := ∀ B, Mach B
def plain : Kind' := fun _ => {}

/-- An adversary of cost at most 1800, the cost of 100 replies, tells the two worlds apart with advantage at least a half. -/
def Loses (μ : Kind') : Prop := ∃ A, (∀ b, Calls (exchanged lists 600 day b A) cost 1800) ∧
  1 / 2 ≤ gap (game (μ L) (exchanged lists 600 day false A) true) (game (μ L) (exchanged lists 600 day true A) true)
def LosesOne (μ : Kind') : Prop := ∃ A, (∀ b, Calls (single lists 600 day b A) cost 1800) ∧
  1 / 2 ≤ gap (game (μ L) (single lists 600 day false A) true) (game (μ L) (single lists 600 day true A) true)

/-! ### Fixed runs -/

/-- Runs a program without coins against the client. -/
def run {α} : Game M₀ lists α → St B → Option (α × St B)
  | .pure a, s => some (a, s)
  | .query (.inr q) k, s => let o := box μ v q s; run (k o.1) o.2
  | _, _ => none

/-! ### Settings, challenges and replies -/

/-- Two cells, for the sites o and p, with two tokens each. -/
def conf (failures : Usize) : accept.Config := { cfg with
  cells := vec [⟨vec [111#u8], vec []⟩, ⟨vec [112#u8], vec []⟩], batch := 2#usize, window := 604800#u64, period := 86400#u64, failures }
def ask (site : Byte) : Tok.Offer := ⟨⟨0x5303, [105], [], [site]⟩, none, none, []⟩
def sites : List Byte := [111, 112, 113]
def part (b : Byte) : Bytes := .replicate num(fpBytes + digestBytes) b
def body (b : Byte) : Bytes := encResponses [(0x5303, some (part b)), (0x5303, some (part b))]

def sums : List (Bytes × ℕ) :=
  [(.replicate num(digestBytes + 1) 3, num(sumOld)), (3 :: .replicate num(digestBytes) 4, num(sumNew)),
   ((ask 111).challenge.enc, 0x78c6112693c95b9c98ecbeaebc1e3520cdbe9d57b62d86c442bf38800557413a), ((ask 112).challenge.enc, 0xf525e3cd8ca514bf1b2406bb3a0cf477a4419433f215954c6a997f411b234d02),
   ((ask 113).challenge.enc, 0x806f311cf98d0896162ddb9f832956e621af72598a6a83381de91c354fc3c6d4)]
theorem sums_eq : ∀ x ∈ sums, be 32 x.2 = sha256 x.1 := by rw [sha256_eq]; decide +kernel

/-- `L`, with the results of the parsers on these texts written out. -/
@[reducible] noncomputable def L' : Lib := { L with
  list := fun t w now => if 8 ≤ t.length ∧ t.drop 8 = listing ∧ w = 604800 then
      (if min (beVal (t.take 8) + w) top < now then .error .directory else .ok ⟨listed, 0⟩) else if 8 ≤ t.length ∧ t.drop 8 = older.json ∧ w = 604800 then
      (if min (beVal (t.take 8) + w) top < now then .error .directory else .ok ⟨older, 0⟩) else L.list t w now
  readOffers := fun f => match sites.find? (fun s => f = (ask s).text) with | some s => [offerOf (ask s)] | none => L.readOffers f
  sha := fun t => (sums.lookup t).elim (sha256 t) (be 32)
  allows := fun a b => a = [] ∨ ∃ s ∈ names a, bare s = bare b
  split := fun b k n => match [0, 1].find? (b = body ·) with
    | some x => if k = K ∧ n = 2 then .ok [some (part x), some (part x)] else L.split b k n
    | none => L.split b k n }
noncomputable def valid' (c : accept.Config) : Bool := c = conf 8#usize ∨ c = conf 1#usize ∨ valid c

def bytes (b : Bytes) : Cl.V := text (b.take 65535) (by simp)
def reply (ev : machine.Event) (j : ℕ := 0) (fault : Option Bool := none) : Reply := ⟨ev, fault, none, j, none⟩
def q (x : Query lists) : Swap lists := .ask x
def tick (t : ℕ) : Swap lists := q (.ask (.inl t))
def join (n : ℕ) (lead : Fin 3001 := 0) (failures := 8#usize) : Swap lists := q (.setup n (conf failures) lead)
def next (h : ℕ) (n : ℕ := 1) : List (Swap lists) := .replicate n (q (.go h (reply nil)))
def cut (h : ℕ) (wrote : Bool) : Swap lists := q (.go h (reply nil 0 (some wrote)))
def file (h date : ℕ) : Swap lists := q (.go h (reply (.Bytes (bytes (be 8 date ++ listing)))))
def pk (h : ℕ) (b : Byte) : Swap lists := q (.go h (reply (.Bytes (bytes (3 :: .replicate num(digestBytes) b)))))
def issue (h : ℕ) (b : Byte := 0) : Swap lists := q (.go h (reply (.Reply 200#u16 (bytes (media 2)) (bytes (body b)))))
def refuse (h : ℕ) : Swap lists := q (.go h (reply (.Reply 403#u16 (vec []) (vec []))))
def opens (n h : ℕ) (op : U8) (x : U8) : List (Swap lists) := [q (.make n h op (vec [])), q (.start h (vec [x] (by simp)).deref 0)]
/-- A visit of the site, up to its challenge. -/
def knock (n h : ℕ) (site : Byte) : List (Swap lists) :=
  [q (.make n h 0#u8 (bytes [site])), q (.start h (bytes (ask site).text).deref 0)]
/-- A visit to its end. -/
def visit (n h : ℕ) (site : Byte) := knock n h site ++ next h 2
/-- A refill up to its request; `key` if the key is fetched. -/
def begins (n h : ℕ) (cell : U8) (date : ℕ) (key : Option Byte) :=
  opens n h 1#u8 cell ++ next h ++ [file h date] ++ next h 5 ++ key.elim [] (fun b => pk h b :: next h) ++ next h 2
/-- A whole refill. -/
def fill (n h : ℕ) (cell : U8) (date : ℕ) (key : Option Byte) := begins n h cell date key ++ issue h :: next h 6

end Sylvanite.Tok.Desk.Weak
