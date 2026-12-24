import LedgerRules.SingleDevice
import LedgerRules.EitherOrderHash
/-! The device under either-order rows on the token key tk (E: rows along a chain, tower; HU: one blinded key u, recursive): release decides; its one pool signature is a permit that never leaves, a row leaves in its place. Tag 207. -/
namespace LedgerRules.ChainCircuits
abbrev DomainTagNumber.rw := 207
namespace SingleDevice
open TransparentLane
/-- the public words of a row -/
structure Stm where (c c' s rw : W4) deriving DecidableEq
/-- below the model: network, chain id; by branch cid, the dial (B, dl) and whether rows are HU's (any au); the build's digest; SHA3-256 of four words; KM(se; 0, id) of a key seed;
    Sign (key seed, cid, words, al, nu), and a one-row signing on a drawn dr and words with rw_0, which gives (xr, row); HU's Sign (dr, key seed, cid, (u, f), al, nu); the prover's refusal is a value of ρ -/
structure Box (ρ : Type) where
  (nw : U) (chid bd : W4)
  cid : U → W4
  dial : U → Bool × U
  sha : List W4 → W4
  ask : W4 → W4 × W4
  sign : W4 → W4 → Stm → W4 → W4 → ρ
  sign1 : W4 → W4 → W4 → Stm → W4 → W4 → W4 × ρ
  hu : U → Bool
  signU : W4 → W4 → W4 → W4 × W4 → W4 → W4 → ρ
/-- beside the request: cid, al, nu, rw (a single: rw_0), the cell; from a round also bd and c_(n-1) -/
structure Xq where
  (cid al nu rw : W4)
  j : Nat
  more : Option (W4 × W4) := none
/-- HU: cid, al', nu -/
structure Uq where (cid al nu : W4)
inductive AskE | k (a : Ask) | row (k : Card W4) (en : W4) (ys : List (Payee W4)) (q : SReq W4) (l : Option Lq) (x : Xq) | bd (k : Card W4) (en : W4)
  | hu (k : Card W4) (en : W4) (ys : List (Payee W4)) (q : SReq W4) (l : Option Lq) (x : Uq)
inductive AnsE (ρ : Type) | k (y : Ans) | row (xr : Option W4) (r : ρ) (lane : List ((Nat × Nat) × Bytes)) | hu (u : W4) (r : ρ) (lane : List ((Nat × Nat) × Bytes))
variable {ρ : Type} (E : Box ρ) (net : Prim) (o : Ops W4) (T' : Table W4) (KL : Nat → W4 → W4 × W4) (c : Cf W4 Bytes) (occ : W4 → Card W4 → SReq W4 → Bool) (seed : Nat)
def blind (c a b : W4) : W4 := ByteBridge.cmp 0 (ByteBridge.lf 64 0) c a b
namespace Box
def c0 (br : U) (x : SPub W4 U) : W4 := blind (blind (tagCv E.nw E.chid DomainTagNumber.bl) x.A (if (E.dial br).1 then x.m else .z)) ((val o).n x.k) x.Ap
def s (br : U) (x : SPub W4 U) : W4 := E.sha (tagBlock E.nw E.chid (E.dial br).2 DomainTagNumber.es ++ [E.c0 o br x, x.m])
def tk (s : W4) : W4 := o.H DomainTagNumber.tk [(E.ask s).1, (E.ask s).2]
/-- tested before the screen: an E row, its cid; the head cell, or for t > r a cell with a member's row; the mode is fixed, a round names this build -/
def fits (b : Branch W4) (k : Card W4) (q : SReq W4) (x : Xq) : Bool := (b.au == .e && x.cid == E.cid b.par.branch && !E.hu b.par.branch) && (if b.r < k.t.toNat then b.r * x.j < k.t.toNat else x.j == q.lo) &&
  match x.more with | none => k.single | some y => !k.single && y.1 == E.bd
/-- the words, from the cell as rebuilt and the key seed -/
def stm (b : Branch W4) (sd : W4) (q : SReq W4) (x : Xq) : Stm := let z := q.hd.spub o b.par x.j; let c := x.more.elim (E.c0 o b.par.branch z) (·.2)
  ⟨c, blind c x.al (E.tk o sd), E.s o b.par.branch z, x.rw⟩
def reply (b : Branch W4) (sd dr : W4) (q : SReq W4) (x : Xq) : Option W4 × ρ := let t := E.stm o b sd q x
  if x.more.isSome then (none, E.sign sd x.cid t x.al x.nu) else let y := E.sign1 dr sd x.cid t x.al x.nu; (some y.1, y.2)
def alU (q : SReq W4) (x : Uq) : W4 := hashT E.nw E.chid 1073 [x.al, q.hd.As.headD .z, o.num 0, o.num 1]
/-- (u, f); f = the recursive design's item of cell 0 -/
def stmU (b : Branch W4) (sd : W4) (q : SReq W4) (x : Uq) : W4 × W4 := (hashT E.nw E.chid DomainTagNumber.bl [E.alU o q x, E.tk o sd], itemS (val o) (q.hd.spub o b.par 0))
def fitsU (b : Branch W4) (x : Uq) : Bool := x.cid == E.cid b.par.branch && E.hu b.par.branch
def replyU (b : Branch W4) (sd dr : W4) (q : SReq W4) (x : Uq) : W4 × ρ := let t := E.stmU o b sd q x; (t.1, E.signU dr sd x.cid t (E.alU o q x) x.nu)
end Box
/-- the label that the row carries -/
def Xq.label (x : Xq) (xr : Option W4) : W4 := xr.elim x.rw fun w => o.H DomainTagNumber.rw [x.rw, w]
/-- dr: the device's own draw, not 0. bd leaves under a screen of kind 10 (the account), for shared cards only. -/
def releaseE (dr : W4) (act : Act) (br : U) : AskE → Option (AnsE ρ)
  | .k a => ((release net o T' KL c occ seed act br a).filter fun | .sigs (_ :: _) _ => (T'.at? br).all (·.au != .e) && !E.hu br | _ => true).map .k
  | .row k en ys q l x => ((T'.at? br).filter (E.fits · k q x && (x.more.isSome || dr != .z))).bind fun b => match release net o T' KL c occ seed act br (.press k en ys q l) with
    | some (.sigs [_] ls) => let y := E.reply o b (k.seed o (acctSeed net seed)) dr q x; some (.row y.1 y.2 ls)
    | _ => none
  | .hu k en ys q l x => ((T'.at? br).filter (E.fitsU · x && dr != .z)).bind fun b => match release net o T' KL c occ seed act br (.press k en ys q l) with
    | some (.sigs [_] ls) => let y := E.replyU o b (k.seed o (acctSeed net seed)) dr q x; some (.hu y.1 y.2 ls)
    | _ => none
  | .bd k en => ((device net o T' KL c occ seed br (.view k en)).filter fun y => (T'.at? br).all (·.au == .e) && !(E.hu br || k.single) && yes { y.1 with kind := 10 } act && y.1.fit).map fun _ => .k (.words [E.bd])
def AskE.base : AskE → Ask | .k a => a | .row u en ys q l _ | .hu u en ys q l _ => .press u en ys q l | .bd u en => .view u en
/-- The give step under E, as give -/
def giveE (dr : W4) (w : Who) (act : Act) (br : U) (a : AskE) : Option (AnsE ρ) := (device net o T' KL c occ seed br a.base).bind fun y => (w.act o y.1 act).bind (releaseE E net o T' KL c occ seed dr · br a)
variable {E net o T' KL c occ seed}
theorem give_E {dr w act br a y} (h : giveE E net o T' KL c occ seed dr w act br a = some y) :
    ∃ act', releaseE E net o T' KL c occ seed dr act' br a = some y ∧ give net o T' KL c occ seed w act br a.base = release net o T' KL c occ seed act' br a.base := by
  obtain ⟨_, u, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, v, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨_, h, by rw [give, u, Option.bind_some, v]; rfl⟩
/-- Every row is the reply to a press that release permits -/
theorem release_E {dr act br a xr r ls} (h : releaseE E net o T' KL c occ seed dr act br a = some (.row xr r ls)) : ∃ k en ys q l x, a = .row k en ys q l x ∧ ∃ b ∈ T'.at? br, (E.fits b k q x = true ∧ (x.more.isSome || dr != .z) = true) ∧
    (∃ p, release net o T' KL c occ seed act br (.press k en ys q l) = some (.sigs [p] ls)) ∧ (xr, r) = E.reply o b (k.seed o (acctSeed net seed)) dr q x := by
  cases a with
  | row k en ys q l x =>
    obtain ⟨b, g, h⟩ := Option.bind_eq_some_iff.1 h; have g := Option.filter_eq_some_iff.1 g
    split at h <;> cases h; exact ⟨_, _, _, _, _, _, rfl, b, g.1, Bool.and_eq_true_iff.1 g.2, ⟨_, ‹_›⟩, rfl⟩
  | hu => obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.1 h; split at h <;> cases h
  | _ => obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; cases h
theorem release_U {dr act br a u r ls} (h : releaseE E net o T' KL c occ seed dr act br a = some (.hu u r ls)) : ∃ k en ys q l x, a = .hu k en ys q l x ∧ ∃ b ∈ T'.at? br, (E.fitsU b x = true ∧ (dr != .z) = true) ∧
    (∃ p, release net o T' KL c occ seed act br (.press k en ys q l) = some (.sigs [p] ls)) ∧ (u, r) = E.replyU o b (k.seed o (acctSeed net seed)) dr q x := by
  cases a with
  | hu k en ys q l x =>
    obtain ⟨b, g, h⟩ := Option.bind_eq_some_iff.1 h; have g := Option.filter_eq_some_iff.1 g
    split at h <;> cases h; exact ⟨_, _, _, _, _, _, rfl, b, g.1, Bool.and_eq_true_iff.1 g.2, ⟨_, ‹_›⟩, rfl⟩
  | row => obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.1 h; split at h <;> cases h
  | _ => obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; cases h
/-- every other reply is release's, with no pool signature under an E or HU row; or bd, seen -/
theorem release_K {dr act br a y} (h : releaseE E net o T' KL c occ seed dr act br a = some (.k y)) :
    (∃ x, a = .k x ∧ release net o T' KL c occ seed act br x = some y ∧ ∀ b ∈ T'.at? br, b.au = .e ∨ E.hu br = true → ∀ ps ls, y = .sigs ps ls → ps = []) ∨ y = .words [E.bd] ∧ ∃ hd, act = .see 10 hd := by
  cases a with
  | k x =>
    obtain ⟨_, g, ⟨⟩⟩ := Option.map_eq_some_iff.1 h; have g := Option.filter_eq_some_iff.1 g
    exact .inl ⟨x, rfl, g.1, fun b m e ps ls u => by subst u; cases ps; rfl; have := g.2; rcases e with e | e <;> simp [show T'.at? br = some b from m, e] at this⟩
  | row | hu => obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.1 h; split at h <;> cases h
  | bd =>
    obtain ⟨_, g, ⟨⟩⟩ := Option.map_eq_some_iff.1 h; have g := (Option.filter_eq_some_iff.1 g).2
    refine .inr ⟨rfl, ?_⟩; cases act <;> simp [yes] at g; exact ⟨_, by rw [g.1.2.1.2]⟩
end SingleDevice
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.SingleDevice.release_E
#print axioms LedgerRules.ChainCircuits.SingleDevice.release_U
#print axioms LedgerRules.ChainCircuits.SingleDevice.release_K
