import KeyMoves.Bytes.Witness.Fast
import KeyMoves.Witness.Moves

/-! # An honest network on bytes: key runs, set-ups, the first key and loads

The network sees the answers to its moves and nothing else. It hands on what places show, and it calls the hash for the digest of each signed or tagged word.
It plays its own lines by the honest steps, on keys and strings of its own and with its own calls of the oracles. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
open KeyMoves.Witness (coeffs vec check)
variable {T : Sorts}

/-- The places from `n` on belong to the network. `F` and `P` list them after the honest ones, and `own` answers the calls for their coins, secret keys and signatures. -/
structure Rogue (T : Sorts) where (F : Frame T) (n : ℕ) (P : Public) (C : Picks (On T)) (own : (c : Call F) → c.Ans)
variable (ρ : Rogue T)
/-- A network that keeps the state of its own places and stops at a refusal. -/
abbrev Net (T : Sorts) := StateT (State (On T)) (OptionT (Prog (@Move T) fun _ => @Answer T))
def move (m : @Move T) : Net T (List (Val (On T)) × List ℕ) := fun st => (·, st) <$> OptionT.mk (call m)
def Rogue.answer : (c : Call ρ.F) → Prog (@Move T) (fun _ => @Answer T) c.Ans
  | .val (some (.own k), d) => (·.elim 0 (·.1.headD 0)) <$> call (R := fun _ => @Answer T) (.val k d)
  | .val (_, d) => (·.elim 0 (·.1.headD 0)) <$> call (R := fun _ => @Answer T) (.weights d)
  | .str (.own u p n) => pure (ρ.own (.str (.own u p n)))
  | .str o => (fun r => Fin.ofNat _ (r.elim 0 (·.2.headD 0))) <$> call (R := fun _ => @Answer T) (.str o)
  | c => pure (ρ.own c)
def placeOf : Act (On T) → Place
  | .enter p .. | .keepFirst p _ | .takeGenesis p | .invite p .. | .hear p .. | .takeTask p .. | .send p _ | .roots p .. | .accept p .. | .admit p ..
  | .deal p _ | .bind p .. | .openCoin p .. | .combine p .. | .commit p .. | .openShare p _ | .echoShare p .. | .passOffset p .. | .confirm p _ => p
  | _ => 0
/-- An act that must pass, with what it shows, and one that must be refused. -/
def pass (x : Act (On T)) (ev : Proofs := fun _ => 0) : Net T (List (Val (On T)) × List ℕ) :=
  if placeOf x < ρ.n then move (.act x ev) else fun st => (fun r => ((r.1, r.2.1), r.2.2)) <$> OptionT.mk ((step ρ.P ρ.C 0 x ev st).run.via ρ.answer)
def refuse (x : Act (On T)) : Net T Unit := fun st =>
  OptionT.mk ((fun r => r.elim (some ((), st)) fun _ => none) <$> call (R := fun _ => @Answer T) (.act x fun _ => 0))
def each {X : Type} (l : List X) (x : X → Act (On T)) : Net T Unit := l.forM fun a => do let _ ← pass ρ (x a)
/-- The first string that a move shows. -/
def shown (x : Net T (List (Val (On T)) × List ℕ)) : Net T ℕ := (·.2.headD 0) <$> x
def digest (w : Word (On T)) : Net T ℕ := shown (move (.str (.hash w)))
/-- Signatures and tags, each under the digest of its word. -/
def proofs (l : List (Word (On T) × ℕ)) : Net T Proofs := (fun ds d => (ds.lookup d).getD 0) <$> l.mapM fun y => (·, y.2) <$> digest y.1

/-- A party of a run: its role, its place and the number of the run there. -/
structure Party where (role : Role) (p n : ℕ)
/-- What the network has seen of a key run. -/
structure Keyed (T : Sorts) where (heard rid : ℕ) (ct : Role → Role → Ct (On T))
/-- Rounds 0 and 1 and the task, with no dispute. -/
def keyRun (v : Invite (On T)) (t : Task (On T)) (who : List Party) : Net T (Keyed T) := do
  let sent ← who.mapM fun y => do
    let o := (← pass ρ (.invite y.p v y.role.new)).2
    pure (y.role, o.headD 0, (v.peers y.role).zipIdx.map fun l => (l.1, (o.drop (4 * l.2 + 1)).take 4))
  let list : List (Role × Nonce) := sent.map fun y => (y.1, 0, y.2.1)
  let seen (s d : Role) (i : ℕ) := (((sent.lookup s).bind (·.2.lookup d)).getD []).getD i 0
  let leaf (d s : Role) : Leaf (On T) := ⟨s, d, (v.side d.new).owner d.index, ⟨0, .own (seen s d 0)⟩, .own (seen s d 1), .own (seen s d 2)⟩
  who.forM fun y => do
    let ev ← proofs ((list.filter (·.1 ∈ v.peers y.role)).map fun s => (.leaf v s.2 (leaf y.role s.1), seen s.1 y.role 3))
    guard ((← pass ρ (.hear y.p y.n list (leaf y.role)) ev).2 = [])
  each ρ who fun y => .takeTask y.p y.n t
  let heard ← digest (.heard v list)
  pure ⟨heard, ← digest (.rid t heard), fun s d => (leaf d s).ct⟩
/-- A tag that a party has sent: sender, receiver, entry and tag. -/
abbrev Tagged (T : Sorts) := Role × Role × Entry (On T) × ℕ
def tagsTo (κ : Keyed T) (s th : ℕ) (l : List (Tagged T)) (me : Role) : Net T Proofs :=
  proofs ((l.filter (·.2.1 = me)).map fun y => (.tag s y.1 me th (κ.ct y.1 me) y.2.2.1, y.2.2.2))
/-- The signatures of the lines in a list on one claim. -/
def claims (K : Com (On T)) (tag : Tag) (body : ℕ) (l : List (ℕ × ℕ)) : Net T Proofs := proofs (l.map fun y => (.claim K y.1 tag body, y.2))

/-- What names a set-up. -/
structure Record where (heard : ℕ) (list : List ((ℕ × ℕ) × ℕ)) (su : ℕ)
/-- A set-up among the lines `L`: Send, Roots, Accept and Admit. -/
def setUp (K : Com (On T)) (kind : Kind) (L : Finset ℕ) (who : List Party) : Net T Record := do
  let y := ρ.F.design.forest K kind L
  let κ ← keyRun ρ (.setup K kind L) (.setup K kind L) who
  let sent ← who.mapM fun g => do
    let o := (← pass ρ (.send g.p g.n)).2
    let takers := (rising L).filter fun x => y.part L g.role.index x ≠ []; let size (x : ℕ) := (y.part L g.role.index x).length
    let tags := o.drop (takers.map size).sum
    pure (takers.zipIdx.map fun x => ((g.role, old x.1, .part ⟨.own 0, ((o.drop ((takers.take x.2).map size).sum).take (size x.1)).map .own⟩,
      tags.getD x.2 0) : Tagged T))
  let entries ← who.mapM fun x => do
    let part (g : ℕ) : Wrap (On T) := match sent.flatten.find? fun z => z.1 = old g ∧ z.2.1 = x.role with
      | some (_, _, .part w, _) => w
      | _ => ⟨.own 0, []⟩
    let o := (← pass ρ (.roots x.p x.n part) (← tagsTo κ 2 κ.rid sent.flatten x.role)).2
    pure (((rising (L.erase x.role.index)).zip o).map fun z => ((x.role.index, z.1), z.2))
  let list := (KeyMoves.pairs L).map fun z => (z, (entries.flatten.lookup z).getD 0)
  let sigs ← who.mapM fun x => (x.role.index, ·) <$> shown (pass ρ (.accept x.p x.n list))
  let su ← digest (.su κ.rid list); let ev ← claims K .accept su sigs
  who.forM fun x => do let _ ← pass ρ (.admit x.p kind L κ.heard list) ev
  pure ⟨κ.heard, list, su⟩
/-- The birth of key number `g` on a whole set-up of all lines, and genesis at the places `ps` of these lines. The network gets the points of its lines `own`. -/
def firstKey (K : Com (On T)) (z : Record) (g : ℕ) (key : T.V) (zero : List T.V) (ps own : List ℕ) : Net T (Genesis (On T)) := do
  let b : Birth (On T) := ⟨K, .whole, K.all, z.heard, z.list, false, zero⟩
  let _ ← pass ρ (.bear g b key); modify fun st => { st with births := update st.births g (some b) }
  each ρ ps (.keepFirst · g)
  own.forM fun j => do guard (vec (← pass ρ (.badPoint (ps.headD 0) g j)).1 = b.point ρ.F.design ρ.C 0 j)
  let G : Genesis (On T) := ⟨g, K.setting.profile, K, ← digest (.first g z.su)⟩
  let _ ← pass ρ (.publish K.setting G); modify fun st => { st with gens := update st.gens K.setting (some G) }
  each ρ ps .takeGenesis
  pure G

/-- The bare load among the members `who`, given as line and place, with the name of the working key. -/
def bareLoad (K : Com (On T)) (G : Genesis (On T)) (R su : ℕ) (who : List (ℕ × Place)) : Net T ℕ := do
  let os ← who.mapM fun j => (fun o => (j.1, vec o.1)) <$> pass ρ (.bare j.2 R su)
  let c := coeffs (ρ.F.rings K.setting.profile) (os.take (K.f + 1))
  let sigs ← who.mapM fun j => (j.1, ·) <$> shown (pass ρ (.vouch j.2 R su c))
  let rest ← digest (.rest c.tail); let kid ← digest (.bare (← digest (.genesis G)) K R su (c.headD 0) rest); let ev ← claims K .loaded kid sigs
  who.forM fun j => do let _ ← pass ρ (.holdBare j.2 R su (c.headD 0) rest (who.map (·.1)).toFinset) ev
  pure kid
/-- The padded load, where all of `who` prepare. -/
def paddedLoad (K : Com (On T)) (G : Genesis (On T)) (R su : ℕ) (who : List (ℕ × Place)) : Net T ℕ := do
  let Z := who.map (·.1)
  let salts ← who.mapM fun j => shown (pass ρ (.drawSalt j.2 R su))
  let o : Order (On T) := ⟨← digest (.genesis G), K, R, su, Z, salts.map (0, ·)⟩; let name ← digest (.order o)
  let e := (← who.mapM fun j => (vec ·.1) <$> pass ρ (.sendTerm j.2 o)).sum
  let ms ← who.mapM fun j => (fun out => (Z.filter (· ≠ j.1)).zip (out.1.map (·.1.2))) <$> pass ρ (.sendVerdict j.2 name e)
  let sigs ← who.mapM fun j => (j.1, ·) <$> shown (pass ρ (.testVerdict j.2 name ((ms.flatten.filter (·.1 = j.1)).map (·.2)).sum))
  let kid ← digest (.padded (← digest (.chain name e))); let ev ← claims K .loaded kid sigs
  who.forM fun j => do let _ ← pass ρ (.holdPadded j.2 o e Z.toFinset) ev
  pure kid
/-- The shift with all pieces of a working key, each read at a holder of its seed. -/
def pieces (y : Layout) (kid : ℕ) (who : List (ℕ × Place)) : Net T (List (T.V × T.V)) := y.members.mapM fun U =>
  (fun o => (vec o.1, vec o.1.tail)) <$> pass ρ (.piece (((who.filter (·.1 ∉ U)).map (·.2)).headD 0) kid U)
/-- The points on a sharing, as the signer reads them. -/
def points (R : ℕ) (who : List (ℕ × Place)) : Net T (List (ℕ × T.V)) := who.mapM fun j => (fun o => (j.1, vec o.1)) <$> pass ρ (.point j.2 R)

end KeyMoves.Bytes.Witness
