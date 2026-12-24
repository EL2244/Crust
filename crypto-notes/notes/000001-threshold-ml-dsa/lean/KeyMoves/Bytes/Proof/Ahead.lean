import KeyMoves.Bytes.Proof.Namer

/-! # The world on bytes with calls ahead of each act, and with the modes of the namer

The calls ahead are those for all signatures and tags that the act tests, and for the pads of what a line with no honest owner sent. They change no answer. -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (G : Scene F)

variable (T) in
/-- A tag or a signature that an act tests. -/
inductive Need | tag (k : Key (On T)) (w : Word (On T)) | sig (K : Com (On T)) (j : ℕ) (w : Word (On T))
def heed (r : Run (On T)) (s : ℕ) (x : List (Role × Entry (On T))) : List (Need T) :=
  x.filterMap fun y => do let a ← r.out y.1; let b ← r.got y.1; pure (.tag a.tagKey (.tag s y.1 r.me r.th b.ct y.2))
def givers (D : Design (On T)) (r : Run (On T)) : List ℕ := match r.invite with
  | .setup K kind _ => (rising r.sets.1).filter fun g => (D.forest K kind r.sets.1).part r.sets.1 g r.me.index ≠ []
  | _ => []
/-- The tests that read the memory of a run alone. They have one form on bytes and on symbols. -/
def heeds (D : Design (On T)) (st : State (On T)) (x : Act (On T)) : List (Need T) :=
  let inRun (p n : ℕ) (f : Run (On T) → List (Need T)) := ((st.place p).runs n).elim [] f
  match x with
  | .hear p n list leaf => inRun p n fun r => if (list.map Prod.fst).Nodup then (list.filter (·.1 ∈ r.invite.peers r.me)).map fun y =>
      .sig (r.invite.side y.1.new) y.1.index (.leaf r.invite y.2 (leaf y.1)) else []
  | .roots p n part => inRun p n fun r => heed r 2 ((givers D r).map fun g => (⟨false, g⟩, .part (part g)))
  | .openCoin p n h => inRun p n fun r => if r.me.new then [] else heed r 3 (r.others.map (·, .empty) ++
      (listed r.sets.2 fun j => listed ((r.invite.side true).all.erase j) (h j)).map fun y => (⟨true, y.1⟩, .seals y.2))
  | .openShare p n => inRun p n fun r => heed r 6 ((r.others ++ roles ∅ r.sets.2).map (·, .empty))
  | .echoShare p n c => inRun p n fun r => heed r 7 (r.others.map fun l => (l, .vec (poly c ((D.at p).pt l.index))))
  | .passOffset p n c => inRun p n fun r => heed r 8 (r.others.map fun l => (l, .vec (poly c ((D.at p).pt l.index))))
  | .store p n offset Q => inRun p n fun r => heed r 10 ((rising (Q ∩ r.sets.1)).map fun i => (⟨false, i⟩, .vec offset))
  | _ => []
def claims (K : Com (On T)) (Q : Finset ℕ) (t : Tag) (d : ℕ) : List (Need T) := (rising (Q ∩ K.all)).map fun l => .sig K l (.claim K l t d)

variable (P : Public) (st : State (On T))
def needs : Act (On T) → Code F (List (Need T))
  | .openCoins p n l => do
    let r ← need ((st.place p).runs n); let a ← need (r.out l); let nc ← nonce p n
    pure [.sig (r.invite.side l.new) l.index (.dispute r.invite nc (← sentLeaf r.invite nc a))]
  | .admit p kind L heard list => do let (K, _) ← seat st p; claims K L .accept <$> suOf K kind L heard list
  | .holdBare p R su shift rest Q => do let (K, _, x) ← member st p; claims K Q .loaded <$> hash (.bare (← hash (.genesis x)) K R su shift rest)
  | .holdPadded p o e Q => do let (K, _, _) ← member st p; claims K Q .loaded <$> hash (.padded (← hash (.chain (← hash (.order o)) e)))
  | .file p n a => do
    let (K, _, _) ← member st p; let (q, z) ← need ((st.place p).asked n); let (_, s) ← encaps P p K q.K (z % 256) (z / 256)
    pure [.tag s (.answer q (a.ct.map fun _ => P.ek p) a)]
  | x => pure (heeds F.design st x)
def Need.call : Need T → Code F ℕ | .tag k w => mac k w | .sig _ _ w => Bytes.hash w
def pads' : Act (On T) → Code F Unit
  | .roots p n part => do
    let r ← need ((st.place p).runs n)
    (lines.filter fun g => g ∈ givers F.design r ∧ owner P F (r.invite.side false) g = none).forM fun g => do
      let _ ← cover (← stream r g g r.me.index) (part g).keys
  | .file p n a => do
    let (K, _, _) ← member st p; let (q, z) ← need ((st.place p).asked n); let ct ← need a.ct
    guard (q.K = K ∧ owner P F q.K (z % 256) = none); let s ← decaps p ct
    (a.cells.filter (·.1 ∈ q.names)).forM fun y => do let _ ← cover (← prf s (.saltPad q ((q.K.line (z % 256)).getD (0, 0)).1 y.1 ct)) y.2.2.keys
  | _ => pure ()
/-- The calls ahead of an act. -/
def ahead (x : Act (On T)) : Prog (Call F) Call.Ans Unit := do
  let _ ← (do ((← needs P st x).take (256 + x.strings.length)).forM fun y => do let _ ← y.call : Code F Unit).run
  let _ ← (pads' (F := F) P st x).run

/-! ## Modes -/
namespace Book
variable (b : Book F)
/-- A leaf in the memory of a run. -/
def own (a : Leaf (On T)) : Leaf (On T) := ⟨a.src, a.dst, (b.ct G a.ct).target, b.ct G a.ct, b.key G (bits a.half), b.key G (bits a.tagKey)⟩
def came (a : Leaf (On T)) : Leaf (On T) := ⟨a.src, a.dst, G.ekOf a.ek, b.ct G a.ct, b.key G (bits a.half), b.key G (bits a.tagKey)⟩
/-- A run, but for the keys of its nodes. -/
def run (r : Run (On T)) : Run (On T) := { r with
  invite := b.invite G r.invite, out := fun l => (r.out l).map (b.own G), got := fun l => (r.got l).map (b.came G)
  rid := if r.step < 2 then G.H .none else b.name G r.rid, th := if r.step < 2 then G.H .none else b.name G r.th
  list := b.heard G r.list, opened := r.opened.map fun y => (G.com y.1, y.2), task := r.task.map G.task, node := fun _ => .own 0, seals := b.seals G r.seals }
end Book
/-- The parts of a set-up that a run sends, on symbols. -/
def parts (D : Design (On T)) (r : Run (On T)) : List (ℕ × Wrap (On T)) := match r.invite with
  | .setup K kind _ => let y := D.forest K kind r.sets.1; let g := r.me.index
    ((rising r.sets.1).filter fun x => y.part r.sets.1 g x ≠ []).map fun x =>
      (x, ⟨r.stream D x g x, (y.part r.sets.1 g x).map (r.nodeKey D y (fun _ => .own 0) (y.nodes.length + 1))⟩)
  | _ => []
def plainOf (ws : List (Wrap (On T))) (k : Key (On T)) (i : ℕ) : Option (Key (On T)) := (ws.find? (·.stream = k)).bind (·.keys[i]?)
/-- The symbol of a slot, where `K'` is the other list that the act names. -/
def towardOf (p : Place) (K' : Com (On T)) (x : F.Slot) : Key (On T) := let K := if x.2.2.1 then ((st.place p).seat.map (·.1)).getD K' else K'
  if x.2.2.1 = false ∧ (st.place p).seat.map (·.1) = some K' then .common else
  .kept p (G.com K) (if h : ∃ j, owner G.P F K j = some x.host then h.choose else 0) x.2.1
def modeOf : Act (On T) → Book F → Mode F
  | .bind .., _ => { sealing := true }
  | .send p n, b => { plain := plainOf ((((st.place p).runs n).elim [] fun r => parts G.D (b.run G r)).map (·.2)) }
  | .invite p v new, _ => { toward := towardOf G st p (v.side !new) }
  | .ask p K .., _ => { toward := towardOf G st p K }
  | .answer p q, b => let x := st.place p; let K := G.com q.K; let k := Key.kept p K q.asker ((x.kept q.K q.asker).getD x.count)
    { toward := towardOf G st p q.K
      plain := plainOf (x.rows.filterMap fun y => y.2.row.map fun z =>
        ⟨.prf k (G.H (.saltPad (b.request G q) p (b.name G y.1) ⟨((K.line q.asker).getD (0, 0)).1, k⟩)), [KeyMoves.saltOf G.D p (b.name G z.2.rid) K q.asker]⟩) }
  | _, _ => {}
/-- One move of the world on bytes, as the namer hears it. -/
def told {σ : Type} (view : σ → State (On T)) (f : (ℕ → T.V) → Act (On T) → Proofs → σ → Code F (List (Val (On T)) × List ℕ × σ)) (m : @Move T)
    (z : σ × (ℕ → T.V)) : Prog (Told F) Told.Ans (@Answer T × σ × (ℕ → T.V)) := match m with
  | .act x _ => if Wire x then do
      lift (ahead G.P (view z.1) x); tell (modeOf G (view z.1) x); let r ← lift (world f m z); tell fun _ => {}; pure r
    else lift (world f m z)
  | _ => lift (world f m z)

end KeyMoves.Bytes
