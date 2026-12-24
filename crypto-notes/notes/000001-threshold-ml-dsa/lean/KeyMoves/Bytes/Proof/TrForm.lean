import KeyMoves.Bytes.Proof.Tr

/-! # The translator: the strings of a reply, and one move -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (G : Scene F)
namespace Tr

/-- Signatures on the names in `l`, and the list of signed digests after them. -/
def signs : List (Place × ℕ) → List (Place × ℕ) → Tr F (List ℕ × List (Place × ℕ))
  | [], signed => pure ([], signed)
  | (p, n) :: l, signed => do
    let d ← digest G n; let r ← read (.sig signed.length p d); let z ← signs l ((p, d) :: signed); pure (r.sig :: z.1, z.2)
def macs (l : List (Key (On T) × ℕ)) : Tr F (List ℕ) := l.mapM fun y => get G (.mac y.1 y.2)
/-- The bytes that go out for keys under a stream. If the pad was read before, the stream is known. -/
def bytes (w : Wrap (On T)) : Tr F (List ℕ) := w.keys.zipIdx.mapM fun y => do
  if (← note []).Has (.pad w.stream y.2) then do let _ ← act (.unwrap w); pure ((← bitsOf G y.1) ^^^ (← get G (.pad w.stream y.2)))
  else get G (.cover w.stream y.2 y.1)
/-- These bytes in a word: the keys toward an honest line, else the bytes. -/
def worded (honest : Prop) (w : Wrap (On T)) (c : List ℕ) : Wrap (On T) := if honest then w else ⟨junk (.own 0), c.map .own⟩

/-- The strings of the reply to the act `x`, which led from `s` to `s'`, without signatures. -/
def form (s s' : State (On T)) (x : Act (On T)) : Tr F (List ℕ) := let D := G.D
  let tags := macs G (s'.logs.tags.drop s.logs.tags.length)
  match x with
  | .invite p .. => let n := (s.place p).count; ((s'.place p).runs n).elim (pure []) fun r => do
    let l ← (r.invite.peers r.me).mapM fun l => (r.out l).elim (pure []) fun a => do
      pure [← get G (.cap a.ct.secret), ← get G (.half false a.half (p, n) r.me l), ← get G (.half true a.tagKey (p, n) r.me l)]
    pure ((← get G (.nonce p n)) :: l.flatten)
  | .openCoins p n l => (((s.place p).runs n).bind (·.out l)).elim (pure []) fun a =>
    if G.IsSlot a.ct.secret then pure [] else (fun r => [F.suite.coinsBits r.coins]) <$> read (.cap a.ct.secret)
  | .disclose .. | .complain .. | .showSeed .. => (s'.logs.shown.drop s.logs.shown.length).mapM (bitsOf G)
  | .send p n => ((s.place p).runs n).elim (pure []) fun r => do
    let l ← (parts D r).mapM fun y => (y, ·) <$> bytes G y.2
    let t := r.tags 2 (l.map fun y => (⟨false, y.1.1⟩, .part (worded (G.host (r.invite.side false) y.1.1).isSome y.1.2 y.2)))
    pure (l.flatMap (·.2) ++ (← macs G (t.map fun y => (y.1, D.H y.2))))
  | .roots p n _ => ((s'.place p).runs n).elim (pure []) fun r => match r.invite with
    | .setup K kind _ => let y := D.forest K kind r.sets.1; let x := r.me.index; let L := rising (r.sets.1.erase x); do
      pure ((← L.mapM fun l => digest G (r.entry D y l).2) ++ (← (y.members.filter (x ∉ ·)).mapM fun W => get G (.mark r.rid W (r.node W))) ++
        (← L.mapM fun l => get G (.print r.rid (min x l) (max x l) (r.pairKey D l))))
    | _ => pure []
  | .deal p n => ((s.place p).runs n).elim (pure []) fun r => ([·]) <$> get G (.seed p n r.me.index)
  | .bind .. => do pure ((← (s'.bound.drop s.bound.length).mapM fun y => get G (.seal y.1)) ++ (← tags))
  | .ask p .. => let n := (s.place p).count; ((s'.place p).asked n).elim (pure []) fun y => do pure [← get G (.nonce p n), ← get G (.cap y.1.ct.secret)]
  | .answer p q => (s'.logs.tags.getLast?.bind fun y => G.word y.2).elim (pure []) fun
    | .answer _ t a => do
      let c ← a.cells.mapM fun y => bytes G y.2.2
      let cells := (a.cells.zip c).map fun z => (z.1.1, z.1.2.1, worded (G.host q.K q.asker).isSome z.1.2.2 z.2)
      let k ← macKey G (q.ct.open p)
      pure ((← get G (.mac k (D.H (.answer q (t.map fun e => G.ekOf (G.ekBack e)) { a with cells })))) ::
        (← a.ct.toList.mapM fun ct => get G (.cap ct.secret)) ++ c.flatten)
    | _ => pure []
  | .drawSalt p .. => ([·]) <$> get G (.nonce p (s.place p).count)
  | _ => tags
/-- In the reply to an invitation each signature follows its leaf. -/
def weave : List ℕ → List ℕ → List ℕ
  | a :: b :: c :: l, σ :: sigs => a :: b :: c :: σ :: weave l sigs
  | _, _ => []
def join (x : Act (On T)) (l sigs : List ℕ) : List ℕ := match x with | .invite .. => l.take 1 ++ weave l.tail sigs | _ => l ++ sigs
/-- Acts that are no messages to a place. -/
def barred : Act (On T) → Bool | .look .. | .unwrap .. | .openSeal .. | .weights .. => true | _ => false
/-- The count of `p` has reached the cap, and the act needs a new encapsulation. -/
def Capped (s : State (On T)) : Act (On T) → Prop
  | .invite p v new => ∃ y ∈ (s.place p).seat, ∃ l ∈ v.peers ⟨new, y.2⟩, F.cap ≤ ((s.place p).kept (v.side l.new) l.index).getD (s.place p).count
  | .ask p K j _ => F.cap ≤ ((s.place p).kept K j).getD (s.place p).count
  | .answer p q => ∃ y ∈ (s.place p).seat, q.asker ≠ y.2 ∧ (q.K.line q.asker).isSome ∧ F.cap ≤ ((s.place p).kept q.K q.asker).getD (s.place p).count
  | _ => False

/-- The string for a call of the adversary. -/
def string (v : View T) (o : Ora T) : Tr F (ℕ × View T) := match o with
  | .prf s d | .mac s d => do let b ← label G s d; (·, v) <$> get G (b.term G o)
  | .cell s _ => do
    let b ← note [s]; let r ← act (.openSeal (b.key G s))
    (·, { v with state := r.2 }) <$> get G (Book.term G { b with sealed := (r.1.elim [] (·.1)).map fun y => (b.key G s, y.1) } o)
  | .pad s _ => do
    let b ← note [s]
    match b.term G o with
    | .cover k i x => do
      let r ← act (.unwrap ((v.state.logs.wraps.find? fun w => w.stream = k ∧ w.keys[i]? = some x).getD ⟨k, []⟩))
      pure ((← get G (.cover k i x)) ^^^ (← bitsOf G x), { v with state := r.2 })
    | σ => (·, v) <$> get G σ
  | o => do let b ← note o.strings; (·, v) <$> get G (b.term G o)
/-- The value for a call of the adversary, under a key and under no key. -/
def value (b : Book F) (z : Pos (On T)) : Tr F (Val (On T)) := match b.spot G z with
  | .inr σ => (·.val) <$> read σ
  | .inl (k, n) => (fun r => (r.1.elim [] (·.1)).headD 0) <$> act (.look (k.getD .common) ((G.word n).getD .none))
def weights (b : Book F) (d : ℕ) : Tr F (Val (On T)) :=
  if h : ∃ y : Order (On T) × T.V, b.name G d = G.H (.weights (G.H (.chain (G.H (.order y.1)) y.2))) then
    (fun r => (r.1.elim [] (·.1)).headD 0) <$> act (.weights h.choose.1 h.choose.2) else (·.val) <$> read (.priv (some .common, d))

/-- One move. Acts that only show keys may follow the act itself, so the state is read again at the end. -/
def move (m : @Move T) (v : View T) : Tr F (@Answer T × View T) := match m with
  | .act x ev => if Wire x ∧ barred x = false then do
      let b ← note x.strings; let y := b.act G v.state x
      let ok ← ((← needs G v y).take (256 + x.strings.length)).mapM (passes G v ev); let y' ← mend G v x y
      if ok.all id ∧ ¬ Capped (F := F) v.state y then do
        let r ← act y'
        match r.1 with
        | none => pure (none, v)
        | some o => do
          let l ← form G v.state r.2 y'; let z ← signs G (r.2.logs.sigs.drop v.state.logs.sigs.length) v.signed
          pure (some (o.1, join y' l z.1), ⟨(← act (.look .common .none)).2, z.2⟩)
      else pure (none, v)
    else pure (none, v)
  | .str (.own ..) => pure (none, v)
  | .str o => (fun r => (some ([], [r.1]), r.2)) <$> string G v o
  | .val s d => do let b ← label G s d; (fun a => (some ([a], []), v)) <$> value G b (some (.own s), d)
  | .weights d => do let b ← note [d]; (fun a => (some ([a], []), v)) <$> weights G b d
  | .check K j w σ => do
    let b ← note w.strings; (fun ok => (if ok then some ([], []) else none, v)) <$> passes G v (fun _ => σ) (.sig (G.com K) j (b.word G w))
end Tr

end KeyMoves.Bytes
