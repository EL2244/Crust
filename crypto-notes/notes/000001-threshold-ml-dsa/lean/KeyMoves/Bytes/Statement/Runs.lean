import KeyMoves.Bytes.Statement.Box

/-! # Moves of a key on bytes: key runs and set-ups

Step by step as in `Statement.Runs` and `Statement.Setup`. In the memory of a run a leaf holds the half and the tag key themselves, and in an own leaf `ek` holds
the number of the kept encapsulation. A message holds their hashes. A refused step changes nothing, as in the table game. -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (P : Public) (st : State (On T)) (ev : Proofs)

def seat (p : Place) : Code F (Com (On T) × ℕ) := do guard (p < F.n ∧ (st.place p).gone = false); need (st.place p).seat
def member (p : Place) : Code F (Com (On T) × ℕ × Genesis (On T)) := do let (K, j) ← seat st p; pure (K, j, ← need (st.place p).gen)
def run (p n step : ℕ) : Code F (Run (On T)) := do let _ ← seat st p; let r ← need ((st.place p).runs n); guard (r.step = step); pure r
def fresh (use : Fin 3) (p n : ℕ) : Code F (Key (On T)) := .own <$> str (.own use p n)
def nonce (p n : ℕ) : Code F Nonce := (fun s => (0, bits s)) <$> fresh 0 p n
def halves (s : Key (On T)) (v : Invite (On T)) (nc : Nonce) (i j : Role) (ct : Ct (On T)) : Code F (Key (On T) × Key (On T)) := do
  pure (← prf s (.half v nc i j ct), ← prf s (.tagKey v nc i j ct))
/-- The leaf as it is sent and signed. -/
def sentLeaf (v : Invite (On T)) (nc : Nonce) (a : Leaf (On T)) : Code F (Leaf (On T)) := do
  pure { a with ek := (((v.side a.dst.new).line a.dst.index).getD (0, 0)).1, half := .own (← str (.key false (bits a.half) nc a.src a.dst))
                tagKey := .own (← str (.key true (bits a.tagKey) nc a.src a.dst)) }
def saltOf (p rid : ℕ) (K : Com (On T)) (u : ℕ) : Code F (Key (On T)) := do prf (← fresh 2 p 0) (.salt rid K u)
def runKey (r : Run (On T)) (l : Role) : Code F (Key (On T)) := match r.out l, r.got l with
  | some a, some b => do pure (xor (← prf a.half (.pair r.me l r.rid b.ct)) (← prf b.half (.pair l r.me r.rid a.ct)))
  | _, _ => pure (.own 0)
def tags (r : Run (On T)) (s : ℕ) (x : List (Role × Entry (On T))) : Code F (List ℕ) :=
  (x.filterMap fun y => do let a ← r.out y.1; let b ← r.got y.1; pure (b.tagKey, Word.tag s r.me y.1 r.th a.ct y.2)).mapM fun y => mac y.1 y.2
def hears (r : Run (On T)) (s : ℕ) (l : Role) (x : Entry (On T)) : Code F Bool := do
  let a ← need (r.out l); let b ← need (r.got l); tagged ev a.tagKey (.tag s l r.me r.th b.ct x)

def invite (p : Place) (v : Invite (On T)) (new : Bool) : Step F := do
  let (K, j) ← seat st p
  let x := st.place p; let me : Role := ⟨new, j⟩; let nc ← nonce p x.count
  guard (v.side new = K ∧ me ∈ v.invited ∧ Admissible P F (v.side false) ∧ Admissible P F (v.side true) ∧
    ∀ l ∈ v.invited, ((v.side l.new).line l.index).isSome)
  let point ← match v with
    | .setup .. => pure 0
    | .rows _ _ R .. => do let _ ← need x.gen; if new then pure 0 else (·.point) <$> need (x.rows.lookup R)
  let leaves ← (v.peers me).mapM fun l => do
    let m := (x.kept (v.side l.new) l.index).getD x.count; let (ct, s) ← encaps P p K (v.side l.new) l.index m; let h ← halves s v nc me l ct
    pure (l, (⟨me, l, m, ct, h.1, h.2⟩ : Leaf (On T)))
  let sent ← leaves.mapM fun y => do
    let a ← sentLeaf v nc y.2; pure [bits a.ct.secret, bits a.half, bits a.tagKey, ← sign p (.leaf v nc a)]
  let r : Run (On T) := { invite := v, me, point, rid := 0, th := 0, got := fun _ => none, out := (leaves.lookup ·) }
  pure ([], nc.2 :: sent.flatten, (st.put p (x.keep ((v.peers me).map fun l => (v.side l.new, l.index)))).putRun p x.count r)

def hear (p n : ℕ) (list : List (Role × Nonce)) (leaf : Role → Leaf (On T)) : Step F := do
  let r ← run st p n 0
  let v := r.invite; let from_ := list.filter (·.1 ∈ v.peers r.me)
  guard ((list.map Prod.fst).Nodup ∧ (∀ y ∈ list, y.1 ∈ v.invited) ∧ (r.me, ← nonce p n) ∈ list ∧ ∀ y ∈ from_,
    (leaf y.1).src = y.1 ∧ (leaf y.1).dst = r.me ∧ (leaf y.1).ek = P.ek p)
  all from_ fun y => signed ev (v.side y.1.new) y.1.index (.leaf v y.2 (leaf y.1))
  let tried ← from_.mapM fun y => do
    let x := leaf y.1; let h ← halves (← decaps p x.ct) v y.2 y.1 r.me x.ct; let b := { x with half := h.1, tagKey := h.2 }
    pure (y, b, decide ((← sentLeaf v y.2 b) = x))
  let fails := (tried.filter (!·.2.2)).map (·.1)
  let got (l : Role) := ((tried.filter (·.2.2)).map fun y => (y.1.1, y.2.1)).lookup l
  pure ([], ← fails.mapM fun y => sign p (.dispute v y.2 (leaf y.1)),
    st.putRun p n (some { r with step := 1, list, got, disputed := fails.map Prod.fst }))

def openCoins (p n : ℕ) (l : Role) : Step F := do
  let (own, _) ← seat st p; let r ← run st p n 0 <|> run st p n 1
  let a ← need (r.out l); let K := r.invite.side l.new; let x := st.place p; let nc ← nonce p n
  guard ((← signed ev K l.index (.dispute r.invite nc (← sentLeaf r.invite nc a))) = true)
  let kept (K' : Com (On T)) (j : ℕ) := (x.kept K' j).filter fun m => (K', j, m) ≠ (K, l.index, a.ek)
  pure ([], ((← coins P p own K l.index a.ek).map F.suite.coinsBits).toList,
    (st.put p { x with kept }).putRun p n (some { r with opened := (K, l.index) :: r.opened }))

def takeTask (p n : ℕ) (t : Task (On T)) : Step F := do
  let r ← run st p n 1
  match r.invite, t with
  | .setup K kind _, .setup K' kind' L => guard (K' = K ∧ kind' = kind ∧ (F.design.forest K kind L).Fits F.design L K kind)
  | .rows old _ _ new .., .rows S S' key profile => do
    let G ← need (st.place p).gen
    guard (G.key = key ∧ G.profile = profile ∧ old.threshold ≤ #S ∧ new.threshold ≤ #S')
  | _, _ => failure
  guard (r.me ∈ roles t.sets.1 t.sets.2 ∧ ∀ l ∈ roles t.sets.1 t.sets.2,
    l ∈ r.list.map Prod.fst ∧ l ∉ r.disputed ∧ (r.invite.side l.new, l.index) ∉ r.opened)
  let rid ← hash (.rid t (← hash (.heard r.invite r.list)))
  pure ([], [], st.putRun p n (some { r with step := 2, task := some t, rid, th := rid }))

def quit (p n : ℕ) (r : Run (On T)) : State (On T) := { st.putRun p n none with past.opened := r.rid :: st.past.opened }
def disclose (p n : ℕ) : Step F := do
  let (K, j) ← seat st p; let r ← need ((st.place p).runs n)
  guard (2 ≤ r.step ∧ r.step < 7)
  let early ← match r.invite with
    | .setup .. => pure []
    | .rows .. => if r.me.new then (rising (K.all.erase j)).mapM (saltOf p r.rid K) else ([·]) <$> fresh 1 p n
  pure ([], (early ++ (roles r.sets.1 r.sets.2).filterMap fun l => (r.out l).map (·.half)).map bits, quit st p n r)
def complain (p n : ℕ) (l : Role) : Step F := do
  let _ ← seat st p; let r ← need ((st.place p).runs n); let a ← need (r.out l)
  guard (r.me.new = false ∧ l ∈ roles r.sets.1 r.sets.2)
  match r.invite with
  | .setup .. => guard (r.step = 3)
  | .rows .. => guard (r.step = 4 ∨ r.step = 7 ∨ r.step = 8 ∨ r.step = 9)
  pure ([], [bits a.tagKey], quit st p n r)

/-! ## Set-ups. A part is `⟨own 0, bytes⟩`. -/
def kappa (r : Run (On T)) (l : ℕ) : Code F (Key (On T)) := do prf (← runKey r ⟨false, l⟩) (.setup r.rid (min r.me.index l) (max r.me.index l))
def pairKey (r : Run (On T)) (l : ℕ) : Code F (Key (On T)) := do prf (← runKey r ⟨false, l⟩) (.last r.rid (min r.me.index l) (max r.me.index l))
def stream (r : Run (On T)) (l g x : ℕ) : Code F (Key (On T)) := do prf (← kappa r l) (.send r.rid g x)
def nodeKey (r : Run (On T)) (y : Layout) (came : Finset ℕ → Key (On T)) : ℕ → Finset ℕ → Code F (Key (On T))
  | 0, _ => pure (.own 0)
  | n + 1, W => if y.Adds r.sets.1 r.me.index W then pure (came W) else match y.parent W with
    | some W' => do prf (← nodeKey r y came n W') (.down r.rid W)
    | none => do prf (← kappa r (((y.makers r.sets.1 W).erase r.me.index).headD 0)) (.top r.rid W)
def entry (r : Run (On T)) (y : Layout) (l : ℕ) : Code F ((ℕ × ℕ) × ℕ) := do
  let a := min r.me.index l; let b := max r.me.index l
  let marks ← (y.members.filter fun W => a ∉ W ∧ b ∉ W).mapM fun W => (W, .own ·) <$> str (.mark r.rid W (bits (r.node W)))
  pure ((a, b), ← hash (.entry r.rid a b marks (.own (← str (.print r.rid a b (bits (← pairKey r l)))))))
def setupRun (p n step : ℕ) : Code F (Run (On T) × Com (On T) × Kind × Layout) := do
  let r ← run st p n step
  match r.invite with
  | .setup K kind _ => pure (r, K, kind, F.design.forest K kind r.sets.1)
  | _ => failure
def suOf (K : Com (On T)) (kind : Kind) (L : Finset ℕ) (heard : ℕ) (list : List ((ℕ × ℕ) × ℕ)) : Code F ℕ := do
  hash (.su (← hash (.rid (.setup K kind L) heard)) list)

def send (p n : ℕ) : Step F := do
  let (r, _, _, y) ← setupRun st p n 2
  let g := r.me.index; let L := r.sets.1
  let parts ← ((rising L).filter fun x => y.part L g x ≠ []).mapM fun x => do
    pure (x, ← cover (← stream r x g x) (← (y.part L g x).mapM (nodeKey r y (fun _ => .own 0) (y.nodes.length + 1))))
  pure ([], parts.flatMap (·.2.map bits) ++ (← tags r 2 (parts.map fun z => (⟨false, z.1⟩, .part ⟨.own 0, z.2⟩))), st.putRun p n (some { r with step := 3 }))
/-- It shows all its marks and prints too. -/
def roots (p n : ℕ) (part : ℕ → Wrap (On T)) : Step F := do
  let (r, _, _, y) ← setupRun st p n 3
  let x := r.me.index; let L := r.sets.1; let givers := (rising L).filter fun g => y.part L g x ≠ []
  guard (∀ g ∈ givers, (part g).keys.length = (y.part L g x).length)
  all givers fun g => hears ev r 2 ⟨false, g⟩ (.part (part g))
  let got ← givers.mapM fun g => do pure ((y.part L g x).zip (← cover (← stream r g g x) (part g).keys))
  let keys ← (y.nodes.filter (x ∉ ·)).mapM fun W => (W, ·) <$> nodeKey r y (fun W => (got.flatten.lookup W).getD (.own 0)) (y.nodes.length + 1) W
  let r := { r with step := 4, node := fun W => (keys.lookup W).getD (.own 0) }
  let marks ← (y.members.filter (x ∉ ·)).mapM fun W => str (.mark r.rid W (bits (r.node W)))
  let prints ← (rising (L.erase x)).mapM fun l => do str (.print r.rid (min x l) (max x l) (bits (← pairKey r l)))
  pure ([], (← (rising (L.erase x)).mapM (entry r y)).map (·.2) ++ marks ++ prints, st.putRun p n (some r))
def accept (p n : ℕ) (list : List ((ℕ × ℕ) × ℕ)) : Step F := do
  let (r, K, kind, y) ← setupRun st p n 4
  let j := r.me.index; let L := r.sets.1
  guard (list.map Prod.fst = pairs L); all (rising (L.erase j)) fun l => (decide <| · ∈ list) <$> entry r y l
  let su ← hash (.su r.rid list); let pair ← (rising (L.erase j)).mapM fun l => (l, ·) <$> pairKey r l
  let s : Setup (On T) := { K, kind, L, rid := r.rid, pair := fun l => (pair.lookup l).getD (.own 0), node := r.node }
  let st := st.putRun p n none; let x := st.place p; let st := st.put p { x with setups := update x.setups su (some s) }
  pure ([], [← sign p (.claim K j .accept su)], { st with past.accepted := update st.past.accepted su (update (st.past.accepted su) j (some s)) })
def admit (p : Place) (kind : Kind) (L : Finset ℕ) (heard : ℕ) (list : List ((ℕ × ℕ) × ℕ)) : Step F := do
  let (K, _) ← seat st p
  let su ← suOf K kind L heard list; let x := st.place p; let s ← need (x.setups su)
  all (rising L) fun l => signed ev K l (.claim K l .accept su)
  pure ([], [], { st.put p { x with setups := update x.setups su (some { s with admitted := true }) } with past.admitted := su :: st.past.admitted })
def admitted (p su : ℕ) : Code F (Setup (On T) × ℕ × Layout) := do
  let (_, j) ← seat st p; let s ← need ((st.place p).setups su); guard (s.admitted = true); pure (s, j, F.design.forest s.K s.kind s.L)

end KeyMoves.Bytes
