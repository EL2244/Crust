import MoulinCores.Proof.Engine.Spec

/-! # The relation between the two sides with late draws, and one claim for each kind of move -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
namespace Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')

/-! ## One state of the functionality -/
/-- The stream of the batch was drawn. -/
def Born (B : (F.setting C C').Record) (o : F.Order) : Prop := B.Joined ∧ (o.program = .attempts → ¬ Unsent B o)
/-- A preparer enters round `r` before the first pass. -/
def Enterable (B : (F.setting C C').Record) (o : F.Order) (r : ℕ) : Prop := r ≤ o.depth - o.tail + 1 ∨ r ≤ B.req.prog.depth + 1
theorem Enterable.sends {B : (F.setting C C').Record} {o : F.Order} (h : o.program = .attempts) : Enterable B o o.sends :=
  .inl (by rw [Depth.plain h]; exact Nat.le_succ_of_le (((le_max_right _ _).trans (Nat.le_add_right ..)).trans (le_max_right _ _)))
theorem Enterable.le {B : (F.setting C C').Record} {o : F.Order} {r} (h : Enterable B o r) {L} (q : B.req = o.request L) : r ≤ B.req.prog.depth + 1 :=
  h.elim (fun h => h.trans (by rw [q]; exact Nat.succ_le_succ (Depth.le_depth L))) id
/-- What holds from the first pass on. -/
structure Done (t : F.Streams) (B : (F.setting C C').Record) (o : F.Order) : Prop where
  born : Born B o
  stage : o.depth ≤ B.stage
  given : ∀ j ∈ F.preparers o.crew, j ∉ C → ∀ r, 1 ≤ r → Enterable B o r → (B.given j r).isSome
  ties : Ties C' o t B.named
  grid : ∀ a i, o.Has .attempts a → Order.reply a B.named i < 2 ^ p.r₂
variable (F) in
/-- Tag keys with the named points. -/
structure Keys where
  (low : F.Las .low → F.F.Λ) (high : F.Las .high → F.K.Λ) (lowAt : F.Las .low → p.Party → F.F.Λ) (highAt : F.Las .high → p.Party → F.K.Λ)
variable (F) in
/-- The named points of `s₁`, and the tag keys if they are stored. -/
structure Stored where (short : F.Position × Entry → p.Party → F.short.R) (tags : Option (Keys F))
/-- The same points on zero keys. -/
def Stored.blank (z : Stored F) : Stored F := ⟨z.short, z.tags.map fun k => { k with low := 0, high := 0 }⟩
/-- The store under the key part `s₁` and the named points. -/
def storeOf (s₁ : Vec 5 ℤ) (z : Stored F) : (F.setting C C').Store
  | .short n, i => if n.val = 16 then some (F.short.alg (s₁ i.2), F.short.pts.fill (F.short.slot i.1) C'.1 (F.short.alg (s₁ i.2)) (z.short i)) else none
  | .low, i => z.tags.map fun k => (k.low i, F.F.pts.fill (F.F.slot default) C'.1 (k.low i) (k.lowAt i))
  | .high, i => z.tags.map fun k => (k.high i, F.K.pts.fill (F.K.slot i.1) C'.1 (k.high i) (k.highAt i))
  | .bit, i | .residue, i | .terms, i | .long _, i | .wide, i => i.elim
/-- The streams, with the masks of loose places fitted to the shown values. -/
def fit (t : F.Streams) (B : (F.setting C C').Record) (rid : F.Dg) : F.Streams := pick (G := F.setting C C') ((t C').1, fun y =>
  if B.req.prog.Loose y then (t C').2 y + B.req.prog.truth (B.hand t) 0 (B.run t 0) y - Draws.tau F rid y else (t C').2 y) t
/-- The streams differ at masks of loose places alone. -/
def Near (P : (F.setting C C').Program) (t t' : F.Streams) : Prop := ∀ U, (t' U).1 = (t U).1 ∧ ∀ y, ¬ P.Loose y → (t' U).2 y = (t U).2 y
theorem near_fit (t : F.Streams) (B : (F.setting C C').Record) (rid) : Near B.req.prog t (fit t B rid) := fun U => by
  unfold fit pick; split_ifs with h
  · obtain rfl : U = C' := h
    exact ⟨rfl, fun y n => if_neg n⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
theorem fit_off (t : F.Streams) (B : (F.setting C C').Record) (rid) {U} (h : U ≠ C') : fit t B rid U = t U := if_neg h
theorem loosened_streams {f : (F.setting C C').Func} {rid B} (e : f.records rid = some B) (k : f.known.isSome) :
    Func.streams { f with hid := update f.hid rid (loosened f rid (Draws.tau F rid)) } B.req.prog rid = fit (f.streams B.req.prog rid) B rid := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 k
  funext U
  simp only [Func.streams, fit, pick, loosened, e, hz, update_self, Option.getD_some]
  split_ifs <;> rfl
/-- The run of `j` with the number `m` is on the name `rid`. -/
def RunsOn (f : (F.setting C C').Func) (j : p.Party) (m : ℕ) (rid : F.Dg) : Prop :=
  f.stand j m = .joined rid ∨ (∃ r, f.stand j m = .going rid r) ∨
    ∃ out B y, f.stand j m = .passed out ∧ f.records rid = some B ∧ B.first = some (out.digest, y)
/-- The invariant of the functionality under the key part `s₁`. It holds for the true one and, at `s₁ = 0`, for the copy. -/
structure Sound (s₁ : Vec 5 ℤ) (f : (F.setting C C').Func) (T : Tab (ZV F C C')) : Prop where
  known : ∀ rid B, f.records rid = some B → f.known.isSome
  salt : ∀ j, (f.salt j).isSome → j ∉ C ∧ f.known.isSome ∧ f.stand j (f.count j) = .idle ∧ f.stood j = f.store ∧ ∃ short, f.store = storeOf s₁ short
  later : ∀ j m, f.count j < m → f.stand j m = .idle
  request : ∀ rid B, f.records rid = some B → ∃ o, B.x = .inl o ∧ o.size ≤ F.most ∧ B.req = o.request (X.layout o) ∧ ¬ B.spoiled ∧
    T (.inl (.inl (.name B.x))) = some rid ∧ (∀ t, Fair B.req.prog s₁ (B.hand t)) ∧ B.stage ≤ o.depth ∧
    ∀ j, (B.priv j).isSome → j ∉ C ∧ j ∈ F.preparers o.crew
  joined : ∀ j m rid, f.stand j m = .joined rid → ∃ B, f.records rid = some B ∧ (B.priv j).isSome ∧ ∀ r, B.given j r = none
  going : ∀ j m rid r, f.stand j m = .going rid r → 1 ≤ r ∧ ∃ B, f.records rid = some B ∧ (B.priv j).isSome ∧ B.Joined ∧ r ≤ B.stage + 2 ∧
    ∀ r', (B.given j r').isSome ↔ 1 ≤ r' ∧ r' < r
  once : ∀ j m m' rid, RunsOn f j m rid → RunsOn f j m' rid → m = m'
  /-- Views are given in order, to parties that have joined, and terms come with their round. -/
  given : ∀ rid B o, f.records rid = some B → B.x = .inl o → ∀ j, (∀ r, (B.given j r).isSome → B.Joined ∧ (B.priv j).isSome ∧ r ≤ B.stage + 1) ∧
    ∀ a, (B.terms (.terms a) j).isSome ↔ o.Has .attempts a ∧ j ∈ p.signers o.crew ∧ (B.given j o.sends).isSome
  first : ∀ rid B o g y, f.records rid = some B → B.x = .inl o → B.first = some (g, y) →
    Done (f.streams B.req.prog rid) B o ∧ (∀ x, f.made g = some (B.outputs (fit (f.streams B.req.prog rid) B rid) x rid)) ∧
    ∀ rid' B' y', f.records rid' = some B' → B'.first = some (g, y') → rid' = rid
  made : ∀ g, (f.made g).isSome → ∃ rid B y, f.records rid = some B ∧ B.first = some (g, y)
  holds : ∀ j g, f.holds j g → (f.made g).isSome
  own : ∀ rid B, f.records rid = some B → ∀ y, (B.own y).isSome → ¬ B.req.prog.Formed y
  passed : ∀ j m out, f.stand j m = .passed out → ∃ rid B y got, f.records rid = some B ∧ B.first = some (out.digest, y) ∧
    (B.priv j).isSome ∧ ∀ x, out = B.result (fit (f.streams B.req.prog rid) B rid) x rid j out.digest got y
  /-- A record holds the lasting values of the store, which stood before the first salt. -/
  counted : ∀ j, (f.salt j).isSome → f.count ≠ 0
  las : ∀ rid B, f.records rid = some B → B.las = f.store.at none ∧ f.count ≠ 0 ∧ ∀ k l, B.req.prog.needs k l → (f.store k l).isSome

/-! ## The true functionality and the copy -/
/-- Two states of a run that show the same. -/
def StandRel : (F.setting C C').Stand → (F.setting C C').Stand → Prop
  | .passed o, .passed o' => o.digest = o'.digest ∧ o.shown = o'.shown
  | .passed _, _ | _, .passed _ => False
  | a, b => a = b
structure RecRel (B B' : (F.setting C C').Record) : Prop where
  (x : B.x = B'.x) (req : B.req = B'.req) (named : B.named = B'.named) (stage : B.stage = B'.stage) (given : B.given = B'.given)
  (own : B.own = B'.own) (first : B.first = B'.first) (priv : ∀ j, B'.priv j = (B.priv j).map fun _ => 0)
  terms : ∀ y j, (B.terms y j).map (·.2) = (B'.terms y j).map (·.2)
structure Twin (s₁ : Vec 5 ℤ) (f f' : (F.setting C C').Func) : Prop where
  (known : f.known = f'.known) (count : f.count = f'.count) (salt : f.salt = f'.salt) (went : f.went = f'.went) (holds : f.holds = f'.holds)
  store : (f.store = (fun _ _ => none) ∧ f'.store = fun _ _ => none) ∨ ∃ short, f.store = storeOf s₁ short ∧ f'.store = storeOf 0 short.blank
  stand : ∀ j m, StandRel (f.stand j m) (f'.stand j m)
  records : ∀ rid, Option.Rel RecRel (f.records rid) (f'.records rid)
  made : ∀ g, (f.made g).map (fun m k o => (m k o).map (·.1)) = (f'.made g).map fun m k o => (m k o).map (·.1)
  link : ∀ rid B o, f.records rid = some B → B.x = .inl o → Born B o → Link C' o (f.streams B.req.prog rid) s₁ (f'.streams B.req.prog rid)

/-! ## Names and books -/
/-- The book `B` with the record of the ideal batches from `B'`. -/
def graft (B B' : Book p) : Book p := { B with
  splits := B'.splits, made := B'.made, started := B'.started, entered := B'.entered, tries := B'.tries }
/-- Batch `n` has the request `o`, the name `rid` and the record `B`. -/
def At (s : F.Home C C') (f : (F.setting C C').Func) (name : ℕ → Option F.Dg) (n : ℕ) (o : F.Order) (rid : F.Dg)
    (B : (F.setting C C').Record) : Prop := s.orders[n]? = some o ∧ name n = some rid ∧ f.records rid = some B ∧ B.x = .inl o
/-- The attempts of all listed requests. -/
def listed (s : F.Front) : Set Name := {a | ∃ o, s.orders[a.1]? = some o ∧ o.program = .attempts ∧ a.2 < o.size}
/-- The memory of the signers against the functionality. -/
structure Names (s : F.Home C C') (f : (F.setting C C').Func) (name : ℕ → Option F.Dg) : Prop where
  key : (s.desk.book.key = none → f.store = (fun _ _ => none) ∧ ∀ j, f.count j = 0 ∧ f.salt j = none) ∧
    (s.desk.book.key ≠ none → s.desk.book.keyed ∧ ∃ i, (f.store (.short ⟨16, by omega⟩) i).isSome) ∧ (s.desk.book.key = none → s.orders = [])
  plain : s.desk.book.spoiled = ∅ ∧ ∀ a, s.desk.book.agreed a = none
  orders : s.orders.Nodup ∧ s.desk.book.requests.length = s.orders.length
  salts : s.salts = f.count
  named : ∀ (n : ℕ) o, s.orders[n]? = some o → ∃ rid B, At s f name n o rid B
  /-- The request in the book, with the names that the first signer resolved. -/
  request : ∀ (n : ℕ) (o : F.Order) (r : MoulinCores.Request p), s.orders[n]? = some o → s.desk.book.requests[n]? = some r → r.program = o.program ∧ r.crew = o.crew ∧ r.size = o.size ∧
    ∀ a : F.Index, o.Has .attempts a → (∃ n', s.batch (o.nonce a).1 = some n' ∧ r.nonce a = (n', ((o.nonce a).2 : ℕ))) ∧
      ∀ b, (o.carried a b = none → r.carried a b = none) ∧
        ∀ y, o.carried a b = some y → ∃ n', s.batch y.1 = some n' ∧ r.carried a b = some (n', (y.2.2 : ℕ))
  unlisted : ∀ rid B o, f.records rid = some B → B.x = .inl o → o ∉ s.orders → ∀ j ∈ p.signers o.crew, B.priv j = none
  status : (∀ n o rid B, At s f name n o rid B → ∀ j, s.desk.book.status j n ≠ .idle ↔ j ∈ p.signers o.crew ∧ (B.priv j).isSome) ∧
    ∀ j n, s.orders.length ≤ n → s.desk.book.status j n = .idle
  runs : (∀ j m n, s.runs j m = some n → m ≤ f.count j ∧ f.stand j m ≠ .idle ∧ ∃ o rid B, At s f name n o rid B ∧ j ∈ p.signers o.crew ∧
      (f.stand j m = .over ∨ RunsOn f j m rid)) ∧
    ∀ j m n o rid B, At s f name n o rid B → j ∈ p.signers o.crew → RunsOn f j m rid → s.runs j m = some n
  batch : ∀ g n, s.batch g = some n → ∃ o rid B y, At s f name n o rid B ∧ B.first = some (g, y) ∧ ∃ j, s.desk.book.status j n = .passed
  results : ∀ j n, ((s.results j n).isSome ↔ s.desk.book.status j n = .passed) ∧
    ∀ out, s.results j n = some out → s.batch out.digest = some n ∧ ∃ m, s.runs j m = some n ∧ f.stand j m = .passed out
  /-- What a signer holds is new in a batch that it has passed. -/
  held : ∀ j y, s.desk.book.held j y ≠ none → s.desk.book.status j y.batch = .passed ∧
    ∃ r, s.desk.book.requests[y.batch]? = some r ∧ r.New y.batch y
  /-- The items that a joined request carries were held, under the same signers. -/
  carried : ∀ j (n : ℕ) (r : MoulinCores.Request p) y, s.desk.book.requests[n]? = some r → s.desk.book.status j n ≠ .idle → r.Carries y →
    s.desk.book.status j y.batch = .passed ∧ ∃ r', s.desk.book.requests[y.batch]? = some r' ∧ r'.New y.batch y ∧
      p.signers r'.crew = p.signers r.crew
  phase : ∀ j a s' v, s.desk.book.phase j a = some (s', v) → s.desk.book.status j a.1 = .passed ∧ a ∈ s.desk.book.rounded ∧
    (s' = .after p.last ∨ s' = .releasing → s.desk.book.status j v.kit.1 = .passed ∧
      ∃ r, s.desk.book.requests[v.kit.1]? = some r ∧ r.New v.kit.1 (.kit v.kit))
  rounded : ∀ a, a ∈ s.desk.book.rounded ↔ a ∈ listed s.toFront ∧ ∃ j, s.desk.book.status j a.1 = .passed
  tries : s.desk.book.tries = (listed s.toFront).ncard ∧ s.desk.book.tries ≤ N.tries
/-- The desk of the game on ideal batches. -/
structure Desks (s : F.Home C C') (f : (F.setting C C').Func) (name : ℕ → Option F.Dg) (W : Desk F.rings) : Prop where
  (book : W.book = graft s.desk.book W.book) (marks : W.marks = s.desk.marks) (tested : W.tested = s.desk.tested)
  made : ∀ y, y ∈ W.book.made ↔ ∃ o rid B r, At s f name y.batch o rid B ∧ Born B o ∧ s.desk.book.requests[y.batch]? = some r ∧ r.New y.batch y
  started : ∀ a, a ∈ W.book.started ↔ ∃ o rid B, At s f name a.1 o rid B ∧ Born B o ∧ o.program = .attempts ∧ a.2 < o.size
  entered : ∀ a j, j ∈ W.book.entered a ↔ ∃ o rid B, At s f name a.1 o rid B ∧ o.program = .attempts ∧ a.2 < o.size ∧
    j ∈ p.signers o.crew ∧ (B.given j o.sends).isSome
  tries : W.book.tries = W.book.started.ncard
  key : ∀ h, W.named none = some h → s.desk.book.keyed ∧ (h 0).s₁ = s.named.s₁ ∧ (h 0).s₂ = s.named.s₂ ∧ (h 0).gamma = s.named.gamma
  /-- From the first pass that a signer takes, the named points are those of the first pass on the name. -/
  passed : ∀ n, ((∀ j, s.desk.book.status j n ≠ .passed) → W.named (some n) = none ∧ W.book.splits n = none) ∧
    ∀ o rid B g y j, At s f name n o rid B → B.first = some (g, y) → s.desk.book.status j n = .passed →
      (W.named none).isSome ∧ W.named (some n) = some (holds o s.named y) ∧ W.book.splits n = some (o.split y)
  lead : ∀ n o rid B (a : F.Index), At s f name n o rid B → (n, (a : ℕ)) ∈ W.book.rounded →
    ∀ i, W.lead (n, a) i = (Order.sumOfCells a B.named i / 2 ^ (p.r - 4) : ℕ)

/-! ## Secrets -/
/-- The vault against the true streams. -/
structure Secrets (key : Key) (s : F.Home C C') (f : (F.setting C C').Func) (name : ℕ → Option F.Dg) (W : Desk F.rings) (V : Vault p)
    (y : Name → p.Party → Vec 5 Fq) : Prop where
  nonces : ∀ n o rid B (a : F.Index), At s f name n o rid B → Born B o → o.Has .nonces a →
    V.nonces (n, a) = nonceOf C' o (f.streams B.req.prog rid) key.2.1 a
  kits : ∀ n o rid B (a : F.Index), At s f name n o rid B → Born B o → o.Has .kits a → V.kits (n, a) = kitOf C' o (f.streams B.req.prog rid) a
  cores : ∀ n o rid B (a : F.Index) b, At s f name n o rid B → Born B o → o.New a b →
    ∃ ω, BlockIs (V.cores ((n, a), b)) ω ∧ ∀ g, F.home g = b → ω g = firstWords C' o (f.streams B.req.prog rid) a g
  /-- Carried wires, also in a record that no signer has joined yet. -/
  carried : ∀ rid B o (a : F.Index) b z, f.records rid = some B → B.x = .inl o → o.Has .attempts a → o.carried a b = some z → (∃ i, p.slot i = b) →
    ∃ n' o' rid' B' y' ω, At s f name n' o' rid' B' ∧ B'.first = some (z.1, y') ∧ o'.New z.2.2 b ∧
      (∀ g, F.home g = b → ω g = wordsOf C' o' (f.streams B'.req.prog rid') B'.named z.2.2 g) ∧
      ∀ i, p.slot i = b → B.car .residue (a, i) = F.e.residues ω i ∧ ∀ k, B.car .bit (a, i, k) = F.bits.up (keptOf ω i k)
  tries : ∀ n o rid B (r : MoulinCores.Request p) (a : F.Index), At s f name n o rid B → Born B o → o.Has .attempts a → s.desk.book.requests[n]? = some r →
    let t := V.tries (n, a); let E := W.book.entered (n, a)
    t.plan = ⟨p.signers o.crew \ C, r.nonce a, (W.book.splits (r.nonce a).1).elim ⟨0, 0⟩ (· (r.nonce a).2), fun b => (r.blockAt n a b).1⟩ ∧
    t.dither = hiddenDither C' o (f.streams B.req.prog rid) a ∧ t.entered = E ∧
    image key.1.2 t.noise = ∑ j ∈ E, (B.priv j).elim 0 (· a) ∧ t.terms = ∑ j ∈ E, (B.terms (.terms a) j).elim 0 (·.2) ∧
    (∀ j ∈ E, (B.terms (.terms a) j).elim 0 (·.1) = (B.priv j).elim 0 (· a) + fun i =>
      ((∑ l with F.holder o.crew i l = j, number ((tot o (f.streams B.req.prog rid)).dither a l i) : ℕ) : Fq) * 16⁻¹)
  noise : ∀ a j, y a j = if j ∈ W.book.entered a then s.noise a j else 0
  /-- After the rounding the vault holds the values of the outputs. -/
  rounded : ∀ n o rid B (a : F.Index) x i, At s f name n o rid B → (n, (a : ℕ)) ∈ W.book.rounded →
    let value (k : Sort') (m : F.Made k) : Option (F.kind k).P := (B.outputs (f.streams B.req.prog rid) x rid k m).map (·.2)
    value .residue (true, a, i) = some ((V.tries (n, a)).point i) ∧
    ∀ b, value .bit (.inr (.inl (a, i, b))) = some (F.bits.up (F.rings.digitsOf (W.lead (n, a)) (V.tries (n, a)).arc (i, b)))

/-- The whole relation. -/
structure Rel (key : Key) (l : Left F C C' × Tab (ZV F C C')) (r : Right F C C' × Tab (ZV F C C')) : Prop where
  tables : l.2 = r.2
  front : r.1.1.toFront = l.1.1.toFront
  pub : ∀ k, l.1.1.desk.book.key = some k → k = key.pub
  sound : Sound X key.2.1 l.1.2 l.2
  copy : Sound X 0 r.1.1.func l.2
  twin : Twin key.2.1 l.1.2 r.1.1.func
  names : Names N l.1.1 l.1.2 r.1.1.name
  desks : Desks l.1.1 l.1.2 r.1.1.name r.1.2.1
  secrets : Secrets key l.1.1 l.1.2 r.1.1.name r.1.2.1 r.1.2.2.1 r.1.2.2.2
/-- The two sides agree on the move `x`. -/
def Agree (key : Key) (x : F.Turn (F.setting C C').Adv) : Prop := ∀ l r, Rel N X key l r →
  Coupled (fun a b => a.1 = b.1 ∧ Rel N X key a.2 b.2) 1 0 (hostLL N X key (.inl (.inr x)) l) (hostRL N X key (.inl (.inr x)) r)
end Over
open Over

/-- **Loose places.** Their masks serve them and their outputs alone, and the tags are sums over the elements of keys. -/
def ValuesLoose : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (o : F.Order)
  (s₁ : Vec 5 ℤ) h x named r, Given X → o.size ≤ F.most → let P := o.program' (X.layout o); Fair P s₁ h →
  (∀ t', Near P h.t t' → let h' := { h with t := t' }
    (∀ y, ¬ P.Loose y → P.run h' x named r y = P.run h x named r y) ∧
    (∀ k m u, k ≠ .low → k ≠ .high → o.out k m = some u → P.wire u.wire none h' (P.run h' x named r) = P.wire u.wire none h (P.run h x named r)) ∧
    ∀ y, P.Loose y → P.truth h' x (P.run h' x named r) y + ∑ U, (t' U).2 y = P.truth h x (P.run h x named r) y + ∑ U, (h.t U).2 y) ∧
  ∀ a v, o.Tags a v → o.depth ≤ r → let e := P.run h x named r
    P.truth h x e (.tagLow a v) + ∑ U, (h.t U).2 (.tagLow a v) =
      ∑ m, h.las .low (v, m) * ∑ i, F.sumLow m i * F.embQ (P.wire (o.coreWire a i) none h e) ∧
    P.truth h x e (.tagTop a v) + ∑ U, (h.t U).2 (.tagTop a v) =
      ∑ y : Place × Fin 4, ∑ m, h.las .high (o.bitSlot a y.1, v, m) * (F.sumTop m y * F.embE (P.wire (o.topWire a y.1 y.2) none h e))

/-- A family of moves on which the two sides agree. -/
def AgreeOn (S : ∀ {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}, F.Turn (F.setting C C').Adv → Prop) : Prop :=
  ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (key : Key)
    (x : F.Turn (F.setting C C').Adv), Given X → S x → Agree N X key x
def SimSmall : Prop := AgreeOn fun | .hash _ | .key .. | .draw _ | .fail .. | .start _ (.inr _) => True | _ => False
def SimStart : Prop := AgreeOn fun | .start _ (.inl _) => True | _ => False
def SimEnter : Prop := AgreeOn fun | .engine (.enter ..) => True | _ => False
def SimEngine : Prop := AgreeOn fun | .engine (.enter ..) => False | .engine _ => True | _ => False
def SimCollect : Prop := AgreeOn fun | .collect .. => True | _ => False
def SimLate : Prop := AgreeOn fun | .late .. => True | _ => False

/-- The relation holds at the start. -/
def SimFirst : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (key : Key),
  Rel N X key (({}, first fun _ => (default, 0)), fun _ => none) (firstRight, fun _ => none)
/-- Calls of `H` keep the relation. -/
def SimHash : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (key : Key)
  (z : Bytes) l r, Rel N X key l r → Coupled (fun a b => a.1 = b.1 ∧ Rel N X key a.2 b.2) 1 0
    (hostLL N X key (.inl (.inl z)) l) (hostRL N X key (.inl (.inl z)) r)

theorem stepSim_of (a : SimFirst) (h : SimHash) (b : SimSmall) (c : SimStart) (d : SimEnter) (e : SimEngine) (f : SimCollect) (g : SimLate) :
    StepSim := by
  intro p F C C' X N key G
  refine Sim.under (Rel := Rel N X key) (fun x l r R => ?_) (a p F C C' X N key)
  rcases x with (z | x) | u
  · exact h p F C C' X N key z l r R
  · rcases x with z | ⟨x, y⟩ | j | ⟨j, o | o⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
    · exact b p F C C' X N key _ G trivial l r R
    · exact b p F C C' X N key _ G trivial l r R
    · exact b p F C C' X N key _ G trivial l r R
    · exact c p F C C' X N key _ G trivial l r R
    · exact b p F C C' X N key _ G trivial l r R
    · exact f p F C C' X N key _ G trivial l r R
    · exact b p F C C' X N key _ G trivial l r R
    · exact g p F C C' X N key _ G trivial l r R
    · by_cases hz : ∃ j m x y, z = .enter j m x y
      · obtain ⟨j, m, x, y, rfl⟩ := hz; exact d p F C C' X N key _ G trivial l r R
      · refine e p F C C' X N key _ G ?_ l r R
        cases z <;> first | trivial | exact hz ⟨_, _, _, _, rfl⟩
  · have e₁ : hostLL N X key (.inr u) l = .pure ((l.1.1.desk.book.key, l.1.1.desk.book.signed), l) := PMF.pure_map ..
    have e₂ : hostRL N X key (.inr u) r = .pure ((r.1.2.1.book.key, r.1.2.1.book.signed), r) := PMF.pure_map ..
    rw [e₁, e₂]
    exact Coupled.pure ⟨by rw [R.desks.book]; rfl, R⟩

end MoulinCores.Run
