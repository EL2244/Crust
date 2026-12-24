import MoulinCores.Statement.Engine.Deployed
import MoulinCores.Statement.Engine.KeyedSecond
import MoulinCores.Statement.Engine.KeyedFirst

/-! # Serac on the engine as specified: one provision for all corrupt sets

A supply of `Engine/Specified` is stated in types that name the corrupt set `C` and the set `C⁺` of the proof. A *provision* holds the same public data in types
that name neither set: the hash, the streams under keys, the form of strings, the set-up and the function under seeds and keys for covers. It gives a supply for
each pair of sets, and its premises name no set. So the four bounds from the set-up on hold for one deployment, one provision and each corrupt set of at most
`f` holders. The four claims repeat `OnSpecified`, `OnKeys` and their companions of the first kind on the supply of a provision. One thing changes in the sums:
`kemRest` or `dealRest` plus the price `cost` of the provision stands for `kemError` or `dealError`.

**Limits.** The model and the limits are those of the four claims, but for the one on supplies. A reader of streams or strings gets a *sketch* of the program
and not the program. The premises on reading cover all sketches, also those that no request has. Programs may read in several ways, so the term for a clash of
two digests is always paid. The games still name both sets. The adversary names all points that `C⁺` can read, ideal pads join honest signers only, and toward
a corrupt holder a run takes the KEM key that the terms list. The price of the engine stands in sizes of the frame and the provision. The terms of the set-up, of
solvers and of finders, and the forger at the end, read the corrupt set. The claims have content only if some terms fit. `Witness/Engine/Provided` meets all
premises on one row of each kind, with readers of streams that ignore the sketch, and bounds the price there. No reader of streams that uses the sketch is written, and the
positions of the specification are not shown to be a function of it. The lengths of streams do not depend on the sketch, so each name pays for the longest
stream. No claim says that the rest of the honest code is the same under two pairs of sets. -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Circuits
open SeedEngine.Specified (Reach Hashing Streaming Intake Dealing leak dealtSimulator dealtCost)
open SeedEngine.Setup.Setting (Serves Hedging freshOpens freshSimulator unhedged wiredBound)
open SeedEngine.Keyed (Parts Counter expanded)
namespace Frame
variable {p : Profile} (F : Frame p)

/-! ## Plain types -/
/-- What a seed gives for the link and the check. -/
structure Side where
  (nu : p.Party → Fin F.sums → Fq) (coin : Bool → F.K.Λ) (nbit : p.Party → Fin F.sums → Fin 23 → Bit) (kbit : p.Party → Fin F.sums → Fin 43 → Bit)
  part : p.Party → Fin (parts F.deep) → F.K.Λ × F.K.Λ
  (level : (c : Ring) → Fin F.top → Fin 14 → (F.check c).Λ) (last : (c : Ring) → F.Position → (F.check c).Λ)
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance : Fintype F.Side := Fintype.ofEquiv _ (proxy_equiv% F.Side)
instance : Nonempty F.Side := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance Reply.fin : Fintype F.Reply := .ofSurjective (fun x : _ × _ × _ × _ × _ × _ × _ × _ × _ =>
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2⟩) fun _ => ⟨(_, _, _, _, _, _, _, _, _), rfl⟩
instance : Nonempty F.Reply := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
/-- An element of each check ring. -/
abbrev Ver := (c : Ring) → (F.check c).Λ
/-- The blinds of Verdict toward each holder. -/
abbrev Blinds := p.Party → (c : Ring) → Option (Option F.Position) → (F.check c).Λ
/-- The name of a key: the seed of a set, the key of a pair, or the key of a set for covers. -/
abbrev KeyName := Sets p.Party p.f ⊕ Sym2 p.Party ⊕ Finset p.Party
/-- The labels of the engine. -/
inductive Use
  | seed (rid : F.Dg) (U : Sets p.Party p.f) | join (rid : F.Dg) (j v : p.Party) | pad (r : ZMod (2 ^ 16)) (g : F.Dg) (a : Sym2 p.Party)
  | verdict (g : F.Dg) (v : p.Party) (a : Sym2 p.Party) | cover (r : ZMod (2 ^ 16)) (g : F.Dg) (B : Finset p.Party)
variable {F} in
/-- The values under a label. -/
@[reducible] def Use.Ans : F.Use → Type
  | seed .. => (F.Sources × F.Values) × F.Side × F.Blinds | join .. => F.Mac | pad .. => F.Reply | verdict .. => F.Ver
  | cover .. => (b : F.Bundle) → (F.carrier b).T
instance : (u : F.Use) → Fintype u.Ans | .seed .. | .join .. | .pad .. | .verdict .. | .cover .. => inferInstance
instance : (u : F.Use) → Nonempty u.Ans | .seed .. | .join .. | .pad .. | .verdict .. | .cover .. => inferInstance
/-- What a reader gets of a program: its outline, the rounds for tags after `depth`, the preparers and panels, the rings of Verdict, and for each place its
owner, its senders, its slot and the target of a private reply. It names no crew. A pool shows its signers only if the plan writes them into `layers`, which a
batch with no dealer leaves free. -/
structure Sketch extends F.Outline where
  (tail : ℕ) (preparers wide narrow : Finset p.Party) (rings : Option (Finset Ring))
  (owner target : F.Spot → Option p.Party) (senders : F.Spot → Finset p.Party) (slot : F.Spot → F.Position)

/-- `Hashing` and `Streaming`, in plain types. -/
structure Streamed where
  (Page No : Type) [page : Fintype Page] [page' : Nonempty Page] [no : Fintype No]
  first : Reach No
  join : first.Pages Page ≃ F.Tail
  (Fresh Beside : Type) [fresh : Fintype Fresh] [fresh' : Nonempty Fresh]
  (Key Other : Type) [key : Fintype Key] [key' : Nonempty Key] [other : Fintype Other]
  reach : F.Use ⊕ Other → Reach No
  Plain : F.Use ⊕ Other → Type
  [plain : ∀ l, Fintype (Plain l)] [plain' : ∀ l, Nonempty (Plain l)]
  read : F.Sketch → (u : F.Use) → (reach (.inl u)).Pages Page × Plain (.inl u) → u.Ans
  seeds : ∀ u, (reach (.inl u)).keys ≠ 0 → ∃ n U, u = .seed n U
  Shown : Type
  [shown' : Nonempty Shown]
  shown : F.Sketch → (u : F.Use) → (reach (.inl u)).Pages Page × Plain (.inl u) → Shown
attribute [instance] Streamed.page Streamed.page' Streamed.no Streamed.fresh Streamed.fresh' Streamed.key Streamed.key' Streamed.other Streamed.plain
  Streamed.plain' Streamed.shown'
namespace Streamed
variable {F} (S : F.Streamed)
/-- All labels: those of the engine, and those of other steps with the name of their key. -/
abbrev Label := F.Use ⊕ KeyName (p := p) × S.Other
/-- The answer of `F` under a label: keys of pages and a plain part. -/
abbrev Short (l : S.Label) : Type := (Fin (S.reach (l.map id Prod.snd)).keys → F.Dg) × S.Plain (l.map id Prod.snd)
/-- The stream under a label. -/
abbrev Long (l : F.Use ⊕ S.Other) : Type := (S.reach l).Pages S.Page × S.Plain l
/-- The label names a seed. -/
def OfSeed : S.Label → Prop | .inl (.seed ..) | .inr (.inl _, _) => True | _ => False
/-- `Form`, for names of set-ups in `D`. -/
structure Form (D : Type) where
  π : Parts (D × S.Label) fun z => S.Short z.2
  Y₀ : π.B → Type
  [fin : ∀ b, Fintype (Y₀ b)] [some : ∀ b, Nonempty (Y₀ b)]
  F₀ : S.Key → (b : π.B) → Y₀ b
  gen : (b : π.B) → Y₀ b → π.Z b
  long : π.B → Prop
  (Blk κ : Type) [blk : Fintype Blk] [blk' : Nonempty Blk] [key : Fintype κ] [key' : Nonempty κ]
  enc : κ → Equiv.Perm Blk
  counter : Counter {l // long l} (fun l => π.Z l) Blk
  (parts blocks : ℕ)
  seeds : ∀ z i, long (π.part z i) → S.OfSeed z.2
  count : ∀ z, π.count z ≤ parts
  len : ∀ l, counter.len l ≤ blocks
  plain : ∀ b, ¬ long b → expanded gen b = unif _
  cipher : ∀ l : {l // long l}, expanded gen l = (unif κ).map (counter.gen enc l)
attribute [instance] Form.fin Form.some Form.blk Form.blk' Form.key Form.key'
end Streamed
/-- `Supply`, in plain types. The corrupt set of `setup` is not read. A seed belongs to the holders outside its set. -/
structure Provision extends F.Streamed where
  split : F.Sketch → p.Party → ℕ → F.Str → List ((x : F.Spot) × (F.kind x.sort).V)
  fill : F.Sketch → p.Party → ℕ → F.Reply → F.Str → F.Str
  setup : Setup.Setting
  same : p.Party ↪ setup.H
  fits : setup.Terms → Prop
  all : ∀ τ, fits τ → setup.holders τ = univ.map same
  set : Sets p.Party p.f ⊕ F.family ↪ setup.S
  has : ∀ τ, fits τ → ∀ U, setup.members τ (set U) = (U.elim (fun U => U.valᶜ) Subtype.val : Finset p.Party).map same
  bytes : setup.K ≃ Key
  label : toStreamed.Label ↪ setup.X
  answer : ∀ l, setup.Out (label l) ≃ toStreamed.Short l
  form : toStreamed.Form setup.Dg
  beside : p.Party → setup.Dg → Beside

/-! ## A supply for a pair of sets -/
section Maps
variable {F} {C : Finset p.Party} {C' : Sets p.Party p.f}
def Use.of : (F.setting C C').Use → F.Use
  | .seed n U => .seed n U | .join n j v => .join n j v | .pad r g a => .pad r g a | .verdict g v a => .verdict g v a | .cover r g B => .cover r g B
variable (C C') in
def Side.at (y : F.Side) : (F.setting C C').Side :=
  ⟨fun j t => y.nu j t.2, y.coin, fun j t => y.nbit j t.2, fun j t => y.kbit j t.2, y.part, fun c i m => element c (y.level c i m),
    fun c s => element c (y.last c s)⟩
/-- The values under a label, in the engine's types. -/
def Use.value : (u : (F.setting C C').Use) → (Use.of u).Ans → Setting.Use.Ans _ u
  | .seed .., y => (y.1, y.2.1.at C C', fun j c t => element c (y.2.2 j c t)) | .join .., y => y | .pad .., y => y.at C C'
  | .verdict .., y => fun c => element c (y c) | .cover .., y => y
/-- An element of a check ring, under the plain name of this ring. -/
def unnamed : (c : Ring) → ((F.setting C C').ring c).Λ → (F.check c).Λ | .two, y | .odd _, y | .more _, y => y
def Reply.of (m : (F.setting C C').Msg) : F.Reply :=
  ⟨fun x => m (.prog x), fun j t i => m (.nbit j ⟨(), t⟩ i), fun b => m (.coin b), fun j t => m (.note j ⟨(), t⟩), fun j t i => m (.kbit j ⟨(), t⟩ i),
    fun j i => m (.part j i), fun c i n => unnamed c (m (.level c i n)), fun c s => unnamed c (m (.opened c s)), fun b => m (.bundle b)⟩
def Sketch.of (P : (F.setting C C').Program) : F.Sketch :=
  ⟨⟨P.round, P.depth, P.dealers, P.layers, P.blocks, P.bundle⟩, P.tail, P.preparers, P.wide, P.narrow, P.rings, fun x => P.owner (.prog x), P.target,
    fun x => P.senders (.prog x), P.maskSlot⟩
namespace Streamed
variable (C C') (S : F.Streamed)
@[reducible] def hash : Hashing (F.setting C C') := { Page := S.Page, No := S.No, first := S.first, join := S.join, Fresh := S.Fresh, Beside := S.Beside }
@[reducible] def streams : Streaming (S.hash C C') where
  Key := S.Key
  Other := S.Other
  reach l := S.reach (l.map Use.of id)
  Plain l := S.Plain (l.map Use.of id)
  read P u t := Use.value u (S.read (.of P) (.of u) t)
  seeds u h := by obtain ⟨n, U, e⟩ := S.seeds _ h; cases u <;> cases e; exact ⟨_, _, rfl⟩
  Shown := S.Shown
  shown P u := S.shown (.of P) (.of u)
variable {C C' S}
/-- A label under its plain name, with its answers. -/
def Label.of : (S.streams C C').short.Label ↪ S.Label :=
  ⟨Sum.map Use.of id, Sum.map_injective.2 ⟨by rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> cases h <;> rfl, injective_id⟩⟩
@[inherit_doc Label.of] def Short.at : (l : (S.streams C C').short.Label) → S.Short (Label.of l) ≃ (S.streams C C').short.Ans l | .inl _ | .inr _ => .refl _
variable (C C') in
def Form.at {P : Setup.Setting} (L : S.Form P.Dg) : Specified.Form (S.streams C C') P :=
  { L with
    π := { L.π with
      count z := L.π.count (z.1, Label.of z.2)
      part z := L.π.part (z.1, Label.of z.2)
      apart := fun ⟨(_, _), _⟩ ⟨(_, _), _⟩ h => by
        obtain ⟨e, i⟩ := Sigma.mk.inj (L.π.apart (a₁ := ⟨_, _⟩) (a₂ := ⟨_, _⟩) h)
        obtain ⟨rfl, e⟩ := Prod.mk.inj e
        cases Label.of.injective e; cases i; rfl
      join z := (L.π.join (z.1, Label.of z.2)).trans (Short.at z.2) }
    seeds z i h := by
      have := L.seeds _ i h
      rcases z with ⟨_, (_ | _ | _ | _ | _) | ⟨_ | _, _⟩⟩ <;> first | exact ⟨_, rfl⟩ | exact this.elim
    count _ := L.count _ }
end Streamed
namespace Provision
variable (V : F.Provision) (C C') (O : Finset V.setup.H)
/-- The set-up in which the holders in `C` are corrupt, and the parties in `O` that are no holders. -/
@[reducible] def setupAt : Setup.Setting := { V.setup with corrupt := C.map V.same ∪ (O \ univ.map V.same) }
/-- **The supply for `C` and `C⁺`.** -/
def supply : F.Supply C C' where
  hash := V.hash C C'
  streams := V.streams C C'
  intake := ⟨fun P => V.split (.of P), fun P j r m => V.fill (.of P) j r (.of m)⟩
  setup := V.setupAt C O
  serves := {
    same := V.same
    corrupt := fun j => by simp
    fits := V.fits
    all := V.all
    set := V.set
    has := fun τ h U => (V.has τ h U).trans (congrArg (Finset.map V.same) (Finset.ext fun j => by
      rw [mem_filter, and_iff_right (mem_univ j)]
      rcases U with U | B
      exacts [mem_compl, (and_iff_left B.2).symm]))
    key := V.bytes
    label := Streamed.Label.of.trans V.label
    answer l := (V.answer (Streamed.Label.of l)).trans (Streamed.Short.at l) }
  form := Streamed.Form.at C C' (P := V.setupAt C O) V.form
  beside := V.beside
variable {V}
/-- The KEM with `F` under pair keys. -/
def wiringAt (W : V.setup.Wiring) : (V.supply C C' O).setup.Wiring where
  κ := W.κ
  ek := W.ek
  F k
    | (n, a, .inl (.key U)) => W.F k (n, a, .inl (.key U)) | (n, a, .inl (.send U i l)) => W.F k (n, a, .inl (.send U i l))
    | (n, a, .inl (.echo i l h)) => W.F k (n, a, .inl (.echo i l h)) | (n, a, .inr y) => W.F k (n, a, .inr y)
/-- Its seeds, coins and fresh bytes. -/
def hedgingAt {W : V.setup.Wiring} (D : Hedging W) : Hedging (wiringAt C C' O W) := { D with }
/-- The dealer. -/
def dealingAt (D : Dealing V.setup) : Dealing (V.supply C C' O).setup := { D with }

/-! ## The keys after the message -/
variable (V) in
/-- `Supply.Layer`, in plain types. -/
structure Layer where
  (Key : Type) [key : Fintype Key] [key' : Nonempty Key]
  label : V.Other
  cut : V.Long (.inr label) → Key
attribute [instance] Layer.key Layer.key'
variable (V) in
/-- `Keyed.Later`, in plain types. -/
structure Second extends V.Layer where
  release : F.Dg ↪ V.Other
  pieces : (d : F.Dg) → V.Long (.inr (release d)) → F.rings.Secrets
  pad : Key → (z : Keyed.Pad p (F.Dg × p.Crew)) → z.Val F.rings
  (digest name : Keyed.Title F.Dg → F.Dg)
variable (V) in
/-- `First.Keyed.Later`, in plain types. -/
structure First extends V.Layer where
  pad : Key → (z : Run.First.Keyed.Pad p F.Dg) → z.Val F.rings
  digest : Run.First.Keyed.Title F.rings F.Dg → F.Dg
def Layer.at (L : V.Layer) : (V.supply C C' O).Layer := { Key := L.Key, label := L.label, cut := L.cut }
def Second.at (L : V.Second) : Keyed.Later (V.supply C C' O) := ⟨L.toLayer.at C C' O, L.release, L.pieces, L.pad, L.digest, L.name⟩
def First.at (L : V.First) : Run.First.Keyed.Later (V.supply C C' O) := ⟨L.toLayer.at C C' O, L.pad, L.digest⟩
end Provision
end Maps

/-! ## The premises and the price -/
namespace Provision
variable {F} (V : F.Provision)
/-- The premises of `Supply.Ok`, for the plans of a deployment. They name no corrupt set. -/
structure Ok (D : F.Deployment) (z : Specified.Sizes) : Prop where
  setup : V.setup.Ok
  sizes : z.link = 1 ∧ z.apart = 1 ∧ 0 ≤ z.δ
  reads : ∀ s u, statDist ((unif (V.Long (.inl u))).map (V.read s u)) (unif u.Ans) ≤ z.δ
  timed : ∀ s u, leak (V.read s u) (V.shown s u) ≤ z.δ
  enough : ∃ short : Finset F.Tail, (#short : ℝ) ≤ z.η * Fintype.card F.Tail ∧ ∀ o : F.Order, o.size ≤ F.most → ∀ t ∉ short,
    (∀ r u, (D.plan o).coins r (u, t) = (D.plan o).coins r (0, t)) ∧ ∀ b u, (D.plan o).expand b (u, t) = (D.plan o).expand b (0, t)
  most : ∀ l, (V.reach l).keys ≤ z.most
variable {V} in
/-- A uniform stream gives a uniform layer key. -/
def Layer.Ok (L : V.Layer) : Prop := (unif _).map L.cut = unif L.Key
variable {V} in
/-- It also gives pieces within `δ` of uniform. -/
def Second.Ok (L : V.Second) (δ : ℝ) : Prop := L.toLayer.Ok ∧ ∀ d, statDist ((unif _).map (L.pieces d)) (unif _) ≤ δ
/-- A bound on `Supply.cost`, in sizes of the frame and the provision: `ε_run` with one more call of `H'` for each move, refused strings under one seed, all pairs and all keys for covers, a clash of
digests, streams that run out, fresh bytes, equal keys of pages, and the squares of the blocks. -/
def cost (z : Specified.Sizes) (u m n b : ℕ) : ℝ :=
  let calls : ℕ := u + m + (2 + (p.N + 1) * parts F.deep) * m
  F.error z.k (u + m) m b + (1 + p.N.choose 2 * (p.N + 1) + #F.family : ℕ) * m * z.δ + calls ^ 2 / Fintype.card F.Dg + 2 * calls * z.η +
    m * (u + m) / Fintype.card V.Fresh + 6 * ((1 + V.first.keys + 3 * z.most * p.N.choose p.f) * (u + 3 * m) : ℕ) ^ 2 / Fintype.card F.Dg +
    V.form.parts * n * (V.form.blocks * (V.form.blocks - 1) / 2 / Fintype.card V.form.Blk)
end Provision
namespace Supply
variable {F} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C') (n : ℕ)
/-- `kemError` less the price of the engine: the terms of the set-up on a KEM, its fresh bytes, and the terms for `F` and the cipher. -/
def kemRest {W : K.setup.Wiring} (D : Hedging W) (G : Prog (K.Port (K.Wired D)) (Port.Ans (Wired.Ans K D)) Prop) (q q' : ℕ) : ℝ :=
  wiredBound (unhedged D (K.overKem X D G)) q + (q' + Fintype.card K.setup.Id) * Fintype.card K.setup.Id / Fintype.card D.Fresh + K.kemTerms X n D G
/-- `dealError` less the price of the engine. -/
def dealRest (D : Dealing K.setup) (G : Prog (K.Port D.Post) (Port.Ans Dealing.Post.Ans) Prop) (d q : ℕ) : ℝ := K.dealTerms X n D G d + dealtCost D d q
end Supply
end Frame
open Frame Frame.Supply Frame.Provision

/-- **A sketch reads neither set.** -/
def SketchPlain : Prop := ∀ (p : Profile) (F : Frame p) (L : F.Plan) (o : F.Order) (C₁ C₂ : Finset p.Party) (C₁' C₂' : Sets p.Party p.f),
  Sketch.of (o.program' (L.at C₁ C₁')) = Sketch.of (o.program' (L.at C₂ C₂'))
/-- **A provision in bounds serves each pair of sets,** beside any corrupt parties `O` of the set-up that are no holders. Its price bounds that of each supply,
and it is the price at `C = ∅`. -/
def Provides : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (V : F.Provision) (z : Specified.Sizes), V.Ok D z →
  ∀ (C : Finset p.Party) (C' : Sets p.Party p.f) (O : Finset V.setup.H), let K := V.supply C C' O; let X := D.rules C C'
    K.Ok X z ∧ (∀ u m n b, K.cost X z u m n b ≤ V.cost z u m n b ∧ (C = ∅ → K.cost X z u m n b = V.cost z u m n b)) ∧
      (∀ (L : V.Second) δ, L.Ok δ → (L.at C C' O).Ok δ) ∧
      ∀ L : V.First, L.toLayer.Ok → (unif _).map (L.at C C' O).cut = unif (L.at C C' O).Key
/-- **`OnSpecified` for one deployment and one provision.** It holds for each corrupt set `C` of at most `f` holders, with `C⁺` from `widen`, on each KEM and each
dealer for its set-up. -/
def ProvidedSecond : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (V : F.Provision) (N : Counts) (d : Chains) (z : Specified.Sizes) (ε a : ℝ),
  d.Serve p N → D.Ok z.k → V.Ok D z → F.rings.Ok ε →
  ∀ (C : Finset p.Party) (C' : Sets p.Party p.f) (O : Finset V.setup.H) (h h' u m n b : ℕ), #C ≤ p.f → C'.1 = widen p C →
  let K := V.supply C C' O; let X := D.rules C C'; let m' := F.perMove * m
  let ends (A : Adversary p (Bytes × Sig)) := joinedBound p N a ((h' + m') * ε) (endTerm C N A (h + 4 * m + 4 * m') (2 * m'))
  let counted (A : Adversary p (Bytes × Sig)) := ∀ k, Law.Calls (fun _ => true) (forger N C A k) (h + 4 * m + 12 * m')
  (∀ (W : V.setup.Wiring) (E₀ : Hedging W), let E := hedgingAt C C' O E₀
    ∀ (P : Opened → K.Player (K.Wired E) (Wired.Ans K E) (Bytes × Sig)) (q q' : ℕ),
    (∀ w, Supply.Calls (P w) h h' u m n b ∧ Supply.Sends (P w) (fun | .inl (.inl (.hash _)) => true | _ => false) q ∧
      Supply.Sends (P w) (fun | .inl (.inr _) => true | _ => false) q') →
    let G := Frame.playShown d.draw N (K.ports _ _) P; let A := K.adversary X N (freshOpens E) (freshSimulator E) P
    K.onKem X E G ≤ K.kemRest X n E G q q' + V.cost z u m n b + ends A ∧ counted A) ∧
  ∀ (E₀ : Dealing V.setup), let E := dealingAt C C' O E₀
    ∀ (P : Opened → K.Player E.Post Dealing.Post.Ans (Bytes × Sig)) (e q : ℕ),
    (∀ w, Supply.Calls (P w) h h' u m n b ∧ Supply.Sends (P w) (Sum.elim Dealing.Post.deals fun _ => false) e ∧
      Supply.Sends (P w) (Sum.elim Dealing.Post.hashes fun _ => false) q) →
    let G := Frame.playShown d.draw N (K.ports _ _) P; let A := K.adversary X N Dealing.Post.opens (dealtSimulator E) P
    K.onDeal X E G ≤ K.dealRest X n E G e q + V.cost z u m n b + ends A ∧ counted A
/-- **`OnKeys` for one deployment, one provision and one form of the keys after the message,** in the same way. -/
def ProvidedKeys : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (V : F.Provision) (L₀ : V.Second) (N : Counts) (d : Chains) (z : Specified.Sizes)
  (ε δ a : ℝ), d.Serve p N → D.Ok z.k → V.Ok D z → F.rings.Ok ε → L₀.Ok δ →
  ∀ (C : Finset p.Party) (C' : Sets p.Party p.f) (O : Finset V.setup.H) (h h' u m n b c r : ℕ), #C ≤ p.f → C'.1 = widen p C →
  let K := V.supply C C' O; let X := D.rules C C'; let L := L₀.at C C' O
  let m' := F.perMove * m; let m₁ := m + Keyed.reads p c r; let n₁ := n + Keyed.reads p c r
  let ends (A : Adversary p (Bytes × Sig)) := joinedBound p N a ((h' + m') * ε) (endTerm C N A (h + 4 * m + 4 * m') (2 * m'))
  let counted (A : Adversary p (Bytes × Sig)) := ∀ k, Law.Calls (fun _ => true) (forger N C A k) (h + 4 * m + 12 * m')
  (∀ (W : V.setup.Wiring) (E₀ : Hedging W), let E := hedgingAt C C' O E₀
    ∀ (P : Opened → Keyed.Player K (K.Wired E) (Wired.Ans K E) (Bytes × Sig)) (q q' : ℕ),
    (∀ w, Keyed.Calls (P w) h h' u m n b c r ∧ Keyed.Sends (P w) (fun | .inl (.inl (.hash _)) => true | _ => false) q ∧
      Keyed.Sends (P w) (fun | .inl (.inr _) => true | _ => false) q') →
    let G := Keyed.game L d.draw N P; let A := Keyed.forging X L N (freshOpens E) (freshSimulator E) P
    K.onKem X E G ≤ K.kemRest X n₁ E G q q' + V.cost z u m₁ n₁ b + Keyed.error X L d.draw N (freshOpens E) (freshSimulator E) P r δ + ends A ∧ counted A) ∧
  ∀ (E₀ : Dealing V.setup), let E := dealingAt C C' O E₀
    ∀ (P : Opened → Keyed.Player K E.Post Dealing.Post.Ans (Bytes × Sig)) (e q : ℕ),
    (∀ w, Keyed.Calls (P w) h h' u m n b c r ∧ Keyed.Sends (P w) (Sum.elim Dealing.Post.deals fun _ => false) e ∧
      Keyed.Sends (P w) (Sum.elim Dealing.Post.hashes fun _ => false) q) →
    let G := Keyed.game L d.draw N P; let A := Keyed.forging X L N Dealing.Post.opens (dealtSimulator E) P
    K.onDeal X E G ≤ K.dealRest X n₁ E G e q + V.cost z u m₁ n₁ b + Keyed.error X L d.draw N Dealing.Post.opens (dealtSimulator E) P r δ + ends A ∧ counted A

namespace First
/-- **`First.OnSpecified` for one deployment and one provision,** in the same way. -/
def Provided : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (D : F.Deployment) (V : F.Provision) (N : Counts) (d : Chains)
  (z : Specified.Sizes) (ε a : ℝ), d.Serve p N → D.Ok z.k → F.tagged → (∀ c, panel c ⊆ F.preparers c) → V.Ok D z → MoulinCores.Wire.First.Ok F.rings panel ε →
  ∀ (C : Finset p.Party) (C' : Sets p.Party p.f) (O : Finset V.setup.H) (h h' u m n b : ℕ), #C ≤ p.f → C'.1 = widen p C →
  let K := V.supply C C' O; let X := D.rules C C'; let m' := F.perMove * m
  let ends (A : Adversary p (Bytes × Sig)) := joinedBound p N a ((h' + 4 * m') * ε) (endTerm C N A (h + 4 * m + 4 * m') m')
  let counted (A : Adversary p (Bytes × Sig)) := ∀ k, Law.Calls (fun _ => true) (forger N C A k) (h + 4 * m + 8 * m')
  (∀ (W : V.setup.Wiring) (E₀ : Hedging W), let E := hedgingAt C C' O E₀
    ∀ (P : Opened → Supplied.Caller K (K.Wired E) (Wired.Ans K E) (Bytes × Sig)) (q q' : ℕ),
    (∀ w, Supplied.Calls (P w) h h' u m n b ∧ Supplied.Sends (P w) (fun | .inl (.inl (.hash _)) => true | _ => false) q ∧
      Supplied.Sends (P w) (fun | .inl (.inr _) => true | _ => false) q') →
    let G := play panel N d.draw (Supplied.ports K _ _) opened P; let A := Supplied.forging panel K X N (freshOpens E) (freshSimulator E) P
    K.onKem X E G ≤ K.kemRest X n E G q q' + V.cost z u m n b + ends A ∧ counted A) ∧
  ∀ (E₀ : Dealing V.setup), let E := dealingAt C C' O E₀
    ∀ (P : Opened → Supplied.Caller K E.Post Dealing.Post.Ans (Bytes × Sig)) (e q : ℕ),
    (∀ w, Supplied.Calls (P w) h h' u m n b ∧ Supplied.Sends (P w) (Sum.elim Dealing.Post.deals fun _ => false) e ∧
      Supplied.Sends (P w) (Sum.elim Dealing.Post.hashes fun _ => false) q) →
    let G := play panel N d.draw (Supplied.ports K _ _) opened P; let A := Supplied.forging panel K X N Dealing.Post.opens (dealtSimulator E) P
    K.onDeal X E G ≤ K.dealRest X n E G e q + V.cost z u m n b + ends A ∧ counted A
/-- **`First.OnKeys` for one deployment, one provision and one form of the keys,** in the same way. -/
def ProvidedKeys : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (D : F.Deployment) (V : F.Provision) (L₀ : V.First) (N : Counts)
  (d : Chains) (z : Specified.Sizes) (ε a : ℝ), d.Serve p N → D.Ok z.k → F.tagged → (∀ c, panel c ⊆ F.preparers c) → V.Ok D z →
  MoulinCores.Wire.First.Ok F.rings panel ε → L₀.toLayer.Ok →
  ∀ (C : Finset p.Party) (C' : Sets p.Party p.f) (O : Finset V.setup.H) (h h' u m n b c : ℕ), #C ≤ p.f → C'.1 = widen p C →
  let K := V.supply C C' O; let X := D.rules C C'; let L := L₀.at C C' O
  let m' := F.perMove * m; let m₁ := m + c * p.N; let n₁ := n + c * p.N
  let ends (A : Adversary p (Bytes × Sig)) := joinedBound p N a ((h' + 4 * m') * ε) (endTerm C N A (h + 4 * m + 4 * m') m')
  let counted (A : Adversary p (Bytes × Sig)) := ∀ k, Law.Calls (fun _ => true) (forger N C A k) (h + 4 * m + 8 * m')
  (∀ (W : V.setup.Wiring) (E₀ : Hedging W), let E := hedgingAt C C' O E₀
    ∀ (P : Opened → Keyed.Caller K (K.Wired E) (Wired.Ans K E) (Bytes × Sig)) (q q' : ℕ),
    (∀ w, Keyed.Calls (P w) h h' u m n b c ∧ Keyed.Sends (P w) (fun | .inl (.inl (.hash _)) => true | _ => false) q ∧
      Keyed.Sends (P w) (fun | .inl (.inr _) => true | _ => false) q') →
    let G := Keyed.game panel L d.draw N opened P; let A := Keyed.forging panel X L N (freshOpens E) (freshSimulator E) P
    K.onKem X E G ≤ K.kemRest X n₁ E G q q' + V.cost z u m₁ n₁ b + Keyed.error panel X L d.draw N opened (freshOpens E) (freshSimulator E) P + ends A ∧
      counted A) ∧
  ∀ (E₀ : Dealing V.setup), let E := dealingAt C C' O E₀
    ∀ (P : Opened → Keyed.Caller K E.Post Dealing.Post.Ans (Bytes × Sig)) (e q : ℕ),
    (∀ w, Keyed.Calls (P w) h h' u m n b c ∧ Keyed.Sends (P w) (Sum.elim Dealing.Post.deals fun _ => false) e ∧
      Keyed.Sends (P w) (Sum.elim Dealing.Post.hashes fun _ => false) q) →
    let G := Keyed.game panel L d.draw N opened P; let A := Keyed.forging panel X L N Dealing.Post.opens (dealtSimulator E) P
    K.onDeal X E G ≤ K.dealRest X n₁ E G e q + V.cost z u m₁ n₁ b + Keyed.error panel X L d.draw N opened Dealing.Post.opens (dealtSimulator E) P + ends A ∧
      counted A
end First

end MoulinCores.Run
