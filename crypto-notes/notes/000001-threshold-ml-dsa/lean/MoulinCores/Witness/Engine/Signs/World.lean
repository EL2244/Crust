import MoulinCores.Statement.Engine.KeyedFirst
import MoulinCores.Statement.Engine.KeyedSecond
import MoulinCores.Witness.Engine.Runs.Post
import SeedEngine.Specified.Witness.PassesDealt
import SeedEngine.Specified.Witness.PassesFresh

/-! # Signing runs on the engine as specified: set-up, hash and strings

No party is corrupt. This file holds the honest set-up, the premises on a supply that let a run reach chosen values, and a host for the calls of
honest code under fixed functions. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Specified.Witness
open SeedEngine.Setup.Setting (Hedging)
open SeedEngine.Proof.Honest (Hits entryAt msgOf more gotOf)
open SeedEngine.Keyed.Proof (Inv)
open Frame.Supply (Port Post Wired)

/-! ## One batch on strings, for any program -/
section Strings
variable {G : Setting} [G.Chosen] (P : G.Program) (ga : G.Replies → (G.H → G.Sent) → G.Msg) (wr : ℕ → G.Msg → G.Str)
  (wrap : G.H → ℕ → G.Msg → G.Str) (n : ℕ) (y : G.Entry)
/-- The rounds of `Post.rounds`, where party `j` gets the string `wrap j r m` for the sums `m` of round `r`. -/
def rounds : ℕ → ℕ → G.Dg → (G.H → G.Sent) → G.Replies → Prog G.Call (Call.Ans G) (G.Dg × G.Replies × (G.H → G.Sent))
  | 0, _, g, o, a => pure (g, a, o)
  | k + 1, l, g, o, a => do
    let m := ga (P.pub (P.before (l + 1) a)) o
    let d : G.Dg × G.Coins × G.Tail ← call (Call.hash (.chain (l + 1) g (wr (l + 1) (P.keep (l + 1) m))))
    let o' ← Post.toAll P .stop fun j => call (Call.reply j n (wrap j (l + 1) m) y)
    rounds k (l + 1) d.1 o' fun x => if P.round x = l + 1 then m (.prog x) else a x
/-- The batch from the reply to Join on. It gives the last digest and all replies, the private ones among them. -/
def post (rid : G.Dg) (mac : G.H → G.H → G.Mac) : Prog G.Call (Call.Ans G) (G.Dg × G.Replies) := do
  let o ← Post.toAll P .stop fun v => call (Call.join v n (∑ j ∈ P.targets.erase v, mac j v) fun _ => y)
  let r ← rounds P ga wr wrap n y P.last 0 rid o 0
  let _ ← Post.toAll P () fun w => call (Call.verdict w n (∑ j, (r.2.2 j).toward w))
  pure (r.1, r.2.1)
end Strings
/-- All targets pass, over each host that acts as the parties on strings do, if the coins meet no node on the digests of the run. -/
def Posts : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (I : Intake G) (N : G.Matching) (p : G.Plan) (wrap : G.H → ℕ → G.Msg → G.Str) (hid : G.Table)
  (ν : G.H → G.Dg) (hash : (z : G.Hash) → Hash.Ans G z) (σ : Type) (H : (c : G.Call) → σ → PMF (Call.Ans G c × σ)) (abs : σ → G.Real) (J : σ → Prop)
  (s : σ) (n : ℕ) (y : G.Entry) (rid : G.Dg) (mac : G.H → G.H → G.Mac) (Z : ℕ → G.Dg → G.Replies → Prop),
  G.corrupt = ∅ → G.Ok → p.prog.Good N X → p.Fits X → Wraps p wrap I → Acts X I H abs J p.prog hash → J s →
  (abs s).table p.prog = hid.mix p.known → (∀ rid a j k, entryAt p hid rid a j k = y) → (∀ a, ¬ p.Refused ((hid.mix p.known).src rid) a) →
  (∀ r g e a, Z r g a → ¬ Hits p.prog (r + 1) (p.prog.coins (r + 1) (hash (.chain (r + 1) g e)).2)) →
  (∀ v a o (z : G.H → ℕ → G.K.Λ) e, v.rid = rid → (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) →
    Z v.len v.now a → Z (v.len + 1) (hash (.chain (v.len + 1) v.now e)).1 (more p v a o)) → Z 0 rid 0 →
  (∀ j ∈ p.prog.targets, ∀ w ∈ p.prog.targets, w ≠ j → mac j w = (hid.mix p.known).join rid j w) →
  (∀ j ∈ p.prog.targets, (abs s).runs j n = .joining (p.live ν j ⟨rid, []⟩)) →
  ∀ r ∈ (lawWith H (post p.prog p.gather p.write wrap n y rid mac) s).support, J r.2 ∧ Post.Same (abs s) (abs r.2) ∧ Z p.prog.last r.1.1 r.1.2 ∧
    ∃ v : G.View, v.rid = rid ∧ let out (j : G.H) := Live.result { p.live ν j v with got := gotOf p r.1.2 j } (hid.mix p.known) j
      p.Passed ((hid.mix p.known).src rid) rid r.1.2 (fun j => some (out j)) ∧
      ∀ j ∈ p.prog.targets, (abs r.2).runs j n = .passed rid (out j) ∧ (out j).digest = r.1.1 ∧ (abs r.2).joined j n = some (p.prog, rid)

variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (K : F.Supply ∅ C') (X : F.Rules ∅ C') {B : Type} {RB : B → Type}

/-! ## The set-up -/
/-- The messages of an honest deal, and of an honest run of Algorithm 6. -/
def dealing (D : Dealing K.setup) (τ : K.setup.Terms) (run : K.setup.H → K.setup.Id) : Prog D.Post Dealing.Post.Ans Unit := (fun _ => ()) <$> dealOut D τ run
@[inherit_doc dealing] def relaying {W : K.setup.Wiring} (D : Hedging W) (τ : K.setup.Terms) (run : K.setup.H → K.setup.Id) :
    Prog (K.Wired D) (Wired.Ans K D) Unit :=
  (Setup.Witness.Passing.sending τ run (D.enc (D.gen (Classical.arbitrary _)).1 (Classical.arbitrary _)).1).via fun c => .ask (.inl c) .ret
/-- A bound on the chance that an honest run of Algorithm 6 fails. -/
def loss {W : K.setup.Wiring} (D : Hedging W) : ℝ :=
  Fintype.card K.setup.Slot * W.κ.failure + Fintype.card K.setup.Id * Fintype.card K.setup.Id / Fintype.card D.Fresh
/-- The messages `pre`, and the admissions of all holders. -/
def opening (pre : Prog B RB Unit) (run : K.setup.H → K.setup.Id) : Prog (K.Post B) (fun z => z.port.Ans RB) Unit := do
  pre.via fun c => call (R := fun z : K.Post B => z.port.Ans RB) (.setup (.inl c))
  (univ : Finset p.Party).toList.forM fun j => call (R := fun z : K.Post B => z.port.Ans RB) (.admit j (run (K.serves.same j)))

/-! ## Premises on the supply -/
/-- Under each name of a set-up and all seeds, some three names of batches have keys of pages that all differ. -/
def Apart : Prop := ∀ (n : K.setup.Dg) (κ : Sets p.Party p.f → K.streams.Key), ∃ rid : Fin 3 ↪ F.Dg,
  Injective fun y : (i : Fin 3) × (U : Sets p.Party p.f) × Fin (K.streams.reach (.inl (.seed (rid i) U))).keys =>
    (K.form.fn n (κ y.2.1) (.inl (.seed (rid y.1) y.2.1))).1 y.2.2
/-- Pages alone give each value under a seed, whatever the plain part is. This fits the form with Keccak and not the form with a cipher. -/
def Onto : Prop := ∀ P rid U plain, Surjective fun pages => K.streams.read P (.seed rid U) (pages, plain)
/-- Strings read as they were written, under each program and with entries at the places of all rounds, where a string of the specification holds the places of
one round. A party completes its string to the common one, and finds in it each of its private replies of the round once. -/
def Strings (write : ℕ → (F.setting ∅ C').Msg → F.Str) (wrap : (F.setting ∅ C').Program → p.Party → ℕ → (F.setting ∅ C').Msg → F.Str) : Prop :=
  (∀ P r m, X.read P r (write r m) = some m) ∧ ∀ (P : (F.setting ∅ C').Program) j r m,
    (∀ sent, (∀ x, P.when x = r → P.owner x = some j → P.keep r m x = sent x) → K.intake.fill P j r sent (wrap P j r m) = write r (P.keep r m)) ∧
    ((K.intake.split P j r (wrap P j r m)).map Sigma.fst).Nodup ∧
    ∀ y, y ∈ K.intake.split P j r (wrap P j r m) ↔ P.round y.1 = r ∧ P.target y.1 = some j ∧ y.2 = m (.prog y.1)

/-! ## A host under fixed functions -/
/-- A call of the engine, as honest code makes it. -/
def raise : (c : (F.setting ∅ C').Call) → Prog (K.Port B) (Port.Ans RB) c.Ans
  | .draw i => call (R := Port.Ans RB) (.draw i)
  | c => K.run c
/-- A host for the calls of a game, with `g` for the engine's hash and `val` for the answers under all keys. An event that is possible beside this host has a
positive `chance`. After the set-up the host acts as the honest parties do. -/
structure Hosted (chance : Prog (K.Port B) (Port.Ans RB) Prop → ℝ) (pre : Prog B RB Unit) (run : K.setup.H → K.setup.Id)
    (g : (z : K.hash.Raw) → K.hash.Ans z) (val : K.streams.short.Streams) where
  σ : Type
  host : (c : K.Port B) → σ → PMF (c.Ans RB × σ)
  (first : σ) (at' : (F.setting ∅ C').Real → σ) (idle : (F.setting ∅ C').Table) (beside : p.Party → K.hash.Beside)
  pos : ∀ A, (∃ u, (True, u) ∈ (lawWith host A first).support) → 0 < chance A
  opens : ((), at' { Real.first idle with known := some fun _ => idle }) ∈
    (lawWith host ((opening K pre run).via fun z : K.Post B => call (R := Port.Ans RB) z.port) first).support
  acts : ∀ c x, Inv X.profile x ∧ x.known.isSome →
    lawWith host (raise K c) (at' x) = (parties' X.profile K.intake g val beside c x).map fun r => (r.1, at' r.2)
  hash : ∀ w x, host (.top (.inr (.hash w))) (at' x) = .pure (g w, at' x)
  stream : ∀ j a y x, lawWith host (K.read j a y) (at' x) =
    .pure (if Has (G := F.setting ∅ C') j a then some (K.streams.lengthened (book g) (.inr (a, y)) (val (.inr (a, y)))) else none, at' x)
/-- The answers under seeds come from one name and one key for each seed. -/
def Seeded (val : K.streams.short.Streams) : Prop := ∃ (n : K.setup.Dg) (κ : Sets p.Party p.f → K.streams.Key),
  ∀ U l, K.streams.short.keyOf l = .inl U → val l = K.form.fn n (κ U) l
/-- The set-up can end with keys on which all holders agree, and then a host exists for each function in place of the engine's hash. -/
def Grounded (chance : Prog (K.Port B) (Port.Ans RB) Prop → ℝ) (pre : Prog B RB Unit) (run : K.setup.H → K.setup.Id) : Prop :=
  ∃ val, Seeded K val ∧ ∀ g, Nonempty (Hosted K X chance pre run g val)
/-- An honest deal ends so, and an honest run on a KEM does if the bound `loss` is under 1. -/
def Staged : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C') τ run, Nonempty p.Party →
  K.setup.Ok → K.serves.fits τ → Injective run → (∀ D : Dealing K.setup, Grounded K X (K.onDeal X D) (dealing K D τ run) run) ∧
    ∀ (W : K.setup.Wiring) (D : Hedging W), loss K D < 1 → Grounded K X (K.onKem X D) (relaying K D τ run) run
/-- Three names can be found, and then a function for the engine's hash under which requests get wanted names, the chain keeps its digest, no coin meets a
node and three programs read wanted values under these names. -/
def Chooses : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C') (z : Specified.Sizes) val,
  Joined X z.k → K.Ok X z → 60 * F.top / z.k + z.η < 1 → Apart K → Onto K → Seeded K val → ∃ rid : Fin 3 ↪ F.Dg,
    ∀ (o : Fin 3 → F.Order) (name : F.Order ⊕ Bytes → F.Dg) (t : Fin 3 → Sets p.Party p.f → F.Sources × F.Values), (∀ i, (o i).size ≤ F.most) →
      let P (i : Fin 3) := (o i).program' (X.layout (o i))
      ∃ g : (z : K.hash.Raw) → K.hash.Ans z, (∀ x, typed g (.name x) = name x) ∧ (∀ r d e, (typed g (.chain r d e)).1 = d) ∧
        (∀ i r e, ¬ Hits (P i) r ((P i).coins r (typed g (.chain r (rid i) e)).2)) ∧ ∀ i U, (values g val (P i) (.seed (rid i) U)).1 = t i U

end MoulinCores.Run.Signs
