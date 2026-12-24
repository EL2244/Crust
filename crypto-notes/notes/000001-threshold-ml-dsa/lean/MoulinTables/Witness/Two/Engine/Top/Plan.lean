import MoulinTables.Witness.Engine.Top.World
import MoulinTables.Statement.Two.Engine.Digested
import MoulinTables.Witness.Two.Engine.Honest.Moved
import MoulinTables.Witness.Two.Engine.Honest.MirrorSend

/-! # A signing run in the topmost game, in two rounds

No party is corrupt. The coordinator relays the set-up, has all holders admit their runs, and runs one batch of one attempt and one coin on strings. Then it runs Commit and one
list of one position, and forms the signature from the messages and from its own calls on digests.

**Limits.** One point shows that the chance is positive, and luck would meet it too. It has a constant hash, a zero nonce, a zero mask `μ`, streams that are zero under all seeds but one, but for
the pieces `υ_U`, zero values `ρ` and draws of garblers, and two values for all digests. It also has one value for all pads, zero streams over bodies, tables and rows, zero gate keys and
labels, chosen locks, one shift, one name for all requests and an `F` that ignores seeds. So `Signs` does not test that pads cancel, chains open or keys agree. `Down` with `SignsAt`
shows the first two from layer keys that agree (`Top/Ends`). A dealer makes the key, with zero points at `C⁺`, which the coordinator knows. The list has one position, so no link on a
reject key and no effect of a showing is played. `w*` is formed from the true sum with any terms, and not from the digits that were sent. The work of the coordinator is not
bounded, and no rate is claimed. -/
noncomputable section
namespace MoulinTables.Two.Run.Top
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Forest
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Wire.Witness _root_.MoulinTables.Two.Wire.Clerk
open _root_.MoulinTables.Two.Run.Frame Over Honest Honest.Mail MoulinTables.Top SeedEngine.Specified.Witness
open MoulinCores (Valid commitment)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {V : Build (F.setting ∅ C')} {L : Layers V} (G : Digests L) {α : Type}

/-! ## The coordinator -/
def move (x : F.Turn ∅ C' L.Post) (h : Digests.Allows L x := by exact ⟨trivial, trivial⟩) : G.Player (x.Reply (p.Party → F.Mac) (Layers.Post.Ans L)) :=
  call (R := Two (fun _ => Out) G.Reply) (.inr (.inl ⟨x, h⟩))
def raw (z : Digests.Ask L) : G.Player (G.Ans z) := call (R := Two (fun _ => Out) G.Reply) (.inr (.inr (.inl z)))
/-- A stream on the digests of a forest, by the coordinator's own calls. -/
def upon (u : Digests.Use L) (f : Forest F.Tag) : G.Player (u.Val G) := do raw G (.inr u, ← f.digests fun t ds => raw G (.inl t, ds))
/-- The moves of the coordinator on messages, in the topmost game. The attempt of a list has the name of its coin. -/
def toTop : (x : Bytes ⊕ F.Turn ∅ C' (F.Mail ∅ C')) → G.Player (Two (fun _ => Out) (Turn.Reply (p.Party → F.Mac) fun z : F.Mail ∅ C' => Setting.Call.Ans _ z.call) x)
  | .inl z => call (R := Two (fun _ => Out) G.Reply) (.inl z)
  | .inr (.hash (.body v i j k)) => upon G (.body i) ((F.ofView v).both (ofChain v j k))
  | .inr (.hash (.lock v i j k)) => upon G (.lock i j) ((F.ofView v).both (one (.key (attemptAt v i) j true k)))
  | .inr (.hash (.first a g i x k)) => move G (.hash (.first a g i x k)) | .inr (.hash (.last a g d k)) => move G (.hash (.last a g d k))
  | .inr (.hash (.row a g t o k)) => move G (.hash (.row a g t o k)) | .inr (.hash (.bundle a g b k)) => move G (.hash (.bundle a g b k))
  | .inr (.key a b c) => move G (.key a b c)
  | .inr (.fix _) => pure ()
  | .inr (.read _) => pure none
  | .inr (.draw j) => move G (.draw j)
  | .inr (.start j x) => move G (.start j x)
  | .inr (.collect j n ρ) => move G (.collect j n ρ)
  | .inr (.commit j a) => move G (.commit j a)
  | .inr (.show j n i k) => do
    let d : F.Dg ← raw G (.inl (.key n j true k), [])
    call (R := Two (fun _ => Out) G.Reply) (.inr (.inr (.inr (j, n, i, d))))
  | .inr (.late (.plus κ l i)) => (·, none) <$> upon G (.shift κ i) (F.ofList l)
  | .inr (.late x) => if h : Digests.Allows L (.late x) then move G (.late x) h else pure (x.refuse, none)
  | .inr (.engine (.hash z)) => (V.Y.expand z).via fun w => move G (.engine (.inl (.hash w)))
  | .inr (.engine (.join j n y)) => move G (.engine (.inl (.join j n y id)))
  | .inr (.engine (.reply j n e)) => move G (.engine (.inl (.reply j n e ())))
  | .inr (.engine (.verdict j n y)) => move G (.engine (.inl (.verdict j n y)))
/-- Calls of the build as moves. The coordinator reads no stream. -/
def posted : (z : V.Post) → G.Player z.Ans
  | .stream .. => pure none
  | .clock j n u => move G (.engine (.inl (.clock j n u)))
  | .setup c => move G (.engine (.inl (.setup c))) | .admit j m => move G (.engine (.inl (.admit j m)))
  | .join j n y e => move G (.engine (.inl (.join j n y e))) | .reply j n y e => move G (.engine (.inl (.reply j n y e)))
  | .verdict j n y => move G (.engine (.inl (.verdict j n y))) | .hash z => move G (.engine (.inl (.hash z))) | .fn y => move G (.engine (.inl (.fn y)))
variable (X : F.Rules ∅ C') (write : ℕ → (F.setting ∅ C').Msg → F.Str) (lead : p.Party) (back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V)
  (τ : V.P.Terms) (run : V.P.H → V.P.Id)
/-- The set-up, the admissions, the key and one batch. -/
def prepare (d : F.Dg) : G.Player (Option (Public × Name)) := do
  (opening V τ run).via (posted G)
  (prepareMail X write lead back d).via (toTop G)
/-- The whole run. It gives the signature, if Verify accepts it. -/
def coordinator (terms : List (Vec 6 Fq)) (N r : ℕ) (S : Finset p.Party) (d : F.Dg) (msg : Bytes) : G.Player (Option Sig) := do
  let some (k, n) ← prepare G X write lead back τ run d | pure none
  (fun o => o.2.bind (·.sig)) <$> ((ending terms n F.R C'.1 N r S k msg).via (lateOn _ _)).via (toTop G)

/-! ## The game -/
/-- The host of `Digests.play`. -/
def answer (N : ℕ) (key : Key) : (x : Bytes ⊕ Digests.Move L) → F.Home × L.Rings → G.Code (Two (fun _ => Out) G.Reply x × F.Home × L.Rings)
  | .inl z, s => (·, s) <$> Frame.hashed z
  | .inr (.inl x), s => G.turn N key x.1 s
  | .inr (.inr (.inl (.inr (.shift κ i), ds))), s => (·, s) <$> if s.1.desk.book.key = none then pure 0 else G.ask (.inr (.shift κ i), ds)
  | .inr (.inr (.inl z)), s => (·, s) <$> G.ask z
  | .inr (.inr (.inr (j, n, i, d))), s => (fun r => (r.1, r.2, s.2)) <$> G.shows N j n i d s.1
/-- `Digests.play`, with another last test: the stock verifier accepts the output, and the message is signed. -/
def signing (N : ℕ) (P : G.Player (Option Sig)) (msg : Bytes) : V.Game Prop := aside L.law <| aside G.law <| aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key)
  let (σ, s, _) ← P.serve (answer G N key) ({ fixed := True }, fun _ => none)
  match σ with
  | some σ => pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ msg ∈ s.desk.book.signed)
  | none => pure False
/-- The host is that of the game. -/
theorem play_eq (N : ℕ) (P : KeyShown → G.Player (Bytes × Sig)) : G.play N P = (aside L.law <| aside G.law <| aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
    let ((msg, σ), s, _) ← (P w).serve (answer G N key) ({ fixed := True }, fun _ => none)
    pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)) := by
  rw [Digests.play]; congr 5; funext key; congr 1; funext w; congr 2; funext x s
  rcases x with _ | _ | ⟨_ | _ | _ | _ | _, _⟩ | _ <;> rfl

/-- Each draw of the chains is read from some streams, each seed and draw of a garbler is read from some answer, and there is a seed for each holder. -/
def Reads (L : Layers V) (ν : Shares → PMF Pair) : Prop := (∀ a, ∀ y ∈ (ν a).support, ∃ w, L.noise w a = y) ∧
  (Surjective fun v => (L.short v, L.draws v)) ∧ p.N ≤ Nat.card L.Seed
/-- **The written run in the topmost game can sign,** beside random oracles and from the set-up on. The layouts do not read the salts, strings hold the reply alone, packed values and strings
read back, readers of streams miss no value, and the noise comes from chains that fit. -/
def Signs : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (V : Build (F.setting ∅ C')) (L : Layers V) (G : Digests L) (z b)
  (N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg) (msg : Bytes) (terms : List (Vec 6 Fq)) write lead back τ run (c : Chains),
  Joined X z.k ε → V.Ok X.profile z b → 0 < F.most → F.slot 0 = default → S ⊆ p.preparers → #S = p.T → 1 ≤ N →
  p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 → terms.length + 1 = p.T₂ → (∀ ν, X.layout (order ν) = X.layout (order fun _ => d)) →
  (∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y) → let P := (order fun _ => d).program (X.layout (order fun _ => d))
  (∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x) →
  P.nodeChance + .ofReal z.η < 1 → V.I = ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩ → V.T.fits τ → Injective run → Opened.Witness.loss V.O < 1 → Onto V →
  Fintype.card (Sets p.Party p.f) * z.most ≤ Fintype.card F.Dg → ChainsFit c → p.dev = devs p.row.n c → Reads L (drawn p.row.n c) → 2 ≤ Fintype.card F.Dg →
  0 < V.chance X.profile (signing G N (coordinator G X write lead back τ run terms N r S d msg) msg)

/-! ## The parts of the proof -/
section Fixed
variable (H : Bytes → Out) (a : (z : L.Ask) → z.Ans) (b : (z : Digests.Ask L) → G.Ans z) (g : (z : Wire.Table F.R) → z.Val)
/-- The code with functions in place of all oracles beside the build. -/
def plain (m : G.Code α) : V.Game α := m.via fun
  | .inl (.inl (.inl (.inl c))) => call c | .inl (.inl (.inl (.inr z))) => pure (a z) | .inl (.inl (.inr z)) => pure (b z)
  | .inl (.inr z) => pure (H z) | .inr z => pure (g z)
/-- One move, beside a host of the build. -/
def step {σ : Type} (h : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)) (N : ℕ) (key : Key) :
    (x : Bytes ⊕ Digests.Move L) → (F.Home × L.Rings) × σ → PMF (Two (fun _ => Out) G.Reply x × (F.Home × L.Rings) × σ) :=
  Common.under h fun x s => plain G H a b g (answer G N key x s)
/-- The stream on the digests of a forest. -/
def valueOn (u : Digests.Use L) (f : Forest F.Tag) : u.Val G := b (.inr u, f.eval fun t ds => b (.inl t, ds))
/-- The tables of `Two/Wire/Game` that the functions give, under the layer keys `κ`. -/
def hashOf : (z : Wire.Hash F.R) → z.Val
  | .body v i j k => valueOn G b (.body i) ((F.ofView v).both (ofChain v j k))
  | .lock v i j k => valueOn G b (.lock i j) ((F.ofView v).both (one (.key (attemptAt v i) j true k)))
  | z => g (.hash z)
@[inherit_doc hashOf] def padsOf (κ : Sym2 p.Party → L.Secret) : (l : Label p) → Sym2 p.Party → l.Msg F.R
  | .commit n, e => L.pad _ (a (.pad (κ e) (.commit n) e))
  | .list l, e => L.pad _ (G.same _ (valueOn G b (.pad (κ e) false e) (F.ofList l)))
  | .step v, e => L.pad _ (G.same _ (valueOn G b (.pad (κ e) true e) (F.ofView v)))
@[inherit_doc hashOf] def shiftOf (z : Toss × Listing p × ℕ) : Plus := valueOn G b (.shift z.1 z.2.2) (F.ofList z.2.1)
end Fixed
/-- Each preparer has read its layer keys. -/
def Full (k : L.Rings) (κ : Sym2 p.Party → L.Secret) : Prop := ∀ j ∈ p.preparers, k j = some fun l => if l = j then none else some (κ s(j, l))
/-- The points of the nonce under the name `n` lie on polynomials with the value 0. -/
def Zeroed (C' : Finset p.Party) (m : p.Party → Mine F.R) (n : Name) : Prop := ∃ (y₁ : _ → p.Party → F.R.R₁) (y₂ : _ → p.Party → F.R.R₂), ∀ j ∈ p.preparers,
  ((m j).x₁ n = fun i => F.R.pts₁.fill (F.R.slot₁ default) C' 0 (y₁ i) j) ∧ (m j).x₂ n = fun i => F.R.pts₂.fill (F.R.slot₂ default) C' 0 (y₂ i) j

section Wired
variable {R : Rings p} (H : Bytes → Out) (g : (z : Wire.Table R) → z.Val) (key : Key) (C' : Finset p.Party) (Q : ℕ) (W : Vault p)
  (y : p.Party → Pair) (sh : Toss × Listing p × ℕ → Plus)
/-- A copy of the moves of `Two/Wire/Game` after the batch, with the noise `y` and the shifts `sh` in place of draws. Its ends at one constant shift are ends of that game. -/
def wireAt : (x : Bytes ⊕ Move R) → Desk R → PMF (Two (fun _ => Out) Move.Reply x × Desk R)
  | .inr (.commit j a), D => let B := D.book
    if D.Waits j a ∧ (a ∈ B.committed ∨ B.tries < Q) then
      let B := if a ∈ B.committed then B else { B with committed := insert a B.committed, tries := B.tries + 1 }
      (fixed (oracles H g) (send ∅ C' (D.setting []) (values key W) (y j) j (.commit a))).map fun u =>
        (some ⟨.commit a, u⟩, { D with book := B, committed := insert (j, a) D.committed })
    else .pure (none, D)
  | .inr (.call x _), D =>
    let ans : (z : Bytes ⊕ Two.Ask p) → Two (fun _ => Out) Two.Ask.Reply z := fun | .inl z => H z | .inr (.plus κ l i) => sh (κ, l, i) | .inr z => blank z
    if D.Admits x then (fixed ans (Book.step ∅ C' Q x D.book)).bind fun o =>
      match D.note (fun _ => {}) o.2 x o.1 with
      | (D', some (j, l)) => (fixed ans (D'.picks l)).bind fun chals =>
        (fixed (oracles H g) (send ∅ C' (D'.setting chals) (values key W) 0 j l)).map fun u => ((o.1, some ⟨l, u⟩), D')
      | (D', none) => .pure ((o.1, none), D')
    else .pure ((x.refuse, none), D)
  | x, D => (wire H g key ∅ C' Q x (D, W)).map fun r => (r.1, r.2.1)
end Wired

/-- If the noise cancels the first offset, all shifts have the value 4, locks stay shut and the verdict passes, each end has a valid signature. -/
def SignsAt : Prop := ∀ (p : Profile) (R : Rings p) (C' S : Finset p.Party) (Q r : ℕ) (ε : ℝ) H g (key : Key) (msg : Bytes) (n : Name) (W : Vault p) (terms : List (Vec 6 Fq))
  (y : p.Party → Pair), Ready' R C' S Q ε key n W terms → terms.length + 1 = p.T₂ → p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 → size key.2.2 ≤ 4 →
  Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) → (∀ B, Wide ∅ C' g B) → (W.attempts n).mask = 0 →
  (∀ w, W.Passes ⟨n, w, n⟩ (sampleInBall (H (commitment H key.pub.pk msg 0)))) →
  (∀ i, ∑ j ∈ p.wide n i, modq (y j).1 i = -offset 0 i) → (∀ i, ∑ j ∈ p.narrow n i, modq (y j).2 i = 0) →
  ∀ e ∈ (lawWith (wireAt (R := R) H g key C' Q W y fun _ _ => 4) (ending terms n R C' Q r S key.pub msg) { book := filled n p key.pub }).support,
    ∃ σ ∈ e.1.2.bind (·.sig), Valid H key.pub.pk msg σ ∧ msg ∈ e.2.book.signed
/-- After the batch the moves in the topmost game are those of `wireAt`. The tables `g'` are those that the functions give, and `g` differs from them in the pads of the rows, by a sharing of zero.
The hash for private seeds ignores the fresh bytes. No other list of values has the digest of an accept key, which a random function almost never meets. -/
def Down : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (V : Build (F.setting ∅ C')) (L : Layers V) (G : Digests L) (N : ℕ) (ε : ℝ) H a b g₀
  (g g' : (z : Wire.Table F.R) → z.Val) (σ α : Type) (h : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)) (key : Key) (s : F.Home) (k : L.Rings) (u : σ) κ (W : Vault p)
  (n : Name) Y (first : p.Party → L.First) (P : Wire.Player F.R α), p.Ok → F.R.Ok ε → s.desk = { book := filled n p key.pub } → Full k κ →
  (∀ j ∈ p.preparers, Holds C'.1 key W g j (s.mine j) n Y) → Mirror.Near C'.1 g' g Y n → (∀ z, g' (.hash z) = hashOf G b g₀ z) → (∀ l, g' (.pads l) = padsOf G a b κ l) →
  (∀ j, Mirror.asideAt g' n j = (fun l c => a (.part (κ s(j, l)) n j l c), L.draws (first j))) → (∀ x j, a (.seed x j n) = first j) →
  (∀ j ρ, let own := Named.bunch ∅ C'.1 {} (Clerk.hiddenAt g n) n j true; b (.inl (.key n j true ρ), []) = b (.inl (.key n j true own), []) → ρ = own) →
  Only After P →
  (lawWith (step G H a b g₀ h N key) ((P.via (lateOn _ _)).via (toTop G)) ((s, k), u)).map (fun r => (r.1, r.2.1.1.desk, r.2.2)) =
    (lawWith (wireAt H g key C'.1 N W (fun j => L.noise (a (.stream (L.short (first j)))) ((s.mine j).shares j n)) (shiftOf G b)) P s.desk).map fun r => (r.1, r.2, u)
/-- The batch can end with the outputs of the program on the streams of the table. -/
def Batch : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (V : Build (F.setting ∅ C')) (L : Layers V) (G : Digests L) (k N : ℕ) (ε : ℝ)
  (key : Key) (d rid : F.Dg) write lead back τ run g val κ (Z : Stage V X.profile τ run g val κ) (a : F.Index) t (υ : F.Rounds), Joined X k ε → KeyTest key.2 → a.val = 0 →
  (∀ ν, X.layout (order ν) = X.layout (order fun _ => d)) → (∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y) →
  let P := (order fun _ => d).program (X.layout (order fun _ => d)); let tb := (Specified.Witness.values g val P).table
  (∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x) →
  V.I = ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩ → (∀ x, typed g (.name x) = rid) →
  (∀ r d e, ¬ SeedEngine.Proof.Honest.Hits P r (P.coins r (typed g (.chain r d e)).2)) →
  tb.src rid = Setting.pick (G := F.setting ∅ C') t (withRounds (fun _ => (default, 0)) υ) →
  ∃ s rings u, (∀ H a' b g₀, (some (key.pub, F.name rid a), (s, rings), u) ∈
      (lawWith (step G H a' b g₀ Z.host N key) (prepare G X write lead back τ run d) (({ fixed := True }, fun _ => none), Z.first)).support) ∧
    Mailed (truePlan X write lead back key (fun _ => υ) d) key tb rid a s ∧ Full rings fun e => κ e L.label

end MoulinTables.Two.Run.Top
