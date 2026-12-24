import Rime.Witness.Statement
/-! # Rime: controls for the forgery game

The steps of a session are copied with four switches, and the copy with all rules on is the game. With a rule off, a
break can be reached: two answers on one nonce (two rules), an answer on a seed that the party did not draw, or a
second reply to one Reveal, which in this model repeats the first unless digests collide. These runs show the break
and not a forgery. Seized says that T corrupt parties forge at each row with N = T + 1, on typed oracles, if the
primitives work and the pieces pass their checks, and that the same adversary never wins if one more party is honest.
The last part holds since the game refuses its description, so it tests no threshold. -/
open Common Rime.Model
noncomputable section
namespace Rime.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Witness
variable {ρ : Row} {W : World ρ.n} {α : Type}

structure Rules where (offer once spent listed : Bool)
def Rules.all : Rules := ⟨true, true, true, true⟩
variable (r : Rules) (x : Tests)
open Rime.Masked in
def session (g : Group (Model.setting ρ W)) (a : Share (Model.setting ρ W)) :
    (y : Req ρ W) → Store ρ W → Z ρ W (Option y.Rep × Store ρ W × List (Note (Model.setting ρ W)))
  | .offer, s => do let hd ← offer; pure (some hd, { s with offered := update s.offered hd true }, [.offer])
  | .commit hd salt, s => if s.offered hd then do
      let s' := if r.offer then { s with offered := update s.offered hd false } else s; let v ← values g a hd salt
      if ∀ k, (v.nonce k).isSome then do
        let hd' ← offer
        pure (some (v.commit, fun k => (cellOf (Common.image g.A ((v.nonce k).getD 0))).wrap + v.pad k, hd'),
          { s' with offered := update s'.offered hd' true, committed := update s.committed hd v }, [.offer, .commit])
      else pure (none, s', [.commit])
    else pure (none, s, [])
  | .reveal hd S cms sum ctx msg, s => match s.committed hd with
    | some v => if a.i ∈ S.1 ∧ ctx.length < 256 then
        let s' := if r.once then { s with committed := update s.committed hd none } else s
        if r.listed → cms a.i = v.commit then do
          let mu ← digest fips g.pk (format ctx msg); let con ← Masked.H (.session g.gid mu S (cms ·) sum)
          pure (some v.sd, { s' with revealed := update s.revealed hd (some (v, ⟨S, mu, con, cms, sum⟩)) },
            [.bind S con (format ctx msg)])
        else pure (none, s', [])
      else pure (none, s, [])
    | none => pure (none, s, [])
  | .sign hd sd, s => (fun o => (o.1, if r.spent then o.2.1 else s, o.2.2)) <$> Model.session g a (.sign hd sd) s
def answer : (y : Move ρ W) → Model.State ρ W → X (signer ρ W) (y.Reply × Model.State ρ W)
  | .request m y, s => match s.processes[m]? with
    | some (g, a) => (fun o => (o.1, { s with kept := update s.kept m o.2.1, log := o.2.2.map (g.gid, a.i, ·) ++ s.log }))
        <$> (session r g a.toShare y (s.kept m)).via (a.answer (T := signer ρ W))
    | none => pure (none, s)
  | y, s => Model.answer x y s
def Copies : Prop := ∀ (ρ : Row) (W : World ρ.n) x, answer (W := W) .all x = Model.answer x
def logging (Φ : Face (signer ρ W)) : (y : Φ.O ⊕ Move ρ W) → Model.State ρ W × Moves ρ W → Prog Φ.Z Φ.V (Replies Φ y × Model.State ρ W × Moves ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (fun o => (o.1, o.2, ⟨y, o.1⟩ :: s.2)) <$> (answer r x y s.1).via Φ.text
def watched (Φ : Face (signer ρ W)) (E : α → Model.State ρ W → Moves ρ W → X (signer ρ W) Prop) (A : Player Φ α) : ℝ :=
  (Game.on Φ.ν ((fun y => (y.1, y.2, [])) <$> setup.via Φ.text) (logging r x Φ)
    fun a s => ((decide ·) <$> E a s.1 s.2).via Φ.text).chance A

section
variable (l : Moves ρ W) (m : ℕ) (hd : Dig)
def handed : ℕ := l.countP fun c => c = ⟨.request m .offer, some hd⟩ ∨ ∃ u salt cm sw, c = ⟨.request m (.commit u salt), some (cm, sw, hd)⟩
def commits : ℕ := l.countP fun c => ∃ salt o, c = ⟨.request m (.commit hd salt), some o⟩
def reveals : ℕ := l.countP fun c => ∃ S cms sum ctx msg o, c = ⟨.request m (.reveal hd S cms sum ctx msg), some o⟩
def signs : ℕ := l.countP fun c => ∃ sd o, c = ⟨.request m (.sign hd sd), some o⟩
end
def Over (l : Moves ρ W) : Prop := ∃ m hd, handed l m hd < commits l m hd ∨ commits l m hd < reveals l m hd ∨ reveals l m hd < signs l m hd
def challenge (y : Bytes) : X (signer ρ W) Challenge := do sampleInBall <$> call (Ora.f (take 48 (← call (Ora.f y))))
def Twice (y : Bytes × Bytes) (s : Model.State ρ W) (l : Moves ρ W) : X (signer ρ W) Prop := do
  let c ← challenge y.1; let c' ← challenge y.2
  pure (c ≠ c' ∧ ∃ m hd salt, handed l m hd = 1 ∧ 2 ≤ signs l m hd ∧
    (∀ m' u salt' o, ⟨.request m' (.commit u salt'), o⟩ ∈ l → salt' = salt) ∧
    (∀ m' u sd o, ⟨.request m' (.sign u sd), o⟩ ∈ l → m' = m ∧ u = hd) ∧
    ∃ gid i con pts con' pts' k, (gid, i, .answer con pts) ∈ s.log ∧ (gid, i, .answer con' pts') ∈ s.log ∧ (k, y.1) ∈ pts ∧ (k, y.2) ∈ pts')
def Again (l : Moves ρ W) : Prop := ∃ m hd, reveals l m hd = 1 ∧ signs l m hd = 2 ∧
  ∃ sd o k, ⟨.request m (.sign hd sd), some o⟩ ∈ l ∧ (o k).isSome
def Unlisted (s : Model.State ρ W) (l : Moves ρ W) (P : ℕ → Dig → Fin ρ.n → Seed → Prop) : Prop :=
  ∃ m g a hd S cms sum ctx msg sd, s.processes[m]? = some (g, a) ∧ ⟨.request m (.reveal hd S cms sum ctx msg), some sd⟩ ∈ l ∧
    (∀ salt o, ⟨.request m (.commit hd salt), some o⟩ ∈ l → o.1 ≠ cms a.i) ∧ P m hd a.i sd
def Foreign (s : Model.State ρ W) (l : Moves ρ W) : Prop := Unlisted s l fun m hd i sd =>
  ∃ sds o k, ⟨.request m (.sign hd sds), some o⟩ ∈ l ∧ (o k).isSome ∧ sds i ≠ sd
def Single : Prop := ∀ (ρ : Row) (W : World ρ.n) x (Φ : Face (signer ρ W)),
  (∀ α (A : Player Φ α), watched .all x Φ (fun _ _ l => pure (Over l ∨ Again l)) A = 0) ∧ ∀ A, watched .all x Φ Twice A = 0
def Listed : Prop := ∀ (ρ : Row) (W : World ρ.n) x (Φ : Face (signer ρ W)) α (A : Player Φ α),
  watched .all x Φ (fun _ s l => pure (Unlisted s l fun _ _ _ _ => True)) A = 0
def Breaks : Prop := InToyWorlds fun _ _ Φ x =>
  (∃ l y, 0 < watched { Rules.all with offer := false } x Φ Twice (sender Φ l y y)) ∧
  (∃ l y, 0 < watched { Rules.all with once := false } x Φ Twice (sender Φ l y y)) ∧
  (∃ l, 0 < watched { Rules.all with spent := false } x Φ (fun _ _ l => pure (Again l)) (sender Φ l () ())) ∧
  ∃ l, 0 < watched { Rules.all with listed := false } x Φ (fun _ s l => pure (Foreign s l)) (sender Φ l () ())

def Spare (vk : Keys ρ W) (y : Fin ρ.n → Key) : Prop := Injective (fun i => (W.identity.gen (y i)).1) ∧ ∀ i j, vk j ≠ some (W.identity.gen (y i)).1
structure Works (W : World ρ.n) : Prop where
  (signs : ∀ y c m rnd, (W.identity.sign (W.identity.gen y).2 c m rnd).isSome) (sound : Sound W) (valid : ∀ d, W.kem.valid (W.kem.gen d).1)
  (opens : Live.Sound W) (spare : ∀ vk : Keys ρ W, ∃ y, Spare vk y)
def Passes (W : World ρ.n) : Prop := ∃ draw : Key → Dig → Pair,
  (∀ key lab, ρ.dist.draw (W.prf.use key (.piece lab)) = some (draw key lab)) ∧
  ∀ (E : PieceSet (setting ρ W) → Pair) i (S : SignerSet (setting ρ W)), i ∈ S.1 → (∀ C, i ∉ C.1 → ∃ key lab, E C = draw key lab) →
    (setting ρ W).check i S.1 (shareOf E i S)
abbrev Play (ρ : Row) (W : World ρ.n) := ExceptT Bool (Prog (Ora (signer ρ W) ⊕ Move ρ W) (Two Ora.Ans Move.Reply))
def go (y : Move ρ W) : Play ρ W y.Reply := ExceptT.lift (call (Sum.inr y))
def run (stop : Bool) (p : Y (signer ρ W) α) : Play ρ W α := do
  (← ExceptT.lift (p.run.via fun z => call (Sum.inl z))).elim (throw stop) pure
def signed (y : Fin ρ.n → Key) (j : Fin ρ.n) (c : String) (m : Dig) : Y (signer ρ W) W.identity.Sig :=
  need (W.identity.sign (W.identity.gen (y j)).2 (context c) m.bytes 0)
def zeros (j k : Fin ρ.n) : List Key := .replicate (Rime.sent (G := setting ρ W) j k).length 0
def pieces (sid : Dig) : Y (signer ρ W) (PieceSet (setting ρ W) → Pair) := do
  let E ← (held W.h).mapM fun C => piece 0 sid C
  let E (C : PieceSet (setting ρ W)) : Pair := (E[(held W.h).idxOf C]?.map (·.2)).getD 0
  test (∀ S : SignerSet (setting ρ W), W.h ∈ S.1 → (setting ρ W).check W.h S.1 (shareOf E W.h S)); pure E
def third (ek : W.kem.EK) (vw₂ sid : Dig) (im : PieceSet (setting ρ W) → Vec 6 Fq) (j : Fin ρ.n) :
    Y (signer ρ W) (ThirdEntry (setting ρ W) × Parcel (setting ρ W)) := do
  let e := W.kem.enc ek 0; let ps ← H (.pair e.2 vw₂ (number (G := setting ρ W) j) (number (G := setting ρ W) W.h) e.1)
  let y := hide (zeros (W := W) j W.h) (← H (.pad ps)); let tag ← H (.tag ps y)
  let id ← keyId (← H (.pairKey (← H (.give ps)))) sid W.h j; let o ← H (.image vw₂ j 0); let n := (above (G := setting ρ W) j).length
  pure (⟨.replicate n tag, 0, .replicate n id, none, if dealtBy (G := setting ρ W) j = [] then none else
    some (o.1, List.zipWith Wide.xor ((dealtBy j).map fun C => Wide.of (im C)) (List.ofFn o.2))⟩, e.1, y)
def seized (D : PieceSet (setting ρ W)) (vk : Keys ρ W) : Play ρ W (Output ρ W) := do
  let h := W.h; let y := epsilon (Spare vk)
  let some κ := vk h | throw false
  let p : Description (setting ρ W) := ⟨[], update (fun j => (W.identity.gen (y j)).1) h κ⟩
  go (.name p)
  let some (.one m₁) ← go (.start h) | throw false
  let pid ← run false (H (.description p))
  let e₁ ← run false (each ρ.n fun j => do
    pure (⟨0, ← H (.coin pid j 0), ← (above j).mapM fun k => H (.dealDigest pid j k (zeros (W := W) j k))⟩ : FirstEntry))
  let e₁ := update e₁ h m₁
  let some (.two m₂) ← go (.deliver 0 (.one e₁)) | throw false
  let vw₁ ← run false (view pid 1 fun j => .one (e₁ j)); let m : SecondEntry (setting ρ W) := ⟨m₂.1.ek, 0⟩
  let e₂ ← run false (each ρ.n fun j => do
    pure (m, ← signed y j "round" (← H (.round vw₁ 2 (number (G := setting ρ W) j) (← H (.entry (.two m)))))))
  let e₂ := update e₂ h m₂
  let some (.three m₃ _) ← go (.deliver 0 (.two e₂)) | throw false
  let vw₂ ← run false (view vw₁ 2 fun j => .two (e₂ j).1)
  let (rho, sid) ← run false (H (.rho vw₁ fun j => (e₂ j).1.coin)); let A ← run false (expandA rho)
  let E ← run true (pieces sid)
  let im (C : PieceSet (setting ρ W)) : Vec 6 Fq :=
    if h ∉ C.1 then Common.image A (E C) else if C = D then -∑ C' : PieceSet (setting ρ W) with h ∉ C'.1, Common.image A (E C') else 0
  let e₃ ← run false (each ρ.n (third m₂.1.ek vw₂ sid im))
  let some (.four op) ← go (.deliver 0 (.three (update (fun j => (e₃ j).1) h m₃) fun j => (e₃ j).2)) | throw false
  let some (.certification vw₄ pub last) ← go (.deliver 0 (.four (update (fun j => if dealtBy (G := setting ρ W) j = [] then none else some 0) h op))) | throw false
  let gid ← run false (do H (.group pid vw₄ (← H (.publicValues pub))))
  let seals ← run false (each ρ.n fun j => do
    let b : Box := (.replicate (32 * secretLength (G := setting ρ W) j) 0, 0)
    pure (b, ← signed y j "certify" (← H (.certify gid (number (G := setting ρ W) j) b))))
  let f (z : Bytes) : Y (signer ρ W) Out := OptionT.lift (call (Ora.f z))
  let ct ← run false (do pure (take 48 (← f ((← digest f ⟨rho, A, 0⟩ (format [] [])) ++ w1Encode 0))))
  pure ⟨⟨vw₄, pub, update seals h last⟩, [], [], epsilon fun z => Strong.sigDecode z = some ⟨ct, 0, fun _ => false⟩⟩
def winner (D : PieceSet (setting ρ W)) (d : Output ρ W) : Player (typed (signer ρ W)) (Output ρ W) :=
  fun vk => (·.toOption.getD d) <$> (seized D vk).run
def either (D : PieceSet (setting ρ W)) (k : Counts) (least : Prop) (weak : Bool) : ℝ :=
  (Game.on Ora.law setup (host x (typed _)) fun (f : Except Bool (Output ρ W) × ℕ) s => match f.1 with
    | .ok o => final k least weak (o, f.2) s
    | .error b => pure b).chance (tallied (Φ := typed _) fun vk => (seized D vk).run)
def Seized : Prop := ∀ ρ ∈ allowed, ρ.n = ρ.t + 1 → ∀ W : World ρ.n, Works W → (∀ j, j ≤ W.h) →
  ∀ D : PieceSet (setting ρ W), W.h ∈ D.1 → ∀ d (k : Counts) least weak,
  (Sends Sum.isLeft (winner D d) 6 ∧ ∀ vk, Law.Calls Sum.isLeft (winner D d vk) (2 ^ 12)) ∧
  (W.C = univ.erase W.h → 1 ≤ k.qRun → 1 ≤ k.qG → 2 ^ 12 ≤ k.qH → #W.C = ρ.t ∧ ∀ e, either ⟨false, e⟩ D k least weak = 1 ∧
    (Passes W → printed ⟨false, e⟩ _ k least weak (winner D d) = 1)) ∧
  ((∃ j ∉ W.C, j ≠ W.h) → ∀ x, chance x _ k least weak (winner D d) = 0)
def Met : Prop := ∃ ρ ∈ rows, ρ.t = 2 ∧ ρ.n = 3 ∧ ∀ C, ∃ W : World ρ.n, W.C = C ∧ Works W ∧ Passes W ∧ (∀ j, j ≤ W.h) ∧
  (∃ D : PieceSet (setting ρ W), W.h ∈ D.1) ∧ Nonempty (Output ρ W)
def Claims : Prop := Copies ∧ Single ∧ Listed ∧ Breaks ∧ Seized ∧ Met
end Rime.Witness.Controls
