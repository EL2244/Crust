import MoulinCores.Statement.Wire.First
import MoulinCores.Statement.Wire.Translator

/-! # Serac on messages: the translator and the claims for the first kind

As in the second kind, an entry of Top, of the low part or of Mask is uniform unless it completes a sum that the ideal steps have shown. Tags
toward a corrupt signer complete to the tags of the opened values. Tags toward an honest signer, deposits and the messages of Open are always
uniform. So are the values in the last ring and the responses of Answer, before wrap and lock. Outside `C⁺`, Check gives *true* exactly if all
honest signers sent on this view, the reported values are those that opened, and the reply is the true sum. Inside `C⁺` it needs all messages
too, and follows from the named key. The messages of Open and the deposits fix the true sums `e*` and `e'*`. At the last Answer on true `D` and
`e` the first keys show, and the translator asks for the verdict. It then sets the wrap of one honest signer, which is treated apart. On a
pass and a true `e'` it sets this wrap and the lock so that the other sums open, and else the wrap is a fresh uniform value.

The translator reads no secret and makes no search, and the claims have content only for rings and panels whose operations and maps are
cheap. As in the second kind they bound forgery over ideal batches, for one key, exact noise and classical calls, and running time is not
counted. Batches are ideal here. `Engine/First` takes the points of tags from batches, and `Engine/KeyedFirst` the blinds, screens and factors. Setting
`Hash` after the fact is a classical step. -/
noncomputable section
namespace MoulinCores.Wire.First
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} (R : Rings p) (panel : p.Crew → Finset p.Party)

/-- What the translator keeps beside the desk. -/
structure Notes where
  /-- Who has sent under a label, and what, before wrap and lock. For the signer that is treated apart it is the message. -/
  (who : Label R → Finset p.Party := fun _ => ∅) (sent : (l : Label R) → p.Party → l.Msg := fun _ _ => 0)
  /-- What the ideal steps have shown. -/
  (arc : Name → High := 0) (low : Name → Vec 6 Fq := 0) (mask : Name → Fp := 0)
  /-- The values that were set over `Hash`. -/
  set : (z : Hash R) → Option z.Val := fun _ => none
abbrev Relay := With (R := R) (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply)

variable {R} (C C' : Finset p.Party) (N : Counts)
/-- Passes a call on to `H` or to the game on ideal steps. -/
def pass (x : Bytes ⊕ Call p) : Relay R (Two (fun _ => Out) Call.Reply x) :=
  call (R := Two (Two (fun _ => Out) Call.Reply) Table.Val) (.inl x)
/-- Notes the values that a reply of the ideal steps shows. Places that a reply leaves at zero keep their values. -/
def Notes.learn (M : Notes R) : (x : Call p) → x.Reply → Notes R
  | .act n (.top i ..), some w => { M with arc := update M.arc (n, i) fun l => if w l = 0 then M.arc (n, i) l else w l }
  | .act n (.open i ..), some (ψ, D) => { M with
      low := update M.low (n, i) (M.low (n, i) + ψ), mask := update M.mask (n, i) (D.elim (M.mask (n, i)) (·.1)) }
  | _, _ => M
/-- Stand-ins for the hidden values: the named tag keys, and zeros. Terms of corrupt parties read named points only. -/
def blank (m : Named R) : Hidden R := ⟨m.tagKey, 0, 0, 0⟩
/-- The sum of the terms of the corrupt senders. -/
def known (c : p.Crew) (m : Named R) (l : Label R) (O : Finset p.Party) : l.Msg :=
  ∑ i ∈ O ∩ C, term panel C' c m (blank m) 0 0 ⟨0, 0, 0⟩ 0 i l O
/-- The deposit of an honest helper. The translator takes it from a table of its own. -/
def deposit {Q : Type} {A : Q → Type} (y : Lot) : With (R := R) Q A (p.Party → y.Msg R) := (fun h j => h j j) <$> look (.hands y)
/-- The sum of all deposits for a nonce and a kit, with the true products of corrupt helpers. -/
def aid {Q : Type} {A : Q → Type} (c : p.Crew) (m : Named R) (ν κ : Name) : With (R := R) Q A (Products R) := do
  let sum (y : Lot) : With (R := R) Q A (y.Msg R) := (fun d => ∑ j ∈ panel c \ p.signers c,
    if j ∈ C then (products C' (panel c) m (blank m) 0 j).part y else d j) <$> deposit y
  pure (joined (← sum (.pool κ.1)) (← sum (.kit κ)) (← sum (.nonce ν)))
/-- `(e*, e'*)`. -/
def Notes.opening (M : Notes R) (c : p.Crew) (m : Named R) (x : Products R) (a : Name) (v : View) : Twin R :=
  ∑ i ∈ p.signers c \ C, M.sent (.open a v) i + known panel C C' c m (.open a v) (p.signers c) + x.weigh v
/-- The sums that may show under a label. In an answer these are the first keys `ξ`, less the deposits `x`. -/
def Notes.total (M : Notes R) (lead : High) (m : Named R) (x : Products R) (ξ : p.Party → Twin R) : (l : Label R) → l.Msg
  | .top a _ => R.digitsOf lead (M.arc a)
  | .stage a .. => (M.low a, M.mask a, fun i =>
      tagOf (m.tagKey i) (fun e => R.upTop (R.digitsOf lead (M.arc a) e)) fun l => R.upLow (M.low a l))
  | .open .. => 0
  | .answer .. => (fun i => (if i ∈ C then 0 else (ξ i).1) - (x.screened i).1, 0)
/-- The entries that stay uniform are taken from `u`. `opens` says that `D` and `e` are true. -/
def Label.hide (opens : Prop) : (l : Label R) → l.Msg → l.Msg → l.Msg
  | .top .., m, _ => m
  | .stage .., m, u => (m.1, m.2.1, fun i => if i ∈ C then m.2.2 i else u.2.2 i)
  | .open .., _, u => u
  | .answer .., m, u => (if opens then m.1 else u.1, u.2)
/-- The honest signer that is treated apart. -/
def apart (c : p.Crew) (j : p.Party) : p.Party := if h : (p.signers c \ C).Nonempty then h.choose else j
/-- The message of `j` under the label `l`, the deposits, the keys, and whether `D` and `e` are true. -/
def fake {Q : Type} {A : Q → Type} (c : p.Crew) (lead : High) (m : Named R) (ν : Name) (M : Notes R) (j : p.Party) (l : Label R) :
    With (R := R) Q A (l.Msg × Notes R × Products R × (p.Party → Twin R) × Prop) := do
  let x ← aid panel C C' c m ν l.kit
  let ξ : p.Party → Twin R ← match l with | .answer a v e => look (.keys a v e) | _ => pure 0
  let opens : Prop := match l with | .answer a v e => v.mask = M.mask a ∧ e.1 = (M.opening panel C C' c m x a v).1 | _ => False
  let u : l.Msg ← sample (match l with | .top .. | .stage .. | .open .. | .answer .. => unif _)
  let y := l.gather c j fun O => if (O \ C).erase j ⊆ M.who l then
    l.hide C opens (M.total C lead m x ξ l - known panel C C' c m l O - ∑ i ∈ (O \ C).erase j, M.sent l i) u else u
  let out ← if j = apart C c j then pure y else cover c (ξ j) j l y
  pure (l.shown j out, { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j y) }, x, ξ, opens)
/-- After the last Answer on a pass with the response `z` and a true `e'`: sets the wrap and the lock of the signer `j` that is treated apart.
The value `w` fills the entries of the wrap that no message reads. -/
def Notes.unlock (M : Notes R) (c : p.Crew) (m : Named R) (x : Products R) (ξ : p.Party → Twin R) (a : Name) (v : View) (e : Twin R)
    (j : p.Party) (z : Vec 5 Fq) (w : p.Party → R.Λ .pass) : Notes R :=
  let l := Label.answer a v e; let S := p.signers c
  let rest : l.Msg := known panel C C' c m l S + ∑ i ∈ (S \ C).erase j, M.sent l i
  let wrap (i : p.Party) := if i ∈ S then (M.sent l j).2.1 i - ((if i ∈ C then 0 else (ξ i).2) - (x.screened i).2 - rest.2.1 i) else w i
  { M with set := update (update M.set (.wrap a v e j (ξ j).1) (some wrap)) (.lock a v e j (ξ j)) (some ((M.sent l j).2.2 - (z - rest.2.2))) }
/-- After the last Answer on true `D` and `e`, with the verdict `z`. If the other sums stay shut, the wrap is the uniform value `w`. -/
def Notes.ends (M : Notes R) (c : p.Crew) (m : Named R) (x : Products R) (ξ : p.Party → Twin R) (a : Name) (v : View) (e : Twin R)
    (j : p.Party) (z : Option (Vec 5 Fq)) (w : p.Party → R.Λ .pass) : Notes R :=
  let shut := { M with set := update M.set (.wrap a v e j (ξ j).1) (some w) }
  match z with
  | some z => if e.2 = (M.opening panel C C' c m x a v).2 then M.unlock panel C C' c m x ξ a v e j z w else shut
  | none => shut
/-- Check at `j`, which was told the view `v` and sent its tags on the view `v₀`. Inside `C⁺` the test reads the named key. -/
def Notes.Checks (M : Notes R) (c : p.Crew) (lead : High) (m : Named R) (a : Name) (j : p.Party) (v₀ v : View) (reply : Tag R) : Prop :=
  let l := Label.stage (R := R) a p.last v₀; let S := p.signers c
  let rest := (known panel C C' c m l S + ∑ i ∈ (S \ C).erase j, M.sent l i).2.2 j
  let tags (w : High) (ψ : Vec 6 Fq) := tagOf (m.tagKey j) (fun e => R.upTop (R.digitsOf lead w e)) fun i => R.upLow (ψ i)
  S \ C ⊆ M.who l ∧ if j ∈ C' then reply - rest = tags v.top v.low - tags (M.arc a) (M.low a)
    else v.top = M.arc a ∧ v.low = M.low a ∧ reply = rest
/-- One move of the adversary on messages. -/
def relay : (x : Move R) → Desk R × Notes R → Relay R (x.Reply × Desk R × Notes R)
  | .hash z, s => (·, s) <$> (s.2.set z).elim (look (.hash z)) pure
  | .deposit j y named, (W, M) => if ∃ c, W.Deposits panel C j y c then
      (fun d => (some (d j), { (W.name none named).name y.batch named with deposited := insert (j, y) W.deposited }, M)) <$> deposit y
    else pure (none, W, M)
  | .answer a j e, (W, M) => match W.book.releases a j, W.book.requests[a.1]? with
    | some v, some r => if (a, j) ∈ W.answered then pure (none, W, M) else do
      let ν := r.nonce a.2; let m := W.points a ν v.kit; let c := W.crew r (.answer a v e)
      let (out, M, x, ξ, opens) ← fake panel C C' c (W.lead a) m ν M j (.answer a v e)
      let M ← if p.signers c \ C ⊆ M.who (.answer a v e) ∧ opens then do
          let z : Option (Option (Vec 5 Fq)) ← pass (.inr (.act a.1 (.ask a.2)))
          M.ends panel C C' c m x ξ a v e (apart C c j) z.join <$> sample (unif _)
        else pure M
      pure (some out, { W with answered := insert (a, j) W.answered }, M)
    | _, _ => pure (none, W, M)
  | .call x named pool reply, (W, M) => if W.Admits N x then do
      let r' : x.Reply ← pass (.inr x)
      let (r, B) ← (Book.step C N x W.book).via fun | .inl z => pass (.inl z) | .inr z => pure (echo x r' z)
      let r := if Call.Late x then r else r'
      let M := M.learn x r'
      let (W, sends) := W.note named pool B x r
      match sends.bind (fun m => (B.requests[m.2.attempt.1]?).map (m, ·)), testing B x r with
      | some ((j, l), req), _ => do
        let ν := req.nonce l.attempt.2
        let (out, M, _) ← fake panel C C' (W.crew req l) (W.lead l.attempt) (W.points l.attempt ν l.kit) ν M j l
        pure ((r, some ⟨l, out⟩, False), W, M)
      | none, some (a, j, v) =>
        let ok := ∃ req v₀, B.requests[a.1]? = some req ∧ B.opens a p.last j = some v₀ ∧
          M.Checks panel C C' req.crew (W.lead a) (W.points a (req.nonce a.2) v.kit) a j v₀ v reply
        pure ((r, none, ok), { W with checked := if ok then insert (a, j) W.checked else W.checked }, M)
      | none, none => pure ((r, none, False), W, M)
    else pure ((Call.refuse x, none, False), W, M)
/-- The adversary on the ideal steps. It runs the adversary on messages once. -/
def translate {α : Type} (A : Player R α) : Adversary p α := Prod.fst <$> aside Table.law
  (A.serve (σ := Desk R × Notes R) (fun | .inl z, s => (·, s) <$> pass (.inl z) | .inr x, s => relay panel C C' N x s) ({}, {}))

/-! ## The claims -/
/-- The adversary makes at most `h` calls of `H`, `h'` calls of `Hash` and `m` other calls. -/
def Player.Calls {α : Type} (A : Player R α) (h h' m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧
  Law.Calls (fun | .inr (.hash _) => true | _ => false) A h' ∧ Law.Calls (fun | .inl _ | .inr (.hash _) => false | _ => true) A m

/-- **A forger on messages gives a forger on the ideal steps** (what Lemma 2 of proofs/serac.md and Lemma 2 of proofs/cores.md give for a forgery, first kind, over ideal batches).
Each call pays four terms: a *true* in Check before all honest signers have sent on one view, a *true* on false values at a signer outside `C⁺`,
and a guess of each of the two blinds. A Check on a reply outside the window pays the first two terms as any other does, and the bit that it shows
costs nothing more. Each call of `Hash` pays for a guess of a hidden key. Inside `C⁺` a *true* on false values is free. The lemma on cores pays for each attempt
and signer. Here `m` counts all calls beside those of `H` and `Hash`. -/
def Translates : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts)
  (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε : ℝ), p.Ok → Ok R panel ε → C ⊆ C' → #C' = p.f → A.Calls h h' m →
  Pr (game panel C C' N A) ≤ Pr (MoulinCores.game C N (translate panel C C' N A)) + (h' + 4 * m) * ε
/-- For `h` calls of `H` and `m` calls beside the hashes, the translator makes at most `h + 4m` calls of `H` and `m` calls of the game. -/
def TranslatorCalls : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts) (α : Type)
  (A : Player R α) (h h' m : ℕ), A.Calls h h' m → (translate panel C C' N A).Calls (h + 4 * m) m
/-- **The theorem on messages,** for one key of the first kind. Key generation, batches, pair keys, own keys, seeds and digests are ideal. -/
def UnforgeableOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts)
  (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε α : ℝ), p.Ok → Ok R panel ε → C ⊆ C' → #C' = p.f → N.tries ≤ 2 ^ 67 → 2 ≤ α → α ≤ 1024 →
  A.Calls h h' m → Pr (game panel C C' N A) ≤ (h' + 4 * m) * ε + bits 217 + 2 * N.tests * bits 167 + smoothFactor ^ (3 * N.tries) *
    Real.exp (N.tests * loss p.k α) * endTerm C N (translate panel C C' N A) (h + 4 * m) m ^ (1 - 1 / α)
/-- **In numbers.** The floor and the loss are those of `InNumbers`. -/
def NumbersOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts)
  (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε a : ℝ), p.Ok → Ok R panel ε → C ⊆ C' → #C' = p.f → N.tries ≤ 2 ^ 67 → N.tests ≤ 2 ^ 65 →
  A.Calls h h' m → Pr (game panel C C' N A) ≤ (h' + 4 * m) * ε + bits 217 + N.tests * bits 166 +
    2 ^ (0.185 + a / 1024) * max (endTerm C N (translate panel C C' N A) (h + 4 * m) m) (bits a)

end MoulinCores.Wire.First
