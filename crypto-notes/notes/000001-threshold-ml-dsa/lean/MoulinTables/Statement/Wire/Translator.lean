import MoulinTables.Statement.Wire.Game
import MoulinTables.Statement.Claims

/-! # Frazil on messages: the translator and the claims

The translator turns an adversary on messages into an adversary on the ideal steps. It passes each call on, keeps a copy of the desk, and makes up
the messages. It draws keys, seeds, blinds and the oracle `Hash` itself. An entry in the clear is uniform, unless all other honest senders of this
entry have sent under its label. Then it completes the sum: to what the ideal step has shown, or to key plus blind times the error of the reported
value. The terms in a body are uniform, and so is a locked point of a party outside `C⁺`. One keeper outside `C⁺` is treated apart, and sends its
terms with no stream. When the last honest signer has sent a Release on one view, the translator asks for its positions in order. For each answer it sets the stream of this keeper, and at a
pass the locks, so that the sums open. It passes a right showing on if the owner lies in `C⁺` or the position has passed, and refuses it if not. It reads
no secret and makes no search. So the claims have content only for rings whose operations and
maps are cheap. Running time is not counted.

The claims bound one event, forgery, over ideal batches, for one key with exact noise. Lemma 2 has no claim on messages. The translator sets `Hash` after the fact, which is a
classical step. -/
noncomputable section
namespace MoulinTables.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal bits smoothFactor)
variable {p : Profile} (R : Rings p)

/-- What the translator keeps beside the desk. -/
structure Notes where
  /-- Who has sent under a label, the terms before the streams, and the locked points. -/
  (who : Label p → Finset p.Party := fun _ => ∅) (sent : (l : Label p) → p.Party → l.Msg R := fun _ _ => 0)
  points : Label p → p.Party → Fin 16 → Vec 5 Fq := 0
  /-- What the ideal steps have shown: the sums of Commit, the coins, the numbers `D` by kit, and the list and position that passed. -/
  (sums : Name → Vec 5 Fq × Vec 6 Fq := 0) (toss : Name → Toss := 0) (mask : Name → Fp := 0) (passed : Set (Listing p × ℕ) := ∅)
  /-- The values that were set over `Hash`. -/
  set : (z : Hash R) → Option z.Val := fun _ => none
/-- Code that calls `H`, the game on ideal steps and oracles of its own. -/
abbrev Relay := With R (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply)

variable {R} (C C' : Finset p.Party) (Q : ℕ)
/-- Forwards a call to `H` or to the game on ideal steps. -/
def pass (x : Bytes ⊕ Call p) : Relay R (Two (fun _ => Out) Call.Reply x) :=
  call (R := Two (Two (fun _ => Out) Call.Reply) Table.Val) (.inl x)
/-- The first keeper outside `C⁺`. -/
def Apart (S : Finset p.Party) (g : p.Party) : Prop := g ∈ keepers S \ C' ∧ ∀ l ∈ keepers S \ C', g ≤ l
/-- Notes the numbers `D` of the positions that a view masks. -/
def Notes.masks (M : Notes R) (v : View p) (D : List Fp) : Notes R :=
  { M with mask := fun κ => if h : ∃ i, Masked v i ∧ (position v i).kit = κ then D.getD (h.choose - done v) 0 else M.mask κ }
/-- Notes what the reply to a message shows. -/
def Notes.learn (M : Notes R) : (x : Call p) → x.Reply → Label p → Notes R
  | .list _ l, some (some κ), _ => { M with toss := update M.toss l.coin κ }
  | .step .., some (some D), .step v => M.masks v D
  | _, _, _ => M
/-- The sums of the entries in the clear. -/
def Notes.total (M : Notes R) (σ : Setting R) (s : Secrets R) : (l : Label p) → l.Msg R
  | .commit a => M.sums a
  | .list l => R.enc (M.toss l.coin)
  | .step v => let e := R.enc (M.toss v.list.coin) - R.enc v.toss
    (fun g => (σ.coin v).gateKey C' s.1 g + (s.1 g).2.1 * e.1 + (s.1 g).2.2 * e.2, fun i => M.mask (position v i).kit,
      fun g => (σ.kit v (Wire.sent v)).guardKey C' (s.2 (.ofNat 16 (Wire.sent v))) g +
        ∑ i ∈ univ.filter fun i : Fin 16 => Released v i, (s.2 i g).2.2 * R.up (M.mask (position v i).kit - reported v i), 0)
/-- The terms in bodies are taken from `u`, and all else from `m`. -/
def Label.hide : (l : Label p) → l.Msg R → l.Msg R → l.Msg R
  | .step _, m, u => (m.1, m.2.1, m.2.2.1, u.2.2.2)
  | _, m, _ => m
/-- The message of `j` under the label `l`. -/
def fake {X : Type} {A : X → Type} (σ : Setting R) (M : Notes R) (j : p.Party) (l : Label p) :
    With R X A ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) := do
  let s ← secretsOf l
  let u : l.Msg R ← sample (match l with | .commit _ | .list _ | .step _ => unif _); let w ← sample (unif (Fin 16 → Vec 5 Fq))
  let m := l.gather j fun O => l.hide (if (O \ C).erase j ⊆ M.who l then
    M.total C' σ s l - ∑ i ∈ O ∩ C, term C' σ {} 0 s i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
  let z ← match l with
    | .step v => if j ∈ C' then locked C' σ {} s j l else pure fun i : Fin 16 => if Released v i then w i else 0
    | _ => pure 0
  let b ← streams C' σ s j l
  pure ((if ∃ v, l = .step v ∧ Apart C' v.list.signers j then m else m + b.1, z + b.2), { M with
    who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m), points := update M.points l (update (M.points l) j z) })
/-- After the answer `z` at position `i`: sets the stream of the keeper that is treated apart, and at a pass the locks of all signers outside `C⁺`. -/
def unlock {X : Type} {A : X → Type} (σ : Setting R) (v : View p) (i : Fin 16) (z : Option (Vec 5 Fq)) (M : Notes R) : With R X A (Notes R) := do
  let l := Label.step v; let S := v.list.signers; let s ← secretsOf l; let n := σ.kit v i
  let total (g : p.Party) := if z.isSome then n.accept C' (s.2 i) g else (n.seeds C' (s.2 i) g).1
  let M ← {g ∈ S | Apart C' S g}.toList.foldlM (fun (M : Notes R) g => do
    let y := Hash.body v i g (σ.chain C' v s i g)
    let rest : Terms R := ∑ k ∈ S ∩ C, term C' σ {} 0 s k l S + ∑ k ∈ (S \ C).erase g, M.sent l k
    let b : y.Val ← look (.hash y)
    pure { M with set := update M.set y (some (fun k => if k ∈ S then (M.sent l g).2.2.2 i k - (total k - rest.2.2.2 i k) else b.1 k, b.2)) }) M
  pure (z.elim M fun z => { M with
    passed := insert (v.list, i.val) M.passed
    set := (S \ C').toList.foldl (fun set j => update set (.lock v i j (n.accept C' (s.2 i) j))
      (some (M.points l j i - σ.response C' v { μ := fun _ => z } i j))) M.set })
/-- The copy of the book reads the key from the reply of the game, calls `H₊` through the game, and takes the fixed answer `blank` for every other ideal step. -/
def echo : (x : Call p) → x.Reply → (y : Ask p) → Relay R y.Reply
  | .key, r, .key => pure r
  | _, _, .plus κ l i => pass (.inr (.plus κ l i))
  | _, _, y => pure (blank y)
def copy (F : Finset p.Party) (x : Call p) (r : x.Reply) (B : Book p) : Relay R (x.Reply × Book p) :=
  (Book.step C F Q x B).via fun | .inl z => pass (.inl z) | .inr z => echo x r z
/-- The calls whose replies on messages are fixed values. -/
def Late : Call p → Bool | .list .. | .step .. => true | _ => false
/-- One move of the adversary on messages. -/
def relay : (x : Move R) → Desk R × Notes R → Relay R (x.Reply × Desk R × Notes R)
  | .hash z, s => (·, s) <$> (s.2.set z).elim (look (.hash z)) pure
  | .commit j a, (W, M) => if W.Waits j a then do
      let x := Call.commit a ((W.at' (some (.attempt a))).split C' a)
      let e : Option (Vec 5 Fq × Vec 6 Fq) ← pass (.inr x); let (_, B) ← copy C Q C' x e W.book
      if a ∈ B.committed then do
        let (u, M) ← fake C C' (W.setting []) { M with sums := update M.sums a (e.getD (M.sums a)) } j (.commit a)
        pure (some ⟨.commit a, u⟩, { W with book := B, committed := insert (j, a) W.committed }, M)
      else pure (none, W, M)
    else pure (none, W, M)
  | .show j n i k, (W, M) => (W.kitAt j n i).elim (pure (False, W, M)) fun κ => do
      if k = (W.at' (some (.kit κ))).accept C' (← look (.kitKeys κ)) j ∧ (j ∈ C' ∨ ∃ o ∈ W.book.lists j n, (o.view.list, i) ∈ M.passed) then do
        pass (.inr (.reclaim j n i))
        (fun r => (True, { W with book := r.2 }, M)) <$> copy C Q univ (.reclaim j n i) () W.book
      else pure (False, W, M)
  | .call x named, (W, M) => if W.Admits x then do
      let r' : x.Reply ← pass (.inr x); let (r, B) ← copy C Q C' x r' W.book
      let r := if Late x then r else r'
      let (W, sends) := W.note named B x r
      match sends with
      | some (j, l, chals) => do
        let (u, M) ← fake C C' (W.setting chals) (M.learn x r' l) j l
        let ask (v : View p) (M : Notes R) (i : Fin 16) : Relay R (Notes R) := if Released v i ∧ v.list.signers \ C ⊆ M.who l then do
            let z : Option (Option (Vec 5 Fq)) ← pass (.inr (.ask v.list.coin)); z.elim (pure M) fun z => unlock C C' (W.setting chals) v i z M
          else pure M
        let M ← match l with | .step v => (List.finRange 16).foldlM (ask v) M | _ => pure M
        pure ((r, some ⟨l, u⟩), W, M)
      | none => pure ((r, none), W, M)
    else pure ((x.refuse, none), W, M)
/-- The adversary on the ideal steps. It runs the adversary on messages once. -/
def translate {α : Type} (A : Player R α) : Adversary p α := Prod.fst <$> aside Table.law
  (A.serve (σ := Desk R × Notes R) (fun | .inl z, s => (·, s) <$> pass (.inl z) | .inr x, s => relay C C' Q x s) ({}, {}))

/-! ## The claims -/
/-- The adversary makes at most `h` calls of `H`, `h'` calls of `Hash` and `m` other moves. -/
def Player.Calls {α : Type} (A : Player R α) (h h' m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧
  Law.Calls (fun | .inr (.hash _) => true | _ => false) A h' ∧ Law.Calls (fun | .inl _ | .inr (.hash _) => false | _ => true) A m
/-- **A forger on messages gives a forger on the ideal steps** (what Lemma 3 of proofs/frazil.md gives for a forgery). The term pays for a call or a
showing that holds a shut key or seed. Here `m` counts all moves beside the calls of `H` and `Hash`, those of `H₊` among them. The term `2 Q_h² 2^-512` of
that lemma is not priced. -/
def Translates : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε : ℝ),
  p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → A.Calls h h' m →
  Pr (game C C' Q A) ≤ Pr (MoulinTables.game C C' Q (translate C C' Q A)) + 2 * (h' + m) * ε
/-- The translator makes at most `h + 544 m` calls of `H` and `33 m` calls of the game. -/
def TranslatorCalls : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Player R α) (h h' m : ℕ),
  A.Calls h h' m → (translate C C' Q A).Calls (h + 544 * m) (33 * m)
/-- **The theorem on messages,** for one key, `T ≥ 2f + 1` and a set `C⁺` of `f` holders. Key generation, batches, pair keys, seeds, digests and chain values are ideal. -/
def UnforgeableOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε : ℝ),
  p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → Q ≤ 2 ^ 65 → A.Calls h h' m →
  Pr (game C C' Q A) ≤ 2 * (h' + m) * ε + floor Q (h + 544 * m) (33 * m) + smoothFactor ^ (3 * Q) * Real.exp (Q * Row.three.loss) *
    endTerm C C' Q (translate C C' Q A) (h + 544 * m) (33 * m) ^ (1 - 1 / 256 : ℝ)
/-- **In numbers.** At `ε = 2^-256` and `h' + m = 2^128` the first term is `2^-127`. The floor is that of `InNumbers` at the larger counts, `2^-94` at `2^65`
attempts, so the losses that proofs/frazil.md
prints at `2^-128` and `2^-192` are no claim at that cap. The key-only forger calls the hash at most `h + 18,496 m` times, by `TranslatorCalls` and
`ForgerCalls`. The step from key-only forgery to the standard's game is not joined here. -/
def NumbersOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε a : ℝ),
  p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → Q ≤ 2 ^ 65 → A.Calls h h' m →
  Pr (game C C' Q A) ≤ 2 * (h' + m) * ε + floor Q (h + 544 * m) (33 * m) +
    2 ^ (0.19 + a / 256) * max (endTerm C C' Q (translate C C' Q A) (h + 544 * m) (33 * m)) (bits a)

end MoulinTables.Wire
