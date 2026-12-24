import MoulinTables.Statement.Two.Wire.Game
import MoulinTables.Statement.Two.Claims

/-! # Frazil on messages in two rounds: the translator and the claims

The translator turns an adversary on messages into an adversary on the ideal steps. It passes each call on, keeps a copy of the desk, and makes up
the messages. It draws keys, seeds, labels, blinds and the oracle `Hash` itself.

* A padded term is uniform, unless all other honest senders of its entry have sent under the label. Then it completes the sum: to what the ideal
  step has shown, or to key plus blind times the error of the reported coin. When the last honest signer sends on one view, the translator first
  asks for its positions in order. Terms in a body with no answer stay uniform.
* The terms of all rows are uniform, and so are the tables and bundles of garblers outside `C⁺`. It draws these once (`rows`, `tables`). One garbler
  outside `C⁺` is treated apart, and sends its rows with no stream. A locked point of a party outside `C⁺` is uniform too.
* For each answer it sets the streams on the path through the tables and bundles, the stream of this garbler over the row at the end of the path,
  and at a pass the locks.
* It passes a right showing on if the owner lies in `C⁺` or the attempt has passed, and refuses it if not.

It reads no secret and makes no search. So the claims have content only for rings and roles whose maps are cheap. Running time is not counted.

The claims bound one event, forgery, for one key with exact noise. Key generation, batches, pair keys, seeds, digests, the keys `k_l^b` and chain values
are ideal. Lemma 2 has no claim on messages. The translator sets `Hash` after the fact, which is a classical step. -/
noncomputable section
namespace MoulinTables.Two.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal bits smoothFactor)
variable {p : Profile} (R : Rings p)

/-- What the translator keeps beside the desk. -/
structure Notes where
  /-- Who has sent under a label, the terms before the streams, and the locked points. -/
  (who : Label p → Finset p.Party := fun _ => ∅) (sent : (l : Label p) → p.Party → l.Msg R := fun _ _ => 0)
  points : Label p → p.Party → Fin 16 → Vec 5 Fq := 0
  /-- What the ideal steps have shown: the sums of Commit, the coins, the answers on a view, and the attempts that passed. -/
  (sums : Name → Vec 5 Fq × Vec 6 Fq := 0) (toss : Name → Toss := 0)
  (answers : View p → Fin 16 → Option (Fm p.seeds × Option (Vec 5 Fq)) := fun _ _ => none) (passed : Set Name := ∅)
  /-- The values that were set over `Hash`. -/
  set : (z : Hash R) → Option z.Val := fun _ => none
/-- Code that calls `H`, the game on ideal steps and oracles of its own. -/
abbrev Relay := With R (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply)

variable {R} (C C' : Finset p.Party) (Q : ℕ)
/-- Forwards a call to `H` or to the game on ideal steps. -/
def pass (x : Bytes ⊕ Call p) : Relay R (Two (fun _ => Out) Call.Reply x) :=
  call (R := Two (Two (fun _ => Out) Call.Reply) Table.Val) (.inl x)
/-- The first member of `S` outside `C⁺`. It names the garbler that is treated apart. -/
def Apart (S : Finset p.Party) (g : p.Party) : Prop := g ∈ S \ C' ∧ ∀ l ∈ S \ C', g ≤ l
def Notes.put (M : Notes R) (z : Hash R) (y : z.Val) : Notes R := { M with set := update M.set z (some y) }
/-- The sums of the entries. -/
def Notes.total (M : Notes R) (σ : Setting R) (s : Secrets R) : (l : Label p) → l.Msg R
  | .commit a => ((M.sums a).1, (M.sums a).2, 0)
  | .list l => R.enc (M.toss l.coin)
  | .step v => let e := R.enc (M.toss v.list.coin) - R.enc v.toss
    (fun g => (σ.coin v).gateKey C' s.1 g + (s.1 g).2.1 * e.1 + (s.1 g).2.2 * e.2,
      fun i => (M.answers v i).elim 0 fun z => (residues z.1, fun g => (σ.attempt v i).labelAt C' (s.2 i) g (residues z.1)))
/-- The terms in bodies with no answer are taken from `u`, and all else from `m`. -/
def Notes.hide (M : Notes R) : (l : Label p) → l.Msg R → l.Msg R → l.Msg R
  | .step v, m, u => (m.1, fun i => if M.answers v i = none then u.2 i else m.2 i)
  | _, m, _ => m
/-- From the terms `m` and the bare parts `z` to the message. -/
def cover {X : Type} {A : X → Type} (σ : Setting R) (s : Secrets R) (j : p.Party) (z : Bare R) : (l : Label p) → l.Msg R → With R X A (l.Msg R × Bare R)
  | .commit a, m => do
    let y ← look (.rows a j); let b ← (if Apart C' (R.garblers a) j then pure 0 else streams C C' σ s j (.commit a))
    let z ← (if j ∈ R.garblers a \ C' then (0, ·) <$> look (.tables a j) else pure z)
    pure (Label.gather j (.commit a) (fun _ => (m.1, m.2.1, y)) + b.1, z)
  | .list _, m => pure (m, z)
  | .step v, m => ((m, z) + ·) <$> streams C C' σ s j (.step v)
/-- The message of `j` under the label `l`. -/
def fake {X : Type} {A : X → Type} (σ : Setting R) (M : Notes R) (j : p.Party) (l : Label p) : With R X A ((l.Msg R × Bare R) × Notes R) := do
  let s ← secretsOf l
  let u : l.Msg R ← sample (match l with | .commit _ | .list _ | .step _ => unif _); let w ← sample (unif (Fin 16 → Vec 5 Fq))
  let m := l.gather j fun O => M.hide l (if (O \ C).erase j ⊆ M.who l then
    M.total C' σ s l - ∑ i ∈ O ∩ C, term C' σ {} 0 s i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
  let z : Bare R ← if j ∈ C' then bare C C' σ {} s j l else pure (fun i : Fin 16 => if ∃ v, l = .step v ∧ Released v i then w i else 0, 0)
  let out ← cover C C' σ s j z l m
  pure (out, { M with
    who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m), points := update M.points l (update (M.points l) j z.1) })
/-- Sets the streams on the path of `x` through the tables and bundles of the garbler `g`, whose message is `y`. -/
def Notes.path (M : Notes R) (m : Named R) (s : Hidden R) (a : Name) (x : Residues p) (b : Bool) (g : p.Party) (y : Garbled R) : Notes R :=
  let o := (s.1 g).2.2.2; let d := ∑ i, stride R i (x i)
  let M := (List.finRange 5).foldl (fun M i => M.put (.first a g i (x i) (m.labelAt C' s g x i)) (y.1 i (x i) - o.step i (x i))) M
  (M.put (.last a g d (o.exit d)) (y.2.1 d - o.2.2 (cellAt R d))).put (.bundle a g b (m.seedAt C' s g b)) (y.2.2 b - fun l => m.rho C C' s g l b)
/-- After the answer `(x, z)` at position `i`: sets the streams on the paths, over the row at their end, and over the points of the response. -/
def unlock {X : Type} {A : X → Type} (σ : Setting R) (v : View p) (i : Fin 16) (x : Fm p.seeds) (z : Option (Vec 5 Fq)) (M : Notes R) :
    With R X A (Notes R) := do
  let l := Label.step v; let S := v.list.signers; let s ← secretsOf l
  let a := attemptAt v i; let m := σ.attempt v i; let h := s.2 i; let x := residues x; let t := cellAt R (∑ n, stride R n (x n))
  let rows ← all fun n => look (.rows a n); let tables ← all fun n => look (.tables a n)
  let M := (R.garblers a \ C').toList.foldl (fun M g => M.path C C' m h a x z.isSome g (tables g)) M
  let known : (Label.commit a).Msg R := ∑ n ∈ R.panel a ∩ C, term C' σ {} 0 (0, fun _ => h) n (.commit a) (R.panel a)
  let M := ({g ∈ R.garblers a | Apart C' (R.garblers a) g} ×ˢ R.garblers a).toList.foldl (fun (M : Notes R) (g, k) =>
    M.put (.row a g t k ((h.1 g).2.2.2.2.2 t)) (∑ n ∈ R.panel a \ C, rows n t k + known.2.2 t k - m.seedAt C' h k z.isSome)) M
  pure (z.elim M fun z => (S \ C').toList.foldl (fun M j => M.put (.lock v i j (σ.bunch C C' v s i j true))
    (M.points l j i - σ.response C' v { μ := fun _ => z } i j)) { M with passed := insert a M.passed })
/-- The streams for all answers on a view. -/
def unlockAll {X : Type} {A : X → Type} (σ : Setting R) (M : Notes R) : Label p → With R X A (Notes R)
  | .step v => (List.finRange 16).foldlM (fun M i => (M.answers v i).elim (pure M) fun z => unlock C C' σ v i z.1 z.2 M) M
  | _ => pure M
/-- Honest code in the translator reads the key from the reply `k`, and calls `H` and `H₊` through the game. -/
def copy {α : Type} (k : Option Public) (x : Code p α) : Relay R α := x.via fun
  | .inl z => pass (.inl z) | .inr .key => pure k | .inr (.plus κ l i) => pass (.inr (.plus κ l i)) | .inr y => pure (blank y)
/-- The key in a reply. -/
def keyIn : (x : Call p) → x.Reply → Option Public | .key, r => r | _, _ => none
/-- One move of the adversary on messages. -/
def relay : (x : Move R) → Desk R × Notes R → Relay R (x.Reply × Desk R × Notes R)
  | .hash z, s => (·, s) <$> (s.2.set z).elim (look (.hash z)) pure
  | .commit j a, (W, M) => if W.Waits j a then do
      let x := Call.commit a ((W.at' (some (.attempt a))).split C' a)
      let e : Option (Vec 5 Fq × Vec 6 Fq) ← pass (.inr x); let (_, B) ← copy none (Book.step C C' Q x W.book)
      if a ∈ B.committed then do
        let (u, M) ← fake C C' (W.setting []) { M with sums := update M.sums a (e.getD (M.sums a)) } j (.commit a)
        pure (some ⟨.commit a, u⟩, { W with book := B, committed := insert (j, a) W.committed }, M)
      else pure (none, W, M)
    else pure (none, W, M)
  | .show j n i k, (W, M) => (W.sentAt j n i).elim (pure (False, W, M)) fun a => do
      if k = (W.at' (some (.attempt a))).bunch C C' (← hidden a) a j true ∧ (j ∈ C' ∨ a ∈ M.passed) then do
        pass (.inr (.reclaim j n i))
        (fun r => (True, { W with book := r.2 }, M)) <$> copy none (Book.step C univ Q (.reclaim j n i) W.book)
      else pure (False, W, M)
  | .call x named, (W, M) => if W.Admits x then do
      let r' : x.Reply ← pass (.inr x); let (r, B) ← copy (keyIn x r') (Book.step C C' Q x W.book)
      let (r, M) : x.Reply × Notes R := match x, r, r' with
        | .list _ l, r, r' => (r, (r'.bind id).elim M fun κ => { M with toss := update M.toss l.coin κ })
        | _, _, r' => (r', M)
      let (W, sends) := W.note named B x r
      match sends with
      | some (j, l) => do
        let chals ← copy none (W.picks l)
        let ask (v : View p) (M : Notes R) (i : Fin 16) : Relay R (Notes R) := if Released v i ∧ (v.list.signers \ C).erase j ⊆ M.who l then
            (fun z => { M with answers := update M.answers v (update (M.answers v) i z) }) <$> pass (.inr (.ask v.list.coin))
          else pure M
        let M ← match l with | .step v => (List.finRange 16).foldlM (ask v) M | _ => pure M
        let (u, M) ← fake C C' (W.setting chals) M j l
        let M ← unlockAll C C' (W.setting chals) M l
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
/-- **A forger on messages gives a forger on the ideal steps** (what Lemma 3 of proofs/frazil.md gives for a forgery in two rounds). The term pays for a call
or a showing that holds a shut key, label or seed. Here `m` counts all moves beside the calls of `H` and `Hash`, those of `H₊` among them. The term
`2 Q_h² 2^-512` of that lemma is not priced. -/
def Translates : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε : ℝ),
  p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → A.Calls h h' m →
  Pr (game C C' Q A) ≤ Pr (Two.game C C' Q (translate C C' Q A)) + 2 * (h' + m) * ε
/-- The translator makes at most `h + 1088 m` calls of `H` and `49 m` calls of the game. -/
def TranslatorCalls : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Player R α) (h h' m : ℕ),
  A.Calls h h' m → (translate C C' Q A).Calls (h + 1088 * m) (49 * m)
/-- **The theorem on messages,** for one key, `T ≥ 2f + 1` and a set `C⁺` of `f` holders. -/
def UnforgeableOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε : ℝ),
  p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → Q ≤ 2 ^ 65 → A.Calls h h' m →
  Pr (game C C' Q A) ≤ 2 * (h' + m) * ε + p.row.floor Q (h + 1088 * m) (49 * m) + smoothFactor ^ (3 * Q) * Real.exp (Q * p.row.loss) *
    endTerm C C' Q (translate C C' Q A) (h + 1088 * m) (49 * m) ^ (1 - 1 / 256 : ℝ)
/-- **In numbers.** At `ε = 2^-256` and `h' + m = 2^128` the first term is `2^-127`. The counts of calls in the floor and in the end term grow too. At
`h = m = 2^128` and `2^65` attempts the floor is under `2^-199` on rows 2 and 2f, where the end term leads, since, by reading, `2^128` calls of `H` guess the
challenge with a chance over `2^-101`. On row 2s the floor stays
at `2^-94`. The key-only forger calls `H` at most `h + 27,744 m` times. -/
def NumbersOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε a : ℝ),
  p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → Q ≤ 2 ^ 65 → A.Calls h h' m →
  Pr (game C C' Q A) ≤ 2 * (h' + m) * ε + p.row.floor Q (h + 1088 * m) (49 * m) +
    2 ^ (0.21 + a / 256) * max (endTerm C C' Q (translate C C' Q A) (h + 1088 * m) (49 * m)) (bits a)

end MoulinTables.Two.Wire
