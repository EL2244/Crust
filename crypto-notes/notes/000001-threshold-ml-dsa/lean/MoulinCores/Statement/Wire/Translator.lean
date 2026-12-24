import MoulinCores.Statement.Wire.Game
import MoulinCores.Statement.Claims

/-! # Serac on messages: the translator and the claims

The translator turns an adversary on messages into an adversary on the ideal steps. It passes each call on, keeps a copy of the desk, and
makes up the messages. An entry of Top, of the low part or of Mask is uniform, unless all other honest senders of this entry have sent under
its label. Then it completes the sum to the value that the ideal step has shown. The translator draws keys, blinds and the oracle `Hash`
itself. In Release the first three values complete in the same way, to key plus blind times wire on the opened values. The last values and
the response of each signer are uniform before wrap and lock. One keeper outside `C⁺` is treated apart and sends them bare. After a Release
with true values the translator sets its wrap, and if the verdict is a pass its lock, so that the sums open. It reads no secret, and makes no
search. For each message it draws uniform values and computes the terms of the corrupt signers. So the claims have content only for rings
whose operations and maps are cheap. Running time is not counted.

The claims bound one event, forgery, over ideal batches, for one key with exact noise. `Joined` adds the noise from chains. The claims on many
keys and on quantum calls speak of the game on ideal steps alone, and the translator sets `Hash` after the fact, which is a classical step. -/
noncomputable section
namespace MoulinCores.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} (R : Rings p)

/-- What the translator keeps beside the desk. -/
structure Notes where
  /-- Who has sent under a label, and what, before wrap and lock. For the keeper that is treated apart it is the message. -/
  (who : Label → Finset p.Party := fun _ => ∅) (sent : (l : Label) → p.Party → l.Msg R := fun _ _ => 0)
  /-- What the ideal steps have shown. -/
  (arc : Name → High := 0) (low : Name → Vec 6 Fq := 0) (mask : Name → Fp := 0)
  /-- The values that were set over `Hash`. -/
  set : (z : Hash R) → Option z.Val := fun _ => none
/-- Code that calls `H`, the game on ideal steps and oracles of its own. -/
abbrev Relay := With (R := R) (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply)

variable {R} (C C' : Finset p.Party) (N : Counts)
/-- Passes a call on to `H` or to the game on ideal steps. -/
def pass (x : Bytes ⊕ Call p) : Relay R (Two (fun _ => Out) Call.Reply x) :=
  call (R := Two (Two (fun _ => Out) Call.Reply) Table.Val) (.inl x)
/-- The number of a keeper outside `C⁺`. -/
def apart (c : p.Crew) : Fin (p.f + 1) := if h : ∃ n, R.keeper c n ∉ C' then h.choose else 0
/-- Notes the values that a reply of the ideal steps shows. Places that a reply leaves at zero keep their values. -/
def Notes.learn (M : Notes R) : (x : Call p) → x.Reply → Notes R
  | .act n (.top i ..), some w => { M with arc := update M.arc (n, i) fun l => if w l = 0 then M.arc (n, i) l else w l }
  | .act n (.open i ..), some (ψ, D) => { M with
      low := update M.low (n, i) (M.low (n, i) + ψ), mask := update M.mask (n, i) (D.elim (M.mask (n, i)) (·.1)) }
  | _, _ => M
/-- The opened values of an attempt, in the entries from which the first three wires read them. -/
def Notes.opened (M : Notes R) (lead : High) (a : Name) : R.Values := { (0 : R.Values) with
  top e := R.upTop (R.digitsOf lead (M.arc a) e), point i := R.upLow (M.low a i), mask := R.upMask (M.mask a) }
/-- The sum of all terms under a label. At a Release it is key plus blind times wire, here with the verdict taken as a refusal. `hide` drops the
last values and the response. -/
def Notes.total (M : Notes R) (σ : Setting R) (sχ : R.Secrets × R.Weights) : (l : Label) → l.Msg R
  | .top a _ => R.digitsOf σ.lead (M.arc a)
  | .stage a .. => (M.low a, M.mask a)
  | .release a v => (fun t n => R.keys C' σ.crew sχ.1 σ.marks n t + (sχ.1 t n).2 * R.wires sχ.2 σ.lead v (M.opened σ.lead a) 1 t, 0)
/-- The last values and the response are taken from `u`, and all else from `m`. -/
def Label.hide : (l : Label) → l.Msg R → l.Msg R → l.Msg R
  | .release .., m, u => (update m.1 .pass (u.1 .pass), u.2)
  | _, m, _ => m
/-- After a Release with true values and the verdict `z`: sets the wrap of the keeper that is treated apart, and on a pass its lock. -/
def Notes.unlock (M : Notes R) (σ : Setting R) (sχ : R.Secrets × R.Weights) (a : Name) (v : View) (z : Option (Vec 5 Fq)) : Notes R :=
  let l := Label.release a v; let S := p.signers σ.crew; let n := apart (R := R) C' σ.crew; let j := R.keeper σ.crew n
  let k := R.keys C' σ.crew sχ.1 σ.marks n
  let rest : Last R := ∑ i ∈ S ∩ C, term C' σ 0 0 sχ i l S + ∑ i ∈ (S \ C).erase j, M.sent l i
  let total (n : Fin (p.f + 1)) := R.keys C' σ.crew sχ.1 σ.marks n .pass + if z.isSome then 0 else (sχ.1 .pass n).2
  let set := update M.set (wrapAt a v j k) (some ((M.sent l j).1 .pass - (total - rest.1 .pass)))
  { M with set := z.elim set fun z => update set (.lock a v j k) (some ((M.sent l j).2 - (z - rest.2))) }
/-- The message of `j` under the label `l`. -/
def fake {Q : Type} {A : Q → Type} (σ : Setting R) (M : Notes R) (j : p.Party) (l : Label) :
    With (R := R) Q A (l.Msg R × Notes R × R.Secrets × R.Weights) := do
  let sχ ← secretsOf l
  let u : l.Msg R ← sample (match l with | .top .. | .stage .. | .release .. => unif _)
  let m := l.hide (l.gather σ.crew j fun O => if (O \ C).erase j ⊆ M.who l then
    M.total C' σ sχ l - ∑ i ∈ O ∩ C, term C' σ 0 0 sχ i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
  let out ← if j = R.keeper σ.crew (apart (R := R) C' σ.crew) then pure m else cover C' σ sχ.1 j l m
  pure (out, { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m) }, sχ)
/-- The calls whose replies on messages are fixed values. -/
def Call.Late : Call p → Bool | .act _ (.top ..) | .act _ (.open ..) | .act _ (.release ..) => true | _ => false
/-- The copy of the book needs the key alone. -/
def echo : (x : Call p) → x.Reply → (y : Ask p) → y.Reply | .key, r, .key => r | _, _, y => y.refuse
/-- The Release was called by all honest signers, with true values. -/
def Call.Agreed : (x : Call p) → x.Reply → Prop | .act _ (.release ..), some (some t) => t | _, _ => False
/-- One move of the adversary on messages. -/
def relay : (x : Move R) → Desk R × Notes R → Relay R (x.Reply × Desk R × Notes R)
  | .hash z, s => if s.1.Answers z then (fun y => (some y, s)) <$> (s.2.set z).elim (look (.hash z)) pure else pure (none, s)
  | .call x named marks, (W, M) => if W.Admits N x then do
      let r' : x.Reply ← pass (.inr x)
      let (r, B) ← (Book.step C N x W.book).via fun | .inl z => pass (.inl z) | .inr z => pure (echo x r' z)
      let r := if Call.Late x then r else r'
      let M := M.learn x r'
      let (W, sends) := W.note named marks B x r
      match sends.bind fun m => (B.requests[m.2.attempt.1]?).map (m, ·) with
      | some ((j, l), req) => do
        let (m, M, sχ) ← fake C C' (W.setting req l) M j l
        let ask (a : Name) (v : View) : Relay R (Notes R) :=
          (fun z : Option (Option (Vec 5 Fq)) => M.unlock C C' (W.setting req l) sχ a v z.join) <$> pass (.inr (.act a.1 (.ask a.2)))
        let M ← match l with
          | .release a v => if Call.Agreed x r' then ask a v else pure M
          | _ => pure M
        pure ((r, some ⟨l, m⟩), W, M)
      | none => pure ((r, none), W, M)
    else pure ((Call.refuse x, none), W, M)
/-- The adversary on the ideal steps. It runs the adversary on messages once. -/
def translate {α : Type} (A : Player R α) : Adversary p α := Prod.fst <$> aside Table.law
  (A.serve (σ := Desk R × Notes R) (fun | .inl z, s => (·, s) <$> pass (.inl z) | .inr x, s => relay C C' N x s) ({}, {}))

/-! ## The claims -/
/-- The adversary makes at most `h` calls of `H`, `h'` calls of `Hash` and `m` other calls. -/
def Player.Calls {α : Type} (A : Player R α) (h h' m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧
  Law.Calls (fun | .inr (.hash _) => true | _ => false) A h' ∧ Law.Calls (fun | .inr (.call ..) => true | _ => false) A m

/-- **A forger on messages gives a forger on the ideal steps** (what Lemma 2 of proofs/serac.md gives for a forgery in the second kind, with steps 6 and
7 of Lemma 2 on cores, over ideal batches). The term pays for a false value with zero wires, for each value of the weights, and for a call that
holds a hidden key. Against these lemmas: `m` counts all calls beside the hashes, and the terms for the PRF on pair keys and seeds, for repeated
salts and for digests are not priced. -/
def Translates : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (N : Counts) (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε : ℝ),
  p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → A.Calls h h' m →
  Pr (game C C' N A) ≤ Pr (MoulinCores.game C N (translate C C' N A)) + (h' + m) * ε
/-- For `h` calls of `H` and `m` calls beside the hashes, the translator makes at most `h + 4m` calls of `H` and `2m` calls of the game. -/
def TranslatorCalls : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (N : Counts) (α : Type) (A : Player R α) (h h' m : ℕ),
  A.Calls h h' m → (translate C C' N A).Calls (h + 4 * m) (2 * m)
/-- **The theorem on messages,** for one key of the second kind. Key generation, batches, pair keys, seeds and digests are ideal. -/
def UnforgeableOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (N : Counts) (A : Player R (Bytes × Sig))
  (h h' m : ℕ) (ε α : ℝ), p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → N.tries ≤ 2 ^ 67 → 2 ≤ α → α ≤ 1024 → A.Calls h h' m →
  Pr (game C C' N A) ≤ (h' + m) * ε + bits 217 + 2 * N.tests * bits 167 + smoothFactor ^ (3 * N.tries) *
    Real.exp (N.tests * loss p.k α) * endTerm C N (translate C C' N A) (h + 4 * m) (2 * m) ^ (1 - 1 / α)
/-- **In numbers.** The floor and the loss are those of `InNumbers`. At `ε = 2^-252` and `2^128` calls the messages add `2^-124`. -/
def NumbersOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (N : Counts) (A : Player R (Bytes × Sig))
  (h h' m : ℕ) (ε a : ℝ), p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → N.tries ≤ 2 ^ 67 → N.tests ≤ 2 ^ 65 → A.Calls h h' m →
  Pr (game C C' N A) ≤ (h' + m) * ε + bits 217 + N.tests * bits 166 +
    2 ^ (0.185 + a / 1024) * max (endTerm C N (translate C C' N A) (h + 4 * m) (2 * m)) (bits a)

end MoulinCores.Wire
