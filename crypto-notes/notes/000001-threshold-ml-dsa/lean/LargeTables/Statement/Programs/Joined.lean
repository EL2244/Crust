import LargeTables.Statement.Programs.Translator

/-! # Frazil for large groups on the engine: key generation and the joined bound

Proposition 6 and Theorem 7 of proofs/frazil-large.md, for one run of key generation or one deal.

**Model.** H, H', H₊, Hash and the weights are classical random oracles, apart from each other. Pair keys, layer keys and own keys are ideal: hidden streams are
uniform, and the environment names the known ones. The matrix is uniform and apart from its seed. Corruption is static, and no state is copied.

**Limits.** The win is on a new message, and a message counts as signed once the honest members of one set of T have listed it (34 approvals at 67 of 100). The
end is key-only forgery with t shown, and the file Ends carries it on to the standard's game. All holders join each batch. The layouts are assumed good for one set C' at a time, and Setup asks neither Local nor
Corrects, so it also admits supplies on which no batch passes. The folder Witness shows an instance on pair keys, at sizes that are not cheap, and runs that sign with positive chance, also beside f
corrupt holders, at zero masks and with no rate. KeyGood holds over the
functionality, and on messages the game bounds two stored keys that differ. With ExpandA as an oracle, calls on ρ before list 3 would add a term, which is not priced.

**Against proofs/frazil-large.md.** The term ε_keys is not covered, and the factor n_key is in Many. Digests of the signing layer are ideal. The term of the engine
for further rows is paid also under a dealt key. The terms for clashes of H' count once
more in key generation, since it is proved over the functionality. The term for collisions of μ stands under the power, and each collected batch adds four moves
for each index of the largest batch.

**Running time** is not counted. The forger runs the adversary once, does the work of the honest parties and of the functionality, and reads its tables entry by
entry. It draws exact Gaussians, and one answer of an oracle is large (33,792 residues for the weights, and all coins of all check rings for the chain), so it
is cheap only if it draws the parts that are read. The bound has content only where circuits, rings, layouts, ranks, panels, the bijections of the frame, the
numbering of digests and the sizes that Sized leaves free are cheap. -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting
open LargeTables.Wire (keyPoints translate)
open MoulinTables (Shares KeyTest ChainsFit)
open MoulinCores (bits)

namespace Frame
variable {p : Profile} {F : Frame p}
/-- At most h calls of H, h' calls of Hash, n collected results and m other moves, beside the calls of the engine. Starts, replies to lists and the calls of H₊
and of the weights are such moves. -/
def Player.Calls {Z β α : Type} {B : Z → Type} (P : F.Player Z β B α) (h h' n m : ℕ) : Prop := Law.Calls Sum.isLeft P h ∧
  Law.Calls (fun | .inr (.move (.hash _)) => true | _ => false) P h' ∧ Law.Calls (fun | .inr (.collect ..) => true | _ => false) P n ∧
  Law.Calls (fun | .inl _ | .inr (.move (.hash _)) | .inr (.collect ..) | .inr (.engine _) => false | _ => true) P m
/-- The counts of the engine: calls of H', starts and replies, salts, and names. -/
def Forger.Counts (P : F.Forger) (N : Setting.Counts) : Prop :=
  Law.Calls (fun | .inr (.engine (.hash _)) => true | _ => false) P N.hashes ∧
  Law.Calls (fun | .inr (.engine (.reply ..)) | .inr (.start ..) => true | _ => false) P N.steps ∧ Law.Calls (fun | .inr (.draw _) => true | _ => false) P N.salts ∧
  SeedEngine.Setting.Few (fun | .inr (.start _ x), some _ => some x | _, _ => none) N.names P ∅
/-- At most e calls of H' and passes, and each pass names at most l replies. -/
def Runner.Counts {α : Type} (P : F.Player F.setting.Adv ℕ (Adv.Ans _) α) (e l : ℕ) : Prop :=
  Law.Calls (fun | .inr (.engine (.hash _)) | .inr (.engine (.pass ..)) => true | _ => false) P e ∧ Law.Calls (fun | .inr (.engine (.pass _ _ r ..)) => decide (l < r.length) | _ => false) P 0
variable (F) in
/-- The error of key generation, for c calls of H' and of the weights and m tests of lists: a lucky or an early call, a false sum, and a clash. A call of the
weights after the first pass of the first batch is *lucky* if all twelve tests hold on copies that differ, at (2/q)^12. A call of H' is *early* if it names the
slots of list 1 before this pass, which hold 33 hidden bits for each coefficient. A digest can be formed before the shifts are named, so the proof rests on this
name. A *clash* is a later answer of H' that was an input before. -/
def keyTerm (c m : ℕ) : ℝ := c * MoulinCores.bits 263 + m / Fintype.card F.Mac + 3 * (c : ℝ) ^ 2 / Fintype.card F.Dg
/-- The stored key is *good:* all that have stored hold one name and one public key, of a short secret that passes the test, and true points of its turns and of Γ. -/
def Home.Good (s : F.Home) (C C' : Finset p.Party) : Prop := ∀ k ∈ s.desk.book.key, ¬ s.split ∧
  (∀ j j' g g', s.stage j = .stored g → s.stage j' = .stored g' → g = g') ∧ ∃ (key : Pair) (y : p.Party → Wire.KeyPoints F.rings),
  size key.1 ≤ 4 ∧ size key.2 ≤ 4 ∧ KeyTest key ∧ k.2 = image k.1.2 key ∧ ∀ j ∉ C, ∀ kid, s.stage j = .stored kid → (s.desk.mine j).key = keyPoints C' key y j
/-- The factor of key generation. -/
def factor (dealer : Bool) : ℝ := if dealer then 1 else 1 + MoulinCores.bits 14
/-- The moves on messages over ideal batches. -/
def moves (F : Frame p) (n m : ℕ) : ℕ := m + 4 * F.most * n + 1
end Frame
open Run.Frame

/-- The premises of the join. -/
structure Setup {p : Profile} (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) : Prop where
  (profile : p.Ok) (frame : F.Ok) (rules : X.Ok C') (sets : C ⊆ C' ∧ #C' = p.f)

/-- **The engine** (step 2): a forger on its messages gives one beside the functionality, at ε_large. -/
def ToRuns : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (Q : ℕ) (dealer : Bool) (ν : Shares → PMF Pair) (P : F.Forger)
  (N : Setting.Counts) (h h' n m : ℕ), Setup F X C C' → P.Counts N → P.Calls h h' n m →
  onMessages C C' Q X dealer ν P ≤ onRuns C C' Q X dealer ν (toRuns C C' X P) + F.setting.bound N F.load ∧
  (toRuns C C' X P).Calls h h' n m ∧ Runner.Counts (toRuns C C' X P) (N.hashes + 2 * N.steps) (F.top + 3)
/-- **Proposition 6 (a).** Over the functionality, a key that an honest holder stores is good. The proposition in proofs/frazil-large.md also asks true points of s modulo 2^17. Later batches
carry these from the first batch, and OverRuns reads them. -/
def KeyGood : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (α : Type)
  (P : F.Player F.setting.Adv ℕ (Adv.Ans _) α) (h h' n m e l : ℕ), Setup F X C C' → P.Calls h h' n m → Runner.Counts P e l →
  (func C C' X.profile).Pr (closed ((fun r => ¬ r.2.Good C C') <$> runs C C' Q F.runPorts false ν P)) ≤ F.keyTerm (e * (l + 1) + n + m) m
/-- **Proposition 6 (b) with Lemma 1** (steps 3 to 5): a forger beside the functionality gives one on messages over an ideal key and ideal batches. -/
def OverRuns : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (Q : ℕ) (dealer : Bool) (ν : Shares → PMF Pair) (P : F.Runner)
  (h h' n m e l : ℕ), Setup F X C C' → P.Calls h h' n m → Runner.Counts P e l →
  onRuns C C' Q X dealer ν P ≤ (if dealer then 0 else F.keyTerm (e * (l + 1) + n + m) m) +
    factor dealer * Pr (Wire.game C Q C' ν (beside (pure ())) fun _ => toWire C C' Q X dealer P) ∧
  (toWire C C' Q X dealer P).Calls h h' (F.moves n m)
/-- The forger over the ideal steps that the translators make. -/
def reduced {p : Profile} {F : Frame p} (X : F.Rules) (C C' : Finset p.Party) (Q : ℕ) (dealer : Bool) (P : F.Forger) : Adversary p (Bytes × Sig) :=
  moving roundings (translate C Q C' (toWire C C' Q X dealer (toRuns C C' X P)))
/-- **Theorem 7, for one key,** from the messages of key generation, batches, Commit and signing, with the noise from chains. -/
def Joined : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (C C' : Finset p.Party) (Q : ℕ) (dealer : Bool) (P : F.Forger)
  (N : Setting.Counts) (h h' n m : ℕ), Setup F X C C' → ChainsFit d → p.dev = devs d → Q ≤ 2 ^ 65 → P.Counts N → P.Calls h h' n m →
  let m' := F.moves n m; let B := reduced X C C' Q dealer P
  B.Calls h (17 * m') m' ∧ onMessages C C' Q X dealer (drawn d) P ≤ F.setting.bound N F.load +
    (if dealer then 0 else F.keyTerm ((N.hashes + 2 * N.steps) * (F.top + 4) + n + m) m) + factor dealer * (2 * (h' + m') * p.luck +
      Real.exp (Q * p.N * bits 88.4) * (p.floor Q h (17 * m') m' +
        MoulinCores.smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * endTerm C Q B h (17 * m') ^ (1 - 1 / 256 : ℝ)))

/-- The sizes of all rows of the specification: digests of 64 bytes, MACs and coins of 32, three check rings with 2^256 residues and one with q^11, and at most 64 levels. -/
def Frame.Sized {p : Profile} (F : Frame p) : Prop := Fintype.card F.Dg = 2 ^ 512 ∧ Fintype.card F.Mac = 2 ^ 256 ∧
  Fintype.card p.Toss = 2 ^ 256 ∧ residues F.bits.Λ = 2 ^ 256 ∧ residues F.short.Λ = 2 ^ 256 ∧ residues F.long.Λ = 2 ^ 256 ∧ residues F.res.Λ = Common.q ^ 11 ∧ F.top ≤ 64
/-- **In numbers,** for each profile in bounds, so for up to 256 holders. With 2^128 calls of H, of Hash and of H' with the steps of the engine, 2^128 moves (calls of H₊ and of the weights among
them), salts and names, and Q ≤ 2^65
attempts, all added terms but the far end lie under 2^-120. The far end is 2^-165 for each attempt, which passes 2^-120 from 2^45 attempts on and is 2^-100 at 2^65. The end term is raised by at
most 0.191 + a/256 bits from 2^-a on. It holds 2^-211 for collisions. The file Ends counts the calls of its forger. The cap on moves holds the collected results under 2^118 at a largest batch of 288, and under 2^117 at 576. -/
def Deployed : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (C C' : Finset p.Party) (Q : ℕ) (dealer : Bool) (P : F.Forger)
  (N : Setting.Counts) (h h' n m : ℕ) (a : ℝ), Setup F X C C' → F.Sized → ChainsFit d → p.dev = devs d → Q ≤ 2 ^ 65 → P.Counts N → P.Calls h h' n m →
  N.calls ≤ 2 ^ 128 → N.salts ≤ 2 ^ 128 → N.names ≤ 2 ^ 128 → h ≤ 2 ^ 128 → h' ≤ 2 ^ 128 → n ≤ 2 ^ 128 → F.moves n m ≤ 2 ^ 128 →
  (reduced X C C' Q dealer P).Calls h (17 * F.moves n m) (F.moves n m) ∧ onMessages C C' Q X dealer (drawn d) P ≤ bits 120 + 1.0001 * Q * bits 165 +
    2 ^ (0.191 + a / 256) * max (endTerm C Q (reduced X C C' Q dealer P) h (17 * F.moves n m)) (bits a)

end LargeTables.Run
