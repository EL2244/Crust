import Freshet.Dealing.Statement.Claims
/-! # Freshet: the values of keys and tables

`Apart` (`Dealing.Statement.Claims`) says that a party with a key or a table holds a plan. These two claims give the values.
A key is the plan's claimed sum less the pads of openings that give the deal's digests, and `tab` is the hash of the held
plan, the party's keys, the entries and further bytes (`KeyValue`). So honest parties form one key, unless two openings
give one digest (`KeysAgree`). The proof of the joined bound uses neither claim in this form. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- The values that the oracles gave in a run. -/
abbrev Seen (G : Setting) := (z : Point G) → Option z.Ans
/-- The end of a run, with the values that the oracles gave in it. -/
def ends (𝒜 : Adversary G) : PMF (Ending G × Seen G) := lawWith (Env.random Point.law).answer (game 𝒜) fun _ => none
/-- `t` is the value of key `k` under plan `π`: at each place of the key the commitment oracle gave the deal's digest on some
opening, and `t` is the plan's sum less the pads that came with these digests. -/
def Opens (T : Seen G) (κ : Fin G.U) (π : Plan G) (k : Fin G.K) (t : Vec 6 Fq) : Prop :=
  ∃ (ops : Fin G.D → Op) (pads : Fin G.D → RangeKeys.Cover G.toSetting),
    (∀ i, T (.commit (κ, π.place (.inl k) i) (ops i)) =
      some (π.deal.cm (π.place (.inl k) i).1 (π.place (.inl k) i).2, pads i)) ∧ t = π.sum k - ∑ i, (pads i).1

/-- **The value of a key and of `tab`.** At the end of every run, each key of an honest party has its value under the plan
that the party holds, and its `tab` is the hash of the digest of that plan with the party's own keys, of some further bytes and of its
entries. -/
def KeyValue : Prop := ∀ (G : Setting) (𝒜 : Adversary G), ∀ r ∈ (ends 𝒜).support, ∀ κ l, l ∉ G.C →
  (∀ k t, (r.1.s.proc κ l).keys k = some t → ∃ π, r.1.s.HoldsPlan κ l π ∧ Opens r.2 κ π k t) ∧
  ∀ tab entries, (r.1.s.proc κ l).table = some (tab, entries) → ∃ π keys pd extra, r.1.s.HoldsPlan κ l π ∧
    (∀ k, (r.1.s.proc κ l).keys k = some (keys k)) ∧ r.2 (.tab κ π keys) = some pd ∧
    r.2 (.g (.table (List.ofFn pd ++ extra) (G.ents κ entries))) = some tab

/-- Two honest parties hold different vectors for one key of one session. -/
def Ending.SplitKey (e : Ending G) : Prop := ∃ κ k l l' t t', l ∉ G.C ∧ l' ∉ G.C ∧
  (e.s.proc κ l).keys k = some t ∧ (e.s.proc κ l').keys k = some t' ∧ t ≠ t'
/-- **Honest parties form one key.** For an adversary with at most `qh` calls of oracles and `qm` other moves, two honest
parties hold different vectors for one key with chance at most `Q²/2^512`, where `Q = qh + qm (Λ + D)` bounds the calls of
the commitment oracle: one for each lot at a deal or a take, and one for each place of a key. -/
def KeysAgree : Prop := ∀ (G : Setting), G.Valid → ∀ (𝒜 : Adversary G) (qh qm : ℕ), (∀ i, (𝒜 i).Calls Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  chance 𝒜 Ending.SplitKey ≤ ((qh + qm * (G.Λ + G.D) : ℕ) : ℝ) ^ 2 / 2 ^ 512
end Freshet.Dealing
