import Aggregate.Statement.OnStreams
/-! # Entries on demand, with the premise at each table

The bounds of `PaidOnce`, `Statement.Shown` and `Statement.OnStreams`, with the reductions of `Statement.Lazy`: a classical
adversary reads the table by calls, and each reduction makes an entry at its first read. The premise on the proof system
is extraction at each table and salt (`Statement.Tabled`), which plain extraction implies. `Same` counts the reads, and
`Counts` the signatures and salts. The signature scheme and the form are free, and the reductions run their fields, so a
bound has content only where these are efficient and salts are short. Each form is local if a submission names all
places, so the gain is the count: `t + L` entries for `t` reads and `L` named places. -/
noncomputable section
namespace Aggregate.Lazy
open Classical Common Function Form Digest.Family
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
  (P : Pointwise D) (names : F.Sub → List Place) (B : Reader F U)

/-- At most `c` calls to register a list. -/
def Reader.Registers (c : ℕ) : Prop := ∀ pk s, (B pk s).Calls (· matches .inl (.inl (.register _))) c
/-- At most `n` calls for signatures. -/
def Reader.Signs (n : ℕ) : Prop := ∀ pk s, (B pk s).Calls (· matches .inl (.inl (.sign ..))) n
/-- A run takes at most `c` salts of lists, whatever gives them. Tester, forger and player each make one run. -/
def Reader.Salts (c : ℕ) : Prop := ∀ (Q : Type) (R : Q → Type) (o : Q → Bool) keys s read sign salt,
  (∀ β, Prog.Calls o (read β) 0) → (∀ u m, Prog.Calls o (sign u m) 0) → (∀ l, Prog.Calls o (salt l) 1) →
  (run (R := R) names B keys s read sign salt).Calls o c

variable [Inhabited Γ.Sig]
/-- **Counts.** A forger asks for no more signatures than the adversary. Each run takes no more salts than the adversary
registers lists, and the player asks its challenger for no more. -/
def Counts : Prop := ∀ aim users n,
  (B.Signs n → ∀ u pk, (forger P names B aim users u pk).Calls (fun _ => true) n) ∧
  (B.Registers n → B.Salts names n ∧ ∀ keys s, (playing names B aim users keys s).Calls (·.isLeft) n)
/-- The bounds with a digest from extraction at each table, with `hides` in the place of each tester's advantage: for two
layers, for a faithful form with the error paid once, for a digest in the clear with the error for each key and no use
of the extractor, and by position. -/
def AtTables (hides : Prog Place (fun _ => D.Entry) Prop → ℝ) : Prop := ∀ n ε, Local names → Hashes B.whole n →
  (∀ T s, (F.at T s).Extracts ε) →
  let euf aim users u := Γ.euf .closed (forger P names B aim users u)
  (∀ addr : Γ.PK → Place, (∀ o e, F.place o e = addr e.1) → let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
    let test u good := hides (tester P names B (aim u) (· = u) good)
    (advantage B.whole.machine ≤
      ε n + ∑ u, (test u F.proof.rel + euf (aim u) (· = u) u + inner (player names B (aim u) (· = u)))) ∧
    ∀ narrow, D.Binds narrow → F.Faithful →
      (advantage B.whole.machine ≤ ε n + ∑ u, (test u F.proof.rel + euf (aim u) (· = u) u + D.wide narrow)) ∧
      ((∀ o w w' e, F.digest o w e = F.digest o w' e) →
        advantage B.whole.machine ≤ ∑ u, (test u ⊤ + euf (aim u) (· = u) u + (ε n + D.wide narrow)))) ∧
  advantage B.whole.machine ≤ ε n + ∑ a, (hides (tester P names B (fun _ => a) ⊤ F.proof.rel) +
    ∑ u, euf (fun _ => a) ⊤ u + inner (player names B (fun _ => a) ⊤))
/-- **Any digest that is made entry by entry,** at the testers' advantages against its entries. Plain extraction gives the
premise. -/
def PaidOnce : Prop := (P.Lawful → AtTables P names B (gap P.make)) ∧
  ∀ ε, F.proof.Extracts ε → ∀ T s, (F.at T s).Extracts ε

variable (Γ Place U) (p : Params)
/-- **The family,** on matrices and on streams, at the advantages against Module-LWE on demand. A local form stays local
on streams, where `Streams.Carried` and `Streams.Carries` give the other premises. -/
def FamilyPaidOnce : Prop := (∀ (F : Form Γ (familyDigest p Place)) names (B : Reader F U),
    AtTables (family p Place) names B fun test => ∑ r, lwe p (mix p r test)) ∧
  ∀ S : Streams.Source (KeyMatrix p), (∀ (F : Form Γ (Streams.digest S Place)) names (B : Reader F U),
      AtTables (Streams.pointwise S Place) names B fun test => ∑ r, lwe p (mix p r (Streams.written S test))) ∧
    ∀ (F : Form Γ (familyDigest p Place)) names, Local names →
      Local (F := Streams.onStreams S F fun o => (names o).toFinset) names
/-- **The module digest,** for each form. -/
def ModulePaidOnce : Prop := ∀ (F : Form Γ (moduleDigest Place)) names (B : Reader F U),
  AtTables (streams Place) names B fun test => ∑ r, lwe module (mix module r (overStreams test))
/-- **One proof that shows the module digest,** with the error for each key and no use of the extractor, or paid once. For
an adversary that reads `t` streams and submits at most 4,096 pairs, each tester asks for at most `2 (t + 4096)` samples, and each forger makes at most
`t + 4096` streams. `Counts` gives the signatures. -/
def ShownAtTables (X : Fips204.Xof) (b : Fips204.Bound) : Prop :=
  ∀ (addr : Bytes → Place) S (B : Reader (shownForm X b addr S) U) n ε,
  (∀ x w, S.rel x w → ∃ digits, Signed X b x digits) → (∀ T s, ((shownForm X b addr S).at T s).Extracts ε) →
  Hashes B.whole n →
  let names (o : List (Bytes × Bytes) × Digest.Value) := o.1.map fun e => addr e.1
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  let test u good r := mix module r (overStreams (tester (streams Place) names B (aim u) (· = u) good))
  let uf (u : Fin U) := (mldsa65 X b).euf .closed (forger (streams Place) names B (aim u) (· = u) u)
  (advantage B.whole.machine ≤ U * ε n + ∑ u, (∑ r, lwe module (test u ⊤ r) + uf u)) ∧
  (advantage B.whole.machine ≤ ε n + ∑ u, (∑ r, lwe module (test u S.rel r) + uf u)) ∧
  ∀ t, B.Reads names t 4096 → ∀ u, (∀ good r, (test u good r).Calls (fun _ => true) (2 * (t + 4096))) ∧
    ∀ pk k, (forging (streams Place) names B (aim u) (· = u) u pk k).Calls (·.isRight) (t + 4096)
end Aggregate.Lazy
