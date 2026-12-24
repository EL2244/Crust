import Pingo.Robust.Proof.Disputes.Runs
/-! # Witnesses and controls for pair disputes

Among 25 parties, party 0 owns each question and party 1 is the other end. A question is the value that the owner sent, a leaf is an integer and is its own term, and
leaf number `k` holds `k`. Disputes run on 6,435 leaves in two rounds, as for a proof at 25 parties, and on 245,158 leaves in three rounds, as for a tie. Hash and digest are one to one
unless a control says otherwise. The games run on a toy scheme in which the signature of a text is the text. Anyone can forge in it, but these runs test no forgery, so
the forgers of the bound win with chance 0. -/
noncomputable section
namespace Pingo.Robust.Witness
open Pair Pair.World Finset Function Classical Common Proof Proof.Disputes
open Adaptive.Records (Scheme)

deriving instance Countable for Input
deriving instance Countable for Text
namespace Disputes
/-- A hash with no clash. -/
def apart : Input ℤ ℕ → ℕ := (exists_injective_nat _).choose
theorem apart_injective : Injective apart := (exists_injective_nat _).choose_spec
/-- A code with one reading. -/
def spell (x : Text 25 ℕ ℤ) : Bytes := List.replicate ((exists_injective_nat (Text 25 ℕ ℤ)).choose x) 0
theorem spell_injective : Injective spell := fun _ _ h =>
  (exists_injective_nat (Text 25 ℕ ℤ)).choose_spec (by simpa [spell] using congrArg List.length h)
/-- The leaves under the root in the record. -/
def leaves (k : ℕ) : ℤ := k
/-- The same leaves, with number `k` changed. -/
def changed (k : ℕ) : ℕ → ℤ := update leaves k (k + 1)
/-- Questions on `n` leaves of a tree of the given depth. -/
abbrev setting (n depth : ℕ) (hash : Input ℤ ℕ → ℕ) (digest : ℤ → ℕ) : Setting 25 where
  Question := ℤ
  Leaf := ℤ
  Dg := ℕ
  Val := ℤ
  owner _ := 0
  other _ := 1
  count _ := n
  place _ k := k
  base _ := 0
  value q := q
  term _ _ x := x
  depth := depth
  hash _ := hash
  root _ := hash (built hash leaves depth 0)
  digest := digest
/-- The sum of the first `n` leaves of a store. -/
def total (n : ℕ) (own : ℕ → ℤ) : ℤ := ∑ k ∈ Ico 0 (min (0 + n) n), own k
/-- The end in the role `e` holds the changed leaves, and the far end those of the record. -/
def stores (k : ℕ) (e e' : Bool) : ℕ → ℤ := if e' = e then changed k else leaves

variable {n depth k : ℕ} {hash : Input ℤ ℕ → ℕ} {digest : ℤ → ℕ}
theorem valid (hk : k < n) (hn : n ≤ 2 ^ depth) (q : ℤ) : (setting n depth hash digest).Valid q :=
  ⟨(by decide : (0 : Fin 25) ≠ 1), Nat.zero_lt_of_lt hk, fun _ h => h.trans_le hn⟩
theorem changed_ne : changed k k ≠ leaves k := by simp [changed, leaves]
theorem only (e : Bool) (j : ℕ) (h : j ≠ k) : stores k e false j = stores k e true j := by cases e <;> simp [stores, changed, h]
theorem differ (e : Bool) : stores k e false k ≠ stores k e true k := by cases e <;> simp [stores, changed, leaves]
theorem total_ne (hk : k < n) : total n (changed k) ≠ total n leaves :=
  (sum_ne (S := setting n 0 apart fun _ => 0) (q := 0) (L := stores k false) hk (only false) (differ false)).2 ⟨Nat.zero_le _, by simpa⟩
theorem reaches (hk : k < n) (e : Bool) (O : Bool → ℕ → ℤ) :
    (setting n depth hash digest).referee (replies (total n (stores k e false)) (stores k e) O) =
      (setting n depth hash digest).halve (replies (total n (stores k e false)) (stores k e) O) 0 k (stores k e · k) :=
  referee_reaches (S := setting n depth hash digest) hk (only e) (differ e) O (zero_add _).symm
theorem retests (hk : k < n) (e : Bool) : (setting n depth hash digest).Retests (total n (stores k e false)) leaves !e := by
  refine ⟨rfl, ?_⟩
  cases e
  · exact iff_of_false (fun h => total_ne hk ((zero_add _).symm.trans h).symm) nofun
  · exact iff_of_true (zero_add _) rfl
/-- The sizes of the two disputes: leaves, depth of the tree and rounds. -/
abbrev sizes : List (ℕ × ℕ × ℕ) := [((17 - 2).choose (9 - 2), 13, 2), ((25 - 2).choose (9 - 2) + 1, 18, 3)]
theorem fits : ∀ x ∈ sizes, 2 ≤ x.1 ∧ x.1 ≤ 2 ^ x.2.1 ∧ Pair.rounds x.1 = x.2.2 := by decide +kernel
end Disputes
open Disputes

/-! ## At the referee -/

/-- **A lying end is named.** In either role, one end takes its value and its sums from leaves that differ from the record at number `k`, answers each round with sums that add up, and
opens the true leaf. The far end is honest and meets the premises of `NoFrame`. After two or three rounds the dispute stands at leaf `k`, the liar is named, and nobody is late. -/
theorem liarNamed : ∀ x ∈ sizes, Pair.rounds x.1 = x.2.2 ∧ ∀ k < x.1, ∀ e,
    let S := setting x.1 x.2.1 apart Encodable.encode; let q := total x.1 (stores k e false)
    let E := replies (S := S) q (stores k e) fun _ => leaves
    S.Valid q ∧ E (!e) = S.honest q leaves ∧ S.Retests q leaves (!e) ∧ S.referee E = S.halve E 0 k (stores k e · k) ∧
      (S.referee E).named e ∧ ¬ (S.referee E).named (!e) ∧ ∀ e', ¬ (S.referee E).late e' := by
  refine fun x hx => ⟨(fits x hx).2.2, fun k hk e => ?_⟩
  intro S q E
  have v : S.Valid q := valid hk (fits x hx).2.1 q
  have h : E (!e) = S.honest q leaves := by cases e <;> rfl
  have r : S.referee E = _ := reaches hk e _
  refine ⟨v, h, retests hk e, r, ?_, ((noFrame _ S q leaves E _ v h (retests hk e)).resolve_right ?_).1, fun e' => r ▸ nofun⟩
  · exact r ▸ .inr ⟨e, _, rfl, opens_own _ _ (v.2.2 k hk), changed_ne.symm.trans_eq (congrFun (if_pos rfl) k).symm⟩
  · rintro ⟨_, -, _, -, c⟩
    exact no_clash _ _ apart_injective _ _ _ c

/-- **Control: no test of the own root.** `NoFrame` fails if an end tests its value but not its root. An end that follows the protocol on leaves that are not those of the record
is named, with no clash. -/
theorem rootUntested : ¬ ∀ (N : ℕ) (S : Setting N) (q : S.Question) (own : ℕ → S.Leaf) (E : Bool → S.Replies q) (e : Bool), S.Valid q →
    E e = S.honest q own → (S.base q + S.sum q own 0 (S.count q) = S.value q ↔ e = false) →
    (¬ (S.referee E).named e ∧ ¬ (S.referee E).late e) ∨
      ∃ k < S.count q, ∃ o ∈ (E !e).opens k, Clash (S.hash (S.pair q)) own S.depth (S.place q k) o := fun all => by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ sizes := ⟨_, List.mem_cons_self⟩
  have hk : 0 < x.1 := zero_lt_two.trans_le (fits x hx).1
  have v := valid (hash := apart) (digest := Encodable.encode) hk (fits x hx).2.1 (total x.1 (stores 0 true false))
  rcases all _ (setting x.1 x.2.1 apart Encodable.encode) _ (changed 0) (replies _ (stores 0 true) (stores 0 true)) true v rfl
    (iff_of_false (fun h => total_ne hk ((zero_add _).symm.trans h)) nofun) with h | ⟨_, -, _, -, c⟩
  · exact h.1 (reaches hk true _ ▸ .inr ⟨false, _, rfl, opens_own _ _ (v.2.2 0 hk), changed_ne.symm⟩)
  · exact no_clash _ _ apart_injective _ _ _ c

/-- **Control: a clash in the tree.** `NoFrame` fails without its exception. Under a constant hash the owner opens a false leaf, and the honest end is named. -/
theorem clashNames : ¬ ∀ (N : ℕ) (S : Setting N) (q : S.Question) (own : ℕ → S.Leaf) (E : Bool → S.Replies q) (e : Bool), S.Valid q →
    E e = S.honest q own → S.Retests q own e → ¬ (S.referee E).named e ∧ ¬ (S.referee E).late e := fun all => by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ sizes := ⟨_, List.mem_cons_self⟩
  have hk : 0 < x.1 := zero_lt_two.trans_le (fits x hx).1
  have v := valid (hash := fun _ => 0) (digest := Encodable.encode) hk (fits x hx).2.1 (total x.1 (stores 0 false false))
  exact (all _ _ _ leaves (replies _ (stores 0 false) (stores 0 false)) true v rfl (retests hk false)).1
    (reaches hk false _ ▸ .inr ⟨false, _, rfl, opens_own (fun _ => 0) (changed 0) (v.2.2 0 hk), changed_ne (k := 0)⟩)

/-! ## In the game -/
namespace Disputes
variable (n depth : ℕ) (hash : Input ℤ ℕ → ℕ) (digest : ℤ → ℕ)
/-- A world with one name `sid`. -/
abbrev world (C : Finset (Fin 25)) (code : Text 25 ℕ ℤ → Bytes) : World (setting n depth hash digest) := ⟨C, code, Unit, fun _ _ => hash⟩
/-- The true value, and a false one. -/
abbrev right : ℤ := total n leaves
abbrev wrong : ℤ := total n leaves + 1
/-- The true leaf with its path. -/
abbrev opening (k : ℕ) : ℤ × List ℕ := (leaves k, path apart leaves depth k)
/-- The sum of the terms of EUF-CMA in the bound, for a game `p`. -/
abbrev forgers {α : Type} (p : Code plain 25 Nothing α) : ℝ := ∑ i, (plain.scheme Nothing).euf .closed (Scheme.forger ((fun _ => True) <$> p) i)
variable {n depth hash digest} {C : Finset (Fin 25)} {code : Text 25 ℕ ℤ → Bytes} {k : ℕ}
/-- A record with the root of `leaves`, in which party 0 holds `own` and all others hold `leaves`. -/
abbrev holding (own : ℕ → ℤ) : (world n depth hash digest C code).Record :=
  ⟨(), fun _ => hash (built hash leaves depth 0), fun i _ => if i = 0 then own else leaves⟩
theorem holding_ok : (holding leaves : (world n depth hash digest C code).Record).Ok := fun _ _ _ _ => (ite_self _).trans (ite_self _).symm
theorem owner_stands (hk : k < n) (hn : n ≤ 2 ^ depth) (h : 0 ∉ C) : (holding leaves : (world n depth hash digest C code).Record).Stands (right n) false :=
  ⟨h, valid hk hn _, rfl, iff_of_true (zero_add _) rfl⟩
theorem other_stands (hk : k < n) (hn : n ≤ 2 ^ depth) (h : 1 ∉ C) : (holding leaves : (world n depth hash digest C code).Record).Stands (wrong n) true :=
  ⟨h, valid hk hn _, rfl, iff_of_false (fun h => by simpa using ((zero_add (right n)).symm.trans h :)) nofun⟩
theorem no_clashes {Γ : Scheme} (y : Cert _ Γ × (world n depth apart Encodable.encode C code).State × Prop) : ¬ Clashes y := by
  rintro (⟨_, _, ne, e, -⟩ | ⟨_, -, c⟩)
  exacts [ne (Encodable.encode_injective e), no_clash _ _ apart_injective _ _ _ c]
theorem forgers_zero {α : Type} {p : Code plain 25 Nothing α} {a b} (h : Clean p (book 25) a b) : forgers p = 0 :=
  sum_eq_zero fun j _ => h.euf j
theorem bound_zero {B y b} (h : Clean ((world n depth hash digest C code).play B) (book 25) y b) (no : ¬ Clashes y) :
    (world n depth hash digest C code).bound B .closed = 0 :=
  (congrArg₂ (· + ·) (forgers_zero h) ((h.pr True Clashes).trans (if_neg no))).trans (add_zero 0)

variable (n depth hash digest C code k)
/-- Adversaries in such a world. -/
abbrev Player := Adversary (world n depth hash digest C code) (Cert (setting n depth hash digest) plain)
/-- The corrupt owner has sent a false value. It signs its claim, the other end answers and opens leaf `k`, and the owner signs a false last claim. -/
def exposed : Player n depth apart digest {0} code := do
  let W := world n depth apart digest {0} code
  let _ ← act .keys
  let _ ← act (.secret 0)
  let _ ← act (.record (holding leaves))
  let _ ← act (.step (.complain (wrong n)))
  let _ ← act (.step (.gate (wrong n) true (some (W.claim (wrong n) false))))
  let _ ← act (.step (.sums (wrong n) true 1 0))
  let o ← act (.step (.opens (wrong n) true k))
  pure ⟨wrong n, false, k, k + 1, some (W.last (wrong n) false k (k + 1)), opened o⟩
/-- The complaint on a false value goes to the owner of the true value, and the owner's claim goes back. Both ends are asked for leaf `k`. -/
def crossed : Player n depth apart digest ∅ spell := do
  let _ ← act (.record (holding leaves))
  let a ← act (.step (.complain (wrong n)))
  let a' ← act (.step (.gate (right n) false (signature a)))
  let _ ← act (.step (.gate (wrong n) true (signature a')))
  let o ← act (.step (.opens (right n) false k))
  let o' ← act (.step (.opens (wrong n) true k))
  pure ⟨wrong n, true, k, k, signature o', opened o⟩
/-- The same, with no signature at the gates. -/
def unsigned : Player n depth apart digest ∅ spell := do
  let _ ← act (.record (holding leaves))
  let _ ← act (.step (.complain (wrong n)))
  let _ ← act (.step (.gate (right n) false none))
  let _ ← act (.step (.gate (wrong n) true none))
  let o ← act (.step (.opens (right n) false k))
  let o' ← act (.step (.opens (wrong n) true k))
  pure ⟨wrong n, true, k, k, signature o', opened o⟩
/-- The corrupt owner gets the last claim of the honest end on leaf 0 and its opening of leaf 1, and joins them. -/
def moved : Player n depth apart digest {0} code := do
  let _ ← act (.secret 0)
  let _ ← act (.record (holding leaves))
  let _ ← act (.step (.complain (wrong n)))
  let _ ← act (.step (.gate (wrong n) true (some ((world n depth apart digest {0} code).claim (wrong n) false))))
  let o ← act (.step (.opens (wrong n) true 0))
  let o' ← act (.step (.opens (wrong n) true 1))
  pure ⟨wrong n, true, 1, 0, signature o, opened o'⟩
/-- A text without the number of the leaf. -/
def unnumbered : Text 25 ℕ ℤ → Text 25 ℕ ℤ | .last i l e D _ t => .last i l e D 0 t | x => x
/-- A hash that ignores what a leaf holds, so that all stores have one root. -/
def blind : Input ℤ ℕ → ℕ | .leaf k _ => apart (.leaf k 0) | x => apart x
theorem blind_root (own : ℕ → ℤ) (d p : ℕ) : blind (built blind own d p) = blind (built blind leaves d p) := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih => rw [built, built, ih, ih]
/-- Party 0 holds the changed leaves. The complaint goes to it, and it then opens leaf `k`. -/
def relayed : Player n depth blind digest ∅ spell := do
  let _ ← act (.record (holding (changed k)))
  let a ← act (.step (.complain (total n (changed k))))
  let _ ← act (.step (.gate (total n (changed k)) false (signature a)))
  let o ← act (.step (.opens (total n (changed k)) false k))
  pure ⟨total n (changed k), false, k, changed k k, signature o, (opened o).1, []⟩
/-- Asks `m` times for a signature under another tag. -/
def texts : ℕ → Player n depth hash digest C code
  | 0 => pure ⟨0, false, 0, 0, none, 0, []⟩
  | m + 1 => act (.other 0 []) >>= fun _ => texts m
end Disputes

/-- **The premises are met, and the term for clashes can vanish.** The code has one reading, a record meets `Ok`, and under a hash and a digest that are one to one no run has a clash, for each set of
corrupt parties, scheme, environment and adversary. -/
theorem worldMet (n depth : ℕ) (C : Finset (Fin 25)) : let W := world n depth apart Encodable.encode C spell
    Injective W.code ∧ (holding leaves : W.Record).Ok ∧
      ∀ (Γ : Scheme) (G : Type) (RG : G → Type) (E : Env G RG) B, (Γ.beside 25 True E).Pr (W.clashes B) = 0 := by
  refine ⟨spell_injective, holding_ok, fun Γ G RG E B => ?_⟩
  rw [clashes, Env.Pr, Env.law_map, ← mean_ind_true, mean_map]
  exact (congrArg _ ((mean_congr _ fun y _ => ind_neg (no_clashes y)).trans (mean_const ..))).trans ENNReal.toReal_zero

/-- **A gate is passed beside a corrupt end, and a certificate names this end.** The adversary names the record after it has seen the keys. The run ends with the honest end past its gate, its leaf in the
certificate and a last claim that verifies, with and without a log that refuses forgeries, and the judge names the corrupt owner. The bound of `Gates` and `Certificates` is 0 for this adversary. -/
theorem corruptNamed : ∀ x ∈ sizes, ∀ k < x.1, let W := world x.1 x.2.1 apart Encodable.encode {0} spell; let B := exposed x.1 x.2.1 Encodable.encode spell k
    (∀ logs, (plain.beside 25 logs .closed).law ((fun y => (y.2.1.passed, y.1.o, Setting.party _ y.1.q y.1.e,
      ∃ r ∈ y.2.1.record, r.Ok ∧ y.2.2 ∧ r.Names y.1)) <$> W.play B) = .pure ([(wrong x.1, true)], opening x.2.1 k, 0, True)) ∧ W.bound B .closed = 0 := by
  intro x hx k hk W B
  have st := other_stands (hash := apart) (digest := Encodable.encode) (code := spell) (C := {0}) hk (fits x hx).2.1 (by decide)
  have run := Clean.play (W := W) (h := gated W id) (B := B) (.act keys <| .act (secret (mem_singleton_self _)) <| .act record <| .act (complain st) <|
    .act (gate_other st List.mem_cons_self (passes (.inl (.inl rfl))) trivial) <| .act (sums List.mem_cons_self) <|
    .act (opens List.mem_cons_self hk) .ret) rfl (.inl (.inl rfl))
  rw [playBy_id] at run
  refine ⟨fun logs => ((run.map _).result logs).trans (congrArg (fun v => PMF.pure (_, _, _, v)) (eq_true ?_)), bound_zero run (no_clashes _)⟩
  exact ⟨_, rfl, holding_ok, trivial, st.2.1, hk, opens_own _ _ (st.2.1.2.2 k hk), changed_ne.symm.trans_eq (update_self ..)⟩

/-- **The count of signatures is reached.** An adversary with `m` acts gets `m` signatures. -/
theorem signaturesReached (n depth m : ℕ) : let W := world n depth apart Encodable.encode ∅ spell; let B := texts n depth apart Encodable.encode ∅ spell m
    B.Calls Sum.isRight m ∧ ∀ l < m, ¬ (W.play B).Calls (fun | .inr (.sign ..) => true | _ => false) l := by
  intro W B
  refine ⟨?_, fun l hl => ?_⟩
  · induction m with
    | zero => trivial
    | succ m ih => exact ⟨Nat.le_add_left .., fun _ => ih⟩
  · induction m generalizing l with
    | zero => omega
    | succ m ih => exact fun h => ih (l - 1) (by have : 1 ≤ l := h.1; omega) (h.2 none)

/-- **Control: a digest that ignores the value.** Nobody is corrupt, the code has one reading and the record meets `Ok`. Two questions have one digest, both honest ends pass their gates and a leaf shows,
while the forgers win with chance 0. So `Gates` needs its term for clashes. -/
theorem digestClash : ∀ x ∈ sizes, ∀ k < x.1, let W := world x.1 x.2.1 apart (fun _ => 0) ∅ spell; let B := crossed x.1 x.2.1 (fun _ => 0) k
    Injective W.code ∧ (plain.beside 25 False .closed).law ((fun y => (y.2.1.passed, y.1.o)) <$> W.play B) =
      .pure ([(wrong x.1, true), (right x.1, false)], opening x.2.1 k) ∧
    (plain.beside 25 False .closed).Pr (W.falls B) = 1 ∧ forgers (W.play B) = 0 := by
  intro x hx k hk W B
  have st := other_stands (hash := apart) (digest := fun _ => 0) (code := spell) (C := ∅) hk (fits x hx).2.1 (by decide)
  have st' := owner_stands (hash := apart) (digest := fun _ => 0) (code := spell) (C := ∅) hk (fits x hx).2.1 (by decide)
  have run := Clean.play (W := W) (h := gated W id) (B := B) (.act record <| .act (complain st) <|
    .act (gate_owner st' (passes (.inr List.mem_cons_self)) trivial) <|
    .act (gate_other st (.tail _ List.mem_cons_self) (passes (.inr List.mem_cons_self)) trivial) <|
    .act (opens (.tail _ List.mem_cons_self) hk) <| .act (opens List.mem_cons_self hk) .ret) rfl (.inr List.mem_cons_self)
  rw [playBy_id] at run
  exact ⟨spell_injective, (run.map _).result _, (run.pr _ _).trans (if_pos ⟨_, rfl, holding_ok, _, List.mem_cons_self, notMem_empty _⟩), forgers_zero run⟩

/-- **Control: no gate.** `gated W id` are the parties of the game. If they ignore the test of the far end's claim, both honest ends go on with no signature and a leaf shows, with no clash, while the
forgers win with chance 0. -/
theorem noGate : ∀ x ∈ sizes, ∀ k < x.1, let W := world x.1 x.2.1 apart Encodable.encode ∅ spell
    let p := playBy W (gated W fun _ => True) (unsigned x.1 x.2.1 Encodable.encode k)
    (∀ B, playBy W (gated W id) B = W.play B) ∧ (plain.beside 25 False .closed).law ((fun y => (y.2.1.passed, y.1.o)) <$> p) =
      .pure ([(wrong x.1, true), (right x.1, false)], opening x.2.1 k) ∧
    (plain.beside 25 False .closed).Pr (Falls <$> p) = 1 ∧ forgers p = 0 ∧ (plain.beside 25 True .closed).Pr (Clashes <$> p) = 0 := by
  intro x hx k hk W p
  have st := other_stands (hash := apart) (digest := Encodable.encode) (code := spell) (C := ∅) hk (fits x hx).2.1 (by decide)
  have st' := owner_stands (hash := apart) (digest := Encodable.encode) (code := spell) (C := ∅) hk (fits x hx).2.1 (by decide)
  have run := Clean.play (W := W) (h := gated W fun _ => True) (B := unsigned x.1 x.2.1 Encodable.encode k) (.act record <| .act (complain st) <|
    .act (gate_owner st' (.fail .ret) trivial) <| .act (gate_other st (.tail _ List.mem_cons_self) (.fail .ret) trivial) <|
    .act (opens (.tail _ List.mem_cons_self) hk) <| .act (opens List.mem_cons_self hk) .ret) rfl (.inr List.mem_cons_self)
  exact ⟨playBy_id, (run.map _).result _, (run.pr _ _).trans (if_pos ⟨_, rfl, holding_ok, _, List.mem_cons_self, notMem_empty _⟩), forgers_zero run,
    (run.pr _ _).trans (if_neg (no_clashes _))⟩

/-- **Control: a last claim that does not name its leaf.** The code of texts drops the number of the leaf and nothing else. The last claim of the honest end on leaf 0 then passes for leaf 1, and the certificate
names this end, while the bound is 0. So `Certificates` needs a code with one reading. -/
theorem leafUnnamed : ∀ x ∈ sizes, let W := world x.1 x.2.1 apart Encodable.encode {0} (spell ∘ unnumbered)
    let B := moved x.1 x.2.1 Encodable.encode (spell ∘ unnumbered)
    (plain.beside 25 False .closed).Pr (W.frames B) = 1 ∧ W.bound B .closed = 0 := by
  intro x hx W B
  have hk : 1 < x.1 := (fits x hx).1
  have st := other_stands (hash := apart) (digest := Encodable.encode) (code := spell ∘ unnumbered) (C := {0}) hk (fits x hx).2.1 (by decide)
  have run := Clean.play (W := W) (h := gated W id) (B := B) (.act (secret (mem_singleton_self _)) <| .act record <| .act (complain st) <|
    .act (gate_other st List.mem_cons_self (passes (.inl (.inl rfl))) trivial) <| .act (opens List.mem_cons_self (zero_lt_one.trans hk)) <|
    .act (opens List.mem_cons_self hk) .ret) rfl (.inr (.tail _ List.mem_cons_self))
  rw [playBy_id] at run
  exact ⟨(run.pr _ _).trans (if_pos ⟨_, rfl, trivial, ⟨st.2.1, hk, opens_own _ _ (st.2.1.2.2 1 hk), one_ne_zero⟩, st.1⟩), bound_zero run (no_clashes _)⟩

/-- **Control: honest ends with different leaves.** The record gives two honest ends different leaves under one root, and the code has one reading. Both sign their claims and the owner passes its gate, while
the bound is 0, since its term for clashes does not compare two stores. So `Gates` must ask that the record meets `Ok`. -/
theorem leavesDiffer : ∀ x ∈ sizes, ∀ k < x.1, let W := world x.1 x.2.1 blind Encodable.encode ∅ spell; let B := relayed x.1 x.2.1 Encodable.encode k
    Injective W.code ∧ (plain.beside 25 False .closed).law ((·.2.1.passed) <$> W.play B) = .pure [(total x.1 (changed k), false)] ∧ W.bound B .closed = 0 := by
  intro x hx k hk W B
  have st : (holding (changed k) : W.Record).Stands (total x.1 (changed k)) true :=
    ⟨notMem_empty _, valid hk (fits x hx).2.1 _, retests (digest := Encodable.encode) hk false⟩
  have st' : (holding (changed k) : W.Record).Stands (total x.1 (changed k)) false := ⟨notMem_empty _, st.2.1, blind_root .., iff_of_true (zero_add _) rfl⟩
  have run := Clean.play (W := W) (h := gated W id) (B := B) (.act record <| .act (complain st) <|
    .act (gate_owner st' (passes (.inr List.mem_cons_self)) trivial) <| .act (opens List.mem_cons_self hk) .ret) rfl (.inr List.mem_cons_self)
  rw [playBy_id] at run
  refine ⟨spell_injective, (run.map _).result _, bound_zero run ?_⟩
  rintro (⟨_, _, ne, e, -⟩ | ⟨r, hr, y, hy, d, -, p, -, ne, e⟩)
  · exact ne (Encodable.encode_injective e)
  · obtain rfl := Option.some.inj hr
    obtain rfl := List.mem_singleton.1 hy
    cases d
    · obtain rfl : k = p := (Input.leaf.inj (apart_injective e)).1
      exact ne rfl
    · cases apart_injective e

end Pingo.Robust.Witness
