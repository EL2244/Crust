import Pingo.Robust.Proof.Many.Runs
import Pingo.Robust.Witness.Disputes
/-! # Many records under one list of keys: witnesses and controls

The setting is that of `Witness/Disputes`, with 25 parties and disputes on 6,435 and on 245,158 leaves. A question is now the name of a key, one of two, and a value. Each record has its own
name in the labels, its own roots and its own leaves. The games run on the toy scheme of that file and test no forgery, so the forgers of the bound win with chance 0. -/
noncomputable section
namespace Pingo.Robust.Witness.Many
open Pair Pair.World Finset Function Classical Common Proof.Disputes Proof.Many Witness.Disputes
open Adaptive.Records (Scheme)

/-- A hash with no clash for each name in the labels. -/
def labelled (sid : Bool) (x : Input ℤ ℕ) : ℕ := 2 * apart x + sid.toNat
theorem labelled_injective (sid : Bool) : Injective (labelled sid) := fun _ _ h => apart_injective (by unfold labelled at h; omega)
variable (n depth k : ℕ) (digest : Bool × ℤ → ℕ) (C : Finset (Fin 25))
/-- Questions under two names of keys, on `n` leaves of a tree of the given depth. -/
abbrev keyed : Setting 25 where
  Question := Bool × ℤ
  Leaf := ℤ
  Dg := ℕ
  Val := ℤ
  owner _ := 0
  other _ := 1
  count _ := n
  place _ k := k
  base _ := 0
  value q := q.2
  term _ _ x := x
  depth := depth
  hash _ := apart
  root _ := 0
  digest := digest
/-- A world with two names in the labels. -/
abbrev worlds : World (keyed n depth digest) := ⟨C, spell, Bool, fun sid _ => labelled sid⟩
/-- Adversaries in such a world. -/
abbrev Players := Player (worlds n depth digest C) Bool (Cert (keyed n depth digest) plain)
/-- A digest that hashes the value and not the name of the key. -/
abbrev nameless (q : Bool × ℤ) : ℕ := Encodable.encode q.2
variable {n depth k digest C}
/-- A record in which all parties hold the leaves `own`. -/
abbrev held (sid : Bool) (own : ℕ → ℤ) : (worlds n depth digest C).Record := ⟨sid, fun _ => labelled sid (built (labelled sid) own depth 0), fun _ _ => own⟩
theorem held_ok (sid own) : (held sid own : (worlds n depth digest C).Record).Ok := fun _ _ _ _ => rfl
theorem owner_held (hk : k < n) (hn : n ≤ 2 ^ depth) (h : 0 ∉ C) (sid κ own) : (held sid own : (worlds n depth digest C).Record).Stands (κ, total n own) false :=
  ⟨h, ⟨(by decide : (0 : Fin 25) ≠ 1), Nat.zero_lt_of_lt hk, fun _ h => h.trans_le hn⟩, rfl, iff_of_true (zero_add _) rfl⟩
theorem other_held (hk : k < n) (hn : n ≤ 2 ^ depth) (h : 1 ∉ C) (sid κ) {own v} (ne : total n own ≠ v) :
    (held sid own : (worlds n depth digest C).Record).Stands (κ, v) true :=
  ⟨h, ⟨(by decide : (0 : Fin 25) ≠ 1), Nat.zero_lt_of_lt hk, fun _ h => h.trans_le hn⟩, rfl, iff_of_false (fun h => ne ((zero_add _).symm.trans h)) nofun⟩
theorem no_clashing {Γ : Scheme} (y : Cert _ Γ × ((Bool → Option (worlds n depth Encodable.encode C).Record) × _) × Prop) : ¬ Clashing Prod.fst y := by
  rintro (⟨_, _, ne, e, -⟩ | ⟨_, -, c⟩)
  exacts [ne (Encodable.encode_injective e), no_clash _ _ (labelled_injective _) _ _ _ c]

variable (n depth k digest C)
/-- The corrupt owner has sent under each key the value of the other record. The honest end complains, passes its gate and opens leaf `k` under each, and the owner signs a false last claim under the second. -/
def twofold : Players n depth Encodable.encode {0} := do
  let W := worlds n depth Encodable.encode {0}
  let _ ← actAt false .keys
  let _ ← actAt false (.secret 0)
  let _ ← actAt false (.record (held false leaves))
  let _ ← actAt false (.step (.complain (false, total n (changed k))))
  let _ ← actAt true (.record (held true (changed k)))
  let _ ← actAt true (.step (.complain (true, total n leaves)))
  let _ ← actAt false (.step (.gate (false, total n (changed k)) true (some (W.claim (false, total n (changed k)) false))))
  let _ ← actAt true (.step (.gate (true, total n leaves) true (some (W.claim (true, total n leaves) false))))
  let o ← actAt false (.step (.opens (false, total n (changed k)) true k))
  let o' ← actAt true (.step (.opens (true, total n leaves) true k))
  pure ⟨(true, total n leaves), false, k, (opened o).1, some (W.last (true, total n leaves) false k (opened o).1), opened o'⟩
/-- The complaint under the second key goes to the owner under the first key, and the owner's claim goes back. Both ends are asked for leaf `k`. -/
def replayed : Players n depth digest ∅ := do
  let _ ← actAt false (.record (held false leaves))
  let _ ← actAt true (.record (held true (changed k)))
  let a ← actAt true (.step (.complain (true, total n leaves)))
  let a' ← actAt false (.step (.gate (false, total n leaves) false (signature a)))
  let _ ← actAt true (.step (.gate (true, total n leaves) true (signature a')))
  let o ← actAt false (.step (.opens (false, total n leaves) false k))
  let o' ← actAt true (.step (.opens (true, total n leaves) true k))
  pure ⟨(true, total n leaves), true, k, (opened o').1, signature o', opened o⟩
/-- A second record follows the complaint under the same name, and the complaint then goes to the owner. -/
def renamed : Players n depth digest ∅ := do
  let _ ← actAt false (.record (held false (changed k)))
  let a ← actAt false (.step (.complain (false, total n leaves)))
  let _ ← actAt false (.record (held true leaves))
  let _ ← actAt false (.step (.gate (false, total n leaves) false (signature a)))
  pure ⟨(false, 0), false, 0, 0, none, 0, []⟩
/-- The corrupt owner gets a last claim of the honest end under the first record, and joins it to a leaf of a second record that it has offered under the same name. -/
def doubled : Players n depth digest {0} := do
  let _ ← actAt false (.secret 0)
  let _ ← actAt false (.record (held false leaves))
  let _ ← actAt false (.record (held true (changed k)))
  let _ ← actAt false (.step (.complain (false, total n (changed k))))
  let _ ← actAt false (.step (.gate (false, total n (changed k)) true (some ((worlds n depth digest {0}).claim (false, total n (changed k)) false))))
  let o ← actAt false (.step (.opens (false, total n (changed k)) true k))
  pure ⟨(false, total n (changed k)), true, k, leaves k, signature o, changed k k, path (labelled true) (changed k) depth k⟩
/-- Asks `m` times for a signature under another tag. -/
def asking : ℕ → Players n depth digest C
  | 0 => pure ⟨0, false, 0, 0, none, 0, []⟩
  | m + 1 => actAt false (.other 0 []) >>= fun _ => asking m

/-- **The premises are met, and the term for clashes can vanish.** The code has one reading, two records with different leaves meet `Ok`, and under hashes and a digest that are one to one no run has a clash,
for each set of corrupt parties, scheme, environment and adversary. -/
theorem records_met : let W := worlds n depth Encodable.encode C
    Injective W.code ∧ (held false leaves : W.Record).Ok ∧ (held true (changed k) : W.Record).Ok ∧ changed k k ≠ leaves k ∧
      ∀ (Γ : Scheme) (G : Type) (RG : G → Type) (E : Env G RG) B, (Γ.beside 25 True E).Pr (W.clash Prod.fst B) = 0 := by
  refine ⟨spell_injective, held_ok _ _, held_ok _ _, changed_ne, fun Γ G RG E B => ?_⟩
  rw [clash, Env.Pr, Env.law_map, ← mean_ind_true, mean_map]
  exact (congrArg _ ((mean_congr _ fun y _ => ind_neg (no_clashing y)).trans (mean_const ..))).trans ENNReal.toReal_zero

/-- **Two records under one list of keys.** The honest end passes its gate under each record beside a corrupt far end, and it opens a different leaf under each. The last claim verifies, with and without a log
that refuses forgeries, and the judge names the corrupt owner under the second record. No harm occurs, and both terms of the bound are 0. -/
theorem two_records : ∀ x ∈ sizes, ∀ k < x.1, let W := worlds x.1 x.2.1 Encodable.encode {0}; let B := twofold x.1 x.2.1 k
    (∀ logs, (plain.beside 25 logs .closed).law ((fun y => (y.2.1.2.passed, y.1.t, y.1.o.1, Setting.party _ y.1.q y.1.e,
      ∃ r ∈ y.2.1.1 y.1.q.1, r.Ok ∧ y.2.2 ∧ r.Names y.1)) <$> W.plays Prod.fst B) =
        .pure ([((true, total x.1 leaves), true), ((false, total x.1 (changed k)), true)], leaves k, changed k k, 0, True)) ∧
    (plain.beside 25 False .closed).Pr (W.harms Prod.fst B) = 0 ∧ forgers (W.plays Prod.fst B) = 0 ∧
      (plain.beside 25 True .closed).Pr (W.clash Prod.fst B) = 0 := by
  intro x hx k hk W B
  have st : (held false leaves : W.Record).Stands (false, total x.1 (changed k)) true := other_held hk (fits x hx).2.1 (by decide) _ _ (total_ne hk).symm
  have st' : (held true (changed k) : W.Record).Stands (true, total x.1 leaves) true := other_held hk (fits x hx).2.1 (by decide) _ _ (total_ne hk)
  have run := played (W := W) (kid := Prod.fst) (keep := stays) (B := B) (acts keysAt <| acts (secretAt (mem_singleton_self _)) <| acts recordAt <|
    acts (complainAt (by simp) st) <| acts recordAt <| acts (complainAt (by simp) st') <|
    acts (otherAt (by simp) st (.tail _ List.mem_cons_self) (passes (.inl (.inl rfl)))) <| acts (otherAt (by simp) st' List.mem_cons_self (passes (.inl (.inl rfl)))) <|
    acts (opensAt (r := held false leaves) (by simp) (.tail _ List.mem_cons_self) hk) <|
    acts (opensAt (r := held true (changed k)) (by simp) List.mem_cons_self hk) .ret) (passes (.inl (.inl rfl)))
  rw [playsBy_stays] at run
  refine ⟨fun logs => ((run.map _).result logs).trans (congrArg (fun v => PMF.pure (_, _, _, _, v)) (eq_true ?_)), (run.pr _ _).trans (if_neg ?_),
    forgers_zero run, (run.pr _ _).trans (if_neg (no_clashing _))⟩
  · exact ⟨held true (changed k), by simp, held_ok _ _, trivial, st'.2.1, hk, opens_own _ _ (st'.2.1.2.2 k hk), changed_ne⟩
  · rintro (⟨y, hy, -, -, -, h⟩ | ⟨-, -, -, -, h⟩)
    · rcases List.mem_pair.1 hy with rfl | rfl <;> exact h (mem_singleton_self _)
    · exact h (mem_singleton_self _)

/-- **The count of signatures is reached.** For each `m`, an adversary with `m` acts, all for one text under another tag, makes the game ask for `m` signatures. -/
theorem signatures_reached (m : ℕ) : let B := asking n depth digest C m
    B.Calls Sum.isRight m ∧ ∀ l < m, ¬ ((worlds n depth digest C).plays Prod.fst B).Calls (fun | .inr (.sign ..) => true | _ => false) l := by
  intro B
  refine ⟨?_, fun l hl => ?_⟩
  · induction m with
    | zero => trivial
    | succ m ih => exact ⟨Nat.le_add_left .., fun _ => ih⟩
  · induction m generalizing l with
    | zero => omega
    | succ m ih => exact fun h => ih (l - 1) (by have : 1 ≤ l := h.1; omega) (h.2 none)

/-- **Control: a digest that ignores the name of the key.** Nobody is corrupt, the code has one reading, both records meet `Ok`, and the digest is one to one on the questions under each name. A claim under one record
passes under the other, both honest ends pass their gates and a leaf shows, while the forgers win with chance 0. So `Lasting` fails without its term for clashes, which is 1 here. -/
theorem nameless_digest : ∀ x ∈ sizes, ∀ k < x.1, let W := worlds x.1 x.2.1 nameless ∅; let B := replayed x.1 x.2.1 k nameless
    Injective W.code ∧ (∀ κ, Injective fun v => nameless (κ, v)) ∧
    (plain.beside 25 False .closed).law ((fun y => (y.2.1.2.passed, y.1.o.1)) <$> W.plays Prod.fst B) =
      .pure ([((true, total x.1 leaves), true), ((false, total x.1 leaves), false)], leaves k) ∧
    (plain.beside 25 False .closed).Pr (W.harms Prod.fst B) = 1 ∧ forgers (W.plays Prod.fst B) = 0 ∧
      (plain.beside 25 True .closed).Pr (W.clash Prod.fst B) = 1 := by
  intro x hx k hk W B
  have st : (held true (changed k) : W.Record).Stands (true, total x.1 leaves) true := other_held hk (fits x hx).2.1 (by decide) _ _ (total_ne hk)
  have st' : (held false leaves : W.Record).Stands (false, total x.1 leaves) false := owner_held hk (fits x hx).2.1 (by decide) ..
  have run := played (W := W) (kid := Prod.fst) (keep := stays) (B := B) (acts recordAt <| acts recordAt <| acts (complainAt (by simp) st) <|
    acts (ownerAt (by simp) st' (passes (.inr List.mem_cons_self))) <|
    acts (otherAt (by simp) st (.tail _ List.mem_cons_self) (passes (.inr List.mem_cons_self))) <|
    acts (opensAt (r := held false leaves) (by simp) (.tail _ List.mem_cons_self) hk) <|
    acts (opensAt (r := held true (changed k)) (by simp) List.mem_cons_self hk) .ret) (passes (.inr List.mem_cons_self))
  rw [playsBy_stays] at run
  exact ⟨spell_injective, fun _ => Encodable.encode_injective, (run.map _).result _,
    (run.pr _ _).trans (if_pos (.inl ⟨_, List.mem_cons_self, held true (changed k), by simp, held_ok _ _, notMem_empty _⟩)), forgers_zero run,
    (run.pr _ _).trans (if_pos (.inl ⟨(false, total x.1 leaves), (true, total x.1 leaves), by simp, rfl, by simp⟩))⟩

/-- **Control: a second record under one name.** `playsBy W kid stays` is the game. If a later record replaces the first one, a complaint under the first passes under the second. Nobody is corrupt, both records
meet `Ok`, and hash and digest are one to one. The honest owner passes its gate toward an honest far end, while both terms of the bound are 0. -/
theorem second_record : ∀ x ∈ sizes, ∀ k < x.1, let W := worlds x.1 x.2.1 Encodable.encode ∅
    let p := playsBy W Prod.fst (fun _ r => some r) (renamed x.1 x.2.1 k Encodable.encode)
    (∀ B : Players x.1 x.2.1 Encodable.encode ∅, playsBy W Prod.fst stays B = W.plays Prod.fst B) ∧
    (plain.beside 25 False .closed).Pr (Harms Prod.fst <$> p) = 1 ∧ forgers p = 0 ∧ (plain.beside 25 True .closed).Pr (Clashing Prod.fst <$> p) = 0 := by
  intro x hx k hk W p
  have st : (held false (changed k) : W.Record).Stands (false, total x.1 leaves) true := other_held hk (fits x hx).2.1 (by decide) _ _ (total_ne hk)
  have st' : (held true leaves : W.Record).Stands (false, total x.1 leaves) false := owner_held hk (fits x hx).2.1 (by decide) ..
  have run := played (W := W) (kid := Prod.fst) (keep := fun _ r => some r) (B := renamed x.1 x.2.1 k Encodable.encode) (acts recordAt <|
    acts (complainAt (by simp) st) <| acts recordAt <| acts (ownerAt (by simp) st' (passes (.inr List.mem_cons_self))) .ret) (.fail .ret)
  exact ⟨playsBy_stays, (run.pr _ _).trans (if_pos (.inl ⟨_, List.mem_cons_self, held true leaves, by simp, held_ok _ _, notMem_empty _⟩)),
    forgers_zero run, (run.pr _ _).trans (if_neg (no_clashing _))⟩

/-- **Control: a judge with another record under the same name.** The parties keep the first record. A judge that reads the second one names the honest end with certainty, while the harm of the game and both
terms of the bound are 0. So parties and judge must hold one record for each name. -/
theorem other_judge : ∀ x ∈ sizes, ∀ k < x.1, let W := worlds x.1 x.2.1 Encodable.encode {0}; let B := doubled x.1 x.2.1 k Encodable.encode
    (plain.beside 25 False .closed).Pr ((fun y => y.2.2 ∧ (held true (changed k) : W.Record).Names y.1 ∧ Setting.party _ y.1.q y.1.e ∉ W.corrupt) <$> W.plays Prod.fst B) = 1 ∧
    (plain.beside 25 False .closed).Pr (W.harms Prod.fst B) = 0 ∧ forgers (W.plays Prod.fst B) = 0 ∧
      (plain.beside 25 True .closed).Pr (W.clash Prod.fst B) = 0 := by
  intro x hx k hk W B
  have st : (held false leaves : W.Record).Stands (false, total x.1 (changed k)) true := other_held hk (fits x hx).2.1 (by decide) _ _ (total_ne hk).symm
  have run := played (W := W) (kid := Prod.fst) (keep := stays) (B := B) (acts (secretAt (mem_singleton_self _)) <| acts recordAt <| acts recordAt <|
    acts (complainAt (by simp) st) <| acts (otherAt (by simp) st List.mem_cons_self (passes (.inl (.inl rfl)))) <|
    acts (opensAt (r := held false leaves) (by simp) List.mem_cons_self hk) .ret) (passes (.inr List.mem_cons_self))
  rw [playsBy_stays] at run
  have f := forgers_zero run
  have c : (plain.beside 25 True .closed).Pr (W.clash Prod.fst B) = 0 := (run.pr _ _).trans (if_neg (no_clashing _))
  exact ⟨(run.pr _ _).trans (if_pos ⟨trivial, ⟨st.2.1, hk, opens_own _ _ (st.2.1.2.2 k hk), changed_ne⟩, st.1⟩),
    le_antisymm ((lasting _ _ W plain _ _ _ _ _ B spell_injective).trans_eq ((congrArg₂ (· + ·) f c).trans (add_zero 0))) ENNReal.toReal_nonneg, f, c⟩

end Pingo.Robust.Witness.Many
