import MoulinTables.Proof.Engine.Opened.TrueInner

/-! # The relation between the two sides, and the tables -/
noncomputable section
namespace MoulinTables.Opened.Sides
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Common.Prog Flat
open Setup.Setting (Serves Gate Look Draw naming)
open MoulinTables.Run.Local (onto)
open Func (swap Uses Agree Kept Known)
open Sim (flat Within)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting}
variable {B : Type} {RB : B → Type} (T : Serves G S.short P) {Z : P.Simulator B RB} (F : P.Dg → S.short.Fn) (g : S.long.Streams) (τ : Y.Book)
  (f : (c : Cell S P) → S.short.Ans c.label)

/-- The function with the values `f` on labels of seeds. -/
def merge : P.Dg → S.short.Fn := fun x κ l => match l with
  | .inl (.seed rid U) => f (x, κ, rid, U)
  | l => F x κ l
theorem merge_other (x κ) (l : S.short.Label) (h : ∀ rid U, l ≠ .inl (.seed rid U)) : merge F f x κ l = F x κ l := by
  rcases l with (_ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl (h _ _)
theorem at_other (x v hid) (E : S.short.Fn) (l : S.short.Label) (h : ∀ rid U, l ≠ .inl (.seed rid U)) :
    (naming T (merge F f) x v hid).at E l = (naming T F x v hid).at E l := by
  unfold Keying.Named.at
  generalize S.short.keyOf l = w
  rcases w with U | a | U
  · exact merge_other F f _ _ l h
  · rfl
  · by_cases c : U ∈ G.family <;> simp only [Setup.Setting.naming, c, dite_true, dite_false, merge_other F f _ _ l h]
/-- The table that named keys give. -/
def table (k : S.short.Named) (p : G.Program) : G.Table :=
  Answers.table fun u => S.read p u (given {G.plus} (Classical.arbitrary _) τ g k (.inl u))
/-- What a program reads under a name and a known seed. -/
def read (κ : P.Dg × (G.Sets → S.Key)) (p : G.Program) (rid : G.Dg) (U : G.Sets) : Seeded G :=
  S.read p (.seed rid U) (S.lengthened τ (.inl (.seed rid U)) (f (κ.1, κ.2 U, rid, U)))
theorem seed_hidden (U : G.Sets) : (Sum.inl U : G.KeyName) ∈ hiddenKeys {G.plus} ↔ U = G.plus := by simp [hiddenKeys]
theorem given_seed (x v hid rid U) (h : U ≠ G.plus) (p) : S.read p (.seed rid U)
    (given {G.plus} (Classical.arbitrary _) τ g (naming T (merge F f) x v hid) (.inl (.seed rid U))) = read τ f (x, seeds T v.1 hid) p rid U := by
  exact congrArg (S.read p (.seed rid U)) (if_neg (mt (seed_hidden U).1 h))
theorem given_plus (τ' : Y.Book) (k k' : S.short.Named) (rid) : given {G.plus} (Classical.arbitrary _) τ g k (.inl (.seed rid G.plus)) =
    given {G.plus} (Classical.arbitrary _) τ' g k' (.inl (.seed rid G.plus)) := by
  exact (if_pos ((seed_hidden _).2 rfl)).trans (if_pos ((seed_hidden _).2 rfl)).symm
theorem given_other (τ' : Y.Book) (x v hid) (u : G.Use) (h : ∀ rid U, u ≠ .seed rid U) :
    given {G.plus} (Classical.arbitrary _) τ g (naming T (merge F f) x v hid) (.inl u) =
      given {G.plus} (Classical.arbitrary _) τ' g (naming T F x v hid) (.inl u) := by
  rw [Specified.given, Specified.given, at_other T F f x v hid _ _ fun rid U e => h rid U (Sum.inl.inj e)]
  refine ite_congr rfl (fun _ => rfl) fun _ => Prod.ext (funext fun k => ?_) rfl
  have z : (S.reach (.inl u)).keys = 0 := by
    by_contra c
    obtain ⟨n, U, e⟩ := S.seeds u c
    exact h n U e
  exact absurd k.2 (by omega)
/-- Two tables agree under labels of other kinds and under the seed of `C⁺`. -/
structure Alike (t t' : G.Table) : Prop where
  (join : t.join = t'.join) (pad : t.pad = t'.pad) (verdict : t.verdict = t'.verdict) (cover : t.cover = t'.cover)
  (src : ∀ rid, t.src rid G.plus = t'.src rid G.plus) (side : ∀ rid, t.side rid G.plus = t'.side rid G.plus)
  (blind : ∀ rid, t.blind rid G.plus = t'.blind rid G.plus)
theorem alike_first (τ' : Y.Book) (x v hid p) : Alike (table g τ (naming T (merge F f) x v hid) p) (table g τ' (naming T F x v hid) p) := by
  have o (u : G.Use) (h : ∀ rid U, u ≠ .seed rid U) := congrArg (S.read p u) (given_other T F g τ f τ' x v hid u h)
  have s (rid) := congrArg (S.read p (.seed rid G.plus)) (given_plus g τ τ' (naming T (merge F f) x v hid) (naming T F x v hid) rid)
  exact ⟨funext₃ fun _ _ _ => o _ nofun, funext₃ fun _ _ _ => o _ nofun, funext₃ fun _ _ _ => o _ nofun, funext₃ fun _ _ _ => o _ nofun,
    fun rid => congrArg (·.1) (s rid), fun rid => congrArg (·.2.1) (s rid), fun rid => congrArg (·.2.2) (s rid)⟩
theorem alike_patch {t : G.Program → G.Table} {k : G.Program → G.Table} (h : ∀ p, Alike (t p) (k p)) (p rid a q) : Alike (t q) (patch p rid a k q) := by
  by_cases e : q = p
  · subst e
    have u {β : Type} (m : G.Dg → G.Sets → β) (b : G.Sets → β) (r) : update m rid (pick (m rid G.plus) b) r G.plus = m r G.plus := by
      by_cases c : r = rid
      · subst c; simp [pick]
      · rw [update_of_ne c]
    simp only [patch, update_self]
    exact ⟨(h q).join, (h q).pad, (h q).verdict, (h q).cover, fun r => ((h q).src r).trans (u ..).symm, fun r => ((h q).side r).trans (u ..).symm,
      fun r => ((h q).blind r).trans (u ..).symm⟩
  · simpa only [patch, update_of_ne e] using h q
theorem flat_ext {t t' : G.Table} (h : Alike t t') {rid} (a : t.src rid = t'.src rid) (b : t.side rid = t'.side rid) (c : t.blind rid = t'.blind rid) :
    flat t rid = flat t' rid := by
  simp only [flat, a, b, c, h.join, h.pad, h.verdict, h.cover]
/-- After the patch the tables agree under the name. -/
theorem flat_patch {x v hid} {k : G.Program → G.Table} (h : ∀ p, Alike (table g τ (naming T (merge F f) x v hid) p) (k p)) (p rid)
    (a : G.Sets → Seeded G) (e : ∀ U, U ≠ G.plus → a U = read τ f (x, seeds T v.1 hid) p rid U) :
    flat (table g τ (naming T (merge F f) x v hid) p) rid = flat (patch p rid a k p) rid := by
  have u {β : Type} (m : G.Sets → β) (b : β) (w : Seeded G → β) (h₁ : m G.plus = b)
      (h₂ : ∀ U, U ≠ G.plus → m U = w (read τ f (x, seeds T v.1 hid) p rid U)) : m = pick b fun U => w (a U) := funext fun U => by
    rw [pick]; split_ifs with c
    exacts [c ▸ h₁, (h₂ U c).trans (congrArg w (e U c).symm)]
  refine flat_ext (alike_patch h ..) ?_ ?_ ?_ <;> simp only [patch, update_self]
  · exact u _ _ (·.1) ((h p).src rid) fun U c => congrArg (·.1) (given_seed T F g τ f x v hid rid U c p)
  · exact u _ _ (·.2.1) ((h p).side rid) fun U c => congrArg (·.2.1) (given_seed T F g τ f x v hid rid U c p)
  · exact u _ _ (·.2.2) ((h p).blind rid) fun U c => congrArg (·.2.2) (given_seed T F g τ f x v hid rid U c p)
theorem flat_patch_ne {k : G.Program → G.Table} (p rid a) {y : G.Program × G.Dg} (h : y ≠ (p, rid)) : flat (patch p rid a k y.1) y.2 = flat (k y.1) y.2 := by
  obtain ⟨q, r⟩ := y
  by_cases e : q = p
  · subst e
    have c : r ≠ rid := fun c => h (c ▸ rfl)
    simp only [patch, update_self, flat, update_of_ne c]
  · simp only [patch, update_of_ne e]

variable (S Z) in
abbrev Left := (Z.σ × P.Func) × ((G.Desk × G.Sim) × Option S.short.Named) × G.Func
variable (S Z) in
abbrev Right := Clerk S Z × G.Func × Keys S P
/-- Before an admission: equal states, with no salt, no run and no record. -/
structure Early (l : Left S Z) (r : Right S Z) : Prop where
  (eq : l = (r.1.1, (r.1.2.1, none), r.2.1)) (named : r.1.2.2 = none) (sim : r.1.2.1.2.known = none) (func : r.2.1.known = none)
  (count : ∀ i, r.1.2.1.1.count i = 0) (salt : ∀ i, r.2.1.salt i = none) (runs : Within (fun _ => False) r.1.2.1.2) (uses : ∀ p rid, ¬ Uses r.2.1 p rid)
/-- After it: the left side holds the whole tables, and the right side agrees with them under the names in use. -/
structure After (x : P.Dg) (v : (P.S → P.K) × P.Streams) (hid : P.S → P.K) (k : G.Program → G.Table) (l : Left S Z) (r : Right S Z) : Prop where
  eq : l = (r.1.1, ((r.1.2.1.1, onto (some (table g τ (naming T (merge F f) x v hid))) r.1.2.1.2), some (naming T (merge F f) x v hid)),
    swap (some fun p => (table g τ (naming T (merge F f) x v hid) p).src) r.2.1)
  (named : r.1.2.2 = some (naming T F x v hid)) (keys : r.2.2 = some (x, seeds T v.1 hid)) (sim : r.1.2.1.2.known = some k)
  alike : ∀ p, Alike (table g τ (naming T (merge F f) x v hid) p) (k p)
  runs : Within (fun y => flat (table g τ (naming T (merge F f) x v hid) y.1) y.2 = flat (k y.1) y.2) r.1.2.1.2
  agree : Agree (some fun p => (table g τ (naming T (merge F f) x v hid) p).src) r.2.1
  salt : ∀ i, r.1.2.1.1.count i = 0 → r.2.1.salt i = none
def Rel (l : Left S Z) (r : Right S Z) : Prop := Early l r ∨ ∃ x v hid k, After T F g τ f x v hid k l r

end MoulinTables.Opened.Sides
