import Refine.Glaze.Statement.Listed
import Rust.GlazeDealer.Funs
/-! # The groups that parties and the coordinator build (dealer::group_plain and group_listed) -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Fips204 (R Rq real pkDecode)
open Mldsa (par vi IsMatrix AllRed)
open Argument (ParamsIs)

abbrev Params := glaze_proof.params.Params
abbrev Matrix (f : params.Format) := Vector (Vector Rq (par (setOf f)).l) (par (setOf f)).k
/-- The polynomials of a key, a share or a rest. -/
def polys (r : params.Row) : ℕ := (par (setOf r.format)).l + (par (setOf r.format)).k
/-- The public part holds a matrix A and the t1, tr and rho of its public key. A need not be the matrix of rho, which
Public::of_key and from_parts give. -/
structure KeyIs (f : params.Format) (p : fips.Public) (A : Matrix f) : Prop where
  pk : p.pk.length = (par (setOf f)).pkLen
  matrix : IsMatrix p.a A
  t1 : AllRed p.t1.val (par (setOf f)).k ∧ vi p.t1.val _ = (pkDecode (par (setOf f)) (text p.pk)).2
  tr : bytes p.tr.val = real.h (text p.pk) 64
  rho : bytes p.rho.val = (pkDecode (par (setOf f)) (text p.pk)).1
/-- The premise on what the caller passes: a key in the row's format is such a part, and a key in the other format has under
2^30 bytes. -/
def Given (r : params.Row) (p : fips.Public) (A : Matrix r.format) : Prop :=
  (p.format = r.format → KeyIs r.format p A) ∧ p.pk.length < 2 ^ 30
/-- t0 has k polynomials or more, with entries of at most 2^12. -/
def Low (f : params.Format) (p : fips.Public) : Prop := (par (setOf f)).k ≤ p.t0.length ∧ ∀ x ∈ p.t0.val, ∀ v ∈ ip x, |v| ≤ 2 ^ 12
/-- The key has the row's format and a low t0, and u_0 is given, with l + k polynomials and entries below 2^36, just where the
row's key is recentred. -/
def Suits (r : params.Row) (p : fips.Public) (u : Option (List Ints)) : Prop :=
  (p.format = r.format ∧ Low r.format p) ∧ (u.isSome ↔ r.t.val < r.n.val ∧ 13 ≤ r.t.val) ∧
  ∀ x ∈ u, x.length = polys r ∧ ∀ a ∈ x, Small 36 (ip a)
/-- The argument has one of its two sets of parameters. -/
def Proved (π : Params) : Prop := ∃ L ∈ Argument.levels, ParamsIs π L
/-- The group on these parts, with the blocks of its row. -/
abbrev group (r : params.Row) (π : Params) (p : fips.Public) (u : Option (Vec Ints)) (d : params.Derived)
    (t : steer.Table) (s : nonce.Samplers) (tag : Option (Std.Array U8 65#usize)) : session.Group :=
  ⟨r, d, p, t, s, π, r.per_block, u, tag⟩

/-- **group_plain** never panics. It refuses a row outside the 31 with no number, and parts that do not suit the row. Else it gives
the group on these parts, which is Made. -/
def GroupsPlain : Prop := ∀ [Ext] r π p (u : Option (Vec Ints)) A, Words64 → Given r p A →
  dealer.group_plain r π p u ⦃ y => if IsRow r ∧ Suits r p (u.map (·.val)) ∧ Proved π then
    ∃ d t s L, y = .Ok ⟨group r π p u d t s none⟩ ∧ Made (group r π p u d t s none) A L else y = .Err .Unsupported ⦄
/-- The tables name the row and the tr of the key and read its t0, or the row is plain and takes none. -/
def Tables (r : params.Row) (p : fips.Public) : Option centred.Installed → Prop
  | some x => x.row = r.number ∧ x.tr = p.tr ∧ x.table.t0 = p.t0
  | none => r.dev0.val = 0
/-- install gave the tables on the bytes of the file, for this public part. -/
def Installed [Ext] (r : params.Row) (p : fips.Public) : Option (Slice U8) → Option centred.Installed → Prop
  | none, none => True
  | some b, some x => b.length < 2 ^ 61 ∧ ∃ l kept, centred.install p l r.number b kept = .ok (.Ok x)
  | _, _ => False
/-- **group_listed** never panics. It refuses a number of no row, tables of another row, tr or t0, a centred row with no
tables, and parts that do not suit the row. Else it gives the group on these parts, which is MadeListed if install gave the tables for this public part. Such tables
pass the test. -/
def GroupsListed : Prop := ∀ [Ext] n π p (u : Option (Vec Ints)) x, Words64 →
  ((∀ r, IsListed r → r.number ≠ n) → dealer.group_listed n π p u x = .ok (.Err .Unsupported)) ∧
  ∀ r A, IsListed r → r.number = n → Given r p A → (∀ b, Installed r p (some b) x → Tables r p x) ∧
    dealer.group_listed n π p u x ⦃ y =>
    if Tables r p x ∧ Suits r p (u.map (·.val)) ∧ Proved π then ∃ d t s L, let g := group r π p u d t s (x.map (·.«name»))
      y = .Ok ⟨g⟩ ∧ params.derive r = .ok d ∧ nonce.Samplers.new d = .ok s ∧
      (match x with | some i => t = i.table | none => steer.Table.new p r.dev2 d.cell = .ok t) ∧
      ∀ file, Installed r p file x → MadeListed g A L file
    else y = .Err .Unsupported ⦄
/-- **The makers of public parts meet the premise**: of_key on entries below 2^49, and from_parts on a t1 of 10 bits. -/
def Publics : Prop := Words64 → ∀ f rho, let P := par (setOf f); let A := Mldsa.matrixOf P real Mldsa.used (bytes rho.val)
  (∀ s : Slice Ints, P.l + P.k ≤ s.length → (∀ x ∈ s.val, Small 49 (ip x)) →
    let t := Fips204.add ((Fips204.matrixVectorNTT A ((Fips204.modq (.ofFn fun j => ip s.val[j.val]!)).map Fips204.ntt)).map Fips204.intt)
      (Fips204.modq (.ofFn fun r => ip s.val[P.l + r.val]!))
    fips.Public.of_key f rho s ⦃ p => p.format = f ∧ KeyIs f p A ∧ Low f p ∧ p.rho = rho ∧
      text p.pk = Fips204.pkEncode P (bytes rho.val) (t.map (·.map fun x => (Fips204.power2Round x).1)) ∧
      p.t0.val.map ip = (t.map (·.map fun x => (Fips204.power2Round x).2)).toList ⦄) ∧
  ∀ t1 t0 : Slice Ints, t1.length = P.k → (∀ x ∈ t1.val, ∀ v ∈ ip x, 0 ≤ v ∧ v < 2 ^ 10) →
    fips.Public.from_parts f rho t1 t0 ⦃ p => p.format = f ∧ KeyIs f p A ∧ p.rho = rho ∧
      p.t0.val = t0.val ∧ text p.pk = Fips204.pkEncode P (bytes rho.val) (.ofFn fun r => ip t1.val[r.val]!) ⦄

end Refine.Glaze.Dealer
