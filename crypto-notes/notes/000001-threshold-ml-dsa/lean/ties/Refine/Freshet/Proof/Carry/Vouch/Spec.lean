import Refine.Freshet.Statement.Prepare.Relay
import Refine.Freshet.Proof.Bridge.Records
/-! # The vouch in two parts: the table, then the rows -/
noncomputable section
namespace Refine.Freshet.Whole.Vouch
open Aeneas.Std (Slice U8)
open Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals SeedsFit)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open Refine.Freshet.Prepare.Laying
variable {O O' : Oracles} {g : Group} {x z : Prepare.Opened} {req : Bytes} {τ : Table}

/-- The tests of a vouch up to its table. -/
def tabulate (O : Oracles) (g : Group) (x : Prepare.Opened) (req : Bytes) : Except Spec.Abort Table := do
  let s := x.session; let a := 51 * s.shape.keys * x.plan.makers.length
  s.on g
  if req.length ≠ a + 774 * s.shape.views then .error .Malformed else
  let keys ← (x.plan.keys O g s.sid x.sorted x.digests req).mapError fun _ => .Opening
  let T ← tableFrom O g s.shape x.digest keys x.base (req.drop a)
  if ∃ v < s.shape.views, (T.entry v).nonce ≠ noNonce ∧ x.nonces.length ≤ (T.entry v).nonce then .error .Nonces else pure T
def rowsFor (O : Oracles) (g : Group) (x : Prepare.Opened) (columns : List Bytes) (own : Bytes) : Except Spec.Abort (List Vals) :=
  if x.columns[x.session.me - 1]! = [] then x.decodeRows O g columns own else pure x.rows

theorem tabulate_ok (h : tabulate O g x req = .ok τ) : let sh := x.session.shape; let a := 51 * sh.keys * x.plan.makers.length
    req.length = a + 774 * sh.views ∧ (∀ v < sh.views, (τ.entry v).nonce ≠ noNonce → (τ.entry v).nonce < x.nonces.length) ∧
    ∃ keys, x.plan.keys O g x.session.sid x.sorted x.digests req = .ok keys ∧ tableFrom O g sh x.digest keys x.base (req.drop a) = .ok τ := by
  unfold tabulate at h
  obtain ⟨_, -, h⟩ := bind_ok h
  split at h
  · cases h
  rename_i len
  obtain ⟨keys, k, h⟩ := bind_ok h
  obtain ⟨T, t, h⟩ := bind_ok h
  split at h
  · cases h
  rename_i c
  cases h
  refine ⟨not_not.1 len, fun v hv ne => not_le.1 fun l => c ⟨v, hv, ne, l⟩, keys, ?_, t⟩
  revert k; cases x.plan.keys O g x.session.sid x.sorted x.digests req <;> intro k <;> cases k; rfl
theorem tabulate_congr (same : z.session = x.session ∧ z.digests = x.digests ∧ z.sorted = x.sorted ∧ z.base = x.base ∧ z.plan = x.plan ∧
      z.digest = x.digest ∧ z.nonces.length = x.nonces.length)
    (h : let sh := x.session.shape; let a := 51 * sh.keys * x.plan.makers.length; req.length = a + 774 * sh.views →
      x.plan.keys O' g x.session.sid x.sorted x.digests req = x.plan.keys O g x.session.sid x.sorted x.digests req ∧
      ∀ keys, x.plan.keys O g x.session.sid x.sorted x.digests req = .ok keys →
        tableFrom O' g sh x.digest keys x.base (req.drop a) = tableFrom O g sh x.digest keys x.base (req.drop a)) :
    tabulate O' g z req = tabulate O g x req := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := same
  simp only [tabulate, e1, e2, e3, e4, e5, e6, e7]
  refine bind_congr fun _ => ?_
  split
  · rfl
  rename_i len
  obtain ⟨k, t⟩ := h (not_not.1 len)
  rw [k]
  cases e : x.plan.keys O g x.session.sid x.sorted x.digests req with
  | error _ => rfl
  | ok keys => simp only [Except.mapError, bind, Except.bind, t keys e]
theorem table_ok {s : Spec.Setting} {y : Bytes} (h : readTable O s y = .ok τ) (ht : τ.terms.Ok τ.s) (hb : τ.base.length = τ.s.t) : τ.Ok ∧ τ.bytes = y ∧
    τ.tab = bytesG O "freshet/table" (le 1 s.n ++ y) 64 := by
  rw [readTable] at h
  obtain ⟨u, -, h⟩ := bind_ok h
  dsimp only at h
  split_ifs at h with c1 c2 c3
  cases h
  exact ⟨⟨ht, not_not.1 (not_or.1 c1).2, hb, not_not.1 (not_or.1 c1).1, c2⟩, rfl, rfl⟩

variable [Lock] {columns : List Bytes} {seed lasting : Bytes}
/-- What a vouch leaves, from its table, the seed of the holding and the rows. -/
def finished (g : Group) (x : Prepare.Opened) (τ : Table) (own : Bytes) (rows : List Vals) : Finished :=
  ⟨τ, holdingHead x.session.me τ.tab own x.keys ++ (List.range x.session.shape.views).flatMap fun v => x.record g rows v (τ.entry v).nonce,
    vouchBody g.m τ.tab τ.terms⟩
theorem vouch_eq : x.vouch O g req columns seed lasting = tabulate O g x req >>= fun τ =>
    finished g x τ (onceSeed O seed lasting τ.tab x.session.me) <$> rowsFor O g x columns (onceSeed O seed lasting τ.tab x.session.me) := by
  unfold Opened.vouch tabulate
  dsimp only
  rw [LawfulMonad.bind_assoc]
  refine bind_congr (m := Except Spec.Abort) fun _ => ?_
  split
  · rfl
  rw [LawfulMonad.bind_assoc]
  refine bind_congr (m := Except Spec.Abort) fun keys => ?_
  rw [LawfulMonad.bind_assoc]
  refine bind_congr (m := Except Spec.Abort) fun T => ?_
  split
  · rfl
  refine Eq.trans ?_ (LawfulMonad.pure_bind _ _).symm
  unfold rowsFor
  split <;> rw [map_eq_pure_bind] <;> rfl
/-- The sizes on which a holding loads. -/
structure Sizes (g : Group) (x : Prepare.Opened) : Prop where
  (ok : g.s.Ok) (me : x.session.me ∈ g.s.parties) (fits : x.session.shape.Fits g) (digest : x.digest.length = 64)
  (sums : x.plan.sums.length = x.session.shape.keys) (base : x.base.length = g.s.t) (small : ∀ b ∈ x.base, b < 256)
  (keys : x.keys.length = g.s.width * x.session.shape.keys) (nonces : ∀ y ∈ x.nonces, y.length = g.s.width)
/-- The holding that a vouch writes. -/
structure Wrote (g : Group) (x : Prepare.Opened) (τ : Table) (own : Bytes) (rows : List Vals) (h : Holding) : Prop where
  (load : load τ (finished g x τ own rows).holding = .ok h) (me : h.me = x.session.me) (tab : h.tab = τ.tab) (own : cut h.bytes 65 32 = own)
  (first : h.first = .replicate τ.terms.views (zeros 64)) (second : h.second = .replicate τ.terms.views (zeros 64))
  (reads : ∀ p < x.session.shape.views, (∀ k n, k + n ≤ 4 → h.parts τ p k n = .ok
      ((List.range' k n).flatMap fun k => rows.map (ofVals · (36 * p + 9 * k)),
        (List.range' k n).flatMap fun k => (rowsAt x.columns x.base).map (ofVals · (36 * p + 9 * k)))) ∧
    List.ofFn (h.keyShare τ p) = cut x.keys (g.s.width * (p / x.session.shape.span)) g.s.width ∧
    ((τ.entry p).nonce ≠ noNonce → List.ofFn (h.nonceShare τ p) = x.nonces[(τ.entry p).nonce]!))
theorem wrote (sz : Sizes g x) (ht : tabulate O g x req = .ok τ) (hl : τ.tab.length = 64) {rows : List Vals}
    (hr : rowsFor O g x columns (onceSeed O seed lasting τ.tab x.session.me) = .ok rows) (len : rows.length = g.s.f + 1) :
    ∃ h, Wrote g x τ (onceSeed O seed lasting τ.tab x.session.me) rows h := by
  have e : x.vouch O g req columns seed lasting = .ok (finished g x τ (onceSeed O seed lasting τ.tab x.session.me) rows) := by
    rw [vouch_eq, ht]; simp only [bind, Except.bind, hr]; rfl
  have eo : cut (finished g x τ (onceSeed O seed lasting τ.tab x.session.me) rows).holding 65 32 = onceSeed O seed lasting τ.tab x.session.me := by
    simp only [finished, holdingHead, List.append_assoc]
    rw [← List.append_assoc]; exact cut_at _ _ _ (by simp [hl]) (bytesG_length _ _ _)
  obtain ⟨-, -, h, ld, me, rd⟩ := records O g x req columns seed lasting _ rows sz.ok sz.me sz.fits e (by rw [eo]; exact hr) len sz.digest
    sz.sums sz.base sz.small sz.keys sz.nonces
  have ld' := ld
  rw [load] at ld'
  split_ifs at ld'
  cases ld'
  exact ⟨_, ld, me, rfl, eo, rfl, rfl, rd⟩
/-- The step on an opened state. -/
theorem step_eq {sh me} {c : Slice U8} {cols : Refine.RangeKeys.Strings} : step O g sh me seed lasting (.opened x) (.vouch c cols) =
    match tabulate O g x (bytes c.val) with
    | .error e => (.gone, some (.error e))
    | .ok τ => let own := onceSeed O seed lasting τ.tab x.session.me
      match rowsFor O g x (owned cols.val) own with
      | .error e => (.gone, some (.error e))
      | .ok rows => match load τ (finished g x τ own rows).holding with
        | .error e => (.gone, some (.error e))
        | .ok h => (.voter τ h, some (.ok ([τ.bytes], some (stringOf g me (vouchBody g.m τ.tab τ.terms))))) := by
  rw [step, vouch_eq]
  cases tabulate O g x (bytes c.val) with
  | error e => rfl
  | ok τ =>
    simp only [bind, Except.bind]
    cases rowsFor O g x (owned cols.val) (onceSeed O seed lasting τ.tab x.session.me) with
    | error e => rfl
    | ok rows =>
      simp only [Functor.map, Except.map]
      cases e : load τ (finished g x τ (onceSeed O seed lasting τ.tab x.session.me) rows).holding <;> simp only [finished] at e ⊢ <;> rw [e] <;> rfl

end Refine.Freshet.Whole.Vouch
