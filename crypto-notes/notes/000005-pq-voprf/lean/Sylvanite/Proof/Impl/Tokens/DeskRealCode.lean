import Sylvanite.Proof.Impl.Tokens.DeskRealEngine
import Sylvanite.Proof.Impl.Tokens.Host
import Sylvanite.Proof.Impl.Tokens.Dated
import Sylvanite.Proof.Impl.Tokens.Lists
import Sylvanite.Proof.Impl.Tokens.UnlinkTie
/-!
Specifications of the helper functions of desk.rs: its constants, `Sound` configurations, record names, shelves, due
times, opening, answers, dates and the lease record.
-/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Tok.Desk
open Impl Impl.Tok Impl.Tok.Cl Engine Tok.Ind

theorem nums : desk.LEASE = 4#u8 ∧ desk.BAR = 5#u8 ∧ desk.DAY = 86400#u64 ∧ desk.OPEN = 3600#u64 ∧ desk.CLOSE = 7200#u64 ∧
    desk.LIFE = 3600#u64 ∧ engine.SLACK = 300#u64 ∧ desk.IDLE = 0#u8 ∧ desk.PASS = 1#u8 ∧ desk.WORK = 2#u8 ∧ desk.LIST = 3#u8 ∧
    desk.BARRING = 4#u8 ∧ desk.PEEK = 5#u8 ∧ desk.TAKE = 6#u8 ∧ desk.UNBAR = 7#u8 ∧ desk.BARRED = 8#u8 ∧ desk.RELEASE = 9#u8 := by
  unfold desk.LEASE desk.BAR desk.DAY desk.OPEN desk.CLOSE desk.LIFE engine.SLACK desk.IDLE desk.PASS desk.WORK desk.LIST
    desk.BARRING desk.PEEK desk.TAKE desk.UNBAR desk.BARRED desk.RELEASE
  simp

/-- Sizes that `name` needs, and the range of the period. -/
structure Sound (c : accept.Config) : Prop where
  issuer : c.issuer.length ≤ 65535
  cells : c.cells.length ≤ 16
  cell : ∀ x ∈ c.cells.val, x.info.length < 2 ^ 16 ∧ x.extensions.length < 2 ^ 16
  period : 86400 ≤ c.period.val ∧ c.period.val ≤ 2 ^ 32

theorem roomy_spec (c : accept.Config) : desk.roomy c ⦃ r => r = true ↔
    86400 ≤ c.period.val ∧ c.period.val ≤ 2 ^ 32 ∧ 2 * c.cells.length ≤ c.failures.val ⦄ := by
  unfold desk.roomy
  simp only [nums]
  step*

/-- Kind, shelf (for tokens), type, layout and issuer. -/
def nameB (c : accept.Config) (r s : U8) : Bytes := r.bv :: (if r = 2#u8 then s else 0#u8).bv ::
  (be 2 c.kind.value.val ++ Host.layout c ++ bytesV c.issuer.val)

theorem name_spec {c : accept.Config} (h : Sound c) (r s : U8) : desk.name c r s ⦃ x => vV x = nameB c r s ⦄ := by
  have l : desk.layout c ⦃ r => bytesV r.val = Host.layout c ⦄ := Host.layout_spec c h.cells h.cell
  have := h.issuer
  unfold desk.name nameB
  rw [recs.2.2.1]
  step as ⟨a, ha⟩
  have : c.issuer.deref.length = c.issuer.length := by simp [alloc.vec.Vec.deref]
  split
  all_goals
    step as ⟨a', ha'⟩
    have : a'.length = 2 := by simp [ha, ha']
    step with put16_spec as ⟨b, hb, lb⟩
    step with l as ⟨g, hg⟩; step as ⟨g', hg'⟩; step as ⟨y, hy⟩
    have : y.deref.length = 36 := by simp_all
    step as ⟨x, hx⟩
    rw [← hg]; simp_all [bytesV]

noncomputable def nm (c : accept.Config) (r s : U8) : Cl.V := (val (desk.name c r s)).getD (.new _)

theorem name_eq {c : accept.Config} (h : Sound c) (r s : U8) : desk.name c r s = .ok (nm c r s) ∧ vV (nm c r s) = nameB c r s := by
  obtain ⟨x, e, p⟩ := WP.spec_imp_exists (name_spec h r s)
  simp only [nm, e, Impl.Tok.Engine.val_ok, Option.getD_some, p, and_self]

theorem shelf_spec (c : accept.Config) (op : U8) (t : U64) (p : 0 < c.period.val) :
    desk.shelf c op t ⦃ r => r.val = (t.val / c.period.val + if op = 1#u8 then 1 else 0) % 3 ⦄ := by
  unfold desk.shelf
  rw [recs.2.2.2.2.2.1]
  step as ⟨a, ha⟩
  step as ⟨n, hn⟩
  rw [← ha]
  split
  · step as ⟨b, hb⟩; step as ⟨d, hd⟩; simp only [UScalar.cast_val_eq]; scalar_tac
  · simp only [bind_tc_ok, WP.spec_ok, UScalar.cast_val_eq]; scalar_tac

theorem due_spec {c : accept.Config} (h : 86400 ≤ c.period.val) (t : U64) :
    desk.due c t ⦃ r => r = true ↔ 3600 ≤ t.val % c.period.val ∧ t.val % c.period.val < c.period.val - 7200 ⦄ := by
  unfold desk.due
  simp only [nums]
  step*
  all_goals scalar_tac

theorem sat (a b : U64) : (core.num.U64.saturating_add a b).val = min (a.val + b.val) (2 ^ 64 - 1) := by
  show (BitVec.ofNat 64 (min (UScalar.max .U64) (a.val + b.val))).toNat = _
  have : UScalar.max .U64 = U64.max := by scalar_tac
  rw [BitVec.toNat_ofNat, this, U64.max_eq]; omega

/-- A pass that may go on finds `due` at every reading from its start to an hour later. -/
theorem opens_spec {c : accept.Config} (h : Sound c) (b now : U64) (hb : b.val < 2 ^ 63) : desk.opens c b now ⦃ r => r = true →
    now.val ≤ b.val + 3600 ∧ ∀ t : U64, b.val ≤ t.val → t.val ≤ b.val + 3600 → desk.due c t = .ok true ⦄ := by
  have p := h.period
  have s := sat b 3600#u64
  unfold desk.opens
  simp only [nums, lift, bind_tc_ok]
  generalize core.num.U64.saturating_add b 3600#u64 = e at *
  have s : e.val = b.val + 3600 := s.trans (min_eq_left (by change b.val + 3600 ≤ _; omega))
  step with due_spec h.period.1 as ⟨x, hx⟩
  split
  swap; · simp
  step with due_spec h.period.1 as ⟨y, hy⟩
  split
  swap; · simp
  have x₁ := hx.1 ‹_›
  have y₁ := hy.1 ‹_›
  refine (WP.spec_ok _).2 fun q => ⟨s ▸ of_decide_eq_true q, fun t t₁ t₂ => ?_⟩
  obtain ⟨z, ez, pz⟩ := WP.spec_imp_exists (due_spec h.period.1 t)
  have m (d) (a : d ≤ 3600) : (b.val + d) % c.period.val = b.val % c.period.val + d := by
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [s, m _ le_rfl] at y₁
  rw [ez, pz.2 (by rw [show t.val = b.val + (t.val - b.val) by omega, m _ (by omega)]; omega)]

theorem answers_spec {K St} (d : desk.Desk K St) (status : U64) (r : Bool) (s n x : Slice U8) : desk.answers d status r s n x ⦃ b => b = true ↔
    (status.val = 401 ∧ r = false ∧ (bytesV s.val = ascii "https" ∨
      bytesV n.val ∈ [ascii "127.0.0.1", ascii "[::1]", ascii "localhost"])) ∧ bytesV x.val = vV d.site ⦄ := by
  unfold desk.answers
  step with Host.answers_spec as ⟨a, ha⟩
  split
  · step as ⟨b, hb⟩; simp_all [alloc.vec.Vec.deref]
  · simp_all

private theorem dates {t p a b f d g g' δ w x y m : ℕ} (ht : t + p + y ≤ m) (hb : b = t - a)
    (hf : f = min (b + p) m) (hd : d = f - x) (hg : g = min (δ + w) m) (hg' : g' = min (f + y) m) :
    (d ≤ g ∧ δ ≤ g') ↔ (t - a + p - x ≤ δ + w ∧ δ ≤ t - a + p + y) := by omega

/-- The date is at most a window before the last start of a refill, and at most a day after the end of the period. -/
theorem timely_spec {c : accept.Config} (h : Sound c) (t : U64) (ht : t.val < 2 ^ 63) (x : Slice U8) : desk.timely c t x ⦃ r => r = true ↔
    ∃ δ rest, bytes.get64 x = .ok (some (δ, rest)) ∧ t.val - t.val % c.period.val + c.period.val - 7200 ≤ δ.val + c.window.val ∧
      δ.val ≤ t.val - t.val % c.period.val + c.period.val + 86400 ⦄ := by
  have := h.period
  have := Nat.mod_le t.val c.period.val
  obtain ⟨o, e, -⟩ := WP.spec_imp_exists (get64_spec x)
  unfold desk.timely
  simp only [nums, e, lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hf := sat b c.period
  generalize core.num.U64.saturating_add b c.period = f at *
  rcases o with _ | ⟨δ, rest⟩
  · simp
  simp only [uncurry]
  step as ⟨d, hd⟩
  have z := dates (y := 86400) (by omega) hb hf hd (sat δ c.window) (sat f 86400#u64)
  rw [← ha]
  split <;> rename_i q <;> simp only [WP.spec_ok, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq,
    UScalar.le_equiv, Bool.false_eq_true, false_iff] at q ⊢
  · exact ⟨fun x => ⟨_, _, ⟨rfl, rfl⟩, z.1 ⟨q, x⟩⟩, fun ⟨_, _, ⟨y, _⟩, x⟩ => (z.2 (y ▸ x)).2⟩
  · rintro ⟨_, _, ⟨rfl, -⟩, x⟩; exact q (z.2 x).1

theorem filed_total {c : accept.Config} (h : Sound c) (t : U64) (ht : t.val < 2 ^ 63) (ev) : ∃ y, desk.filed c t ev = .ok y := by
  cases ev <;> simp only [desk.filed]
  case Bytes x =>
    obtain ⟨b, e, -⟩ := WP.spec_imp_exists (timely_spec h t ht x.deref)
    rw [e, bind_tc_ok]; cases b <;> exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

/-- The record of the lease. -/
def enc (x : ℕ × ℕ) : Bytes := if x = (0, 0) then [] else be 8 x.1 ++ be 8 x.2
noncomputable def lt (v u : ℕ) : Cl.V := (toVec (be 8 v ++ be 8 u)).getD (.new _)

theorem lease_text_eq (v u : U64) : desk.lease_text v u = .ok (lt v.val u.val) ∧ vV (lt v.val u.val) = be 8 v.val ++ be 8 u.val := by
  have : desk.lease_text v u ⦃ r => vV r = be 8 v.val ++ be 8 u.val ⦄ := by
    unfold desk.lease_text
    step with put64_spec as ⟨a, ha, la⟩
    step with put64_spec as ⟨b, hb, lb⟩
    rw [vV, hb, ha]; rfl
  obtain ⟨x, e, p⟩ := WP.spec_imp_exists this
  have : lt v.val u.val = x := by rw [lt, ← p, vV, Impl.Tok.Engine.toVec_bytes]; rfl
  exact ⟨this ▸ e, this ▸ p⟩

theorem read_lease_spec (b : Slice U8) {x : ℕ × ℕ} (e : bytesV b.val = enc x) (h : x.1 < 2 ^ 63 + 64 ∧ x.2 < 2 ^ 64) :
    desk.read_lease b ⦃ r => ∃ v u : U64, r = some (v, u) ∧ v.val = x.1 ∧ u.val = x.2 ⦄ := by
  have l := congrArg List.length e
  unfold desk.read_lease
  unfold enc at e l
  dsimp only
  split at e <;> rename_i z <;> simp only [z, if_true, if_false, bytesV_len, List.length_append, length_be, List.length_nil] at l
  · rw [if_pos (by scalar_tac)]; exact (WP.spec_ok _).2 ⟨_, _, rfl, by simp [z]⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨o, ho⟩
  rcases o with _ | ⟨v, r⟩
  · scalar_tac
  simp only [uncurry]
  step as ⟨o, ho'⟩
  have lr : r.length = 8 := by simp [ho.2.1]; scalar_tac
  rcases o with _ | ⟨u, r'⟩
  · scalar_tac
  have lr' : r'.length = 0 := by simp [ho'.2.1]; scalar_tac
  rw [ho.2.2, ho'.2.2, show bytesV r'.val = [] by simpa [bytesV] using lr', List.append_nil] at e
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
  have := be_inj (n := 8) (by scalar_tac) (by omega) e₁
  have := be_inj (n := 8) (by scalar_tac) (by omega) e₂
  simp only [uncurry]
  rw [if_pos (by scalar_tac)]
  have mx : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  step as ⟨m, hm⟩
  rw [if_pos (by scalar_tac)]
  exact (WP.spec_ok _).2 ⟨_, _, rfl, by assumption, by assumption⟩

end Sylvanite.Tok.Desk
