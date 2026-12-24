import Sylvanite.Spec.Code.Pw.LimitPlay
import Sylvanite.Proof.Impl.Pw.Ready
import Sylvanite.Witness.PremPw
/-! The contracts `HostSpec` and `LedgerSpec` cover all arguments. The library's host (`Local`) and failure count (`Entry`)
serve fewer calls. On the calls that harden.rs, limit.rs and ready.rs make, the difference does not show. As in those contracts,
storage, memory and the web server's generator do not fail, and steps run in turn. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Witness.PwLibrary
open Sylvanite.Pw Sylvanite.Pw.Limit Impl Impl.Pw
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK T : Type}

omit [Hashing 𝒪] in
private theorem bind_ok {α β} {x : Result α} {f : α → Result β} {b} (e : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all

/-! ### A host whose Argon2id serves valid costs and salts of 32 bytes -/

section
variable (I : host.Host η K St SK) (f : η → stretch.Stretch → Pw.Str → Pw.Str → Result (Res Buf × η))

/-- `f` answers as the Argon2id of `I` on valid costs, salts of 32 bytes and inputs below 2^20 bytes. -/
def Serves : Prop := ∀ h c (s y : Pw.Str), (stretchV c).ok → s.length = 32 → Pw.Small y.val → f h c s y = I.hard h c s y

/-- The test at the head of `Local::hard`. -/
def picky (h : η) (c : stretch.Stretch) (s y : Pw.Str) : Result (Res Buf × η) :=
  if (stretchV c).ok ∧ s.length = 32 then I.hard h c s y else .ok (.Err .Host, h)

omit [Hashing 𝒪] in
theorem picky_serves : Serves I (picky I) := fun _ _ _ _ a b _ => if_pos ⟨a, b⟩

/-- The contract for all arguments fails for such a host. -/
theorem picky_partial (h : η) : IsEmpty (HostSpec (𝒪 := 𝒪) { I with hard := picky I }) := ⟨fun H => by
  obtain ⟨_, e, _, z, -⟩ := WP.spec_imp_exists (H.hard h ⟨0#u32, 0#u32, 0#u32⟩ (str []) (str []))
  have : picky I h ⟨0#u32, 0#u32, 0#u32⟩ (str []) (str []) = .ok (.Err .Host, h) := if_neg fun a => absurd a.1 (by decide)
  cases Result.ok_injective (this.symm.trans e); cases z⟩

/-- The first steps do not call Argon2id, and the service calls only `shape` and `evaluate`. -/
theorem first_steps (I' : host.Host η K St SK) {C : Type} (IC : gate.Cache C) (IT : quota.Table T) :
    harden.enrol { I with hard := f } = harden.enrol I ∧ harden.rekey { I with hard := f } = harden.rekey I ∧
    harden.verify { I with hard := f } = harden.verify I ∧
    harden.serve { I' with shape := I.shape, evaluate := I.evaluate } IC IT = harden.serve I IC IT := ⟨rfl, rfl, rfl, rfl⟩

private theorem start_record {h w a x r n o h'} (e : harden.start I h w a x r n = .ok (.Ok o, h')) : o.2.record = r := by
  unfold harden.start at e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_ | _, -, e⟩ := bind_ok e <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] at e
  swap; · cases Result.ok_injective e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_ | _, -, e⟩ := bind_ok e <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] at e
  swap; · cases Result.ok_injective e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨⟨_ | _, _⟩, -, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
  swap; · cases Result.ok_injective e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨⟨_ | _, _, _⟩, -, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
  swap; · cases Result.ok_injective e
  obtain ⟨_, -, e⟩ := bind_ok e
  cases Result.ok_injective e; rfl

private theorem blank_costs {w : harden.Web K} {g r} (e : harden.blank w g = .ok r) : r.stretch = w.stretch := by
  unfold harden.blank at e
  iterate 3 obtain ⟨_, -, e⟩ := bind_ok e
  cases Result.ok_injective e; rfl

private theorem read_costs {b o} (e : stretch.Stretch.read b = .ok (.Ok o)) : (stretchV o.1).ok := by
  unfold stretch.Stretch.read at e
  iterate 3
    obtain ⟨⟨_, _⟩ | _, -, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
    swap; · cases Result.ok_injective e
  obtain ⟨r, z, e⟩ := bind_ok e
  obtain ⟨_, z', rfl⟩ := WP.spec_imp_exists (stretch_new_spec _ _ _)
  cases Result.ok_injective (z.symm.trans z')
  split at e <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] at e <;> cases Result.ok_injective e
  assumption

private theorem parse_costs {b r} (e : harden.Record.parse b = .ok (.Ok r)) : (stretchV r.stretch).ok := by
  unfold harden.Record.parse at e
  obtain ⟨⟨_, _⟩ | _, -, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
  swap; · cases Result.ok_injective e
  obtain ⟨_ | _, -, e⟩ := bind_ok e <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] at e
  swap; · cases Result.ok_injective e
  iterate 2
    obtain ⟨⟨_, _⟩ | _, -, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
    swap; · cases Result.ok_injective e
  obtain ⟨⟨_, _⟩ | _, z, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
  swap; · cases Result.ok_injective e
  obtain ⟨⟨_, _⟩ | _, -, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
  swap; · cases Result.ok_injective e
  obtain ⟨_ | _, -, e⟩ := bind_ok e <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] at e
  swap; · cases Result.ok_injective e
  iterate 3 obtain ⟨_, -, e⟩ := bind_ok e
  cases Result.ok_injective e; exact read_costs z

/-- If the web server's costs are valid, so are those of every session that a first step returns, on any stored record. -/
theorem valid_costs (h h') (w : harden.Web K) (hw : (stretchV w.stretch).ok) (a pw : Pw.Str) :
    (∀ keep o, harden.enrol I h w a pw keep = .ok (.Ok o, h') → (stretchV o.2.1.record.stretch).ok) ∧
    (∀ x o, harden.rekey I h w x = .ok (.Ok o, h') → (stretchV o.2.1.record.stretch).ok) ∧
    ∀ record o, harden.verify I h w a pw record = .ok (.Ok o, h') → (stretchV o.2.1.record.stretch).ok := by
  refine ⟨fun keep o e => ?_, fun x o e => ?_, fun record o e => ?_⟩
  · unfold harden.enrol at e
    iterate 2
      obtain ⟨⟨_ | _, _⟩, -, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
      swap; · cases Result.ok_injective e
    obtain ⟨_, b, e⟩ := bind_ok e
    obtain ⟨_ | _, -, e⟩ := bind_ok e <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] at e
    swap; · cases Result.ok_injective e
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨⟨⟨_, _⟩ | _, _⟩, s, e⟩ := bind_ok e <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e <;> cases Result.ok_injective e
    rwa [show _ = _ from start_record I s, blank_costs b]
  · unfold harden.rekey at e
    obtain ⟨_, b, e⟩ := bind_ok e
    iterate 2
      obtain ⟨_ | _, -, e⟩ := bind_ok e <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] at e
      swap; · cases Result.ok_injective e
    obtain ⟨⟨⟨_, _⟩ | _, _⟩, s, e⟩ := bind_ok e <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e <;> cases Result.ok_injective e
    rwa [show _ = _ from start_record I s, blank_costs b]
  · unfold harden.verify at e
    iterate 5 obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨_, b, e⟩ := bind_ok e
    obtain ⟨_ | _, d, e⟩ := bind_ok e <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] at e
    swap; · cases Result.ok_injective e
    iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨⟨⟨_, _⟩ | _, _⟩, s, e⟩ := bind_ok e <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e <;> cases Result.ok_injective e
    rw [show _ = _ from start_record I s]
    cases record
    · cases Result.ok_injective d; rwa [blank_costs b]
    · exact parse_costs d

variable {I f}

private theorem rw_eq (hf : Serves I f) (h c) (kref t x y : Pw.Str) (hc : (stretchV c).ok) (hk : Pw.Small kref.val)
    (ht : Pw.Small t.val) (hy : Pw.Small y.val) :
    envelope.rw { I with hard := f } h c kref t x y = envelope.rw I h c kref t x y := by
  unfold envelope.rw
  simp only [Std.lift, bind_tc_ok]
  obtain ⟨_, e0, h0⟩ := WP.spec_imp_exists (frame_spec (Array.make 4#usize [115#u8, 97#u8, 108#u8, 116#u8]).to_slice "salt"
    (by decide +kernel) (by simp))
  obtain ⟨_, e1, h1⟩ := WP.spec_imp_exists (put_spec _ _ _ _ kref h0 (by scalar_tac))
  obtain ⟨_, e2, h2⟩ := WP.spec_imp_exists (put_spec _ _ _ _ t h1 (by scalar_tac))
  obtain ⟨salt, e3, -, l⟩ := WP.spec_imp_exists (hash_spec _ _ _ _ 32#usize h2 (by scalar_tac) (by simp))
  simp only [e0, e1, e2, e3, bind_tc_ok, hf h c salt.deref y hc ((deref_len salt).trans l) hy]

/-- On a session with valid costs, the last steps give the results that they give under the contract for all arguments. -/
theorem last_steps (H : HostSpec I) (hf : Serves I f) (J : limit.Ledger T) (h l p) (x resp : Pw.Str) (stale) (hp : WaitingWf p)
    (hc : (stretchV p.record.stretch).ok) :
    harden.enrolled { I with hard := f } h p x resp = harden.enrolled I h p x resp ∧
    harden.verified { I with hard := f } h p stale resp = harden.verified I h p stale resp ∧
    limit.enrolled { I with hard := f } J h l p x resp = limit.enrolled I J h l p x resp ∧
    limit.verified { I with hard := f } J h l p stale resp = limit.verified I J h l p stale resp := by
  have r h (y : Buf) (hy : Pw.Small y.val) := rw_eq hf h _ p.record.kref.deref p.tag.deref p.x.deref y.deref hc
    (Pw.deref_val _ ▸ hp.kref) (Pw.deref_val _ ▸ hp.tag) (Pw.deref_val _ ▸ hy)
  have s h (y : Buf) (hy : Pw.Small y.val) : harden.sealed { I with hard := f } h p.account p.x p.tag p.record x y.deref =
      harden.sealed I h p.account p.x p.tag p.record x y.deref := by unfold harden.sealed; simp only [r h y hy]; rfl
  have o h (y : Buf) (hy : Pw.Small y.val) : harden.opened { I with hard := f } h p.account p.x p.tag p.record stale y.deref =
      harden.opened I h p.account p.x p.tag p.record stale y.deref := by unfold harden.opened; simp only [r h y hy]
  obtain ⟨⟨y, h₁⟩, e, -, k⟩ := WP.spec_imp_exists (agree_spec H h p.states resp hp.states)
  have e' : session.agree { I with hard := f } h p.states resp = .ok (y, h₁) := e
  unfold harden.enrolled harden.verified limit.enrolled limit.verified
  rcases y with y | _ <;> simp only [e, e', bind_tc_ok, uncurry_apply_pair, branch_ok, branch_err, and_self]
  simp only [s h₁ y (k y rfl), o h₁ y (k y rfl), and_self]
end

/-! ### A failure count with one entry -/

/-- The ledger holds one number, for server 0. Reads and writes alternate, and a read returns the number if it is at
most `cap`. -/
structure OneEntry (J : limit.Ledger T) where
  view : T → U64
  cap : T → ℕ
  held : T → Prop
  read : ∀ t, ¬ held t → (view t).val ≤ cap t →
    J.read t 0#usize ⦃ r t' => r = .Ok (view t) ∧ view t' = view t ∧ cap t ≤ cap t' ∧ held t' ⦄
  write : ∀ t x, held t → J.write t 0#usize x ⦃ r t' => r = .Ok () ∧ view t' = x ∧ cap t ≤ cap t' ∧ ¬ held t' ⦄

/-- The entry of a bucket that is empty at `now`. -/
def empty (r : quota.Rate) (now : U64) : ℕ := sat (now.val + sat (r.burst.val * r.every_ms.val))

namespace OneEntry
variable {J : limit.Ledger T} (S : OneEntry J)

/-- The stored number and the entry of a bucket that is empty at the time of the call are at most `cap`, and no write is due. -/
def Fits (l : limit.Limit T) : Prop :=
  (S.view l.ledger).val ≤ S.cap l.ledger ∧ empty l.rate l.now ≤ S.cap l.ledger ∧ ¬ S.held l.ledger

/-- The same number in the ledger in memory. -/
def asMap (l : limit.Limit T) : limit.Limit (ℕ → U64) := ⟨Function.update (fun _ => 0#u64) 0 (S.view l.ledger), l.rate, l.now⟩

/-- `x` returns what `y` returns, with a ledger that fits and holds the same number. -/
def Same {ρ} (x : Result (ρ × limit.Limit T)) (y : Result (ρ × limit.Limit (ℕ → U64))) : Prop :=
  x ⦃ r l => S.Fits l ∧ y = .ok (r, S.asMap l) ⦄

private theorem pair (l) (g : S.Fits l) : ∃ t, J.read l.ledger 0#usize = .ok (.Ok (S.view l.ledger), t) ∧
    ∀ x : U64, x.val ≤ S.cap l.ledger → ∃ t', J.write t 0#usize x = .ok (.Ok (), t') ∧ S.Fits { l with ledger := t' } ∧
      S.asMap { l with ledger := t' } = { S.asMap l with ledger := Function.update (S.asMap l).ledger 0 x } := by
  obtain ⟨⟨_, t⟩, e, rfl, -, a, b⟩ := WP.spec_imp_exists (S.read l.ledger g.2.2 g.1)
  refine ⟨t, e, fun x hx => ?_⟩
  obtain ⟨⟨_, t'⟩, e', rfl, c, d, n⟩ := WP.spec_imp_exists (S.write t x b)
  have c : S.view t' = x := c
  exact ⟨t', e', ⟨c ▸ hx.trans (a.trans d), g.2.1.trans (a.trans d), n⟩, by simp [asMap, c]⟩

private theorem map_read (l) : mapLedger.read (S.asMap l).ledger 0#usize = .ok (.Ok (S.view l.ledger), (S.asMap l).ledger) := rfl
private theorem map_write (t x) : mapLedger.write t 0#usize x = .ok (.Ok (), Function.update t 0 x) := rfl

theorem reserve (l) (g : S.Fits l) : S.Same (limit.reserve J l 0#usize) (limit.reserve mapLedger (S.asMap l) 0#usize) := by
  obtain ⟨t, e, w⟩ := S.pair l g
  obtain ⟨c, e2, g3⟩ := WP.spec_imp_exists (charge_spec (Array.make 2#usize [l.rate, l.rate])
    (Array.make 2#usize [S.view l.ledger, S.view l.ledger]) 1#u64 l.now)
  have e2' : quota.charge (Array.make 2#usize [(S.asMap l).rate, (S.asMap l).rate]) _ _ (S.asMap l).now = _ := e2
  unfold Same limit.reserve
  simp only [e, S.map_read, map_write, bind_tc_ok, uncurry_apply_pair, branch_ok, e2, e2']
  rcases c with new | er
  · obtain ⟨y, ey, hy⟩ := WP.spec_imp_exists (Array.index_usize_spec new 0#usize (by simp))
    have : y.val ≤ empty l.rate l.now := by
      simp only [resV_ok, Option.some.injEq, charge] at g3
      split at g3
      · rename_i m
        have := (Prod.mk.inj (Except.ok.inj g3)).1
        simp [Rate.charge, ratesV, rateV] at m this
        simp [hy, this, empty]; omega
      · cases g3
    obtain ⟨t', e', a, b⟩ := w y (this.trans g.2.1)
    simp only [ey, e', bind_tc_ok, uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair, b]
    exact ⟨a, trivial⟩
  · obtain ⟨t', e', a, b⟩ := w _ g.1
    simp only [e', bind_tc_ok, uncurry_apply_pair, branch_ok, WP.spec_ok, WP.uncurry'_pair, b]
    exact ⟨a, trivial⟩

theorem settle (l b) (g : S.Fits l) :
    limit.settle J l 0#usize b ⦃ l' => S.Fits l' ∧ limit.settle mapLedger (S.asMap l) 0#usize b = .ok (S.asMap l') ⦄ := by
  unfold limit.settle limit.give_back
  cases b
  · obtain ⟨t, e, w⟩ := S.pair l g
    obtain ⟨t', e', a, b⟩ := w (core.num.U64.saturating_sub (S.view l.ledger) l.rate.every_ms) <| le_trans (by
      simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
      exact (Nat.mod_le ..).trans (by omega)) g.1
    simp only [e, e', S.map_read, map_write, bind_tc_ok, uncurry_apply_pair, branch_ok, Std.lift, Bool.false_eq_true, if_false,
      WP.spec_ok, b]
    exact ⟨a, rfl⟩
  · exact (WP.spec_ok _).2 ⟨g, rfl⟩

theorem ready (l) (g : S.Fits l) : S.Same (ready.ready J l 0#usize) (ready.ready mapLedger (S.asMap l) 0#usize) := by
  obtain ⟨t, e, w⟩ := S.pair l g
  obtain ⟨t', e', a, b⟩ := w _ g.1
  obtain ⟨c, e2, -⟩ := WP.spec_imp_exists (charge_spec (Array.make 2#usize [l.rate, l.rate])
    (Array.make 2#usize [S.view l.ledger, S.view l.ledger]) 1#u64 l.now)
  have e2' : quota.charge (Array.make 2#usize [(S.asMap l).rate, (S.asMap l).rate]) _ _ (S.asMap l).now = _ := e2
  unfold Same ready.ready
  simp only [e, e', S.map_read, map_write, bind_tc_ok, uncurry_apply_pair, branch_ok, e2, e2']
  cases c <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok, WP.spec_ok, WP.uncurry'_pair, b] <;> exact ⟨a, trivial⟩

/-- A guarded step with its ledger read as a map. -/
def mapped {ρ} (x : Result (ρ × η × limit.Limit T)) : Result (ρ × η × limit.Limit (ℕ → U64)) := do
  let (r, h, l) ← x
  .ok (r, h, S.asMap l)

private theorem hearing_eq (I : host.Host η K St SK) (h l p resp) (g : S.Fits l) {ρ} (rest : η → Pw.Str → Result (Res ρ × η)) :
    S.mapped (hearing I J h l p resp >>= afterwards p rest) = hearing I mapLedger h (S.asMap l) p resp >>= afterwards p rest := by
  obtain ⟨⟨r, l₁⟩, e, g₁, e'⟩ := WP.spec_imp_exists (S.reserve l g)
  unfold hearing mapped
  rcases r with _ | _ <;> simp only [e, e', bind_tc_ok, uncurry_apply_pair, bind_assoc, afterwards]
  congr 1; funext ⟨y, h⟩
  simp only [uncurry_apply_pair, bind_assoc]
  congr 1; funext b
  obtain ⟨l₂, s, -, s'⟩ := WP.spec_imp_exists (S.settle l₁ b g₁)
  cases y <;> simp only [s, s', bind_tc_ok, uncurry_apply_pair, bind_assoc, afterwards]
  congr 1; funext ⟨_, _⟩
  simp only [bind_tc_ok, uncurry_apply_pair]

/-- A guarded step leaves a ledger that fits. -/
theorem keeps (I : host.Host η K St SK) (h l p) (x resp : Pw.Str) (stale) (g : S.Fits l) :
    (∀ o, limit.enrolled I J h l p x resp = .ok o → S.Fits o.2.2) ∧
    ∀ o, limit.verified I J h l p stale resp = .ok o → S.Fits o.2.2 := by
  have k {ρ} (rest : η → Pw.Str → Result (Res ρ × η)) o (e : hearing I J h l p resp >>= afterwards p rest = .ok o) :
      S.Fits o.2.2 := by
    obtain ⟨⟨r, l₁⟩, e₁, g₁, -⟩ := WP.spec_imp_exists (S.reserve l g)
    unfold hearing at e
    rcases r with _ | _ <;> simp only [e₁, bind_tc_ok, uncurry_apply_pair, bind_assoc, afterwards] at e
    swap; · cases Result.ok_injective e; exact g₁
    obtain ⟨⟨y, _⟩, -, e⟩ := bind_ok e
    simp only [uncurry_apply_pair, bind_assoc] at e
    obtain ⟨b, -, e⟩ := bind_ok e
    obtain ⟨l₂, s, g₂, -⟩ := WP.spec_imp_exists (S.settle l₁ b g₁)
    cases y <;> simp only [s, bind_tc_ok, afterwards] at e
    · obtain ⟨⟨_, _⟩, -, e⟩ := bind_ok e
      cases Result.ok_injective e; exact g₂
    · cases Result.ok_injective e; exact g₂
  exact ⟨fun o e => k _ o (enrolled_early I J .. ▸ e), fun o e => k _ o (verified_early I J .. ▸ e)⟩

/-- The clause of `Claim.correct` on limit.rs, for a host that serves valid costs only and a ledger with one entry. -/
theorem guards {I : host.Host η K St SK} (H : HostSpec I) {f} (hf : Serves I f) (h l p) (resp : Pw.Str) (hp : WaitingWf p)
    (hc : (stretchV p.record.stretch).ok) (g : S.Fits l) :
    (∀ secret : Pw.Str, Pw.Small secret.val →
      Guards H mapLedger_spec (S.mapped (limit.enrolled { I with hard := f } J h l p secret resp)) h (S.asMap l) 0 p
        (Harden.enrolled (waitingV p) (sV secret) (sV resp)) bV (·.length ≤ num(333 + digestBytes) + secret.length)) ∧
    ∀ stale, Guards H mapLedger_spec (S.mapped (limit.verified { I with hard := f } J h l p stale resp)) h (S.asMap l) 0 p
      (Harden.verified (waitingV p) stale (sV resp)) openedV OpenedWf := by
  refine ⟨fun s hs => ?_, fun b => ?_⟩
  · rw [(last_steps H hf J h l p s resp true hp hc).2.2.1, enrolled_early, S.hearing_eq I h l p resp g, ← enrolled_early]
    exact limit_enrolled H _ h _ p s resp hp hs
  · rw [(last_steps H hf J h l p resp resp b hp hc).2.2.2, verified_early, S.hearing_eq I h l p resp g, ← verified_early]
    exact limit_verified H _ h _ p b resp hp
end OneEntry

/-- `Entry` of code/sylvanite/src/passwords/limit.rs over storage that does not fail, with the readings that its clock will give. -/
structure Entry where
  stored : U64
  held : Bool
  clock : ℕ → U64

/-- Its two calls. The number of the server is ignored, and a read that follows a read waits for its own lock. -/
def entry (r : quota.Rate) : limit.Ledger Entry where
  read t _ :=
    let most := empty r (t.clock 0)
    if t.held then .div else .ok (.Ok (if sat (most + 3600000) < t.stored.val then ⟨.ofNat _ most⟩ else t.stored),
      ⟨t.stored, true, fun k => t.clock (k + 1)⟩)
  write t _ x := .ok (if t.held then (.Ok (), { t with stored := x, held := false }) else (.Err .Host, t))

/-- The cap is an hour beyond the bucket that is empty at the earliest reading to come. -/
noncomputable def entry_spec (r : quota.Rate) : OneEntry (entry r) where
  view t := t.stored
  cap t := ⨅ k, sat (empty r (t.clock k) + 3600000)
  held t := t.held
  read t n h := by
    simp only [entry, if_neg n, if_neg (h.trans (ciInf_le (OrderBot.bddBelow _) 0)).not_gt]
    exact (WP.spec_ok _).2 ⟨rfl, rfl, le_ciInf fun k => ciInf_le (OrderBot.bddBelow _) (k + 1), rfl⟩
  write t x h := (WP.spec_ok _).2 (by simp [h])

/-- A call fits if the stored number comes from a charge at a reading `s`, and no reading to come is more than an hour
before `s` or the time of the call. -/
theorem entry_fits (l : limit.Limit Entry) (s : U64) (n : l.ledger.held = false) (h : l.ledger.stored.val ≤ empty l.rate s)
    (c : ∀ k, max s.val l.now.val ≤ (l.ledger.clock k).val + 3600000) : (entry_spec l.rate).Fits l := by
  refine ⟨le_ciInf fun k => ?_, le_ciInf fun k => ?_, by simp [entry_spec, n]⟩ <;> have := c k <;> simp only [entry_spec, empty, sat] at h ⊢ <;> omega

/-- The next call fits as well, at the same rate, after `j` more readings, if no reading to come is more than an hour before
its time. -/
theorem entry_next (l : limit.Limit Entry) (g : (entry_spec l.rate).Fits l) (j) (now : U64)
    (c : ∀ k, now.val ≤ (l.ledger.clock (k + j)).val + 3600000) :
    (entry_spec l.rate).Fits ⟨{ l.ledger with clock := fun k => l.ledger.clock (k + j) }, l.rate, now⟩ := by
  refine ⟨le_ciInf fun k => g.1.trans (ciInf_le (OrderBot.bddBelow _) (k + j)), le_ciInf fun k => ?_, g.2.2⟩
  have := c k
  simp only [empty, sat]; omega

/-- The contract of a map fails for it, already because a write needs a read. -/
theorem entry_partial (r) : IsEmpty (LedgerSpec (entry r)) := ⟨fun S => by
  obtain ⟨_, e, z, -⟩ := WP.spec_imp_exists (S.write ⟨0#u64, false, fun _ => 0#u64⟩ 0#usize 0#u64)
  cases Result.ok_injective e; cases z⟩

/-- `Fits` is needed: four refusals at hour 48 and a clock set back by a day give back a day of waiting. -/
theorem clamped : ∃ x t, (entry ⟨4#u64, 21600000#u64⟩).read ⟨259200000#u64, false, fun _ => 86400000#u64⟩ 0#usize =
    .ok (.Ok x, t) ∧ x.val = 172800000 := by
  refine ⟨_, _, by unfold entry; dsimp only; exact if_neg Bool.false_ne_true, ?_⟩
  decide +kernel

open PremPw in
/-- The premises of `guards` hold together, at the library's rate and lowest costs and after three refusals, and the
guarded step returns a record. -/
theorem met (a pw : Pw.Str) (ha : Pw.Small a.val) (hp : Pw.Small pw.val) :
    let I := { echo with hard := picky echo }
    let l : limit.Limit Entry := ⟨⟨237600000#u64, false, fun _ => 172800000#u64⟩, rate, 172800000#u64⟩
    ∃ m p k, harden.enrol I () (web () ()) a pw none = .ok (.Ok (m, p, k), ()) ∧ WaitingWf p ∧
      (stretchV p.record.stretch).ok ∧ (entry_spec rate).Fits l ∧
      ∃ r l', limit.enrolled I (entry rate) () l p k.deref (fill 2 5).deref = .ok (.Done (.Ok r), (), l') := by
  intro I l
  obtain ⟨m, p, k, e, w, -, r, e'⟩ := enrols (𝒪 := 𝒪) a pw ha hp
  have c := (valid_costs echo () () (web () ()) (by decide) a pw).1 _ _ e
  have g : (entry_spec rate).Fits l := entry_fits l l.now rfl (by decide +kernel) fun _ => (max_self _).le.trans (Nat.le_add_right ..)
  obtain ⟨_, z, -, n⟩ := WP.spec_imp_exists (enrol_spec (echoSpec (𝒪 := 𝒪)) (web_is () ()) () a pw none ha hp nofun)
  cases Result.ok_injective (e.symm.trans z)
  have s : Pw.Small k.deref.val := by have := (n _ rfl).2.1; simp [Pw.Small]; simp at this; omega
  obtain ⟨_, z, ⟨_, v, x⟩, -⟩ := WP.spec_imp_exists (enrolled_spec (echoSpec (𝒪 := 𝒪)) () p k.deref (fill 2 5).deref w s)
  cases Result.ok_injective (e'.symm.trans z); cases v
  obtain ⟨⟨q, _, _⟩, z, ⟨_, _, v, -, y⟩, -⟩ := WP.spec_imp_exists
    (((entry_spec rate).guards (echoSpec (𝒪 := 𝒪)) (picky_serves echo) () l p (fill 2 5).deref w c g).1 _ s)
  obtain ⟨⟨_, _, l'⟩, u, z'⟩ := bind_ok z
  cases Result.ok_injective z'
  have : charge (rateV rate, rateV rate) (237600000, 237600000) 1 172800000 = .ok (259200000, 259200000) := by decide +kernel
  simp only [Limit.guarded, Limit.reserve, OneEntry.asMap, mapLedger_spec, entry_spec, l, Function.update_self] at y
  erw [this] at y
  simp only [Functor.map, Except.map] at y
  erw [exec_map, x] at y
  cases y
  refine ⟨m, p, k, e, w, c, g, ?_⟩
  rcases q with (r | _) | _
  · exact ⟨r, l', u⟩
  all_goals simp [stepV, resV] at v

end Sylvanite.Witness.PwLibrary
