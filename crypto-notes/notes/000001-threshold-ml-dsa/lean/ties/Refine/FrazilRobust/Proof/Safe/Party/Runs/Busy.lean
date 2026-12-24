import Refine.FrazilRobust.Proof.Safe.Party.Runs.Calls
import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Defs
import Refine.SeedEngineFirm.Statement.Claiming
import Refine.SeedEngineFirm.Proof.Claims
import Refine.FrazilRobust.Proof.Safe.Served.Replied
import Refine.FrazilRobust.Proof.Safe.Served.Dense
/-! # What the engine holds of the batch in work -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open seed_engine.keys (Keys)
open seed_engine.run (Run)
open frazil.key (Share)
open Common (Bytes)
open frazil_robust.ahead (Ahead)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch (deg node shown preparers IsWire IsShown)
open Refine.SeedEngineFirm (Member IsCrew FirmOk deadK deadF deadP deadL)
open Refine.SeedEngineFirm.Proof.Safe (Mems now_eq)
open Refine.SeedEngineFirm.Dispute (Dying IsDead HoldsAll Carries)
open Refine.RobustRuns (On)

namespace Work
/-- All replies are in. -/
def Whole (x : Member) : Prop := x.done = Batch.rounds x.plan ∧ Mems x.plan x.me x.mem x.done x.done x.done
/-- The machine x of a batch with so many drawn kits. -/
structure InBatch (aes : Cipher) (sh : Share) (k : Keys) (s : items.Source) (kits : ℕ) (r : Run) (L : Layout) (x : Member) : Prop where
  on : On aes r x
  plan : BatchPlan k.terms s L x.plan
  crew : (∀ c ∈ x.crew, IsCrew k (bytes sh.group.kid.val) (preparers x.plan) c) ∧ x.asked = none
  kits : x.now = .Working ∨ x.now = .Locked → kits = s.order.kits.val
  whole : x.now = .Locked ∨ x.now = .Closed → Whole x
def InRun [Ext] (aes : Cipher) (k : Keys) (s : items.Source) (r : Run) (O : Opening) : Prop :=
  ∃ x, On aes r x ∧ Opening.new k.terms s = .ok (.Ok (O, x.plan)) ∧ (x.now = .Closed → Sheets.Filled x.plan x.mem.publics)
/-- What the claims on a search ask. -/
def Searchable (s : items.Source) (own : dead.Own) (d : Dying) (y : SeedEngineFirm.Dispute.Points) : Prop := let m := deg d.b.P
  (d.Ok ∧ HoldsAll d dead.Own.Insts.Seed_engineFirmDisputeHeld own y ∧ SeedEngineFirm.Dispute.Passes (deadK m) d ∧ SeedEngineFirm.Dispute.Passes deadF d ∧
    SeedEngineFirm.Dispute.Passes deadP d ∧ SeedEngineFirm.Dispute.Passes (deadL m) d) ∧ ∀ n < s.order.kits.val, Carries (deadL m) d.b n
def InDead (aes : Cipher) (k : Keys) (s : items.Source) (r : Run) (own : dead.Own) (u : ℕ) : Prop := ∃ (d : Dying) (L : Layout) (y : _),
  d.k = k ∧ SeedEngineFirm.Acts r d.x ∧ d.b.P = d.x.plan ∧ BatchPlan k.terms s L d.x.plan ∧ (∀ a ∈ r.dead, IsDead aes d a ∧ a.asked.val ≤ u) ∧
    (d.Searched → Searchable s own d y)
end Work

/-- What calls of the engine need of the batch in work, after u questions at most. It reads the share and the keys of the holder alone. -/
def Busy [Ext] (aes : Cipher) (sh : Share) (k : Keys) (A : Ahead) (u : ℕ) : Prop := match A.stage with
  | .Batch r L => ∃ x, Work.InBatch aes sh k A.source A.kits.val.val.length r L x
  | .Run r O => Work.InRun aes k A.source r O
  | .Dead r own => Work.InDead aes k A.source r own u
  | _ => True
/-- The batch has not passed Join. -/
def Early (A : Ahead) : Prop := ∃ r L, A.stage = .Batch r L ∧ seed_engine.run.firm.Run.phase r = .ok .Joining
/-- The batch in work stays, and the memory takes no other batch. -/
def Kin (b b' : Bench) : Prop := b'.work.source = b.work.source ∧ ∀ x ∈ b'.shelf, x.source = b.work.source ∨ ∃ y ∈ b.shelf, x.source = y.source
theorem Busy.mono [Ext] {aes sh k A u u'} (h : Busy aes sh k A u) (e : u ≤ u') : Busy aes sh k A u' := by
  unfold Busy at *
  split at h
  · exact h
  · exact h
  · obtain ⟨d, L, y, a, b, c, p, q, z⟩ := h
    exact ⟨d, L, y, a, b, c, p, fun w m => ⟨(q w m).1, (q w m).2.trans e⟩, z⟩
  · trivial
/-- The end of steps on the batch in work. -/
def After [Ext] (aes : Cipher) (b : Bench) (u : ℕ) (b' : Bench) : Prop :=
  Signed b.holder u b'.holder ∧ Busy aes b.holder.share b.holder.keys b'.work (u + 512) ∧ Kin b b'

namespace Work
variable {α β σ : Type} {b b' : Bench} {u : ℕ}
/-! ## Memory -/
theorem kin_of (e : b'.work.source = b.work.source) (h : b'.shelf = b.shelf) : Kin b b' := ⟨e, fun x m => .inr ⟨x, h ▸ m, rfl⟩⟩
theorem kin_trans {c : Bench} (h : Kin b b') (k : Kin b' c) : Kin b c :=
  ⟨k.1.trans h.1, fun x m => (k.2 x m).elim (fun e => .inl (e.trans h.1)) fun ⟨y, my, e⟩ => e ▸ h.2 y my⟩
theorem from_modify {m : Shelf} {f : stock.Held → stock.Held} (hf : ∀ h, (f h).source = h.source) (i : ℕ) :
    ∀ x ∈ m.modify i f, ∃ y ∈ m, x.source = y.source := fun x hx => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_modify]
  refine ⟨_, List.getElem_mem (by simpa using hj), ?_⟩
  split
  exacts [hf _, rfl]
theorem from_change {m : Shelf} {f : stock.Held → stock.Held} (hf : ∀ h, (f h).source = h.source) (d : Bytes) :
    ∀ x ∈ m.change d f, ∃ y ∈ m, x.source = y.source := by
  unfold Shelf.change
  cases m.batch d
  exacts [fun x k => ⟨x, k, rfl⟩, from_modify hf _]
theorem kin_ended (b : Bench) : Kin b b.ended := ⟨rfl, fun x m => .inr (from_change (f := ({ · with waits := false })) (fun _ => rfl) _ x (List.mem_filter.1 m).1)⟩
/-- The holder has signed, and the memory is of the same batches. -/
def Mid (b : Bench) (u : ℕ) (b' : Bench) : Prop := Signed b.holder u b'.holder ∧ Kin b b'
theorem signed_self {h} (L : Live h u) : Signed h u h := ⟨rfl, L.mono (by omega)⟩
theorem mid_of (L : Live b.holder u) (e : b'.holder = b.holder) (k : Kin b b') : Mid b u b' := ⟨by rw [e]; exact signed_self L, k⟩
theorem mid_self (L : Live b.holder u) : Mid b u b := mid_of L rfl (kin_of rfl rfl)

/-! ## Holders -/
section
variable {h : holder.Holder} (L : Live h u)
include L
theorem either : Either h.keys := L.fit.holds.keys.1.either
theorem valid : Valid h.keys.terms := L.fit.holds.keys.1.valid
theorem serves : Frazil.Serves h.keys.terms h.share.group.profile := L.fit.holds.keys.2.1
theorem firm : FirmGroup h.share.group := L.fit.holds.share.group
theorem robust : Robust h.share.group.profile := (firm L).1
theorem me_lt : h.keys.me.val < 32 := by have := L.fit.holds.keys.1.me; have := (valid L).2.2.1; omega
theorem degree_eq : Frazil.deg h.share.group.profile = degreeOf h.keys.terms := by
  obtain ⟨a, -, c⟩ := serves L
  rw [Frazil.deg, degreeOf, a, c]
theorem degree_le : degreeOf h.keys.terms ≤ 8 := (SeedEngineFirm.Plans.deg_bounds (valid L)).2
theorem resigned {s} {p : SeedEngineFirm.Pen} {n} (k : SeedEngineFirm.IsSigner s { p with uses := n }) (a : Pours p ∧ p.me = h.keys.me.val)
    {v} (hn : n ≤ v) : Live { h with signer := s } v := ⟨⟨L.fit.holds, L.fit.layer, L.fit.table⟩, ⟨_, k, a.1, hn, a.2⟩, L.roster, L.crew⟩
theorem coins_goes (W : Words64) (hu : u < 2 ^ 62) :
    Goes nextCoins h fun r h' => (∃ c, r = .ok c) ∧ h' = { h with signer := h'.signer } ∧ Live h' (u + 1) := by
  obtain ⟨p, a, q, c, d⟩ := L.signer
  obtain ⟨⟨x, s⟩, e, k⟩ := spec_imp_exists (((SeedEngineFirm.Proof.signers_holds W).2 _ p a).2.2.1 (by omega))
  exact ⟨(.ok x, { h with signer := s }), by show thenMap _ _ = _; rw [e]; exact bind_tc_ok .., ⟨_, rfl⟩, rfl,
    resigned L k.2 ⟨q, d⟩ (by omega)⟩
end
theorem coins_then {f : _ → Acts Bench β} {Q} (W : Words64) (hu : u < 2 ^ 62) (L : Live b.holder u)
    (h : ∀ c s, Live { b.holder with signer := s } (u + 1) → Goes (f c) { b with holder.signer := s } Q) : Goes (onHolder nextCoins >>= f) b Q := by
  obtain ⟨⟨_, t⟩, e, ⟨c, rfl⟩, q, k⟩ := coins_goes L W hu
  dsimp only at q k
  refine Goes.bind (P := fun r b' => r = .ok c ∧ b' = { b with holder := t }) ⟨(.ok c, { b with holder := t }), by show thenMap _ _ = _; rw [e]; exact bind_tc_ok .., rfl, rfl⟩
    ?_ (by rintro _ _ ⟨⟨⟩, -⟩)
  rintro _ _ ⟨⟨⟩, rfl⟩
  rw [q] at k ⊢
  exact h _ _ k

/-! ## Steps -/
variable {s : σ} {Q : Except Abort β → σ → Prop}
theorem asks {x : Result α} {P : α → Prop} {f : α → Acts σ β} (h : x ⦃ P ⦄) (k : ∀ a, P a → Goes (f a) s Q) : Goes (inside (ask x) >>= f) s Q := by
  obtain ⟨a, e, p⟩ := spec_imp_exists h
  refine Goes.bind (P := fun r t => r = .ok a ∧ t = s) ⟨_, by rw [inside_run, ask_run e]; exact bind_tc_ok .., rfl, rfl⟩ ?_ (by rintro _ _ ⟨⟨⟩, -⟩)
  rintro _ _ ⟨⟨⟩, rfl⟩
  exact k a p
theorem asked {x : Result β} (h : x ⦃ a => Q (.ok a) s ⦄) : Goes (inside (ask x)) s Q :=
  let ⟨a, e, p⟩ := spec_imp_exists h; ⟨(.ok a, s), by rw [inside_run, ask_run e]; exact bind_tc_ok .., p⟩
theorem demands {c : Prop} {f : Unit → Acts σ β} (h : c) (k : Goes (f ()) s Q) : Goes (inside (demand c) >>= f) s Q := by
  rw [demand_pos h]
  exact Goes.bind (P := fun r t => r = .ok () ∧ t = s) ⟨_, bind_tc_ok .., rfl, rfl⟩ (by rintro _ _ ⟨-, rfl⟩; exact k) (by rintro _ _ ⟨⟨⟩, -⟩)
theorem value {a : α} {f : α → Acts σ β} (h : Goes (f a) s Q) : Goes (pure a >>= f) s Q := by rwa [pure_bind]
theorem ite {c : Prop} [Decidable c] {x y : Acts σ β} (h : c → Goes x s Q) (k : ¬ c → Goes y s Q) : Goes (if c then x else y) s Q := by
  split; exacts [h ‹_›, k ‹_›]
theorem passed {x : Res α} {f : α → Acts σ β} (k : ∀ a, x = .Ok a → Goes (f a) s Q) (he : ∀ e, Q (.error e) s) :
    Goes (inside (plainly (toExcept x)) >>= f) s Q :=
  .inside (P := (x = .Ok ·)) (.plainly fun a e => by cases x <;> cases e; rfl) k he
variable [X : Ext] {aes : Cipher} (O : Outside aes) {r : Run} {x : Member} (h : On aes r x)
include O h
theorem phase_then {f : _ → Acts σ β} (k : Goes (f x.now) s Q) : Goes (phaseOf r >>= f) s Q := asks (h.phase O.1.words) fun _ e => e ▸ k
/-- The next message keeps the phase. -/
theorem sends_then {k} (E : Either k) {f : _ → Acts σ β} (he : ∀ e, Q (.error e) s) (ho : ∀ out r' y, On aes r' y → y.plan = x.plan →
    out.length < 2 ^ 49 → y.crew = x.crew → y.asked = x.asked → y.now = x.now → (x.now = .Locked ∨ x.now = .Closed → y = { x with stage := .Verdict }) →
    Goes (f (out, r')) s Q) : Goes (sends r k >>= f) s Q := by
  rw [sends, bind_assoc]
  refine asks (h.send O.1.words O.1.cipher O.2.1 (Served.coined O.2.2.1) E) fun ⟨o, r'⟩ ⟨⟨e, y⟩, m, on, p, t⟩ => ?_
  rw [bind_assoc]
  refine passed (fun a q => ?_) he
  dsimp only at q
  subst q
  cases e
  · exact m.elim
  obtain ⟨t1, t2, t3, t4, t5⟩ := t _ rfl
  rw [pure_bind, show bytes a.val = _ from m]
  exact ho _ _ _ on p t1 t2 t3 t4 t5
omit O
theorem shows : Batch.Shows x.plan r.store.publics.val x.mem.publics := h.acts.store.publics
end Work

/-- The points of a wire that is there. -/
theorem Work.has_wide {r : Run} {x : Member} (h : SeedEngineFirm.Acts r x) {w : Usize} {n c} (a : IsWire x.plan w.val (.Z n) c) (t : (x.mem.points w.val).There) :
    HasWide r (deg x.plan) c w := by
  have S := h.store.points
  have lt : w.val < r.store.points.val.length := S.1 ▸ a.1
  have v := S.2 _ lt
  rw [a.2.1, a.2.2] at v
  obtain ⟨l, _, e, -, -, len, -⟩ := v.z t
  exact ⟨lt, by simpa only [Batch.numbers, List.getElem?_eq_getElem lt, e] using len⟩
theorem Work.has_bits {r : Run} {x : Member} (h : SeedEngineFirm.Acts r x) {w : Usize} {c} (a : IsWire x.plan w.val .Bit c) (t : (x.mem.points w.val).There) :
    HasBits r (deg x.plan) c w := by
  have S := h.store.points
  have lt : w.val < r.store.points.val.length := S.1 ▸ a.1
  have v := S.2 _ lt
  rw [a.2.1, a.2.2] at v
  obtain ⟨l, e, -, len, -⟩ := v.bit t
  exact ⟨lt, by simpa only [Batch.packedBits, List.getElem?_eq_getElem lt, e] using len⟩

end Refine.FrazilRobust.Proof
