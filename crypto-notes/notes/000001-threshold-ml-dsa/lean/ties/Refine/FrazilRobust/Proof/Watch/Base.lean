import Refine.FrazilRobust.Proof.Audited.Sums
import Refine.FrazilRobust.Proof.Coordinator.Sets
/-! # Rules for steps that do not refuse, and small calls -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Watcher
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open seed_engine.relay (Relay)
open seed_engine.firm (Fault)
open seed_engine.firm.account.sheet (Sheet)
open Refine.FrazilRobust.Proof.Ahead
open Refine.FrazilRobust.Proof.Bureau hiding mem_rising rising_lt has_spec deref_val
open Refine.Frazil.Batch (at_vec at_slice passed_on)
open Watching

/-- The code meets Q where the steps return a value. -/
def Leads {σ γ β : Type} (code : Result γ) (Q : γ → β → σ → Prop) (x : Acts σ β) (s : σ) : Prop :=
  ∀ a t, x.run s = ok (.ok a, t) → code ⦃ y => Q y a t ⦄
namespace Leads
variable {σ γ δ α β : Type} {code : Result γ} {Q : γ → β → σ → Prop} {s : σ}
theorem pure {b} (h : code ⦃ y => Q y b s ⦄) : Leads code Q (pure b) s := fun _ _ e => by cases ok_inj e; exact h
theorem bind {x : Acts σ α} {f : α → Acts σ β} (h : ∀ a t, x.run s = ok (.ok a, t) → Leads code Q (f a) t) : Leads code Q (x >>= f) s := fun _ _ e => by
  obtain ⟨_, _, -, ⟨⟩⟩ | ⟨a, t, u, v⟩ := acts_ok e
  exact h a t u _ _ v
theorem get {f : σ → Acts σ β} (h : Leads code Q (f s) s) : Leads code Q (get >>= f) s := bind fun _ _ e => by cases ok_inj (acts_get s ▸ e); exact h
theorem becomes {t} {f : Unit → Acts σ β} (h : Leads code Q (f ()) t) : Leads code Q (becomes t >>= f) s := bind fun _ _ e => by cases ok_inj e; exact h
theorem value {a : α} {f : α → Acts σ β} (h : Leads code Q (f a) s) : Leads code Q (Pure.pure a >>= f) s := bind fun _ _ e => by cases ok_inj e; exact h
theorem inside {x : Calling α} {f : α → Acts σ β} (h : ∀ a, x.run = ok (.ok a) → Leads code Q (f a) s) : Leads code Q (inside x >>= f) s :=
  bind fun a _ e => by obtain ⟨_, u, ⟨⟩⟩ := inside_ok e; exact h a u
theorem ask {x : Result α} {f : α → Acts σ β} (h : ∀ a, x = ok a → Leads code Q (f a) s) : Leads code Q (FrazilRobust.inside (ask x) >>= f) s :=
  inside fun a e => by obtain ⟨_, u, ⟨⟩⟩ := ask_ok e; exact h a u
theorem rich {x : Option α} {f : α → Acts σ β} (h : ∀ a, x = some a → Leads code Q (f a) s) : Leads code Q (FrazilRobust.inside (rich x) >>= f) s :=
  inside fun a e => by obtain ⟨_, u, ⟨⟩⟩ := rich_ok e; exact h a u
theorem demand {c : Prop} {f : Unit → Acts σ β} (h : c → Leads code Q (f ()) s) : Leads code Q (FrazilRobust.inside (demand c) >>= f) s :=
  inside fun _ e => h (demand_ok e).1
theorem ending {x : Calling α} {f : Except Abort α → Acts σ β} (h : ∀ a, x.run = ok a → Leads code Q (f a) s) : Leads code Q (ending x >>= f) s :=
  inside fun a e => by obtain ⟨_, u, ⟨⟩⟩ := thenMap_ok e; exact h a u
theorem step {c : Result δ} {k : δ → Result γ} {P : δ → Prop} {x} (hc : c ⦃ P ⦄) (h : ∀ a, P a → Leads (k a) Q x s) : Leads (c >>= k) Q x s :=
  fun a t e => spec_bind hc fun y hy => h y hy a t e
theorem last {c : Result δ} {k : δ → Result γ} {P : δ → β → σ → Prop} {x} (hc : Leads c P x s) (h : ∀ y a t, P y a t → k y ⦃ z => Q z a t ⦄) :
    Leads (c >>= k) Q x s := fun a t e => spec_bind (hc a t e) fun y hy => h y a t hy
theorem map {x : Acts σ α} {g : α → β} (h : Leads code Q (x >>= fun a => Pure.pure (g a)) s) : Leads code Q (g <$> x) s := by rwa [map_eq_pure_bind]
theorem tail {x : Acts σ β} (h : Leads code Q (x >>= Pure.pure) s) : Leads code Q x s := by rwa [bind_pure] at h
end Leads

/-- The code has come to the turn x and to the state t, as far as the turn reads it. -/
def Went (g : Group) (y : Next × Watch) (x : Next) (t : Watch) : Prop := y.1 = x ∧ (y.2.source, y.2.digest) = (t.source, t.digest) ∧ match x with
  | .Send .. | .After .. => y.2 = t ∧ FitWatch g t
  | .Done s _ => FitStored g s
  | _ => True
/-- What a state meets at each stage. -/
structure Kept' (g : Group) (w : Watch) : Prop where
  row : Row g.profile w.terms
  source : IsSource g w.source
  audited : (audited w).Pairwise (· < ·) ∧ (audited w).length ≤ min 8 (count w - 1) ∧ ∀ y ∈ audited w, y < count w
theorem Kept'.base {g w} (h : Kept' g w) : IsSource g w.source ∧ Valid w.terms ∧ Serves w.terms g.profile := ⟨h.source, h.row.valid, h.row.serves⟩
theorem Kept'.count {g w} (h : Kept' g w) : w.source.order.attempts.val ≤ 128 := h.source.body.1.1
theorem Kept'.eight {g w} (h : Kept' g w) : w.audited.val.length ≤ 8 := by simpa [Watching.audited] using h.audited.2.1.trans (min_le_left ..)
theorem Kept'.below {g w} (h : Kept' g w) : ∀ y ∈ w.audited.val, y.val < w.source.order.attempts.val := fun _ hy => h.audited.2.2 _ (mem_nats hy)

section
variable {α : Type}
theorem preparers_eq (s : items.Source) : items.Source.preparers s = ok s.birth.preparers := rfl
theorem send_eq (w : Watch) (k b) : Watch.send w k b = ok (sendAll w k b) := bind_tc_ok ..
theorem one_vec (x : α) : alloc.slice.Slice.into_vec (Array.make 1#usize [x]).to_slice = vec [x] := toVec_of (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val])
theorem one_byte (x : U8) (n : Fin 256) (h : byte x = n) : vec [x] = bytesOf [n] := (bytesOf_of (by rw [toVec_val (by simp), ← h]; rfl)).symm
theorem strings_of {v : Strings} {l} (h : owned v.val = l) : strings l = v := by
  rw [← h, strings, owned, List.map_map]
  exact (toVec_of (by simp [Function.comp_def])).symm
theorem ends_of {a b : U32} {x y} (ha : a.val = x) (hb : b.val = y) : ends x y = .End a b := by rw [← ha, ← hb, ends, set_self, set_self]
theorem ends_none : ends 0 0 = .End 0#u32 0#u32 := ends_of rfl rfl
theorem ended_eq (f : Fault) : watch.ended f = ok (endOf f) := by cases f <;> rfl
theorem went_end {g} {w t : Watch} {x : Next} (h : (w.source, w.digest) = (t.source, t.digest)) (e : ∃ a b, x = .End a b) : Went g (x, w) x t := by
  obtain ⟨_, _, rfl⟩ := e; exact ⟨rfl, h, trivial⟩
theorem endOf_end (f : Fault) : ∃ a b, endOf f = .End a b := by cases f <;> exact ⟨_, _, rfl⟩
theorem same_eq (a b : Option Bool) : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqBool a b = ok (decide (a = b)) := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec core.cmp.PartialEqBool (fun _ _ => rfl) a b)
  exact e
theorem passed_eq (r : Relay) : seed_engine.relay.firm.Relay.passed r = ok r.desk.passed := rfl
theorem views_eq (r : Relay) : seed_engine.relay.firm.Relay.views r = ok r.desk.views.deref := rfl
theorem kinds : letter.STEP = 2#u8 ∧ letter.SUMS = 3#u8 ∧ letter.KEYS = 4#u8 ∧ letter.QUESTION = 20#u8 ∧ letter.KEY = 21#u8 := by
  simp [letter.STEP, letter.SUMS, letter.KEYS, letter.QUESTION, letter.KEY]
theorem slice_empty (s : Slice α) : core.slice.Slice.is_empty s = ok (decide (s.val = [])) := by
  rw [core.slice.Slice.is_empty]; congr 1; simp
theorem nonzero {a : U32} {x} (h : a.val = x) : (a != 0#u32) = true ↔ x ≠ 0 := by rw [← h]; scalar_tac
/-- A flag at the place of holder j joins a set. -/
theorem flag_or (bad : U32) (c : Prop) [Decidable c] (j : Usize) (h : j.val < 32) {β} {k : U32 → Result β} {Q}
    (hk : ∀ r : U32, r.val = bad.val ||| (if c then 2 ^ j.val else 0) → k r ⦃ Q ⦄) :
    ((UScalar.cast_fromBool .U32 (decide c) <<< j : Result U32) >>= fun i => k (bad ||| i)) ⦃ Q ⦄ :=
  spec_bind (flag_spec _ j h) fun i hi => hk _ (by rw [UScalar.val_or, hi]; simp)
theorem picked_concat (l : List (ℕ × α)) (x) (p : ℕ × α → Prop) :
    setOf (((l ++ [x]).filter (p ·)).map (·.1)) = setOf ((l.filter (p ·)).map (·.1)) ||| if p x then 2 ^ x.1 else 0 := by
  by_cases c : p x <;> simp [List.filter_append, c, setOf_concat]
theorem picked_bit (l : List (ℕ × α)) (p : ℕ × α → Prop) (j) : (setOf ((l.filter (p ·)).map (·.1))).testBit j ↔ ∃ x ∈ l, p x ∧ x.1 = j := by
  simp [testBit_setOf, and_assoc]
/-- A loop on 0..n that appends one item at each turn. -/
theorem push_loop (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α))) (P : ℕ → α → Prop) (n : Usize)
    (s : alloc.vec.Vec α) (h0 : s.val = []) (hn : n.val < 2 ^ 31)
    (hs : ∀ (i : Usize) it it' v, i.val < n.val → nextOf it = ok (some i, it') → ∃ c : Result α, body (it, v) = (c >>= v.push >>= fun u => ok (.cont (it', u))) ∧ c ⦃ P i.val ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (.done v)) :
    loop body (⟨0#usize, n⟩, s) ⦃ v => List.Forall₂ P (List.range n.val) v.val ⦄ := by
  refine index_loop body (fun k v => List.Forall₂ P (List.range k) v.val) _ _ n s (by simp) (by simp [h0]) (fun i it it' v hi e h => ?_)
    fun it it' v e h => by rw [hd it it' v e]; exact (spec_ok _).2 ⟨_, rfl, h⟩
  obtain ⟨c, e, hc⟩ := hs i it it' v hi e
  have l : v.val.length = i.val := by simpa using h.length_eq.symm
  rw [e, bind_assoc]
  refine spec_bind hc fun x hx => ?_
  rw [push_eq v x (by omega), bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, by rw [toVec_val (by simp; omega), List.range_succ]; exact forall₂_snoc h hx⟩
theorem map_of {β : Type} {f : ℕ → β} {g : α → β} {l : List ℕ} {v : List α} (h : List.Forall₂ (fun i x => g x = f i) l v) : v.map g = l.map f := by
  induction h <;> simp_all
theorem each_of {P : α → Prop} {l : List ℕ} {v : List α} (h : List.Forall₂ (fun _ x => P x) l v) : ∀ x ∈ v, P x := by
  induction h <;> simp_all
end

variable [X : Ext] [L : Laws]
theorem kept_of {g w} (G : FirmGroup g) (h : FitWatch g w) : Kept' g w := ⟨row_of G.row h.source.2.1 h.source.2.2, h.source.1, h.audited⟩
omit X L in
/-- The preparers, rising. -/
structure Lists (g : Group) (w : Watch) (v : List Usize) : Prop where
  eq : nats v = all w
  len : v.length = (all w).length ∧ v.length ≤ 32
  at' : ∀ i (h : i < v.length), v[i].val = (all w)[i]'(len.1 ▸ h) ∧ v[i].val < g.profile.n.val ∧ v[i].val < 32
omit X L in
theorem all_spec {g w} (K : Kept' g w) : seed_engine.program.members w.source.birth.preparers ⦃ v => Lists g w v.val ⦄ :=
  spec_mono (members_spec _) fun v h => have l : v.val.length = (all w).length := by simpa [all, crew] using congrArg List.length h
    ⟨h, ⟨l, l ▸ (List.length_filter_le ..).trans (by simp)⟩, fun i hi => by obtain ⟨_, a, b, c, -⟩ := member_at h K.source.crew.1 i hi; exact ⟨a, b, c⟩⟩

end Refine.FrazilRobust.Proof.Watcher
