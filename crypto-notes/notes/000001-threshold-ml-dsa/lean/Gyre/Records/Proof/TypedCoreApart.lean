import Gyre.Records.Proof.TypedCore
import Gyre.Keyed.Proof.TypedCoreApart
/-! # Routes, parcels and meanings are one to one -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens embed_inj digits_eq)
variable {p : Setup} {π : Primitives}

variable [Inhabited π.kem.CT] [Inhabited π.kem.EK]
set_option exponentiation.threshold 400 in
theorem counter_inj {k k' : ℕ} (h : (counter k : Wire p π.bare) = counter k') (hk : k < 2 ^ 300) (hk' : k' < 2 ^ 300) : k = k' := by
  have hq : (2 : ℕ) ^ 300 ≤ q ^ 16 := (Nat.pow_le_pow_right two_pos (by norm_num : 300 ≤ 22 * 16)).trans
    ((pow_mul 2 22 16).trans_le (Nat.pow_le_pow_left (by norm_num) 16))
  exact digits_eq (b := q) (by norm_num) 16 k k' (hk.trans_le hq) (hk'.trans_le hq) fun t ht =>
    (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrFun (congrArg Wire.item h) ⟨t, by omega⟩)

/-- What keeps the meanings of a record apart. -/
structure Apart (c : Core p π) : Prop where
  inj : ∀ d d' m, m.unique → c.get d = some m → c.get d' = some m → d = d'
  batch : ∀ d d' b, c.batch d = some b → c.batch d' = some b → d = d'
  number : ∀ d d' n i j e i' j' e', c.get d = some (.nonce n i j e) → c.get d' = some (.nonce n i' j' e') → d = d'
  entry : ∀ k sid i d w, c.entries[k]? = some ((sid, i, d), w) → w i = some (counter k)
  short : c.entries.length ≤ 2 ^ 300
variable {pub : Public p.N π} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {c : Core p π}
theorem Wf.toApart {G} (h : Wf pub mat Γ H E c G) : Apart c :=
  ⟨h.inj, h.batch, h.number, fun k sid i d w e => by rw [(h.entry k sid i d w e).2.2.2]; exact if_pos rfl, h.short⟩

open Typed.Core
theorem Apart.wires (A : Apart c) {sid i d d' w} (h : c.wires sid i d = some w) (h' : c.wires sid i d' = some w) : d = d' := by
  by_cases hi : i ∈ p.C
  · have key : ∀ d, c.wires sid i d = some w → ∃ k, c.entries[k]? = some ((sid, i, d), w) := fun d hd => by
      obtain ⟨⟨a, _⟩, he, rfl⟩ := Option.map_eq_some_iff.1 (wires_C hi ▸ hd)
      obtain rfl : a = (sid, i, d) := by simpa using List.find?_some he
      exact List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some he)
    obtain ⟨k, ek⟩ := key d h
    obtain ⟨k', ek'⟩ := key d' h'
    obtain rfl := counter_inj (Option.some.inj ((A.entry _ _ _ _ _ ek).symm.trans (A.entry _ _ _ _ _ ek')))
      ((List.getElem?_eq_some_iff.1 ek).1.trans_le A.short) ((List.getElem?_eq_some_iff.1 ek').1.trans_le A.short)
    cases ek.symm.trans ek'; rfl
  simp only [Core.wires, if_neg hi, Option.ite_none_right_eq_some, Option.some.injEq] at h h'
  obtain ⟨⟨b, hb, len, ⟨e, he, own⟩, all⟩, rfl⟩ := h
  obtain ⟨⟨b', hb', len', ⟨e', he', own'⟩, -⟩, same⟩ := h'
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < (roll b.1.com b.2).length
  swap
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  rw [← (roll_nodup b.1.com b.2).idxOf_getElem k hk]
  by_cases e₀ : (roll b.1.com b.2)[k] = i
  · rw [e₀, he, he', A.inj e e' (.parcel none) trivial (get_parcel own) (get_parcel own')]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (all _ (List.getElem_mem hk) e₀)
  have ha' : c.wire sid i d' (roll b.1.com b.2)[k] = some a := by simpa only [if_neg e₀, ha] using congrFun same (roll b.1.com b.2)[k]
  obtain ⟨b₁, o, x, u, l₁, hx, hu, wu, rfl⟩ := wire_some ha
  obtain ⟨b₂, o', x', u', l₂, hx', hu', wu', eq⟩ := wire_some ha'
  cases l₁.symm.trans l₂
  obtain rfl : b = b₁ := by simpa [Core.batch, l₁] using hb.symm
  obtain rfl : u = u' := by
    obtain ⟨-, e1, e2, e3, e4⟩ := Wire.mk.inj eq
    have : u.item = u'.item := by
      split_ifs at wu wu'
      · rw [List.length_eq_zero_iff.1 wu, List.length_eq_zero_iff.1 wu']
      · exact embed_inj (min_le_left ..) wu wu' e4
    cases u; cases u'; simp_all
  rw [hx, hx', A.inj x x' (.parcel _) trivial (get_parcel hu) (get_parcel hu')]

/-- Where an input is routed, case by case. -/
def Core.Routed (c : Core p π) : In p π → Records.In p π.bare → Prop
  | .mask f K ct sid i l κ, y => ∃ b i' l', c.pair sid i l = some (b, i', l') ∧ y = .mask f K ct b i' l' κ
  | .kappa k sid i l, y => ∃ b i' l', c.pair sid i l = some (b, i', l') ∧ y = .kappa k b i' l'
  | .stream k sid i l, y => ∃ b i' l', c.pair sid i l = some (b, i', l') ∧ y = .stream k b i' l'
  | .half k sid i l, y => ∃ b i' l', c.pair sid i l = some (b, i', l') ∧ y = .half k b i' l'
  | .tagKey k sid i l, y => ∃ b i' l', c.pair sid i l = some (b, i', l') ∧ y = .tagKey k b i' l'
  | .tag k sid i l d, y => ∃ b i' l' z, c.pair sid i l = some (b, i', l') ∧ c.get d = some (.claim b z) ∧ y = .tag k b i' l' z
  | .pad k sid i l d n, y => ∃ b i' l' V G, c.pair sid i l = some (b, i', l') ∧ c.get d = some (.group b V G) ∧ i < l ∧
      y = .pad k b V G n (min i' l') (max i' l')
  | .give K ct sid V i j, y => ∃ b W a R r i' j', c.batch sid = some b ∧ b.1 = .reshare a R r ∧ both b.1.com R.com i j = some (i', j') ∧
      c.get V = some (.script b W) ∧ y = .give K ct b W i' j'
  | .coin d, y => (∃ b i w, c.get d = some (.dealing b i w) ∧ y = .deal b i w) ∨ ∃ b V, c.get d = some (.script b V) ∧ y = .coin b V
  | _, _ => False
omit [Inhabited π.kem.CT] [Inhabited π.kem.EK] in
/-- The route of an input, and its distribution. -/
theorem route_some {x : In p π} {y} (h : c.route x = some y) : c.Routed x y.1 ∧ (Records.In.law y.1).map (cast y.2) = x.law := by
  cases x <;> simp only [route, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq] at h
  case tag => obtain ⟨⟨b, i, l⟩, hb, z, hz, rfl⟩ := h; exact ⟨⟨b, i, l, z, hb, get_claim hz, rfl⟩, PMF.map_id _⟩
  case pad =>
    obtain ⟨⟨b, i, l⟩, hb, m, hm, e⟩ := h
    cases m <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨⟨rfl, lt⟩, rfl⟩ := e; exact ⟨⟨_, _, _, _, _, hb, hm, lt, rfl⟩, PMF.map_id _⟩
  case give =>
    obtain ⟨⟨j, M⟩, hb, e⟩ := h
    cases j <;> simp only [reduceCtorEq, Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
    obtain ⟨⟨i, l⟩, hi, W, hW, rfl⟩ := e
    exact ⟨⟨_, W, _, _, _, i, l, hb, rfl, hi, get_within hW, rfl⟩, PMF.map_id _⟩
  case coin =>
    obtain ⟨m, hm, e⟩ := h
    cases m <;> cases e
    · exact ⟨.inr ⟨_, _, hm, rfl⟩, PMF.map_id _⟩
    · exact ⟨.inl ⟨_, _, _, hm, rfl⟩, PMF.map_id _⟩
  all_goals obtain ⟨⟨b, i, l⟩, hb, rfl⟩ := h; exact ⟨⟨b, i, l, hb, rfl⟩, PMF.map_id _⟩
omit [Inhabited π.kem.CT] [Inhabited π.kem.EK] in
/-- The distribution of a routed input, with the sign of pads. -/
theorem route_law {x : In p π} {y} (h : c.route x = some y) : (Records.In.law y.1).map (c.turn x ∘ cast y.2) = x.law := by
  rw [← PMF.map_comp, (route_some h).2, turn_law]
omit [Inhabited π.kem.CT] [Inhabited π.kem.EK] in
theorem Core.Routed.kind {x : In p π} {y} (h : c.Routed x y) : x.ctorIdx = [0, 1, 2, 3, 4, 5, 6, 8, 8, 7].getD y.ctorIdx 0 := by
  cases x <;> simp only [Core.Routed] at h
  case tag => obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl
  case pad => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; rfl
  case give => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h; rfl
  case coin => obtain ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ := h <;> rfl
  all_goals obtain ⟨_, _, _, _, rfl⟩ := h; rfl
omit [Inhabited π.kem.CT] [Inhabited π.kem.EK] in
theorem pair_nums {sid i l b i' l'} (h : c.pair sid i l = some (b, i', l')) : c.batch sid = some b ∧ num b.1.com i' = i ∧ num b.1.com l' = l :=
  let ⟨a, x, y⟩ := pair_iff.1 h; ⟨a, (member_some x).2, (member_some y).2⟩
omit [Inhabited π.kem.EK] in
theorem Apart.pair (A : Apart c) {sid i l sid' j m y} (h : c.pair sid i l = some y) (h' : c.pair sid' j m = some y) : sid = sid' ∧ i = j ∧ l = m :=
  let ⟨a, x, z⟩ := pair_nums h; let ⟨a', x', z'⟩ := pair_nums h'; ⟨A.batch _ _ _ a a', x.symm.trans x', z.symm.trans z'⟩
omit [Inhabited π.kem.EK] in
theorem Apart.route (A : Apart c) {x x' : In p π} {y} (h : c.Routed x y) (h' : c.Routed x' y) : x = x' := by
  have k := h.kind.trans h'.kind.symm
  cases x <;> cases x' <;> simp only [In.ctorIdx, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one,
    zero_ne_one, one_ne_zero, Nat.reduceEqDiff] at k <;> simp only [Core.Routed] at h h'
  case tag.tag =>
    obtain ⟨_, _, _, _, hb, hz, rfl⟩ := h; obtain ⟨_, _, _, _, hb', hz', e⟩ := h'; cases e
    obtain ⟨rfl, rfl, rfl⟩ := A.pair hb hb'
    rw [A.inj _ _ (.claim ..) trivial hz hz']
  case pad.pad =>
    obtain ⟨_, i, l, _, _, hb, hz, lt, rfl⟩ := h; obtain ⟨_, i', l', _, _, hb', hz', lt', e⟩ := h'
    injection e with e₁ e₂ e₃ e₄ e₅ lo hi
    subst e₁ e₂ e₃ e₄ e₅
    obtain ⟨a, rfl, rfl⟩ := pair_nums hb; obtain ⟨a', rfl, rfl⟩ := pair_nums hb'
    rw [A.batch _ _ _ a a', A.inj _ _ (.group ..) trivial hz hz']
    rcases le_total i l with o | o <;> rcases le_total i' l' with o' | o' <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, o, o'] at lo hi <;> subst lo hi <;> first | rfl | omega
  case give.give =>
    obtain ⟨_, _, _, _, _, _, _, hb, j, a, hz, rfl⟩ := h; obtain ⟨_, _, _, _, _, _, _, hb', j', a', hz', e⟩ := h'; cases e
    cases j.symm.trans j'
    rw [A.batch _ _ _ hb hb', A.inj _ _ (.script ..) trivial hz hz', ← (member_some (both_iff.1 a).1).2, ← (member_some (both_iff.1 a).2).2,
      ← (member_some (both_iff.1 a').1).2, ← (member_some (both_iff.1 a').2).2]
  case coin.coin =>
    obtain ⟨_, _, _, hz, rfl⟩ | ⟨_, _, hz, rfl⟩ := h <;> obtain ⟨_, _, _, hz', e⟩ | ⟨_, _, hz', e⟩ := h' <;> cases e
    · rw [A.inj _ _ (.dealing ..) trivial hz hz']
    · rw [A.inj _ _ (.script ..) trivial hz hz']
  all_goals
    obtain ⟨_, _, _, hb, rfl⟩ := h; obtain ⟨_, _, _, hb', e⟩ := h'; cases e
    obtain ⟨rfl, rfl, rfl⟩ := A.pair hb hb'
    rfl

theorem oneToOne : OneToOne := fun _ _ _ _ _ _ _ _ _ _ _ w =>
  ⟨fun _ _ _ _ h h' e => w.toApart.route (route_some h).1 (e ▸ (route_some h').1), fun _ _ _ _ _ => w.toApart.wires⟩

/-! ## Meanings -/
/-- The job that a task means, by the kind of the task. -/
def Core.Tasked (c : Core p π) (who : Digest) (k next : Option Digest) : Job → Records.Job p π.bare → Prop
  | .keygen n, j => k = none ∧ next = none ∧ ∃ u R, c.record who = some (u, R) ∧ u.1 = none ∧ Even R.label ∧
      j = .keygen R (setting (.keygen n) R.com R.com)
  | .sign name w B, j => next = none ∧ ∃ e a, k = some e ∧ c.held name who e = some a ∧
      j = .sign a w B (setting (.sign name w B) a.record.com a.record.com)
  | .reshare name n, j => ∃ e e' a u R, k = some e ∧ next = some e' ∧ c.held name who e = some a ∧ c.record e' = some (u, R) ∧
      u.1 = some a ∧ Even R.label ∧ j = .reshare a R (setting (.reshare name n) a.record.com R.com)
/-- What a new digest means, case by case. -/
def Core.Meant (c : Core p π) (pub : Public p.N π) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (γ : ℕ → Ext Fq) :
    In p π → Meaning p π → Prop
  | .hash (.parcel w), m => m = .parcel w
  | .hash (.body v), m => m = .body v
  | .hash (.matrix v), m => m = .matrix v
  | .hash (.key rho t), m => m = .key rho t
  | .hash (.gift w), m => m = .gift w
  | .hash (.purpose label origin parent f T ids), m => m = .purpose (c.aim (mark label ids) origin parent (seats pub f T ids))
  | .hash (.record u links), m => ∃ y, c.purpose u = some y ∧ ((everyone y.2.2).map (readKeys y.2.2 links) = links ∧ y.2.2.Ok ∧
      m = .record y ⟨y.2.1, y.2.2, readKeys (π := π) y.2.2 links⟩ ∨ m = .stray y links)
  | .hash (.task job who k next), m => ∃ j, c.Tasked who k next job j ∧ m = .task j
  | .hash (.list task L O), m => ∃ (b : Below p π) (M : Hellos p π) (o : _), c.task task = some b.1 ∧ (∀ i, (M i).isSome → i ∈ b.1.com.members) ∧
      hellos b.1.com M = L ∧ pairs b.1.com o = O ∧ c.members task M o = some b.2 ∧ m = .batch b o
  | .hash (.gamma sid n d), m => ∃ b i w, c.batch sid = some b ∧ member b.1.com n = some i ∧ c.wires sid i d = some w ∧ m = .dealing b i w
  | .hash (.first sid L rest), m => ∃ b h a, c.parse sid L rest = some (b, h, a) ∧
      (∀ i, ∀ k ∈ h i, (c.wires sid i k.digests).isSome ∧ values b.1.com b.2 i (coefficients b.1.com b.2 i k.sums) = k.sums) ∧
      (∀ y ∈ b.1.name, ∃ d ∈ a, c.get d = some (.matrix (mat y.bare.key.1 y.bare.key.2))) ∧
      m = .script b ⟨setOf b.1.com L, c.heads sid b h (γ ∘ num b.1.com), []⟩
  | .hash (.next V e), m => ∃ b W, c.get V = some (.script b W) ∧ m = .script b (W.push e)
  | .hash (.group V L), m => ∃ b W, c.get V = some (.script b W) ∧ numbers b.1.com (setOf b.1.com L) = L ∧ m = .group b W (setOf b.1.com L)
  | .hash (.name sid V k), m => ∃ b W rho t, c.batch sid = some b ∧ c.get V = some (.script b W) ∧ c.get k = some (.key rho t) ∧
      ((∃ R r, b.1 = .keygen R r ∧ m = .label (.born R r b.2 W rho t)) ∨
        ∃ a R r, b.1 = .reshare a R r ∧ (rho, t) = a.bare.key ∧ m = .label (.moved a R r b.2 W))
  | .hash (.statement kind sid V d), m => ∃ b y, c.batch sid = some b ∧ m = .claim b y ∧ match y with
      | .vote => kind = 7 ∧ V = 0 ∧ d = 0
      | .vouch W => c.get V = some (.script b W) ∧ d = 0 ∧ kind = if (shape Γ H E b W).1 then 3 else 1
      | .shares W v => c.get V = some (.script b W) ∧ c.get d = some (.body v) ∧
          kind = if (shape Γ H E b W).1 then 3 + (shape Γ H E b W).2 else 2
  | .nonce n i task ek, m => (∀ y ∈ c.means, ∀ i task ek, y.2 ≠ .nonce n i task ek) ∧ m = .nonce n i task ek
  | _, _ => False
omit [Inhabited π.kem.CT] in
theorem meant {γ} {x : In p π} {m} (h : c.meaning pub mat Γ H E γ x = some m) : c.Meant pub mat Γ H E γ x m := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | y | _
  case nonce => simpa only [Core.Meant, meaning, Option.ite_none_right_eq_some, Option.some.injEq, eq_comm (b := m)] using h
  case hash =>
    cases y
    case task job _ k next =>
      rcases job with _ | _ | _ <;> rcases k with _ | k <;> rcases next with _ | next <;> simp only [meaning, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
      · obtain ⟨⟨u, R⟩, hR, a, rfl⟩ := h; exact ⟨_, ⟨rfl, rfl, u, R, hR, a.1, a.2, rfl⟩, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := h; exact ⟨_, ⟨rfl, k, a, rfl, ha, rfl⟩, rfl⟩
      · obtain ⟨a, ha, ⟨u, R⟩, hR, e, rfl⟩ := h; exact ⟨_, ⟨k, next, a, u, R, rfl, rfl, ha, hR, e.1, e.2, rfl⟩, rfl⟩
    case statement kind sid V d =>
      simp only [meaning, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
      obtain ⟨b, hb, h⟩ := h
      split_ifs at h with vote
      · cases h; exact ⟨b, .vote, hb, rfl, vote⟩
      obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.1 h
      by_cases echo : d = 0 ∧ kind = if (shape Γ H E b W).1 then 3 else 1
      · rw [if_pos echo] at h; cases h; exact ⟨b, .vouch W, hb, rfl, get_within hW, echo⟩
      · simp only [if_neg echo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨k, v, hv, rfl⟩ := h
        exact ⟨b, .shares W v, hb, rfl, get_within hW, get_body hv, k⟩
    case name sid V k =>
      simp only [meaning, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
      obtain ⟨⟨j, M⟩, hb, a, ha, h⟩ := h
      cases a <;> simp only [reduceCtorEq, Option.bind_eq_some_iff] at h
      obtain ⟨W, hW, h⟩ := h
      cases j <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at h
      · exact ⟨_, W, _, _, hb, get_within hW, ha, .inl ⟨_, _, rfl, h.symm⟩⟩
      · exact ⟨_, W, _, _, hb, get_within hW, ha, .inr ⟨_, _, _, rfl, h.1, h.2.symm⟩⟩
    case record =>
      rw [meaning_record] at h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨y, hy, ?_⟩
      split_ifs with a
      exacts [.inl ⟨a.1, a.2, rfl⟩, .inr rfl]
    case list =>
      simp only [meaning_list, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨j, hj, a, M, hM, rfl⟩ := h
      exact ⟨(j, M), _, _, hj, fun _ => readHellos_member, a.1, a.2, hM, rfl⟩
    case first =>
      simp only [meaning_first, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨⟨b, k, m⟩, hb, a, rfl⟩ := h
      exact ⟨b, k, m, hb, a.1, a.2, rfl⟩
    all_goals simp only [meaning, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
    case gamma => obtain ⟨b, hb, i, hi, w, hw, rfl⟩ := h; exact ⟨b, i, w, hb, hi, hw, rfl⟩
    case next => obtain ⟨⟨b, W⟩, hV, rfl⟩ := h; exact ⟨b, W, get_script hV, rfl⟩
    case group => obtain ⟨⟨b, W⟩, hV, a, rfl⟩ := h; exact ⟨b, W, get_script hV, a, rfl⟩
    all_goals exact h.symm
  all_goals cases h
end Gyre.Records.Typed
