import Gyre.Keyed.Proof.TypedCore
/-! # Routes, parcels and meanings are one to one -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {π : Primitives}

theorem embed_inj {r : ℕ} (hr : r ≤ p.rows) {u v : List Fq} (hu : u.length = r + 16) (hv : v.length = r + 16)
    (e : embed (p := p) r u = embed r v) : u = v := by
  refine List.ext_getElem (hu.trans hv.symm) fun k h h' => ?_
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]
  by_cases hk : k < r
  · simpa only [embed, if_pos hk] using congrFun e ⟨k, by omega⟩
  · simpa only [embed, if_neg (show ¬ p.rows + (k - r) < r by omega), if_pos (Nat.le_add_right ..), Nat.add_sub_cancel_left,
      show r + (k - r) = k by omega] using congrFun e ⟨p.rows + (k - r), by omega⟩
theorem digits_eq {b : ℕ} (hb : 0 < b) : ∀ n k k', k < b ^ n → k' < b ^ n → (∀ t < n, k / b ^ t % b = k' / b ^ t % b) → k = k'
  | 0, k, k', hk, hk', _ => by simp at hk hk'; omega
  | n + 1, k, k', hk, hk', h => by
    have hd : ∀ m, m < b ^ (n + 1) → m / b < b ^ n := fun m hm => by rwa [Nat.div_lt_iff_lt_mul hb, ← pow_succ]
    have := digits_eq hb n (k / b) (k' / b) (hd k hk) (hd k' hk') fun t ht => by
      simpa only [pow_succ', Nat.div_div_eq_div_mul] using h (t + 1) (by omega)
    rw [← Nat.div_add_mod k b, ← Nat.div_add_mod k' b, this, show k % b = k' % b by simpa using h 0 (by omega)]
variable [Inhabited π.kem.CT]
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
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {c : Core p π}
theorem Wf.toApart {G} (h : Wf mat Γ H E c G) : Apart c :=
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
  by_cases hk : k < (roll b.2).length
  swap
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  rw [← (roll_nodup b.2).idxOf_getElem k hk]
  by_cases e₀ : (roll b.2)[k] = i
  · rw [e₀, he, he', A.inj e e' (.parcel none) trivial (get_parcel own) (get_parcel own')]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (all _ (List.getElem_mem hk) e₀)
  have ha' : c.wire sid i d' (roll b.2)[k] = some a := by simpa only [if_neg e₀, ha] using congrFun same (roll b.2)[k]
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
def Core.Routed (c : Core p π) : In p π → Keyed.In p π.bare → Prop
  | .mask f K ct sid i l κ, y => ∃ b, c.batch sid = some b ∧ y = .mask f K ct b i l κ
  | .kappa k sid i l, y => ∃ b, c.batch sid = some b ∧ y = .kappa k b i l
  | .stream k sid i l, y => ∃ b, c.batch sid = some b ∧ y = .stream k b i l
  | .half k sid i l, y => ∃ b, c.batch sid = some b ∧ y = .half k b i l
  | .tagKey k sid i l, y => ∃ b, c.batch sid = some b ∧ y = .tagKey k b i l
  | .tag k sid i l d, y => ∃ b z, c.batch sid = some b ∧ c.get d = some (.claim b z) ∧ y = .tag k b i l z
  | .pad k sid i l d n, y => ∃ b V G, c.batch sid = some b ∧ c.get d = some (.group b V G) ∧ y = .pad k b V G n i l
  | .coin d, y => (∃ b i w, c.get d = some (.dealing b i w) ∧ y = .deal b i w) ∨ ∃ b V, c.get d = some (.script b V) ∧ y = .coin b V
  | _, _ => False
omit [Inhabited π.kem.CT] in
/-- The route of an input, and its distribution. -/
theorem route_some {x : In p π} {y} (h : c.route x = some y) : c.Routed x y.1 ∧ (Keyed.In.law y.1).map (cast y.2) = x.law := by
  cases x <;> simp only [route, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq] at h
  case tag => obtain ⟨b, hb, z, hz, rfl⟩ := h; exact ⟨⟨b, z, hb, get_claim hz, rfl⟩, PMF.map_id _⟩
  case pad =>
    obtain ⟨b, hb, m, hm, e⟩ := h
    cases m <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨rfl, rfl⟩ := e; exact ⟨⟨_, _, _, hb, hm, rfl⟩, PMF.map_id _⟩
  case coin =>
    obtain ⟨m, hm, e⟩ := h
    cases m <;> cases e
    · exact ⟨.inr ⟨_, _, hm, rfl⟩, PMF.map_id _⟩
    · exact ⟨.inl ⟨_, _, _, hm, rfl⟩, PMF.map_id _⟩
  all_goals obtain ⟨b, hb, rfl⟩ := h; exact ⟨⟨b, hb, rfl⟩, PMF.map_id _⟩
omit [Inhabited π.kem.CT] in
theorem Core.Routed.kind {x : In p π} {y} (h : c.Routed x y) : x.ctorIdx = min y.ctorIdx 7 := by
  cases x <;> simp only [Core.Routed] at h
  case tag => obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  case pad => obtain ⟨_, _, _, _, _, rfl⟩ := h; rfl
  case coin => obtain ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ := h <;> rfl
  all_goals obtain ⟨_, _, rfl⟩ := h; rfl
theorem Apart.route (A : Apart c) {x x' : In p π} {y} (h : c.Routed x y) (h' : c.Routed x' y) : x = x' := by
  have k := h.kind.trans h'.kind.symm
  cases x <;> cases x' <;> simp only [In.ctorIdx, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one,
    zero_ne_one, one_ne_zero, Nat.reduceEqDiff] at k <;> simp only [Core.Routed] at h h'
  case tag.tag =>
    obtain ⟨_, _, hb, hz, rfl⟩ := h; obtain ⟨_, _, hb', hz', e⟩ := h'; cases e
    rw [A.batch _ _ _ hb hb', A.inj _ _ (.claim ..) trivial hz hz']
  case pad.pad =>
    obtain ⟨_, _, _, hb, hz, rfl⟩ := h; obtain ⟨_, _, _, hb', hz', e⟩ := h'; cases e
    rw [A.batch _ _ _ hb hb', A.inj _ _ (.group ..) trivial hz hz']
  case coin.coin =>
    obtain ⟨_, _, _, hz, rfl⟩ | ⟨_, _, hz, rfl⟩ := h <;> obtain ⟨_, _, _, hz', e⟩ | ⟨_, _, hz', e⟩ := h' <;> cases e
    · rw [A.inj _ _ (.dealing ..) trivial hz hz']
    · rw [A.inj _ _ (.script ..) trivial hz hz']
  all_goals
    obtain ⟨_, hb, rfl⟩ := h; obtain ⟨_, hb', e⟩ := h'; cases e
    rw [A.batch _ _ _ hb hb']

theorem oneToOne : OneToOne := fun _ _ _ _ _ _ _ _ _ _ w =>
  ⟨fun _ _ _ _ h h' e => w.toApart.route (route_some h).1 (e ▸ (route_some h').1), fun _ _ _ _ _ => w.toApart.wires⟩

/-! ## Meanings -/
/-- What a new digest means, case by case. -/
def Core.Meant (c : Core p π) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (γ : Party p → Ext Fq) :
    In p π → Meaning p π → Prop
  | .hash (.parcel w), m => m = .parcel w
  | .hash (.body v), m => m = .body v
  | .hash (.matrix v), m => m = .matrix v
  | .hash (.key rho t), m => m = .key rho t
  | .hash (.task ..), m => ∃ j, m = .task j
  | .hash (.list task M o), m => ∃ b : Below p π, c.members task M o = some b.2 ∧ m = .batch b o
  | .hash (.gamma sid i d), m => ∃ b w, c.batch sid = some b ∧ c.wires sid i d = some w ∧ m = .dealing b i w
  | .hash (.first sid D h a), m => ∃ b, c.batch sid = some b ∧
      (∀ i, ∀ k ∈ h i, (c.wires sid i k.digests).isSome ∧ values b.2 i (coefficients b.2 i k.sums) = k.sums) ∧
      (match b.1 with | .keygen => a = none | .sign y .. => ∃ d ∈ a, c.get d = some (.matrix (mat y.rho y.t))) ∧
      m = .script b ⟨D, c.heads sid b h γ, []⟩
  | .hash (.next V e), m => ∃ b W, c.get V = some (.script b W) ∧ m = .script b (W.push e)
  | .hash (.group V G), m => ∃ b W, c.get V = some (.script b W) ∧ m = .group b W G
  | .hash (.name sid V k), m => ∃ M W rho t, c.batch sid = some (.keygen, M) ∧ c.get V = some (.script (.keygen, M) W) ∧
      c.get k = some (.key rho t) ∧ m = .label ⟨M, W, rho, t⟩
  | .hash (.statement kind sid V d), m => ∃ b y, c.batch sid = some b ∧ m = .claim b y ∧ match y with
      | .vote => kind = 7 ∧ V = 0 ∧ d = 0
      | .vouch W => c.get V = some (.script b W) ∧ d = 0 ∧ kind = if (shape Γ H E b W).1 then 3 else 1
      | .shares W v => c.get V = some (.script b W) ∧ c.get d = some (.body v) ∧
          kind = if (shape Γ H E b W).1 then 3 + (shape Γ H E b W).2 else 2
  | .nonce n i task ek, m => (∀ y ∈ c.means, ∀ i task ek, y.2 ≠ .nonce n i task ek) ∧ m = .nonce n i task ek
  | _, _ => False
omit [Inhabited π.kem.CT] in
theorem meant {γ} {x : In p π} {m} (h : c.meaning mat Γ H E γ x = some m) : c.Meant mat Γ H E γ x m := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | y | _
  case nonce => simpa only [Core.Meant, meaning, Option.ite_none_right_eq_some, Option.some.injEq, eq_comm (b := m)] using h
  case hash =>
    cases y
    case task job _ k =>
      rcases job with _ | _ <;> rcases k with _ | k <;> simp only [meaning, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
      · exact ⟨_, h.symm⟩
      · obtain ⟨_, _, _, rfl⟩ := h; exact ⟨_, rfl⟩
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
      obtain ⟨⟨_, M⟩, hb, a, ha, h⟩ := h
      cases a <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨rfl, W, hW, rfl⟩ := h
      exact ⟨M, W, _, _, hb, get_within hW, ha, rfl⟩
    all_goals simp only [meaning, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
    case list => obtain ⟨j, -, M, hM, rfl⟩ := h; exact ⟨(j, M), hM, rfl⟩
    case gamma => obtain ⟨b, hb, w, hw, rfl⟩ := h; exact ⟨b, w, hb, hw, rfl⟩
    case first => obtain ⟨b, hb, ⟨k, a⟩, rfl⟩ := h; exact ⟨b, hb, k, a, rfl⟩
    case next => obtain ⟨⟨b, W⟩, hV, rfl⟩ := h; exact ⟨b, W, get_script hV, rfl⟩
    case group => obtain ⟨⟨b, W⟩, hV, rfl⟩ := h; exact ⟨b, W, get_script hV, rfl⟩
    all_goals exact h.symm
  all_goals cases h
end Gyre.Keyed.Typed
