import Refine.Freshet.Proof.Carry.Oracles
import Refine.Freshet.Proof.Carry.Vouch.Spec
import Refine.Freshet.Proof.Carry.Vouch.Acts
/-! # Keys and table under fetched tables -/
noncomputable section
namespace Refine.Freshet.Whole.Vouch
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals SeedsFit)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}
open Oracle Refine.Freshet.Prepare.Laying
variable {T T' : Y.Table} {a : Rho × Mat} {g : Group} {κ : Fin Y.U} {π : Dealing.Plan Y.G} {x z : Prepare.Opened} {req sid own : Bytes}
  {pd : Dig} {k k' : Mark}

/-- The opening at place j of key c in a request. -/
def opsOf (Y : Setting) (req : Bytes) (c : Fin Y.K) (j : Fin Y.G.D) : Op := opIn (cut req (51 * (c.val * (Y.s.f + 1) + j.val)) 51)
def spot (κ : Fin Y.U) (π : Dealing.Plan Y.G) (req : Bytes) (c : Fin Y.K) (j : Fin Y.G.D) : Point Y.G :=
  .commit (κ, π.place (.inl c) j) (opsOf Y req c j)
/-- What an opened state holds of the plan. -/
structure Knows (π : Dealing.Plan Y.G) (x : Prepare.Opened) : Prop where
  (deal : π.deal.Ok) (sums : x.plan.sums.length = Y.K) (makers : x.plan.makers.length = Y.s.f + 1)
  (each : ∀ c, x.plan.makers = .ofFn (fun i => (π.Kd c i).val + 1) ∧ π.sum c = x.plan.sums[c.val]! ∧ ∀ j, let e := π.place (.inl c) j
    x.sorted[e.1.val]!.keys[c.val]! = e.2 ∧ cut x.digests[e.1.val]! (64 * e.2.val) 64 = .ofFn (π.deal.cm e.1 e.2))

theorem Knows.maker (h : Knows π x) (c : Fin Y.K) (j : Fin Y.G.D) : x.plan.makers[j.val]! = (π.place (.inl c) j).1.val + 1 := by
  rw [(h.each c).1, getElem!_pos _ _ (by rw [List.length_ofFn]; exact j.is_lt), List.getElem_ofFn]; rfl
theorem commit_at (ok : Y.Ok) (hk : Fair k) (h : Knows π x) (len : 51 * Y.K * (Y.s.f + 1) ≤ req.length) (c : Fin Y.K) (j : Fin Y.G.D)
    (fit : SeedsFit (cut req (51 * (c.val * (Y.s.f + 1) + j.val)) 51)) :
    let v : Dig × _root_.RangeKeys.Cover Y.G.toSetting := T (spot κ π req c j)
    commit (tabled a T κ sid own pd k) sid x.plan.makers[j.val]! x.sorted[x.plan.makers[j.val]! - 1]!.keys[c.val]!
      (cut req (51 * (c.val * (Y.s.f + 1) + j.val)) 51) = (.ofFn v.1, v.2.1) := by
  have hj : j.val < Y.s.f + 1 := j.is_lt
  have := Nat.mul_le_mul_right (Y.s.f + 1) (Nat.succ_le_of_lt c.is_lt)
  rw [h.maker c j, Nat.add_sub_cancel, ((h.each c).2.2 j).1, ← seedBytes_opIn (by
    rw [Nat.mul_assoc] at len; rw [Nat.succ_mul] at this; simp only [cut, List.length_take, List.length_drop]; omega) fit]
  exact commit_eq ok hk _ _ ((h.deal.2 _).1 c) _
theorem split_place {e : ℕ} (he : e < Y.K * (Y.s.f + 1)) : ∃ (c : Fin Y.K) (j : Fin Y.G.D), e = c.val * (Y.s.f + 1) + j.val :=
  ⟨⟨e / (Y.s.f + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 he⟩, ⟨e % (Y.s.f + 1), Nat.mod_lt _ (by omega)⟩, (Nat.div_add_mod' _ _).symm⟩
theorem place_mod (c : ℕ) (j : Fin Y.G.D) : (c * (Y.s.f + 1) + j.val) % (Y.s.f + 1) = j.val ∧ (c * (Y.s.f + 1) + j.val) / (Y.s.f + 1) = c := by
  have hj : j.val < Y.s.f + 1 := j.is_lt
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  exact ⟨rfl, rfl⟩
theorem keys_same (ok : Y.Ok) (hk : Fair k) (hk' : Fair k') (h : Knows π x) (len : 51 * Y.K * (Y.s.f + 1) ≤ req.length)
    (hT : ∀ c j, T' (spot κ π req c j) = T (spot κ π req c j)) (pd' : Dig) :
    x.plan.keys (tabled a T' κ sid own pd' k') g sid x.sorted x.digests req = x.plan.keys (tabled a T κ sid own pd k) g sid x.sorted x.digests req := by
  refine planKeys_congr _ _ _ _ _ fun e he fit => ?_
  rw [h.sums, h.makers] at he
  obtain ⟨c, j, rfl⟩ := split_place he
  simp only [h.makers, place_mod, commit_at ok hk h len c j fit, commit_at ok hk' h len c j fit, hT]
omit [Lock] in
theorem flatMap_range {α : Type} (n : ℕ) (f : ℕ → List α) : (List.range n).flatMap f = (List.ofFn fun c : Fin n => f c).flatten := by
  rw [List.flatMap_def]; congr 1; exact List.ext_getElem (by simp) fun i _ _ => by simp
theorem keys_ok (ok : Y.Ok) (hk : Fair k) (h : Knows π x) (len : 51 * Y.K * (Y.s.f + 1) ≤ req.length) {keys : Bytes}
    (e : x.plan.keys (tabled a T κ sid own pd k) g sid x.sorted x.digests req = .ok keys) :
    (∀ (c : Fin Y.K) (j : Fin Y.G.D), SeedsFit (cut req (51 * (c.val * (Y.s.f + 1) + j.val)) 51) ∧
      (T (spot κ π req c j) : Dig × _root_.RangeKeys.Cover Y.G.toSetting).1 = π.deal.cm (π.place (.inl c) j).1 (π.place (.inl c) j).2) ∧
    keys = (List.ofFn fun c => (PK.of g.a (keyFrom T κ π (opsOf Y req) c)).encode).flatten := by
  unfold Plan.keys at e
  simp only [h.sums, h.makers] at e
  split at e
  · cases e
  rename_i none
  cases e
  rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at none
  have all (c : Fin Y.K) (j : Fin Y.G.D) := none (c.val * (Y.s.f + 1) + j.val) (List.mem_range.2 (by
    have := Nat.mul_le_mul_right (Y.s.f + 1) (Nat.succ_le_of_lt c.is_lt)
    have hj : j.val < Y.s.f + 1 := j.is_lt
    rw [Nat.succ_mul] at this; omega))
  simp only [decide_eq_true_eq, not_not, place_mod] at all
  refine ⟨fun c j => ⟨(all c j).1, ?_⟩, ?_⟩
  · have e := (all c j).2
    rw [commit_at ok hk h len c j (all c j).1, h.maker c j, Nat.add_sub_cancel, ((h.each c).2.2 j).1, ((h.each c).2.2 j).2] at e
    exact (List.ofFn_injective e).symm
  · rw [flatMap_range]
    refine congrArg (fun f => (List.ofFn f).flatten) (funext fun c => ?_)
    rw [keyFrom, (h.each c).2.1, Finset.sum_range]
    refine congrArg (fun u => (PK.of g.a (_ - u)).encode) (Finset.sum_congr rfl fun j _ => ?_)
    simp only [place_mod (Y := Y) c j, commit_at ok hk h len c j (all c j).1]; rfl
theorem keyVectors_eq (ok : Y.Ok) (hk : Fair k) (h : Knows π x) (len : 51 * Y.K * (Y.s.f + 1) ≤ req.length)
    (fit : ∀ (c : Fin Y.K) (j : Fin Y.G.D), SeedsFit (cut req (51 * (c.val * (Y.s.f + 1) + j.val)) 51))
    (hT : ∀ c j, T' (spot κ π req c j) = T (spot κ π req c j)) :
    keyVectors (tabled a T' κ x.session.sid own pd k) x req = keyFrom T κ π (opsOf Y req) := by
  funext c
  rw [keyVectors, keyFrom, (h.each c).2.1, Finset.sum_range]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => ?_)
  simp only [commit_at ok hk h len c j (fit c j)]
  exact congrArg (fun v : Dig × _root_.RangeKeys.Cover Y.G.toSetting => v.2.1) (hT c j)

/-- The entries of a table that was read pass the model's test. -/
theorem entries_fit {τ : Table} (h : τ.Ok) (views : τ.terms.views = Y.G.V) (span : τ.terms.span = Y.row.L)
    (few : ∀ v < Y.G.V, (τ.entry v).nonce ≠ noNonce → (τ.entry v).nonce < π.size) :
    π.Entries (entriesOf τ) ∧ ∀ v : Fin Y.G.V, ∀ e ∈ entriesOf (Y := Y) τ v, (τ.entry v).nonce ≠ noNonce ∧ e.1.val = (τ.entry v).nonce := by
  have one : ∀ v : Fin Y.G.V, ∀ e ∈ entriesOf (Y := Y) τ v, (τ.entry v).nonce ≠ noNonce ∧ e.1.val = (τ.entry v).nonce := fun v e he => by
    simp only [entriesOf] at he
    split at he
    · cases he
    rename_i c
    cases he
    exact ⟨c, Nat.mod_eq_of_lt ((few v v.is_lt c).trans_le (min_le_left _ _))⟩
  have fit := h.2.2.2.2
  refine ⟨⟨fun v n w e => ?_, fun v v' n n' w w' lt e e' => ?_⟩, one⟩
  · obtain ⟨c, en⟩ := one v _ e
    dsimp only at en
    rw [en]
    have := (fit v (v.is_lt.trans_eq views.symm) c).1
    rw [span] at this
    exact ⟨few v v.is_lt c, this⟩
  · obtain ⟨c, en⟩ := one v _ e
    obtain ⟨c', en'⟩ := one v' _ e'
    exact Fin.lt_def.2 (en.trans_lt (((fit v' (v'.is_lt.trans_eq views.symm) c').2.2 v lt c).trans_eq en'.symm))

/-- The bytes of the table for the key vectors keys, and the point of its digest. -/
def tableBytes (Y : Setting) (a : Rho × Mat) (x : Prepare.Opened) (req : Bytes) (keys : Fin Y.K → Vec 6 Fq) : Bytes :=
  x.digest ++ (x.session.shape.terms (List.ofFn fun c => (PK.of a (keys c)).encode).flatten).bytes ++ byteList x.base ++
    req.drop (51 * Y.K * (Y.s.f + 1))
def tableSpot (κ : Fin Y.U) (pd : Dig) (tb : Bytes) : Point Y.G := .g (.table (.ofFn pd ++ tb) (Y.G.ents κ (entriesIn Y tb)))
/-- What a table that passed tells. -/
structure Tabled (T : Y.Table) (a : Rho × Mat) (κ : Fin Y.U) (π : Dealing.Plan Y.G) (x : Prepare.Opened) (req : Bytes) (τ : Table) : Prop where
  (fit : ∀ c j, (T (spot κ π req c j) : Dig × _root_.RangeKeys.Cover Y.G.toSetting).1 = π.deal.cm (π.place (.inl c) j).1 (π.place (.inl c) j).2)
  (tab : let keys := keyFrom T κ π (opsOf Y req); let tb := tableBytes Y a x req keys
    τ.tab = .ofFn (T (tableSpot κ (T (.tab κ π keys)) tb) : Dig) ∧ entriesOf τ = entriesIn Y tb ∧
      τ.terms = x.session.shape.terms (List.ofFn fun c => (PK.of a (keys c)).encode).flatten)
  (ok : τ.Ok ∧ τ.s = Y.s ∧ τ.base = x.base ∧ τ.tab.length = 64)
  (few : ∀ v < Y.G.V, (τ.entry v).nonce ≠ noNonce → (τ.entry v).nonce < x.nonces.length)
/-- Both runs test alike up to the table. T₁ holds the true commitments, and T' the true digest of the table too. -/
theorem tabulate_both (ok : Y.Ok) (hg : g.s = Y.s) (ha : g.a = a) (hk : Fair k) (hk' : Fair k') (h : Knows π x) (sz : Vouch.Sizes g x)
    (hs : x.session.shape = shapeOf (Y.sh κ))
    (same : z.session = x.session ∧ z.digests = x.digests ∧ z.sorted = x.sorted ∧ z.base = x.base ∧ z.plan = x.plan ∧
      z.digest = x.digest ∧ z.nonces.length = x.nonces.length) {T₁ : Y.Table} (h₁ : ∀ c j, T₁ (spot κ π req c j) = T (spot κ π req c j))
    (h' : ∀ c j, T' (spot κ π req c j) = T (spot κ π req c j)) :
    let sid := x.session.sid; let keys := keyVectors (tabled a T₁ κ sid [] 0 fun _ _ => none) z req; let pd' : Dig := T (.tab κ π keys)
    let O := tabled a T κ sid [] (T (.tab κ π (keyVectors (tabled a T κ sid [] 0 fun _ _ => none) x req))) k
    T' (tableSpot κ pd' (tableBytes Y a z req keys)) = T (tableSpot κ pd' (tableBytes Y a z req keys)) →
    tabulate (tabled a T' κ sid [] pd' k') g z req = tabulate O g x req ∧
      ∀ τ, tabulate O g x req = .ok τ → keys = keyFrom T κ π (opsOf Y req) ∧ Tabled T a κ π x req τ := by
  intro sid keys pd' O ht
  have sh := sizes ok hg κ
  rw [← hs] at sh
  have zk : keys = keyVectors (tabled a T₁ κ sid [] 0 fun _ _ => none) x req := by
    funext c; simp only [keys, keyVectors, same]
  have zt : ∀ u, tableBytes Y a z req u = tableBytes Y a x req u := fun u => by simp only [tableBytes, same]
  have good : ∀ ks, req.length = 51 * x.session.shape.keys * x.plan.makers.length + 774 * x.session.shape.views →
      x.plan.keys O g sid x.sorted x.digests req = .ok ks → keys = keyFrom T κ π (opsOf Y req) ∧
      O = tabled a T κ sid [] pd' k ∧ x.digest ++ (x.session.shape.terms ks).bytes ++ byteList x.base ++
        req.drop (51 * x.session.shape.keys * x.plan.makers.length) = tableBytes Y a x req keys := fun ks len e => by
    rw [sh.keys, h.makers] at len
    obtain ⟨all, rfl⟩ := keys_ok ok hk h (len ▸ Nat.le_add_right _ _) e
    have e1 := zk.trans (keyVectors_eq ok only_none h (len ▸ Nat.le_add_right _ _) (fun c j => (all c j).1) h₁)
    refine ⟨e1, ?_, by rw [e1, tableBytes, sh.keys, h.makers, ha]⟩
    simp only [O, pd']
    rw [keyVectors_eq ok only_none h (len ▸ Nat.le_add_right _ _) (fun c j => (all c j).1) fun _ _ => rfl, e1]
  refine ⟨tabulate_congr same fun len => ⟨keys_same ok hk hk' h (by rw [len, sh.keys, h.makers]; exact Nat.le_add_right _ _) h' _,
    fun ks e => ?_⟩, fun τ e => ?_⟩
  · obtain ⟨-, eO, eb⟩ := good ks len e
    rw [tableFrom, tableFrom, eb, eO, readTable_tab _ Y.O, readTable_tab (tabled a T _ _ _ _ _) Y.O, hg, table_eq ok hk, table_eq ok hk']
    rw [zt] at ht
    exact congrArg (fun v : Dig => (fun τ : Table => { τ with tab := List.ofFn v }) <$> readTable Y.O Y.s _) ht
  · obtain ⟨len, few, ks, e, et⟩ := tabulate_ok e
    obtain ⟨e1, eO, eb⟩ := good ks len e
    obtain ⟨t1, t2, t3, t4, -, t6⟩ := table_read sz.ok sz.fits sz.digest (sz.sums ▸ keys_length e) sz.base sz.small et
    obtain ⟨all, ek⟩ := keys_ok ok hk h (by rw [len, sh.keys, h.makers]; exact Nat.le_add_right _ _) e
    rw [tableFrom, eb] at et
    obtain ⟨u1, -, u3⟩ := table_ok et (t1 ▸ t6) (by rw [t1, t3, sz.base])
    refine ⟨e1, fun c j => (all c j).2, ⟨?_, ?_, by rw [t2, ek, ha]⟩, ⟨u1, t1.trans hg, t3, t4⟩, sh.views ▸ few⟩
    · rw [u3, eO, hg, table_eq ok hk, ← e1]; rfl
    · rw [← e1, entriesIn, readTable_tab Y.O O, ← hg, et]; rfl

end Refine.Freshet.Whole.Vouch
