import Refine.OutsideTables.Proof.Signer.Close
/-! # List -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)
open ControlFlow

theorem name_eq (a b : view.Name) : view.Name.Insts.CoreCmpPartialEqName.eq a b = ok (decide (a = b)) := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  simp only [view.Name.Insts.CoreCmpPartialEqName.eq, array_eq, bind_tc_ok, view.Name.mk.injEq]
  by_cases c : a1 = b1 <;> by_cases d : a2 = b2 <;> simp [c, d]
/-- The names and the places of their batches read as these items. -/
def Picks (m : Store) (names : List view.Name) (at' : List Usize) (l : List (Item × Held)) : Prop :=
  names.map item = l.map (·.1) ∧ at'.map (m[·.val]?) = l.map (some ·.2)
theorem item_spec (W : Words64) {G : Signer} {m} (h : IsMemory G m) (A : Approval) (b : Bytes) (i : Usize) (short : Slice U8) {names at' l}
    (ls : short.val.length = 10) (e : bytes short.val = piece b (2 + 10 * i.val) 10) (p : Picks m.stock names.val at'.val l)
    (len : l.length < 64) : Signer.item G (.Ok ()) (A.signers, i, short) names at' ⦃ r names' at'' =>
      Matches (fun _ l' => Picks m.stock names'.val at''.val l') r (more m A b l i.val) ⦄ := by
  have big := usize_big
  have st := h.stock
  have l1 : names.val.length = l.length := by simpa using congrArg List.length p.1
  have l2 : at'.val.length = l.length := by simpa using congrArg List.length p.2
  simp only [Signer.item, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, more, ← e]
  refine spec_bind (Pₘ := fun k => k.val = kindAt i.val) ?_ fun k hk => spec_bind (batch_spec G short (by omega)) fun o ho => ?_
  · unfold kindAt
    split
    · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; simp [view.COIN])
    · simp only [lift, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      rw [if_neg (by scalar_tac)]; scalar_tac
  rw [← st, ← ho]
  cases o with
  | none => exact (spec_ok _).2 rfl
  | some a =>
  have ha : a.val < G.stock.val.length := (List.findIdx?_eq_some_iff_getElem.1 ho.symm).1
  simp only [Option.map_some, Option.bind_some, List.getElem?_eq_getElem ha]
  step as ⟨y, hy⟩
  refine tail_index short ls fun j hj => ?_
  have en : item ⟨y.rid, k, j⟩ = ⟨ridOf G.stock.val[a.val], kindAt i.val, number ((bytes short.val).drop 8)⟩ := by simp only [item, hk, hj, hy, ridOf]
  have mem : (⟨y.rid, k, j⟩ : view.Name) ∈ names.val ↔ item ⟨y.rid, k, j⟩ ∈ l.map (·.1) := by
    rw [← p.1, List.mem_map_of_injective (item_inj W)]
  simp only [contains_eq view.Name.Insts.CoreCmpPartialEqName name_eq, distinct_eq, lasting_holds, bind_tc_ok, deref_val, mem, en, ← apply_ite ok]
  step as ⟨y1, hy1⟩
  refine spec_bind (free_spec ..) fun c hc => ?_
  rw [hy1, hk, hj] at hc
  split
  swap
  · rw [if_neg fun q => ‹¬ _› (hc.2 q.1)]; exact (spec_ok _).2 rfl
  by_cases d : (⟨ridOf G.stock.val[a.val], kindAt i.val, number ((bytes short.val).drop 8)⟩ : Item) ∈ l.map (·.1)
  · rw [if_pos (by simp only [d, decide_true, if_true]), if_neg fun q => q.2 d]; exact (spec_ok _).2 rfl
  rw [if_neg (by simp only [d, decide_false, Bool.false_eq_true, if_false, not_false_eq_true]), if_pos ⟨hc.1 ‹_›, d⟩]
  step as ⟨y2, hy2⟩
  split
  · rename_i q; rw [if_neg (by simpa [hy2] using q)]; exact (spec_ok _).2 rfl
  rename_i q
  rw [if_pos (UScalar.eq_of_val_eq (by simpa [hy2] using q))]
  step as ⟨n1, h1⟩
  step as ⟨n2, h2⟩
  exact ⟨by rw [h1, List.map_append, p.1, List.map_singleton, en]; simp, by rw [h2, List.map_append, (st ▸ p :).2]; simp [ha]⟩

/-- A batch after these items are spent. -/
def spendOn (l : List Item) (h : Held) : Held := l.foldl (fun h x => if ridOf h = x.rid then spent x.kind x.index h else h) h
theorem spend_map (l : List Item) : ∀ m : Store, l.foldl (fun m x => m.at x (spent x.kind x.index)) m = m.map (spendOn l) := by
  induction l with
  | nil => exact fun m => (List.map_id m).symm
  | cons a l ih => intro m; rw [List.foldl_cons, ih, Store.at, List.map_map]; rfl
theorem spendOn_keeps (l : List Item) (h : Held) : (spendOn l h).rid = h.rid ∧ (spendOn l h).order = h.order ∧
    (spendOn l h).kits.val.length = h.kits.val.length ∧ ∀ i, ⟨ridOf h, 0, i⟩ ∉ l → (spendOn l h).attempts.val[i]? = h.attempts.val[i]? := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | append_singleton l x ih =>
    obtain ⟨a, b, c, d⟩ := ih
    rw [spendOn, List.foldl_concat, ← spendOn]
    split
    · refine ⟨(spent_rid ..).trans a, (spent_order ..).trans b, by rw [← c]; unfold spent; split <;> simp, fun i n => ?_⟩
      rw [← d i fun q => n (List.mem_append_left _ q)]
      unfold spent
      split <;> try rfl
      rw [alter_val, List.getElem?_modify_ne]
      refine fun q => n (List.mem_append_right _ (List.mem_singleton.2 ?_))
      rw [ridOf, ← a, ← ridOf, ‹ridOf _ = x.rid›, ← q, ← ‹x.kind = 0›]
    · exact ⟨a, b, c, fun i n => d i fun q => n (List.mem_append_left _ q)⟩
theorem set_spent {m : Store} (n : (m.map ridOf).Nodup) {l} (v : alloc.vec.Vec Held) (e : v.val = m.map (spendOn l)) (i : Usize) {h} {x : Item}
    (eh : m[i.val]? = some h) (r : ridOf h = x.rid) : (v.set i (spent x.kind x.index (spendOn l h))).val = m.map (spendOn (l ++ [x])) := by
  have q : (m.map (spendOn l))[i.val]? = some (spendOn l h) := by rw [List.getElem?_map, eh]; rfl
  have := modify_at (m := m.map (spendOn l)) (by rwa [List.map_map, show ridOf ∘ spendOn l = ridOf from funext fun h => by simp only [Function.comp, ridOf, (spendOn_keeps l h).1]]) q x
    (by rw [ridOf, (spendOn_keeps l h).1]; exact r) (spent x.kind x.index)
  rw [← spend_map (l ++ [x]), List.foldl_concat, spend_map, ← this, List.modify_eq_set_getElem?, q, ← e]; simp
theorem at_map {m : Store} {l} {v : alloc.vec.Vec Held} (e : v.val = m.map (spendOn l)) {i : ℕ} {h} (eh : m[i]? = some h) :
    ∃ hi : i < v.val.length, v.val[i] = spendOn l h := List.getElem?_eq_some_iff.1 (by rw [e, List.getElem?_map, eh]; rfl)
theorem hold_spec (G : Signer) {m : Store} (n : (m.map ridOf).Nodup) {l} (e : G.stock.val = m.map (spendOn l)) (na nk : view.Name) (fa fk : Usize)
    {a k : Item × Held} {t} (positions digests) (ea : item na = a.1 ∧ m[fa.val]? = some a.2 ∧ ridOf a.2 = a.1.rid ∧ a.1.kind = 0 ∧ a.1 ∉ l)
    (ek : item nk = k.1 ∧ m[fk.val]? = some k.2 ∧ ridOf k.2 = k.1.rid ∧ k.1.kind = 1 ∧ k.1.index < k.2.kits.val.length)
    (et : a.2.attempts.val[a.1.index]? = some (some t)) (lp : positions.val.length < 64) (ld : digests.val.length < 64) :
    Signer.hold G (.Ok ()) (Array.make 2#usize [na, nk], Array.make 2#usize [fa, fk]) positions digests ⦃ r G' positions' digests' =>
      r = .Ok () ∧ G' = { G with stock := G'.stock } ∧ G'.stock.val = m.map (spendOn (l ++ [a.1, k.1])) ∧ digests'.val = digests.val ++ [(t.d, nk)] ∧
      ∃ y, positions'.val = positions.val ++ [y] ∧
        IsPlace G.s y ⟨a.1, k.1, (a.2.order.turn.val, k.2.order.turn.val), t, .Listed, none, none, zeros 64⟩ ⦄ := by
  have big := usize_big
  obtain ⟨a1, a2, a3, a4, a5⟩ := ea
  obtain ⟨k1, k2, k3, k4, k5⟩ := ek
  have ia : na.index.val = a.1.index := congrArg Item.index a1
  have ik : nk.index.val = k.1.index := congrArg Item.index k1
  have z {T : Type} (u v : T) : (Array.make 2#usize [u, v]).index_usize 0#usize = ok u ∧ (Array.make 2#usize [u, v]).index_usize 1#usize = ok v :=
    ⟨by simp [Array.index_usize], by simp [Array.index_usize]⟩
  obtain ⟨la, q⟩ := at_map e a2
  rw [← (spendOn_keeps l a.2).2.2.2 _ (by rwa [a3, ← a4]), ← ia] at et
  obtain ⟨lt, et⟩ := List.getElem?_eq_some_iff.1 et
  simp only [Signer.hold, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
  simp only [(z _ _).1, (z _ _).2, bind_tc_ok]
  step as ⟨h, back, eh, eb⟩
  rw [q] at eh
  subst eh eb
  step as ⟨o, back, eo, eb⟩
  rw [et] at eo
  subst eo eb
  have e1 := set_spent n G.stock e fa a2 a3
  rw [a4, spent, ← ia, ← set_alter] at e1
  generalize G.stock.set fa _ = v1 at e1
  obtain ⟨lk, q⟩ := at_map e1 k2
  step as ⟨h, back, eh, eb⟩
  rw [q] at eh
  subst eh eb
  have := (spendOn_keeps (l ++ [a.1]) k.2).2.2.1
  step as ⟨_, back, _, eb⟩
  subst eb
  step as ⟨d, hd⟩
  have e2 := set_spent n v1 e1 fk k2 k3
  rw [k4, spent, ← ik, ← set_alter, List.append_assoc] at e2
  generalize v1.set fk _ = v3 at e2
  obtain ⟨_, qa⟩ := at_map e2 a2
  obtain ⟨_, qk⟩ := at_map e2 k2
  step as ⟨h2, e3⟩
  step as ⟨h3, e4⟩
  simp only [list.Position.new, bind_assoc_eq, bind_tc_ok]
  refine spec_bind default_spec fun b0 h0 => spec_bind default_spec fun b1 h1 => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun ps hp => (spec_ok _).2 ?_
  refine ⟨rfl, rfl, e2, hd, _, hp, ⟨by simp [a1, k1], ?_⟩, ⟨rfl, rfl, rfl, by simp [zeros, bytes]; rfl⟩, .none, b0, b1, rfl, ?_, ?_⟩
  · simp [nats, e3, e4, qa, qk, (spendOn_keeps _ _).2.1]
  · rwa [if_neg (by simp)]
  · rwa [if_neg nofun]
theorem places_append : ∀ (c : ℕ) (l l' : List (Item × Held)), l.length = 2 * c → Memory.places (l ++ l') = Memory.places l ++ Memory.places l'
  | 0, [], _, _ => rfl
  | c + 1, a :: k :: l, l', h => by
    simp only [List.cons_append, Memory.places, places_append c l l' (by simp at h; omega), List.append_assoc]
theorem Picks.at {m names at' l} (p : Picks m names at' l) {j : ℕ} (h : j < l.length) :
    (∃ h', item (names[j]'h') = l[j].1) ∧ ∃ h', m[(at'[j]'h').val]? = some l[j].2 := by
  have l1 : names.length = l.length := by simpa using congrArg List.length p.1
  have l2 : at'.length = l.length := by simpa using congrArg List.length p.2
  exact ⟨⟨l1 ▸ h, by simpa [h, l1] using congrArg (·[j]?) p.1⟩, l2 ▸ h, by simpa [h, l2] using congrArg (·[j]?) p.2⟩

theorem holds_spec (G : Signer) {p} {m : Store} {S} (n : (m.map ridOf).Nodup) (fit : ∀ h ∈ m, FitHeld p h) (names : Slice view.Name) (at' : Slice Usize)
    {coin rest} (c : Usize) (hc : c.val ≤ 16) (pk : Picks m names.val at'.val (coin :: rest)) (len : rest.length = 2 * c.val)
    (once : ((coin :: rest).map (·.1)).Nodup) (f : ∀ x ∈ rest, Found m S x) (kinds : ∀ j, ∀ x ∈ rest[j]?, x.1.kind = j % 2)
    (e : G.stock.val = m.map (spendOn [coin.1])) (u v) (eu : u.val = []) (ev : v.val = []) :
    Signer.open_loop ⟨0#usize, c⟩ G names at' (.Ok ()) u v ⦃ G' r positions digests => r = .Ok () ∧ G' = { G with stock := G'.stock } ∧
      G'.stock.val = m.map (spendOn ((coin :: rest).map (·.1))) ∧ List.Forall₂ (IsPlace G.s) positions.val (Memory.places rest) ∧
      digests.val.map (fun x => (bytes x.1.val, item x.2)) = (Memory.places rest).map fun x => (bytes x.took.d.val, x.kit) ⦄ := by
  have big := usize_big
  unfold Signer.open_loop
  refine index_loop _ (fun k (x : Signer × core.result.Result Unit Abort × alloc.vec.Vec list.Position × alloc.vec.Vec (Digest × view.Name)) =>
    x.2.1 = .Ok () ∧ x.1 = { G with stock := x.1.stock } ∧ x.1.stock.val = m.map (spendOn ((coin :: rest.take (2 * k)).map (·.1))) ∧
    List.Forall₂ (IsPlace G.s) x.2.2.1.val (Memory.places (rest.take (2 * k))) ∧ x.2.2.1.val.length = k ∧ x.2.2.2.val.length = k ∧
    x.2.2.2.val.map (fun x => (bytes x.1.val, item x.2)) = (Memory.places (rest.take (2 * k))).map fun x => (bytes x.took.d.val, x.kit)) _ _ _ _
    (by simp) ⟨rfl, rfl, e, by simp [eu, Memory.places], by simp [eu], by simp [ev], by simp [ev, Memory.places]⟩ ?_ ?_
  · rintro i it it' ⟨G', r, ps, ds⟩ hi e ⟨rfl, h1, h2, h3, h4, h5, h6⟩
    have hi : i.val < c.val := hi
    dsimp only at h1 h2 h3 h4 h5 h6
    obtain ⟨⟨_, a1⟩, _, a2⟩ := pk.at (j := 2 * i.val + 1) (by simp; omega)
    obtain ⟨⟨_, k1⟩, _, k2⟩ := pk.at (j := 2 * i.val + 2) (by simp; omega)
    simp only [List.getElem_cons_succ] at a1 a2 k1 k2
    have t : rest.take (2 * (i.val + 1)) = rest.take (2 * i.val) ++ [rest[2 * i.val], rest[2 * i.val + 1]] := by
      rw [Nat.mul_succ, List.take_add_one, List.take_add_one, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        List.append_assoc]; rfl
    obtain ⟨f1, f2, f3, -⟩ := f _ (List.getElem_mem (show 2 * i.val < _ by omega))
    obtain ⟨g1, g2, g3, -⟩ := f _ (List.getElem_mem (show 2 * i.val + 1 < _ by omega))
    have ka := kinds (2 * i.val) _ (List.getElem?_eq_getElem (by omega))
    have kk := kinds (2 * i.val + 1) _ (List.getElem?_eq_getElem (by omega))
    have new : rest[2 * i.val].1 ∉ (coin :: rest.take (2 * i.val)).map (·.1) := fun q => by
      rw [← List.take_append_drop (2 * i.val) rest, List.drop_eq_getElem_cons (by omega), ← List.cons_append, List.map_append] at once
      exact (List.nodup_append.1 once).2.2 _ q _ List.mem_cons_self rfl
    rw [Nat.mul_mod_right] at ka; rw [Nat.mul_add_mod] at kk
    have lk := free_lt (fit _ g1) (by omega) g3
    rw [ka] at f3; rw [kk, ← (fit _ g1).counts.2.1] at lk
    obtain ⟨w, ew⟩ := Option.isSome_iff_exists.1 f3
    simp only [Signer.open_loop.body, e, bind_tc_ok]
    refine spec_bind (mul_ok _ _ (by simp; omega)) fun i1 e1 => spec_bind (add_ok _ _ (by simp at e1 ⊢; omega)) fun ia e2 => ?_
    refine spec_bind (mul_ok _ _ (by simp; omega)) fun i2 e3 => spec_bind (add_ok _ _ (by simp at e3 ⊢; omega)) fun ik e4 => ?_
    have e2 : ia.val = 2 * i.val + 1 := by simp at e1 e2; omega
    have e4 : ik.val = 2 * i.val + 2 := by simp at e3 e4; omega
    refine spec_bind (Slice.index_usize_spec _ _ (by simp; omega)) fun na ena => spec_bind (Slice.index_usize_spec _ _ (by simp; omega)) fun nk enk => ?_
    refine spec_bind (Slice.index_usize_spec _ _ (by simp; omega)) fun fa efa => spec_bind (Slice.index_usize_spec _ _ (by simp; omega)) fun fk efk => ?_
    simp only [e2, e4] at ena enk efa efk
    refine spec_bind (hold_spec G' n h2 na nk fa fk ps ds ⟨ena ▸ a1, efa ▸ a2, f2, ka, new⟩ ⟨enk ▸ k1, efk ▸ k2, g2, kk, lk⟩
      (Option.join_eq_some_iff.1 ew) (by omega) (by omega)) fun ⟨r, G'', ps', ds'⟩ ⟨q1, q2, q3, q4, y, q5, q6⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have pl := places_append i.val (rest.take (2 * i.val)) [rest[2 * i.val], rest[2 * i.val + 1]] (by simp; omega)
    simp only [Memory.places, ew, Option.toList_some, List.map_singleton, List.append_nil] at pl
    rw [t, pl]
    refine ⟨q1, by rw [q2, h1], by rw [q3]; simp, q5 ▸ List.rel_append h3 (.cons (by rwa [show G'.s = G.s by rw [h1]] at q6) .nil), by simp [q5, h4], by simp [q4, h5], ?_⟩
    rw [q4, List.map_append, h6, List.map_append, List.map_singleton, List.map_singleton, enk, k1]
  · rintro it it' ⟨G', r, ps, ds⟩ e ⟨h0, h1, h2, h3, -, -, h6⟩
    simp only [Signer.open_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le len.le] at h2 h3 h6
    exact (spec_ok _).2 ⟨_, rfl, h0, h1, h2, h3, h6⟩

variable (W : Words64) {G : Signer} {m : Memory} (hs : FitLasting G.s) (h : IsMemory G m) (f : FitMemory G.s.record.profile m)
include W hs h f
theorem start_step (A : Option Approval) (b : Slice U8) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 40) {y}
    (e : (m.start G.s A (bytes b.val)).run = some y) : Signer.start G A b out ⦃ r G' out' => match y with
      | .error e => r = .Err e ∧ G' = G ∧ out' = out
      | .ok y => (∃ n, r = .Ok n ∧ n.val = y.1) ∧ Next G G' y.2.2 ∧ bytes out'.val = bytes out.val ++ y.2.1 ⦄ := by
  have big := usize_big
  have row := hs.record.row
  have e₀ := e
  have c16 : profile.LONGEST.val = 16 := by simp [profile.LONGEST]
  have c64 : signer.MOST_HELD.val = 64 := by simp [signer.MOST_HELD]
  have ll := h.lists.length_eq
  simp only [Memory.start, run_need, run_must, bytes_length] at e
  unfold Signer.start
  dsimp only
  split
  · rw [if_neg fun q => by scalar_tac] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  have l2 : 1 < b.val.length := by scalar_tac
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (Slice.index_usize_spec b 1#usize l2)
  have cast : (UScalar.cast .Usize c).val = c.val := by scalar_tac
  have c8 : c.val < 256 := c.hBounds
  rw [show ((bytes b.val).getD 1 0).val = c.val by rw [bytes_getD l2, hc]; rfl] at e
  simp only [ec, lift, bind_tc_ok]
  generalize UScalar.cast .Usize c = n at cast
  split
  · rw [if_neg fun q => by scalar_tac] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  split
  · rw [if_neg fun q => by scalar_tac] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  split
  · rw [if_neg fun q => by scalar_tac] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  have c0 : 2 ≤ b.val.length ∧ 1 ≤ c.val ∧ c.val ≤ 16 ∧ 12 + 20 * c.val ≤ b.val.length := by scalar_tac
  rw [if_pos c0] at e
  cases A with
  | none => cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  | some A =>
  simp only [Option.elim_some, array_ne, bind_tc_ok] at e ⊢
  split
  · rw [if_neg fun q => by simp_all] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  split
  · rw [if_neg fun q => by scalar_tac] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  rw [if_pos ⟨by simp_all, by scalar_tac⟩] at e
  step as ⟨i11, h11⟩
  step as ⟨i12, h12⟩
  refine spec_bind (Pₘ := fun r => Matches (fun _ l => Picks m.stock r.1.val r.2.1.val l) r.2.2 (upto m A (bytes b.val) (2 * c.val + 1))) ?_
    fun ⟨names, at', r⟩ hr => ?_
  · unfold Signer.start_loop
    refine index_loop _ (fun k (x : alloc.vec.Vec view.Name × alloc.vec.Vec Usize × core.result.Result Unit Abort) =>
      Matches (fun _ l => Picks m.stock x.1.val x.2.1.val l) x.2.2 (upto m A (bytes b.val) k)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' ⟨u, v, r⟩ hi e q
      simp only [Signer.start_loop.body, e, bind_tc_ok]
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      refine spec_bind (slice_range b i5 i7 (len := 10) (by omega) (by omega)) fun t ⟨ht, lt⟩ => ?_
      rw [upto]
      generalize eu : upto m A (bytes b.val) i.val = z at q
      rcases z with z | l <;> rcases r with _ | r <;> try exact q.elim
      · simp only [Signer.item, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, q⟩
      · exact spec_bind (item_spec W h A (bytes b.val) i t lt (by rw [ht, h5, h4]; rfl) q (by rw [(upto_ok eu).1]; omega))
          fun ⟨_, _, _⟩ q => (spec_ok _).2 ⟨_, rfl, q⟩
    · rintro it it' ⟨u, v, r⟩ e q
      simp only [Signer.start_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [h12, h11, cast] at q⟩
  have en := named_eq m A (bytes b.val) c.val
  generalize eu : upto m A (bytes b.val) (2 * c.val + 1) = z at hr en
  generalize m.named A (bytes b.val) c.val = t at e en
  obtain rfl : t = some z := en
  rcases z with z | all <;> rcases r with _ | r <;> try exact hr.elim
  · cases hr; cases e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  obtain ⟨l1, once, found, kinds⟩ := upto_ok eu
  obtain ⟨coin, rest, rfl⟩ : ∃ coin rest, all = coin :: rest := by
    cases all with
    | nil => cases l1
    | cons a l => exact ⟨a, l, rfl⟩
  obtain ⟨c1, c2, c3, -⟩ := found coin (by simp)
  have kc : coin.1.kind = 2 := kinds 0 coin rfl
  rw [kc] at c3
  obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 c3
  replace e := (run_drawn (some (coin :: rest)) _).symm.trans e
  simp only [Option.bind_some, run_must, run_drawn, run_pure, List.head?_cons, Option.elim_some, ev, Option.map_some, List.tail_cons,
    Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨key, ek, sent, es, rfl⟩ := e
  obtain ⟨-, -, o, st⟩ := start_ok f e₀
  have good := (st.fit f).lists _ (List.mem_append_right _ List.mem_cons_self)
  have pk : Picks m.stock names.deref.val at'.deref.val (coin :: rest) := by rw [deref_val, deref_val]; exact hr
  obtain ⟨⟨_, n0⟩, _, a0⟩ := pk.at (j := 0) (by simp)
  have ln : names.deref.val.length = 2 * c.val + 1 := by simpa [← l1] using congrArg List.length pk.1
  obtain ⟨nc, en, en'⟩ := spec_imp_exists (Slice.index_usize_spec names.deref 0#usize ‹_›)
  obtain ⟨fc, ef, ef'⟩ := spec_imp_exists (Slice.index_usize_spec at'.deref 0#usize ‹_›)
  replace n0 : item nc = coin.1 := en' ▸ n0
  replace a0 : m.stock[fc.val]? = some coin.2 := ef' ▸ a0
  have ic : nc.index.val = coin.1.index := congrArg Item.index n0
  have e0 : G.stock.val = m.stock.map (spendOn []) := h.stock.trans (List.map_id _).symm
  obtain ⟨_, q⟩ := at_map e0 a0
  obtain ⟨_, ev⟩ := List.getElem?_eq_some_iff.1 (ic ▸ Option.join_eq_some_iff.1 ev)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, Signer.open, en, ef, bind_assoc_eq, alloc.vec.Vec.index_mut_slice_index,
    alloc.vec.Vec.index_slice_index]
  refine spec_bind (alloc.vec.Vec.index_mut_usize_spec _ _ ‹_›) fun ⟨y, back⟩ ⟨ey, eb⟩ => ?_
  obtain rfl : y = coin.2 := ey.trans q
  subst eb
  simp only [uncurry_apply_pair, bind_assoc_eq]
  refine spec_bind (alloc.vec.Vec.index_mut_usize_spec _ _ ‹_›) fun ⟨x, back⟩ ⟨ex, eb⟩ => ?_
  rw [ev] at ex
  subst ex eb
  have e1 := set_spent f.stock.1 G.stock e0 fc a0 c2
  rw [kc, show ∀ i h, spent 2 i h = { h with coins := alter h.coins i fun _ => none } from fun _ _ => rfl, ← ic, ← set_alter] at e1
  simp only [core.option.Option.take, uncurry_apply_pair, bind_assoc_eq]
  step as ⟨k, hk⟩
  have hk : k.val = c.val := by simp only [hk, Slice.len_val, Slice.length, ln]; omega
  refine spec_bind (holds_spec _ f.stock.1 f.stock.2 _ _ k (by omega) pk (by simp at l1; omega) once (fun x hx => found x (by simp [hx]))
    (fun j x hx => (kinds (j + 1) x hx).trans (by simp only [kindAt, Nat.add_one_ne_zero, if_false]; omega)) e1 _ _ rfl rfl)
    fun ⟨G', r, ps, ds⟩ ⟨q1, q2, q3, q4, q5⟩ => ?_
  dsimp only at q1 q2 q3 q4 q5
  subst q1
  obtain ⟨_, qc⟩ := at_map q3 a0
  have gs : G'.s = G.s := by rw [q2]
  have gl : G'.lists = G.lists := by rw [q2]
  have ld : ds.val.length ≤ 16 := by
    have := congrArg List.length q5
    simp only [List.length_map] at this
    exact this ▸ good.1.places.2.1
  simp only [uncurry_apply_pair, bind_tc_ok, bind_assoc_eq, gs, gl, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (alloc.vec.Vec.index_usize_spec _ _ ‹_›) fun h1 eh1 => spec_bind (numbers_spec W row _) fun S hS => ?_
  refine spec_bind (list_spec W _ _ _ _ _ _ (by rw [deref_val]; omega)) fun d hd => ?_
  refine spec_bind (keyed_spec W row _ G.s.me (by rw [deref_val, hs.layer]) _ _ (by rw [keysOf_eq _ (deref_val _)]; exact ek)) fun κ hκ => ?_
  have il : IsList G.s ⟨nc, h1.order.turn, v, S, A.mu, d, none, κ, ps⟩ ⟨coin.1, coin.2.order.turn.val, bytes v.val, A.signers.val, bytes A.mu.val,
      listDigest (bytes G.s.record.«name».val) A.signers.val (bytes A.mu.val) coin.1 (bytes v.val)
        ((Memory.places rest).map fun x => (bytes x.took.d.val, x.kit)), none, Memory.places rest⟩ := ⟨⟨n0, by rw [eh1, qc, (spendOn_keeps _ _).2.1], rfl⟩,
    ⟨hS, rfl, by rw [hd, deref_val, deref_val, q5, n0], rfl⟩, ⟨key, ek, hκ⟩, q4⟩
  refine spec_bind (start_spec W hs il good.1 out ho es) fun out1 ho1 => spec_bind (alloc.vec.Vec.push_spec _ _ (by have := st.lists.2.2.2; omega)) fun L hL => ?_
  refine spec_bind (mul_ok _ _ (by simp; omega)) fun i13 h13 => spec_bind (add_ok _ _ (by simp at h13 ⊢; omega)) fun i14 h14 => (spec_ok _).2 ?_
  refine ⟨⟨_, rfl, by simp at h13 h14; omega⟩, ⟨rfl, by rw [q2]; exact h.salt, by rw [q2]; exact h.live, ?_, hL ▸ List.rel_append h.lists (.cons il .nil)⟩, ho1⟩
  rw [q3, ← spend_map, List.foldl_map]

end Refine.OutsideTables.Proof.Sign
