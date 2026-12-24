import Refine.OutsideTables.Proof.Coordinator.Ledger
/-! # The calls keep the board in shape -/
noncomputable section
namespace Refine.OutsideTables.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen residues ceilDiv chunk)

variable {p : Profile} {g : Record} {b : Board} {f : Live}
theorem owed_entry {kind x i told} (hx : x.rid.length = 64) (k : kind ∈ [6, 7, 8]) (l : told.length = toldBytes p kind) : Owed p (entry kind x i told) := by
  refine ⟨kind, k, ?_, ?_⟩
  · have : kind < 256 := by simp at k; omega
    simp [entry, le, List.range_succ, Nat.mod_eq_of_lt this]
  · simp [entry, Item.short, l, hx]; omega
/-- Names of batches have 64 bytes. -/
def Named (b : Board) : Prop := ∀ s ∈ b.batches, s.rid.length = 64
theorem poolOf_some {S i} (h : b.poolOf S = some i) : ∃ x ∈ b.pools[i]?, x.S = S := by
  obtain ⟨hi, a, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨_, List.getElem?_eq_getElem hi, by simpa using a⟩
theorem poolOf_none {S} : b.poolOf S = none ↔ S ∉ sets b := by simp [Board.poolOf, sets]

theorem Frame.counts {U} (h : Frame p b U) (c : Tally) (hc : c.spent.length = 3) : Frame p { b with counts := c } U :=
  ⟨⟨h.plain.1, h.plain.2.1, hc, h.plain.2.2.2⟩, h.pools, h.ledger, h.message⟩
theorem Frame.run {U} (h : Frame p b U) (r) : Frame p { b with run := r } U := ⟨h.plain, h.pools, h.ledger, h.message⟩
theorem Frame.pool {U V i} (h : Frame p b U) (F : Pool → Pool) (s : ∀ x, (F x).S = x.S) (k : ∀ x ∈ b.pools[i]?, Shaped p (F x)) (e : U.Perm V) :
    Frame p (b.inPool i F) V := by
  refine ⟨h.plain, ⟨by rw [sets_inPool _ _ _ s]; exact h.pools.1, fun y hy => ?_⟩, by rw [sets_inPool _ _ _ s]; exact h.ledger.perm e,
    fun x hx => by simpa [Board.inPool] using h.message x hx⟩
  rcases mem_modify hy with c | ⟨x, hx, rfl⟩
  exacts [h.pools.2 y c, k x hx]
/-- A sweep after items have left. -/
theorem Frame.sweep {U V i} (h : Frame p b (U ++ V)) (n : Named b) (G : Stored → ℕ) (hg : ∀ s ∈ b.batches, G s = U.countP (·.2.rid = s.rid)) :
    Frame p (Board.sweep { b with batches := b.batches.map fun s => { s with left := G s } } i) U := by
  have e : sets (Board.sweep { b with batches := b.batches.map fun s => { s with left := G s } } i) = sets b := sets_inPool _ _ _ fun _ => rfl
  refine ⟨h.plain, ⟨e ▸ h.pools.1, fun y hy => ?_⟩, e ▸ h.ledger.spend G hg, fun x hx => by simpa [Board.sweep, Board.inPool] using h.message x hx⟩
  rcases mem_modify hy with c | ⟨x, hx, rfl⟩
  · exact h.pools.2 y c
  obtain ⟨a, o, r⟩ := h.pools.2 x (List.mem_of_getElem? hx)
  refine ⟨a, fun e he => ?_, r⟩
  rcases List.mem_append.1 he with he | he
  · exact o e he
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hs).1
  exact owed_entry (n t ht) (by simp) rfl
theorem freeIn_same {l : List Pool} {i} (F : Pool → Pool) (e : ∀ x, Pool.items (F x) = Pool.items x) : freeIn (l.modify i F) = freeIn l := by
  unfold freeIn
  have (l : List Pool) : l.zipIdx.flatMap (fun x => (Pool.items x.1).map (x.2, ·)) =
      (l.map Pool.items).zipIdx.flatMap fun x => x.1.map (x.2, ·) := by rw [List.zipIdx_map, List.flatMap_map]; rfl
  rw [this, this]
  congr 2
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_map, List.getElem?_modify]
  cases l[j]? <;> simp only [Option.map_none, Option.map_some, Functor.map]
  split <;> simp [e]
theorem fit_idle {b : Board} (h : Frame p b (freeIn b.pools)) (r : b.run = none) : FitBoard p b :=
  fit_iff.2 ⟨by rw [unspent_eq, r]; simpa using h, by simp [r]⟩
theorem _root_.Refine.OutsideTables.Desk.FitBoard.idle (h : FitBoard p b) (r : b.run = none) : Frame p b (freeIn b.pools) := by
  have := (fit_iff.1 h).1; rw [unspent_eq, r] at this; simpa using this

theorem discard_fit (h : FitBoard p b) : FitBoard p b.discard := by
  obtain ⟨h, -⟩ := fit_iff.1 h
  have e : sets b.discard = sets b := by simp [sets, Board.discard]
  refine fit_idle ⟨h.plain, ⟨e ▸ h.pools.1, fun y hy => ?_⟩, ?_, by simp [Board.discard]⟩ rfl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨(h.pools.2 x hx).1, by simp, by simp, by simp, by simp⟩
  · have : freeIn b.discard.pools = [] := by
      simp only [freeIn, Board.discard, List.flatMap_eq_nil_iff, List.map_eq_nil_iff]
      intro x hx
      obtain ⟨y, -, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hx)
      rw [← e]; rfl
    rw [this]
    exact ⟨⟨by simp [Board.discard], by simp [Board.discard]⟩, by simp, by simp⟩
theorem enrolled_fit (h : FitBoard p b) {S key} (a : Admitted p S) (n : b.poolOf S = none) :
    FitBoard p { b with pools := b.pools ++ [⟨S, key, [], [], [], []⟩] } := by
  obtain ⟨h, r⟩ := fit_iff.1 h
  have e : sets { b with pools := b.pools ++ [⟨S, key, [], [], [], []⟩] } = sets b ++ [S] := by simp [sets]
  refine fit_iff.2 ⟨⟨h.plain, ⟨?_, fun y hy => ?_⟩, ?_, fun x hx => by have := h.message x hx; simp; omega⟩, r⟩
  · rw [e, List.nodup_append]
    exact ⟨h.pools.1, by simp, fun x hx y hy c => poolOf_none.1 n (by simp at hy; rw [← hy, ← c]; exact hx)⟩
  · rcases List.mem_append.1 hy with c | c
    · exact h.pools.2 y c
    · obtain rfl := List.mem_singleton.1 c
      exact ⟨a, by simp, by simp, by simp, by simp⟩
  · rw [e, unspent_eq, freeIn_append]
    simpa [freeIn, Pool.items, unspent_eq] using h.ledger.more S
theorem add_fit (W : Words64) (hp : Row g.profile) (h : FitBoard g.profile b) {rid o m y} (f : Fits g.profile o)
    (l : ∀ H, handSums g.profile o m = .ok H → H.attempts.length = count o 0 ∧ H.kits.length = count o 1 ∧ H.coins.length = count o 2)
    (e : b.add g rid o m = .ok y) : FitBoard g.profile y.2 := by
  obtain ⟨h, r⟩ := fit_iff.1 h
  unfold Board.add at e
  rcases c : b.poolOf o.signers.val with _ | i <;> simp only [c, orElse, Bind.bind, Except.bind, reduceCtorEq] at e
  rcases d : handSums g.profile o m with _ | H <;> simp only [d, reduceCtorEq, need] at e
  split_ifs at e with new
  simp only [pure, Except.pure, Except.ok.injEq] at e
  subst e
  obtain ⟨x, hx, hS⟩ := poolOf_some c
  obtain ⟨rest, -, sp⟩ := free_split hx
  have A := h.ledger.add (H := H) (fun s hs e => new s hs (e ▸ rfl)) f (sets_get.2 ⟨x, hx, hS⟩) (l H d)
  have s0 := sp id
  rw [List.modify_id] at s0
  set F : Pool → Pool := fun x => { x with attempts := x.attempts ++ itemsOf rid 0 (count o 0), kits := x.kits ++ itemsOf rid 1 (count o 1)
                                           coins := x.coins ++ itemsOf rid 2 (count o 2) } with hF
  have fr := h.pool (i := i) F (fun _ => rfl) (fun x hx => ?_) (.refl _)
  · refine fit_iff.2 ⟨⟨⟨h.plain.1, Nat.mod_lt _ (by have := sizes hp; omega), h.plain.2.2⟩, fr.pools, ?_, fr.message⟩, r⟩
    show Ledger _ (sets (b.inPool i F)) _ _
    rw [sets_inPool b i F fun _ => rfl]
    refine A.perm ?_
    rw [unspent_eq, unspent_eq]
    refine .trans (.append_right _ (.append_right _ s0)) (.trans ?_ (.append_right _ (sp F).symm))
    simp only [hF, Pool.items, List.map_append, id]
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append, Board.inPool]
    omega
  · obtain ⟨a, o, u, v, w⟩ := h.pools.2 x (List.mem_of_getElem? hx)
    refine ⟨a, o, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> rcases List.mem_append.1 hy with c | c
    exacts [u y c, (mem_itemsOf.1 c).2.1, v y c, (mem_itemsOf.1 c).2.1, w y c, (mem_itemsOf.1 c).2.1]
theorem retire_fit (h : FitBoard p b) (n : Named b) (S) : FitBoard p (b.retire S).2 := by
  unfold Board.retire
  split
  case h_2 => exact h
  rename_i i c r
  have h := h.idle r
  obtain ⟨x, hx, hS⟩ := poolOf_some c
  obtain ⟨rest, ne, sp⟩ := free_split hx
  have s0 := sp id
  rw [List.modify_id] at s0
  set F : Pool → Pool := fun x => { x with attempts := [], kits := [], coins := [] } with hF
  have s1 : (freeIn (b.pools.modify i F)).Perm rest := by simpa [hF, Pool.items] using sp F
  have fr := h.pool (i := i) F (fun _ => rfl) (fun x hx => let ⟨a, o, _⟩ := h.pools.2 x (List.mem_of_getElem? hx); ⟨a, o, by simp [hF], by simp [hF], by simp [hF]⟩) s0
  have L := h.ledger.perm s0
  have sw := fr.sweep (i := i) n (fun s => if s.order.signers.val = S then 0 else s.left) fun s hs => ?_
  · have e : (b.batches.map fun s : Stored => if s.order.signers.val = S then { s with left := 0 } else s) =
        b.batches.map fun s => { s with left := if s.order.signers.val = S then 0 else s.left } := List.map_congr_left fun s _ => by split <;> rfl
    dsimp only
    rw [e]
    refine fit_idle (Frame.pool sw _ (fun _ => rfl) (fun x hx => let ⟨a, _, o⟩ := sw.pools.2 x (List.mem_of_getElem? hx); ⟨a, by simp, o⟩) ?_) r
    simp only [Board.inPool, Board.sweep]
    rw [freeIn_same, freeIn_same]
    exacts [s1.symm, fun _ => rfl, fun _ => rfl]
  · have own : ∀ y ∈ rest ++ (Pool.items x).map (i, ·), y.2.rid = s.rid → (y.1 = i ↔ s.order.signers.val = S) := fun y hy e => by
      obtain ⟨t, a, u, -, v⟩ := L.items.2 y hy
      obtain rfl := same_batch L.batches.1 a hs (u.trans e)
      have w : (sets b)[i]? = some S := sets_get.2 ⟨x, hx, hS⟩
      refine ⟨fun c => by rw [c, w] at v; exact (Option.some.inj v).symm, fun c => ?_⟩
      rw [c] at v
      obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 v
      obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 w
      exact (List.Nodup.getElem_inj_iff h.pools.1).1 (e1.trans e2.symm)
    split
    · exact (List.countP_eq_zero.2 fun y hy c => ne y hy ((own y (List.mem_append_left _ hy) (by simpa using c)).2 ‹_›)).symm
    · rw [L.left_ge hs, List.countP_eq_zero (l := List.map _ _) |>.2, add_zero]
      intro y hy c
      have := (own y (List.mem_append_right _ hy) (by simpa using c)).1
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      exact ‹¬ _› (this rfl)

/-- A list that was taken out of the board, which still counts its items. -/
structure Out (p : Profile) (b : Board) (f : Live) : Prop where
  frame : Frame p b (freeIn b.pools ++ (Live.items f).map (f.pool, ·))
  idle : b.run = none
  message : ∃ μ, b.message = some (f.pool, μ)
  kinds : f.coin.kind = 2 ∧ ∀ x ∈ f.positions, x.1.kind = 0 ∧ x.2.kind = 1
  size : 1 ≤ f.positions.length ∧ f.positions.length ≤ 16
  owed : f.owed.length ≤ 255 ∧ ∀ e ∈ f.owed, Owed p e
theorem _root_.Refine.OutsideTables.Desk.FitBoard.out (h : FitBoard p b) (r : b.run = some f) : Out p { b with run := none } f := by
  obtain ⟨h, k⟩ := fit_iff.1 h
  obtain ⟨a, c, d⟩ := k f r
  rw [unspent_eq, r] at h
  exact ⟨h.run none, rfl, c, d, a.order.2.2.2.2.2, a.owed⟩
theorem Out.back (h : Out p b f) (k : FitLive p f) : FitBoard p { b with run := some f } :=
  fit_iff.2 ⟨h.frame.run _, fun _ e => by cases e; exact ⟨k, h.message, h.kinds⟩⟩
theorem Out.counts (h : Out p b f) (c : Tally) (hc : c.spent.length = 3) : Out p { b with counts := c } f :=
  ⟨h.frame.counts c hc, h.idle, h.message, h.kinds, h.size, h.owed⟩
/-- The lists have the same items and debts. -/
def Alike (f f' : Live) : Prop := f'.pool = f.pool ∧ f'.coin = f.coin ∧ f'.positions = f.positions ∧ f'.owed = f.owed ∧ f'.first = f.first
theorem Out.alike (h : Out p b f) {f'} (e : Alike f f') : Out p b f' := by
  obtain ⟨a, c, d, o, -⟩ := e
  exact ⟨by simpa only [Live.items, a, c, d] using h.frame, h.idle, a ▸ h.message, by rw [c, d]; exact h.kinds, d ▸ h.size, o ▸ h.owed⟩
theorem Out.pool (h : Out p b f) : ∃ x, b.pools[f.pool]? = some x :=
  let ⟨_, e⟩ := h.message; ⟨_, List.getElem?_eq_getElem (h.frame.message _ e)⟩
theorem Out.batch (h : Out p b f) {x} (hx : x ∈ Live.items f) : ∃ s ∈ b.batches, s.rid = x.rid ∧ x.index < count s.order x.kind :=
  let ⟨s, a, u, v, _⟩ := h.frame.ledger.items.2 (f.pool, x) (List.mem_append_right _ (List.mem_map_of_mem hx)); ⟨s, a, u, v⟩
/-- The items that the end of a list spends. -/
def spentOf (f : Live) (a k : ℕ) : List Item := f.coin :: (f.positions.take a).map (·.1) ++ (f.positions.take k).map (·.2)
theorem items_perm (f : Live) (a k : ℕ) :
    (Live.items f).Perm ((f.positions.drop a).map (·.1) ++ (f.positions.drop k).map (·.2) ++ spentOf f a k) := by
  have e : (f.positions.flatMap fun x => [x.1, x.2]).Perm (f.positions.map (·.1) ++ f.positions.map (·.2)) := by
    induction f.positions with
    | nil => simp
    | cons x l ih => simpa using List.Perm.trans (.cons _ ih) List.perm_middle.symm
  rw [List.perm_iff_count] at e ⊢
  intro y
  have u := congrArg (fun l => (l.map (·.1)).count y) (List.take_append_drop a f.positions)
  have v := congrArg (fun l => (l.map (·.2)).count y) (List.take_append_drop k f.positions)
  have := e y
  simp only [Live.items, spentOf, List.map_append, List.count_append, List.count_cons, List.cons_append] at *
  omega
theorem showBytes_length (b κ) : (showBytes p b κ).length = 1 + 32 * keepers p := by
  simp [showBytes, List.length_flatMap, kBytes, mul_comm]
/-- The board before the counts on batches move. -/
def freed (g : Record) (b : Board) (f : Live) (a k : ℕ) (last : Bytes) : Board := b.inPool f.pool fun x => { x with
  attempts := (f.positions.drop a).map (·.1) ++ x.attempts, kits := (f.positions.drop k).map (·.2) ++ x.kits
  owed := x.owed ++ (if f.seeds = [] then f.owed else []) ++ [last] }
theorem freed_frame (h : Out g.profile b f) (a k) {last} (o : Owed g.profile last) :
    Frame g.profile (freed g b f a k last) (freeIn (freed g b f a k last).pools ++ (spentOf f a k).map (f.pool, ·)) := by
  obtain ⟨x, hx⟩ := h.pool
  obtain ⟨rest, -, sp⟩ := free_split hx
  have s0 := sp id
  rw [List.modify_id] at s0
  refine h.frame.pool _ (fun _ => rfl) (fun x hx => ?_) ?_
  · obtain ⟨u, v, w, y, z⟩ := h.frame.pools.2 x (List.mem_of_getElem? hx)
    refine ⟨u, fun e he => ?_, fun e he => ?_, fun e he => ?_, z⟩
    · simp only [List.mem_append, List.mem_singleton] at he
      rcases he with (c | c) | rfl
      · exact v e c
      · split at c
        exacts [h.owed.2 e c, nomatch c]
      · exact o
    · rcases List.mem_append.1 he with c | c
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 c; exact (h.kinds.2 t (List.mem_of_mem_drop ht)).1
      · exact w e c
    · rcases List.mem_append.1 he with c | c
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 c; exact (h.kinds.2 t (List.mem_of_mem_drop ht)).2
      · exact y e c
  · refine .trans (.append s0 ((items_perm f a k).map _)) (.trans ?_ (.append_right _ (sp _).symm))
    simp only [Pool.items, List.map_append, id]
    rw [List.perm_iff_count]
    intro y
    simp only [List.count_append]
    omega
theorem Out.coin_rid (h : Out p b f) (n : Named b) : f.coin.rid.length = 64 :=
  let ⟨s, a, u, _⟩ := h.batch (x := f.coin) (List.mem_cons_self ..); u ▸ n s a
theorem ends_fit (h : Out g.profile b f) (n : Named b) (pass) : FitBoard g.profile (b.ends g f pass) := by
  have o : Owed g.profile (pass.elim (entry 7 f.coin 0 []) fun κ => entry 6 f.coin (f.answered - 1) (showBytes g.profile 1 κ)) := by
    cases pass
    exacts [owed_entry (h.coin_rid n) (by simp) rfl, owed_entry (h.coin_rid n) (by simp) (showBytes_length ..)]
  have fr := freed_frame h (pass.elim f.positions.length fun _ => f.answered) (pass.elim f.positions.length fun _ => f.picks.length) o
  have := (fr.counts { b.counts with spent := b.counts.spent.mapIdx fun kind c => c + (spentOf f (pass.elim f.positions.length fun _ => f.answered)
    (pass.elim f.positions.length fun _ => f.picks.length)).countP (·.kind = kind) } (by simpa using h.frame.plain.2.2.1)).sweep (i := f.pool) n
    (fun s => s.left - (spentOf f (pass.elim f.positions.length fun _ => f.answered)
      (pass.elim f.positions.length fun _ => f.picks.length)).countP (·.rid = s.rid)) fun s hs => by
      rw [fr.ledger.left_ge hs, List.countP_map]; exact Nat.add_sub_cancel ..
  refine fit_idle ?_ h.idle
  rw [show freeIn (b.ends g f pass).pools = freeIn (freed g b f _ _ _).pools from freeIn_same _ fun _ => rfl]
  exact this
theorem mem_newest {n l e} (h : e ∈ newest n l) : e ∈ l := List.mem_of_mem_drop h
theorem mem_older {n l e} (h : e ∈ older n l) : e ∈ l := List.mem_of_mem_take h
theorem newest_le (n l) : (newest n l).length ≤ n := by simp [newest]; omega
def pulled (c : ℕ) (x : Pool) : Pool := { x with attempts := x.attempts.drop c, kits := x.kits.drop c, coins := x.coins.tail, owed := older 255 x.owed }
attribute [local irreducible] newest older in
theorem resume_fit (hp : Row g.profile) (h : FitBoard g.profile b) : FitBoard g.profile (b.resume g).2 := by
  unfold Board.resume
  split
  case h_2 => exact h
  rename_i i μ m r
  rcases hx : b.pools[i]? with _ | x <;> simp only [Option.elim]
  · exact h
  split
  · exact h
  rename_i coin hc
  obtain ⟨hc, least⟩ := Option.filter_eq_some_iff.1 hc
  have fr := h.idle r
  obtain ⟨rest, -, sp⟩ := free_split hx
  have s0 := sp id
  rw [List.modify_id] at s0
  obtain ⟨a, o, u, v, w⟩ := fr.pools.2 x (List.mem_of_getElem? hx)
  obtain ⟨tl, ec⟩ : ∃ tl, x.coins = coin :: tl := by cases e : x.coins <;> simp_all
  set ps := (x.attempts.zip x.kits).take b.schedule.length.val with hps
  have e1 : ps.map (·.1) = x.attempts.take ps.length := by
    refine List.ext_getElem (by simp [hps]) fun n h1 h2 => by simp [hps]
  have e2 : ps.map (·.2) = x.kits.take ps.length := by
    refine List.ext_getElem (by simp [hps]) fun n h1 h2 => by simp [hps]
  have s := fr.plain.1
  have le : ps.length ≤ 16 := by have := s.2.2.1; simp [hps]; omega
  have ge : 1 ≤ ps.length := by have := s.1; simp at least; omega
  refine Out.back (b := { b.inPool i (pulled ps.length) with counts := { b.counts with lists := b.counts.lists + 1 } })
    (f := { pool := i, coin, positions := ps, first := _, owed := newest 255 x.owed, last := [(0, 0)] }) ⟨Frame.counts (fr.pool (i := i) (pulled ps.length) (fun _ => rfl) (fun y hy => ?_) ?_)
      { b.counts with lists := b.counts.lists + 1 } fr.plain.2.2.1, r, ⟨μ, m⟩,
    ⟨w coin (by simp [ec]), fun y hy => ⟨u _ (List.mem_of_mem_take (e1 ▸ List.mem_map_of_mem hy)), v _ (List.mem_of_mem_take (e2 ▸ List.mem_map_of_mem hy))⟩⟩,
    ⟨ge, le⟩, newest_le 255 x.owed, fun e he => o e (mem_newest (n := 255) (l := x.owed) he)⟩
    ⟨by simp; omega, by simp, ⟨newest_le 255 x.owed, fun e he => o e (mem_newest (n := 255) (l := x.owed) he)⟩, by simp⟩
  · rw [hx] at hy; cases hy
    refine ⟨a, fun e he => o e (mem_older (n := 255) (by simpa only [pulled] using he)), fun y c => u y (List.mem_of_mem_drop c), fun y c => v y (List.mem_of_mem_drop c),
      fun y c => w y (List.mem_of_mem_tail c)⟩
  · refine .trans s0 (.trans ?_ (.append (sp _).symm ((items_perm _ 0 0).map _).symm))
    have u := congrArg (fun l => l.map fun y => (i, y)) (List.take_append_drop ps.length x.attempts)
    have v := congrArg (fun l => l.map fun y => (i, y)) (List.take_append_drop ps.length x.kits)
    simp only [Pool.items, List.map_append, id, spentOf, List.drop_zero, List.take_zero, List.map_nil, List.append_nil, e1, e2, ec, List.tail_cons,
      List.map_cons, pulled] at u v ⊢
    rw [← u, ← v, List.perm_iff_count]
    intro y
    simp only [List.count_append, List.count_cons, List.count_nil, u, v]
    have := congrArg (List.count y) u
    have := congrArg (List.count y) v
    simp only [List.count_append] at *
    omega

end Refine.OutsideTables.Desk.Proof
