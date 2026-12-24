import Refine.SeedEngineFirm.Proof.Account.Masks
/-! # Levels and the ends of an account -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book overTwo IsPile ArePiles PileOn Each IsBook)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
open Sheet (add_bytes byte_cast four_bytes rings_val lend)
open Refine.Mldsa (Gives)
open _root_.SeedEngine (Meets)
variable {v : firm.account.shape.Shape} {s : Shape}

/-- One ring folds at level l, and one ring gives its term of Δ. -/
def foldIn (s : Shape) (l : ℕ) (kept : ℕ → Vec) (h : Bytes) {R : Type} [CommRing R] (C : Checks R) (i : ℕ) (p : Check.Parts R) :
    StateT ℕ Tried (Check.Parts R) := if l < s.blocks[i]!.length then do
    let z ← (C.draw (coinsAfter h) 1 (← get) : Option _)
    set z.2
    if Meets C.nodes (z.1.getD 0 0) then throw .Test else pure (p.next C (s.blocks[i]!)[l]! false (C.values (kept i)) (z.1.getD 0 0))
  else pure p
def deltaIn (x : ℕ → Vec) (shadow : Bool) (h : Bytes) (f : ℕ → Vec → Bytes) {R : Type} [CommRing R] (C : Checks R) (i : ℕ) (p : Check.Parts R) :
    StateT ℕ Tried Bytes := do
  let y ← (Prove.delta C p ((C.values (x i)).getD 0 0) shadow (coinsAfter h) (← get) : Option _)
  set y.2
  pure (f i (C.wrap [y.1]))
theorem lifted {α β : Type} (o : ℕ → Option α) (f : α → StateT ℕ Tried β) (k : ℕ) :
    ((do let z ← (o (← get) : Option _); f z : StateT ℕ Tried β).run k).run = (o k).bind fun z => ((f z).run k).run := by
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  cases o k <;> rfl
theorem folded_eq (l kept h c) : folded s l kept h c =
    Prod.fst <$> (List.range 6).foldlM (fun (x : Prove.Six Check.Parts × ℕ) i => (turn (foldIn s l kept h) x.1 i).run x.2) (c, 0) := by
  rw [← run_foldlM, ← inTurn_turns]; rfl
theorem deltas_eq (hs : IsShape v s) (x shadow h f c) : deltas s x shadow h f c =
    Prod.fst <$> s.rings.foldlM (fun (a : Bytes × ℕ) i => ((a.1 ++ ·) <$> pick (deltaIn x shadow h f) c i).run a.2) ([], 0) := by
  have e (i) : pick (fun C i p => if i ∈ s.rings then deltaIn x shadow h f C i p else pure []) c i =
      if i ∈ s.rings then pick (deltaIn x shadow h f) c i else pure [] := by unfold pick; split <;> rfl
  have := flatten_mapM (M := StateT ℕ Tried) (· ∈ s.rings) (pick (deltaIn x shadow h f) c) (List.range 6) []
  rw [← run_foldlM fun b i => (b ++ ·) <$> pick (deltaIn x shadow h f) c i, ← hs.nodup.2.2, List.filter_congr (q := fun i => decide (i ∈ s.rings)) fun i hi => by simp [hi], ← this, ← funext e, ← inTurn_picks]
  simp only [deltas, StateT.run', StateT.run_map, Functor.map_map, List.nil_append]; rfl

section Lane
variable {i : Usize} {R T : Type} [CommRing R] {C : Field R T} {get set see put} (L : Lane i C get set @see @put) (hi : i.val < 6) (h : IsShape v s)
variable {c p} (hc : ArePiles c p) (busy : Busy s p)
include L hi busy in
theorem Lane.idle : (see p).xw = [] ↔ s.blocks[i.val]! = [] := by have := busy _ hi; rwa [L.pick] at this
include L hi h hc busy
/-- The turn of one ring at a level, where has tells if it folds. -/
theorem Lane.fold {l : ℕ} {kept : ℕ → Vec} {g st k z} (d : store.Data) (has : Bool) (e : has = true ↔ l < s.blocks[i.val]!.length)
    (hd : has = true → C.Holds d (C.values (kept i.val)) ∧ (C.values (kept i.val)).length = 2 * (s.blocks[i.val]!)[l]! - 2)
    (hg : Gives st (coinsAfter g) k) (hz : ((Account.turn (foldIn s l kept g) p i.val).run k).run = some z) :
    (if has = true then check.prove.Piles.fold c i d st else ok (true, c, st)) ⦃ r c' st' => match z with
      | .ok x => r = true ∧ ArePiles c' x.1 ∧ Gives st' (coinsAfter g) x.2 ∧ Busy s x.1
      | .error e => r = false ∧ e = .Test ⦄ := by
  rw [L.turn, foldIn] at hz
  split
  swap
  · rw [if_neg (mt e.2 ‹_›)] at hz
    obtain rfl := Option.some.inj hz
    exact (spec_ok _).2 ⟨rfl, by rwa [(L.lens p).1], hg, by rwa [(L.lens p).1]⟩
  have lt := e.1 ‹_›
  have b := h.entry hi lt
  obtain ⟨n, hn⟩ := as_word (show (s.blocks[i.val]!)[l]! < 2 ^ 32 by omega)
  have ne : (see p).xw ≠ [] := mt (L.idle hi busy).1 (List.length_pos_iff.1 (by omega))
  rw [if_pos lt, StateT.run_map] at hz
  obtain ⟨u, hu, rfl⟩ := map_some hz
  rw [lifted] at hu
  obtain ⟨⟨w, j⟩, q, hu⟩ := Option.bind_eq_some_iff.1 hu
  refine spec_mono ((((L.pile c _ (L.read hc)).1 ne).2 n (by omega) (by omega)).2 d _ st _ k w j (hd ‹_›).1 (hn ▸ (hd ‹_›).2) hg q) ?_
  rintro ⟨r, c', st'⟩ ⟨h1, h2⟩
  split_ifs at h2 hu <;> obtain rfl := Option.some.inj hu
  · exact ⟨h2.1, rfl⟩
  · obtain ⟨rfl, u, rfl, hu⟩ := h2
    refine ⟨rfl, L.write hc (hn ▸ hu), h1, fun a ha => ?_⟩
    by_cases c : a = i.val
    · rw [c, L.pick, (L.lens p).2]
      exact iff_of_false (next_busy (by omega) ne _ _) (List.length_pos_iff.1 (by omega))
    · rw [L.other _ _ _ a ha c]; exact busy a ha
omit h in
theorem Lane.delta {x : ℕ → Vec} {shadow g f st k a z} (d : store.Data) (hd : Prove.Given C d (C.values (x i.val)))
    (ne : s.blocks[i.val]! ≠ [] → C.values (x i.val) ≠ []) (hg : Gives st (coinsAfter g) k)
    (hz : (((a ++ ·) <$> Account.pick (deltaIn x shadow g f) p i.val).run k).run = some z) : ∃ y j, z = .ok (a ++ f i.val (C.wrap [y]), j) ∧
      check.prove.Piles.delta c i d shadow st ⦃ r st' => C.Holds r [y] ∧ Gives st' (coinsAfter g) j ⦄ := by
  rw [L.pick, deltaIn, StateT.run_map] at hz
  obtain ⟨u, hu, rfl⟩ := map_some hz
  rw [lifted] at hu
  obtain ⟨⟨y, j⟩, q, hu⟩ := Option.bind_eq_some_iff.1 hu
  exact ⟨y, j, Option.some.inj hu ▸ rfl, (L.pile c _ (L.read hc)).2 d _ shadow st _ k y j hd (fun c => ne (mt (L.idle hi busy).2 c)) hg q⟩
end Lane

/-- The result and the claims after a fold. -/
def Folded (s : Shape) (z : Except Abort (Prove.Six Check.Parts)) (r : core.result.Result Unit Abort) (c : check.prove.Piles) : Prop := match z with
  | .ok p => r = .Ok () ∧ ArePiles c p ∧ Busy s p
  | .error e => r = .Err e
/-- The vectors d hold the kept values of level l. -/
def Kept (s : Shape) (l : ℕ) (d : List store.Data) (kept : ℕ → Vec) : Prop := d.length = 6 ∧ ∀ (i : Usize) {R T : Type} [CommRing R] (C : Field R T)
  get set see put, Lane i C get set @see @put → i.val < 6 → l < s.blocks[i.val]!.length →
    C.Holds d[i.val]! (C.values (kept i.val)) ∧ (C.values (kept i.val)).length = 2 * (s.blocks[i.val]!)[l]! - 2
variable (W : Words64) (H : Prove.Piled) (h : IsShape v s) {c p} (hc : ArePiles c p) (busy : Busy s p)
include W H h hc busy
theorem fold_spec (l : Usize) (d : Slice store.Data) {kept g st z} (hd : Kept s l.val d.val kept) (hg : Gives st (coinsAfter g) 0)
    (hz : (folded s l.val kept g p).run = some z) : firm.account.prover.fold v l c d st ⦃ r c' _ => Folded s z r c' ⦄ := by
  rw [folded_eq, ← count_val] at hz
  obtain ⟨y, hy, rfl⟩ := map_some hz
  unfold firm.account.prover.fold firm.account.prover.fold_loop
  refine tried_range _ _ (fun _ (x : check.prove.Piles × mldsa.keccak.Stream) t => ArePiles x.1 t.1 ∧ Gives x.2 (coinsAfter g) t.2 ∧ Busy s t.1)
    (fun y (x : _ × _ × _) => Folded s (y.map Prod.fst) x.1 x.2.1) _ (c, st) _ ⟨hc, hg, busy⟩ hy ?_ ?_
  · rintro i it it' ⟨c, st⟩ t z hi e ⟨h1, h2, h3⟩ hz
    rw [count_val] at hi
    obtain ⟨R, T, _, C, get, set, see, put, L⟩ := lanes W H i hi
    simp only [firm.account.prover.fold_loop.body, e, bind_tc_ok, firm.account.prover.fold_one]
    refine spec_bind (h.has i l hi) fun b hb => spec_bind (Residue.slice_at_spec d i (hd.1 ▸ hi)) fun x hx => ?_
    refine spec_bind (L.fold hi h h1 h3 x b hb (fun c => hx ▸ hd.2 i C _ _ _ _ L hi (hb.1 c)) h2 hz) ?_
    rintro ⟨r, c', st'⟩ hr
    rcases z with e | z
    · obtain ⟨rfl, rfl⟩ := hr
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    · obtain ⟨rfl, hr⟩ := hr
      exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · rintro it it' ⟨c, st⟩ t e ⟨h1, -, h3⟩
    simp only [firm.account.prover.fold_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h3⟩
theorem fold_masks_spec (l : Usize) (d : Slice store.Data) {μ g st z} (hd : Fresh s d.val μ) (hg : Gives st (coinsAfter g) 0)
    (hz : (folded s l.val (s.kept μ l.val) g p).run = some z) : firm.account.holder.fold_masks v c d l st ⦃ r c' _ => Folded s z r c' ⦄ := by
  rw [folded_eq, ← count_val] at hz
  obtain ⟨y, hy, rfl⟩ := map_some hz
  unfold firm.account.holder.fold_masks firm.account.holder.fold_masks_loop
  refine tried_range _ _ (fun _ (x : check.prove.Piles × mldsa.keccak.Stream) t => ArePiles x.1 t.1 ∧ Gives x.2 (coinsAfter g) t.2 ∧ Busy s t.1)
    (fun y (x : _ × _ × _) => Folded s (y.map Prod.fst) x.1 x.2.1) _ (c, st) _ ⟨hc, hg, busy⟩ hy ?_ ?_
  · rintro i it it' ⟨c, st⟩ t z hi e ⟨h1, h2, h3⟩ hz
    rw [count_val] at hi
    obtain ⟨R, T, _, C, get, set, see, put, L⟩ := lanes W H i hi
    simp only [firm.account.holder.fold_masks_loop.body, e, bind_tc_ok, firm.account.holder.fold_mask, uncurry_apply_pair]
    refine spec_bind (Pₘ := fun x => match z with
      | .ok y => x.1 = true ∧ ArePiles x.2.1 y.1 ∧ Gives x.2.2 (coinsAfter g) y.2 ∧ Busy s y.1
      | .error e => x.1 = false ∧ e = .Test) (spec_bind (h.has i l hi) fun b hb => ?_) ?_
    · split
      · refine spec_bind (L.kept hi W h d hd l (hb.1 ‹_›)) fun x hx => ?_
        have := L.fold hi h h1 h3 x true (iff_of_true rfl (hb.1 ‹_›)) (fun _ => hx) h2 hz
        exact spec_mono (if_pos rfl ▸ this :) fun ⟨_, _, _⟩ c => by cases z <;> exact c
      · have := L.fold hi h h1 h3 .None false (iff_of_false nofun (mt hb.2 ‹_›)) nofun h2 hz
        exact spec_mono (if_neg Bool.false_ne_true ▸ this :) fun ⟨_, _, _⟩ c => by cases z <;> exact c
    rintro ⟨r, c', st'⟩ hr
    rcases z with e | z
    · obtain ⟨rfl, rfl⟩ := hr
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    · obtain ⟨rfl, hr⟩ := hr
      exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · rintro it it' ⟨c, st⟩ t e ⟨h1, -, h3⟩
    simp only [firm.account.holder.fold_masks_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h3⟩
theorem fold_levels_spec (d : Slice store.Data) (a : Slice (Array U8 64#usize)) {μ z} {g : ℕ → Bytes} (hd : Fresh s d.val μ)
    (ha : a.val.length = s.levels + 3 ∧ ∀ i < a.val.length, bytes a.val[i]!.val = g i)
    (hz : ((List.range s.levels).foldlM (fun c l => folded s l (s.kept μ l) (g (2 + l)) c) p).run = some z) :
    firm.account.holder.fold_levels v c d a ⦃ r c' => Folded s z r c' ⦄ := by
  have := umax W
  have := h.deep
  rw [← h.levels] at hz
  unfold firm.account.holder.fold_levels firm.account.holder.fold_levels_loop
  refine tried_range _ _ (fun _ x t => ArePiles x t ∧ Busy s t) (fun y (x : _ × _) => Folded s y x.1 x.2) _ _ _ ⟨hc, busy⟩ hz ?_ ?_
  · rintro l it it' c t z hl e ⟨h1, h3⟩ hz
    rw [h.levels] at hl
    simp only [firm.account.holder.fold_levels_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    refine spec_bind (Residue.slice_at_spec a k (by omega)) fun x hx => spec_bind (coins_spec x) fun st hs => ?_
    rw [hx, ha.2 _ (by omega), hk] at hs
    refine spec_bind (fold_masks_spec W H h h1 h3 l d hd hs hz) ?_
    rintro ⟨r, c', st'⟩ hr
    rcases z with e | z
    · obtain rfl : r = _ := hr
      simp only [branch_err, passed_on, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    · obtain ⟨rfl, hr⟩ := hr
      simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · rintro it it' c t e ⟨h1, h3⟩
    simp only [firm.account.holder.fold_levels_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h3⟩

end Refine.SeedEngineFirm.Proof.Account
