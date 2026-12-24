import Refine.Frazil.Proof.Ends
import Refine.Frazil.Proof.Ready
import Refine.Frazil.Witness.Honest
import Refine.Frazil.Witness.Step
/-! # An honest list on items of zeros -/
noncomputable section
namespace Refine.Frazil.Witness
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.Frazil.Proof Refine.Frazil.Honest Desk Stepping Classical

theorem filled_at {ty : UScalarTy} (n : ℕ) (z : UScalar ty) (hz : z.val = 0) (h : n < 2 ^ 20) (i : ℕ) : (nats (filled n z h).val)[i]! = 0 := by
  rw [filled_val, nats, List.map_replicate, hz, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

theorem all_zero {l : List ℕ} (h : ∀ x ∈ l, x = 0) (i : ℕ) : l[i]! = 0 := by
  rw [List.getElem!_eq_getElem?_getD]
  rcases e : l[i]? with _ | x
  exacts [rfl, h x (List.mem_of_getElem? e)]
theorem shares_zero {m d S : ℕ} {y : ℕ → ℕ} {v : ℕ} (h : ∀ j, y j = 0) (hv : v = 0) : SharesM m d S y v :=
  (Shares.const _ _ _ _ 0).congr (fun j _ => by simp [h j]) (by simp [hv])

theorem inE_one {p : profile.Profile} (row : Listed p) : inE (deg p) 1 = 1 := by
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ deg p by have := row.deg_le; omega)
  simp [inE, along, e, Finset.sum_range_succ', Nat.testBit_succ]
/-- Honest tables on labels of zeros and verdict bits of ones: the walk reads the accept keys of all holders. -/
theorem tables_met (R : Rich) {g all S s d o} (team : Team g all S s d o) (two : ¬ Three g.profile) :
    ∃ (L : Garbled) (K Δ : ℕ → List ℕ) (read : ℕ → List Common.Bytes × List Common.Bytes) (key : ℕ → Array U8 64#usize),
      (∀ a l : ℕ, (K a)[l]! = 0 ∧ (Δ a)[l]! = 0) ∧ ∀ terms w, sumTerms g.profile terms = some (w, (List.range (5 * (g.profile.f.val + 1))).map fun c =>
        primeLabel g.profile (K (c / 5)) (Δ (c / 5)) (c % 5) w) → openKeys g (List.replicate 64 0, 0) L terms = some (some (read w)) ∧
        ∀ j ∈ members S, (read w).2[j]! = bytes (key j).val := by
  have row := team.row.1
  have sz := row.sizes
  choose made fit dg la _ _ turn bits zero using fun j => made_met row j 1#u8
  let word (j : ℕ) : Usize := if c : j < 32 then .ofNatCore j (by scalar_tac) else 0#usize
  let x j : Garbling := ⟨{ (s 0).share with group := g, me := word j }, layerKeys (s j).keys (bytes g.kid.val),
    ofBatch (fun _ _ _ => 0) (s j).keys [], made j, []⟩
  have me : ∀ j < g.profile.n.val, (x j).me = j := fun j hj => by simp [x, Garbling.me, word, show j < 32 by omega]
  have one : ∀ j, (made j).order.attempts.val = 1 := fun j => (fit j).attempts.1.symm.trans (la j)
  have sent : ∀ j, ∃ b, (x j).sent 0 = some b := fun j => by
    have := Rich.message R (x j) row two
    rw [Garbling.message, show (x j).made.order.attempts.val = 1 from one j, Option.isSome_map] at this
    rcases e : (x j).sent 0 with _ | b
    · simp [e] at this
    · exact ⟨b, rfl⟩
  choose part hp using sent
  have len : ∀ j < g.profile.n.val, ((List.range g.profile.n.val).map part)[j]! = part j := fun j hj => by simp [hj]
  obtain ⟨L, hL⟩ : ∃ L, keepParts g.profile 0 0 ((List.range g.profile.n.val).map part) = .ok L := ⟨_, if_pos ⟨by simp, fun j hj => by
    have := sent_length (x j) ⟨row, two⟩ (by rw [me j hj]; exact fit j) (by rw [me j hj]; exact hj) (a := 0) (by show 0 < (made j).order.attempts.val; rw [one]; omega) (hp j)
    rw [len j hj, this, me j hj, show (x j).made.order.turn.val = 0 from turn j]⟩⟩
  have walk := (walks_holds.2 (fun _ _ _ => 0) g all (fun j => (s j).keys) [] (List.replicate 64 0) 0 0 x _ L (fun _ => true) ⟨row, two⟩ team.row.2
    team.keys hL (fun j hj => ⟨rfl, me j hj, rfl, rfl, by rw [show (x j).made.digest = _ from dg j]; exact Holder.Committing.zero_eq, turn j, fit j,
      by show 0 < (made j).order.attempts.val; rw [one]; omega, by rw [hp j]; simp [hj]⟩)
    fun i hi => (Shares.const _ _ _ _ _).congr (fun j _ => by rw [bits j]; simp [hi, inE_one row]) rfl).2
  let G := rising (garblers g.profile 0 0)
  let K (a : ℕ) := ((made G[a]!).nonces.val[0]?.map (nats ·.own.val)).getD []
  let Δ (a : ℕ) := nats (made G[a]!).own_step.val
  obtain ⟨read, hr⟩ := read_exists g _ L _ _ walk
  refine ⟨L, K, Δ, read, fun j => arr 64#usize (fix _ ((x j).key 0 1)), fun a l => ⟨all_zero (fun y hy => zero _ y (List.mem_append_left _ hy)) l,
    all_zero (fun y hy => zero _ y (List.mem_append_right _ hy)) l⟩, fun terms w h => ⟨(hr terms w h).1, fun j hj => ?_⟩⟩
  rw [show (read w).2 = _ from (hr terms w h).2, bytes_arr, ofFn_fix _ _ (by simp [Garbling.key, keyOf, Refine.Mldsa.read])]
  simp [team.lt hj]

theorem scene_met (W : Words64) [Ext] (p) (row : Listed p) (form : Three p ∨ Rich) : ∃ (x : Scene) (b : Board) (m : ℕ → Store), x.p = p ∧
    Team x.g x.all x.S x.s x.first (x.start · |>.1) ∧ x.Ready b m ∧ x.positions.length = 1 ∧ (x.shared 0).held.w = 0 ∧
    (∀ i y, x.verdict i y) ∧ ∀ f m, x.Sound f m := by
  obtain ⟨g, all, S, s, d, o, team, rfl⟩ := team_met W p row
  obtain ⟨L, K, Δ, read, key, tables⟩ : ∃ (L : Option Garbled) (K Δ : ℕ → List ℕ) (read : ℕ → List Common.Bytes × List Common.Bytes)
      (key : ℕ → Array U8 64#usize), if Three g.profile then L = none else (∀ a l : ℕ, (K a)[l]! = 0 ∧ (Δ a)[l]! = 0) ∧ ∃ L' ∈ L, ∀ terms w,
        sumTerms g.profile terms = some (w, (List.range (5 * (g.profile.f.val + 1))).map fun c => primeLabel g.profile (K (c / 5)) (Δ (c / 5)) (c % 5) w) →
        openKeys g (List.replicate 64 0, 0) L' terms = some (some (read w)) ∧ ∀ j ∈ members S, (read w).2[j]! = bytes (key j).val := by
    by_cases c : Three g.profile
    · exact ⟨none, fun _ => [], fun _ => [], fun _ => ([], []), fun _ => zb, by rw [if_pos c]⟩
    · obtain ⟨L, K, Δ, read, key, a, b⟩ := tables_met (form.resolve_left c) team c
      exact ⟨some L, K, Δ, read, key, by rw [if_neg c]; exact ⟨a, L, rfl, b⟩⟩
  let s' j : list.Signer := { s j with share := { (s j).share with lanes := .new _, gamma := .new _ } }
  let nm : Ident := (List.replicate 64 0, 0)
  let held : Held := ⟨0, 0, [], L⟩
  let v : Shared := ⟨held, [], [], 0, 0, fun _ => true, List.replicate 64 0, 0, 0, K, Δ, read⟩
  let x : Scene := ⟨fun _ _ _ => 0, g, all, S, s', [], [], nm, [(nm, nm)], [], 0, fun _ => v⟩
  let f : Live := ⟨x.coin, x.positions, x.first, x.first, [], [], [], 0, 0, 0, false, []⟩
  let b : Board := { fresh ⟨1#usize, 1#usize, 1#usize, 1#usize⟩ 0 with batches := [⟨nm.1, [some held], 1⟩], task := some (S, []), run := some f }
  let a j : stock.Ready := { readyZ _ row with keys := Array.repeat 2#usize (key j) }
  let kit : items.Kit := ⟨0#usize, 0#u64, filled (cells g.profile) 1#u8 (by have := cells_mem g.profile; omega)⟩
  let h j : stock.Held := { heldZ _ row with attempts := filled 1 (some (a j)) (by omega), kits := filled 1 (some (kit, .Listed)) (by omega) }
  have found : ∀ j, Store.held [h j] nm.1 = some (h j) := fun j => by
    rw [Holder.held_cons, if_pos (by rw [show (h j).digest = zb from rfl, zb_eq])]
  have t : Team x.g x.all x.S x.s x.first (x.start · |>.1) := ⟨team.row, team.keys, team.signers, fun j hj =>
    ⟨(team.own j hj).1, (team.own j hj).2.1, rfl, by simp only [Scene.start, starts, Scene.first, x, s', (team.own j hj).1, withForm, row.bare.pulls, if_false]⟩,
    fun _ _ => rfl, fun j hj => team.alone j hj⟩
  have ready : x.Ready b fun j => [h j] := by
    refine ⟨fun l _ i => (Shares.const _ _ _ _ 0).congr (fun j _ => by simp [lanePoints, x, s', nats]; rfl) rfl, fun i hi => ?_, rfl,
      show 0 < (1#usize).val by decide⟩
    obtain rfl : i = 0 := by simpa [x] using hi
    refine ⟨⟨a, fun _ => if Three g.profile then kit else kitTwo, fun _ => nats (heldZ _ row).steps.val.val, fun _ => 0,
      fun j _ => ⟨?_, ?_, fun t _ => ?_⟩, fun l _ => shares_zero (fun _ => filled_at 256 0#u64 rfl (by omega) _) rfl,
      fun l _ => shares_zero (fun _ => ?_) rfl, shares_zero (fun _ => by split <;> rfl) rfl, fun l => Shares.const _ _ _ _ _, ?_⟩,
      by simp [Board.kept, b, x, nm]; rfl⟩
    · show (Store.attempt _ nm).map _ = _
      rw [Store.attempt, found]; simp [h, filled_val, nm]; rfl
    · simp only [IsDigits, a, readyZ, filled_val, nats, List.map_replicate]
      exact (List.ofFn_const _ _).symm
    · simp only [a, readyZ, attemptZ, filled_at _ 0#u32 rfl, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Nat.cast_zero]
    · split
      · rfl
      · simp only [a, readyZ, attemptZ, filled_at _ 0#u64 rfl]
    · split <;> rename_i c
      · have c : Three g.profile := c
        rw [if_pos c] at tables
        refine ⟨tables, row.sizes.2.2.2.2.2.2.1, fun j _ => ⟨if_pos c, by simp [c]; rfl, ?_⟩, fun c hc => (Shares.const _ _ _ _ _).congr (fun j _ => ?_) rfl⟩
        · show (Store.kit _ nm).map _ = _
          rw [Store.kit, found]; simp [h, heldZ, filled_val, nm, c, zb_eq, x, v]
        · have hc : c < cells g.profile := hc
          simp [‹Three g.profile›, kit, filled_val, nats, hc, x, v, inE_one row]
      · have c : ¬ Three g.profile := c
        rw [if_neg c] at tables
        obtain ⟨z, L', e, walk⟩ := tables
        refine ⟨fun j _ => by simp only [a, readyZ, if_neg c], fun n _ l _ => ⟨shares_zero (fun _ => ?_) (z n l).1, shares_zero (fun _ => ?_) (z n l).2⟩,
          L', e, fun terms w q => ⟨(walk terms w q).1, fun j hj => ((walk terms w q).2 j hj).trans (by simp [a, x, v])⟩⟩
        · simp only [a, readyZ, attemptZ, filled_at _ 0#u32 rfl]
        · simp only [heldZ, filled_at _ 0#u32 rfl]
  refine ⟨x, b, _, rfl, t, ready, rfl, rfl, fun _ _ => rfl, fun _ _ i _ _ y _ => ?_⟩
  have : Common.centred (x.z i y) = 0 := by funext l; simp [Scene.z, x, v, held, Common.scale, Common.centred, Common.ringMul]
  rw [if_pos (show x.verdict i y = true from rfl), this]
  simp [Common.size]

theorem runMet_holds : RunMet := by
  intro W _ p row form
  obtain ⟨x₀, b₀, m, hp, t₀, r₀, len, w0, ver, snd⟩ := scene_met W p row form
  refine ⟨x₀, b₀, m, hp, len, w0, fun μ => ?_⟩
  intro x b
  have t : Team x.g x.all x.S x.s x.first (x.start · |>.1) := ⟨t₀.row, t₀.keys, t₀.signers, fun j hj =>
    ⟨(t₀.own j hj).1, (t₀.own j hj).2.1, rfl, by simp only [Scene.start, starts, Scene.first, x, (t₀.own j hj).1, withForm, t₀.row.1.bare.pulls, if_false]⟩,
    fun _ _ => rfl, t₀.alone⟩
  have ready : x.Ready b m := ⟨r₀.key, r₀.items, rfl, r₀.task.2⟩
  have len : x.positions.length = 1 := len
  have w0 : (x.shared 0).held.w = 0 := w0
  refine ⟨t, ready, ver, snd, fun y hy pick => ?_⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 pick
  let f : Live := ⟨x.coin, x.positions, x.first, x.first, x.shown, [], [], 0, 0, 0, false, []⟩
  have some : ∃ r, b.round x.g ((rising x.S).map (x.start · |>.2)) = some r := by
    rw [Scene.round_list t ready rfl]
    have := (Scene.picked_iff (f := f) ready ⟨rfl, rfl, rfl⟩ (i := 0) (by omega)).2 ⟨y, hy, by rw [w0]; exact hc⟩
    have e : (List.range' 0 1).mapM (Board.pickAt x.g { b with run := none } x.μ f) = some [some c] := by
      simp only [List.range', List.mapM_cons, List.mapM_nil]
      exact (congrArg (· >>= _) this).trans rfl
    have wd := ready.task.2
    have a : min (if (0 : ℕ) < 0 + 0 then b.schedule.ahead.val else b.schedule.width.val) (x.positions.length - (0 + 0)) = 1 := by
      rw [if_neg (by omega)]; omega
    rw [Board.steps]
    simp only [a, Nat.add_zero]
    rw [show (List.range' 0 1).mapM (Board.pickAt x.g { b with run := none } x.μ
      ⟨x.coin, x.positions, x.first, x.first, x.shown, [], [], 0, 0, 0, false, []⟩) = some [some c] from e]
    simp only [Option.bind_eq_bind, Option.bind_some]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨r, e⟩ := some
  rcases begins_holds x b _ r t ready (by omega) (by omega) rfl e with ⟨f', reply, -, -, -, a, o⟩ | ⟨_, _, -, -, -, -, -, k | ⟨i, -, hi, y', hy', k⟩⟩
  · exact ⟨_, r.2, f', reply, by rw [e, ← o], a⟩
  · omega
  · obtain rfl : i = 0 := by have : i < 0 + min _ (x.positions.length - 0) := hi; omega
    cases Option.some.inj ((Option.mem_def.1 hy).symm.trans hy')
    rw [w0] at k
    exact absurd (hc.symm.trans k) nofun

end Refine.Frazil.Witness
