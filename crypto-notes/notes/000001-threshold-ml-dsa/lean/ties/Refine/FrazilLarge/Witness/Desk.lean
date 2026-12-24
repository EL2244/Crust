import Refine.FrazilLarge.Witness.Keys
import Refine.FrazilLarge.Proof.Coordinator
/-! # A coordinator that sends a List -/
noncomputable section
namespace Refine.FrazilLarge.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open frazil_large.items (Order Seat Made Nonces Kits)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open frazil_large.coordinator (Coordinator)
open Desk
set_option maxRecDepth 100000

theorem drop_run (b : Board) (γ : Bytes) : (b.oweDrop γ).run = b.run := by
  unfold Board.oweDrop
  cases (b.seats.findIdx? (·.1 = γ)).bind fun i => b.seats[i]?.map (i, ·) <;> rfl
theorem ends_run (g : Group) (b : Board) (f : Live) (keys) : (b.ends g f keys).run = b.run := by
  unfold Board.ends
  refine List.foldlRecOn (motive := fun x : Board => x.run = b.run) _ _ rfl fun x hx γ _ => ?_
  split
  exacts [hx, (drop_run ..).trans hx]

theorem resume_one (g : Group) {b : Board} {S μ a x y} (ht : b.task = some (S, μ)) (hr : b.run = none) (ha : b.attempts = [a]) (hx : b.coins = [x])
    (hy : b.kits = [y]) (h1 : 1 ≤ b.schedule.1) (sa : b.Serving S a.1.1) (sx : b.Serving S x.1) (sy : b.Serving S y.1) (sm : Desk.Small b)
    (h0 : b.counts.lists = 0) : ∃ m f b', b.resume g = (.ok (.list m), b') ∧ m.length = S.length ∧ Desk.Small b' ∧ b'.task = some (S, μ) ∧
      b'.run = some f ∧ f.asked = 0 ∧ f.picks = [] := by
  have one : [a].take b.schedule.1 = [a] := List.take_of_length_le h1
  unfold Board.resume
  simp only [ht, hr, ha, hx, hy, List.filter_cons, List.filter_nil, sa, sx, sy, decide_true, if_true, one,
    List.zipWith_cons_cons, List.zipWith_nil_left, List.find?_cons, Option.filter, ne_eq, List.cons_ne_nil, not_false_eq_true]
  refine ⟨_, _, _, rfl, by simp [Board.pay], ⟨?_, ?_, fun o ho => ?_⟩, ht, rfl, rfl, rfl⟩
  · simpa [h0] using sm.1
  · simpa [ha, hx, hy, Board.pay, Board.without, sa, sx, sy] using sm.2.1
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 ho
    have := sm.2.2 _ (List.getElem_mem hi)
    split
    exacts [(List.length_drop ▸ Nat.sub_le ..).trans_lt this, this]

theorem desk : DeskMet := fun w p h few => by
  have := Fact.mk w
  obtain ⟨X, hX⟩ := real_some w
  have z := h.sizes
  have z' := h.signers
  obtain ⟨g, hg, rfl, -⟩ := group_met h (same 0#u8)
  obtain ⟨r, e0, h0⟩ := spec_imp_exists ((fields_holds.2 hX).1 g hg)
  rcases r with c₀ | e
  swap; · exact absurd h0.2 (by simp [few])
  obtain ⟨f0, b0, rfl, -⟩ := h0
  set p := c₀.group.profile with hp
  let x : view.Name := ⟨same 0#u8, 0#usize⟩
  let y : view.Name := ⟨same 1#u8, 0#usize⟩
  let k : coordinator.Kept := ⟨filled 1280 0#u32 (by omega), filled 1536 0#u16 (by omega), same 0#u8, 1#usize⟩
  let s : Seat := ⟨p, same 0#u8⟩
  let c : Coordinator := { c₀ with
    attempts := filled 1 (x, k) (by omega), coins := filled 1 x (by omega), kits := filled 1 y (by omega), seats := vec [(x.batch, s), (y.batch, s)] }
  let b : Board := { fresh p with attempts := [(ident x, held k)], coins := [ident x], kits := [ident y], seats := [((ident x).1, s), ((ident y).1, s)] }
  have eb : board c = b := by
    simp only [b, ← b0, board, c, filled_val, show (LargeEngine.vec [(x.batch, s), (y.batch, s)]).val = _ from
      Build.vec_val (by simp)]
    rfl
  have fc : FitDesk c := ⟨f0.fixed, by
    have f := b0 ▸ f0.fit
    refine eb ▸ ⟨f.schedule, ?_, f.owed, ⟨h.part, by simpa [b] using h.part, f.parts.2.2⟩, f.task, f.run⟩
    rintro _ ⟨⟩
    · simp only [FitKept, held, k, filled_val, nats, List.map_replicate, List.length_replicate, List.mem_replicate]
      exact ⟨⟨trivial, fun _ h => h.2 ▸ by decide⟩, ⟨trivial, fun _ h => h.2 ▸ by decide⟩, by simp, show 1 ≤ p.terms.slots.val by omega⟩
    · contradiction⟩
  have sm : Desk.Small b := by simp [Desk.Small, b, fresh]
  let S : Slice Usize := .from ((List.range p.t.val).map word) (by have := @usize_big; simp; omega)
  have eS : nats S.val = List.range p.t.val := by
    simp only [S, Slice.from_val, nats, List.map_map]
    exact (List.map_congr_left fun j hj => word_val (by have := List.mem_range.1 hj; omega)).trans (List.map_id _)
  have rise : Rising p.terms.n.val (List.range p.t.val) := ⟨List.pairwise_lt_range, fun j hj => (List.mem_range.1 hj).trans_le z'.2.1⟩
  refine ⟨X, hX, _, c₀, c, S, rfl, e0, f0, by simp [b0, Desk.Small, fresh], ⟨fc, rfl, rfl, rfl, rfl, rfl⟩, eb ▸ sm, ?_⟩
  obtain ⟨μ, eμ⟩ : ∃ μ, muOf c₀.group [] [] = some μ := ⟨_, if_pos (by simp)⟩
  have serve (γ) (c : γ = (ident x).1 ∨ γ = (ident y).1) : Board.Serving { b with task := some (List.range p.t.val, μ) } (List.range p.t.val) γ :=
    ⟨(γ, s), by simpa [b] using c, rfl, fun j hj => by rw [h.members, List.mem_range]; exact rise.2 j hj⟩
  obtain ⟨m, f, b', e, lm, sm', task, run, fa, fp⟩ := resume_one c₀.group (b := { b with task := some (List.range p.t.val, μ) }) rfl rfl rfl rfl rfl
    (eb ▸ fc.fit.schedule.1) (serve _ (.inl rfl)) (serve _ (.inl rfl)) (serve _ (.inr rfl)) sm rfl
  replace e : b.begin c₀.group (List.range p.t.val) [] [] = (.ok (.list m), b') := by
    simp only [Board.begin, eμ]
    exact (if_pos ⟨rise, List.length_range⟩).trans e
  refine spec_mono ((signing_holds hX c fc (eb ▸ sm)).2.1 S (.new _) (.new _)) fun ⟨r, c₁⟩ ⟨h1, w1⟩ => ?_
  rw [eb, eS, show bytes (Slice.new U8).val = [] from rfl, show c.group = c₀.group from rfl, e] at h1 w1
  rcases r with t | _
  swap; · exact h1.elim
  cases t <;> cases (show Desk.next _ = Next.list m from h1)
  refine ⟨⟨_, rfl, by simpa [owned] using lm⟩, w1.2.1 ▸ sm', spec_mono ((signing_holds hX c₁ w1.1 (w1.2.1 ▸ sm')).2.2 (.new _)
    (.error .Malformed, Board.ends c₁.group { b' with run := none } f none) ?_) fun ⟨r, c₂⟩ ⟨h2, w2⟩ => ⟨?_, ?_⟩⟩
  · have : ¬ Sizes c₁.group.profile [] 32 0 := fun c => by
      have : 0 = p.t.val := by have := c.1; rwa [w1.2.2.1] at this
      omega
    simp only [w1.2.1, Board.round, task, run, fa, fp, Nat.lt_irrefl, if_false, if_true, show owned (Slice.new _).val = [] from rfl, Board.number, need, if_neg this]
    rfl
  · rcases r with _ | _
    exacts [h2.elim, congrArg _ h2]
  · have := congrArg Board.run w2.2.1
    rw [ends_run] at this
    simpa [board] using this

end Refine.FrazilLarge.Witness
