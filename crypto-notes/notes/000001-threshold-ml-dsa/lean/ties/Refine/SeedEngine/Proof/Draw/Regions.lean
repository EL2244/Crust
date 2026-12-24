import Refine.SeedEngine.Proof.Draw.Tables
/-! # The choice of short regions -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

theorem regions_loop_spec (W : Words64) {P : Plan} (hp : Drawable P) (these : Slice Bool)
    (hl : these.val.length = P.regions.val.length) :
    draw.short.regions_loop ⟨0#usize, alloc.vec.Vec.len P.regions⟩ P.regions these (alloc.vec.Vec.new Usize) core.num.Usize.MAX 0#usize 0#usize true
      ⦃ out a b _ first => b.val ≤ 2 ^ 51 ∧ (nats out.val).Nodup ∧ ∀ r ∈ nats out.val, r < P.regions.val.length ∧ these.val[r]! = true ∧ 0 < (region P r).len.val ∧
        a.val ≤ (region P r).start.val ∧ (region P r).start.val + blocksOf (region P r).unit (region P r).len.val ≤ b.val ∧
        (first = true → (region P r).unit = .String → (region P r).slot.val = 0) ∧
        ((region P r).unit = .Word ∨ (region P r).unit = .String ∨ (region P r).unit = .Prime) ⦄ := by
  have hc := hp.lengths.2.1
  have um := umax W
  rw [cap_eq] at hc
  unfold draw.short.regions_loop
  refine index_loop _ (fun j (x : alloc.vec.Vec Usize × Usize × Usize × Usize × Bool) => x.1.val.length ≤ j ∧
    x.2.2.2.1.val ≤ j * 4294967296 ∧ x.2.2.1.val ≤ 2 ^ 51 ∧ ((nats x.1.val).Nodup ∧ ∀ r ∈ nats x.1.val, r < j) ∧
    ∀ r ∈ nats x.1.val, r < P.regions.val.length ∧ these.val[r]! = true ∧
      0 < (region P r).len.val ∧ x.2.1.val ≤ (region P r).start.val ∧
      (region P r).start.val + blocksOf (region P r).unit (region P r).len.val ≤ x.2.2.1.val ∧
      (x.2.2.2.2 = true → (region P r).unit = .String → (region P r).slot.val = 0) ∧
      ((region P r).unit = .Word ∨ (region P r).unit = .String ∨ (region P r).unit = .Prime)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro r it it' ⟨out, a, b, words, first⟩ hr ee ⟨p1, p2, p3, nd, p⟩
    dsimp only at p1 p2 p3 nd p
    have hr : r.val < P.regions.val.length := by simpa using hr
    obtain ⟨-, g2, -⟩ := hp.regions _ (region_mem hr)
    have nd' : (nats out.val).Nodup ∧ ∀ c ∈ nats out.val, c < r.val + 1 := ⟨nd.1, fun c hc => (nd.2 c hc).trans (Nat.lt_succ_self _)⟩
    have p1' := Nat.le_succ_of_le p1
    have p2' := p2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    rw [cap_eq] at g2
    simp only [draw.short.regions_loop.body, ee, bind_tc_ok]
    refine spec_bind (region_at r hr) fun G hG => ?_
    refine spec_bind (Residue.slice_at_spec these r (by omega)) fun t ht => ?_
    rw [← hG] at g2
    split
    · split
      · rename_i h1 h2
        have h2 : 0 < G.len.val := h2
        have key : ∀ {β : Type} (f : program.Unit × Bool → Result β) post,
            f (G.unit, decide (G.unit = .Word ∨ G.unit = .String ∨ G.unit = .Prime)) ⦃ post ⦄ → (do
            let x ← (match G.unit with
              | program.Unit.Word => ok (program.Unit.Word, true)
              | program.Unit.String => ok (program.Unit.String, true)
              | program.Unit.Number _ => ok (G.unit, false)
              | program.Unit.Up => ok (program.Unit.Up, false)
              | program.Unit.Prime => ok (program.Unit.Prime, true)
              | program.Unit.Down => ok (program.Unit.Down, false)
              | program.Unit.Small => ok (program.Unit.Small, false)
              | program.Unit.Short => ok (program.Unit.Short, false)
              | program.Unit.Large => ok (program.Unit.Large, false) : Result (program.Unit × Bool))
            f x) ⦃ post ⦄ := fun f post h => by
          cases e : G.unit <;> simpa [e] using h
        refine key _ _ ?_
        clear key
        simp only [uncurry, decide_eq_true_eq]
        split
        swap
        · exact (spec_ok _).2 ⟨_, rfl, p1', p2', p3, nd', p⟩
        rename_i g1
        step as ⟨out', h3⟩
        have fresh : (nats out'.val).Nodup ∧ ∀ c ∈ nats out'.val, c < r.val + 1 := by
          rw [h3, nats_append, show nats [r] = [r.val] from rfl]
          refine ⟨List.nodup_append.2 ⟨nd.1, by simp, fun c hc d hd => ?_⟩, fun c hc => (List.mem_append.1 hc).elim (nd'.2 c) fun e => ?_⟩
          · rw [List.mem_singleton.1 hd]; exact (nd.2 c hc).ne
          · rw [List.mem_singleton.1 e]; omega
        step as ⟨a', h4⟩
        have h4 : a'.val = min a.val G.start.val := by rw [h4]; simp
        refine spec_bind (unit_blocks W _ _ g1 (by omega)) fun n hn => ?_
        have nl : n.val ≤ G.len.val := by rw [hn, blocksOf_eq g1]; split <;> omega
        step as ⟨i1, h5⟩
        step as ⟨b', h6⟩
        have h6 : b'.val = max b.val i1.val := by rw [h6]; simp
        rw [unit_eq, bind_tc_ok]
        step as ⟨i2, h7⟩
        have h7 : i2.val ≤ 1 := h7 ▸ Bool.toNat_le _
        have : i2.val * G.len.val ≤ G.len.val := by nlinarith
        step as ⟨i3, h8⟩
        step as ⟨words', h9⟩
        rw [ne_of_eq _ (unit_eq _ _), bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, by simp [h3]; omega, by dsimp only; rw [Nat.add_mul]; omega, by dsimp only; omega, fresh.1, fresh.2, fun c hc => ?_⟩
        dsimp only at hc ⊢
        rw [h3, nats_append, List.mem_append] at hc
        rcases hc with hc | hc
        · obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := p c hc
          exact ⟨q1, q2, q3, by omega, by omega, fun h => q6 (by simp at h; exact h.1), q7⟩
        · obtain rfl : c = r.val := by simpa [nats] using hc
          rw [← hG]
          refine ⟨hr, ht ▸ h1, h2, by omega, by omega, fun h e => ?_, g1⟩
          simp [e] at h
          simpa using congrArg (·.val) h.2
      · exact (spec_ok _).2 ⟨_, rfl, p1', p2', p3, nd', p⟩
    · exact (spec_ok _).2 ⟨_, rfl, p1', p2', p3, nd', p⟩
  · rintro it it' ⟨out, a, b, words, first⟩ ee ⟨-, -, p3, nd, p⟩
    simp only [draw.short.regions_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, p3, nd.1, p⟩

theorem regions_spec (W : Words64) {P : Plan} (hp : Drawable P) (these : Slice Bool) (hl : these.val.length = P.regions.val.length) :
    draw.short.regions P these ⦃ o => ∀ x ∈ o, Spans P these.val (nats x.1.val) x.2.1.val x.2.2.val ⦄ := by
  unfold draw.short.regions
  refine spec_bind (regions_loop_spec W hp these hl) fun ⟨out, a, b, words, first⟩ ⟨p3, nd, p⟩ => ?_
  dsimp only at p3 p ⊢
  refine spec_bind (Pₘ := fun s : Bool => s = true → first = true ∧ a.val ≤ b.val ∧ b.val - a.val ≤ 256) ?_ fun s hs => ?_
  · split
    · split
      · rename_i h1 h2
        have h2 : 1 < out.val.length := by simpa using h2
        have ab : a.val ≤ b.val := by
          obtain ⟨-, -, -, q4, q5, -⟩ := p _ (List.getElem_mem (show 0 < (nats out.val).length by simp; omega))
          omega
        step as ⟨d, hd⟩
        split
        · rename_i h3
          have h3 : d.val ≤ 256 := by unfold draw.short.BLOCKS at h3; exact h3
          refine spec_bind (small_spec _ hp.terms) fun e he => ?_
          have := he.1.bounds
          have := he.2.1
          have hb : System.Platform.numBits = 64 := W
          step as ⟨w, hw⟩
          unfold draw.short.WORDS
          step as ⟨v, hv⟩
          exact fun _ => ⟨h1, ab, by omega⟩
        · simp
      · simp
    · simp
  · split
    · rename_i h
      obtain ⟨f1, f2, f3⟩ := hs h
      refine (spec_ok _).2 fun x hx => ?_
      obtain rfl : (out, a, b) = x := by simpa using hx
      exact ⟨fun r hr => by obtain ⟨q1, q2, q3, q4, q5, q6, -⟩ := p r hr; exact ⟨q1, q2, q3, q4, q5, q6 f1⟩,
        fun r hr => (p r hr).2.2.2.2.2.2, nd, f2, f3, p3⟩
    · simp

end Refine.SeedEngine.Batch.Proof.Draw
