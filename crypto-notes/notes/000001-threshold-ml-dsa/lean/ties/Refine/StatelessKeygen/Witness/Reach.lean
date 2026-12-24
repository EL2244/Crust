import Refine.StatelessKeygen.Witness.Run
import Refine.StatelessKeygen.Statement
import Refine.StatelessKeygen.Proof.WriteBase
/-! # The crate's own calls reach a view, a final state and stored keys -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Classical nunatak_stateless
open Refine.Stateless (Words64 Gives)

theorem exVec (x : Bytes) (h : x.length < 2 ^ 32) : ∃ v : alloc.vec.Vec U8, bytes v.val = x :=
  ⟨.from (unbytes x) (by have := usize_big; simp; omega), by simp⟩
theorem exSlice (x : Bytes) (h : x.length < 2 ^ 32) : ∃ s : Slice U8, bytes s.val = x ∧ Short s.val := by
  obtain ⟨v, e⟩ := exVec x h
  exact ⟨v.slice, e, by have := congrArg List.length e; rw [bytes_length] at this; show v.val.length < _; omega⟩
theorem exPurpose : ∃ u, toPurpose u = purpose ∧ ShortPurpose u := by
  have key (i : ℕ) := exVec (.replicate 1952 (.ofNat _ (i + 1))) (by rw [List.length_replicate]; norm_num)
  choose v hv using key
  refine ⟨⟨.new _, .make 4#usize [v 0, v 1, v 2, v 3], 1#u32⟩, ?_, by simp [Short], fun x m => ?_⟩
  · simp only [toPurpose, purpose, owned, four, List.range_succ, Std.Array.make, Std.Array.from_val, List.map_cons, hv]; rfl
  · have : ∀ i, Short (v i).val := fun i => by
      have := congrArg List.length (hv i); rw [bytes_length, List.length_replicate] at this; unfold Short; omega
    simp only [Std.Array.make, Std.Array.from_val, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> exact this _
theorem list_length : (listBytes list deals [] []).length < 2 ^ 16 := by
  have o0 : others 0 0 = [1, 2, 3] := by decide
  have o1 : others 1 1 = [0, 2, 3] := by decide
  simp [listBytes, Listed.bytes, counted, list, deals, Header.bytes, Item.bytes, header, item, apart, o0, o1, four, str4,
    windowBytes, List.range_succ]
theorem listing_length : listing.bytes.length < 2 ^ 32 := by
  have := list_length
  simp only [listing, Request.bytes, Step.bytes, List.length_append, le_length]; omega
theorem repairing_length {v : List Fq} (h : v.length = 20) : (repairing v).bytes.length < 2 ^ 32 := by
  have := list_length
  have a := counted_le (l := replies v) (f := valueBytes) (n := 4 + 3 * 2 ^ 14) (m := 4) le_rfl fun x m => by
    have := (repairing_whole h).2.2.2.1.2 x m
    rw [valueBytes_length]; unfold Vector14 at this; omega
  have b (l : List ℕ) (n : l.length ≤ 4) : (sigs l).bytes.length ≤ 1 + 3310 * 4 :=
    counted_le (by simpa [sigs] using n) fun y m => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; simp
  have := b [1, 2] (by simp); have := b [0, 1, 2] (by simp)
  simp only [repairing, Request.bytes, Step.bytes, List.length_append, le_length]; omega

theorem Gives.of_ok {α β : Type} {r : core.result.Result α Abort} {b : β} {R : α → β → Prop} (h : Gives r (.ok b) R) :
    ∃ a, r = .Ok a ∧ R a b := by
  cases r with
  | Ok a => exact ⟨a, rfl, h⟩
  | Err _ => exact h.elim

variable (h : Claim) (t : RoundTrips) (w : Words64)
include h w
theorem steps {x p} (g : Holds env x p) : @Steps outside env x p := (@And.right _ _ (h w) outside calls laws).2.2.2 _ _ x p g
/-- new gives a party. -/
theorem starts : ∃ u sk f x, @keygen.Party.new outside 0#usize u sk f = ok (.Ok x) ∧
    Holds env x (fresh (bytes sk.val) (zeros 64)) := by
  obtain ⟨u, e, s⟩ := exPurpose
  obtain ⟨sk, -, k⟩ := exSlice [] (by simp)
  obtain ⟨r, run, g⟩ := spec_imp_exists (@Starts.new outside _ _ _ _ ((@And.right _ _ (h w) outside calls laws).2.2.1 0#usize u sk s k) (arr 32#usize 0))
  rw [e, show (0#usize : Usize).val = 0 from rfl, drawn] at g
  obtain ⟨x, rfl, g⟩ := Gives.of_ok g
  exact ⟨u, sk, _, x, run, g⟩
include t
theorem answers {x p} (g : Holds env x p) {r : Request} (hr : r.Whole) (hl : r.bytes.length < 2 ^ 32) {z}
    (e : (env.request p r).1 = .ok z) :
    ∃ rq b x', @keygen.Party.answer outside x rq = ok (.Ok b, x') ∧ Holds env x' (env.request p r).2 := by
  obtain ⟨rq, eq, s⟩ := exSlice _ hl
  obtain ⟨⟨y, x'⟩, run, a, g'⟩ := spec_imp_exists (@Steps.answer outside _ _ _ (steps h w g) rq s)
  simp only [eq, Setting.answer, t.request r hr, e, Except.map] at a g'
  obtain ⟨b, rfl, -⟩ := Gives.of_ok a
  exact ⟨rq, b, x', run, g'⟩
theorem viewed : ∃ u sk f x rq b x' p, @keygen.Party.new outside 0#usize u sk f = ok (.Ok x) ∧
    @keygen.Party.answer outside x rq = ok (.Ok b, x') ∧ Holds env x' p ∧ p.view.isSome := by
  obtain ⟨u, sk, f, x, run, g⟩ := starts h w
  obtain ⟨⟨z, e⟩, v⟩ := accepted (bytes sk.val) (zeros 64)
  obtain ⟨rq, b, x', run', g'⟩ := answers h t w g listing_whole listing_length e
  exact ⟨u, sk, f, x, rq, b, x', _, run, run', g', v⟩
theorem ended : ∃ u sk f x rq b x' d x'' p c, @keygen.Party.new outside 0#usize u sk f = ok (.Ok x) ∧
    @keygen.Party.answer outside x rq = ok (.Ok b, x') ∧ @keygen.Party.finish outside x' d = ok (.Ok (), x'') ∧
    Holds env x'' p ∧ p.final.isSome ∧ @keygen.Party.stored outside x'' = ok (some c) := by
  obtain ⟨u, sk, f, x, run, g⟩ := starts h w
  obtain ⟨v, lv, ev⟩ := expands
  obtain ⟨⟨z, e⟩, k, hk, ρ, l, hl, s⟩ := repaired (bytes sk.val) (zeros 64) lv
  obtain ⟨rq, b, x', run', g'⟩ := answers h t w g (repairing_whole lv) (repairing_length lv) e
  obtain ⟨a, st⟩ := noted t hk hl (by rw [s]; rfl) (ρ ▸ ev)
  obtain ⟨d, ed, -⟩ := exSlice (Delivery.bytes ⟨[], [], true⟩) (by simp [Delivery.bytes, Sigs.bytes, counted, bit])
  obtain ⟨⟨y, x''⟩, run'', a', g''⟩ := spec_imp_exists (@Steps.finish outside _ _ _ (steps h w g') d)
  rw [ed] at a' g''
  obtain ⟨_, rfl, -⟩ := Gives.of_ok (a ▸ a')
  obtain ⟨c, run₃, ec⟩ := spec_imp_exists (@Steps.stored outside _ _ _ (steps h w g''))
  obtain ⟨c, rfl⟩ : ∃ y, c = some y := Option.isSome_iff_exists.1 (by rw [← Option.isSome_map, ec]; exact st)
  refine ⟨u, sk, f, x, rq, b, x', d, x'', _, c, run, run', run'', g'', ?_, run₃⟩
  exact Option.isSome_iff_exists.2 ((Option.isSome_iff_exists.1 st).elim fun _ m => (Option.bind_eq_some_iff.1 m).imp fun _ => And.left)

end Refine.StatelessKeygen.Witness
