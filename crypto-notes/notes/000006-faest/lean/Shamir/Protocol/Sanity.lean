import Shamir.Spec.Sanity
import Shamir.Protocol.Settings
/-! Settings, streams and channels: statements of Shamir/Spec/Sanity.lean. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
namespace San

theorem radix_lt {a b c m : Nat} (h : b < m) (l : a < c) : a * m + b < c * m := by
  have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt l)
  rw [Nat.succ_mul] at this
  omega

theorem and_branch {b} (h : andListing.Branch b) : b =
    [.layer [{ name := [], field := .F2, x := (·.val (.input 0 0)), y := (·.val (.input 1 0)) }], .check, .opening [(·.val (.result []))]] := by
  cases h with | step _ _ h => cases h with | step _ _ h => cases h with | step _ _ h => cases h; rfl

theorem wire_available {inputs before w} (h : Defined inputs before w) : Lin.Available (·.val w) inputs before :=
  ⟨fun _ _ _ => (K.add_zero _).symm, fun _ _ e _ => e w h⟩

theorem and_valid : andListing.Valid andProgram where
  wellFormed b h := by
    rw [and_branch h]
    refine ⟨fun before i after e => ?_, by simp [products, Instr.products], ⟨_, rfl, rfl⟩, fun before p after e m => ?_⟩
    · match before, e with
      | [], e =>
        cases (List.cons.inj e).1
        intro p hp
        cases List.mem_singleton.1 hp
        refine ⟨fun l hl => ?_, nofun⟩
        simp only [Product.operands, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact wire_available (w := .input 0 0) (show 0 < 1 by decide)
        · exact wire_available (w := .input 1 0) (show 0 < 1 by decide)
        · exact ⟨fun _ _ _ => by simp, fun _ _ _ _ => rfl⟩
      | [_], e => cases (List.cons.inj (List.cons.inj e).2).1; trivial
      | [_, _], e =>
        cases (List.cons.inj e).1
        cases (List.cons.inj (List.cons.inj e).2).1
        cases (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1
        refine ⟨rfl, fun l hl => ?_⟩
        cases List.mem_singleton.1 hl
        exact wire_available (w := .result []) ⟨_, .head _, rfl, rfl⟩
      | _ :: _ :: _ :: _, e => simp at e
    · have : p ∈ products _ := e ▸ List.mem_append_right before (.head after)
      cases List.mem_singleton.1 this
      cases m
  computes input coins masks := by
    simp only [andListing, andProgram, Listing.run, Instr.run, Instr.opens, Instr.gives, readBits, List.foldl, State.set, State.start,
      Product.value, List.map, List.append_nil, List.nil_append]
    have : ∀ a b : Bool, K.bit (GF.ofBool a * GF.ofBool b) = (a && b) := by decide +kernel
    simp
    exact this _ _

end San
open San

theorem exampleValid : ExampleValid := fun n G king via parts laws => by
  refine (settingsExist n G _ _ king via parts laws and_valid).2 3 1023 _ (fun b h => ?_) (fun b h c s mono fresh m => ?_) ?_
  · rw [and_branch h]
    exact ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
  · rw [and_branch h] at m
    simp only [Settings.path, Settings.opsFrom, List.mem_cons, List.mem_append, reduceCtorEq, false_or, List.not_mem_nil, or_false] at m
    rcases m with m | m | m <;> rw [(Set.cert_ops m).2.1] <;> rcases Set.fresh_ops m with e | e <;> rw [e] <;> decide +kernel
  · show 128 * (G.ν + 2) ^ 2 * (2 + 3 * (1023 + 1)) ≤ _
    omega

theorem streamsUniform : StreamsUniform := fun n B ids => by
  refine ⟨fun σ σ' s k => by simp [cut, Bool.and_xor_distrib_left], fun τ => ?_⟩
  refine ⟨bvOfFn _ fun m => ids[m / B]?.elim false (τ · (m % B)), fun s m k l => ?_⟩
  have x := List.idxOf_lt_length_iff.2 m
  have p : 0 < B := by omega
  have a : (ids.idxOf s * B + k) / B = ids.idxOf s := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ p, Nat.div_eq_of_lt l, Nat.zero_add]
  have b : (ids.idxOf s * B + k) % B = k := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l]
  simp [cut, l, radix_lt l x, a, b, List.getElem?_eq_getElem x]

theorem channelsHide : ChannelsHide := fun n corrupt i j m m' h => by
  simp only [viewAfter, List.foldl, Net.act, Net.view, Net.trace, h, and_self, ite_true, Option.none_or, Option.elim, Proc.run]
  cases corrupt j
  · simp
    constructor
    · intro e; simpa using congrArg List.length e
    · intro e; simp [List.map_const', e]
  · simp

end Faest.Shamir
