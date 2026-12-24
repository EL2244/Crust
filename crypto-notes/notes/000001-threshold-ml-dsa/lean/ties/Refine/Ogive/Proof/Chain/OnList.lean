import Refine.Ogive.Proof.Blocks.Keeper
import Refine.Ogive.Proof.Bytes
/-! # Steps on an open list -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
variable [X : ogive.Ext] {x : keeper.Keeper} {K : Keeper}

/-- What a step on a list leaves: the reply with the next state, or a refusal with the state x from which the list was taken. -/
def Stepped (x : keeper.Keeper) (s : Step (Keeper × Bytes)) (r : Res (alloc.vec.Vec U8)) (x' : keeper.Keeper) : Prop :=
  Gave (fun v z => Same v z.2 ∧ IsKeeper x' z.1) r s ∧ ∀ e, r = .Err e → x' = x
theorem Stepped.err (x : keeper.Keeper) (e : Abort) : Stepped x (.error (why e)) (.Err e) x := ⟨rfl, fun _ _ => rfl⟩
theorem Stepped.pass {x x' : keeper.Keeper} {K' : Keeper} {v o} (h : Same v o) (k : IsKeeper x' K') :
    Stepped x (.ok (K', o)) (.Ok v) x' := ⟨⟨h, k⟩, fun _ e => by cases e⟩
/-- The head of each call on a list: the name, and the list that leaves the keeper. -/
theorem on_list (h : IsKeeper x K) (b : Slice U8) (step : Keeper → Listing → Step (Keeper × Bytes))
    (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) (Array U8 16#usize) →
      Result (Res (alloc.vec.Vec U8) × keeper.Keeper))
    (g : Res list.List × keeper.Keeper → Result (Res (alloc.vec.Vec U8) × keeper.Keeper))
    (short : f (.Break (.Err .Malformed)) = ok (.Err .Malformed, x)) (named : ∀ a, f (.Continue a) = keeper.Keeper.take_list x a >>= g)
    (missing : g (.Err .Refused, x) = ok (.Err .Refused, x))
    (found : ∀ y l x' rest, 16 ≤ b.length → IsListing K.s.g.τ y l → IsKeeper x' { K with lists := rest } → rest.length < 16 →
      ({ K with lists := rest } : Keeper).load + l.attempts.length ≤ 1024 →
      g (.Ok y, x') ⦃ r x'' => Stepped x' (step { K with lists := rest } l) r x'' ⦄) :
    (do let r ← keeper.head b; let c ← core.result.Result.Insts.CoreOpsTry.branch r; f c) ⦃ r x' =>
      Moves IsKeeper Same (K.onList (bytes b.val) step) r x' ⦄ := by
  unfold Keeper.onList
  refine spec_bind (head_spec b) fun r hr => ?_
  rw [bytes_length]
  split at hr
  next c => rw [hr, branch_err, bind_tc_ok, short, if_pos c]; exact (spec_ok _).2 ⟨rfl, h⟩
  next c =>
    obtain ⟨a, rfl, ha⟩ := hr
    rw [branch_ok, bind_tc_ok, named, if_neg c, ← ha]
    refine spec_bind (take_list_spec h a) ?_
    rintro ⟨r, x'⟩ hr
    dsimp only [uncurry'] at hr
    generalize takeOut K.lists (fun z => z.id = bytes a.val) = o at hr ⊢
    match o, hr with
    | none, ⟨e1, e2⟩ => rw [e1, e2, missing]; exact (spec_ok _).2 ⟨rfl, h⟩
    | some (l, rest), ⟨y, e, hy, hx', room, load⟩ =>
      rw [e]
      refine spec_mono (found y l x' rest (by omega) hy hx' room load) ?_
      rintro ⟨r', x''⟩ ⟨k1, k2⟩
      dsimp only
      rcases k1.cases with ⟨v, z, rfl, e', k⟩ | ⟨e, rfl, e'⟩
      · rw [e']; exact ⟨k.1, k.2⟩
      · rw [e', k2 e rfl]; exact ⟨rfl, hx'⟩
end Refine.Ogive
