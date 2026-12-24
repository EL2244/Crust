import Refine.GlazeEngine.Proof.Box
import Refine.MoulinUnaided.Witness.Programs
/-! # An engine that makes no test, in the text and in the code -/
noncomputable section
namespace Refine.GlazeEngine.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open _root_.Glaze.Game.OnEngine (Request)
open Refine.MoulinUnaided.Prog (wordOf wordOf_val)
attribute [local irreducible] shown held
variable (r : Request)

/-- Place 0 holds 1 in each of n slots, and the other places hold 0. -/
def part (n j : ℕ) : List Fp := .replicate n (if j = 0 then 1 else 0)
/-- The products decode to 1 where they open, and to 0 where they are handed. -/
def decoded : List Fp := (List.range (16384 * r.pairs.length)).map fun i => if i ∈ shown r then 1 else 0
def blank : Bytes := .replicate ((16384 * r.pairs.length + 7) / 8) 0
/-- The engine at place j. -/
def text (j : ℕ) : Engine Unit Unit where
  fields
    | .multiply, n => [plain (.products (shown r).length ((List.range n).map fun j => (held r j n).length)) [⟨16384 * r.pairs.length, 1, 2⟩] .signers .signers]
    | _, _ => []
  upload _ _ _ _ := ((), [], part (16384 * cts r) j)
  jointKey _ _ _ _ _ := ((), [])
  multiply _ _ _ _ _ := .ok ((), [blank r], part (16384 * r.pairs.length) j)
  projected _ _ _ := .ok ()
  commit _ _ _ _ := .ok ((), [])
  respond _ _ _ _ := .ok ((), [])
  check _ _ _ := .ok ()
  slots _ _ := decoded r
  shown := shown r
  held := held r
def vecOf {α : Type} (l : List α) : alloc.vec.Vec α := if h : l.length ≤ Usize.max then .from l h else .new _
theorem vecOf_val {α : Type} {l : List α} (h : l.length ≤ 2 ^ 31) : (vecOf l).val = l := by
  rw [vecOf, dif_pos (by have := usize_big; omega)]; simp
def sizeOf' (n : ℕ) : Usize := if h : n ≤ Usize.max then .ofNatCore n (by scalar_tac) else 0#usize
theorem sizeOf_val {n : ℕ} (h : n ≤ 2 ^ 31) : (sizeOf' n).val = n := by rw [sizeOf', dif_pos (by have := usize_big; omega)]; simp
theorem words_hold {l : List Fp} (h : l.length ≤ 2 ^ 31) : Holding (vecOf (l.map wordOf)).val l := by
  rw [vecOf_val (by simpa using h), Holding, nats, List.map_map]; exact List.map_congr_left fun x _ => wordOf_val x
def productsField (n : ℕ) : wire.Field := let v := vecOf [⟨sizeOf' (16384 * r.pairs.length), 1#u32, 2#u64⟩]
  ⟨.Products, v, v, .Signers, .Signers, sizeOf' (shown r).length, vecOf ((List.range n).map fun j => sizeOf' (held r j n).length)⟩
def engineOf : engine.Engine ℕ where
  sealedSealedInst := ⟨⟩
  fields s _ n := ok (vecOf (match s with | .Multiply => [productsField r n.val] | _ => []))
  upload _ s _ := ok (s.place.val, .new _, vecOf ((part (16384 * cts r) s.place.val).map wordOf))
  joint_key j _ _ _ _ := ok (.new _, j)
  multiply j _ _ _ _ _ := ok (.Ok (vecOf [vecOf (List.replicate ((16384 * r.pairs.length + 7) / 8) 0#u8)],
    vecOf ((part (16384 * r.pairs.length) j).map wordOf)), j)
  slots _ _ := ok (vecOf ((decoded r).map wordOf))
  projected j _ _ := ok (.Ok (), j)
  commit j _ _ _ _ := ok (.Ok (.new _), j)
  respond j _ _ _ := ok (.Ok (.new _), j)
  check _ _ _ _ := ok (.Ok ())
variable {r}
theorem fine (fits : Fits r) {ps : Parties} {n j} (hs : ps.signers.length = n) (s) : ∀ f ∈ (text r j).fields s n, f.Fine ps := by
  have := fits.2.2.2
  cases s <;> simp only [text, List.mem_singleton, List.not_mem_nil, false_imp_iff, implies_true]
  rintro _ rfl
  refine ⟨by simp [plain], by simp [plain], by simp [plain, Form.Sane]; omega, fun _ => rfl, fun o l e => ?_⟩
  cases e
  refine ⟨rfl, by simp [hs], fun x hx => ?_, _, rfl, by simp [Form.summed]⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · have := shown_le (r := r); omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; have := held_le (r := r) j n; omega
theorem plainBox [X : glaze_engine.Ext] {L} (fits : Fits r) (hL : MoulinUnaided.Prog.LayoutIs L (cts r) r.pairs (Prog.shownAt r)) (σ : Seat)
    (few : σ.signers.length ≤ 128) : ∃ B : Box (engineOf r) L (text r σ.place) σ, (∀ c, B.Ready c) ∧ ∀ p w, B.Weighed p w := by
  have c1 := fits.2.2.1; have c2 := fits.2.2.2; have sh := shown_le (r := r)
  refine ⟨{
    nf := 16384 * cts r, np := 16384 * r.pairs.length, Is := fun _ e _ => e = σ.place, Ready := fun _ => True
    Pad := fun p l => Ring.Residues p .Q2 16384 (Engine.padOf l), Weighed := fun _ _ => True
    fields := fun s n ps hn hs _ => (spec_ok _).2 ?_, shape := fun s => ?_
    places := ⟨Nat.mul_pos (by norm_num) fits.pairs_pos, by omega, List.cons_ne_nil _ _, shown_rises hL, fun _ => shown_lt hL, fun _ _ _ => held_lt⟩
    products := products_at hL
    shown := fun i lo hi => spec_mono (MoulinUnaided.Prog.shown_spec hL (by omega)) fun b hb => hb.trans (mem_shown lo).symm
    held := fun i n hn => spec_mono (MoulinUnaided.Prog.held_spec hL hn) fun r h => ⟨⟨h.1.1, h.1.2.trans (held_back _ _)⟩,
      fun x hx => by have := h.2 x hx; omega⟩
    slots := fun n x b f _ _ _ _ _ => (spec_ok _).2 ⟨words_hold (by simp [decoded]; omega), by
      rw [vecOf_val (by simp [decoded]; omega)]; simp [decoded]⟩
    zero := Engine.pads.1, add := fun p l s a t ps neg hp hs => Engine.pads.2 p l s _ neg hp hs
    shed := fun p => ?_
    upload := fun c s d f _ _ e _ => (spec_ok _).2 ?_
    jointKey := fun e s _ _ _ _ _ _ _ h _ _ _ => (spec_ok _).2 ⟨h, rfl⟩
    multiply := fun e s _ _ _ _ _ _ _ h _ _ _ => (spec_ok _).2 ?_
    projected := fun e s _ _ _ h _ => (spec_ok _).2 h
    commit := fun e s _ _ _ _ _ _ h _ _ _ => (spec_ok _).2 ⟨h, rfl⟩
    respond := fun e s _ _ _ _ h _ => (spec_ok _).2 ⟨h, rfl⟩
    check := fun _ _ _ _ _ _ _ _ _ => (spec_ok _).2 trivial
    sizes := ⟨fun f => ⟨rfl, by simp [text, part]⟩, fun _ _ _ _ _ => rfl, fun e s l i t f o _ h => ?_,
      fun _ _ _ _ o h => by cases h; rfl, fun _ _ _ _ o h => by cases h; rfl⟩ }, fun _ => trivial, fun _ _ => trivial⟩
  · cases s
    case Multiply =>
      rw [vecOf_val (by simp)]
      refine ⟨?_, by simp [stepOf, text], fine (j := σ.place) fits hs _, by simp [productsField]⟩
      simp only [stepOf, text, List.map, fieldOf, productsField, plain, formsOf, formOf, sideOf,
        vecOf_val (l := [_]) (by simp), sizeOf_val (n := 16384 * r.pairs.length) (by omega), sizeOf_val (n := (shown r).length) (by omega)]
      rw [vecOf_val (by simp; omega), nats, List.map_map, Function.comp_def,
        List.map_congr_left (g := fun j => (held r j n).length) fun j _ => sizeOf_val (by have := held_le (r := r) j n; omega)]
      rfl
    all_goals rw [vecOf_val (by simp)]; exact ⟨rfl, by simp [stepOf, text], nofun, nofun⟩
  · cases s
    case multiply =>
      refine ⟨by simp [text], fun i f e => ?_⟩
      rcases i with _ | i <;> cases e
      exact ⟨rfl, rfl, by rw [if_pos ⟨rfl, rfl⟩]; exact ⟨rfl, 1, rfl⟩⟩
    all_goals exact ⟨by simp [text], fun _ _ e => by simp [text] at e⟩
  · have e : ∃ q, program.Program.shed p = ok q := ⟨_, by rw [program.Program.shed, secret_new, bind_tc_ok]⟩
    obtain ⟨q, e⟩ := e
    exact e ▸ (spec_ok _).2 fun _ _ => trivial
  · subst e
    exact ⟨rfl, rfl, words_hold (by simp [part]; omega)⟩
  · subst h
    refine ⟨rfl, ?_, words_hold (by simp [part]; omega)⟩
    rw [vecOf_val (by simp), owned, List.map_singleton, vecOf_val (by simp; omega)]
    simp [bytes, byte, text, blank]
  · cases h
    exact ⟨by simp [text, plain, Form.len, len, blank], by simp [part]⟩
end Refine.GlazeEngine.Witness
