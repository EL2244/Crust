import Refine.Frazil.Proof.Coordinator
import Refine.Frazil.Witness.Keys
/-! # Coordinators that meet the premises -/
noncomputable section
namespace Refine.Frazil.Desk.Witness
open Refine.Frazil.Desk.Proof Refine.Frazil.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
variable [X : Ext]

omit X in
theorem zeros {ty : UScalarTy} (n : ℕ) (z : UScalar ty) (hz : z.val = 0) (h : n < 2 ^ 20) {m : ℕ} :
    nats (filled n z h).val = List.ofFn fun i => ((0 : Fin n → ZMod m) i).val := by
  simp [filled_val, nats, hz, List.ofFn_const]
omit X in
/-- Tables of zeros in two rounds. -/
theorem left_met {p : Profile} (hp : Listed p) : ∃ l : Option garble.Left,
    if Three p then l.map tablesOf = none else ∃ L ∈ l.map tablesOf, FitTables p L := by
  by_cases c : Three p
  · exact ⟨none, by simp [c]⟩
  have := hp.sizes
  have := InTwo.bytes ⟨hp, c⟩
  have lt : garblers p 0 0 < 2 ^ p.n.val := garblers_lt hp.toLoose ..
  have : 2 ^ p.n.val ≤ 2 ^ 25 := Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨some ⟨.ofNat (garblers p 0 0) (by scalar_tac), filled (p.f.val + 1) (filled (garbledBytes p) 0#u8 (by omega)) (by omega),
    filled (rowBytes p) 0#u8 (by omega)⟩, ?_⟩
  rw [if_neg c]
  exact ⟨_, rfl, lt, (garblers_facts hp.served 0 0).2.1, by simp [tablesOf, filled_val, hp.late], by simp [tablesOf, filled_val, bytes],
    by simp [tablesOf, filled_val, bytes]⟩

theorem met_holds : Met := fun aes hX g hg => by
  have hp := hg.row
  have hpl := hp.toLoose
  have := hp.sizes
  let s : Schedule := ⟨1#usize, 1#usize, 1#usize, 1#usize⟩
  obtain ⟨r, -, hr⟩ := spec_imp_exists ((fields_holds aes hX).1 g ⟨g.profile.n, g.profile.f, g.holders, .Aes, g.profile.slots⟩ s hg)
  rcases r with c | e
  swap
  · exact absurd ⟨⟨rfl, rfl, rfl⟩, by simp [Suits, s], hp.bare.1⟩ hr.2
  obtain ⟨h, rfl, -⟩ := hr
  have small : Small (fresh s c.group.profile.n.val) := by simp [Small, fresh]
  refine ⟨⟨c, s, h, small, rfl⟩, ?_⟩
  obtain ⟨l, hl⟩ := left_met hp
  let x : view.Name := ⟨Array.repeat 64#usize 0#u8, 0#usize⟩
  let k : coordinator.Kept := ⟨filled 1280 0#u32 (by omega), filled 1536 0#u16 (by omega), Array.repeat 64#usize 0#u8, l⟩
  let y : Held := ⟨0, 0, bytes k.d.val, l.map tablesOf⟩
  have hk : IsHeld k y := ⟨zeros 1280 0#u32 rfl (by omega), zeros 1536 0#u16 rfl (by omega), rfl, rfl⟩
  let v := filled 1 x (by omega)
  let b : Board := { fresh s c.group.profile.n.val with
    batches := [⟨(ident x).1, [some y], 3⟩], attempts := [ident x], kits := [ident x], coins := [ident x] }
  have hb : At { c with batches := filled 1 ⟨x.batch, filled 1 (some k) (by omega), 3#usize⟩ (by omega), free := Array.repeat 3#usize v } b := by
    obtain ⟨p1, p2, -, p4⟩ := h.plain
    refine ⟨h.fixed, ⟨p1, p2, by simp [b, v, idents, filled_val, List.replicate], p4⟩, h.form, ?_, h.run,
      { h.fit with batches := ?_ }⟩
    · rw [filled_val]
      exact .cons ⟨rfl, by rw [filled_val]; exact .cons (.some hk) .nil, rfl⟩ .nil
    · intro t ht
      obtain rfl := List.mem_singleton.1 ht
      refine ⟨by simp, fun z hz => ?_⟩
      obtain rfl := Option.some.inj (List.mem_singleton.1 hz)
      exact hl
  have lt : arc c.group.profile 0 c.group.profile.t.val < 2 ^ c.group.profile.n.val := arc_lt ..
  have : 2 ^ c.group.profile.n.val ≤ 2 ^ 25 := Nat.pow_le_pow_right two_pos (by omega)
  set S := arc c.group.profile 0 c.group.profile.t.val with hS
  let b₀ : Board := { b with task := some (S, Board.muOf c.group [] []) }
  let d := withForm c.group.profile (listDigest c.group S (Board.muOf c.group [] []) (ident x) [(y.d, ident x)]) false
  let f : Live := ⟨ident x, [(ident x, ident x)], d, d, [], [], [], 0, 0, 0, false, []⟩
  let z := (b₀.taken c.group 1).send c.group S (listEntry c.group.profile S (ident x) f.positions)
  have kept : b₀.kept (ident x) = some y := by simp [Board.kept, b₀, b, ident, x]
  have zip : (b₀.attempts.zip (if Three c.group.profile then b₀.kits else b₀.attempts)).take b₀.schedule.length.val = f.positions := by
    simp [b₀, b, f, fresh, s]
  refine ⟨_, b, S, z.1, { z.2 with run := some f, counts := { b₀.counts with lists := 1 } },
    Board.close c.group { z.2 with counts := { b₀.counts with lists := 1 } } f, hb, by simp [Small, fresh, b],
    ⟨by simp [Board.unspent, b, fresh], by simp [Board.unspent, b, fresh], by simp [Board.unspent, b, fresh, Board.kept, ident, x],
      by show if _ then 0 = 0 else 0 < _; split <;> omega⟩, rfl, by omega, ?_, ?_, ?_, fun a sz f' hf u hu pick => ?_⟩
  · unfold Board.begin
    rw [if_neg (by simp), if_pos ⟨lt, length_arc (by omega) (by omega) 0, fun c => absurd c hp.loose, .inl (namedSet_zero hp.bare.naming)⟩]
    show b₀.resume c.group = _
    unfold Board.resume
    simp only [show b₀.task = some _ from rfl, show b₀.run = none from rfl, zip, show b₀.coins.head? = some (ident x) from rfl,
      show f.positions = [(ident x, ident x)] from rfl, List.mapM_cons, List.mapM_nil, kept]
    rfl
  · refine ⟨by simp [b₀, b, fresh], by simp [z, Board.send, Board.taken, b₀, b]; split_ifs <;> simp, by simp [z, Board.send, Board.taken, b₀, b], ?_⟩
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 ho
    simp [Board.taken, b₀, b, fresh, unpaid]
  · refine (if_neg (show ¬ f.Cuts from fun k => nomatch k.1)).trans ?_
    show (Board.reads _ _ S _ f []).bind _ = _
    unfold Board.reads
    dsimp only
    rw [if_pos fun k => by have := k.1; simp at this; omega]
    rfl
  · cases Option.some.inj hf
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 pick
    let b₁ : Board := { z.2 with run := none, counts := { b₀.counts with lists := 1 } }
    have one : b₁.pickAt c.group (Board.muOf c.group [] []) { f with shown := xorAt a 0 64 } 0 = some (some w) := by
      show (b₁.kept (ident x)).elim (some none) (fun h => (shiftOf (xorAt a 0 64) f.first 0).map (chosen _ _ h.w)) = _
      rw [show b₁.kept _ = some y from kept, Option.elim_some, Option.mem_def.1 hu, Option.map_some, hw]
    have all : (List.range' 0 1).mapM (b₁.pickAt c.group (Board.muOf c.group [] []) { f with shown := xorAt a 0 64 }) = some [some w] := by
      simp only [List.range', List.mapM_cons, List.mapM_nil]
      exact (congrArg (· >>= _) one).trans rfl
    show ∃ _ _, (if f.Cuts then _ else (Board.reads _ b₁ S _ f a).bind _) = _
    rw [if_neg (show ¬ f.Cuts from fun k => nomatch k.1)]
    rw [Board.reads, if_neg (not_not.2 (show Sizes a _ (f.answerBytes c.group.profile) from sz)), if_pos rfl, Option.bind_some]
    show ∃ _ _, Board.steps _ b₁ S _ { f with shown := xorAt a 0 64 } _ = _
    rw [Board.steps]
    exact ⟨_, _, (congrArg (· >>= _) all).trans (by rw [Option.bind_eq_bind, Option.bind_some]; exact if_neg (by simp [f]))⟩

end Refine.Frazil.Desk.Witness
