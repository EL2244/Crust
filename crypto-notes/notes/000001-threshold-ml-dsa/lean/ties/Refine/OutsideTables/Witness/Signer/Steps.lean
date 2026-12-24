import Refine.OutsideTables.Proof.Signer.Fit
import Refine.OutsideTables.Witness.Desk
/-! # Signers with one open list, and entries that pass -/
noncomputable section
namespace Refine.OutsideTables.Proof.Listed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.list (Lasting Attempt Step)
open outside_tables.signer (Signer Approval Held)
open Common (Bytes)
open Refine.Frazil (Rich Try must drawn chunk)
open Refine.Frazil.Witness (filled filled_val)
open Refine.OutsideTables.Desk.Witness (both_zero vec_bytes pick_zero noPick zb)

/-! ## Calls that pass -/
def Passes {α : Type} (x : Try α) : Prop := ∃ y, x.run = some (.ok y)
section
variable {α β : Type} {f : α → Try β}
theorem pass_must {e} {x : Option α} {a} (h : x = some a) (k : Passes (f a)) : Passes (must e x >>= f) := by subst h; exact k
theorem pass_drawn {x : Option α} (h : x.isSome) (k : ∀ a, Passes (f a)) : Passes (drawn x >>= f) := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h; exact k a
theorem pass_need {c : Prop} {e} {g : Unit → Try β} (h : c) (k : Passes (g ())) : Passes ((need c e : Try Unit) >>= g) := by
  simp only [need, if_pos h]; exact k
theorem pass_pure (a : α) : Passes (pure a) := ⟨a, rfl⟩
theorem pass_map (g : α → β) {x : Try α} (h : Passes x) : Passes (g <$> x) := let ⟨y, e⟩ := h; ⟨g y, by rw [Sign.run_map, e]; rfl⟩
end
/-- A message of one entry on the only list. -/
theorem sign_one {s : Lasting} {m : Memory} {o} (e : m.lists = [o]) (l : o.coin.short.length = 10) (kind i : Fin 256) (k : 1 ≤ kind.val ∧ kind.val ≤ 7) {told : Bytes}
    (t : told.length = toldBytes s.record.profile kind.val) {y} (h : (Memory.onList s o kind.val i.val told).run = some (.ok y)) :
    m.sign s none (kind :: o.coin.short ++ i :: told) = some (.ok y.2, Memory.sweep (let m' := { m with lists := [y.1] }
      if kind.val = 7 then m'.close 0 16 else if kind.val = 6 ∧ (told.getD 0 0).val = 1 then m'.close 0 (i.val + 1) else m')) := by
  generalize hb : kind :: o.coin.short ++ i :: told = b
  have b0 : b.getD 0 0 = kind := by rw [← hb]; rfl
  have b11 : b.getD 11 0 = i := by rw [← hb]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, l]
  have b12 : b.getD 12 0 = told.getD 0 0 := by rw [← hb]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, l]
  have lb : b.length = 12 + told.length := by rw [← hb]; simp [l]; omega
  have p1 : piece b 1 10 = o.coin.short := by rw [← hb, piece]; simp [← l]
  have p2 : piece b 12 told.length = told := by
    rw [← hb, piece, show kind :: o.coin.short ++ i :: told = (kind :: o.coin.short ++ [i]) ++ told by simp, List.drop_left' (by simp [l]), List.take_length]
  have ne : kind ≠ 0 := fun c => by rw [c] at k; simp at k
  rw [Memory.sign, Sign.entries_cons _ _ (by rw [← hb]; simp), Memory.entry]
  simp only [b0, b11, b12, p1, e, ← t, lb, Nat.add_sub_cancel_left, p2, List.zipIdx_cons, List.zipIdx_nil, List.find?_cons, decide_true, need, le_refl, if_true]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  change (Option.bind (Option.map _ (Memory.onList s o kind.val i.val told).run) _).map _ = _
  rw [h]
  simp only [Option.map_some, Option.bind_some, ← lb, List.drop_length, Pass.after, b0, if_neg ne, List.set_cons_zero]
  rfl

/-! ## Values for any sums -/
theorem has_some (W : Words64) (l : Lens) (h : l.1 < 2 ^ 10 ∧ l.2 < 2 ^ 10) (v : Vals) : ∃ x, Has l x v := by
  obtain ⟨b, hb⟩ := vec_bytes (valBytes l v) (by rw [valBytes_len, valLen]; omega)
  obtain ⟨a, ha⟩ := some_lens W (l := l) (by omega) (by omega)
  obtain ⟨r, -, hr⟩ := spec_imp_exists (take_spec W (by omega) (by omega) b.deref a ha)
  obtain ⟨w, hw, e⟩ := read_written l v
  rw [deref_val, hb, show readVals _ _ = some w from hw] at hr
  rcases r with x | x
  exacts [⟨x, Has.congr hr e.1 e.2⟩, hr.elim]
def it (kind i : ℕ) : Item := ⟨List.replicate 64 0, kind, i⟩
def nm (kind : U8) (i : Usize) : view.Name := ⟨Array.repeat 64#usize 0#u8, kind, i⟩
theorem item_nm (kind : U8) (i : Usize) : item (nm kind i) = it kind.val i.val := by simp only [item, nm, it, zb]
theorem short_it (kind i) : (it kind i).short.length = 10 := by simp [it, Item.short]
/-- Position i, with the attempt and the kit of this index. -/
def place (i : ℕ) (a : Attempt) (step : Step) : Place :=
  { attempt := it 0 i, kit := it 1 i, turns := (0, 0), took := a, step, pick := if step = .Listed then none else some noPick }
def opened (S : ℕ) (sealed : Bytes) (seeds : Option Bytes) (places : List Place) : Opened :=
  ⟨it 2 0, 0, sealed, S, List.replicate 64 0, List.replicate 64 0, seeds, places⟩
theorem attempt_met {p : Profile} (hp : Row p) (shown : Bytes) (l : shown.length = 64 * keepers p) : ∃ a, FitAttempt p a ∧ bytes a.shown.val = shown := by
  have := sizes hp
  obtain ⟨v, hv⟩ := vec_bytes shown (by omega)
  exact ⟨⟨filled 1536 0#u16 (by omega), Array.repeat 64#usize 0#u8, v⟩, ⟨⟨by rw [filled_val, List.length_replicate], fun x hx => by
    rw [filled_val] at hx; rw [List.eq_of_mem_replicate hx]; decide⟩, by rw [← bytes_length, hv, l]⟩, hv⟩
variable (W : Words64) (R : Rich) {s : Lasting} (f : FitLasting s)
include W R f
theorem place_met (i : Usize) (a : Attempt) (step : Step) : ∃ x, IsPlace s x (place i.val a step) := by
  have := sizes f.record.row
  obtain ⟨pk, -, hk⟩ := pick_zero
  obtain ⟨z, hz⟩ := both_zero (0, 0) (by simp)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (show (wiresOf s (place i.val a step)).isSome from Wet.shares R ..)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (show (productsOf s (place i.val a step)).isSome from Wet.shares R ..)
  obtain ⟨x, hx⟩ := has_some W (wireLens s.record.profile) (by simp only [wireLens]; omega) u
  obtain ⟨y, hy⟩ := has_some W (productLens s.record.profile) (by simp only [productLens]; omega) v
  refine ⟨⟨Array.make 2#usize [nm 0#u8 i, nm 1#u8 i], Array.make 2#usize [0#usize, 0#usize], a, step, none, if step = .Listed then none else some pk.pick,
    Array.repeat 64#usize 0#u8, Array.make 2#usize [if step = .Masked ∨ step = .Opened then x else z, if step = .Opened then y else z]⟩,
    ⟨by simp [Array.make, item_nm, place], rfl⟩, ⟨rfl, rfl, rfl, zb⟩, ?_, _, _, rfl, ?_, ?_⟩
  · simp only [place]; split
    exacts [.none, .some hk]
  · simp only [place]; split
    exacts [⟨u, hu, hx⟩, hz]
  · simp only [place]; split
    exacts [⟨v, hv, hy⟩, hz]
/-- A signer holds a batch of two attempts with no free item, and a list on one position or on two. -/
theorem state_met {S : U64} (hS : Admitted s.record.profile S.val) (sealed : Bytes) (ls : sealed.length = 64 * keepers s.record.profile) (seeds : Option Bytes)
    (l : ∀ x ∈ seeds, x.length < 2 ^ 20) {a} (fa : FitAttempt s.record.profile a) (step : Step) (two : Bool) :
    ∃ G h, G.s = s ∧ Is G { stock := [h], lists := [opened S.val sealed seeds (place 0 a step :: if two then [place 1 a .Listed] else [])] } ∧
      ridOf h = List.replicate 64 0 ∧ h.attempts.val = [none, none] ∧ count h.order 0 = 2 := by
  have hp := f.record.row
  have z := sizes hp
  obtain ⟨κ, hκ⟩ : ∃ κ : Usize, κ.val = 2 * slots s.record.profile := ⟨.ofNat (2 * slots s.record.profile) (by scalar_tac), by simp⟩
  let o : Order := ⟨Array.make 3#usize [2#usize, κ, 1#usize], false, 0#usize, S⟩
  have n : count o 0 = 2 ∧ count o 1 = 2 * slots s.record.profile ∧ count o 2 = 1 := ⟨rfl, hκ, rfl⟩
  let h : Held := ⟨Array.repeat 64#usize 0#u8, o, filled 2 none (by omega), filled (2 * slots s.record.profile) false (by omega), filled 1 none (by omega)⟩
  obtain ⟨x0, h0⟩ := place_met W R f 0#usize a step
  obtain ⟨x1, h1⟩ := place_met W R f 1#usize a .Listed
  obtain ⟨cm, hc⟩ := vec_bytes sealed (by omega)
  obtain ⟨sg, -, hs⟩ := spec_imp_exists (numbers_spec W hp S)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (show (keyAt s S.val).isSome from Wet.keyed R ..)
  obtain ⟨k, -, hk⟩ := spec_imp_exists (keyed_spec W hp s.layer.val.deref s.me (by rw [deref_val]; exact f.layer) s.record.kid S (y := v)
    (by rw [keysOf, deref_val]; exact hv))
  obtain ⟨sd, hd⟩ : ∃ sd : Option (alloc.vec.Vec U8), sd.map (bytes ·.val) = seeds := by
    rcases seeds with _ | x
    exacts [⟨none, rfl⟩, let ⟨u, e⟩ := vec_bytes x (l x rfl); ⟨some u, congrArg some e⟩]
  let ps : alloc.vec.Vec list.Position := .from (x0 :: if two then [x1] else []) (by have := @usize_big; split <;> simp <;> omega)
  have fp : ∀ i < 2, ∀ step, FitPlace s.record.profile (place i a step) := fun i hi step =>
    ⟨by simp only [place, it]; omega, fa, by simp only [place]; split <;> simp [*]⟩
  have eh : ridOf h = List.replicate 64 0 := zb
  have m0 : 0 < s.record.profile.m.val := by omega
  refine ⟨⟨s, none, .new _, none, filled 1 h (by omega), filled 1 ⟨nm 2#u8 0#usize, 0#usize, cm, sg, Array.repeat 64#usize 0#u8, Array.repeat 64#usize 0#u8, sd, k, ps⟩
    (by omega)⟩, h, rfl, ⟨f, ⟨⟨rfl, rfl⟩, rfl, by simp [filled_val], ?_⟩, by simp, ⟨by simp, ?_⟩, ?_, ?_, ?_⟩, eh, by simp [h, filled_val], rfl⟩
  · rw [filled_val]
    refine .cons ⟨⟨item_nm .., rfl, hc⟩, ⟨hs, zb, zb, hd⟩, ⟨v, hv, hk⟩, ?_⟩ .nil
    simp only [ps, alloc.vec.Vec.from_val, opened]
    cases two
    exacts [.cons h0 .nil, .cons h0 (.cons h1 .nil)]
  · rintro _ ⟨⟩
    · exact ⟨⟨by show count o 0 ≤ _; omega, by show count o 1 ≤ _; omega, by show count o 2 ≤ _; omega, by show 0 < count o 0 + _; omega,
        n.2.1 ▸ Dvd.intro_left _ rfl, m0, hS⟩, by simp [h, filled_val, n], by simp [h, filled_val]⟩
    · contradiction
  · rintro _ ⟨⟩
    · refine ⟨⟨⟨by simp [opened, it], m0, ls⟩, ?_⟩, rfl, ?_⟩ <;> cases two <;> simp [opened, fp] <;> simp [place, it]
    · contradiction
  · cases two <;> simp [Opened.items, opened, place, it]
  · rintro _ ⟨⟩
    · cases two <;> simp [Opened.items, opened, place, it, eh, Free, h, filled_val, n, List.getElem?_replicate] <;> omega
    · contradiction

end Refine.OutsideTables.Proof.Listed
