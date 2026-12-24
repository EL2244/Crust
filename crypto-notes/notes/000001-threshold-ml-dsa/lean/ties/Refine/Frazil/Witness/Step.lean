import Refine.Frazil.Statement.StepMet
import Refine.Frazil.Proof.List
import Refine.Frazil.Witness.Party
/-! # A list, a signer and memory on which a first Step passes -/
noncomputable section
namespace Refine.Frazil.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.Frazil.Proof Classical
open frazil.profile (Profile)
open frazil.stock (Held Ready Mark)
open Proof.Lists (bind_ok pure_ok must_ok drawn_ok step_eq toldOf afterTold)
set_option maxRecDepth 100000

namespace Stepping
/-- Sixty-four zero bytes, and the item 0 of the batch with this digest. -/
def zb : Array U8 64#usize := Array.repeat 64#usize 0#u8
theorem zb_eq : bytes zb.val = List.replicate 64 0 := by decide
def nm : view.Name := ⟨zb, 0#usize⟩
theorem ident_nm : ident nm = (List.replicate 64 0, 0) := by simp [ident, nm, zb_eq]

section
variable (p : Profile) (hp : Listed p)
include hp
def attemptZ : items.Attempt :=
  have := Lists.row_sizes hp
  have := ifTwo_le p 128; have := ifTwo_le p (52 * (p.f.val + 1))
  ⟨filled (bundles p) 0#u32 (by omega), filled 256 0#u64 (by omega), filled (ifTwo p 128) 0#u64 (by omega),
    filled (ifTwo p (52 * (p.f.val + 1))) 0#u32 (by omega)⟩
def kitZ : items.Kit := have := Lists.row_sizes hp; ⟨0#usize, 0#u64, filled (cells p) 0#u8 (by omega)⟩
/-- The kit that an attempt holds in two rounds, with its verdict bits erased. -/
def kitTwo : items.Kit := ⟨0#usize, 0#u64, filled 0 0#u8 (by omega)⟩
def readyZ : Ready := ⟨attemptZ p hp, if Three p then none else some kitTwo, Array.repeat 2#usize zb, filled 1536 0#u16 (by omega), zb, .Listed⟩
def heldZ : Held := have := Lists.row_sizes hp; have := ifTwo_le p (52 * p.n.val)
  ⟨zb, zb, 0#usize, filled 1 (some (readyZ p hp)) (by omega),
    if Three p then filled 1 (some (kitZ p hp, .Listed)) (by omega) else filled 0 (some (kitZ p hp, .Listed)) (by omega),
    filled 1 false (by omega), ⟨filled (ifTwo p (52 * p.n.val)) 0#u32 (by omega)⟩, 0#u32⟩
def listZ (S : U32) : list.List := have := Lists.row_sizes hp
  ⟨nm, filled 1 (nm, nm) (by omega), S, zb, zb, zb, 0#usize, zb, filled (2 + 3 * p.t.val) (Array.repeat 4#usize 0#u64) (by omega),
    alloc.vec.Vec.new U8, alloc.vec.Vec.new _, alloc.vec.Vec.new U64, alloc.vec.Vec.new _, false,
    Array.repeat 4#usize 0#u64, false, alloc.vec.Vec.new _⟩
def stockZ : stock.Stock := filled 1 (heldZ p hp) (by omega)

theorem M₀_bounds : 2 ≤ M₀ p ∧ M₀ p < 2 ^ 31 := by unfold M₀ primes; split <;> decide
theorem fitHeld : FitHeld p (heldZ p hp) := by
  have := Lists.row_sizes hp
  have M := M₀_bounds p hp
  have m0 : (0#u64).val < m₀ p := by simp; omega
  have M1 : (0#u64).val < M₀ p := by simp; omega
  have M2 : (0#u32).val < M₀ p := by simp; omega
  refine ⟨by simp [heldZ]; omega, ⟨by simp [heldZ, filled_val], fun a ha => ?_⟩, ⟨?_, fun k hk => ?_⟩, by simp [heldZ, filled_val], ?_, (if_neg hp.bare.naming).mpr rfl⟩
  · obtain rfl : a = readyZ p hp := by simpa [heldZ, filled_val] using ha
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [readyZ, attemptZ, filled_val]; exact rep (show (0#u32).val < q by decide)
    · simp only [readyZ, attemptZ, filled_val]; exact rep m0
    · simp only [readyZ, attemptZ, filled_val]; exact rep M1
    · simp only [readyZ, attemptZ, filled_val, hp.late]; exact rep M2
    · by_cases h3 : Three p
      · simp [readyZ, h3]
      · simp only [readyZ, if_neg h3, Option.mem_def, Option.some.injEq, exists_eq_left']
        exact ⟨by simp [kitTwo]; omega, by simp [kitTwo]; omega, by simp [kitTwo, filled_val, Sized]⟩
    · simp only [readyZ, filled_val, reduceCtorEq, if_false]; exact rep (show (0#u16).val < 2 ^ 14 by decide)
  · by_cases h3 : Three p <;> simp [heldZ, filled_val, h3]
  · have : k = (kitZ p hp, .Listed) := by by_cases h3 : Three p <;> simp [heldZ, filled_val, h3] at hk; exact hk
    subst this
    exact ⟨by simp [kitZ]; omega, by simp [kitZ]; omega, by simp only [kitZ, filled_val]; exact rep (show (0#u8).val < 2 ^ deg p by simp)⟩
  · simp only [heldZ, filled_val]; exact rep M2

theorem held_zero : Store.held [heldZ p hp] (List.replicate 64 0) = some (heldZ p hp) := by
  have : (List.replicate 64 0 : Common.Bytes) <+: bytes (heldZ p hp).digest.val := by rw [show (heldZ p hp).digest = zb from rfl, zb_eq]
  simp only [Store.held, Store.batch, List.findIdx?_cons, this, decide_true, if_true, Option.bind_some, List.getElem?_cons_zero]
theorem attempt_zero : Store.attempt [heldZ p hp] (List.replicate 64 0, 0) = some (readyZ p hp, heldZ p hp) := by
  simp only [Store.attempt, held_zero, Option.bind_some]
  simp [heldZ, filled_val]
theorem kit_zero (h3 : Three p) : Store.kit [heldZ p hp] (List.replicate 64 0, 0) = some ((kitZ p hp, .Listed), heldZ p hp) := by
  simp only [Store.kit, held_zero, Option.bind_some]
  simp [heldZ, filled_val, h3]
end

/-- The options of a list of some values are some. -/
theorem mapM_isSome {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → (l.mapM f).isSome
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := l) fun x hx => h x (by simp [hx]))
    simp [List.mapM_cons, hb, hc]
theorem padP_isSome (hR : Rich) (pads : List (Tape × Bool)) (h : ∀ t ∈ pads, ∃ k x, t.1 = prf k "frazil/pad" x) : (padP pads).isSome := by
  unfold padP
  rw [Option.isSome_map]
  refine mapM_isSome fun t ht => ?_
  obtain ⟨k, x, e⟩ := h t ht
  rw [Option.isSome_map, e]
  exact ((hR k "frazil/pad" x).1.1 0).2.1
theorem manyBelowM_isSome {m : ℕ} {t : Tape} (h : ∀ i, (belowM m t i).isSome) : ∀ n i, (manyBelowM m t n i).isSome
  | 0, _ => rfl
  | n + 1, i => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h i)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (manyBelowM_isSome h n a.2)
    simp [manyBelowM, ha, hb]
theorem bodyTerms_isSome (hR : Rich) (p : Profile) (hM : 2 ≤ M₀ p ∧ M₀ p < 2 ^ 31) (j S G v labels steps) (pads : List (Tape × Bool))
    (h : ∀ t ∈ pads, ∃ k x, t.1 = prf k "frazil/pad" x) : (bodyTerms p j S G v labels steps pads).isSome := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (mapM_isSome (f := fun t : Tape × Bool =>
    (manyBelowM (M₀ p) t.1 (1 + 52 * (rising G).length) 0).map fun y => (y.1, t.2)) (l := pads) fun t ht => by
      obtain ⟨k, x, e⟩ := h t ht
      rw [Option.isSome_map, e]
      exact manyBelowM_isSome (fun i => ((hR k "frazil/pad" x).1.1 i).2.2 _ hM.1 hM.2) _ _)
  simp [bodyTerms, hr]
theorem pads_prf (s : list.Signer) (o : Opened) (use i : ℕ) : ∀ t ∈ o.pads s use i, ∃ k x, t.1 = prf k "frazil/pad" x := by
  intro t ht
  simp only [Opened.pads, List.mem_map] at ht
  obtain ⟨l, -, rfl⟩ := ht
  exact ⟨_, _, rfl⟩
end Stepping

/-- Each step of a chain returns. -/
theorem ex_bind {α β : Type} {x : Try α} {f : α → Try β} (a : α) (ha : x = some (.ok a)) (h : ∃ y, f a = some (.ok y)) :
    ∃ y, (x >>= f) = some (.ok y) := by
  obtain ⟨y, hy⟩ := h; exact ⟨y, bind_ok.2 ⟨a, ha, hy⟩⟩

open Stepping in
variable [X : Ext] in
theorem stepMet_holds : StepMet := by
  intro W p row aes hX
  have hz := Lists.row_sizes row
  obtain ⟨sh, k, fit, hk, on, rfl, me⟩ := shares_met W p row 0#usize (by simp; omega)
  obtain ⟨s, -, fs, s1, -, -⟩ := spec_imp_exists (Lists.new_spec hX sh k fit hk on)
  subst s1
  set P := s.share.group.profile with hP
  have S32 : 2 ^ P.t.val - 1 < 2 ^ 32 := (Nat.sub_le _ _).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
  let S : U32 := ⟨BitVec.ofNat 32 (2 ^ P.t.val - 1)⟩
  have hS : S.val = 2 ^ P.t.val - 1 := u32_mk_val _ S32
  let l := listZ P row S
  let st := stockZ P row
  have ol : opened l = ⟨(List.replicate 64 0, 0), [((List.replicate 64 0, 0), (List.replicate 64 0, 0))], S.val, List.replicate 64 0,
      List.replicate 64 0, List.replicate 64 0, 0, List.replicate 64 0, List.replicate (2 + 3 * P.t.val) (elK (Array.repeat 4#usize 0#u64)),
      [], [], [], [], false, elK (Array.repeat 4#usize 0#u64), false, []⟩ := by
    simp [opened, l, listZ, filled_val, ident_nm, zb_eq, elsK, nats, owned]
  have hst : st.val = [heldZ P row] := by simp [st, stockZ, filled_val]
  have fl : FitList P s.share.me.val (opened l) := by
    rw [ol, me]
    refine ⟨by simpa [hS] using signs_first row, by simp, ⟨by simp, by simp, by simp⟩, ⟨by simp, by simp⟩, by split <;> simp, ⟨by simp, by simp⟩, by simp, by simp⟩
  have fst : FitStock P st.val := by
    rw [hst]; exact ⟨by simp, fun h hh => by simp only [List.mem_singleton] at hh; subst hh; exact fitHeld P row⟩
  have cm : Committed st.val (opened l) := by
    intro x hx
    rw [ol] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [Store.attemptMark, hst, attempt_zero, Option.map_some]
    simp [readyZ]
  refine ⟨s, l, st, rfl, fs, fl, fst, cm, by rw [ol]; rfl, by rw [ol], ⟨_, by rw [ol, hst]; exact attempt_zero P row, by
    simp only [IsDigits, readyZ, filled_val, nats, List.map_replicate]; exact (List.ofFn_const _ _).symm⟩, fun reply hr hR hpick => ?_⟩
  -- The step of the specification passes.
  obtain ⟨y, ey⟩ : ∃ y, (opened l).step aes s st.val 1 (bytes reply.val) = some (.ok y) := by
    rw [step_eq]
    refine ex_bind [] (by rw [ol]; simp [toldOf, hr]; rfl) ?_
    -- Pick at the first position.
    obtain ⟨y0, hy0⟩ : ∃ y0, shiftOf (bytes reply.val) (opened l).first 0 = some y0 := by
      unfold shiftOf
      exact ⟨_, dif_pos (hR [] "frazil/shift" _).2.2⟩
    obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 (hpick y0 hy0)
    have hW : (fun k : Fin (6 * 256) => (((nats (readyZ P row).w.val)[k.val]! : ℕ) : ZMod (2 ^ 14))) = 0 := by
      funext k
      have e : ((List.replicate 1536 (0#u16)).map (fun x => x.val))[k.val]! = 0 := by
        rw [List.map_replicate, getElem!_pos _ _ (by simp), List.getElem_replicate]; rfl
      simp only [readyZ, filled_val, nats, e, Nat.cast_zero, Pi.zero_apply]
    let o₀ : Opened := { opened l with shown := if (opened l).steps = 0 then bytes reply.val else (opened l).shown }
    have f0 : o₀.attemptAt 0 = (List.replicate 64 0, 0) ∧ o₀.kitAt 0 = (List.replicate 64 0, 0) ∧ o₀.shown = bytes reply.val ∧
        o₀.first = (opened l).first ∧ o₀.mu = (opened l).mu := by
      simp [o₀, ol, Opened.attemptAt, Opened.kitAt]
    obtain ⟨z, hz⟩ : ∃ z, o₀.pickAt s st.val 0 = some (.ok z) := by
      unfold Opened.pickAt
      refine ex_bind _ (must_ok.2 (by rw [f0.1, hst, attempt_zero])) ?_
      refine ex_bind _ (drawn_ok.2 (by rw [f0.2.2.1, f0.2.2.2.1]; exact hy0)) ?_
      refine ex_bind _ (must_ok.2 (by dsimp only; rw [f0.2.2.2.2, hW]; exact hc0)) ?_
      by_cases h3 : Three P
      · refine ex_bind _ (must_ok.2 (by rw [f0.2.1, hst, kit_zero P row h3]; simp [readyZ, h3]; rfl)) ?_
        exact ⟨_, rfl⟩
      · refine ex_bind _ (must_ok.2 (by simp [readyZ, h3]; rfl)) ?_
        exact ⟨_, rfl⟩
    have hin : o₀.inTurn (Opened.pickAt s st.val) (List.range' (opened l).picks.length 1) = some (.ok (z.1, [] ++ z.2)) := by
      rw [show (opened l).picks.length = 0 by rw [ol]; rfl]
      simp only [Opened.inTurn, List.range', List.foldlM_cons, List.foldlM_nil]
      rw [Proof.Lists.bind_ok]
      refine ⟨_, ?_, rfl⟩
      rw [Proof.Lists.bind_ok]
      exact ⟨z, hz, rfl⟩
    unfold afterTold
    refine ex_bind _ hin ?_
    dsimp only
    generalize eo : (if (opened l).accept = [] ∧ 0 < (if Three P then (opened l).picks.length - (opened l).accept.length else 1) then Opened.tagged s _ else _) = o'
    have same : o'.accept = z.1.accept ∧ o'.positions = z.1.positions := by rw [← eo]; split_ifs <;> exact ⟨rfl, rfl⟩
    clear eo
    by_cases h3 : Three P
    swap
    · -- Two rounds: the terms for the keys of the coin, and one body.
      have g := Proof.Lists.pickAt_grown hz
      have acc : z.1.accept = [] := by
        have := g.accept; rw [show o₀.accept = [] by simp [o₀, ol]] at this; simpa using this.2
      have pos : z.1.positions = o₀.positions := g.positions
      rw [if_neg h3]
      obtain ⟨b, hb⟩ : ∃ b, Opened.bodyTwo s st.val o' = some (.ok b) := by
        unfold Opened.bodyTwo
        have at0 : o'.attemptAt o'.accept.length = (List.replicate 64 0, 0) := by
          rw [same.1, acc]; simp only [Opened.attemptAt, same.2, pos]; exact f0.1
        refine ex_bind _ (must_ok.2 (by rw [at0, hst, attempt_zero])) ?_
        obtain ⟨tm, htm⟩ := Option.isSome_iff_exists.1 (bodyTerms_isSome hR P (M₀_bounds P row) _ _ _ _ _ _ _ (pads_prf _ _ _ _))
        refine ex_bind _ (drawn_ok.2 htm) ?_
        exact ⟨_, rfl⟩
      refine ex_bind (_, [] ++ b.2) (by
        simp only [Opened.inTurn, List.range, List.range.loop, List.foldlM_cons, List.foldlM_nil]
        rw [Proof.Lists.bind_ok]
        exact ⟨_, by rw [Proof.Lists.bind_ok]; exact ⟨b, hb, rfl⟩, rfl⟩) ?_
      exact ⟨_, rfl⟩
    rw [if_pos h3]
    refine ex_bind _ (by rfl) ?_
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (by
      unfold Opened.masks
      rw [Option.isSome_map]
      exact mapM_isSome fun n _ => by
        rw [Option.isSome_map]
        exact padP_isSome hR _ (pads_prf _ _ _ _) :
      (Opened.masks s o' (opened l).picks.length 1).isSome)
    refine ex_bind _ (drawn_ok.2 hx) ?_
    exact ⟨_, rfl⟩
  refine spec_mono (steps_holds aes hX s fs l st 1#usize reply (alloc.vec.Vec.new U8) fl fst cm (by decide) (by simp) _ ey) ?_
  rintro ⟨r, l', st', out⟩ h
  obtain ⟨-, -, -, k4, -, -, -, -, -, -, -, -, -, -, len, -⟩ := keeps_holds aes s st.val (opened l) 1 (bytes reply.val) y fl ey
  rcases r with ⟨⟩ | e
  · obtain ⟨h1, -, h3', -⟩ := h
    refine ⟨rfl, ?_, by rw [h3', k4, ol]; rfl⟩
    have e := congrArg List.length h1
    simp only [bytes_length, List.length_append] at e
    rw [e, len row, ol]
    simp [hP]
  · exact h.elim

end Refine.Frazil.Witness
