import Refine.Nunatak.Proof.Adder
import Refine.Mldsa.Proof.Keccak
import Rust.Std.Bytes
/-! # The premises on the adder can be met -/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Adder
open nunatak.adder (Side Planes Draw)

/-- For all indices, values exist that meet the premise Inputs. A run of the model reads a seed at the dealt slots and the masks of
the steps alone, so the zeros that seedA and seedB hold elsewhere change nothing. -/
structure Adders : Prop where
  inputs : ∀ side words iA iB iC, 0 < words → words < 2 ^ 20 → ∃ ia ib r d m, Inputs side words iA iB iC ia ib r d m
  unread : ∀ side iA iB iC (sA sA' sB sB' : Seed (shape side).n), (∀ l, Dealt (shape side) l → sA l = sA' l) →
    (∀ i : Fin _, 3 ≤ i.val → i.val < (shape side).b → sA (.mask i) = sA' (.mask i) ∧ sB (.mask i) = sB' (.mask i)) →
    run (shape side) iA iB iC sA sB = run (shape side) iA iB iC sA' sB'

theorem sliced (n words : ℕ) (v : ℕ → ℕ) (hn : n ≤ 32) (hw : words < 2 ^ 20) : ∃ P, Sliced P n words v := by
  have lt (c) : v c % 2 ^ n < 2 ^ 32 := (Nat.mod_lt _ (Nat.two_pow_pos n)).trans_le (Nat.pow_le_pow_right (by norm_num) hn)
  have l : ((List.range (64 * words)).map fun c => v c % 2 ^ n).length = 64 * words := by simp
  obtain ⟨x, -, hx⟩ := spec_imp_exists (words_spec .U32 ((List.range (64 * words)).map fun c => v c % 2 ^ n)
    (by rw [l]; scalar_tac) fun y hy => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy; exact lt c)
  have lx : x.val.length = 64 * words := by rw [← nats_length, hx, l]
  let w : Usize := .ofNatCore n (by scalar_tac)
  obtain ⟨P, -, s, h⟩ := spec_imp_exists (adds.slice x.slice w words lx hw hn)
  refine ⟨P, sliced_mod ⟨s, fun p hp c hc => (h p hp c hc).trans ?_⟩⟩
  have := congrArg (·[c]!) hx
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
    Option.getD_some, List.getElem?_eq_getElem (lx ▸ hc)] at this
  congr 1
  show (x.val[c]!).val = _
  rw [getElem!_pos _ _ (lx ▸ hc)]; exact this

/-- Two evaluators that agree on all that the steps read. -/
structure Alike {n : ℕ} (b : ℕ) (L L' : Local n) : Prop where
  one : L.one = L'.one
  a : L.a = L'.a
  first : ∀ j, L.half (.first j) = L'.half (.first j)
  step : ∀ p, 3 ≤ p → p < b → maskAt L.half p = maskAt L'.half p ∧ prodAt L.half p = prodAt L'.half p
theorem alike_shares {S : Shape} (hw : S.w = 3) (r : ℕ → Bit) {L₁ L₂ L₁' L₂' : Local S.n} (h₁ : Alike S.b L₁ L₁')
    (h₂ : Alike S.b L₂ L₂') (p : ℕ) : shares S r L₁ L₂ p = shares S r L₁' L₂' p := by
  have d {L L' : Local S.n} (h : Alike S.b L L') : L.firstDigit r S.w = L'.firstDigit r S.w := by
    simp only [Local.firstDigit, h.a, h.first]
  induction p with
  | zero => simp only [shares, d h₁, d h₂]
  | succ p ih =>
    simp only [shares, d h₁, d h₂, ih]
    split_ifs with x y
    · rfl
    · simp only [Local.step, h₁.a, h₂.a, h₁.one, h₂.one, h₁.step p (by omega) y, h₂.step p (by omega) y]
    · simp only [Local.top, Local.topCarry, h₁.a, h₂.a, h₁.one, h₂.one]
theorem alike_sends {S : Shape} (hw : S.w = 3) (r : ℕ → Bit) {L L' : Local S.n} (h : Alike S.b L L') (p : ℕ) (c : Bit) :
    L.sends r S p c = L'.sends r S p c := by
  unfold Local.sends
  split_ifs with x y
  · rw [(h.step p (by omega) x.2).1]
  · simp only [Local.top, h.a, h.one]
  · rfl

theorem adders : Adders where
  inputs side words iA iB iC h0 hw := by
    have := shape_bounds side
    obtain ⟨ia, ha⟩ := sliced (shape side).n words iA (by omega) hw
    obtain ⟨ib, hb⟩ := sliced (shape side).n words iB (by omega) hw
    obtain ⟨r, hr⟩ := sliced (shape side).n words (fun c => iC c + 1) (by omega) hw
    obtain ⟨x, -, hx⟩ := spec_imp_exists Mldsa.shake256_spec
    obtain ⟨s, -, g⟩ := spec_imp_exists (Mldsa.finish_spec x hx)
    let w : Usize := .ofNatCore words (by scalar_tac)
    obtain ⟨d, -, hd⟩ := spec_imp_exists (adds.drawFirst side w s _ _ hw g)
    obtain ⟨m, -, hm⟩ := spec_imp_exists (adds.drawSecond side w s _ _ hw g)
    exact ⟨ia, ib, r, d.1, m.1, h0, hw, ha, hb, hr, hd.1, hm.1⟩
  unread side iA iB iC sA sA' sB sB' hd hm := by
    have hw : (shape side).w = 3 := by cases side <;> rfl
    have bn := (shape_bounds side).2.1
    have mk (p) (x : 3 ≤ p) (y : p < (shape side).b) : maskAt sA p = maskAt sA' p ∧ maskAt sB p = maskAt sB' p := by
      have l : p < (shape side).n := by omega
      simp only [maskAt, dif_pos l]; exact hm ⟨p, l⟩ x y
    have dealt : (run (shape side) iA iB iC sA sB).dealer = (run (shape side) iA iB iC sA' sB').dealer := by
      funext l
      simp only [run]
      split_ifs with x
      · rw [hd l x]
        cases l with
        | prod i => simp only [dealtValue, mk i (hw ▸ x.1) x.2]
        | _ => rfl
      · rfl
    have h₁ : Alike (shape side).b ⟨bit iA, sA, 1⟩ ⟨bit iA, sA', 1⟩ := by
      refine ⟨rfl, funext fun i => ?_, fun j => hd _ (by show j.val < firstCount _; rw [hw]; exact j.isLt), fun p x y => ⟨(mk p x y).1, ?_⟩⟩
      · simp only [Local.a, carryAt]; split_ifs with x; exacts [by rw [hd (.carry ⟨i, x.2⟩) x.1], rfl]
      · simp only [prodAt]; split_ifs with z; exacts [hd _ ⟨hw ▸ x, y⟩, rfl]
    have h₂ (G G' : Slot (shape side).n → Bit) (g : ∀ i, G (.mask i) = sB (.mask i)) (g' : ∀ i, G' (.mask i) = sB' (.mask i))
        (c : ∀ i, G (.carry i) = G' (.carry i)) (f : ∀ j, G (.first j) = G' (.first j)) (o : ∀ i, G (.prod i) = G' (.prod i)) :
        Alike (shape side).b ⟨bit iB, G, 0⟩ ⟨bit iB, G', 0⟩ :=
      ⟨rfl, funext fun i => by simp only [Local.a, carryAt, c], f, fun p x y =>
        ⟨by simpa only [maskAt, g, g'] using (mk p x y).2, by simp only [prodAt, o]⟩⟩
    show Run.mk _ _ _ = Run.mk _ _ _
    congr 1 <;> funext p
    · refine (alike_sends hw _ h₁ p _).trans (congrArg (fun c : Bit × Bit => Local.sends _ _ _ p c.1)
        (alike_shares hw _ h₁ (h₂ _ _ ?_ ?_ ?_ ?_ ?_) p)) <;> intro <;> first | rfl | exact congrFun dealt _
    · refine (alike_sends hw _ (h₂ _ _ ?_ ?_ ?_ ?_ ?_) p _).trans (congrArg (fun c : Bit × Bit => Local.sends _ _ _ p c.2)
        (alike_shares hw _ h₁ (h₂ _ _ ?_ ?_ ?_ ?_ ?_) p)) <;> intro <;> first | rfl | exact congrFun dealt _

end Refine.Nunatak.Witness
