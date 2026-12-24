import Ogive.Witness.Zeros
/-! # The signature at zero -/
noncomputable section
namespace Ogive.Witness
open Classical Common Function
open Rime.Live (fine)
open Rime.Live.Sign (ev ev_bind ev_pure)
open Finset hiding image
attribute [local irreducible] Rime.cells Row.choose w1Encode Common.sampleInBall fine Rime.combine
variable {f : Form} {T : ℕ}

def sig₀ : Sig := ⟨take 48 fine, Rime.shiftOf (Rime.cells 0 row.hid w₀).shift, fun _ => false⟩
theorem lift_small (x : ℤ) (h : |x| ≤ 2048) : ((x : ZMod p')).valMinAbs = x :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by rw [abs_le] at h; constructor <;> push_cast <;> omega⟩
theorem lift (κ : Fin 4096) : (modq fun e => (((centred (Rime.shiftOf κ) e : ℤ) : ZMod p')).valMinAbs) = Rime.shiftOf κ := by
  funext e
  have : |centred (Rime.shiftOf κ) e| ≤ 2048 := by simp only [centred, Rime.shiftOf]; split_ifs <;> decide +kernel
  simp only [modq, lift_small _ this]; simp [centred]
theorem found (C : Rime.Cells) (h : C.w1 0 = 0) (c) : (List.finRange 8).findSome? (fun j => Rime.combine 0 0 (C.w1 j) (take 48 fine) c (Rime.shiftOf C.shift)) =
    some ⟨take 48 fine, Rime.shiftOf C.shift, fun _ => false⟩ := by
  rw [List.finRange_succ, List.findSome?_cons, h, AllLive.Witness.combine_zero]
theorem ev_signature (κ d₁ coin n x) (hw : x.w = w₀) : ev (low κ) (signature (f := f) (Γ := toy T) 0 0 [] d₁ coin (n, x, pick₀) 0) = ([], sig₀) := by
  have z (e) : join (0 : Resp × Resp) (m := 5 * 256) (by decide) e = 0 := by unfold join; split <;> rfl
  have u : ev (α := Option (Vec 5 ℤ)) (low κ) (H (f := f) (Γ := toy T) (.shift coin d₁ n)) = some 0 := rfl
  unfold signature
  rw [ev_bind, u, ev_pure]
  simp only [Option.getD_some, hw, shift_zero, z, Pi.zero_apply, Int.cast_zero, zero_add, pick₀, lift, found _ cells₀.1, Option.elim_some, sig₀]
theorem signed₀ {log : List (Entry f (toy T))} (h : Signed log []) :
    AllLive.Witness.Can zeros (wins Signed (.of 0 0) log ([], sig₀)) (· = true) := by
  refine .map (can_accepts 0 ?_ (AllLive.Witness.shift_small _) (by simp only [sig₀, low]) ?_ fun p hp => decide_eq_true ⟨hp, h⟩)
  · have a (c) : (Mat.app 0 sig₀.z - scale c fun i => (((PK.of 0 0).t1 i).val * 2 ^ 13 : Fq)) = 0 := by
      funext i; simp [Mat.app, scale, ringMul, PK.of, high_form, modpm]
    funext i; exact (congrArg (fun v : Vec 6 Fq => useHint false (v i)) (a _)).trans AllLive.Witness.hint_zero
  · simp [weight, sig₀]
/-- What code of a coordinator reads. -/
abbrev seen : (z : Ora f (toy T)) → z.Ans := low fun x => x.law.support_nonempty.some
open AllLive.Witness (Runs) in
theorem runs_open {Q σ α : Type} {R : Q → Type} {h : (x : Ora f (toy T) ⊕ Q) → σ → Code f (toy T) (Two Ora.Reply R x × σ)}
    (e : ∀ z s, h (.inl z) s = (·, s) <$> z.answer) (p : Code f (toy T) α) (s : σ) : Runs zeros h (open' p) s (ev seen p, s) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih =>
    refine Runs.bind (a := seen z) (t := s) ?_ (ih _)
    rcases z with y | x | x
    · exact .call (by rw [e]; rfl)
    · exact .call (by rw [e]; rfl)
    · exact .pure
def mu₀ : Bytes := take 64 fine
theorem ev_digest (κ pk m) : ev (low κ) (digest (fips (f := f) (Γ := toy T)) pk m) = mu₀ := rfl
theorem ev_listed (pk) (r : Ask f (toy T)) (toss) : ev seen (listed pk r toss 0 0 0) =
    (0, ⟨r.pid, mu₀, ((List.finRange 64).take r.places.length).map fun t : Fin 64 => att r.pid toss t, ()⟩) := by
  simp only [listed, ev_bind, Rime.Live.Sign.ev_each, Rime.Live.Sign.ev_map, ev_H, low, pads_zero, Option.getD_some, ev_digest, ev_pure, Pi.zero_apply]
  erw [add_zero', sub_zero]; rfl
theorem ev_picks {Y : Type} (κ d₁ coin) (l : Listed Y) (n : ℕ) (x : ℕ → Attempt) (h : ∀ m < n, l.places[m]? = some (x m)) (hw : ∀ m, (x m).w = w₀) :
    ev (low κ) (picks (f := f) (Γ := toy T) 0 0 d₁ l coin 0 n) = (List.range n).map fun m => (m, x m, pick₀) := by
  simp only [picks, Rime.Live.Sign.ev_map, ev_mapM, ← List.range_eq_range']
  rw [List.map_congr_left (g := fun m => some (m, x m, pick₀)) fun m hm => by rw [ev_pick κ d₁ coin l (h m (List.mem_range.1 hm)) (hw m)]; rfl,
    show (fun m => some (m, x m, pick₀)) = some ∘ fun m => (m, x m, pick₀) from rfl, ← List.map_map]
  simp [List.reduceOption, List.filterMap_map]
end Ogive.Witness
