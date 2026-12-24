import Rime.Proof.Functions
import Rime.Witness.Live.KeyZero
import Rime.Witness.OpenForm.Base
noncomputable section
namespace Rime.Witness.OpenForm
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open Rime.Live (fine)
variable {ok tw : Bool} (v : Fin 256) (ks : Key)
def S0 : SignerSet (G ok tw) := ⟨univ, rfl⟩
theorem mem_S0 (j) : j ∈ (S0 (ok := ok) (tw := tw)).1 := mem_univ j
theorem other_party : ∀ j : Fin 2, j ≠ 0 → j = 1 := by decide
def yes : Room := ⟨true, true, fun _ => true⟩
abbrev cm0 : Dig := tag 8 0 0
abbrev uOf (tw : Bool) (f : Seed) : Dig := tag 4 0 (byte tw f)
def nsOf (a : Fin 256) : List Seed := (audited 9 0).map fun _ _ => a
def ctxOpen : Bytes := ascii "rime/open-65/session"
def outs (a : Fin 256) (m : Fin 9) : Outcome := if m = 0 then .answer 0 else .excuse fun _ => a
theorem enc_zero : encodeHigh 0 = 0 := by funext i; simp [encodeHigh]
theorem wrap_zero : High.wrap (t := 2) 0 = 0 := by funext i; simp [High.wrap]
theorem high_vals (a k) : (vals a).high 0 k = 0 := by
  simp only [Values.high, vals, Option.getD_some, Live.Sign.image_zero, enc_zero]
theorem step_offer (o) : fixed tab (step (grp (ok := ok) (tw := tw) v) (shr ks) yes .offer ⟨none, o⟩) =
    (unif Seed).map fun f => (some (uOf tw f), ⟨some (f, uOf tw f), o⟩, [.offer]) := by
  simp only [Open.step, yes, and_self, if_true, fx_bind, fx_offer, fx_pure, PMF.bind_map]
  exact PMF.bind_pure_comp _ _
theorem step_commit (f salt o) : fixed tab (step (grp (ok := ok) (tw := tw) v) (shr ks) yes (.commit (uOf tw f) salt S0)
    ⟨some (f, uOf tw f), o⟩) = (unif Seed).map fun f' => (some (cm0, 0, listOf (byte tw f), uOf tw f'),
      ⟨some (f', uOf tw f'), some (⟨f, uOf tw f, salt, S0⟩, none)⟩, [.offer, .commit]) := by
  have h : (shr (ok := ok) (tw := tw) ks).i ∈ (S0 (ok := ok) (tw := tw)).1 := mem_univ _
  have h' : (∀ k, ((vals (byte tw f)).nonce k).isSome) ∧ (vals (byte tw f)).dv.isSome := ⟨fun _ => rfl, rfl⟩
  have e : (fun k => ((vals (byte tw f)).high (grp (ok := ok) (tw := tw) v).A k).wrap + (vals (byte tw f)).pad k) =
      (0 : Index two → Wrap 2) := by
    funext k; erw [high_vals, wrap_zero]; exact add_zero _
  simp only [Open.step, yes, h, and_self, if_true, fx_bind, fx_values, PMF.pure_bind, if_pos h', fx_offer, fx_pure, PMF.bind_map, e]
  exact PMF.bind_pure_comp _ _
theorem filter_audited : (List.finRange (9 + 4)).filter (· ∈ audited 9 0) = audited 9 0 := by
  conv_rhs => unfold audited
  exact List.filter_congr fun x _ => by simp [audited]
theorem step_reveal (o) (k : Token two (world ok tw)) (cms sealed) (h : cms 0 = cm0) :
    fixed tab (step (grp v) (shr ks) yes (.reveal k.u 0 cms sealed [] []) ⟨o, some (k, none)⟩) =
    PMF.pure (some (0, nsOf (byte tw k.f), ks, ctxOpen, if ok then signed (tag 6 0 v) 1 (tag 9 0 (bit sealed)) else []),
      ⟨o, some (k, some ⟨take 64 fine, 0, tag 9 0 (bit sealed), cms, sealed⟩)⟩, [.bind k.S (tag 9 0 (bit sealed)) (format [] [])]) := by
  have h' : cms (shr (ok := ok) (tw := tw) ks).i = (vals (byte tw k.f)).cm := h
  simp only [Open.step, yes, List.length_nil, Nat.ofNat_pos, and_self, if_true, fx_bind, fx_values, PMF.pure_bind, if_pos h',
    fx_digest _ _ fx_fips, fx_H, fx_own, fx_pure, Option.elim_some, filter_audited]
  rfl
theorem fx_picks {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (hash : Bytes → Prog Z V Out)
    (hf : ∀ y, fixed g (hash y) = PMF.pure fine) (γ : Group (G ok tw)) (c pad) : ∃ x : Fin 9 → Bytes,
    fixed g (picks γ hash c pad) = PMF.pure fun m => some ⟨x m, take 48 fine, sampleInBall fine⟩ := by
  choose x hx using fun m : Fin 9 => fx_steer g hash hf γ.A γ.key two.hidden c.mu (dec two.t (c.sealed m - pad (live two.K c.pick m)))
  exact ⟨x, fx_each _ _ _ _ hx⟩
theorem live_j0 (m : Fin 9) : live 9 0 m = j0 ↔ m = 0 := (live_injective 9 0).eq_iff
theorem le_zero' : le (0 : B 8) = 0 := by decide
theorem le_ones : le (ones : B 8) = 2 ^ 64 - 1 := by decide
theorem row_zero (i S) : rowImage (grp (ok := ok) (tw := tw) v) i S = 0 := by simp [rowImage, grp]
theorem res_zero (c : Challenge) (z : Vec 5 ℤ) :
    centred (Mat.app 0 (modq z) - scale c (0 : Vec 6 Fq) - decodeHigh 0) = Live.low := by
  have : Mat.app 0 (modq z) = 0 := by funext i; simp [Mat.app, ringMul]
  rw [this, Live.Sign.scale_zero, sub_zero, zero_sub, ← enc_zero]; exact Live.low_eq
theorem outcome_accept {ℓ : Line} {W : World ℓ.n} (g a) (S : SignerSet (setting ℓ W)) (w) (k : Index ℓ) (c U R z res)
    (h : floorRule (placeOf ℓ a.i S.1) c (shareOf a.E a.i S) ((w.nonce k).getD 0) (dither (w.dv.getD 0) k) U R = .accept)
    (hz : ((w.nonce k).getD 0).1 + scale c (shareOf a.E a.i S).1 = z)
    (hr : centred (g.A.app (modq z) - scale c (rowImage g a.i S) - decodeHigh (w.high g.A k)) = res)
    (hs : short (placeOf ℓ a.i S.1) z res = true) : outcome g a S w k c U R = (.answer z, res) := by
  simp only [outcome, h, hz, hr, hs, if_true]
theorem outcome_excuse {ℓ : Line} {W : World ℓ.n} (g a) (S : SignerSet (setting ℓ W)) (w) (k : Index ℓ) (c U R)
    (h : floorRule (placeOf ℓ a.i S.1) c (shareOf a.E a.i S) ((w.nonce k).getD 0) (dither (w.dv.getD 0) k) U R = .excuse) :
    outcome g a S w k c U R = (.excuse (w.seed k).2, 0) := by
  simp only [outcome, h]
theorem outcome_eq (a : Fin 256) (m : Fin 9) (c : Challenge) (tau) : outcome (grp (ok := ok) (tw := tw) v) (shr ks) S0 (vals a) (live 9 0 m) c
    (le (xor (upOf (live 9 0 m)) 0)) (le ((toyF tw).use 0 (.coins tau) (.ofNat _ (live 9 0 m)))) =
    (outs a m, if m = 0 then Live.low else 0) := by
  have hd : dither ((vals a).dv.getD 0) (live 9 0 m) = 0 := by simp [dither, vals]
  have hN : shareOf (shr (ok := ok) (tw := tw) ks).E (shr (ok := ok) (tw := tw) ks).i S0 = 0 := Live.Sign.shareOf_zero ..
  have hR : (toyF tw).use 0 (.coins tau) (.ofNat _ (live 9 0 m)) = upOf (live 9 0 m) := by
    have : (live 9 0 m).val % 160 = (live 9 0 m).val := Nat.mod_eq_of_lt (by have := (live 9 0 m).2; omega)
    funext i
    simp only [Prf.use, toyF, Block.cut, Fin.val_ofNat, this, upOf, Fin.val_inj]
    by_cases h : live 9 0 m = j0 <;> simp [h, ones]
  have hx : ((vals a).nonce (live 9 0 m)).getD 0 = 0 := rfl
  obtain ⟨h₁, h₃⟩ := Live.floor_zero P0 P0_mem c
  rw [hR, Live.xor_zero]
  by_cases h : m = 0
  · have hu : upOf (live 9 0 m) = 0 := if_pos ((live_j0 m).2 h)
    have e := outcome_accept (grp (ok := ok) (tw := tw) v) (shr ks) S0 (vals a) (live 9 0 m) c (le (upOf (live 9 0 m)))
      (le (upOf (live 9 0 m))) 0 Live.low (by rw [place_two, hN, hx, hd, hu, le_zero']; exact h₁)
      (by rw [hN, hx, Prod.fst_zero, Live.Sign.scale_zero, add_zero])
      (by rw [row_zero]; erw [high_vals]; exact res_zero c 0) (Live.short_zero _)
    rw [e, outs, if_pos h, if_pos h]
  · have hu : upOf (live 9 0 m) = ones := if_neg fun e => h ((live_j0 m).1 e)
    rw [outcome_excuse _ _ _ _ _ _ _ _ (by rw [place_two, hN, hx, hd, hu, le_ones]; exact h₃), outs, if_neg h, if_neg h]
    rfl
theorem one_answer {β : Type} (φ : Fin 9 → Option β) (b : β) (h : φ 0 = some b) (h' : ∀ m : Fin 8, φ m.succ = none) :
    (List.finRange 9).filterMap φ = [b] := by
  rw [List.finRange_succ, List.filterMap_cons, h, List.filterMap_map]
  exact congrArg _ (List.filterMap_eq_nil_iff.2 fun m _ => h' m)
theorem step_sign (o) (f u salt sealed) (sig : Fin 2 → Key × Bytes × Bytes)
    (h : sig 1 = (0, ctxOpen, signed (tag 6 0 v) 2 (tag 9 0 0))) : ∃ n,
    fixed tab (step (grp (ok := ok) (tw := tw) v) (shr ks) yes (.sign u (fun _ => 0) sig)
      ⟨o, some (⟨f, u, salt, S0⟩, some ⟨take 64 fine, 0, tag 9 0 0, fun _ => cm0, sealed⟩)⟩) =
    PMF.pure (some (outs (byte tw f)), ⟨o, none⟩, [.answer (tag 9 0 0) n]) := by
  obtain ⟨x, hx⟩ := fx_picks tab fips fx_fips (grp (ok := ok) (tw := tw) v) ⟨take 64 fine, 0, tag 9 0 0, fun _ => cm0, sealed⟩
    (∑ _j : Fin 2, 0)
  refine ⟨points (ℓ := two) 0 fun m => some ⟨x m, take 48 fine, sampleInBall fine⟩, ?_⟩
  simp only [Open.step, if_true, fx_bind]
  rw [fx_each _ _ _ (fun _ => (cm0, 0)) fun j => by rw [if_pos (mem_S0 j)]; rfl, PMF.pure_bind, if_pos ⟨fun _ => rfl, fun j hj => by
    obtain rfl : j = 1 := other_party j (mem_erase.1 hj).1
    exact ⟨0, rfl, decide_eq_true h⟩⟩]
  rw [fx_bind]; erw [hx]
  simp only [fx_bind, fx_values, fx_own, PMF.pure_bind, Option.elim_some]
  rw [fx_each _ _ _ (fun m => (outs (byte tw f) m, if m = 0 then Live.low else 0)) fun m => by
    rw [fx_bind, fx_H, PMF.pure_bind, fx_pure]; exact congrArg PMF.pure (outcome_eq v ks _ m _ _), PMF.pure_bind, fx_pure,
    one_answer _ (sampleInBall fine, 0, Live.low) (by simp only [outs, if_true]) fun m => by simp [outs, Fin.succ_ne_zero], place_two,
    if_pos ⟨⟨0, rfl⟩, Live.sum_one P0 P0_mem⟩]
end Rime.Witness.OpenForm
