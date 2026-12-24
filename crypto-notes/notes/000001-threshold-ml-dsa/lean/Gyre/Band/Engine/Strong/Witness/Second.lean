import Gyre.Band.Engine.Strong.Main
import Gyre.Band.Witness.Play
/-! # A set whose second attempt is the accepted one -/
noncomputable section
namespace Gyre.Engine.BandStrong.Witness
open Common Classical Finset
open Gyre.Circuit (KeyDraw)
open Gyre.Online (muOf)
open Gyre.Band.Engine (openings)
open Gyre.Engine.Strong (fed isAsk fed_take dOf)
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)

/-- The key with all coefficients 0. -/
def zeroKey (rho : Rho) : KeyDraw := (fun _ => 4, fun _ => 4, rho)
theorem shown_none {t d : Vec 6 Fq} {c : Fin 256 → ℤ} {v : Online.View} (m : Band.Masks) (hv : v.2.1 = 0) :
    (Band.shown t c d v m).2.2 = none := by
  have e : Band.bandZ v = univ := filter_true_of_mem fun i _ h => by
    have := h.2.1
    rw [hv] at this
    simp at this
  have o : Band.opened d (scale c (low t)) v m = none := if_neg (by rw [e, card_univ, Fintype.card_fin]; omega)
  simp [Band.shown, o]
theorem cover_zero (w : Vec 6 (ZMod 16)) (c : Fin 256 → ℤ) (x : Vec 6 Fq) (s : Vec 5 Fq) (hs : s = 0) :
    (Band.cover (w, 0 + 8 • scale c s, x) (0, 0)).2.1 = 0 := by
  rw [hs, Ladder.scale_zero]
  funext i
  simp [Band.cover]
theorem zero_rejected (rho : Rho) (x : List Fq × Bytes) : (result H E (zeroKey rho) x (0, (0, 0), 0)).1.2.2 = none :=
  shown_none _ (cover_zero _ _ _ _ (funext fun i => by simp [zeroKey, KeyDraw.key, modq]))
attribute [local irreducible] Band.shown Online.scaled Online.rounded sampleInBall Online.signature in
theorem some_mask (k : KeyDraw) (x δ) {σ} (h : (result H E k x δ).2 = some σ) : (result H E k x δ).1.2.2.isSome := by
  unfold result Band.Circuit.outcome Band.signature at *
  obtain ⟨m, e, -⟩ := Option.map_eq_some_iff.1 h
  exact Option.isSome_of_eq_some e
attribute [local irreducible] Band.Circuit.outcome in
theorem some_signs (rho : Rho) (x : List Fq × Bytes) : ∃ δ σ, (result H E (zeroKey rho) x δ).2 = some σ := by
  obtain ⟨y, σ, hy⟩ := Band.accepted H (E rho) (zeroKey rho).key (dOf x) (muOf H (.of (rho, E rho) (image (E rho) (zeroKey rho).key)) x.2)
    (by simp [zeroKey, KeyDraw.key, Common.size]) (by simp [zeroKey, KeyDraw.key, Common.size])
  rw [Band.Circuit.attempt_law, PMF.mem_support_map_iff] at hy
  obtain ⟨δ, -, hδ⟩ := hy
  exact ⟨δ, σ, congrArg Prod.snd hδ⟩
attribute [local irreducible] accepted parts openings front result third publicPart views Band.Circuit.outcome
theorem asks_iff (k : KeyDraw) {name : Name p} (h₁ : name.rho = k.2.2) (h₂ : name.t = image (E k.2.2) k.key) (δ) (note : Note)
    (i : ℕ) (hi : i < note.length) : isAsk (fed (publicPart H E name (note.getD i ([], []))) (parts H E name note
      ((views H E k δ 0 note).flatMap (·.getD 0 [])) ((views H E k δ 0 note).flatMap (·.getD 1 []))
      ((views H E k δ 0 note).flatMap (·.getD 2 [])) i)) = (result H E k note[i] (δ (0 + i))).1.2.2.isSome := by
  obtain ⟨c, e, hc⟩ := publicPart_eq H E k h₁ h₂ note[i] (δ (0 + i))
  obtain ⟨a, b, d, e₁, -, -, e₂⟩ := facts H E k note[i] (δ (0 + i))
  have h1 : c.run.1 = _ := (congrArg Prod.fst hc).trans e₂
  have := fed_take (fun _ => ⟨⟩) c 3
  rw [h1] at this
  rw [List.getD_eq_getElem _ _ hi, e, parts_views H E k h₁ h₂ δ 0 note i hi, e₁]
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · cases (result H E k note[i] (δ (0 + i))).1.2.2 <;> simp
theorem find_second {P : ℕ → Bool} (a : P 0 = false) (b : P 1 = true) : (List.range 2).find? P = some 1 := by
  rw [show List.range 2 = [0, 1] from rfl, List.find?_cons, a, List.find?_cons, b]
theorem found (k : KeyDraw) {name : Name p} (h₁ : name.rho = k.2.2) (h₂ : name.t = image (E k.2.2) k.key) (x) (δ : ℕ → Draw)
    (z : (result H E k x (δ 0)).1.2.2 = none) (s : (result H E k x (δ 1)).1.2.2.isSome) :
    accepted H E name [x, x] ((views H E k δ 0 [x, x]).flatMap (·.getD 0 [])) ((views H E k δ 0 [x, x]).flatMap (·.getD 1 []))
      ((views H E k δ 0 [x, x]).flatMap (·.getD 2 [])) = some 1 := by
  have a₀ := (asks_iff H E k h₁ h₂ δ [x, x] 0 (by simp)).trans (congrArg Option.isSome z)
  have a₁ := (asks_iff H E k h₁ h₂ δ [x, x] 1 (by simp)).trans s
  rw [accepted_eq]
  exact find_second a₀ a₁
theorem completes (k : KeyDraw) {name : Name p} (h₁ : name.rho = k.2.2) (h₂ : name.t = image (E k.2.2) k.key) (x) (δ : ℕ → Draw) {σ}
    (z : (result H E k x (δ 0)).1.2.2 = none) (s : (result H E k x (δ 1)).2 = some σ) :
    ∃ o₁ o₂ o₃ o₄, accepted H E name [x, x] o₁ o₂ o₃ = some 1 ∧
      fed (publicPart H E name x) (parts H E name [x, x] o₁ o₂ o₃ 1 ++ [o₄]) = .ret (some σ) := by
  have acc := found H E k h₁ h₂ x δ z (some_mask H E k x _ s)
  have f := set_facts H E k h₁ h₂ δ 0 [x, x]
  simp only [acc] at f
  obtain ⟨r, o, hr, -, -, -, hf⟩ := f
  have e : (results H E k δ 0 [x, x])[1]? = some (result H E k x (δ 1)) := rfl
  obtain rfl := Option.some.inj (e.symm.trans hr)
  exact ⟨_, _, _, _, acc, hf.trans (congrArg Gyre.Circuit.Circ.ret s)⟩
/-- Under the zero key, for every hash, ExpandA, value of D and message there is a set of two attempts whose first is rejected and
whose second is accepted. From the joint openings, the statement's rules find the second attempt and complete its signature. -/
theorem second (name : Name p) (h : name.t = image (E name.rho) (zeroKey name.rho).key) (x : List Fq × Bytes) :
    ∃ o₁ o₂ o₃ o₄ σ, accepted H E name [x, x] o₁ o₂ o₃ = some 1 ∧
      fed (publicPart H E name x) (parts H E name [x, x] o₁ o₂ o₃ 1 ++ [o₄]) = .ret (some σ) := by
  obtain ⟨δ₁, σ, s⟩ := some_signs H E name.rho x
  obtain ⟨o₁, o₂, o₃, o₄, f⟩ := completes H E (zeroKey name.rho) rfl h x (fun i => if i = 0 then (0, (0, 0), 0) else δ₁)
    (zero_rejected H E name.rho x) s
  exact ⟨o₁, o₂, o₃, o₄, σ, f⟩
end Gyre.Engine.BandStrong.Witness
