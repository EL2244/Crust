import MoulinUnaided.Proof.Joined.Means
import MoulinUnaided.Proof.Joined.Members
import MoulinUnaided.Proof.Join.Values
/-! # The programs on the engine give ideal preprocessing -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Finset Classical Function
open Moulin.Engine (Account Secrets Results prior)
open MoulinUnaided.Layout (unlisted Lab)
open MoulinUnaided.Join (upPlaces upMv)
open scoped ENNReal
attribute [local irreducible] basis coords
variable {Z : Members} {C : Finset ℕ} {R : ℕ} (v : Entry) (a : Account (Z.setup C R)) (u : Secrets) (out : Results)

/-- The true values of the outputs. -/
abbrev vals : Layout.Out → Fp := unlisted (out.held.map fun f => f.on (a.L.exact u.1) + f.2)
/-- What the parties get, from the sums of all shares and the receivers' points. -/
def assemble (K : KeyingShare) (B : BatchShare) (w : Wide ℤ) (D : Fin Z.n → Dealt) (d : Slot → Pair) (p : Fin 129 → Pads)
    (e : Fin 129 → Fin 8 → Fin 4 → Pair) : ℕ → Fetched :=
  kept C (taskOf v.key a.t) (Live a.t (unlisted out.told)) fun i =>
    { deliver (· ∈ C) (taskOf v.key a.t) (names v a u out) ⟨K, B, w, d⟩ ((0, 0, p), e) i with dealt := (Z.member a.t.new i).elim 0 D }

/-! ## The shares on new secrets -/
theorem share_mk {G : Engine.Setup} (S : Finset (Engine.Party G)) (j) (g : Option (Engine.Party G) → Fp) (c : Fp) :
    Engine.share S j (show Engine.Sh G from (g, c)) = g (some j) + if ∀ i ∈ S, j ≤ i then c else 0 := by
  unfold Engine.share
  split_ifs <;> rfl
theorem on_sub (f : Engine.Form) (x y) : f.on (x - y) = f.on x - f.on y := by
  simp only [Engine.Form.on, Pi.sub_apply, mul_sub, sum_sub_distrib]
attribute [local irreducible] Engine.Form.on
theorem shares_other {j} (hj : j ≠ a.h) (u') : (a.entry u' out).shares j = (a.entry u out).shares j :=
  List.map_congr_left fun f _ => by
    rw [Account.name, Account.name, share_mk, share_mk, if_neg (hj <| Option.some.inj ·), if_neg (hj <| Option.some.inj ·)]
theorem unlisted_map {ι α : Type} [Fintype ι] (l : List α) {g g₁ g₂ g₃ : α → Fp} (h : ∀ x, g x = g₁ x + (g₂ x - g₃ x)) :
    (unlisted (l.map g) : ι → Fp) = unlisted (l.map g₁) + (unlisted (l.map g₂) - unlisted (l.map g₃)) := funext fun i => by
  simp only [unlisted, Pi.add_apply, Pi.sub_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[(Fintype.equivFin ι i).val]? with
  | none => simp only [Option.map_none, Option.getD_none, sub_self, add_zero]
  | some f => exact h f
theorem shares_lead (u') : unlisted ((a.entry u' out).shares a.h) =
    unlisted ((a.entry u out).shares a.h) + (vals a u' out - vals a u out) := unlisted_map _ fun f => by
  rw [Account.name, Account.name, share_mk, share_mk, if_pos rfl, if_pos rfl, on_sub, on_sub]
  ring
theorem lead_share {M : Type} [AddCommGroup M] (Φ : Bool → (Layout.Out → Fp) → M) (h : ∀ b f g, Φ b (f + g) = Φ b f + Φ false g)
    (b u') (N : ℕ → M) {S : Finset ℕ} {i} (hi : i ∈ S) (hN : N i = Φ b (unlisted ((a.entry u out).shares a.h))) :
    Φ b (unlisted ((a.entry u' out).shares a.h)) =
      Φ true (vals a u' out) - ∑ j ∈ S.erase i, N j - (Φ true (vals a u out) - ∑ j ∈ S, N j) := by
  have := h true (vals a u out) (vals a u' out - vals a u out)
  rw [add_sub_cancel] at this
  rw [shares_lead a u out, h, this, ← add_sum_erase S N hi, hN]
  abel
variable {a u out}
theorem member_mem {S : Finset (Fin Z.n)} {i j} (h : Z.member S i = some j) : j ∈ S ∧ Z.card j = i := mem_filter.1 (mem_of_min h)
theorem handed_eq {coins} (hZ : Z.Ok C) (hc : Engine.Consistent layout coins a u out) (u') :
    handed v (Engine.honestPart (a.entry u' out)) = (dithers (taskOf v.key a.t)).bind fun d =>
      (Extra.law (taskOf v.key a.t).size).bind fun x => let sh := unlisted out.told
        .pure (assemble v a u out (keyingOf true a.t sh (vals a u' out)) (batchOf true a.t sh (vals a u' out))
          (if a.t.to.isSome then upMv u'.2.2.2 else 0) (fun j => dealtOf a.t sh (a.holds u' j)) d x.1.2.2 x.2) := by
  refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun x => congrArg PMF.pure (funext fun i => ?_)))
  refine ite_congr rfl (fun hi => congrArg _ ?_) fun _ => rfl
  obtain ⟨ρ, hρ⟩ := old_on hc.2.1.2.1
  have hh := hc.2.1.2.2.2.1
  have h0 := lead_eq hZ v.key hc.2.1.2.1 hc.2.2.1
  have hd : (Z.member a.t.new i).elim 0 (fun j => dealtOf a.t (unlisted out.told) ((Engine.honestPart (a.entry u' out)).given j)) =
      (Z.member a.t.new i).elim 0 fun j => dealtOf a.t (unlisted out.told) (a.holds u' j) := by
    cases e : a.t.to with
    | none => rw [Engine.Task.new, e]; rfl
    | some ρ => simp only [Engine.honestPart, Account.entry, e, Option.isSome_some, if_true]
  have et : (Engine.honestPart (a.entry u' out)).t = a.t := rfl
  by_cases e : i = Z.card a.h
  · subst e
    have hs := member_card hZ hρ (mem_sdiff.1 hh).1
    have hm := mem_image_of_mem Z.card (mem_sdiff.1 hh).1
    simp only [deliver, et, h0, if_true, task_S]
    refine congr (congr (congr (congr (congr (congr (congrArg Fetched.mk ?_) ?_) ?_) rfl) rfl) hd) rfl
    · show (Z.member a.t.old _).elim _ _ = _
      simp only [hs, Option.elim_some, Engine.honestPart, show (a.entry u' out).t = a.t from rfl, if_pos hh]
      exact lead_share a u out (keyingOf · a.t _) (keyingOf_add · a.t _) _ u' _ hm (by simp only [names, hs, Option.elim_some]; rfl)
    · show (Z.member a.t.old _).elim _ _ = _
      simp only [hs, Option.elim_some, Engine.honestPart, show (a.entry u' out).t = a.t from rfl, if_pos hh]
      exact lead_share a u out (batchOf · a.t _) (batchOf_add · a.t _) _ u' _ hm (by simp only [names, hs, Option.elim_some]; rfl)
    · show ite _ ((Z.member a.t.old _).elim _ _) _ = _
      simp only [hs, Option.elim_some, Engine.honestPart, Account.entry, if_pos hh, Account.loose, if_true]
  · simp only [deliver, et, h0, if_neg e]
    have same (j) (hj : Z.member a.t.old i = some j) : (Engine.honestPart (a.entry u' out)).shares j = (a.entry u out).shares j ∧
        (Engine.honestPart (a.entry u' out)).wide j = (a.entry u out).wide j := by
      obtain ⟨m, rfl⟩ := member_mem hj
      have m' : j ∈ (a.entry u' out).t.old \ (Z.setup C R).C := mem_sdiff.2 ⟨m, mt mem_bad.1 hi.1⟩
      have ne : j ≠ a.h := fun h => e (h ▸ rfl)
      refine ⟨(if_pos m').trans (shares_other a u out ne u'), (if_pos m').trans ?_⟩
      simp only [Account.entry, Account.loose, if_neg (ne <| Option.some.inj ·)]
    refine congr (congr (congr (congr (congr (congr (congrArg Fetched.mk ?_) ?_) ?_) rfl) rfl) hd) rfl
    · show (Z.member a.t.old i).elim _ _ = (Z.member a.t.old i).elim _ _
      cases hj : Z.member a.t.old i with
      | none => rfl
      | some j => rw [Option.elim_some, Option.elim_some, (same j hj).1]; rfl
    · show (Z.member a.t.old i).elim _ _ = (Z.member a.t.old i).elim _ _
      cases hj : Z.member a.t.old i with
      | none => rfl
      | some j => rw [Option.elim_some, Option.elim_some, (same j hj).1]; rfl
    · show ite _ ((Z.member a.t.old i).elim _ _) _ = ite _ ((Z.member a.t.old i).elim _ _) _
      cases hj : Z.member a.t.old i with
      | none => rfl
      | some j => rw [Option.elim_some, Option.elim_some, (same j hj).2]

/-! ## The sums of the ideal preprocessing -/
def trimK : Task → KeyingShare → KeyingShare | .keygen _, K => (0, 0, K.2.2) | _, K => trimH K
theorem trim_congr {t live} {r : Prop} {k k' b b' w p d x x' y} (hk : trimK t k = trimK t k') (hb : trimB live b = trimB live b')
    (hx : r → x = x') : trim t live r ⟨k, b, w, p, d, x, y⟩ = trim t live r ⟨k', b', w, p, d, x', y⟩ := by
  have e (k b x) : trim t live r ⟨k, b, w, p, d, x, y⟩ =
      { trim t live r ⟨0, 0, w, p, d, 0, y⟩ with keying := trimK t k, batch := trimB live b, dealt := if r then x else 0 } := by
    cases t <;> rfl
  rw [e k b x, e k' b' x', hk, hb, ite_congr rfl hx fun _ => rfl]
theorem trimK_sub (t : Task) (k x y : KeyingShare) : trimK t (k - x - y) = trimK t (trimK t k - x - y) := by cases t <;> rfl
theorem trimB_sub (live) (b x y : BatchShare) : trimB live (b - x - y) = trimB live (trimB live b - x - y) :=
  Prod.ext rfl (Prod.ext rfl (funext fun s => ite_congr rfl (fun h => by
    simp only [trimB, Prod.snd_sub, Pi.sub_apply, if_pos h]) fun _ => rfl))
theorem receivers_eq (key : Key) (t : Job Z C R) : (taskOf key t).receivers = t.to.map Z.com := by
  obtain ⟨_ | _ | _⟩ := t <;> rfl
theorem delivered (hZ : Z.Ok C) (x : Totals) (y : Extra) (D : Fin Z.n → Dealt)
    (hD : ∀ ρ ∈ a.t.to, ∀ j ∈ Z.on ρ, (names v a u out).dealt (Z.card j) + (sharing Fp (Z.com ρ) (· ∈ C) x.keying.1 y.1.1 (Z.card j),
      sharing Fq (Z.com ρ) (· ∈ C) (modq x.wide.1, fun l => (x.wide.2 l : Fq)) y.1.2.1 (Z.card j)) = D j) :
    let t := taskOf v.key a.t; let live := Live a.t (unlisted out.told)
    kept C t live (deliver (· ∈ C) t (names v a u out) x y) =
      assemble v a u out (trimK t x.keying) (trimB live x.batch) x.wide D x.dithers y.1.2.2 y.2 := by
  intro t live
  refine funext fun i => ite_congr rfl (fun hi => ?_) fun _ => rfl
  have hd : (∃ c ∈ t.receivers, i ∈ c.parties) → (t.receivers.elim 0 fun c => (names v a u out).dealt i +
      (sharing Fp c (· ∈ C) x.keying.1 y.1.1 i, sharing Fq c (· ∈ C) (modq x.wide.1, fun l => (x.wide.2 l : Fq)) y.1.2.1 i)) =
      (Z.member a.t.new i).elim 0 D := fun ⟨c, hc, hi⟩ => by
    rw [receivers_eq, Option.mem_def, Option.map_eq_some_iff] at hc
    obtain ⟨ρ, hρ, rfl⟩ := hc
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    rw [receivers_eq, Engine.Task.new, hρ, Option.map_some, Option.elim_some, Option.elim_some,
      member_card hZ (S := (Z.setup C R).on ρ) subset_rfl hj, Option.elim_some, hD ρ hρ j hj]
  unfold deliver
  dsimp only
  split_ifs
  exacts [trim_congr (trimK_sub ..) (trimB_sub ..) hd, trim_congr rfl rfl hd]
theorem assemble_congr {K B w d p e} {D D' : Fin Z.n → Dealt} (h : ∀ j ∈ a.t.new, D j = D' j) :
    assemble v a u out K B w D d p e = assemble v a u out K B w D' d p e := by
  have same (i : ℕ) : (Z.member a.t.new i).elim 0 D = (Z.member a.t.new i).elim 0 D' := by
    cases hj : Z.member a.t.new i with
    | none => rfl
    | some j => exact h j (member_mem hj).1
  simp only [assemble, same]
section
variable (hZ : Z.Ok C) {ρ : ℕ} {j : Fin Z.n} (hj : j ∈ Z.on ρ)
include hZ hj
theorem point_eq (x x₀ k : Box.Auth Fp) (ψ : Fin 127 → Box.Auth Fp) :
    auth x - vanish Fp (Z.com ρ) (· ∈ C) (Z.card j) • auth x₀ + sharing Fp (Z.com ρ) (· ∈ C) (auth k) (fun e => auth (ψ e)) (Z.card j) =
      auth (x + Box.curve (G := box Z C R) Fp ρ (k - x₀) ψ j) := by
  rw [vanish_eq (R := R) hZ Fp hj, sharing_eq (R := R) hZ Fp hj]
  simp only [show auth = authEquiv from rfl, Box.curve, map_add, map_smul, map_sum, map_sub, smul_add, smul_sub]
  abel
theorem point_eq' (x x₀ k : Wide Fq) (ψ : Fin 127 → Wide Fq) :
    x - vanish Fq (Z.com ρ) (· ∈ C) (Z.card j) • x₀ + sharing Fq (Z.com ρ) (· ∈ C) k ψ (Z.card j) =
      x + Box.curve (G := box Z C R) Fq ρ (k - x₀) ψ j := by
  rw [vanish_eq (R := R) hZ Fq hj, sharing_eq (R := R) hZ Fq hj]
  simp only [Box.curve, smul_add, smul_sub]
  abel
end
theorem names_dealt (hZ : Z.Ok C) {ρ} (ht : a.t.to = some ρ) {j} (hj : j ∈ Z.on ρ) : (names v a u out).dealt (Z.card j) =
    dealtOf a.t (unlisted out.told) (a.holds u j) - (vanish Fp (Z.com ρ) (· ∈ C) (Z.card j) • (dealtOf a.t (unlisted out.told) (a.zero u)).1,
      vanish Fq (Z.com ρ) (· ∈ C) (Z.card j) • Box.Mv.modq (upMv u.2.2.2)) := by
  simp only [names, Engine.Task.new, ht, Option.elim_some, member_card hZ (S := (Z.setup C R).on ρ) subset_rfl hj]
  rfl

theorem trimB_zero (live) : trimB live 0 = 0 := Prod.ext rfl (Prod.ext rfl (funext fun _ => ite_self _))
theorem held_put (ω : Join.ModP) (y j) : Proof.Names.heldP (G := box Z C R) a (ω.1, ω.2, y) (some j) =
    Proof.Names.heldP (G := box Z C R) a (Join.put u ω) (some j) :=
  funext fun p => congrArg (upPlaces · (.inl p)) (Join.holds_fst (G := box Z C R) (u := (ω.1, ω.2, y)) (u' := Join.put u ω) rfl rfl j)

/-! ## The three kinds of session -/
attribute [local irreducible] mean assemble
section
variable {coins} (s₀ : Pair) (hZ : Z.Ok C) (hc : Engine.Consistent layout coins a u out) (g : (ℕ → Fetched) → ℝ≥0∞)
/-- The two sides of the claim, as means. -/
def Sides : Prop := let t := taskOf v.key a.t; let sh := unlisted out.told
  (mean (given prior (a.Agrees u)) fun u' => mean (dithers t) fun d => mean (Extra.law t.size) fun x =>
    g (assemble v a u out (keyingOf true a.t sh (vals a u' out)) (batchOf true a.t sh (vals a u' out))
      (if a.t.to.isSome then upMv u'.2.2.2 else 0) (fun j => dealtOf a.t sh (a.holds u' j)) d x.1.2.2 x.2)) =
  mean (match t with | .keygen _ => Stock.key | _ => pure s₀) fun s => mean (totals s t) fun x => mean (Extra.law t.size) fun y =>
    g (kept C t (Live a.t sh) (deliver (· ∈ C) t (names v a u out) x y))
include hZ hc
theorem sides_batch {S ρ no K} (ht : a.t = ⟨.batch S ρ no K⟩) : Sides v (a := a) (u := u) (out := out) s₀ g := by
  have hto : a.t.to = none := by rw [ht]; rfl
  have ok := hc.2.1.2.1
  rw [ht] at ok
  obtain ⟨-, -, -, h4, h32, -⟩ := ok
  have law := congrArg (mean · fun b => mean (each 8 fun _ => each 4 fun _ => (sizeOf #S).dither) fun d =>
    mean (Extra.law (sizeOf #S)) fun x => g (assemble v a u out 0 (batchConv true b) 0 0 (uncurry d) x.1.2.2 x.2))
    (Proof.Names.batchGiven (G := box Z C R) (nb := K / 4) (r := rowOf (sizeOf #S))
      (Proof.Placing.placingOk _ ⟨by omega, by omega⟩) (by rw [hc.1, ht]; rfl) hto hc.2.1 hc.2.2.2.2.1)
  simp only [mean_map, batch_row] at law
  have none (D : Fin Z.n → Dealt) (j) (hj : j ∈ a.t.new) : D j = (0 : Fin Z.n → Dealt) j := by
    rw [Engine.Task.new, hto] at hj; exact absurd hj (notMem_empty _)
  unfold Sides
  simp only [fun x y => delivered v (a := a) (u := u) (out := out) hZ x y 0 (by rw [hto]; exact nofun), assemble_congr v (none _)]
  rw [ht]
  simp only [taskOf, totals, dithers, Task.size, mean_map', mean_pure']
  exact law.trans (batch_mean (sizeOf #S) fun B d => mean (Extra.law (sizeOf #S)) fun x =>
    g (assemble v a u out 0 (trimB _ B) 0 0 d x.1.2.2 x.2)).symm
/-- The receivers' points that the names and the sharings give. -/
def points (v : Entry) (a : Account (Z.setup C R)) (u : Secrets) (out : Results) (ρ : ℕ) (M : Auth) (w : Wide ℤ)
    (ψ : Fin 127 → Auth) (ψ' : Fin 127 → Wide Fq) (j : Fin Z.n) : Dealt :=
  (names v a u out).dealt (Z.card j) + (sharing Fp (Z.com ρ) (· ∈ C) M ψ (Z.card j),
    sharing Fq (Z.com ρ) (· ∈ C) (modq w.1, fun l => (w.2 l : Fq)) ψ' (Z.card j))
omit hc in
theorem points_eq {ρ} (hto : a.t.to = some ρ) (Δ : Box.Auth Fp) (hΔ : ∀ x, dealtOf a.t (unlisted out.told) x =
      (auth ((fun p => upPlaces x.1 (.inl p)) + Δ), upMv x.2)) (k ψ w ψ' j) (hj : j ∈ a.t.new) :
    (auth (Proof.Names.heldP (G := box Z C R) a u (some j) + Δ +
        Box.curve (G := box Z C R) Fp ρ (k - (Proof.Names.heldP (G := box Z C R) a u none + Δ)) ψ j),
      upMv (a.holds u j).2 + Box.curve (G := box Z C R) Fq ρ (Box.Mv.modq w - (upMv u.2.2.2).modq) ψ' j) =
      points v a u out ρ (auth k) w (fun e => auth (ψ e)) ψ' j := by
  rw [Engine.Task.new, hto] at hj
  rw [points, names_dealt v hZ hto hj, hΔ, hΔ]
  exact Prod.ext (point_eq hZ hj ..).symm (point_eq' hZ hj ..).symm
theorem sides_hand {S ρ₀ no ρ} (ht : a.t = ⟨.hand S ρ₀ no ρ⟩) : Sides v (a := a) (u := u) (out := out) s₀ g := by
  have hto : a.t.to = some ρ := by rw [ht]; rfl
  have given := Proof.Names.handGiven (G := box Z C R) (r := rowOf .large) (box_ok hZ) (Proof.Placing.placingOk .reshare trivial)
    (by rw [hc.1, ht]; rfl) hto hc.2.1 hc.2.2.2.2.1
  have split := (Proof.Names.keyingGiven (G := box Z C R) (box_ok hZ) hto (mem_sdiff.1 hc.2.1.2.2.2.1).1 hc.2.2.2.1 hc.2.2.2.2.1
    (fun u' => let f := Proof.Names.valsOf (G := box Z C R) a u' out; let sh := unlisted out.told
      (fun j => Proof.Names.heldP (G := box Z C R) a u' (some j), Layout.entryFrom sh f, Layout.moveFrom sh f))
    fun ω y => Prod.ext (funext (held_put ω y)) rfl).trans
      (congrArg (PMF.bind · _) given)
  have law := congrArg (mean · fun z => mean (Extra.law .small) fun x =>
      g (assemble v a u out (handConv z.1.2.1 z.1.2.2) 0 z.2.1 (fun j => (auth (z.1.1 j + 0), z.2.2 j)) 0 x.1.2.2 x.2)) split
  simp only [mean_map, mean_bind, mean_pure] at law
  unfold Sides
  simp only [fun x y => delivered v (a := a) (u := u) (out := out) hZ x y (points v a u out ρ x.keying.1 x.wide y.1.1 y.1.2.1)
    (by rw [hto]; rintro _ ⟨⟩ _ _; rfl)]
  rw [ht]
  simp only [taskOf, totals, dithers, Task.size, mean_map', mean_pure', trimK, trimB_zero]
  refine law.trans (Eq.trans ?_ ((hand_mean (unlisted out.told) s₀ fun K w ψ => mean (unif _) fun ψ' => mean (Extra.law .small) fun x =>
    g (assemble v a u out K 0 w (points v a u out ρ K.1 w ψ ψ') 0 x.1.2.2 x.2)).symm.trans
      (congrArg (mean _) (funext fun x => (extra_mean .small fun ψ ψ' p e => g (assemble v a u out (trimH (x.total s₀)) 0 x.wide
        (points v a u out ρ (x.total s₀).1 x.wide ψ ψ') 0 p e)).symm))))
  refine congrArg (mean _) (funext fun ⟨k, β, ψ, mb, ω, α, α'⟩ => congrArg (mean _) (funext fun wm => congrArg (mean _) (funext fun wb =>
    congrArg (mean _) (funext fun ψ' => congrArg (mean _) (funext fun x => congrArg g (assemble_congr v fun j hj => ?_))))))
  have := points_eq v (u := u) (out := out) hZ hto 0 (by rw [ht]; exact fun _ => rfl) k ψ (wm, wb) ψ' j hj
  rw [add_zero, add_zero, ← (entry_row (unlisted out.told) k β).1] at this
  exact (congrArg (fun z => (auth z, _)) (add_zero _)).trans this
theorem sides_make {ρ} (ht : a.t = ⟨.make ρ⟩) : Sides v (a := a) (u := u) (out := out) s₀ g := by
  have hto : a.t.to = some ρ := by rw [ht]; rfl
  have given := Proof.Names.makeGiven (G := box Z C R) (box_ok hZ) (Proof.Placing.placingOk .keygen trivial)
    (by rw [hc.1, ht]; rfl) hto (by rw [ht]; rfl) hc.2.1 hc.2.2.2.2.1
  have split := (Proof.Names.keyingGiven (G := box Z C R) (box_ok hZ) hto (mem_sdiff.1 hc.2.1.2.2.2.1).1 hc.2.2.2.1 hc.2.2.2.2.1
    (fun u' => let f := Proof.Names.valsOf (G := box Z C R) a u' out; let sh := unlisted out.told
      (fun j => Proof.Names.heldP (G := box Z C R) a u' (some j) + fun p => sh (Lab.Δ p), Layout.moveFrom sh f, Layout.teeFrom sh f))
    fun ω y => Prod.ext (funext fun j => congrArg (· + _) (held_put ω y j)) rfl).trans
      (congrArg (PMF.bind · _) given)
  have law := congrArg (mean · fun z => mean (Extra.law .small) fun x =>
      g (assemble v a u out (makeConv z.1.2.1 z.1.2.2) 0 z.2.1 (fun j => (auth (z.1.1 j), z.2.2 j)) 0 x.1.2.2 x.2)) split
  simp only [mean_map, mean_bind, mean_pure] at law
  unfold Sides
  simp only [fun x y => delivered v (a := a) (u := u) (out := out) hZ x y (points v a u out ρ x.keying.1 x.wide y.1.1 y.1.2.1)
    (by rw [hto]; rintro _ ⟨⟩ _ _; rfl)]
  rw [ht]
  simp only [taskOf, totals, dithers, Task.size, mean_map' (Keying.law _), mean_pure', trimK, trimB_zero]
  refine law.trans (Eq.trans ?_ ((make_mean (unlisted out.told) fun M K w ψ => mean (unif _) fun ψ' => mean (Extra.law .small) fun x =>
    g (assemble v a u out K 0 w (points v a u out ρ M w ψ ψ') 0 x.1.2.2 x.2)).symm.trans
      (congrArg (mean _) (funext fun s => congrArg (mean _) (funext fun x => (extra_mean .small fun ψ ψ' p e =>
        g (assemble v a u out (0, 0, (x.total s).2.2) 0 x.wide (points v a u out ρ x.M x.wide ψ ψ') 0 p e)).symm)))))
  refine congrArg (mean _) (funext fun ⟨e, κ, tk, ψ, ⟨mb, ω, α, α'⟩, β, β'⟩ => congrArg (mean _) (funext fun wm => congrArg (mean _)
    (funext fun wb => congrArg (mean _) (funext fun ψ' => congrArg (mean _) (funext fun x => congrArg g (assemble_congr v fun j hj => ?_))))))
  exact points_eq v (u := u) (out := out) hZ hto (fun p => unlisted out.told (Lab.Δ p)) (by rw [ht]; exact fun _ => rfl) _ ψ (wm, wb) ψ' j hj
end
theorem gives : Gives := fun Z C R v coins a u out s₀ hZ hc => ext_mean fun g => by
  simp only [handed_eq v hZ hc, mean_bind, mean_pure, mean_bind', mean_pure']
  obtain ⟨k, hk⟩ : ∃ k, a.t = ⟨k⟩ := ⟨a.t.kind, rfl⟩
  refine Eq.trans (show Sides v s₀ g by
    cases k
    exacts [sides_make v s₀ hZ hc g hk, sides_batch v s₀ hZ hc g hk, sides_hand v s₀ hZ hc g hk]) ?_
  generalize taskOf v.key a.t = t
  cases t <;> simp only [mean_bind', mean_pure']
end MoulinUnaided.Joined
