import MoulinUnaided.Proof.Join.Values
import Block.Joined.Proof.Box.Block
import Block.Joined.Proof.Join.Split
import Block.Joined.Proof.Names.Law
import Block.Joined.Proof.Names.Long
import Block.Joined.Proof.Names.Make
/-! # The law of the true values of a session's outputs under the functionality's draw -/
open _root_.Common Moulin Moulin.Proof MoulinUnaided.Box
noncomputable section
namespace Block.Joined.Names
open Classical Finset Function MoulinUnaided.Box Block.Joined.Layout Block.Joined.Join Shared.Games
open MoulinBlock.Engine (Form prior Account Secrets Results)
open MoulinUnaided.Join (eng upPlaces upMv upCoin upPoints)
open MoulinUnaided.Proof.Names (Parts part parts total parts_one total_parts unlisted_listed listed_map holdsOf spotNo_bij entry_zero
  move_zero tee_zero entry_comp move_comp tee_comp)
variable {G : MoulinUnaided.Box.Setup} {P : Placing} {a : Account (eng G)} {u : Secrets} {out : Results} {r : Proof.Row}

def valsOf (a : Account (eng G)) (u : Secrets) (out : Results) : Layout.Out → Fp := unlisted (out.held.map fun f => f.on (a.L.exact u.1) + f.2)
def heldP (a : Account (eng G)) (u : Secrets) (o : Option (MoulinUnaided.Box.Party G)) : Auth Fp := fun p => upPoints (a.points u) o (.inl p)
attribute [local irreducible] Form.on MoulinUnaided.Layout.listed MoulinUnaided.Layout.unlisted
theorem vals_eq {V : View} (ha : a.Ok (V.outs P)) (ω : Join.ModP) :
    valsOf a (put u ω) (V.outs P) = total _ ∘ shares P V.k a u ω ∘ V.held := by
  have hh : a.h ∈ a.t.old := (mem_sdiff.1 ha.2.2.2.1).1
  rw [valsOf, show (V.outs P).held = MoulinUnaided.Layout.listed (P.form V.k ∘ V.held) from rfl, listed_map, unlisted_listed]
  funext i
  rw [comp_apply, comp_apply, comp_apply, comp_apply, shares, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    loose_held, add_zero, total_parts hh, value_name a hh fun j hj => (ha.2.2.2.2.1 j hj).1]

section
variable {S : Type} (sh : Lab → Fp) (f : Layout.Out → S)
theorem entryFrom_zero : (entryFrom sh f).map (fun _ => (0 : Fp)) = entryFrom sh 0 := entryFrom_map ..
theorem moveFrom_zero : (moveFrom sh f).map (fun _ => (0 : Fp)) = moveFrom sh 0 := rfl
theorem teeFrom_zero : (teeFrom sh f).map (fun _ => (0 : Fp)) = teeFrom sh 0 := rfl
end
/-- Some script passes, its rows have the ties of the outputs, and its new draw has the law of the functionality's. -/
theorem blockLaw (hP : P.Ok .block) (hL : a.L = P.layout .block r none) (ht : a.t.to = none) (ok : a.Ok out) (hu : a.Agrees u u) :
    let c := Box.block r (signsOf a.signs); coinOf out.told = signsOf a.signs ∧ ∃ (x : Box.Long G) (o : _), x.out c = some o ∧
      x.True a.t.old c ∧ (o.map fun _ => (0 : Fp)) = blockFrom (opened out.told) 0 ∧
      (x.again a.t.old a.h c o).map (fun o' => (fun j => o'.map (MoulinUnaided.Box.share a.t.old j), o'.map (value a.t.old))) =
        (again a u).map fun u' => (blockOf (a.entry u' out), trueOf a u' out) := by
  obtain ⟨V, v1, v2, v3, v4, -, rfl, -, v8⟩ := view_of hP hL ok
  have hh : a.h ∈ a.t.old := (mem_sdiff.1 ok.2.2.2.1).1
  have keeps (ω : Join.ModP) : ω ∈ Aux (cellStates P (others a)) V ∩ Tr (cellStates P (others a)) V (Open V) ↔ a.Agrees u (put u ω) :=
    (v8 ω).trans ⟨fun h => ⟨h.1, h.2, by rw [ht]; exact nofun⟩, fun h => ⟨h.1, h.2.1⟩⟩
  rw [← v1] at hP hL
  obtain ⟨t, b₀, o₀, e₀, law⟩ := replays_long hh
    (shares P V.k a u) (total_shares u hP hL ok) (shares_off P V.k a u) (fun ω => Box.image_block (shares_one P V.k a u ω) _ _)
    (Box.image_block parts_one _ _) (Box.image_block (value_one _) _ _) (fun ω => Box.image_block (φ_one _ ω) _ _)
    (Box.takes_block _ _) (plays_block subset_rfl v4 v1 _ subset_rfl) (even P hP _ V rfl) ((keeps (u.1, u.2.1)).2 hu)
  rw [v2, v3.2] at t o₀ law
  refine ⟨(coinOf_outs P V).trans v3.2, _, b₀, o₀, t, ?_, ?_⟩
  · have := congrArg (Box.Block.map fun _ => (0 : Fp)) e₀
    rw [Box.Block.map_map, blockFrom_map, blockFrom_map] at this
    rw [opened_outs]
    exact this
  have h1 := congrArg (PMF.map fun (b : Box.Block (Parts a.t.old)) => (fun j => b.map (part _ (some j)), b.map (total _)))
    (law (fun _ => True) _ trivial (fun _ h => h) fun _ _ h _ => iff_true_intro h)
  simp only [and_true, keeps, PMF.map_comp] at h1
  rw [Box.Long.again, Join.again, PMF.map_comp, PMF.map_comp]
  refine Eq.trans (congrArg (PMF.map · _) (funext fun x => Prod.ext (funext fun j => ?_) ?_)) (h1.trans
    (congrArg (PMF.map · _) (funext fun ω => Prod.ext (funext fun j => ?_) ?_)))
  · exact (Box.Block.map_map (parts a.t.old) (part _ (some j)) _).symm
  · exact ((Box.Block.map_map ..).trans (congrArg (Box.Block.map · _) (funext (total_parts hh)))).symm
  · simp only [comp_apply, blockFrom_map, blockOf, entry_eq u V ω j]
  · show _ = blockFrom (opened (V.outs P).told) (valsOf a (put u ω) (V.outs P))
    simp only [comp_apply, blockFrom_map, vals_eq ok, opened_outs]
theorem blockOnEngine : BlockOnEngine := fun _ _ _ _ _ _ hP hL ht ok hu =>
  let ⟨h, x, o, h1, h2, _, h3⟩ := blockLaw hP hL ht ok hu
  ⟨h, x, o, h1, h2, h3⟩
theorem blockGiven (hP : P.Ok .block) (hL : a.L = P.layout .block r none) (ht : a.t.to = none) (ok : a.Ok out)
    (hu : a.Agrees u u) : (Common.given prior (a.Agrees u)).map (fun u' => blockFrom (opened out.told) (valsOf a u' out)) =
      (unif Box.Free).map fun d => (blockFrom (opened out.told) (0 : Layout.Out → Fp)).plus r (coinOf out.told) d := by
  obtain ⟨h, x, o, h1, h2, z, h3⟩ := blockLaw hP hL ht ok hu
  have h4 := congrArg (PMF.map Prod.snd) h3
  rw [PMF.map_comp, PMF.map_comp] at h4
  rw [Join.block_law hu ht _ fun _ _ => rfl, h, ← z, ← Box.blockValues (mem_sdiff.1 ok.2.2.2.1).1 h1 h2]
  exact h4.symm
theorem keying' {V : View} {ρ : ℕ} (u : Secrets) (hG : G.Ok) (hP : P.Ok V.k) (hk : V.k.Deals) (hL : a.L = P.layout V.k r (some ρ)) (ht : a.t.to = some ρ)
    (ha : a.Ok out) (hu : a.Agrees u u) (rid) (hv : ∀ ω : Join.ModP, ω ∈ Aux (cellStates P (others a)) V ∩
      Tr (cellStates P (others a)) V (Open V) ↔ (∀ p c, a.L.Shown a.t p c → a.cells p c = a.L.exact ω.1 (.inr (p, c))) ∧
        ∀ y ∈ a.seen, y.2 = y.1.on (a.L.exact ω.1) + y.1.2)
    {β₀ β β₁ β' : Type} {c₀ : Program Lin β₀} {c : Program (MoulinUnaided.Box.Sh G) β} {c₁ : Program (Parts (G := G) a.t.old) β₁} {c' : Program Fp β'}
    {ψ : Join.ModP → β₀ → β₁} {χ : β → β₁} {χ' : β → β'} {χ₀ : Join.ModP → β₀ → β'} (i₁ : ∀ ω, Program.Image (shares P V.k a u ω) (ψ ω) c₀ c₁)
    (i₂ : Program.Image (parts _) χ c c₁) (i₃ : Program.Image (value a.t.old) χ' c c')
    (i₄ : ∀ ω, Program.Image ((cellStates P (others a)).φ V.k ω) (χ₀ ω) c₀ c') (hf : c₀.Takes (2 ^ 24)) {o : β₀} {l}
    (hp : Plays (cellStates P (others a)) V (Aux (cellStates P (others a)) V) c₀ {x | Free V.k x} (Open V) o l)
    (deal : β → MoulinUnaided.Box.Dealt G (MoulinUnaided.Box.Sh G)) (deal₁ : β₁ → MoulinUnaided.Box.Dealt G (Parts (G := G) a.t.old)) (hd : ∀ b, deal₁ (χ b) = (deal b).map (parts _))
    (hd' : ∀ ω, deal₁ (ψ ω o) = (dealt G (G.t ρ) V).map (shares P V.k a u ω)) :
    let x : Script G := ⟨fun o k => part _ o (shares P V.k a u (u.1, u.2.1) (l.took.getD k 0)), (l.shown.getD · 0)⟩
    ∃ b, χ b = ψ (u.1, u.2.1) o ∧ x.out c = some b ∧ (named a u ρ rid x).Fits a.t.old c deal x ∧ (deal b).Y = (fun l => V.sh (.Y l)) ∧
      (deal b).holds a.t.old (named a u ρ rid x).off = upPoints (a.points u) ∧
      ((named a u ρ rid x).again a.t.old a.h c deal b).map χ =
        (pick (fun ω => a.Agrees u (put u ω)) (u.1, u.2.1)).map fun ω => ψ ω o := by
  intro x
  have hh : a.h ∈ a.t.old := (mem_sdiff.1 ha.2.2.2.1).1
  let off (j : MoulinUnaided.Box.Party G) : MoulinUnaided.Box.Place → Fp := upPlaces (a.off j).1
  have hold (b : β) : (deal b).holds a.t.old off = holdsOf (deal₁ (χ b)) off := by
    funext i p; rw [hd, holdsOf, Dealt.map, total_parts hh]; rfl
  let extra (b : β₁) : Prop := MoulinUnaided.Box.Says ρ (upCoin a.last.g) (holdsOf (deal₁ b) off) a.last.y ∧ ∀ i ∈ G.on ρ ∩ G.C, ∀ p,
    part _ (some a.h) ((deal₁ b).point (some i) p) = part _ (some a.h) ((deal₁ (ψ (u.1, u.2.1) o)).point (some i) p)
  have ext (ω : Join.ModP) : extra (ψ ω o) ↔ ∀ ρ ∈ a.t.to, Engine.Says ρ a.last.g (a.holds (put u ω)) a.last.y ∧
      ∀ c ∈ G.on ρ ∩ G.C, a.dealt (put u ω) (some a.h) (some c) = a.dealt u (some a.h) (some c) := by
    have h1 : holdsOf (deal₁ (ψ ω o)) off = upPoints (a.points (put u ω)) := by rw [hd']; exact holds_eq u hG hk hL ht ω
    have h2 (ω i p) : part _ (some a.h) ((deal₁ (ψ ω o)).point i p) = (a.dealt (put u ω) (some a.h) i).1 (p.map spotNo id) := by
      rw [hd']; exact dealt_part u hG hk hL ht ω _ i p
    simp only [extra, h1, h2, ht, Option.mem_def, Option.some.injEq, forall_eq']
    refine and_congr (forall₂_congr fun i _ => by
      rw [points_some _ out, MoulinUnaided.Proof.Names.said_eq, show (a.entry _ out).given = a.holds _ from rfl]) (forall₂_congr fun i _ => ⟨fun h => Prod.ext (funext fun p => ?_) ?_,
      fun h p => congrFun (congrArg Prod.fst h) _⟩)
    · obtain ⟨p, rfl⟩ := (spotNo_bij.2.sumMap surjective_id) p
      exact h p
    · exact dealt_snd u ω _
  have keeps (ω : Join.ModP) : (ω ∈ Aux (cellStates P (others a)) V ∩ Tr (cellStates P (others a)) V (Open V) ∧ extra (ψ ω o)) ↔
      a.Agrees u (put u ω) := by rw [hv, ext, and_assoc]; rfl
  have k₀ := (keeps (u.1, u.2.1)).2 hu
  obtain ⟨t, b₀, o₀, e₀, law⟩ := (hp _ subset_rfl).script hh (shares P V.k a u) (total_shares u hP hL ha) (shares_off P V.k a u)
    i₁ i₂ i₃ i₄ hf (even P hP _ V rfl) k₀.1
  change x.True _ _ at t
  change x.out _ = _ at o₀
  change ∀ _ _, _ → _ → _ → ((x.redraw _ _).map _).map _ = _ at law
  clear_value x
  have y₀ : (deal b₀).Y = fun l => V.sh (.Y l) := by have := congrArg Dealt.Y (hd b₀); rw [e₀, hd'] at this; exact this.symm
  refine ⟨b₀, e₀, o₀, ⟨t, b₀, o₀, by rw [show (named a u ρ rid x).off = off from rfl, hold, e₀]; exact k₀.2.1⟩, y₀,
    by rw [show (named a u ρ rid x).off = off from rfl, hold, e₀, hd', holds_eq u hG hk hL ht]; rfl, ?_⟩
  rw [← funext fun ω => propext (keeps ω)]
  refine law extra _ k₀.2 (fun _ h => h.1.1) fun x' b t' o' => ?_
  simp only [Named.Fits, t', o', Option.mem_def, Option.some.injEq, exists_eq_left', forall_eq', true_and, extra, ← e₀, ← hold]
  rw [hd, hd]
  rfl

theorem handGiven {ρ} (hG : G.Ok) (hP : P.Ok .reshare) (hL : a.L = P.layout .reshare r (some ρ)) (ht : a.t.to = some ρ) (ok : a.Ok out)
    (hu : a.Agrees u u) : let sh := opened out.told
    (Join.again a u).map (fun u' => (fun j => heldP a u' (some j), entryFrom sh (valsOf a u' out), moveFrom sh (valsOf a u' out))) =
      (unif (Auth Fp × (Fin 982 → F) × (Fin 127 → Auth Fp) × Moving)).map fun (k, β, ψ, mb, ω, α, α') =>
        (fun j => heldP a u (some j) + curve Fp ρ (k - heldP a u none) ψ j,
          (entryFrom sh (0 : Layout.Out → Fp)).plus k β, (moveFrom sh (0 : Layout.Out → Fp)).plus k.v.s.1 mb ω α α') := by
  obtain ⟨V, v1, v2, v3, -, -, rfl, v7, v8⟩ := view_of hP hL ok
  have hh : a.h ∈ a.t.old := (mem_sdiff.1 ok.2.2.2.1).1
  rw [← v1] at hP hL
  obtain ⟨b, e₀, o, f, y, p, law⟩ := keying' u hG hP (.inr v1) hL ht ok hu 0 v8
    (fun ω => image_handing (shares P V.k a u ω) ρ V.g) (image_handing _ _ _) (image_handing _ _ _)
    (fun ω => image_handing _ _ _) (takes_handing hG _ _) (plays_handing hG subset_rfl v1 ρ) (·.deal) (·.deal) (fun _ => rfl) fun _ => rfl
  rw [v3.1] at o f law
  have h2 := handValues (N := named a u ρ 0 _) hG hh o f
  have z1 : (b.entry.map fun _ => (0 : Fp)) = entryFrom V.sh 0 :=
    (entry_zero _ _).symm.trans ((congrArg (Loading.map _) (congrArg ReshareOut.entry e₀)).trans ((entry_zero _ _).trans (entryFrom_zero ..)))
  have z2 : (b.move.map fun _ => (0 : Fp)) = moveFrom V.sh 0 :=
    (move_zero _ _).symm.trans ((congrArg (Conversion.map _) (congrArg ReshareOut.move e₀)).trans ((move_zero _ _).trans (moveFrom_zero ..)))
  rw [z1, z2, p] at h2
  have h1 := congrArg (PMF.map fun (b : ReshareOut G (Parts a.t.old)) => ((fun j p => holdsOf b.deal (fun j => upPlaces (a.off j).1) (some j)
    (.inl p) : MoulinUnaided.Box.Party G → Auth Fp), b.entry.map (total _), b.move.map (total _))) law
  rw [PMF.map_comp, PMF.map_comp] at h1
  intro sh
  rw [show sh = V.sh from opened_outs P V, Join.again, PMF.map_comp]
  refine Eq.trans (congrArg (PMF.map · _) (funext fun ω => ?_)) (h1.symm.trans (Eq.trans (congrArg (PMF.map · _) (funext fun b => ?_)) h2))
  · refine Prod.ext (funext₂ fun j p => (congrFun₂ (holds_eq u hG (.inr v1) hL ht ω) (some j) (.inl p)).symm) (Prod.ext ?_ ?_)
    · exact (congrArg (entryFrom V.sh) (vals_eq ok ω)).trans ((entryFrom_map ..).symm.trans (congrArg (Loading.map _) (entryFrom_map ..).symm))
    · exact (congrArg (moveFrom V.sh) (vals_eq ok ω)).trans ((moveFrom_map ..).symm.trans (congrArg (Conversion.map _) (moveFrom_map ..).symm))
  · have e : (total a.t.old ∘ parts a.t.old : MoulinUnaided.Box.Sh G → Fp) = value a.t.old := funext (total_parts hh)
    exact Prod.ext (funext₂ fun j p => congrArg (· + _) (total_parts hh _)) (Prod.ext ((entry_comp ..).trans (congrArg (Loading.map · _) e))
      ((move_comp ..).trans (congrArg (Conversion.map · _) e)))
attribute [local irreducible] keygen MoulinUnaided.Box.whole keyOf curve Proof.modP in
theorem makeGiven {ρ} (hG : G.Ok) (hP : P.Ok .keygen) (hL : a.L = P.layout .keygen (G.cls ρ).row (some ρ)) (ht : a.t.to = some ρ)
    (ho : a.t.old = G.on ρ) (ok : a.Ok out) (hu : a.Agrees u u) : let sh := opened out.told; let Δ : Auth Fp := fun p => sh (.Δ p)
    (Join.again a u).map (fun u' => (fun j => heldP a u' (some j) + Δ, moveFrom sh (valsOf a u' out), teeFrom sh (valsOf a u' out))) =
      (unif (Signs × Proof.Quotient × (Fin 3 → Fp) × (Fin 127 → Auth Fp) × Moving × F × (Fin 256 × Fin 2 → F))).map
        fun (e, qm, tk, ψ, (mb, ω, α, α'), β, β') => let s := keyOf e; let r := (G.cls ρ).row
        (fun j => heldP a u (some j) + Δ + curve Fp ρ (MoulinUnaided.Box.whole r s tk - (heldP a u none + Δ)) ψ j,
          (moveFrom sh (0 : Layout.Out → Fp)).plus (Proof.modP s).1 mb ω α α', (teeFrom sh (0 : Layout.Out → Fp)).plus r s qm β β') := by
  obtain ⟨V, v1, v2, v3, v4, v5, rfl, v7, v8⟩ := view_of hP hL ok
  have hh : a.h ∈ a.t.old := (mem_sdiff.1 ok.2.2.2.1).1
  rw [← v1] at hP hL
  obtain ⟨b, e₀, o, f, y, p, law⟩ := keying' u hG hP (.inl v1) hL ht ok hu 0 v8
    (fun ω => image_making (shares_one P V.k a u ω) ρ V.g) (image_making parts_one _ _) (image_making (value_one _) _ _)
    (fun ω => image_making (φ_one _ ω) _ _) (takes_making hG _ _)
    (plays_making hG subset_rfl v4 (v5 nofun) v1 v2) (·.deal) (·.deal) (fun _ => rfl) fun _ => rfl
  rw [v3.1] at o f law
  have h2 := makeValues (N := named a u ρ 0 _) (h := a.h) hG (ho ▸ hh) o (ho ▸ f)
  have z0 : b.Δ = fun p => V.sh (.Δ p) := congrArg (·.Δ) e₀
  have z1 : (b.move.map fun _ => (0 : Fp)) = moveFrom V.sh 0 :=
    (move_zero _ _).symm.trans ((congrArg (Conversion.map _) (congrArg KeygenOut.move e₀)).trans ((move_zero _ _).trans (moveFrom_zero ..)))
  have z2 : (b.tee.map fun _ => (0 : Fp)) = teeFrom V.sh 0 :=
    (tee_zero _ _).symm.trans ((congrArg (Image.map _) (congrArg KeygenOut.tee e₀)).trans ((tee_zero _ _).trans (teeFrom_zero ..)))
  dsimp only at h2
  rw [show G.on (named a u ρ 0 _).ρ = a.t.old from ho.symm, z0, z1, z2, p] at h2
  have h1 := congrArg (PMF.map fun (b : KeygenOut G (Parts a.t.old)) => ((fun j p => holdsOf b.deal (fun j => upPlaces (a.off j).1) (some j)
    (.inl p) + b.Δ p : MoulinUnaided.Box.Party G → Auth Fp), b.move.map (total _), b.tee.map (total _))) law
  rw [PMF.map_comp, PMF.map_comp] at h1
  intro sh Δ
  rw [show Δ = fun p => V.sh (.Δ p) from congrArg (fun s p => s (Lab.Δ p)) (opened_outs P V), show sh = V.sh from opened_outs P V, Join.again, PMF.map_comp]
  refine Eq.trans (congrArg (PMF.map · _) (funext fun ω => ?_)) (h1.symm.trans (Eq.trans (congrArg (PMF.map · _) (funext fun b => ?_)) h2))
  · refine Prod.ext (funext₂ fun j p => congrArg (· + _) (congrFun₂ (holds_eq u hG (.inl v1) hL ht ω) (some j) (.inl p)).symm) (Prod.ext ?_ ?_)
    · exact (congrArg (moveFrom V.sh) (vals_eq ok ω)).trans ((moveFrom_map ..).symm.trans (congrArg (Conversion.map _) (moveFrom_map ..).symm))
    · exact (congrArg (teeFrom V.sh) (vals_eq ok ω)).trans ((teeFrom_map ..).symm.trans (congrArg (Image.map _) (teeFrom_map ..).symm))
  · have e : (total a.t.old ∘ parts a.t.old : MoulinUnaided.Box.Sh G → Fp) = value a.t.old := funext (total_parts hh)
    exact Prod.ext (funext₂ fun j p => congrArg (· + _ + _) (total_parts hh _)) (Prod.ext ((move_comp ..).trans (congrArg (Conversion.map · _) e))
      ((tee_comp ..).trans (congrArg (Image.map · _) e)))
theorem keyingGiven {ρ} {β : Type} (hG : G.Ok) (ht : a.t.to = some ρ) (hh : a.h ∈ a.t.old) (hub : a.lo none = 0) (hu : a.Agrees u u)
    (Φ : Secrets → β) (hΦ : ∀ (ω : Join.ModP) y, Φ (ω.1, ω.2, y) = Φ (put u ω)) :
    (Common.given prior (a.Agrees u)).map (fun u' => (Φ u', upMv u'.2.2.2, fun i => upMv (a.holds u' i).2)) =
      ((Join.again a u).map Φ).bind fun b => (each _ fun _ => gauss sW).bind fun wm => (each _ fun _ => gauss sW).bind fun wb =>
        (unif (Fin 127 → Mv Fq)).bind fun ψ => .pure (b, (wm, wb), fun i => upMv (a.holds u i).2 + curve Fq ρ (Mv.modq (wm, wb) - (upMv u.2.2.2).modq) ψ i) := by
  let N := named a u ρ 0 ⟨0, 0⟩
  have w (u' : Secrets) : (looseOf a u').wide a.h = upMv u'.2.2.2 := by
    show upMv (a.loose u' (some a.h)).2.2 = _; rw [Account.loose, if_pos rfl]
  have h1 := congrArg (PMF.map fun z : β × WideInputs G => (z.1, z.2.wide a.h, N.heldQ a.t.old z.2)) (Join.keying_law hu hG ht Φ hΦ)
  rw [PMF.map_comp, PMF.map_bind] at h1
  refine Eq.trans (congrArg (PMF.map · _) (funext fun u' => ?_)) (h1.trans (congrArg _ (funext fun b => ?_)))
  · exact Prod.ext rfl (Prod.ext (w u').symm (funext fun i => (heldQ_eq hG ht hub u u' 0 _ i).symm))
  have h2 := congrArg (PMF.map fun z : (MoulinUnaided.Box.Party G → Mv ℤ) × (MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → Mv Fq) =>
    (b, z.1 a.h, fun i => ∑ j ∈ a.t.old, z.2 j i + N.offq i)) (wideGives G (looseOf a u) a.h ρ hG)
  rw [PMF.map_comp] at h2
  rw [PMF.map_comp]
  refine Eq.trans h2 ?_
  simp only [bind, PMF.map_bind, pure, PMF.pure_map, update_self, sum_add_distrib, sum_ite_eq', if_pos hh, w]
  refine congrArg _ (funext fun wm => congrArg _ (funext fun wb => congrArg _ (funext fun ψ => congrArg _ ?_)))
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  exact (add_right_comm _ _ _).trans (congrArg (· + _) (heldQ_eq hG ht hub u u 0 ⟨0, 0⟩ i))
end Block.Joined.Names
