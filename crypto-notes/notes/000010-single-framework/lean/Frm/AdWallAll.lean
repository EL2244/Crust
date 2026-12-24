import Frm.AdWallMain
namespace Frm.Ad.Eng.All
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Comp.Ls (simSys)
open Frm.Lss (msum msum_cons)
open Frm.Ad.Mut (told bY DT SgT dA_embY bY_falls)
set_option linter.unusedSectionVars false
variable {K Pt L X O Y : Type} [CommRing K] [Mod K X] [Mod K O]

variable (σ : SgT Pt L X O Y) (r : Req Pt L X O) (Js : List (List Pt)) (a : Pt → K)
/-- Ask σ for the opening shares of the members of the set, for the public data p and the opened value y. -/
noncomputable def first (p : Y) (y : O) : Dist ((DT Pt L X O Y × σ.τ) × Sm Pt L X O) :=
  (σ.step σ.t0 (.inl (.inl .tags))).run (bY p) ([], r.W.map (·, r, y), [])
/-- Ask σ for the shares of a block, and add them with the weights a. -/
def peeks (t : σ.τ) : List Pt → BP Pt L X O Unit Y (X × σ.τ)
  | [] => .ret (0, t)
  | i :: J => (σ.step t (.inl (.inl (.peek 0 i)))).bind fun x => (peeks x.2 J).map fun s => (a i ⋆ shr K x.1 + s.1, s.2)
noncomputable def after (p : Y) (z : (DT Pt L X O Y × σ.τ) × Sm Pt L X O) (J : List Pt) : Dist X :=
  ((peeks σ a z.1.2 J).run (bY p) (J, z.2.2)).map (·.1.1)
noncomputable def each (p : Y) (z : (DT Pt L X O Y × σ.τ) × Sm Pt L X O) : List (List Pt) → Dist X
  | [] => .pure 0
  | J :: l => (after σ a p z J).bind fun s => (each p z l).map (s + ·)
/-- **The inverter** gets the public data p and the opened value y alone. It asks σ for the opening shares, then corrupts each block
in a run of its own from this point. -/
noncomputable def inverter (p : Y) (y : O) : Dist X := (first σ r p y).bind fun z => each σ a p z Js

abbrev TP (Pt L X O α : Type) := Prog (QQ Pt L X O Empty) (AA Pt O L X O Empty) α
abbrev TY (Pt L X O Y α : Type) := Prog (QQ Pt L X O Unit) (AA Pt Y L X O Y) α
def opns : List Pt → TY Pt L X O Y Unit
  | [] => .ret ()
  | i :: l => (opns l).bind fun _ => .ask (.inl (.inl (.opn i r))) fun _ => .ret ()
def falls : List Pt → TY Pt L X O Y Unit
  | [] => .ret ()
  | i :: l => (falls l).bind fun _ => .ask (.inl (.inr i)) fun _ => .ret ()
def shares : List Pt → TY Pt L X O Y X
  | [] => .ret 0
  | i :: J => .ask (.inr (.inl (.inl (.peek 0 i)))) fun x => (shares J).map (a i ⋆ shr K (adv x) + ·)
/-- Deliver the list e to party i, and read the value that it accepts. -/
def fetch (i : Pt) (e : Pt → O) : TY Pt L X O Y (Option O) :=
  .ask (.inr (.inl (.inl (.take i r e)))) fun _ => .ask (.inl (.inl (.get i r))) fun x =>
    .ret (match x with | .inl (.inl (.val o)) => o | _ => none)
noncomputable def part (b : DT Pt L X O Y) (J : List Pt) : O := msum K J fun j => a j ⋆ ent K j b
def Fits (φ : X → O) (y : O) (b : DT Pt L X O Y) (J : List Pt) (s : X) : Prop := msum K Js (part a b) = y ∧ φ s = part a b J
/-- All members open, the block J is corrupted, the opening shares are delivered to i, and the shares of J are compared with the
opening shares and the value that i accepts. -/
noncomputable def test (Y : Type) (φ : X → O) (i : Pt) (J : List Pt) : TY Pt L X O Y Bool :=
  .ask (.inl (.inl (.info i 0))) fun _ => (opns r r.W).bind fun _ => .ask (.inr (.inl (.inl .tags))) fun b =>
    (falls J).bind fun _ => (shares a J).bind fun s => (fetch r i fun j => ent K j (adv b)).map fun o =>
      decide (∃ y, o = some y ∧ Fits Js a φ y (adv b) J s)

/-- The parties of the list may be corrupted one after another. -/
def Chain (fit : List Pt → Prop) : List Pt → Prop
  | [] => True
  | i :: l => fit (i :: l) ∧ Chain fit l
/-- What the parties ask for, and how their opening shares give the value. -/
structure Setup (S : Sch K Pt X O) (B : BoxPar Pt X O) (φ : X → O) (r : Req Pt L X O) (Js : List (List Pt)) (a : Pt → K) : Prop where
  ne : Js.flatten ≠ []
  G : r.G = [0]
  fn : r.fn = fun v => φ (v 0)
  mem : ∀ i ∈ Js.flatten, i ∈ r.W
  out : ∀ J ∈ Js, ∃ i ∈ r.W, i ∉ J
  q : B.Q r.W
  adm : B.adm r.G r.fn
  fit : ∀ J ∈ Js, Chain S.fit J
  sum : ∀ e y, S.ShO e y → msum K Js.flatten (fun i => a i ⋆ e i) = y

variable {S : Sch K Pt X O} {B : BoxPar Pt X O} {φ : X → O} {ψ : X → Y} {μ : Dist X} {r Js a}
noncomputable abbrev idl (S : Sch K Pt X O) (B : BoxPar Pt X O) (ψ : X → Y) (μ : Dist X) :=
  simSys σ.step (dH (L := L) (told Pt ψ μ) S B) (dA (told Pt ψ μ) S B)
theorem id_opns (h : Setup S B φ r Js a) (x : X) (t) : ∀ (l : List Pt), (∀ i ∈ l, i ∈ r.W) → ∀ G,
    ((opns r l).run (idl σ S B ψ μ) (t, ([], (⟨c1 ψ x, [], []⟩, x)))).E G = G ((), (t, ([], (⟨c1 ψ x, l.map (·, r, φ x), []⟩, x))))
  | [], _, G => E_ret _ _ _ _
  | i :: l, hl, G => by
    rw [opns, E_run_bind, id_opns h x t l fun j m => hl j (List.mem_cons_of_mem _ m)]
    simp only [E_ask, E_ret, simSys, Few.two, E_map]
    rw [dH_inl, E_map, bH_opn, if_pos ⟨m0 i, hl i List.mem_cons_self, h.q, h.adm⟩, h.G]
    exact (E_all _ _ _).trans (by simp only [if_true, h.fn, Cache.val, c1_0, Option.map_some, Option.getD_some, List.map_cons])
theorem id_info (i : Pt) (x : X) (t G) : (idl σ S B ψ μ (t, ([], (⟨fun _ => none, [], []⟩, x))) (.inl (.inl (.info i 0)))).E G =
    G (.inl (.inl (.pub (some (ψ x)))), (t, ([], (⟨c1 ψ x, [], []⟩, x)))) := by
  refine (E_map _ _ _).trans ((E_map _ _ _).trans ?_)
  rw [dH_inl, E_map, bH_info]; exact (E_read _ _ _ _).trans (by simp only [keep0, c1_0, Option.map_some])
theorem id_falls (t) (z) : ∀ (l : List Pt), Chain S.fit l → ∀ G,
    ((falls l).run (idl σ S B ψ μ) (t, ([], z))).E G = G ((), (t, (l, z)))
  | [], _, G => E_ret _ _ _ _
  | i :: l, hl, G => by
    rw [falls, E_run_bind, id_falls t z l hl.2]
    simp only [E_ask, E_ret, simSys, Few.two, E_map]
    rw [dH_inr, if_pos hl.1, E_pure]
theorem id_adv (c : Cache Y X) (x : X) (t s q G) : (idl σ S B ψ μ (t, emb c x s) (.inr q)).E G =
    ((σ.step t q).run (bY (ψ x)) s).E fun p => G (.inr p.1.1, (p.1.2, emb c x p.2)) := by
  simp only [simSys, Few.two, E_map, wrap]
  exact Prog.run_map (emb c x) (dA_embY (S := S) (B := B) (ψ := ψ) (μ := μ) _ _) _ s _
theorem id_shares (c : Cache Y X) (x : X) : ∀ (J : List Pt) (t s) (F) (G : X → Rat), (∀ v t z, F (v, (t, emb c x z)) ≤ G v) →
    ((shares a J).run (idl σ S B ψ μ) (t, emb c x s)).E F ≤ ((peeks σ a t J).run (bY (ψ x)) s).E fun p => G p.1.1
  | [], _, _, F, G, h => by simp only [shares, peeks, E_ret]; exact h _ _ _
  | i :: J, t, s, F, G, h => by
    simp only [shares, peeks, E_ask, E_run_bind, E_run_map]
    rw [id_adv]
    exact E_mono _ fun (p : (DT Pt L X O Y × σ.τ) × Sm Pt L X O) =>
      id_shares c x J p.1.2 p.2 _ (fun s => G (a i ⋆ shr K p.1.1 + s)) fun _ _ _ => h _ _ _
/-- F_open gives a party the true value or nothing. -/
theorem id_fetch (h : Setup S B φ r Js a) (x : X) (i e t s) (G : Option O → Rat) {c : Rat} (h0 : 0 ≤ c) (h1 : G none ≤ c)
    (h2 : G (some (φ x)) ≤ c) : ((fetch r i e).run (idl σ S B ψ μ) (t, emb (c1 ψ x) x s)).E (fun p => G p.1) ≤ c := by
  rw [fetch, E_ask, id_adv]
  refine E_le_const _ h0 fun p _ => ?_
  simp only [E_ask, E_ret, simSys, Few.two, E_map, emb]
  rw [dH_inl, E_map, bH_get]
  dsimp only; split
  · simpa only [h.fn, Cache.val, c1_0, Option.map_some, Option.getD_some] using h2
  · exact h1
theorem ideal_test (h : Setup S B φ r Js a) (i : Pt) {J} (hJ : J ∈ Js) :
    ((test r Js a Y φ i J).out (σ.on (boxA S.fit B (told Pt ψ μ))).sys).E ind ≤
      μ.E fun x => (first σ r (ψ x) (φ x)).E fun p => (after σ a (ψ x) p J).E fun s => ind (decide (Fits Js a φ (φ x) p.1.1 J s)) := by
  rw [Prog.out, ideal_eq]
  show (((((μ.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt Y L X O), s)).map fun s => (([] : List Pt), s)).map
    fun s => (σ.t0, s)).bind ((test r Js a Y φ i J).run (idl σ S B ψ μ))).map Prod.fst).E ind ≤ _
  simp only [E_map, E_bind, test, E_ask, E_run_bind, E_run_map, first, after]
  refine E_mono _ fun x => ?_
  rw [id_info]; dsimp only
  rw [id_opns σ h x _ _ fun _ m => m]; dsimp only
  refine leL (id_adv σ (c1 ψ x) x _ ([], r.W.map (·, r, φ x), []) _ _) (E_mono_supp fun p hp => ?_)
  have e : p.2.1 = [] := bY_falls _ _ _ hp
  simp only [emb, e]
  rw [id_falls σ _ _ J (h.fit J hJ)]
  refine id_shares σ (c1 ψ x) x J _ (J, p.2.2) _ (fun s => ind (decide (Fits Js a φ (φ x) p.1.1 J s))) fun v t z => ?_
  refine id_fetch σ h x i _ t z (fun o => ind (decide (∃ y, o = some y ∧ Fits Js a φ y p.1.1 J v))) (ind_nonneg _) ?_ ?_
  · simp only [reduceCtorEq, false_and, exists_false, decide_false, ind_false]; exact ind_nonneg _
  · exact le_of_eq' (congrArg ind (decide_eq_decide.2 ⟨fun ⟨_, e, k⟩ => by cases e; exact k, fun k => ⟨_, rfl, k⟩⟩))

theorem ib (b : Bool) : 0 ≤ ind b ∧ ind b ≤ 1 := ⟨ind_nonneg b, ind_le_one b⟩
theorem each_le (add : ∀ u v, φ (u + v) = φ u + φ v) (z : φ 0 = 0) (y : Y) (p) (e : List Pt → O) : ∀ l : List (List Pt),
    lsum l (fun J => (after σ a y p J).E (fun s => ind (decide (φ s = e J))) + -1) + 1 ≤
      (each σ a y p l).E fun s => ind (decide (φ s = msum K l e))
  | [] => by simp [each, msum, z]
  | J :: l => by
    have ih := each_le add z y p e l
    have h1 := ar _ _ (E_le_const (after σ a y p J) (by decide) fun s _ => (ib (decide (φ s = e J))).2)
      (E_le_const (each σ a y p l) (by decide) fun s _ => (ib (decide (φ s = msum K l e))).2)
    have h2 : (after σ a y p J).E (fun s => ind (decide (φ s = e J))) * (each σ a y p l).E (fun s => ind (decide (φ s = msum K l e))) ≤
        (each σ a y p (J :: l)).E fun s => ind (decide (φ s = msum K (J :: l) e)) := by
      simp only [each, E_bind, E_map]
      rw [← E_mul_right]
      refine E_mono _ fun s => ?_
      rw [← E_mul_left]
      refine E_mono _ fun s' => ?_
      by_cases c : φ s = e J
      · by_cases c' : φ s' = msum K l e
        · simp [add, c, c', msum_cons]
        · simp only [c', decide_false, ind_false, Rat.mul_zero]; exact (ib _).1
      · simp only [c, decide_false, ind_false, Rat.zero_mul]; exact (ib _).1
    rw [lsum_cons]; grind
theorem E_low {β : Type} (d : Dist β) {g : β → Rat} {c : Rat} (hc : c ≤ 0) : d.E g + c ≤ d.E fun b => g b + c := by
  rw [E_add, E_const]
  have := Rat.mul_nonneg (a := 1 - d.mass) (b := -c) (by have := d.mass_le_one; grind) (by grind); grind

/-- A simulator that passes each test up to δ gives a preimage, with a loss of δ for each block. -/
theorem of_passes {δ : Rat} (lin : Lin K r.G r.fn) (h : Setup S B φ r Js a)
    (hσ : ∀ J ∈ Js, ∃ i, 1 - δ ≤ ((test r Js a Y φ i J).out (σ.on (boxA S.fit B (told Pt ψ μ))).sys).E ind) :
    1 - Js.length * δ ≤ μ.E fun x => (inverter σ r Js a (ψ x) (φ x)).E fun s => ind (decide (φ s = φ x)) := by
  let f := fun (x : X) (p : (DT Pt L X O Y × σ.τ) × Sm Pt L X O) (J : List Pt) =>
    (after σ a (ψ x) p J).E fun s => ind (decide (Fits Js a φ (φ x) p.1.1 J s))
  have low : ∀ J ∈ Js, 1 - δ ≤ μ.E fun x => (first σ r (ψ x) (φ x)).E fun p => f x p J := fun J hJ =>
    let ⟨i, hi⟩ := hσ J hJ; Rat.le_trans hi (ideal_test σ h i hJ)
  have z : φ 0 = 0 := by have := Lin.zero lin; rwa [h.fn] at this
  have add : ∀ u v, φ (u + v) = φ u + φ v := fun u v => by
    have := lin.lin (fun _ => u) (fun _ => v) 1
    simpa only [h.fn, Mod.one_smul] using this
  have len : (1 : Rat) - Js.length ≤ 0 := by
    have : (1 : Rat) ≤ Js.length := by exact_mod_cast List.length_pos_iff.2 fun e : Js = [] => h.ne (by rw [e]; rfl)
    grind
  have key : (μ.E fun x => (first σ r (ψ x) (φ x)).E fun p => lsum Js (f x p) + (1 - Js.length)) ≤
      μ.E fun x => (inverter σ r Js a (ψ x) (φ x)).E fun s => ind (decide (φ s = φ x)) := by
    refine E_mono _ fun x => ?_
    simp only [inverter, E_bind]
    refine E_mono _ fun p => ?_
    by_cases c : msum K Js (part a p.1.1) = φ x
    · have := each_le σ (a := a) add z (ψ x) p (part a p.1.1) Js
      rw [c, lsum_add, lsum_const] at this
      simp only [f, Fits, c, true_and]; grind
    · have := E_nonneg (each σ a (ψ x) p Js) fun s => (ib (decide (φ s = φ x))).1
      simp only [f, Fits, c, false_and, decide_false, ind_false, E_zero, lsum_zero]; grind
  have s1 := E_mono μ fun x => E_low (first σ r (ψ x) (φ x)) (g := fun p => lsum Js (f x p)) len
  have s2 := E_low μ (g := fun x => (first σ r (ψ x) (φ x)).E fun p => lsum Js (f x p)) len
  have s3 : (μ.E fun x => (first σ r (ψ x) (φ x)).E fun p => lsum Js (f x p)) =
      lsum Js fun J => μ.E fun x => (first σ r (ψ x) (φ x)).E fun p => f x p J := by
    rw [← E_lsum]; exact E_congr _ fun x => E_lsum _ _ fun J p => f x p J
  have s4 := lsum_le low
  rw [lsum_const] at s4
  grind
theorem of_tests {δ : Rat} (lin : Lin K r.G r.fn) (h : Setup S B φ r Js a) {R}
    (hR : ∀ J ∈ Js, ∃ i, 1 ≤ ((test r Js a Y φ i J).out (Res.sys R)).E ind) (hσ : Realizes δ R σ (boxA S.fit B (told Pt ψ μ))) :
    1 - Js.length * δ ≤ μ.E fun x => (inverter σ r Js a (ψ x) (φ x)).E fun s => ind (decide (φ s = φ x)) :=
  of_passes σ lin h fun J hJ => by
    obtain ⟨i, hi⟩ := hR J hJ
    have := hσ _ (test r Js a Y φ i J) ind ib
    exact ⟨i, by grind⟩

end Frm.Ad.Eng.All
