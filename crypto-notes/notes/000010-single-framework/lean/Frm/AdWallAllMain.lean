import Frm.AdWallAll
import Frm.AdPlain
namespace Frm.Ad.Eng.All
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Lss (msum msum_cons msum_congr)
open Frm.Ad.Mut (told DT SgT)
set_option linter.unusedSectionVars false
variable {K Pt L X O Y ρ : Type} [CommRing K] [Mod K X] [Mod K O] {S : Sch K Pt X O} {B : BoxPar Pt X O} {φ : X → O} {ψ : X → Y} {μ : Dist X}
  {D : Dist (Hid Pt X)} {r : Req Pt L X O} {Js : List (List Pt)} {a : Pt → K}

theorem msum_app (f : Pt → O) (u v : List Pt) : msum K (u ++ v) f = msum K u f + msum K v f := by
  induction u with
  | nil => exact (Mod.zero_add (K := K) _).symm
  | cons i u ih => rw [List.cons_append, msum_cons, msum_cons, ih, Mod.add_assoc (K := K)]
theorem msum_flat (f : Pt → O) (l : List (List Pt)) : msum K l (fun J => msum K J f) = msum K l.flatten f := by
  induction l with
  | nil => rfl
  | cons J l ih => rw [List.flatten_cons, msum_app, msum_cons, ih]
theorem ent_map (f : Pt → O) {j : Pt} : ∀ {l : List Pt}, j ∈ l →
    ent K j (.inl (.inl (.tags (l.map fun i => (i, r, f i)))) : DT Pt L X O Y) = f j
  | i :: l, h => by
    by_cases e : i = j
    · simp [ent, e]
    · have := ent_map f ((List.mem_cons.1 h).resolve_left fun x => e x.symm)
      simpa [ent, e] using this

/-- The answers of a system whose parties hold the shares sh, on the calls of the test. -/
structure Honest (st : Step ρ (QQ Pt L X O Unit) (AA Pt Y L X O Y)) (S : Sch K Pt X O) (φ : X → O) (r : Req Pt L X O)
    (y : Y) (sh : Pt → X) (s0 : ρ) (e : List Pt → List (Ent Pt L X O) → ρ) : Prop where
  info : ∀ i G, (st s0 (.inl (.inl (.info i 0)))).E G = G (.inl (.inl (.pub (some y))), e [] [])
  opn : ∀ j ∈ r.W, ∀ l G, (st (e [] l) (.inl (.inl (.opn j r)))).E G = G (.inl (.inl (.bit true)), e [] ((j, r, φ (sh j)) :: l))
  tags : ∀ l G, (st (e [] l) (.inr (.inl (.inl .tags)))).E G = G (.inr (.inl (.inl (.tags l))), e [] l)
  fall : ∀ c i l G, S.fit (i :: c) → (st (e c l) (.inl (.inr i))).E G = G (.inl (.inr ()), e (i :: c) l)
  peek : ∀ c l i G, i ∈ c → (st (e c l) (.inr (.inl (.inl (.peek 0 i))))).E G = G (.inr (.inl (.inl (.share (some (sh i))))), e c l)
  fetch : ∀ c l i v (G : Option O → Rat), Passes S c l i r v →
    ((fetch r i v).run st (e c l)).E (fun x => G x.1) = G (some (S.value r.W v))
section
variable {st : Step ρ (QQ Pt L X O Unit) (AA Pt Y L X O Y)} {p sh s0 e} (H : Honest st S φ r p sh s0 e)
include H
theorem Honest.opns : ∀ l : List Pt, (∀ i ∈ l, i ∈ r.W) → ∀ G,
    ((opns r l).run st (e [] [])).E G = G ((), e [] (l.map fun i => (i, r, φ (sh i))))
  | [], _, G => E_ret _ _ _ _
  | i :: l, hl, G => by
    rw [All.opns, E_run_bind, Honest.opns l fun j m => hl j (List.mem_cons_of_mem _ m)]
    simp only [E_ask, E_ret, H.opn i (hl i List.mem_cons_self), List.map_cons]
theorem Honest.falls (t) : ∀ l : List Pt, Chain S.fit l → ∀ G, ((falls l).run st (e [] t)).E G = G ((), e l t)
  | [], _, G => E_ret _ _ _ _
  | i :: l, hl, G => by
    rw [All.falls, E_run_bind, Honest.falls t l hl.2]
    simp only [E_ask, E_ret, H.fall l i t _ hl.1]
theorem Honest.shares (c t) : ∀ J : List Pt, J ⊆ c → ∀ G,
    ((shares a J).run st (e c t)).E G = G (msum K J fun i => a i ⋆ sh i, e c t)
  | [], _, G => E_ret _ _ _ _
  | i :: J, hJ, G => by
    rw [All.shares, E_ask, H.peek c t i _ (hJ List.mem_cons_self), E_run_map,
      Honest.shares c t J fun j m => hJ (List.mem_cons_of_mem _ m)]; rfl
theorem Honest.passes (hS : S.Ok B) (h : Setup S B φ r Js a) {y} (hy : S.ShO (fun i => φ (sh i)) y) {J} (hJ : J ∈ Js) {i}
    (hi : i ∈ r.W) (ni : i ∉ J) : ((test r Js a Y φ i J).run st s0).E (fun x => ind x.1) = 1 := by
  have lin := (hS.adm _ _ h.adm).1
  let T : List (Ent Pt L X O) := r.W.map fun i => (i, r, φ (sh i))
  have en : ∀ j ∈ r.W, ent K j (.inl (.inl (.tags T)) : DT Pt L X O Y) = φ (sh j) := fun j hj => ent_map _ hj
  have tg : ∀ j ∈ r.W, (j, r, ent K j (.inl (.inl (.tags T)) : DT Pt L X O Y)) ∈ T := fun j hj =>
    List.mem_map.2 ⟨j, hj, by rw [en j hj]⟩
  have cd : S.Code r.W (fun j => ent K j (.inl (.inl (.tags T)) : DT Pt L X O Y)) y := ⟨_, hy, en⟩
  have vl : S.value r.W (fun j => ent K j (.inl (.inl (.tags T)) : DT Pt L X O Y)) = y := by
    rw [Sch.value, dif_pos ⟨y, cd⟩]
    obtain ⟨e', k1, k2⟩ := choose_spec (⟨y, cd⟩ : ∃ y, S.Code r.W _ y)
    exact hS.recover [] hS.start _ h.q _ _ _ _ k1 hy fun j hj _ => (k2 j hj).symm.trans (en j hj)
  have pt : ∀ I ∈ Js, part a (.inl (.inl (.tags T)) : DT Pt L X O Y) I = msum K I fun i => a i ⋆ φ (sh i) := fun I hI =>
    msum_congr fun i hi => by rw [en i (h.mem i (List.mem_flatten.2 ⟨I, hI, hi⟩))]
  have hom : ∀ I : List Pt, φ (msum K I fun i => a i ⋆ sh i) = msum K I fun i => a i ⋆ φ (sh i) := fun I => by
    induction I with
    | nil => have := Lin.zero lin; rwa [h.fn] at this
    | cons i I ih =>
      have := lin.lin (fun _ => msum K I fun i => a i ⋆ sh i) (fun _ => sh i) (a i)
      simp only [h.fn] at this
      rw [msum_cons, msum_cons, Mod.add_comm (K := K), this, ih, Mod.add_comm (K := K)]
  simp only [test, E_ask, E_run_bind, E_run_map, H.info, H.opns _ fun _ m => m, H.tags, H.falls _ J (h.fit J hJ),
    H.shares J _ J fun _ x => x, adv]
  refine (H.fetch J T i _ (fun o => ind (decide (∃ y, o = some y ∧ Fits Js a φ y (.inl (.inl (.tags T)) : DT Pt L X O Y) J
    (msum K J fun i => a i ⋆ sh i)))) ⟨ni, tg i hi, ⟨y, cd⟩, fun j hj => .inr (tg j hj)⟩).trans ?_
  exact congrArg ind (decide_eq_true ⟨y, by rw [vl], by rw [msum_congr pt, msum_flat, h.sum _ _ hy], by rw [pt J hJ, hom]⟩)
end

theorem sho_sh (hS : S.Ok B) (h : Setup S B φ r Js a) {u : Hid Pt X} (hu : ∀ g, S.ZX (u g)) (x : X) :
    S.ShO (fun i => φ (sh S x u i)) (φ x) := by
  have l := hS.adm _ _ h.adm
  have lt : 0 < S.m := l.2 0 (by rw [h.G]; exact List.mem_cons_self)
  have e : (fun i => φ (sh S x u i)) = fun i => r.fn (u · i) + S.ell [] i ⋆ φ x := funext fun j => by
    have := l.1.lin (u · j) (fun _ => x) (S.ell [] j)
    rw [h.fn] at this ⊢; simp only [sh, lt, if_true, this]
  rw [e]; exact hS.push [] hS.start _ _ l.1 u (φ x) hu

noncomputable def plainS (S : Sch K Pt X O) (B : BoxPar Pt X O) (ψ : X → Y) (μ : Dist X) :
    Step (List Pt × (PZ Pt Y L X O × X)) (QQ Pt L X O Unit) (AA Pt Y L X O Y) := (plain S B .zero (told Pt ψ μ) fun x _ => x).sys.step
theorem plainS_hon (c z s q G) : (plainS (L := L) S B ψ μ (c, (z, s)) (.inl (.inl q))).E G =
    ((plainH B c z q).run (kst Pt ψ) s).E fun r => G (.inl (.inl r.1.1), (c, (r.1.2, r.2))) := by
  show (((((plainH B c z q).run (kst Pt ψ) s).map fun r => (r.1.1, (r.1.2, r.2))).map
    fun r => ((.inl r.1 : BB Y O ⊕ Unit), (c, r.2))).map fun r => ((.inl r.1 : AA Pt Y L X O Y), r.2)).E G = _
  simp only [E_map]
theorem plainS_net (c z s q G) : (plainS (L := L) S B ψ μ (c, (z, s)) (.inr (.inl (.inl q)))).E G =
    G (.inr (.inl (.inl (ans S c z.sh z.tags z.got q).1)), (c, ({ z with got := (ans S c z.sh z.tags z.got q).2 }, s))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _))))
theorem plain_honest (h : Setup S B φ r Js a) (x : X) (u : Hid Pt X) :
    Honest (plainS S B ψ μ) S φ r (ψ x) (sh S x u) ([], ({ sh := S.deal (fun _ => x) u }, x))
      fun c l => (c, ({ c := c1 ψ x, sh := S.deal (fun _ => x) u, tags := l }, x)) where
  info i G := by
    rw [plainS_hon, plainH, E_run_map]
    exact (E_read _ _ _ _).trans (by simp only [keep0, c1_0, Option.map_some])
  opn j hj l G := by
    rw [plainS_hon, plainH, if_pos ⟨m0 j, hj, h.q, h.adm⟩, E_run_map, h.G]
    exact (E_all _ _ _).trans (by simp only [if_true, h.fn]; rfl)
  tags l G := plainS_net _ _ _ _ _
  fall c i l G f := by
    show ((if S.fit (i :: c) then Dist.pure ((.inr () : BB Y O ⊕ Unit), (i :: c, (_ : PZ Pt Y L X O × X))) else .zero).map
      fun r => ((.inl r.1 : AA Pt Y L X O Y), r.2)).E G = _
    rw [if_pos f, E_map, E_pure]
  peek c l i G m := (plainS_net _ _ _ _ _).trans (by simp only [ans, m, if_true]; rfl)
  fetch c l i v G m := by
    rw [fetch, E_ask, plainS_net]
    simp only [ans, if_pos m, E_ask, plainS_hon, plainH, E_ret, put_self, look, List.find?_cons, decide_true, Option.map_some]
/-- The layer on an ordinary dealer passes each test. -/
theorem plain_passes (hS : S.Ok B) (hD : S.Fair D) (mD : D.mass = 1) (mμ : μ.mass = 1) (h : Setup S B φ r Js a) {J} (hJ : J ∈ Js) {i}
    (hi : i ∈ r.W) (ni : i ∉ J) : ((test r Js a Y φ i J).out (plain S B D (told Pt ψ μ) fun x _ => x).sys).E ind = 1 := by
  show ((((D.bind fun u => μ.map fun s => (({ sh := S.deal (fun _ => s) u } : PZ Pt Y L X O), s)).map
    fun s => (([] : List Pt), s)).bind ((test r Js a Y φ i J).run (plainS S B ψ μ))).map Prod.fst).E ind = _
  simp only [E_map, E_bind]
  rw [E_congr_supp (g := fun _ => 1) fun u hu => (E_congr _ fun x => (plain_honest h x u).passes hS h
    (sho_sh hS h (hD.zero u hu) x) hJ hi ni).trans mμ]
  exact mD
/-- **The obstacle at every degree, on an ordinary dealer.** The opening shares of the parties of the blocks Js give the value, and each
block may be corrupted. A simulator for the MPC layer with error δ, which may read the public data ψ x, gives a preimage of y = φ x
from ψ x and y alone, with a loss of δ for each block. -/
theorem wall_plain {δ : Rat} (hS : S.Ok B) (hD : S.Fair D) (mD : D.mass = 1) (mμ : μ.mass = 1) (h : Setup S B φ r Js a)
    (σ : SgT Pt L X O Y) (hσ : Realizes δ (plain S B D (told Pt ψ μ) fun x _ => x) σ (boxA S.fit B (told Pt ψ μ))) :
    1 - Js.length * δ ≤ μ.E fun x => (inverter σ r Js a (ψ x) (φ x)).E fun s => ind (decide (φ s = φ x)) :=
  of_tests σ (hS.adm _ _ h.adm).1 h (fun J hJ =>
    let ⟨i, hi, ni⟩ := h.out J hJ; ⟨i, le_of_eq' (plain_passes hS hD mD mμ h hJ hi ni).symm⟩) hσ

end Frm.Ad.Eng.All
