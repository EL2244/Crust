import Frm.AdWallAllInst
import Frm.AdMut
namespace Frm.Ad.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Ad.Eng
open Comp.Ls (simSys)
open Frm.Lss (weights msum_congr vanish vanish_mem coef coef_spec)
set_option linter.unusedSectionVars false
variable {K Pt L X O α : Type} [CommRing K] [Mod K X] [Mod K O] {pt inv : Pt → K} {d f m : Nat} {B : BoxPar Pt X O} {φ : X → O}
  {μ : Dist X} {D : Dist (Hid Pt X)} {δ ε : Rat}

/-- The dealer draws polynomials of degree d with constant term 0. -/
def Polys (pt : Pt → K) (d : Nat) (D : Dist (Hid Pt X)) : Prop := D.mass = 1 ∧ ∀ u, D.Supp u → ∃ ρ, ∀ i, u 0 i = poly pt d ρ i
theorem polys_uniform {xs : List X} (hx : xs ≠ []) : Polys pt d (uniform xs pt d m) :=
  ⟨uniform_mass hx d, fun u hu => by obtain ⟨ρ, _, rfl⟩ := supp_map hu; exact ⟨_, fun _ => rfl⟩⟩
theorem sh_eq (hm : 0 < m) (x : X) {u : Hid Pt X} {ρ} (h : ∀ i, u 0 i = poly pt d ρ i) (j) :
    sh (shamirLe X O pt inv d f m) x u j = x + poly pt d ρ j := by
  show u 0 j + (1 : K) ⋆ (if 0 < m then x else 0) = _
  rw [if_pos hm, Mod.one_smul, h, Mod.add_comm (K := K)]

def falls (c : List Pt) : All.TP Pt L X O (List (Pt × Eng.AA Pt O L X O Empty)) := each (fun i => .inl (.inr i)) c
variable {S : Sch K Pt X O}
theorem E_falls (hS : S.fit = fun c => c.length ≤ f) {c : List Pt} (h : c.length ≤ f) (z) (G) :
    ((falls (L := L) c).run (realS (keyed Pt φ μ) S B) ([], z)).E G = G (c.map fun i => (i, .inl (.inr ())), (c.reverse, z)) := by
  refine (E_each (st := realS (keyed Pt φ μ) S B) (fun _ => .inl (.inr ())) (fun p => (p, z)) (fun l p => l.length + p.length ≤ f)
    (fun i l p k => ⟨by simp only [List.length_cons] at k ⊢; omega, fun G => ?_⟩) c [] (by simpa using h) G).trans (by simp)
  rw [realS_fall, hS, if_pos (by simp only [List.length_cons] at k ⊢; omega), E_map, E_pure]
theorem real_out (T : All.TP Pt L X O α) (g : α → Rat) : (T.out (engine S B D (keyed Pt φ μ)).sys).E g = D.E fun u => μ.E fun x =>
    (T.run (realS (keyed Pt φ μ) S B) ([], (⟨fun _ => none, fun _ => [], u, [], fun _ => []⟩, x))).E fun r => g r.1 := by
  show ((((D.bind fun u => μ.map fun s => ((⟨fun _ => none, fun _ => [], u, [], fun _ => []⟩ : Z Pt O L X O), s)).map
    fun s => (([] : List Pt), s)).bind (T.run (realS (keyed Pt φ μ) S B))).map Prod.fst).E g = _
  simp only [E_map, E_bind]
noncomputable def idS (σ : Sg Pt L X O) (S : Sch K Pt X O) (B : BoxPar Pt X O) (φ : X → O) (μ : Dist X) :=
  simSys σ.step (dH (L := L) (keyed Pt φ μ) S B) (Eng.dA (keyed Pt φ μ) S B)
theorem ideal_out (σ : Sg Pt L X O) (T : All.TP Pt L X O α) (g : α → Rat) (i : Pt) (k : _ → All.TP Pt L X O α) :
    ((Prog.ask (.inl (.inl (.info i 0))) k).out (σ.on (boxA S.fit B (keyed Pt φ μ))).sys).E g = μ.E fun x =>
      ((k (.inl (.inl (.pub (some (φ x)))))).run (idS σ S B φ μ) (σ.t0, Eng.emb (c1 φ x) x ([], [], []))).E fun r => g r.1 := by
  rw [Prog.out, ideal_eq]
  show (((((μ.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt O L X O), s)).map fun s => (([] : List Pt), s)).map
    fun s => (σ.t0, s)).bind ((Prog.ask (.inl (.inl (.info i 0))) k).run (idS σ S B φ μ))).map Prod.fst).E g = _
  simp only [E_map, E_bind]
  refine E_congr _ fun x => ?_
  rw [E_ask]
  simp only [idS, simSys, Few.two, E_map]
  exact dH_info x _
/-- The simulator beside F_open, on calls that read no record. -/
noncomputable def blind (σ : Sg Pt L X O) (fit : List Pt → Prop) : Step (σ.τ × Sm Pt L X O) (QQ Pt L X O Empty) (Eng.AA Pt O L X O Empty) :=
  fun s q => match q with
  | .inl (.inl _) => .zero
  | .inl (.inr i) => if fit (i :: s.2.1) then .pure (.inl (.inr ()), (s.1, (i :: s.2.1, s.2.2))) else .zero
  | .inr q => (wrap σ.step Eng.bA s q).map fun r => (.inr r.1, r.2)
def Quiet (q : QQ Pt L X O Empty) : Prop := ∀ h, q ≠ .inl (.inl h)
theorem blind_step (σ : Sg Pt L X O) (c x) (s : σ.τ × Sm Pt L X O) (q) (k : Quiet q) (G) :
    (idS σ S B φ μ (s.1, Eng.emb c x s.2) q).E G = (blind σ S.fit s q).E fun r => G (r.1, (r.2.1, Eng.emb c x r.2.2)) := by
  rcases q with (h | i) | q
  · exact absurd rfl (k h)
  · refine (E_map _ _ _).trans ((E_map _ _ _).trans ?_)
    show (dH (keyed Pt φ μ) S B (s.2.1, _) (.inr i)).E _ = _
    rw [dH_inr]; simp only [blind]; split
    · rw [E_pure, E_pure]; rfl
    · rw [E_zero_dist, E_zero_dist]
  · refine (E_map _ _ _).trans ?_
    obtain ⟨t, s⟩ := s
    simp only [blind, E_map, E_wrap]
    exact Prog.run_map (Eng.emb c x) (dA_emb (S := S) (B := B) (φ := φ) (μ := μ) _ _) _ s _
/-- R ≤δ R' for distinguishers that begin by reading the public data of record 0. -/
def After {A C : Type} (δ : Rat) (R R' : Res (BH Pt L X O ⊕ Pt) (BB O O ⊕ Unit) A C) : Prop :=
  ∀ i (k : _ → Prog _ _ Bool), Close δ ((Prog.ask (.inl (.inl (.info i 0))) k).out R.sys) ((Prog.ask (.inl (.inl (.info i 0))) k).out R'.sys)
theorem no_sim {d : Nat} (hD : Polys pt d D) (mμ : μ.mass = 1) {σ : Sg Pt L X O}
    (h : After δ (engine S B D (keyed Pt φ μ)) (σ.on (boxA S.fit B (keyed Pt φ μ)))) (i : Pt) (k : O → All.TP Pt L X O Bool)
    (re : ∀ x u ρ, (∀ i, u 0 i = poly pt d ρ i) → ((k (φ x)).run (realS (keyed Pt φ μ) S B) ([], (zOf φ x u [], x))).E (fun r => ind r.1) = 1)
    (id : μ.E (fun x => ((k (φ x)).run (idS σ S B φ μ) (σ.t0, Eng.emb (c1 φ x) x ([], [], []))).E fun r => ind r.1) ≤ ε) : 1 - ε ≤ δ := by
  have a := h i (fun a => k (yOf K a)) ind fun b => ⟨ind_nonneg b, ind_le_one b⟩
  rw [real_out, ideal_out σ (.ret true), E_congr_supp (g := fun _ => 1) fun u hu => by
    obtain ⟨ρ, e⟩ := hD.2 u hu
    refine (E_congr _ fun x => ?_).trans mμ
    rw [E_ask, re_info]; exact re x u ρ e] at a
  have m1 : D.E (fun _ => 1) = 1 := hD.1
  rw [m1] at a
  have : (1 : Rat) ≤ ε + δ := Rat.le_trans a (Rat.add_le_add_right.2 id)
  grind

/-- All members of W ask for φ of the value. The adversary reads their opening shares, corrupts c, and adds to the list a polynomial that
is 0 at the members of W outside c and Δ at 0. The result is what party i gets. -/
noncomputable def lie (inv pt : Pt → K) (r : Req Pt L X O) (c : List Pt) (i : Pt) (Δ : O) : All.TP Pt L X O (Eng.AA Pt O L X O Empty) :=
  ((each (fun j => .inl (.inl (.opn j r))) r.W).bind fun _ => .ask (.inr (.inl (.inl .tags))) fun b => (falls c).bind fun _ =>
    call (.inr (.inl (.inl (.take i r fun j => ent K j (adv b) + vanish inv (r.W.filter (· ∉ c)) (pt j) ⋆ Δ))))).bind fun _ =>
      call (.inl (.inl (.get i r)))
theorem ent_map {l : List Pt} (r : Req Pt L X O) (e : Pt → O) {j} (h : j ∈ l) :
    ent K j (.inl (.inl (.tags (l.map fun j => (j, r, e j)))) : DD Pt L X O) = e j := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases k : a = j
    · subst k; simp [ent]
    · have := ih ((List.mem_cons.1 h).resolve_left fun x => k x.symm)
      simp only [ent] at this ⊢; simpa [k] using this
theorem E_lie (hu : ∀ i, inv i * pt i = 1) (hd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) (hm : 0 < m) {l : L} {W c : List Pt}
    (hn : W.Nodup) (hW : d + 1 ≤ W.length) (hc : c.length ≤ d) (hH : (W.filter (· ∉ c)).length ≤ d) {i} (hi : i ∈ W) (ni : i ∉ c)
    (q : B.Q W) (a : B.adm [0] fun v => φ (v 0)) (lin : Lin K [0] fun v => φ (v 0)) (Δ : O) (x) {u : Hid Pt X} {ρ}
    (e : ∀ i, u 0 i = poly pt d ρ i) (g : Eng.AA Pt O L X O Empty → Rat) :
    ((lie inv pt ⟨l, W, [0], fun v => φ (v 0)⟩ c i Δ).run (realS (keyed Pt φ μ) (shamir X O pt inv d m) B) ([], (zOf φ x u [], x))).E
      (fun r => g r.1) = g (.inl (.inl (.val (some (φ x + Δ))))) := by
  let S := shamir X O pt inv d m
  let r : Req Pt L X O := ⟨l, W, [0], fun v => φ (v 0)⟩
  let tg := fun p : List Pt => p.map fun j => (j, r, φ (sh S x u j))
  let H := W.filter (· ∉ c)
  have opn := E_each (st := realS (keyed Pt φ μ) S B) (q := fun j => .inl (.inl (.opn j r))) (fun _ => .inl (.inl (.bit true)))
    (fun p => ([], (zOf φ x u (tg p), x))) (fun l _ => l ⊆ W) (fun j l p k => ⟨fun _ a => k (List.mem_cons_of_mem _ a), fun G => by
      rw [realS_hon, engH, if_pos ⟨m0 j, k List.mem_cons_self, q, a⟩, E_run_map]
      exact (Eng.E_all _ _ _).trans (by simp only [if_true, fix_z, List.mem_singleton, share_z, r]; rfl)⟩) W [] fun _ a => a
  have sho : ∀ j, φ (sh S x u j) + vanish inv H (pt j) ⋆ Δ = φ x + Δ + poly pt d (fun n => φ (ρ n) + coef inv H n ⋆ Δ) j := fun j => by
    have e1 := lin.lin (fun _ => x) (fun _ => poly pt d ρ j) 1
    have e2 := lin.msum (List.range d) (fun n => pt j ^ (n + 1)) fun n _ => ρ n
    simp only [Mod.one_smul] at e1
    rw [show sh S x u j = _ from sh_eq (f := d) hm x e j, e1, poly_add, ← (coef_spec inv H (pt j) d hH).2, Mod.add_smul, Mod.one_smul]
    rw [show φ (poly pt d ρ j) = poly pt d (fun n => φ (ρ n)) j from e2]
    simp only [← Mod.add_assoc (K := K)]; rw [swap K (φ x) Δ]
  have hon : ∀ j ∈ W, j ∉ c → φ (sh S x u j) + vanish inv H (pt j) ⋆ Δ = φ (sh S x u j) := fun j hj n => by
    rw [vanish_mem (List.mem_filter.2 ⟨hj, by simpa using n⟩) (hu j), add_zs]
  let e' : Pt → O := fun j => ent K j (.inl (.inl (.tags (tg W.reverse))) : DD Pt L X O) + vanish inv H (pt j) ⋆ Δ
  have ee : ∀ j ∈ W, e' j = φ (sh S x u j) + vanish inv H (pt j) ⋆ Δ := fun j hj => by
    simp only [e', tg]; rw [ent_map r (fun j => φ (sh S x u j)) (List.mem_reverse.2 hj)]
  have code : S.Code W e' (φ x + Δ) := ⟨_, ⟨_, sho⟩, ee⟩
  have tag : ∀ j ∈ W, j ∉ c → (j, r, e' j) ∈ tg W.reverse := fun j hj n => by
    rw [ee j hj, hon j hj n]; exact List.mem_map.2 ⟨j, List.mem_reverse.2 hj, rfl⟩
  have pass : Passes S c.reverse (tg W.reverse) i r e' := ⟨fun k => ni (List.mem_reverse.1 k), tag i hi ni, ⟨_, code⟩, fun j hj =>
    (Classical.em (j ∈ c)).imp List.mem_reverse.2 (tag j hj)⟩
  have val : S.value W e' = φ x + Δ := by
    rw [Sch.value, dif_pos ⟨_, code⟩]
    obtain ⟨e2, ⟨ρ2, s2⟩, k2⟩ := choose_spec (⟨_, code⟩ : ∃ y, S.Code W e' y)
    obtain ⟨w, hw⟩ := weights pt 0 W hn fun i _ j _ => hd i j
    exact (read0 hw hW _ ρ2).symm.trans ((msum_congr fun j hj => by rw [← s2, ← k2 j hj, ee j hj, sho]).trans (read0 hw hW (φ x + Δ) _))
  rw [lie, E_run_bind, E_run_bind]
  refine (opn _).trans ?_
  rw [List.append_nil, E_ask, realS_net, E_run_bind, E_falls (f := d) rfl hc, E_call, realS_net, E_call, realS_hon]
  show ((engH S B c.reverse { zOf φ x u (tg W.reverse) with got := (Eng.ans S c.reverse _ (tg W.reverse) (fun _ => []) (.take i r e')).2 }
    (.get i r)).run _ x).E _ = _
  simp only [Eng.ans, pass, if_true, engH, E_ret, put_self, Eng.look, List.find?_cons, decide_true, Option.map_some]
  exact congrArg (fun y => g (.inl (.inl (.val (some y))))) val
theorem size_of (hu : ∀ i, inv i * pt i = 1) (hd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) (hm : 0 < m) (hD : Polys pt d D)
    (mμ : μ.mass = 1) {W c : List Pt} (hn : W.Nodup) (hW : d + 1 ≤ W.length) (hc : c.length ≤ d) (hH : (W.filter (· ∉ c)).length ≤ d)
    {i} (hi : i ∈ W) (ni : i ∉ c) (q : B.Q W) (a : B.adm [0] fun v => φ (v 0)) (lin : Lin K [0] fun v => φ (v 0)) {Δ : O} (hΔ : Δ ≠ 0)
    (l : L) (σ : Sg Pt L X O)
    (h : After δ (engine (shamir X O pt inv d m) B D (keyed Pt φ μ)) (σ.on (boxA (·.length ≤ d) B (keyed Pt φ μ)))) : 1 ≤ δ := by
  let r : Req Pt L X O := ⟨l, W, [0], fun v => φ (v 0)⟩
  have := no_sim (ε := 0) (S := shamir X O pt inv d m) hD mμ h i
    (fun y => (lie inv pt r c i Δ).map fun o => decide (o = .inl (.inl (.val (some (y + Δ)))))) (fun x u ρ e => ?_) ?_
  · grind
  · rw [E_run_map]
    exact (E_lie hu hd hm hn hW hc hH hi ni q a lin Δ x e fun o => ind (decide (o = _))).trans (by simp)
  · refine E_le_const _ Rat.le_refl fun x _ => ?_
    rw [E_run_map, lie, E_run_bind]
    let st : Step (σ.τ × Sm Pt L X O) (QQ Pt L X O Empty) (Eng.AA Pt O L X O Empty) := fun s q => match q with
      | .inl (.inl (.opn j _)) => .pure (if mem s.2.1 j = false ∧ j ∈ W then
          (.inl (.inl (.bit true)), (s.1, (s.2.1, (j, r, φ x) :: s.2.2.1, s.2.2.2))) else (.inl (.inl (.bit false)), s))
      | q => blind σ (·.length ≤ d) s q
    rw [run_emb (st := idS σ (shamir X O pt inv d m) B φ μ) (st' := st) (fun s => (s.1, Eng.emb (c1 φ x) x s.2))
      (fun q => Quiet q ∨ ∃ j, q = .inl (.inl (.opn j r))) (fun _ => True) (fun s y _ k => ⟨fun G => ?_, fun _ _ => trivial⟩)
      (by
        refine Only.bind (each_only (fun j => .inr ⟨j, rfl⟩) W) fun _ => And.intro (.inl fun _ e => nomatch e) fun _ => ?_
        exact Only.bind (each_only (fun j => .inl fun _ e => nomatch e) c) fun _ => And.intro (.inl fun _ e => nomatch e) fun _ => trivial)
      (σ.t0, ([], [], [])) trivial]
    · refine E_le_const _ Rat.le_refl fun s _ => le_of_eq' ?_
      rw [E_call]
      simp only [idS, simSys, Few.two, E_map]
      show (dH (keyed Pt φ μ) (shamir X O pt inv d m) B (s.2.2.1, _) (.inl (.get i r))).E _ = _
      rw [dH_inl, E_map]
      refine (bH_get _ _ _ _ _ _ _).trans ?_
      refine congrArg ind (decide_eq_false fun e => ?_)
      simp only [Sum.inl.injEq, BB.val.injEq] at e
      split at e
      · simp only [r, Cache.val, c1_0, Option.map_some, Option.getD_some, Option.some.injEq] at e
        refine hΔ (Lss.add_cancel (K := K) (c := φ x) ?_)
        rw [Mod.add_comm (K := K), ← e, Mod.zero_add (K := K)]
      · cases e
    · rcases k with k | ⟨j, rfl⟩
      · rw [blind_step σ _ x s y k]
        rcases y with (y | _) | _
        · exact absurd rfl (k y)
        · rfl
        · rfl
      · refine (E_map _ _ _).trans ((E_map _ _ _).trans ?_)
        show (dH (keyed Pt φ μ) (shamir X O pt inv d m) B (s.2.1, _) (.inl (.opn j r))).E _ = _
        rw [dH_inl, E_map]
        refine (bH_opn _ _ _ _ _ _ _).trans ?_
        simp only [st, E_pure, r, q, a, and_true]
        split
        · exact (Eng.E_all _ _ _).trans (by simp only [if_true, Cache.val, c1_0, Option.map_some, Option.getD_some]; rfl)
        · rfl
theorem two_d_of {K : Type} [Field K] [Mod K X] [Mod K O] {pt inv : Pt → K} (hu : ∀ i, inv i * pt i = 1)
    (hd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) (hm : 0 < m) {xs : List X} (hx : xs ≠ []) {W : List Pt} (hn : W.Nodup) (h1 : 1 ≤ d)
    (hW : W.length = 2 * d) (lin : Lin K [0] fun v => φ (v 0)) {Δ : O} (hΔ : Δ ≠ 0) (l : L) (σ : Sg Pt L X O) :
    let B : BoxPar Pt X O := ⟨fun _ => false, fun W => W.Nodup ∧ 2 * d ≤ W.length, fun G φ => Lin K G φ ∧ ∀ g ∈ G, g < m, 0⟩
    After δ (engine (shamir X O pt inv d m) B (uniform xs pt d m) (keyed Pt φ (unif xs)))
      (σ.on (boxA (·.length ≤ d) B (keyed Pt φ (unif xs)))) → 1 ≤ δ := fun h => by
  have dis : ∀ j ∈ W.drop d, j ∉ W.take d := fun j a b =>
    (List.nodup_append.1 ((List.take_append_drop d W).symm ▸ hn)).2.2 j b j a rfl
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := W.drop d) (by rw [List.length_drop]; omega)
  refine size_of hu hd hm (polys_uniform hx) (mass_unif hx) hn (by omega) (List.length_take_le d W) ?_ (List.mem_of_mem_drop hi)
    (dis i hi) (by exact ⟨hn, by omega⟩) (by exact ⟨lin, by simpa using hm⟩) lin hΔ l σ h
  refine Nat.le_trans (List.Nodup.length_le_of_subset (l₂ := W.drop d) (hn.filter _) fun j hj => ?_) (by rw [List.length_drop]; omega)
  obtain ⟨a, b⟩ := List.mem_filter.1 hj
  rw [← List.take_append_drop d W] at a
  exact (List.mem_append.1 a).resolve_left (by simpa using b)

end Frm.Ad.Mut
