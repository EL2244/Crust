import Refine.GyreHelpedBatch.Proof.KeyJoinRun
import Refine.GyreHelpedBatch.Proof.SoundJoin
import GyreHelped.Engine.Proof.Deal.Points
import Gyre.Circuit.Proof.Base
/-! # Honest helpers that end hold one key -/
noncomputable section
namespace Refine.GyreHelpedBatch.KeyJoin
open Rust Classical Finset Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)
open gyre_helped.wire (Abort)
set_option maxRecDepth 100000

/-! ## Columns through true points -/
section Columns
variable {M h : ℕ} {Ch : Finset (Fin M)}
theorem at_zero (hM : M ≤ 128) (hh : 2 * h < M) (hC : #Ch ≤ h) {col v : Fin M → Fq} {x : Fin 1 → Fq} (fit : FitsOn univ h col)
    (same : ∀ a ∉ Ch, col a = v a) (sh : Shares (g := Key.geo M h) Ch h v x) : (throughPts col).eval 0 = x 0 := by
  have inj := Deal.helper_inj (M := M) (by omega)
  have card : #(univ \ Ch) = M - #Ch := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have e : throughPts col = Lagrange.interpolate (univ \ Ch) helperPt v :=
    Lagrange.eq_interpolate_of_eval_eq _ inj.injOn
      (degree_le_natDegree.trans_lt (by exact_mod_cast (throughPts_natDegree_le inj (by omega) fit).trans_lt (by omega)))
      fun a ha => (throughPts_eval inj col a).trans (same a (mem_sdiff.1 ha).2)
  rw [e, ← sh.2]
  simp [toLanes, GyreHelped.Engine.evalAt, lanePt]
theorem shares_app (A : Mat) {s : Fin M → Vec 5 Fq} {e : Fin M → Vec 6 Fq} {x : Vec 5 (Fin 1 → Fq)} {z : Vec 6 (Fin 1 → Fq)}
    (hs : ∀ i, Shares (g := Key.geo M h) Ch h (fun a => s a i) (x i)) (he : ∀ i, Shares (g := Key.geo M h) Ch h (fun a => e a i) (z i)) (c) :
    Shares (g := Key.geo M h) Ch h (fun a => (A.app (s a) + e a) c) fun _ => (A.app (fun i => x i 0) + fun i => z i 0) c := by
  have lin (v : Vec 5 Fq) : A.app v c = ∑ i, A.lin (fun j => if i = j then 1 else 0) c * v i := by
    rw [show A.app v = A.lin v from rfl, LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
    exact sum_congr rfl fun i _ => mul_comm ..
  have e1 : (fun a => (A.app (s a) + e a) c) = (∑ i, A.lin (fun j => if i = j then 1 else 0) c • fun a => s a i) + fun a => e a c := by
    funext a
    rw [Pi.add_apply, lin, Pi.add_apply, Finset.sum_apply]
    rfl
  unfold Shares
  rw [e1, map_add, map_sum]
  simp only [map_smul]
  refine ⟨(natDegree_add_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans (hs i).1) (he c).1), ?_⟩
  rw [map_add, map_sum]
  simp only [map_smul]
  funext t
  obtain rfl : t = 0 := Subsingleton.elim _ _
  simp only [(he c).2, fun i => (hs i).2, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lin]
theorem atZero_polys {n : ℕ} (L : Fin M → List Fq) (i : Fin n) :
    Key.atZero n (polysOf M n L) i = (throughPts fun a => (L a).getD i 0).eval 0 := by
  unfold Key.atZero polysOf
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
/-- A sealed list that fits and holds the honest points opens to the shared values. -/
theorem opens_true (hM : M ≤ 128) (hh : 2 * h < M) (hC : #Ch ≤ h) {n : ℕ} {f : Fin n → Fq} {L : Fin M → List Fq} {v : Fin M → Fin n → Fq}
    {x : Fin n → Fin 1 → Fq} (fit : ∀ i < ((ofFn f).map (·, h)).length, FitsOn univ (((ofFn f).map (·, h)).getD i (0, 0)).2 fun a => (L a).getD i 0)
    (same : ∀ a ∉ Ch, L a = ofFn (v a)) (sh : ∀ i, Shares (g := Key.geo M h) Ch h (fun a => v a i) (x i)) :
    Key.atZero n (polysOf M ((ofFn f).map (·, h)).length L) = fun i => x i 0 := by
  funext i
  have := fit i (by simp)
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map] at this
  rw [List.length_map, List.length_ofFn, atZero_polys]
  exact at_zero hM hh hC this (fun a ha => by rw [same a ha, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]) (sh i)
end Columns

variable {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256}
section One
variable {w : Member} {j : Fin w.c.M} {y : Party w.c}
/-- What a helper seals. -/
theorem sealed_list (hg : Good O w j y) (hp : y.phase = .middle) {v k} (hn : y.node O w j = .sealed v k) :
    ∃ o, y.one.node O (y.first O w j) = .pass (some o) ∧ (y.seals w = 0 ∧ v = (ofFn o.rho).map (·, w.c.h) ∨
      y.seals w = 1 ∧ v = (ofFn (((expand y.rho).getD 0).app o.s1 + o.s2)).map (·, w.c.h)) := by
  unfold Good at hg
  rw [hp] at hg
  obtain ⟨⟨a, h1⟩, o, ho, hm⟩ := hg
  obtain rfl : a = some o := by rw [← ho, Party.drawn, h1]
  refine ⟨o, h1, ?_⟩
  obtain ⟨s0, hs | ⟨δ, hs⟩ | ⟨δ, hs⟩ | hs⟩ | ⟨s1, hs⟩ := hm <;> have e := hn.symm.trans (hs 0)
  · cases e
  · cases e
  · cases e
  · exact .inl ⟨s0, (Plan.sealed.inj e).1⟩
  · exact .inr ⟨s1, (Plan.sealed.inj e).1⟩
theorem view_nil (hg : Good O w j y) (hp : y.phase = .circuit) : y.view = [] := by unfold Good at hg; rwa [hp] at hg
theorem seals_le (hg : Good O w j y) (hp : y.phase = .middle) : y.seals w = 1 → ∃ v k, y.node O w j = .sealed v k := fun s1 => by
  unfold Good at hg
  rw [hp] at hg
  obtain ⟨-, o, -, ⟨s0, -⟩ | ⟨-, hs⟩⟩ := hg
  · omega
  · exact ⟨_, _, hs 0⟩
theorem node_step {y' : Party w.c} {i} (e : y'.rest O w j 0 = y.rest O w j 0) (hv : y'.view = y.view ++ [i]) :
    y'.node O w j = (y.node O w j).after i := by
  unfold Party.node
  rw [e, hv, Plan.run_concat]
theorem node_next (y : Party w.c) (d i) : (Party.after w { y with dg := d } [i]).node O w j = (y.node O w j).after i := node_step rfl rfl
theorem sealedAs_node (n L) : (sealedAs O w y n L).node O w j = (y.node O w j).after (.sealed (polysOf w.c.M n L)) := by
  unfold sealedAs
  dsimp only
  split_ifs <;> exact node_step rfl rfl
/-- Batch 2 begins only after the list of t. -/
theorem not_deal (hm : Mid O w j y) (s0 : y.seals w = 0) {b y₁} (e : y.hear O w j b = .ok y₁) {a c k'} :
    (y₁.toss O w j).node O w j ≠ .deal a c k' := by
  obtain ⟨o, -, ⟨-, hs⟩ | ⟨s1, -⟩⟩ := hm
  swap
  · omega
  have fin (h : (∀ t k, y₁.node O w j = .coin t k → ∀ r, k r ≠ .deal a c k') ∧ y₁.node O w j ≠ .deal a c k') :
      (y₁.toss O w j).node O w j ≠ .deal a c k' := by
    rcases tosses (O := O) (j := j) y₁ with ⟨t, k, r, n', e⟩ | e <;> rw [e]
    · rw [node_next y₁ y₁.dg, n']; exact h.1 t k n' r
    · exact h.2
  refine fin ?_
  clear fin
  rcases hs with hs | ⟨δ, hs⟩ | ⟨δ, hs⟩ | hs <;> have n : y.node O w j = _ := hs 0 <;>
    rcases hears e with ⟨v, _, L, n', -, -, -, rfl⟩ | ⟨_, _, n', rfl⟩ | ⟨v, _, L, τ, n', -, -, -, rfl⟩ <;>
    first | cases n.symm.trans n' | skip
  · rw [Party.absorb, node_next y, n', Plan.after_list_listed, if_pos (polys_length ..)]
    refine ⟨?_, by simp⟩
    rintro _ _ ⟨⟩ r
    simp
  · rw [node_next y, n]
    simp [tailF, Plan.after]
  · rw [Party.absorb, node_next y, n', Plan.after_list_listed, if_pos (polys_length ..)]
    split_ifs <;> simp [tailR]
  · rw [sealedAs_node, n', Plan.after_sealed_sealed, if_pos (polys_length ..)]
    split_ifs
    · exact ⟨fun _ _ h => (by cases h), fun h => by cases h⟩
    · simp
end One

variable {c : Committee} {u : Crew c} {Ch : Finset (Fin c.M)} {l : Fin c.M → List Bytes} {x : Key.Out1 (Fin 1 → Fq)} {o : Fin c.M → Key.Out1 Fq}
  (hC : #Ch ≤ c.h) (hk : ∀ a ∉ Ch, let y := u.after O K raw a (l a); y.one.Keeps O (y.first O (u.member a) a) (some (o a)))
  (h1 : ∀ i, Shares (g := c.geo) Ch c.h (fun a => (o a).s1 i) (x.s1 i)) (h2 : ∀ i, Shares (g := c.geo) Ch c.h (fun a => (o a).s2 i) (x.s2 i))
  (hr : ∀ i, Shares (g := c.geo) Ch c.h (fun a => (o a).rho i) (x.rho i)) (hs : TrueSeals O K raw u Ch l)
theorem good (a : Fin c.M) (m) : Good O (u.member a) a (u.after O K raw a m) := after_good K raw (w := u.member a) rfl m
theorem sizes (u : Crew c) : c.M ≤ 128 ∧ 2 * c.h < c.M := by obtain ⟨-, a, b, -⟩ := u.valid; omega
include hk in
theorem sealed_own {a : Fin c.M} (ha : a ∉ Ch) {m} (hm : m <+: l a) {s v} (h : u.Seals O K raw a m s v) :
    s = 0 ∧ v = ofFn (o a).rho ∨ s = 1 ∧ v = ofFn (((expand (u.after O K raw a m).rho).getD 0).app (o a).s1 + (o a).s2) := by
  obtain ⟨hp, rfl, z, k, hn, rfl⟩ := h
  obtain ⟨o', e, hz⟩ := sealed_list (good a m) hp hn
  obtain ⟨-, e1, e2⟩ := (later (O := O) (K := K) (raw := raw) (w := u.member a) (j := a) rfl hm).one (.inl hp)
  have kp := hk a ha
  dsimp only [Crew.after] at kp e
  rw [first_eq e2, e1] at kp
  obtain rfl : o' = o a := by
    rcases kp with kp | kp <;> rw [e] at kp
    · cases kp
    · exact Option.some.inj (Plan.pass.inj kp)
  rcases hz with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact .inl ⟨s, by rw [List.map_map]; exact List.map_id _⟩
  · exact .inr ⟨s, by rw [List.map_map]; exact List.map_id _⟩
include hC hk hr hs in
theorem rho_true {a : Fin c.M} (ha : a ∉ Ch) (m) (hm : m <+: l a) : let y := u.after O K raw a m
    y.phase = .middle → y.seals (u.member a) = 1 → y.rho = Key.rhoOf (fun b => x.rho b 0) ∧ expand y.rho ≠ none := by
  induction m using List.reverseRecOn with
  | nil => intro y p; cases p
  | append_singleton m b ih =>
    have ih := ih ((List.prefix_append _ _).trans hm)
    have gd := good (O := O) (K := K) (raw := raw) (u := u) a m
    have gd' := good (O := O) (K := K) (raw := raw) (u := u) a (m ++ [b])
    have hs := hs a ha m b
    have t := turn (O := O) (w := u.member a) (j := a) rfl K (u.after O K raw a m) b
    unfold Crew.Seals at hs
    dsimp only [Crew.after] at *
    rw [after_snoc'] at gd' ⊢
    generalize (u.member a).after O K raw m = y at *
    generalize y.round O K (u.member a) b = z at *
    cases t with
    | same e hp => exact ih
    | fails e => intro p; cases p
    | early r ph lk la rk hp hq => rcases hq with rfl | rfl | rfl <;> intro p <;> cases p
    | deals r g hp => intro p; cases p
    | one r hp => intro p; cases hp.symm.trans p
    | two r hp => intro p; cases hp.symm.trans p
    | finish hp => intro p; cases p
    | ends hp => intro p; cases p
    | drawn r r₁ y' hp _ _ s =>
      intro p s1
      rcases spoken s with rfl | rfl
      · rw [Party.seals, show Party.view _ = y.view from rfl, view_nil gd hp] at s1; cases s1
      · cases p
    | middle r y₁ y' hp e s =>
      intro p s1
      obtain ⟨-, t1, -, t3⟩ := toss_still (O := O) (j := a) y₁
      have ey : y' = y₁.toss O _ a := (spoken s).resolve_right fun e => by rw [e] at p; cases p
      subst ey
      obtain ⟨v, k, nd⟩ := seals_le gd' p s1
      refine ⟨?_, ?_⟩
      swap
      · rcases speaks s with ⟨_, _, n, -⟩ | ⟨_, n, -⟩ | ⟨_, _, -, n, -⟩ | ⟨_, _, _, n, -⟩
        · cases nd.symm.trans n
        · cases nd.symm.trans n
        · exact n s1
        · cases nd.symm.trans n
      rw [t1]
      rw [t3] at s1
      rcases hears e with ⟨_, _, _, -, -, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ | ⟨v, k, L, τ, n, rd, own, fit, rfl⟩
      · rw [seals_after] at s1; exact (ih hp s1).1
      · rw [seals_after] at s1; exact (ih hp s1).1
      · obtain ⟨o', -, ⟨s0, rfl⟩ | ⟨s0, rfl⟩⟩ := sealed_list gd hp n
        · unfold sealedAs
          rw [if_pos s0]
          refine congrArg Key.rhoOf (opens_true (sizes u).1 (sizes u).2 hC fit (v := fun a => (o a).rho) (fun e he => ?_) hr)
          obtain ⟨m', pm, sl⟩ := hs 0 _ L τ hm ⟨hp, s0, _, _, n, rfl⟩ rfl (by rwa [List.length_map]) e he
          exact ((sealed_own hk he pm sl).resolve_right fun h => by cases h.1).2
        · unfold sealedAs at s1
          rw [if_neg (by omega)] at s1
          have := (seals_after (y := y.absorb O _ ((ofFn L).flatMap three)) [.sealed _]).symm.trans s1
          exact absurd (this.symm.trans (congrArg (· + 1) s0)) (by decide)
include hC hk h1 h2 hr hs in
theorem key_true {a : Fin c.M} (ha : a ∉ Ch) (m) (hm : m <+: l a) : let y := u.after O K raw a m
    y.phase = .products ∨ y.phase = .final ∨ y.phase = .done → y.rho = Key.rhoOf (fun b => x.rho b 0) ∧ expand y.rho ≠ none ∧
      y.t = ((expand y.rho).getD 0).app (fun i => x.s1 i 0) + fun i => x.s2 i 0 := by
  induction m using List.reverseRecOn with
  | nil => intro y p; rcases p with p | p | p <;> cases p
  | append_singleton m b ih =>
    have pm := (List.prefix_append m [b]).trans hm
    have ih := ih pm
    have gd := good (O := O) (K := K) (raw := raw) (u := u) a m
    have rt := rho_true hC hk hr hs ha m pm
    have hs' := hs a ha m b
    have t := turn (O := O) (w := u.member a) (j := a) rfl K (u.after O K raw a m) b
    unfold Crew.Seals at hs'
    dsimp only [Crew.after] at ih gd rt hs' t ⊢
    rw [after_snoc']
    generalize (u.member a).after O K raw m = y at *
    generalize y.round O K (u.member a) b = z at *
    cases t with
    | same e hp => exact ih
    | fails e => simp
    | early r ph lk la rk hp hq => rcases hq with rfl | rfl | rfl <;> simp
    | deals r g hp => simp
    | one r hp => simp [hp]
    | two r hp => exact fun _ => ih (.inl hp)
    | finish hp => exact fun _ => ih (.inl hp)
    | ends hp => exact fun _ => ih (.inr (.inl hp))
    | drawn r r₁ y' hp _ _ s =>
      intro p
      rcases speaks s with ⟨_, _, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, -, -, -, rfl⟩ | ⟨_, _, _, n, -⟩
      iterate 3 simp [Party.absorb] at p
      unfold Party.node Party.rest at n
      rw [show Party.view _ = y.view from rfl, view_nil gd hp] at n
      generalize Party.drawn O (u.member a) _ a = d at n
      cases d <;> cases n
    | middle r y₁ y' hp e s =>
      intro p
      obtain ⟨st, t1, t2, -⟩ := toss_still (O := O) (j := a) y₁
      have ph := st.1.trans ((hear_still e).1.trans hp)
      rcases speaks s with ⟨_, _, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, -, -, -, rfl⟩ | ⟨_, _, _, nd, rfl⟩
      iterate 3 simp [ph] at p
      show Party.rho (y₁.toss O _ a) = _ ∧ expand (Party.rho (y₁.toss O _ a)) ≠ none ∧
        Party.t (y₁.toss O _ a) = Mat.app ((expand (Party.rho (y₁.toss O _ a))).getD 0) _ + _
      rw [t1, t2]
      unfold Good at gd
      have gm := gd
      rw [hp] at gm
      obtain ⟨-, o', ho, ⟨s0, hm'⟩ | ⟨s1, st1⟩⟩ := gm
      · exact absurd nd (not_deal ⟨o', ho, .inl ⟨s0, hm'⟩⟩ s0 e)
      · obtain ⟨r1, r2⟩ := rt hp s1
        have n : y.node O _ a = _ := st1 0
        rcases hears e with ⟨_, _, _, n', -⟩ | ⟨_, _, n', -⟩ | ⟨v, k, L, τ, n', rd, own, fit, rfl⟩
        · cases n.symm.trans n'
        · cases n.symm.trans n'
        obtain rfl := (Plan.sealed.inj (n'.symm.trans n)).1
        unfold sealedAs
        rw [if_neg (by omega)]
        refine ⟨r1, r2, opens_true (sizes u).1 (sizes u).2 hC fit (v := fun e => ((expand y.rho).getD 0).app (o e).s1 + (o e).s2)
          (fun e he => ?_) (shares_app _ h1 h2)⟩
        obtain ⟨m', pm', sl⟩ := hs' 1 _ L τ hm ⟨hp, s1, _, _, n', rfl⟩ rfl (by rwa [List.length_map]) e he
        rw [r1, ← (rho_true hC hk hr hs he m' pm' sl.1 sl.2.1).1]
        exact ((sealed_own hk he pm' sl).resolve_left fun h => by cases h.1).2

theorem agree_holds : Agree := by
  intro O K raw c u Ch l x o hC hk h1 h2 hr hs he j hj hd
  obtain ⟨a1, a2, -⟩ := key_true hC hk h1 h2 hr hs hj (l j) List.prefix_rfl (.inr (.inr hd))
  rw [a1] at a2
  obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.1 a2
  refine ⟨A, hA, fun a ha => ?_⟩
  obtain ⟨m, pm, p, e⟩ := he j hj hd a ha
  obtain ⟨b1, -, b3⟩ := key_true hC hk h1 h2 hr hs ha m pm (.inr (.inl p))
  have lt := later (O := O) (K := K) (raw := raw) (w := u.member a) (j := a) rfl pm
  obtain ⟨-, c1, c2⟩ := lt.key (.inr (.inl p))
  rw [b1, hA] at b3
  exact ⟨(lt.kid (.inl p)).2.trans e, c1.trans b1, c2.trans b3⟩
theorem geo_valid (u : Crew c) : Valid c.geo := by
  obtain ⟨-, a, b, -⟩ := u.valid
  exact ⟨⟨le_rfl, by show 1 ≤ c.h + 1; omega, by show 2 * (c.h + 1 - 1) < c.M; omega, by show c.M ≤ 1024; omega⟩, b⟩
/-- The key in the clear, with the shares that batch 1 leaves. -/
theorem key_core (c : Committee) (Ch : Finset (Fin c.M)) (hC : #Ch ≤ c.h) (τ τ') :
    ∃ bad : List (Input 1) → Finset (Ext Fq), (∀ V, #(bad V) ≤ 2 ^ 25) ∧ ∀ O K raw (u : Crew c) l m, ∀ j ∉ Ch,
    let y a := u.after O K raw a (l a)
    Fair O Ch (fun a => (y a).first O (u.member a) a) (fun a => (y a).one) m τ τ' bad j →
    TrueSeals O K raw u Ch l → TrueEchoes O K raw u Ch l → (y j).phase = .done →
    ∃ x, (Key.circuit LinearMap.id (lanesThrough (g := c.geo) Ch τ)).run.2 = some x ∧ HoldKey O K raw u Ch l j x ∧
      ∃ o : Fin c.M → Key.Out1 Fq, (∀ a ∉ Ch, (y a).one.Keeps O ((y a).first O (u.member a) a) (some (o a))) ∧
        ∀ i, Shares (g := c.geo) Ch c.h (fun a => (o a).s1 i) (x.s1 i) := by
  by_cases hv : Valid c.geo
  swap
  · exact ⟨fun _ => ∅, by simp, fun _ _ _ u => absurd (geo_valid u) hv⟩
  obtain ⟨bad, hb, h⟩ := (soundKey_holds c.M c.h hv Ch hC τ τ').1
  refine ⟨bad, hb, fun O K raw u l m j hj => ?_⟩
  intro y ⟨f1, f2, f3, f4⟩ hs he hd
  obtain ⟨o, ho, tr⟩ := h O _ m (fun a ha => ⟨rfl, rfl, rfl, rfl, (f1 a ha).1 ▸ (f1 a ha).2⟩) f2 f3 j hj
    ((f1 j hj).1 ▸ (fed (w := u.member j) rfl (l j)).pass1 (.inr (.inr (.inr hd)))) ((f1 j hj).1 ▸ f4)
  have kp (a) (ha : a ∉ Ch) : (y a).one.Keeps O ((y a).first O (u.member a) a) (o a) := by
    rw [show (y a).one = _ from (f1 a ha).1]; exact (ho a ha).1
  split at tr
  · have gd := good (O := O) (K := K) (raw := raw) (u := u) j (l j)
    unfold Good at gd
    rw [hd] at gd
    obtain ⟨⟨a, n⟩, ⟨o', d, -⟩, -⟩ := gd
    have := kp j hj
    rw [tr j hj] at this
    rw [Party.drawn, n] at d
    subst d
    rcases this with e | e <;> cases n.symm.trans e
  · rename_i x e
    obtain ⟨o', eo, s1, s2, sr, -⟩ := tr
    exact ⟨x, e, agree_holds O K raw c u Ch l x o' hC (fun a ha => eo a ha ▸ kp a ha) s1 s2 sr hs he j hj hd, o', fun a ha => eo a ha ▸ kp a ha, s1⟩
theorem keyTrue_holds : KeyTrue := fun c Ch hC τ τ' =>
  let ⟨bad, hb, h⟩ := key_core c Ch hC τ τ'
  ⟨bad, hb, fun O K raw u l m j hj f s e d => let ⟨x, a, b, _⟩ := h O K raw u l m j hj f s e d; ⟨x, a, b⟩⟩
theorem productsTrue_holds : ProductsTrue := by
  intro c Ch hC τ τ' k base
  by_cases hv : Valid c.geo
  swap
  · exact ⟨fun _ => ∅, by simp, fun _ _ _ u => absurd (geo_valid u) hv⟩
  obtain ⟨bad, hb, h⟩ := (soundKey_holds c.M c.h hv Ch hC τ τ').2 slots c.N k base
  refine ⟨bad, hb, fun O K raw u l m j hj => ?_⟩
  intro y hk ⟨f1, f2, f3, f4⟩ hd
  have ec (a) (ha : a ∉ Ch) : ((y a).second O (u.member a) a).c =
      Key.products (At 1 (helperPt a)) slots c.N (fun i e d => k a (i, e, d)) fun p d => base a (p, d) := by
    obtain ⟨e1, e2⟩ := hk a ha
    unfold Party.second Party.batch
    dsimp only
    generalize slots.baseAt (S := Fq) _ _ = B at e2 ⊢
    generalize (Party.forms O (u.member a) (y a) a).key = F at e1 ⊢
    rw [show F = _ from funext fun i => funext fun e => funext (e1 i e), show B = _ from funext fun p => funext (e2 p)]
  have ez (a) : ((y a).second O (u.member a) a).z = productSizes c.N := rfl
  have ps := (fed (O := O) (K := K) (raw := raw) (w := u.member j) (j := j) rfl (l j)).pass2 hd
  obtain ⟨o, ho, tr⟩ := h O (fun a => (y a).second O (u.member a) a) m (fun a ha => ⟨rfl, by rw [ez, Sizes.randoms, productSizes, Nat.zero_add],
    by rw [ez, Sizes.covers, productSizes, Nat.add_zero], ec a ha, by rw [← (f1 a ha).1]; exact (f1 a ha).2⟩) f2 f3 j hj
    (by rw [← (f1 j hj).1]; exact ps) (by rw [← (f1 j hj).1]; exact f4)
  exact ⟨o, fun a ha => by rw [show (y a).two = _ from (f1 a ha).1]; exact (ho a ha).1, tr⟩
end Refine.GyreHelpedBatch.KeyJoin
