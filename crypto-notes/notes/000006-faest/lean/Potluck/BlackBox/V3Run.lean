import Potluck.BlackBox.V3Core
/-! For a fixed hash function, the reduction runs game G₂. -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind
open Single (SignerQ SignerSig play)
variable {C : Ctx} {α β : Type} {N e w : Nat} {A : C.PreForger} {H H' H₀ : Hash C.P.M} {k : C.Key} {pk : PK C.P}

abbrev Issued := List (Bits × Option Bits)

/-- The oracle of the v3 game, when the adversary's is `H`. -/
def own (pk : PK C.P) (H : Hash C.P.M) : Hash C.P.M := fun q => H (swapLabel C pk q)
def wideH (pk : PK C.P) (H : Hash C.P.M) (hi : BitVec e) : Hash C.P.M := fun q => own pk H (widen hi q)

theorem like_wide (hi : BitVec e) : Like (wideH pk H hi) H := fun q a b => by
  rw [wideH, widen, ite_eq_right (fun e => by rw [e] at a; cases a), own, swap_other pk b fun e => by rw [e] at a; cases a]

theorem Like.trans {H''} (a : Like H H') (b : Like H' H'') : Like H H'' := fun q x y => (a q x y).trans (b q x y)
theorem Like.symm (a : Like H H') : Like H' H := fun q x y => (a q x y).symm

theorem dig_wide (hi : BitVec e) : dig (wideH pk H hi) pk [] = ev H (C.label pk) :=
  congrArg (fun q => (H q).setWidth _) (show swapLabel C pk (widen hi _) = _ by simp [widen, swapLabel])

theorem wide_narrow (hi : BitVec e) (st c) : wideH pk H hi (narrow st c) = H ⟨.H23, st ++ toBits c ++ toBits hi⟩ :=
  congrArg H (by simp [widen, swapLabel, narrow])

theorem wide_low (st c) : wideH pk H 0#e (narrow st c) = H (low e st c) := by
  rw [wide_narrow, low, widePoint, Nat.div_eq_of_lt c.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem short_merge (st) : ev (merge H₀ H) (short C (low e st)) = ev H (short C (low e st)) := by
  unfold short; generalize 2 ^ 31 = n; generalize 0 = c
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have x c : merge H₀ H (low e st c) = H (low e st c) := rfl
    simp only [search, ev, x]; split; rfl; exact ih _

def Finds (e : Nat) (pk : PK C.P) (H : Hash C.P.M) : Prop :=
  ∀ H', Like H' H → ∀ k x, ∃ y, ev H (short C (low e (stem C (presigOf H' k pk x)))) = some y

theorem like_merge : Like (merge H₀ H) H₀ := fun q a _ => by simp [merge, a]

theorem Found.finds (h : Found e H₀ pk H) : Finds e pk (merge H₀ H) := fun H' l k x => by
  rw [short_merge, ((l.trans like_merge).trans (like_withLabel (ev H' (C.label pk)))).presig (ev_withLabel ..).symm]
  exact h (k, _, x)

theorem signWith_eq {x y} (h : ev H (short C (low e (stem C (presigOf H' k pk x)))) = some y) :
    signWith (fun st => search C (narrow st) (2 ^ 32) 0) (wideH pk H 0#e) H' k pk x = some (bare (presigOf H' k pk x) y) := by
  rw [signWith, (short_some h (wide_low (pk := pk) _)).1, Option.map_some]

theorem collect_le {h : Handler C.WSig C.O Issued} {pt st} (sg : Seeds C → Option Bits)
    (hs : ∀ s f, val H' ((askSign C).simulate h s) f = avg fun rho => f (sg (seedsOf (H (pt rho))), ([], sg (seedsOf (H (pt rho)))) :: s))
    (inj : ∀ x y, sg x = sg y → st x = st y) {F : Option (List (Seeds C)) → Rat} {K} (F0 : F none = 0) (K0 : ∀ r, 0 ≤ K r)
    (hK : ∀ L s, L.length = N → (∀ z ∈ s, ∃ x ∈ L, z = ([], sg x)) → F (some L) ≤ K (L.map sg, s)) (fuel : Nat) :
    ∀ n L s, L.length + n = N → (∀ z ∈ s, ∃ x ∈ L, z = ([], sg x)) →
      val H (gather pt st fuel n L) F ≤ val H' ((collect C fuel n (L.map sg)).simulate h s) K := by
  have lose p : val H (.pure none) F ≤ val H' p K := by rw [val_pure, F0]; exact expect_nonneg _ K0
  induction fuel with
  | zero => intro n L s a b; cases n; exact hK L s a b; exact lose _
  | succ fuel ih =>
    intro n L s a b
    cases n with
    | zero => exact hK L s a b
    | succ n =>
      rw [gather, collect, simulate_bind, val_bind, val_bind, val_bits, hs]
      refine avg_mono fun rho => ?_
      have ask q (f : C.Ans → Prog C.O (Option (List (Seeds C)))) : val H ((ask (S := C.O) q).bind f) F = val H (f (H q)) F := rfl
      rw [ask]; dsimp only
      generalize seedsOf (H (pt rho)) = x
      by_cases m : x ∈ L
      · rw [ite_eq_left m, ite_eq_left (List.mem_map_of_mem m)]
        exact ih _ L _ a (List.forall_mem_cons.2 ⟨⟨x, m, rfl⟩, b⟩)
      rw [ite_eq_right m]
      by_cases m' : st x ∈ L.map st
      · rw [ite_eq_left m']; exact lose _
      rw [ite_eq_right m', ite_eq_right fun c => m' (List.mem_map.2 ((List.mem_map.1 c).imp fun _ => And.imp_right (inj _ _)))]
      have := ih n (L ++ [x]) (([], sg x) :: s) (by simp; omega)
        (List.forall_mem_cons.2 ⟨⟨x, by simp, rfl⟩, fun z hz => (b z hz).imp fun _ => And.imp_left (List.mem_append_left _)⟩)
      rwa [List.map_append] at this

theorem val_own (p : Prog C.O α) (s f) : val H ((viaOwn C p).simulate (wideOracles C e k pk) s) f = val H p fun a => f (a, s) := by
  induction p with
  | pure a => rfl
  | unif n g ih => exact (val_unif ..).trans ((avg_congr ih).trans (val_unif ..).symm)
  | query q g ih => exact ih (H q)

theorem val_askSign (s f) : val (own pk H) ((askSign C).simulate (wideOracles C e k pk) s) f = avg fun rho =>
    val (wideH pk H 0#e) (C.sign k pk [] rho) fun σ => f (σ.map Signature.toBits, ([], σ.map Signature.toBits) :: s) := by
  rw [show (askSign C).simulate (wideOracles C e k pk) s = _ from simulate_ask (S := C.WSig) _ (.sign []) s]
  simp only [wideOracles, val_renamed, Ctx.wireOracles, Ctx.signBits, Ctx.pickRho, Bool.false_eq_true, ite_false, bind_eq, pure_eq,
    val_bind, val_bits, val_pure]
  rfl

/-- What `attack` returns. -/
def result (e w : Nat) (H : Hash C.P.M) (pk : PK C.P) (P : Fin N → C.Presig) (r : Out C N) : Single.Outcome C × Signature C.P × Nat :=
  (r.1, mask C (dig H pk r.1.msg) r.1.σ,
    (counter C e w (plain P) r.2.2 (last H pk (dig H pk r.1.msg) (mask C (dig H pk r.1.msg) r.1.σ))).getD 0)

variable [NeZero N]

def game2 (e w : Nat) (H : Hash C.P.M) (A : C.PreForger) (pk : PK C.P) (P : Fin N → C.Presig) (σ : Fin N → Signature C.P) :=
  (play C (Fin N) true A pk).simulate (purePool (P · |>.pub) (fun l q => H (route C e w (plain P) l q))
    fun j mu => ((P j).a, some (mask C mu (σ j)))) (0, [])

theorem val_attack {P : Fin N → C.Presig} {σ : Fin N → Signature C.P} {sigs : List (Option Bits)}
    (h1 : ∀ j : Fin N, sigs.getD j none = some (σ j).toBits) (h2 : ∀ j, ev H (rebuild C pk (σ j)) = ((P j).pub, (P j).a)) (f) :
    val H (attack C e w N A pk sigs) f = (game2 e w H A pk P σ).expect fun r => f (result e w H pk P r) := by
  simp only [attack, bind_eq, pure_eq, val_bind, h1, Option.getD_some, Signature.read_toBits]
  rw [val_each fun _ => any (fixed_rebuild ..), funext h2]
  have x (j : Fin N) : (Vector.ofFn fun j => ((P j).pub, (P j).a))[j] = ((P j).pub, (P j).a) := by simp
  generalize Vector.ofFn _ = ps at x
  rw [show (fun j : Fin N => (⟨ps[j].1, ps[j].2, 0⟩ : Parsed C)) = plain P from funext fun j => by rw [x]; rfl]
  simp only [x, val_det H (any_parse ..), ev_parse, val_pure]
  rw [val, fix_pool (ro := fun l q => H (route C e w (plain P) l q)) (fin := fun j mu => ((P j).a, some (mask C mu (σ j))))
    (fun _ _ => rfl) fun _ _ => rfl]
  rfl

theorem reduce_ok (hC : C.OK) (hk : C.validKey pk k = true) (hf : Found e H₀ pk H) {W : Out C N → Prop}
    {fin : _ → Prog C.O α} {K : α × Issued → Rat} (K0 : ∀ r, 0 ≤ K r)
    (hK : ∀ (P : Fin N → C.Presig) (σ : Fin N → Signature C.P) (s : Issued),
      (∀ j, stemAt (merge H₀ H) pk (σ j) = stem C (P j) ∧ (σ j).ctr.toNat < 2 ^ 31) → (∀ z ∈ s, ∃ j, z = ([], some (σ j).toBits)) →
      All (fun r => Fine P r.2.2 → W r → val (own pk (merge H₀ H)) (fin (result e w (merge H₀ H) pk P r)) (fun a => K (a, s)) = 1)
        (game2 e w (merge H₀ H) A pk P σ)) :
    val H (mid e w H₀ A k pk W) ind ≤ val (own pk (merge H₀ H)) ((reduce C e w N A pk fin).simulate (wideOracles C e k pk) []) K := by
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice (hf.finds (merge H₀ H) (fun _ _ _ => rfl) k)
  have rb x := (rebuild_bare hC hk (p := presigOf (merge H₀ H) k pk x) rfl (short_some (hy x) fun _ => rfl).2.1).2
  have sw x := signWith_eq (hy x)
  rw [presigOf_merge] at hy rb sw
  rw [mid, reduce, simulate_bind, val_bind, val_bind]
  generalize presigOf H₀ k pk = Pf at hy rb sw ⊢
  have st x : stemAt (merge H₀ H) pk (bare (Pf x) (y x)) = stem C (Pf x) := by rw [stemAt, rb]; rfl
  refine collect_le (N := N) (fun x => some (bare (Pf x) (y x)).toBits) (fun s f => ?_) (fun a b h => ?_) (ind_false id)
    (fun _ => expect_nonneg _ K0) (fun L s len hs => ?_) _ N [] [] (by simp) fun _ h => absurd h List.not_mem_nil
  · have h3 rho : wideH pk (merge H₀ H) 0#e ⟨.H3, C.zH3 pk.x k (ev (merge H₀ H) (C.label pk)) rho⟩ = H (rhoPoint H₀ k pk rho) :=
      congrArg (merge H₀ H) (swap_other pk (q := rhoPoint H₀ k pk rho) nofun nofun)
    rw [val_askSign]
    simp only [val_sign (like_wide _) (dig_wide _), sw, dig_wide, h3, Option.map_some]
  · have := congrArg (Signature.read C.P) (Option.some.inj h)
    rw [Signature.read_toBits, Signature.read_toBits] at this
    show stem C (Pf a) = stem C (Pf b)
    rw [← st, ← st, this]
  · dsimp only
    rw [← val, val_own, val_bind, val_renamed, show (fun q => own pk (merge H₀ H) (swapLabel C pk q)) = merge H₀ H from
        funext fun q => congrArg (merge H₀ H) (swap_swap pk q),
      val_attack (P := poolOf Pf L) (σ := fun j => bare (poolOf Pf L j) (y (L.getD j (0, 0))))
        (fun j => by have : j.val < L.length := len ▸ j.isLt; simp [poolOf, this]) fun j => rb _,
      Option.elim, after, val_bind, val, fix_short H₀ H _ _ (route_tag _) fun l _ => route_other _ l]
    have hy' (j : Fin N) : ev H (short C (low e (stem C (poolOf Pf L j)))) = some (y (L.getD j (0, 0))) := by rw [← short_merge]; exact hy _
    simp only [hy', Option.map_some, val_pure]
    refine expect_mono_on (hK (poolOf Pf L) (fun j => bare (poolOf Pf L j) (y (L.getD j (0, 0)))) s
      (fun j => ⟨st _, (short_some (hy _) fun _ => rfl).2.2.2⟩) fun z hz => ?_)
      fun r hr => ind_le_of (expect_nonneg _ fun _ => K0 _) fun h => by rw [hr h.1 h.2]; exact Rat.le_refl
    obtain ⟨x, hx, rfl⟩ := hs z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨j, len ▸ hj⟩, by simp [poolOf, hj]⟩

end Faest.BlackBox.V3
