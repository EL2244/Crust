import Signer.TablesA
import Signer.Once
/-! The reductions with polynomials in place of tables and oracle. -/
namespace MlDsa.Signer.Once
open Skel Skel.Q Skel.Dist Classical Quant Target
open Problems (Y Rho Mat Sb Sol unifT unifNat bytesOf rhoBytes matOf matLaw xaLaw tab draws)
open Modular (Fq)
attribute [local irreducible] FinSum.funsOn iid unifNat

theorem octet_ok : octet.Ok 256 := ⟨tower_field 3, fun g => by
  rw [Problems.PF.unifNat_fin]
  exact unif_bij (fun a => (⟨num 3 a, num_lt 3 a⟩ : Fin 256)) (fun a b e => num_inj 3 a b (congrArg Fin.val e))
    (by rw [FinSum.card_fin]; exact Nat.le_of_eq (tower_card 3).symm) fun x => g x.val,
  fun b hb => (num_ofNum 3 b).trans (Nat.mod_eq_of_lt hb)⟩
theorem residue_ok : residue.Ok 8380417 :=
  ⟨⟨Sig.Fp.zero_ne_one', fun a ha => ⟨_, Sig.Fp.mul_inv ha⟩⟩, fun g => (Problems.PF.unifNat_fin _ g).symm,
    fun b hb => Nat.mod_eq_of_lt (by omega)⟩
theorem rho_lt (ρ : Rho) : ∀ b ∈ rhoBytes ρ, b < 256 := fun b hb => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
  exact Nat.mod_lt _ (by decide)
theorem rho_name {K : Base} {s n : Nat} (h : K.Ok s) (l : 32 ≤ 2 ^ n) (x y : Rho) (e : pack K n (rhoBytes x) = pack K n (rhoBytes y)) : x = y :=
  Orc.rhoBytes_inj (pack_inj h (rho_lt x) (rho_lt y) (by rw [Orc.rhoBytes_len, Orc.rhoBytes_len]) (by rw [Orc.rhoBytes_len]; exact l) e)
theorem bytes_lt {n : Nat} (y : Fin n → Fin 256) : ∀ b ∈ bytesOf y, b < 256 := fun b hb => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
  exact (y i).isLt
theorem streams {a b : Nat} (ha : a ≤ 2 ^ 9) (hb : b ≤ 2 ^ 9) (k : Nat) : Wise k (unifT ((Fin a → Fin 256) → Fin b → Fin 256))
    (family octet 9 k bytesOf fun l i => Fin.ofNat 256 (l.getD i.val 0)) := by
  refine ((prod_new Problems.PF.unifT_mass _ FinSum.nodup_univ FinSum.mem_univ k).congr (Orc.unifT_fun fun _ => 0)).wise
    (family_new octet_ok k (fun x y e => Problems.PF.bytesOf_inj (pack_inj octet_ok (bytes_lt x) (bytes_lt y)
      (by rw [Problems.PF.bytesOf_length, Problems.PF.bytesOf_length]) (by rw [Problems.PF.bytesOf_length]; exact ha) e)) fun g => ?_)
  have m := Problems.PF.unifNat_mass (n := 256) (by decide)
  have x := Orc.unifT_bytes b fun l => g fun i => Fin.ofNat 256 (l.getD i.val 0)
  have y := Orc.iid_take m hb fun l => g fun i => Fin.ofNat 256 (l.getD i.val 0)
  refine Eq.trans (E_congr _ fun l => congrArg g (funext fun i => ?_)) (y.trans (x.symm.trans (E_congr _ fun z => congrArg g (funext fun i => ?_))))
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_take, i.isLt, if_true]
  · rw [Problems.PF.bytesOf_getD _ i.isLt]; exact Fin.ext (Nat.mod_eq_of_lt (z i).isLt)
theorem flat {d : Skel.Dist Nat} (hd : d.mass = 1) {n N : Nat} (le : n ≤ N) (g : (Nat → Nat) → Rat) :
    (iid d N).E (fun l => g ((l.take n).getD · 0)) = (draws d 0 n).E g := by
  rw [Orc.iid_take hd le fun l => g (l.getD · 0), ← Orc.draws_iid _ 0]
  refine E_congr_supp fun v hv => congrArg g (funext fun i => ?_)
  by_cases c : i < n
  · simp only [tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c, Option.map_some, Option.getD_some]
  · rw [(Orc.draws_supp hv).2 i (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp only [tab, List.length_map, List.length_range]; omega)]
    rfl
theorem matrices (k : Nat) : Wise k xaLaw (family residue 14 k rhoBytes fun l => matOf ((l.take (entries * 256)).getD · 0)) := by
  refine (prod_new Problems.PF.matLaw_mass _ FinSum.nodup_univ FinSum.mem_univ k).wise
    (family_new residue_ok k (rho_name residue_ok (by decide)) fun g => ?_)
  rw [matLaw_eq, E_map]
  exact flat (Problems.PF.unifNat_mass (by decide)) (Nat.mul_le_mul_right 256 entries_le) fun v => g (matOf v)
theorem pads (k : Nat) : Wise k Orc.padLaw (family octet 16 k rhoBytes (pieces 1024 entries)) := by
  have := entries_le
  rw [padLaw_eq]
  exact (prod_new (Orc.iid_mass (Orc.octets_mass _) _) _ FinSum.nodup_univ FinSum.mem_univ k).wise
    (family_new octet_ok k (rho_name octet_ok (by decide)) (pieces_law _ (Problems.PF.unifNat_mass (by decide)) 1024 entries _ (by omega)))
theorem joint {k : Nat} {a a' : Skel.Dist Sb} {b b' : Skel.Dist (Rho → Mat)} {c c' : Skel.Dist (Rho → List Bytes)} (ha : Wise k a a') (hb : Wise k b b')
    (hc : Wise k c c') : Wise (X := Rho ⊕ Cnt.Key) (Y := Mat × List Bytes × Cnt.Str) k
      (a.bind fun sb => b.bind fun xa => c.map fun pad => Sum.elim (fun r => (xa r, pad r, fun _ => 0)) fun c => (fun _ _ => 0, [], sb c))
      (a'.bind fun sb => b'.bind fun xa => c'.map fun pad => Sum.elim (fun r => (xa r, pad r, fun _ => 0)) fun c => (fun _ _ => 0, [], sb c)) :=
  fun l hl => by
    have f := deg_all l
    unfold Dist.Pr
    generalize (fun h : Rho ⊕ Cnt.Key → Mat × List Bytes × Cnt.Str => ind (l.all fun e => decide (h e.1 = e.2))) = F at f ⊢
    simp only [E_bind, E_map]
    refine Eq.trans (E_congr _ fun sb => Eq.trans (E_congr _ fun xa => Wise.eq hc (deg_emb f _ fun x v => ?_) hl)
      (Wise.eq hb (Deg.E _ fun pad _ => deg_emb f _ fun x v => ?_) hl))
      (Wise.eq ha (Deg.E _ fun xa _ => Deg.E _ fun pad _ => deg_emb f _ fun x v => ?_) hl)
    · cases x with
      | inl r => exact .inl ⟨r, v.2.1, xa r = v.1 ∧ (fun _ => 0) = v.2.2, fun t => by simp only [Sum.elim, Prod.ext_iff]; exact and_left_comm⟩
      | inr c => exact .inr ⟨((fun _ _ => 0, [], sb c) : Mat × List Bytes × Cnt.Str) = v, fun t => Iff.rfl⟩
    · cases x with
      | inl r => exact .inl ⟨r, v.1, (pad r, fun _ => 0) = v.2, fun t => Prod.ext_iff⟩
      | inr c => exact .inr ⟨((fun _ _ => 0, [], sb c) : Mat × List Bytes × Cnt.Str) = v, fun t => Iff.rfl⟩
    · cases x with
      | inl r => exact .inr ⟨((xa r, pad r, fun _ => 0) : Mat × List Bytes × Cnt.Str) = v, fun t => Iff.rfl⟩
      | inr c => exact .inl ⟨c, v.2.2, (fun _ _ => 0) = v.1 ∧ [] = v.2.1, fun t => by
          simp only [Sum.elim, Prod.ext_iff]; exact and_assoc.symm.trans and_comm⟩
theorem polys_wise (k : Nat) (d : Skel.Dist Sb) : Wise k (law d) (polys k d) := by
  refine joint ?_ (matrices k) (pads k)
  split
  · next e => rw [e]; exact streams (by decide) (by decide) k
  · exact fun _ _ => rfl

theorem polys_zero : ∃ T, ∀ g, (polys 0 (unifT Sb)).E g = g T := ⟨_, fun g => by
  unfold polys family iid
  rw [if_pos rfl]
  simp only [E_bind, E_map, E_pure]
  rfl⟩
attribute [local irreducible] polys
theorem sampled_of {X : Type} {B : ∀ G : Reg XQ Y, QP G (Cmd × X) Ans Forgery → Nat → QRed} {W} (h : Is B W)
    (hb : ∀ G (A : QP G (Cmd × X) Ans Forgery) g q k n, Plain A → A.Budget (·.1.isXof) 1 q → A.Budget (·.1.isMake) 0 k →
      A.Budget (·.1.isSign) 0 n → ∀ x t, ∃ m, m + 1 ≤ all q k n ∧ (run (W g x t) x A).Budget (fun _ => 1) 1 m) : Sampled B W := by
  intro G A g q k n p a b c z B'
  have u : ∀ M, (B'.short M).Budget (fun _ => 1) 1 z ∧ ∀ t, (B'.dist M t).Budget (fun _ => 1) 1 z ∧
      ∀ sb, (B'.solve sb M t).Budget (fun _ => 1) 1 z := fun M =>
    ⟨fun _ _ _ _ _ _ => have ⟨_, l, y⟩ := hb G A g q k n p a b c _ _; (y.map _).mono (by omega), fun t =>
      ⟨fun _ _ _ _ => have ⟨_, l, y⟩ := hb G A g q k n p a b c _ t
        (y.bind (m := 1) fun r => .ofProg (by
          unfold free
          split
          · trivial
          · exact ⟨Nat.le_refl 1, fun _ => trivial⟩)).mono l,
      fun _ _ _ _ _ => have ⟨_, l, y⟩ := hb G A g q k n p a b c _ t; (y.map _).mono (by omega)⟩⟩
  refine ⟨u, Poly.reach B', fun zs l r lt s => ?_⟩
  obtain ⟨x, y, w⟩ := Poly.same B' Poly.number_inj r lt u
  rw [← ((h G A g).2 q k n p a b c).2 _ (polys_wise _) s]
  unfold Red.adv; rw [x, y, w]
open Join in
theorem sampled_machine {ι : Type} {code : Entry → Lang.Proc} (F : Fine code) (tr : ι → Processor.Trs Entry) :
    Sampled (reduceMQ code tr) (machine code tr) := sampled_of (is_machine F tr) fun G A g q k n hP hq hk hn x t => by
  have b := (through_bud (toMachine tr) hP hq (sup_le hq) hk hn).one (fine_opened F) g
  rw [run_machine]
  exact ⟨_, by unfold all; omega, Hop.Hard.simulate_budget b.xof b.sign x t⟩
open Join in
theorem sampled_leaky : Sampled Leaky.reduceQ leaky := sampled_of is_leaky fun G A g q k n hP hq hk hn x t => by
  have b := Leaky.J.bud_one (through_bud (fun _ _ a => (a, ())) hP hq (sup_le hq) hk hn) g
  rw [run_leaky]
  exact ⟨_, by unfold all; omega, Leaky.H.simulate_budget b.xof b.sign x t⟩
end MlDsa.Signer.Once
