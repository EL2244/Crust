import Model.AB.FixA
/-! The first pass of a resharing. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ rawAt setU)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab
namespace Fr

theorem val_down (c : Id) : (c - 128).val = (c.val + 128) % 256 := by rw [Fin.sub_def]; show (256 - 128 + c.val) % 256 = _; omega
theorem val_up (c : Id) : (c + 128).val = (c.val + 128) % 256 := Fin.val_add c 128
section
variable {p : Nat} [FermatPrime p]
theorem pt_eq {a b : Id} (h : a.val % 128 = b.val % 128) : (placePt a : Zp p) = placePt b := by unfold placePt; rw [h]
theorem pt_up (c : Id) : (placePt (c + 128) : Zp p) = placePt c := pt_eq (by rw [val_up]; omega)
theorem ell_down (C : List Id) : ell (placePt : Id → Zp p) (C.map (· - 128)) = ell placePt C := funext fun x => by
  unfold ell; rw [lprod_map]
  exact lprod_congr fun c _ => by rw [pt_eq (a := c - 128) (b := c) (by rw [val_down]; omega)]
end
theorem mem_cNew {R : Par} {c : Id} : c ∈ R.cNew ↔ 128 ≤ c.val ∧ R.C c = true := by simp [Par.cNew, Par.cor, and_comm]
theorem mem_down {R : Par} {c : Id} : c ∈ R.cNew.map (· - 128) ↔ c.val < 128 ∧ R.C (c + 128) = true := by
  refine ⟨fun h => ?_, fun h => List.mem_map.2 ⟨c + 128, mem_cNew.2 ⟨by rw [val_up]; omega, h.2⟩, Fin.ext (by rw [val_down, val_up]; omega)⟩⟩
  obtain ⟨d, m, rfl⟩ := List.mem_map.1 h
  have := mem_cNew.1 m
  have l := d.isLt
  exact ⟨by rw [val_down]; omega, by rw [show d - 128 + 128 = d from Fin.ext (by rw [val_up, val_down]; omega)]; exact this.2⟩
theorem down_nodup (R : Par) : (R.cNew.map (· - 128)).Nodup :=
  List.Pairwise.map _ (fun a b (h : a ≠ b) e => h (Fin.ext (by
    have := congrArg Fin.val e; rw [val_down, val_down] at this; have := a.isLt; have := b.isLt; omega)))
    (((List.nodup_finRange 256).sublist List.filter_sublist).sublist List.filter_sublist)
theorem f_le {R : Par} (ok : R.Ok) (h : R.kind = .reshare) : R.f' ≤ 63 := by
  obtain ⟨-, a, b, c, -⟩ := ok.N_ok h
  have nd : R.N.Nodup := a.imp fun x e => by rw [e] at x; exact Nat.lt_irrefl _ x
  have := nd.length_le_of_subset (l₂ := news') fun i m => List.mem_filter.2 ⟨List.mem_finRange i, _root_.decide_eq_true (b i m)⟩
  rw [news_len] at this; omega
theorem ar_o {F : Type} [Field F] (a h e l z : F) : a + (h + e) * l + z = a + e * l + z + h * l := by grind
theorem out_eq (k : FKey) (R : Par) (a : Sec) (e) (u : Raw) (c : Id) : (a.add ((kap k e).at R.cNew (c + 128))).add (zeroN R u (c + 128)) =
    ((a.add ((shiftS e).at R.cNew (c + 128))).add (AW.zeroAt R.f' (R.cNew.map (· - 128)) (AW.mskS false) (rawOf u) c)).add
      ((hk k).at (R.cNew.map (· - 128)) c) := by
  refine PB.Alg.sec_ext (fun n => ?_) fun n => ?_
  · simp only [Sec.add, Sec.at, kap, zeroN, AW.zeroAt, AW.mskS, AW.zero1, AD.zero1, ptP, pt_up, ell_down, List.length_map, Bool.false_and,
      Bool.or_false, decide_eq_true_eq]
    exact ar_o ..
  · simp only [Sec.add, Sec.at, kap, zeroN, AW.zeroAt, AW.mskS, AW.zero1, AD.zero1, ptQ, pt_up, ell_down, List.length_map, Bool.false_eq_true,
      if_false, decide_eq_true_eq]
    exact ar_o ..
end Fr
open Fr

theorem fix_reshare (c : Cx) : StFix c .reshare := by
  intro h s σ z τ M f f' n b0 b y y' i rp o cs f0 A _ C e eb kd cs0 md hn
  have md := md rfl
  simp only [reduceCtorEq, if_false] at hn ⊢
  have eR : b.R = b0.R := by rw [eb]
  have c0 : b0.cs = none := by rw [eb] at cs0; exact cs0
  have m0 : b0.md = some true := by rw [eb] at md; exact md
  have ok : b.R.Ok := eR ▸ A.hs.ok n _ (A.par e)
  have late := A.late hn
  have len := A.r.len
  have room := (A.fresh e c0).2.2
  have ns : σ.ns ≠ 0 := fun q => by have := len.2.2.2.1 q; omega
  obtain ⟨w, kr⟩ := (if_neg (Nat.not_le.2 late)).mp A.f.kr
  obtain ⟨x, ex, κ, -⟩ := (A.r.has n hn _ e).2.2 m0
  unfold passV
  dsimp only
  split
  · rw [E_zero_dist]; exact exF_nonneg _ _ _ fun _ _ _ => C.nn _ _
  rw [if_neg (by rw [md]; nofun), if_neg (by rw [md]; nofun), if_neg (by rw [cs0]; nofun), E_bind, E_map]
  simp only [SE.fix, kd, SE.share, exF_ask, funZ, PB.ex_coin, AW.funS, AW.funG]
  refine E_mono _ fun u => ?_
  rw [if_neg (not_not_intro ⟨by rw [kr]; rfl, by omega, f_le ok kd, by rw [List.length_map]; exact (ok.N_ok kd).2.2.2.2,
    fun _ m => (mem_down.1 m).1⟩), PB.ex_map, PB.ex_ret, exF_ret]
  split
  case isFalse => rw [E_zero_dist]; exact C.nn _ _
  rw [E_pure, if_pos (show b.fixR.R.kind = .reshare from kd), len.1, _root_.decide_eq_false ns, ex]
  have up : ∀ {β : Type} (g : Nat → β) v, E2E.upd g σ.ns v σ.ns = v := fun _ _ => if_pos rfl
  refine C.le _ _ _ _ (A.fix e c0 hn (by rw [← eR, kd]; nofun) (r' := fixedR (b, y) u) ⟨eR, rfl, md.trans m0.symm, rfl, rfl⟩
    ⟨fun m F q => ?_, fun _ _ q => q, fun t _ q => ⟨q, raw_ne (show (true, t) ≠ (false, σ.ns) from nofun) ..⟩, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (by rw [← ex])
    (fun m q => ⟨if_neg (Nat.ne_of_lt q), if_neg (Nat.ne_of_lt q)⟩) (.inl ⟨rfl, rfl, rfl, rfl, ?_⟩)
    ⟨by simp only [List.length_append, List.length_singleton, len.1], len.2.1⟩ A.r.rd (Nat.le_trans A.r.bsum (A.hs.blocks_le _)))
  · have l : m < σ.ns := len.1 ▸ (List.getElem?_eq_some_iff.1 q).1
    exact ⟨(List.getElem?_append_left (len.1 ▸ l)).trans q, raw_ne (fun v => Nat.ne_of_lt l (congrArg Prod.snd v)) .., if_neg (Nat.ne_of_lt l)⟩
  · have g : ∀ F : AW.Fam, (z.1.shs ++ [F])[σ.ns]? = some F := fun F => by rw [← len.1]; exact List.getElem?_concat_length
    have us : ∀ d, upS (fixedR (b, y) u).1.R d = d + 128 := fun _ => if_pos kd
    refine ⟨kd.trans (if_neg ns).symm, rfl, ⟨_, g _, (if_pos kd).symm⟩, fun d _ => ?_, ?_, fun d m => ?_, fun q => absurd q ns⟩
    · rw [us, tru_at (g _)]
      simp only [AW.Fam.vis, AW.hidS, if_neg ns, raw_set (N := c.cap.run) (x := (false, σ.ns)) (by omega), fixedR, Option.getD_some]
      rw [show y.κ = kap c.k x from κ]
      exact out_eq ..
    · simp only [up, us, true_and]
      exact ⟨down_nodup _, fun _ => mem_down⟩
    · simp only [up] at m ⊢
      rw [tru_at (g _), vis_old _ _ _ _ (by exact m)]

end E2E.AB
