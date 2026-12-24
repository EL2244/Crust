import TwinCircuits.Records
/-! Records are not void: a named table fits on the log that names it, so a closed set with named tables is a set of records. -/
open Classical
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep TwinCircuits
open ChildLayoutSteps (Cell)
def w3 (G : Sg) (a n : ℕ) : List K := Rn (3 * n) fun j => cw (G.getD (a + j / 3) default).2 (j % 3)
theorem w3_eq (G a n) : Rn n (dE (w3 G a n)) = cns G a n := List.map_congr_left fun i m => by
  have := List.mem_range.1 m; have g : ∀ k < 3, (w3 G a n).getD (3 * i + k) 0 = cw (G.getD (a + i) default).2 k := fun k l => by
    rw [w3, Rn, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some, show (3 * i + k) / 3 = i by omega, show (3 * i + k) % 3 = k by omega]
  exact congrArg iF (by rw [← g 0 (by omega), ← g 1 (by omega), ← g 2 (by omega)]; rfl)
theorem rn_get {n j} (f : ℕ → K) (l : j < n) : (Rn n f).getD j 0 = f j := by simp [Rn, l]
theorem ofL_ex (s G) : ∀ (r : List Ln) l c, ∃ h : Hv, h.OfL s G r l c ∧ ∀ h' : Hv, (∀ j, l ≤ j → h'.rr j = h.rr j ∧ h'.rt (j + 1) = h.rt (j + 1)) → h'.sd = h.sd → h'.g = h.g → h'.OfL s G r l c
  | [], _, c => have p : Hv.OfL ⟨default, default, Rn (2 * (s.r + 1)) (cw (G.getD c default).2), _⟩ s G [] 0 c := ⟨fun _ => rn_get _, rfl⟩; ⟨_, p, fun _ _ a b => ⟨a ▸ p.1, b⟩⟩
  | n :: r, l, c => by
    obtain ⟨h, -, k⟩ := ofL_ex s G r (l + 1) (c + 2 + n.R)
    suffices ∀ h' : Hv, (∀ j, l ≤ j → h'.rr j = Function.update h.rr l (w3 G (c + 2) n.R) j ∧ h'.rt (j + 1) = Function.update h.rt (l + 1) (w4 (G.getD (c + 2 + n.R) default).1 0) (j + 1)) → h'.sd = h.sd → h'.g = h.g → h'.OfL s G (n :: r) l c from
      ⟨⟨Function.update h.rt (l + 1) (w4 (G.getD (c + 2 + n.R) default).1 0), Function.update h.rr l (w3 G (c + 2) n.R), h.sd, h.g⟩, this _ (fun _ _ => ⟨rfl, rfl⟩) rfl rfl, this⟩
    exact fun y a b d => ⟨by rw [(a l le_rfl).1, Function.update_self, w3_eq], by rw [(a l le_rfl).2, Function.update_self], k y (fun j m => by simpa (disch := omega) only [Function.update_of_ne] using a j (by omega)) b d⟩
theorem ms_cg {Q} {P : Pn KK FF Q (List K) Cell (List K)} {U V s g} : ∀ r l rs f, (∀ j ≤ l + r.length, U.getD j (fun _ => none) = V.getD j fun _ => none) → P.Ms U s g r l rs f → P.Ms V s g r l rs f
  | [], l, _, _, e, h => ⟨h.1, e l le_rfl ▸ h.2⟩
  | _ :: r, l, _, _, e, ⟨_, _, a, b⟩ => ⟨_, _, ms_cg r _ _ _ (fun j m => e j (by rw [List.length_cons]; omega)) a, e l (by omega) ▸ b⟩
theorem Rg.Named.fits {R : Rg} {C n v} (k : R.Ok) (hc : ¬ sig.Col C) (np : ∀ e, C e → dg e ≠ R.key) (z : ∀ S, R.sh n.id = .inl S → S.R + S.ns ≤ 118) (a : R.Acc C n) (x : R.Named C n v) : R.Fits C n v := by
  obtain ⟨i, -, -, -, _, _, a⟩ := a; have ok := (k.2.2 _ i).2.1; obtain ⟨t', y', ⟨b, e⟩, -, -, t⟩ := x
  obtain ⟨y, a, -⟩ := Lay.Ex.unbind (·.1) (show R.lay.Ex _ _ ((R.VN n.id).bind _) _ _ _ _ _ _ _ _ by rw [Rg.VN, if_pos i, Sx.VN_eq]; exact a)
  obtain ⟨tr, u, T, -⟩ := acc2 (one_of _ (by
    rw [Rg.ly]; revert z; cases R.sh n.id <;> intro z
    · have := z _ rfl; simp only [Sum.elim_inl, Shp.sh, Tag.segs, List.forall_mem_append, List.forall_mem_cons, List.mem_replicate]; cases Shp.zk _ <;> simp <;> omega
    · simp only [Sum.elim_inr, Shw.sh, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons, List.mem_replicate]; simp)) np a [] [] rfl rfl rfl fun _ k => .start (k.2 rfl) k.1
  obtain ⟨rfl, r⟩ := seg1 hc (cn_VN R _) (det hc (cn_VN R _)) b (.send u.1) (e.trans u.2.symm); rw [Fmt.tabs, r, roots] at t
  suffices ∃ j ρ, RecursiveGate.Reads n.G j ρ y' (R.sh n.id) ∧ (∀ l < j, (roots tr)[l]?.map (fun z => w4 (ms z) 4) = some (ρ l)) ∧ ∀ U V, (∀ l < j, U.getD l (fun _ => none) = V.getD l fun _ => none) → Sx.Tb (R.kl n.id) U y' v (R.sh n.id) → Sx.Tb (R.kl n.id) V y' v (R.sh n.id) by
    obtain ⟨j, ρ, p, q, w⟩ := this
    refine ⟨((roots tr).mapIdx (R.lay.fmt.tab C n.id)).take j, j, ρ, y', p, fun l x c m => ?_, w _ _ (fun l m => by simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt m]) t⟩
    have d : l < j := by_contra fun d => by rw [List.getD_eq_default _ _ ((List.length_take_le ..).trans (not_lt.1 d))] at m; cases m
    obtain ⟨s, y1, y2⟩ := Option.map_eq_some_iff.1 (q l d); rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt d, List.getElem?_mapIdx, y1] at m
    exact ⟨d, y2 ▸ (R.lay.fmt.tab_iff hc).1 m⟩
  rw [Rg.VN, if_pos i] at T; simp only [← List.getElem?_map]; generalize List.map _ (roots tr) = L at T; generalize R.kl n.id = kl, R.sh n.id = σ at T ok; cases σ with
  | inl S =>
    have f : Hw.Of ⟨_, _, _, w3 n.G _ S.k0, if S.zk then w3 n.G (21 + S.nb + 2 * S.zk.toNat + S.k0) 1 else [1, 0, 0], Rn (2 * (S.r + 1)) _, _⟩ S n.G := ⟨rfl, rfl, rfl, w3_eq .., by
      dsimp only; split; exacts [(List.cons.inj (w3_eq n.G _ 1)).1, by simp [dE, iF, iK_zero, iK_one]], fun _ => rn_get _, rfl⟩
    obtain ⟨⟨_, rfl⟩, o⟩ := vu_read f T
    refine ⟨2, fun l => if l = 0 then _ else _, ⟨_, f, ⟨rfl, rfl, rfl⟩, o⟩, fun l b => by interval_cases l <;> rfl, fun U V e t => t.imp fun _ => .imp_left fun t => ?_⟩
    simp only [NarrowIop.Dec, List.headD_eq_getD, e 0 (by omega), e 1 (by omega)] at t ⊢; exact t
  | inr W =>
    obtain ⟨h, -, f⟩ := ofL_ex W.s n.G (W.l0 :: W.ls) 0 (2 * W.s.nb + 21)
    replace f : Hv.Of ⟨Function.update h.rt 0 (w4 (n.G.getD 1 default).1 0), h.rr, h.sd, h.g⟩ W n.G := ⟨rfl, f _ (fun _ _ => ⟨rfl, rfl⟩) rfl rfl⟩
    generalize Hv.mk .. = h at f
    simp only [Sx.VN, Sum.elim_inr, Shw.VN, Pn.VWK, IOP.bind, then_bind, bind3] at T
    obtain ⟨_, _, -, d, r, rfl, e0, T⟩ := T
    obtain ⟨z, _, _, _, T⟩ := tc_cn (cn_frontW _ r6_ok.1 _) T; obtain ⟨_, z⟩ := z (by omega)
    have nb := ok.2.2.2.1.2.2
    rw [show _ + (_ + 32 + 1) = 2 * W.s.nb + 21 + 2 by simp; omega] at T; obtain ⟨q1, rfl⟩ := tc_opw _ f.2 T
    refine ⟨_, _, ⟨h, f, ⟨rfl, rfl⟩, rfl, fun j => by simp only [Fin.ofNat_val_eq_self], rfl⟩, fun l b => ?_, fun U V e ⟨_, ⟨_, p, q⟩, t⟩ => ⟨_, ⟨_, ms_cg _ _ _ _ (fun j m => e j (by rw [List.length_map] at m; omega)) p, e 0 (by omega) ▸ q⟩, t⟩⟩
    cases l; exacts [by rw [f.1, show n.G.getD 1 default = _ from gd z, e0 (List.getElem?_eq_some_iff.1 z).1]; rfl, (q1 _ (by omega)).trans (by rw [add_comm])]
attribute [local irreducible] Rg.Named Rg.Fits Rg.Acc Gt.Shown Gt.rdT in
/-- off the events, the accepted members of a closed set, with their tables, are records on the log -/
theorem Gt.recs {g : Gt} {kg O Ex S} {D : Finset (Wi × Cell)} (t : g.okT kg = true) (s : g.R.Step D) (p : g.Steps kg D) (c : g.Closed kg O Ex D S) : g.Recs kg O Ex (· ∈ D) fun n v => (S n ∧ g.R.Acc (· ∈ D) n) ∧ v = epsilon (g.R.Named (· ∈ D) n) := by
  rintro n _ ⟨⟨m, a⟩, rfl⟩; have x := epsilon_spec (p.2 n a).1.1.exists; have k := c n m a
  exact ⟨x.fits (okR_ok (spT t).1) s.1 s.2.1 (fun _ => small t x.mem) a, k.1, fun y u => ⟨_, ⟨k.2 y u, (((p.2 n a).2 _ _ k.1).2 y u).1⟩, rfl⟩⟩
#print axioms Rg.Named.fits
#print axioms Gt.recs
end RecursiveGate
