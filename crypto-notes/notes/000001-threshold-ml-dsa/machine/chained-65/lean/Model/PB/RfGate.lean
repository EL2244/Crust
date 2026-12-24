import Model.PB.RfBat
set_option linter.unusedSectionVars false
namespace E2E.PB.Rf
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} {s : SSt} {ps : FS} {τ : Tb}
attribute [local irreducible] pickPts FKey.key FKey.kr Env.chal muProg pickSeed hidK hidB hk d2Of tab look
  bytesOf FKey.rho liveOf HBat.w HBat.v HBat.bit Par.kits wsOf St2.at bShare nuOf zShare G2.tout G2.tkey G2.hid padAt keyAmong ell lag xb

theorem S_le {R : Par} (hR : R.Ok) : R.S.length ≤ 128 := by
  have nd : (R.S.map Fin.val).Nodup := List.pairwise_map.2 (hR.S_sorted.imp fun h => Nat.ne_of_lt h)
  have := nd.length_le_of_subset (l₂ := List.range 128) fun a ha => by
    obtain ⟨i, m, rfl⟩ := List.mem_map.1 ha; exact List.mem_range.2 (hR.S_old i m)
  simpa using this
theorem pv_eq : pv = xb + 262144 := by unfold pv xb; rfl
theorem bShare_congr {o o' : Sec} (e : ∀ n, n < pv → o.p n = o'.p n) (x : Nat × FP) (hx : x.1 < 200) : bShare o x = bShare o' x := by
  have := bShare_lc o' o .zero 0 (fun n c => by rw [e n c]; simp only [Sec.zero]; grind) x hx
  rw [this]; grind
theorem zip_tab {n : Nat} (a b : Nat → FP) : List.zipWith (· + ·) (tab n a) (tab n b) = tab n fun e => a e + b e :=
  (Alg.tab_zip n (f := a) (g := b) (h := fun e => a e + b e) (c := (· + ·)) fun _ _ => rfl).symm
theorem nuOf_zero {β : Type} (L : List β) (l : Nat) : nuOf (L.map fun _ => (0 : FP)) l = 0 := by
  have := nuOf_lc L (fun _ => 0) (fun _ => 0) (-1) l
  rw [show (fun x : β => (0 : FP) + 0 * -1) = fun _ => 0 from funext fun _ => by grind] at this
  grind
theorem entry_non {n i w} (hw : w.lin = false) : g.entry E k n i w = form E (g.tout k n i) (g.tkey k n i) w := by
  simp only [G2.entry, hw, Bool.false_eq_true, if_false]

section
variable (hI : Inv E cap k j (h, g)) {n : Nat} {R : Par} {x : Fix} (hB : IsBat g n R x)
include hI hB
theorem passed_of {i w} (hw : WasLegal E cap h n i w) : (∃ cs, h.Passed n i cs) ∧ i ∈ R.hon R.S := by
  obtain ⟨R', ω, t, x', _, cs, r, _, _, p, _⟩ := Tr.run' hI hw
  obtain ⟨_, hk, ω', t', e⟩ := hB
  cases r.symm.trans e
  have := Tr.passed_hon hI.1 r p
  rw [if_neg (by rw [hk]; decide)] at this
  exact ⟨⟨cs, p⟩, this⟩
variable {I : List Nat} {o : List (Sig.NP Int)} (hp : ∀ i ∈ R.hon R.S, ∃ cs, h.Passed n i cs) (sh : Shape I)
  (hP : phNo I < R.nph x.cs) (hn : ∀ a ∈ nonces I, a < R.K) (ho : o.length = 2 * (nonces I).length)
include hp sh hP hn ho
theorem open_lt : ∀ y ∈ opened E k (g.bat R n) (rowsOf R x.cs I o), y.1 < 200 := fun y m => by
  obtain ⟨z, a, rfl⟩ := List.mem_map.1 m
  exact (rows_ok (bat_ok hI hB) hB.2.1 sh hP hn ho z a).2.2.1
theorem gate_ok (c) : (gateIn g.s R n I (opened E k (g.bat R n) (rowsOf R x.cs I o)) c).Ok (R.hon R.S) := by
  have hR := bat_ok hI hB
  obtain ⟨⟨fam, fit, e⟩, -⟩ := truth_vis hI hB hp
  have lt := open_lt (o := o) hI hB hp sh hP hn ho
  have p32 : phNo I < 32 := sh.2.2.2.2.1
  have s128 := S_le hR
  refine ⟨s128, fun i hi => ⟨List.idxOf_lt_length_of_mem (Tr.mem_hon.1 hi).1, fun j hj q => ?_⟩,
    fun i j => by simp only [gateIn]; unfold zShare; exact Alg.tab_len _ _, fun m hm A N => ?_⟩
  · have a := (Tr.mem_hon.1 hi).1; have b := (Tr.mem_hon.1 hj).1
    have := List.getElem_idxOf (List.idxOf_lt_length_of_mem a)
    have q' : R.S.idxOf i = R.S.idxOf j := q
    rw [← this]; simp only [q', List.getElem_idxOf]
  · have hm' : m < 60 * R.S.length := hm
    refine gate_sum hR (a := fun i => (g.s.v.out n i).p (xb + 8192 * phNo I + 10 + m))
      (b := fun i => 1 + nuOf ((opened E k (g.bat R n) (rowsOf R x.cs I o)).map (bShare (g.s.v.out n i))) (m % 60 / 10)) ?_ ?_ A N
    · have := (fit.1 (xb + 8192 * phNo I + 10 + m)).congr fun i hi => e i hi _ (by rw [pv_eq]; omega)
      rwa [show (visB R.K (g.s.yk n) (g.d n).sh).p (xb + 8192 * phNo I + 10 + m) = 0 from if_neg (by unfold xb; omega)] at this
    · have := (nuOf_fit fit (opened E k (g.bat R n) (rowsOf R x.cs I o)) (m % 60 / 10)).congr
        (sh' := fun i => 1 + nuOf ((opened E k (g.bat R n) (rowsOf R x.cs I o)).map (bShare (g.s.v.out n i))) (m % 60 / 10))
        fun i hi => by rw [List.map_congr_left fun y hy => bShare_congr (e i hi) y (lt y hy)]
      rw [List.map_congr_left fun y _ => (vis_forms E R.K (g.s.yk n) (g.d n).sh .zero fun _ => rfl).2.2.2 y, nuOf_zero] at this
      rwa [show (1 : FP) + 0 = 1 by grind] at this
theorem gate_val {i} (hi : i ∈ R.hon R.S) {g0 c} (hg : GAt (R.hon R.S) g0 (gateIn g.s R n I (opened E k (g.bat R n) (rowsOf R x.cs I o)) c)) :
    let w := What.gate I (lag ptP R.S i 0) (R.S.idxOf i) R.S.length (opened E k (g.bat R n) (rowsOf R x.cs I o))
    g.entry E k n i w = ⟨List.zipWith (· + ·) (form E (g.s.v.out n i) (g.s.v.key n i).sec w).p
      (termsOf E k (g.bat R n) I (rowsOf R x.cs I o) g0 i), []⟩ := by
  have hR := bat_ok hI hB
  obtain ⟨v1, -, -, v4⟩ := (truth_vis hI hB hp).2 i hi
  have lt := open_lt (o := o) hI hB hp sh hP hn ho
  have p32 : phNo I < 32 := sh.2.2.2.2.1
  have s128 := S_le hR
  have hP' : phNo I < nPh := Nat.lt_of_lt_of_le hP (nph_le _ _)
  obtain ⟨gm, ga, gn, gl, ge, gp, -⟩ : g0.m = R.S.length ∧ _ := ⟨hg.1, hg.2 i hi⟩
  have hr : ∀ b s, ((g.bat R n).d.nonceKit b).r s < 16291530649 := by
    obtain ⟨a1, a2, ω, t, e⟩ := hB
    obtain ⟨_, _, a, _, _, c⟩ := hI.2.kb n a1 R ω t x e
    exact (c a2).2.2
  have bits : (opened E k (g.bat R n) (rowsOf R x.cs I o)).map (bShare (g.hid k n)) =
      (rowsOf R x.cs I o).map fun y => (g.bat R n).bit k y.1 y.2.1 y.2.2 := by
    rw [opened, List.map_map]
    refine List.map_congr_left fun y hy => ?_
    have := rows_ok hR hB.2.1 sh hP hn ho y hy
    rw [hid_bat hB]; exact hid_b k (g.bat R n) _ _ y.2.2 ⟨this.2.2.1, this.2.2.2⟩ (hr _ _)
  have nu : ∀ l, nuOf ((opened E k (g.bat R n) (rowsOf R x.cs I o)).map (bShare (g.tout k n i))) l =
      nuOf ((opened E k (g.bat R n) (rowsOf R x.cs I o)).map (bShare (g.s.v.out n i))) l +
      nuOf ((rowsOf R x.cs I o).map fun y => (g.bat R n).bit k y.1 y.2.1 y.2.2) l * ell ptP R.cOld (ptP i) := fun l => by
    rw [List.map_congr_left fun y hy => bShare_lc _ _ _ _ v1 y (lt y hy), nuOf_lc, ← bits]
  intro w
  rw [entry_non rfl]
  have hH : ¬ i ∉ (g.bat R n).H := fun z => z hi
  simp only [w, form, termsOf, hH, if_false, gm, zip_tab]
  refine congrArg (Vec.mk · []) (tab_congr fun e he => ?_)
  have al : (g.hid k n).p (xb + 8192 * phNo I + 10 + e) = ((g.bat R n).d.ex (8192 * phNo I + 10 + e) : FP) := by
    rw [hid_bat hB, show xb + 8192 * phNo I + 10 + e = xb + (8192 * phNo I + (10 + e)) by omega, Nat.add_assoc (8192 * phNo I)]
    exact hid_ex k (g.bat R n) _ _ (inX_of hP' (by omega) (by omega))
  have p1 := v4 (8192 * phNo I + e) (by omega)
  have p2 := v4 (8192 * phNo I + 7680 + e % 60) (by omega)
  rw [if_pos (by omega), ← Nat.add_assoc] at p1
  rw [if_neg (by omega), ← Nat.add_assoc, ← Nat.add_assoc] at p2
  rw [v1 _ (by rw [pv_eq]; omega), al, nu, p1, p2]
  simp only [ChalIxIn.term, ga, gn, gl, ge, gp, gateIn, HBat.xi, show (g.bat R n).H = R.hon R.S from rfl]
  split <;> grind
end

section
variable (hI : Inv E cap k j (h, g)) (L0 : LinkB E cap k j (h, g) (s, ps) τ) {n : Nat} {R : Par} {x : Fix} (hB : IsBat g n R x) {i : Id}
include hI L0 hB
theorem gated {I lam pos m L} (hw : WasLegal E cap h n i (.gate I lam pos m L)) :
    lam = lag ptP R.S i 0 ∧ pos = R.S.idxOf i ∧ m = R.S.length ∧ i ∈ R.hon R.S ∧ (∀ i ∈ R.hon R.S, ∃ cs, h.Passed n i cs) ∧
    ∃ φ u o, φ.I = I ∧ φ.b = g.s.blk n ∧ ps.phs[u]? = some φ ∧ ps.at (g.s.blk n) I = some (g.bat R n, φ, u) ∧ PhAt E k h g s τ φ n R x ∧
      φ.o = some o ∧ φ.rows = rowsOf R x.cs I o ∧ o.length = 2 * (nonces I).length ∧ L = opened E k (g.bat R n) φ.rows ∧
      s.cz (n, I) = (φ.rows.map fun y => y.2.2) ∧ Shape I ∧ phNo I < R.nph x.cs ∧ ∀ a ∈ nonces I, a < R.K := by
  obtain ⟨a1, a2, a3, st, L₀, e, all, hL⟩ := truth_gate hI hB hw
  have hi := (passed_of hI hB hw).2
  have f := all i hi
  obtain ⟨_, φ, u, o, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := picks hI L0 hB (.inr ⟨_, f⟩)
  refine ⟨a1, a2, a3, hi, fun i' m => (passed_of hI hB (.inr ⟨_, all i' m⟩)).1, φ, u, o, b1, b2, b3, b4, b5, b6, b7, b8,
    b7 ▸ hL o (b9.trans b7) b8, ?_, b10⟩
  rw [L0.cz n R x hB i st I L₀ _ f, b9]

theorem ent_gate {I lam pos m L} (hl : Legal E h cap (.form n i (.gate I lam pos m L))) :
    Sure ((entry E s R x.cs n i (form E (s.v.out n i) (s.v.key n i).sec (.gate I lam pos m L)) (.gate I lam pos m L)).via
      (fun2 E k cap.blk) ps) τ (PostE E cap k j h g n i (.gate I lam pos m L)) := by
  obtain ⟨rfl, rfl, rfl, hi, hp, φ, u, o, rfl, b2, b3, b4, b5, b6, b7, ho, rfl, hc, sh, hP, hn⟩ := gated hI L0 hB (.inl hl)
  have hv : g.s.v = s.v := by rw [L0.core]; rfl
  have hb : s.blk n = g.s.blk n := by rw [L0.core]; rfl
  generalize ew : What.gate φ.I (lag ptP R.S i 0) (R.S.idxOf i) R.S.length (opened E k (g.bat R n) φ.rows) = w at *
  have L1 := LB.of_link hI L0 (.form n i w, .vec (g.entry E k n i w))
  have val : ∀ g0 c, GAt (R.hon R.S) g0 (gateIn g.s R n φ.I (opened E k (g.bat R n) φ.rows) c) → g.entry E k n i w =
      ⟨List.zipWith (· + ·) (form E (s.v.out n i) (s.v.key n i).sec w).p (termsOf E k (g.bat R n) φ.I φ.rows g0 i), []⟩ := fun g0 c a => by
    rw [← hv, ← ew, b7]; rw [b7] at a; exact gate_val hI hB hp sh hP hn ho hi a
  generalize form E (s.v.out n i) (s.v.key n i).sec w = v0 at *
  subst ew
  cases c : φ.g with
  | some g0 =>
    have gz := b5.2.2.2.1
    rw [c, Option.map_some] at gz
    have same : upd s.gz (n, φ.I) (some (termsOf E k (g.bat R n) φ.I φ.rows g0)) = s.gz := funext fun y => by
      unfold E2E.upd; split
      · rename_i q; rw [q, gz]
      · rfl
    simp only [entry, gz, via, same]
    exact Sure.ret ⟨congrArg VA.vec (val g0 _ (b5.2.2.2.2 g0 c).2.2).symm, L1.to_link fun _ => by rw [gz]; rfl⟩
  | none =>
    have gz := b5.2.2.2.1
    rw [c, Option.map_none] at gz
    have eg : gateIn s R n φ.I (opened E k (g.bat R n) φ.rows) (s.cz (n, φ.I)) =
        gateIn g.s R n φ.I (opened E k (g.bat R n) φ.rows) (φ.rows.map fun y => y.2.2) := by
      rw [hc]; unfold gateIn; rw [hv]
    have ok := gate_ok (o := o) hI hB hp sh hP hn ho (φ.rows.map fun y => y.2.2)
    rw [← b7] at ok
    generalize eG : gateIn g.s R n φ.I (opened E k (g.bat R n) φ.rows) (φ.rows.map fun y => y.2.2) = G at *
    have refl : GAt (R.hon R.S) G G := ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    have test : φ.o ≠ none ∧ φ.g = none ∧ G.Ok (g.bat R n).H := ⟨by rw [b6]; nofun, c, ok⟩
    simp only [entry, gz, via, eg, hb, fun2, b4, test, ne_eq, not_false_eq_true, and_self, not_true_eq_false, if_false, Prog.bind]
    have hu := (List.getElem?_eq_some_iff.1 b3).1
    have look : ∀ (a : Nat) χ, (ps.phs.set u { φ with g := some G })[a]? = some χ →
        (a = u ∧ χ = { φ with g := some G }) ∨ (a ≠ u ∧ ps.phs[a]? = some χ) := fun a χ e => by
      by_cases q : u = a
      · subst q; rw [List.getElem?_set_self hu] at e; cases e; exact .inl ⟨rfl, rfl⟩
      · rw [List.getElem?_set_ne q] at e; exact .inr ⟨fun z => q z.symm, e⟩
    refine Sure.ret ⟨congrArg VA.vec (val G (φ.rows.map fun y => y.2.2) (by rw [eG]; exact refl)).symm, LB.to_link (s := { s with gz := upd s.gz (n, φ.I) (some (termsOf E k (g.bat R n) φ.I φ.rows G)) })
      (ps := { ps with phs := ps.phs.set u { φ with g := some G } }) { L1 with
        phs := fun χ m => ?_, one := fun a a' χ χ' e e' p p' => ?_, pz := fun n' I' q => ?_, gate := fun n' R' x' a i' I' l1 l2 l3 l4 v' f => ?_ }
      fun _ => by show (upd s.gz _ _ (n, φ.I)).isSome = true; rw [upd_self]; rfl⟩
    · obtain ⟨a, ha⟩ := List.getElem?_of_mem m
      rcases look a χ ha with ⟨rfl, rfl⟩ | ⟨ne, ha⟩
      · obtain ⟨d1, d2, d3, -, -⟩ := L1.phAt hB (List.mem_of_getElem? b3) b2
        exact ⟨n, R, x, hB, b2, d1, d2, d3, upd_self _ _ _, fun g0 z => by
          cases z; exact ⟨⟨i, _, _, _, _, _, List.mem_cons_self⟩, fun i' m => let ⟨cs, p⟩ := hp i' m; ⟨cs, passed_cons p⟩, by rw [← eG] at refl ⊢; exact refl⟩⟩
      · obtain ⟨n', R', x', a1, a2, d1, d2, d3, d4, d5⟩ := L1.phs χ (List.mem_of_getElem? ha)
        refine ⟨n', R', x', a1, a2, d1, d2, d3, (upd_ne _ _ fun z => ne ?_).trans d4, d5⟩
        have z1 : n' = n := congrArg Prod.fst z
        exact L1.one a u χ φ ha b3 (by rw [a2, b2, z1]) (congrArg Prod.snd z)
    · rcases look a χ e with ⟨q1, q2⟩ | ⟨_, d⟩ <;> rcases look a' χ' e' with ⟨q3, q4⟩ | ⟨_, d'⟩
      · rw [q1, q3]
      · subst q2; rw [q1]; exact L1.one _ _ φ χ' b3 d' p p'
      · subst q4; rw [q3]; exact L1.one _ _ χ φ d b3 p p'
      · exact L1.one _ _ χ χ' d d' p p'
    · have new : ({ φ with g := some G } : HPh) ∈ ps.phs.set u { φ with g := some G } := List.mem_set hu _
      by_cases z : (n', I') = (n, φ.I)
      · cases z; exact ⟨R, x, hB, _, new, b2, rfl⟩
      · obtain ⟨R', x', a, χ, m, b⟩ := L1.pz n' I' (q.imp_right fun q => by dsimp only at q; rwa [upd_ne _ _ z] at q)
        obtain ⟨a', ha⟩ := List.getElem?_of_mem m
        by_cases q : u = a'
        · subst q; cases Option.some.inj (ha.symm.trans b3); exact ⟨R', x', a, _, new, b⟩
        · exact ⟨R', x', a, χ, List.mem_of_getElem? ((List.getElem?_set_ne q).trans ha), b⟩
    · by_cases z : (n', I') = (n, φ.I)
      · rw [z]; show (upd s.gz _ _ (n, φ.I)).isSome = true; rw [upd_self]; rfl
      · show (upd s.gz _ _ (n', I')).isSome = true; rw [upd_ne _ _ z]; exact L1.gate n' R' x' a i' I' l1 l2 l3 l4 v' f
end

end E2E.PB.Rf
