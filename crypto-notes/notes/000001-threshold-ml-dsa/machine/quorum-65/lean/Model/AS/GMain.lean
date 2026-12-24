import Model.AS.GAlg
import Model.AS.GEnd
import Model.AB.Main
import Model.PL.Z
/-! Hop B for a guess. -/
namespace E2E.AS.Gu
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL E2E.AB
open E2E.PB (PH Tb lz ex hk)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unifNat draws keyLaw tab

/-- ms holds the messages of all requests. -/
def Cov (h : VHA) (ms : List Bytes) : Prop := ∀ n i I M v, (flat h).Formed n i (.psi I M) v → M ∈ ms
noncomputable def winG (c : Cx) (y : Nt × SE × c.Z) (τ : Tb) : Rat := exF c.E c.k c.cap.blk (last c.E y.2.1 y.1) y.2.2 τ fun o z τ' =>
  if c.k.pass then ex (finishN .one c.E c.k z.1.h.kr o z.1.h.msgs) τ' fun b _ => ind b else 0
noncomputable def rightG (c : Cx) (y : Nt × SE × c.Z) (q : VQA) : PH (VAA × (Nt × SE × c.Z)) :=
  (c.right y.2 (plainQ q)).map fun r => (r.1, y.1.after q, r.2)
theorem winG_nonneg (c : Cx) (y τ) : 0 ≤ winG c y τ := exF_nonneg _ _ _ fun _ _ _ => by
  split
  · exact PB.ex_nonneg _ _ fun _ _ => ind_nonneg _
  · exact Rat.le_refl
theorem win_one {c : Cx} {h s σ τ ms n p G} {z : c.Z} (A : AB.At c h s σ z τ) (l : Legal c.E (flat h) c.cap (.guess n p G))
    (here : ∀ m j k d, (flat h).Stored m j p k d → Here (flat h) m j) (w : ((flat h).firsts .keygen)[c.j]? = some n) (ok : G.Ok c.E s.v.disk p)
    (cov : Cov h ms) (o) : 1 ≤ winG c ((ms, some (p, G)), { σ with out := o }, z) τ := by
  obtain ⟨m, i, k', d, hs, hr, more⟩ := l.2.2.2
  obtain ⟨ne, hit, y, ys, yt, yf⟩ := ok
  obtain ⟨ek, R, hR, ef, len, nd, hL⟩ := more ne
  have hm : m ∈ σ.lin := (A.r.lin m).2 ⟨n, w, hr⟩
  obtain ⟨r, er, rfl⟩ := A.run hR
  obtain ⟨x, ix, sh, i1, i2, i3⟩ := disk_true A hm hs er
  obtain ⟨e, e1, e2, pass, fit⟩ := A.r.key m x r i p k' d ix er hs
  obtain ⟨F, f1, f2⟩ := sh.fam
  have own := (A.r.own p ((x, d), if i.val < 128 then i else i - 128)).2 ⟨m, i, k', hs, ix, rfl⟩
  generalize (if i.val < 128 then i else i - 128) = u at i1 i2 i3 own
  have gf : G.f = deg r.1.R := ef
  have ey : ∀ t, t < 2816 → y t = c.k.s t := fun t ht => by
    have a := ((fit.1 t).subset fun b hb => mem_olds.2 (hL b hb).1).congr
      (sh' := fun b => (s.v.disk (p.1, Fin.ofNat 128 b.val)).p.getD t 0) fun b hb => by
        obtain ⟨lt, j', q, st⟩ := hL b hb
        obtain ⟨x', ix', -, j1, -, j3⟩ := disk_true A hm st er
        obtain rfl : x = x' := Option.some.inj (ix.symm.trans ix')
        rw [j3, show (if j'.val < 128 then j' else j' - 128) = b from Fin.ext (j1.trans q)]; rfl
    refine PB.Alg.short_cast (ys t ht) (c.short t ht) ((Fit.unique (placePt_distinct (by decide) nd (.inl fun a ha => (hL a ha).1)) len (yf t ht)
      (gf ▸ a)).trans ?_)
    simp only [kap, Sec.add, shiftS, hk, if_pos ht]; grind
  have ht : G.k.t = tOf (c.E.xa G.k.ρ) c.k.s := yt.symm.trans (PB.Alg.tOf_congr2 _ ey)
  have big : G.L.length ≤ 128 := olds_len ▸ nd.length_le_of_subset fun b hb => mem_olds.2 (hL b hb).1
  have uC : u ∉ σ.C x := fun q => by
    obtain ⟨R', a, b⟩ := here m i k' d hs
    obtain rfl : r.1.R = R' := Option.some.inj (hR.symm.trans a)
    have := ((sh.C.2.2 u).1 q).2
    rw [i2, b] at this; cases this
  generalize el : (olds.filter fun t => t ≠ u ∧ t ∉ σ.C x).take (G.f - (σ.C x).length) = l
  have ml : ∀ t ∈ l, t.val < 128 ∧ t ≠ u ∧ t ∉ σ.C x := fun t q =>
    have a := List.mem_filter.1 (List.mem_of_mem_take (el ▸ q)); ⟨mem_olds.1 a.1, _root_.of_decide_eq_true a.2⟩
  have nl : l.Nodup := el ▸ (olds_nodup.sublist List.filter_sublist).sublist (List.take_sublist _ _)
  have ll : l.length = G.f - (σ.C x).length := by have := room u (σ.C x); rw [← el, List.length_take]; omega
  obtain ⟨σ', z', r1, r2, r3, r4, r5⟩ := run_spare (E := c.E) (k := c.k) (n := c.cap.blk) (τ := τ) l { σ with out := o } z f1
    (fun b hb => (A.r.rd b).2 (A.r.len.2.1 ▸ hb)) sh.C.1 sh.sh nl (fun t q => ⟨(ml t q).1, (ml t q).2.2⟩) (by rw [ll, f2, gf]; exact Nat.le_refl _)
  have mC : ∀ t ∈ σ'.C x, t ≠ u ∧ t.val < 128 := fun t q => by
    rcases List.mem_append.1 (r2 ▸ q) with q | q
    · have := ml t (List.mem_reverse.1 q); exact ⟨this.2.1, this.1⟩
    · exact ⟨fun v => uC (v ▸ q), ((sh.C.2.2 t).1 q).1⟩
  have dk := disk_plus (K' := fun t => (σ'.disk (x, d) t).sec) fit (C := σ'.C x)
    (r2 ▸ List.nodup_append.2 ⟨(List.reverse_perm l).nodup_iff.2 nl, sh.C.2.1, fun a q b v w => (ml a (List.mem_reverse.1 q)).2.2 (w ▸ v)⟩)
    (fun t q => (mC t q).2) (by rw [r2, List.length_append, List.length_reverse, ll, ← gf]; dsimp only; omega)
    (fun t q => by simp only [SE.disk, r3 t q, sto]) (i := u) (by omega) (v := s.v.disk p) (i3 ▸ PB.stored_len ..) (by rw [i3]; rfl)
  have hl := fun t q => And.intro (mC t q).1 (iff_of_true (mC t q).2 (show u.val < 128 by omega))
  obtain ⟨y0, hy, py⟩ := PB.Alg.hit_candidate c.E c.short ht ⟨PB.Alg.ell_half (by decide) _ u hl, PB.Alg.ell_half (by decide) _ u hl⟩
    ⟨PB.Alg.tab_len .., PB.Alg.tab_len ..⟩ (dk ▸ hit)
  have kr := A.f.kr
  rw [if_neg (Nat.not_le.2 (A.late hm))] at kr
  obtain ⟨_, kr⟩ := kr
  simp only [winG, last, own, el]
  rw [exF_bind, r1, r4, e1, Option.getD_some]
  split
  · next v hv =>
    have pv := List.find?_some hv
    rw [decide_eq_true_eq] at pv
    rw [exF_liftS, ← PB.Rr.signZero_const (E := c.E) G.k v ms τ 1]
    refine PB.ex_mono _ _ fun b hb => ?_
    obtain ⟨z1, z2⟩ := hopZ c.E _ v ms τ pv.1 pv.2 b hb
    have nm : b.1.1 ∉ z.1.h.msgs := fun q => by
      rw [A.f.msgs, List.mem_reverse] at q
      obtain ⟨φ, q1, q2⟩ := List.mem_map.1 q
      obtain ⟨_, -, ⟨_, _, q3⟩, -⟩ := A.f.phs φ q1
      exact z1 (q2 ▸ cov _ _ _ _ _ q3)
    rw [if_pos pass, finishN_one, r5]
    simp only [PF2.finish, kr, e1, if_neg nm, ← e2, ← ek]
    exact le_of_eq' z2.symm
  · next hv => exact absurd (_root_.decide_eq_true py) (List.find?_eq_none.1 hv y0 hy)
theorem step_any (c : Cx) : ∀ x : VQ, ¬ x.final → StepQ c x
  | .hash x, _ => step_hash c x | .new R, _ => step_new c R | .join n i l kn src, _ => step_join c n i l kn src
  | .reply n i x, _ => step_reply c n i x | .fin n i, _ => step_fin c n i | .peek n i l kn, _ => step_peek c n i l kn
  | .form n i w, _ => step_form c n i w | .encResp n i I x, _ => step_encResp c n i I x | .store n i p k d, _ => step_store c n i p k d
  | .forge .., f => absurd trivial f | .guess .., f => absurd trivial f
theorem Cov.q {h : VHA} {t : Nt} (v : Cov h t.1) (x M a) : Cov ((.q x M, .a a) :: h) (t.after (.q x M)).1 := fun n i I m y e => by
  rcases List.mem_cons.1 e with e | e
  · cases e; exact List.mem_cons_self
  · have := v n i I m y e
    unfold Nt.after; split
    · exact List.mem_cons_of_mem _ this
    all_goals exact this
theorem won_zero {j : Nat} {h : VHA} (l : ∀ x ∈ flat h, ¬ x.1.final) : ind (decide (WonG j h)) = 0 := by
  rw [_root_.decide_eq_false fun w => ?_]; rfl
  unfold WonG at w; split at w
  · exact l _ List.mem_cons_self trivial
  · exact w
theorem map_fail {α β : Type} (f : α → β) : (Prog.fail : PH α).map f = Prog.fail := by
  unfold Prog.map Prog.fail Prog.bind; exact congrArg _ (funext fun b => b.elim)
theorem main (c : Cx) {α : Type} (T : Prog VQA VAA α) :
    val c.left (fun s _ => ind (decide (WonG c.j s.1))) T ([], {}) [] ≤ val (rightG c) (winG c) T (([], none), {}, AW.z0 _) [] := by
  refine val_le_cont c.left (rightG c) _ _ _ (fun a b τ => Link c.E c.k c.j a b.2 τ ∧ Cov a.1 b.1.1) (base_keeps c.X c.G c.E c.nC c.cap (some c.k) c.j)
    (fun _ => ind_nonneg _) (winG_nonneg c) (fun s s' τ _ L => by rw [won_zero L.1.2.live]; exact winG_nonneg ..)
    (fun ⟨h, s⟩ ⟨t, σ, z⟩ τ q f f' B L C => ?_) T _ _ _ (base_init ..) ⟨link_init .., nofun⟩
  have A : AB.At c h s σ z τ := ⟨B, L.1.1, L.1.2⟩
  obtain ⟨H, H0, H1, H2⟩ := C.halt
  rw [ex_guarded]
  split
  case isFalse => exact PB.ex_nonneg _ _ C.nn
  rename_i l
  have nn := PB.ex_nonneg (rightG c (t, σ, z) q) τ C.nn
  cases q with
  | corruption pl ps =>
    obtain ⟨σ', z', a1, a2, a3, a4⟩ := step_corruption c h s σ z τ pl ps A l
    rw [rightG, PB.ex_map, show plainQ (.corruption pl ps) = .corruption pl ps from rfl, right_eq, simE, if_neg (by rw [A.f.out]; decide), exF_map, a1, AB.core1,
      PB.ex_ret]
    dsimp only
    rw [a2]
    refine Rat.le_trans ?_ (le_of_eq' (congrArg (fun d => f' (.opened _ d, _) τ) (List.map_congr_left a3).symm))
    exact C.le _ _ _ _ ⟨a4 _, fun n i I M v e => L.2 n i I M v (remark_formed.1 e)⟩
  | q x M =>
    rw [AB.core1, PB.ex_map]
    by_cases fin : x.final
    · have st := fun a τ' => H1 (.a a) ((.q x M, .a a) :: h, s) τ' (stuck_left c s fun g => g.1 _ List.mem_cons_self fin)
      cases x with
      | forge n k m y =>
        refine Rat.le_trans ?_ nn
        rw [coreQ, PB.ex_map]
        exact E_le_const _ Rat.le_refl fun r _ => Rat.le_trans (st _ _) (by
          rw [_root_.decide_eq_false (p := WonG _ _) id]; exact le_of_eq' (Rat.mul_zero _))
      | guess n p G =>
        rw [coreQ, PB.ex_ret]
        refine Rat.le_trans (st _ _) ?_
        by_cases w : ((flat h).firsts .keygen)[c.j]? = some n ∧ G.Ok c.E s.v.disk p
        · rw [rightG, PB.ex_map, show plainQ (.q (.guess n p G) M) = .q (.forge n G.k [] []) M from rfl, right_q c A.f.out, simQ, exF_ret,
            _root_.decide_eq_true w.2, H2 _ _ _ fun q => by rw [rightG, stuck_right c z rfl]; exact map_fail _]
          exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (ind_le_one _) (win_one A l.1 l.2 w.1 w.2 L.2 _)) (H0 _)
        · refine Rat.le_trans (le_of_eq' ?_) nn
          rw [_root_.decide_eq_false (p := WonG _ _) fun v => ?_]; exact Rat.mul_zero _
          by_cases o : G.Ok c.E s.v.disk p
          · rw [_root_.decide_eq_true o] at v; exact w ⟨v, o⟩
          · rw [_root_.decide_eq_false o] at v; exact v
      | _ => exact fin.elim
    · rw [rightG, PB.ex_map, show plainQ (.q x M) = .q x M by cases x <;> first | rfl | exact absurd trivial fin, right_q c A.f.out]
      refine Rat.le_trans (PB.ex_mono _ _ fun r _ => ?_) (step_any c x fin h s σ z τ M
        (fun r τ' => if Cov r.2.1 (t.after (.q x M)).1 then f r τ' else 0) (fun r => f' (r.1, t.after (.q x M), r.2)) A l.1 l.2
        ⟨fun a u u' τ' k => ?_, fun _ _ => C.nn _ _, fun r => ?_, fun a u τ' k b => ?_⟩)
      · rw [if_pos (L.2.q x M _)]; exact Rat.le_refl
      · split
        · exact C.le _ _ _ _ ⟨k, ‹_›⟩
        · exact C.nn _ _
      · by_cases v : Cov r.2.1 (t.after (.q x M)).1
        · simp only [v, if_true]; exact C.stable r
        · simp only [v, if_false]; intro _ _; rw [E_zero]
      · split
        · refine Rat.le_trans (H1 a u τ' (stuck_left c u.2 fun g => Nat.not_le.2 b g.2.1)) ?_
          rw [won_zero k]; simp
        · exact Rat.le_refl
theorem ex_note (c : Cx) {α : Type} (T : Prog VQA VAA α) (t σ) (z : c.Z) (τ g) :
    ex (((T.via note t).via (simE c.X c.E c.j) σ).via (funZ c.E c.k c.cap.blk) z) τ (fun r τ' => g (r.1.1.2, r.1.2, r.2) τ') =
      val (rightG c) g T (t, σ, z) τ := by
  induction T generalizing t σ z τ with
  | ret x => rw [val_ret]; simp only [Prog.via, PB.ex_ret]
  | ask q k ih => rw [val_ask]; simp only [Prog.via, note, Prog.bind, PB.ex_via_bind, ih, rightG, coreF, PB.ex_map]
  | coin d k ih => rw [val_coin]; simp only [Prog.via, PB.ex_coin, ih]
theorem hopBG : StmtBG := fun X E nC cap j _ T => by
  refine Rat.le_trans (flat_le X .one E nC cap j (WonG j) T) ?_
  rw [val_early]
  refine E_mono_supp fun k hk => Rat.le_trans (main ⟨X, .one, E, nC, cap, k, j, PB.fkey_short hk⟩ T) (le_of_eq' ?_)
  rw [← ex_note]
  split
  · next p =>
    show _ = ex _ [] fun b _ => ind b
    rw [AW.gameZ, PB.ex_bind, simX, PB.ex_via_bind]
    simp only [winG, exF, p, if_true]
  · next p => simp only [winG, exF, p, ex, E_zero, Bool.false_eq_true, if_false]

end E2E.AS.Gu
