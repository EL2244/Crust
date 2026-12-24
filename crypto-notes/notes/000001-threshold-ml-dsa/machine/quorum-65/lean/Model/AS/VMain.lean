import Model.AS.VInv
import Model.AS.FDefs
import Model.AB.HistR
import Model.AL.PCorruption
import Model.PC.VMain
/-! What the ideal vault holds. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AL E2E.AD E2E.AD.UB E2E.AB
open E2E.PB (form_fit stored_fit form_len sums_iff)
open E2E.PB.Tr (FitS.congr FitS.move fitS_nil hon_distP hon_distQ hon_len longQ_true short_true tab_len tab_getD ext_getD)
open E2E.PC (Fits sideDeg)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab secOf

variable {G : End} {E : Env} {nC : Nat} {cap : Caps} {h : VHA} {s : S1} {g g' : VH}
theorem store_mono (l : Le g' g) {R' R n cs k d} (w : Was R' R) (x : LegalStore E g' R' n cs k d) : LegalStore E g R n cs k d := by
  have sub : ∀ j ∈ R.hon R.S, j ∈ R'.hon R.S := fun _ => w.hon
  obtain ⟨e, -⟩ := w
  generalize R.C = C at e
  subst e
  unfold LegalStore at x ⊢
  by_cases c : R'.kind = .keygen
  · rw [if_pos c] at x
    rw [if_pos (show (withC R' C).kind = .keygen from c)]
    obtain ⟨e1, e2, tt, V, a1, a2, a3, a4, a5⟩ := x
    exact ⟨e1, e2, tt, V, fun j m => l.formed (a1 j (sub j m)), ⟨a2.1, P.long_less sub a2.2⟩, fun j m => l.formed (a3 j (sub j m)),
      ⟨a4.1, fun t ht => let ⟨u, b1, b2⟩ := a4.2 t ht; ⟨u, fun j m => b1 j (sub j m), b2⟩⟩, a5⟩
  · rw [if_neg c] at x
    rw [if_neg (show ¬ (withC R' C).kind = .keygen from c)]
    exact let ⟨a, b, m, d', p⟩ := x; ⟨a, b, m, d', l.parent p⟩
theorem sto_facts (l : AllLegal G E nC cap h) {n i p k d} (x : (flat h).Stored n i p k d) :
    ∃ R cs, (flat h).pars[n]? = some R ∧ (flat h).Passed n i cs ∧ LegalStore E (flat h) R n cs k d := by
  induction h with
  | nil => obtain ⟨_, x⟩ := x; cases x
  | cons y h ih =>
    have up : Le (flat h) (flat (y :: h)) → (∃ R cs, (flat h).pars[n]? = some R ∧ (flat h).Passed n i cs ∧ LegalStore E (flat h) R n cs k d) →
        ∃ R cs, (flat (y :: h)).pars[n]? = some R ∧ (flat (y :: h)).Passed n i cs ∧ LegalStore E (flat (y :: h)) R n cs k d :=
      fun le ⟨R, cs, a, b, c⟩ => let ⟨R1, a1, w⟩ := le.par n R a; ⟨R1, cs, a1, le.passed b, store_mono le w c⟩
    obtain ⟨q | ⟨pl, ps⟩, a⟩ := y
    · cases a with
      | opened => exact ih l.2 x
      | a a =>
        refine up (Le.cons _ _) ?_
        rcases SKC.W.stored_cons x with rfl | x
        · obtain ⟨_, _, _, R, cs, b1, b2, _, b3⟩ := l.1.1
          exact ⟨R, cs, b1, b2, b3⟩
        · exact ih l.2 x
    · exact up (Le.remark _ _) (ih l.2 (remark_stored.1 x))
theorem sec_olds {f K a} (hf : f ≤ 63) (x : FitS f olds K a) : secOf olds K = a :=
  have nd : olds.Nodup := (List.nodup_finRange 256).sublist List.filter_sublist
  (ext_fit x (List.Subset.refl _) (placePt_distinct (by decide) nd (.inl fun _ => mem_olds.1))
    (placePt_distinct (by decide) nd (.inl fun _ => mem_olds.1)) (by rw [olds_len]; omega) fun _ _ => rfl).2
theorem fit_sub {f H L K a} (x : FitS f L K a) (sub : ∀ j ∈ H, j ∈ L) : FitS f H K a := FitS.move x fun j m => ⟨j, sub j m, rfl, rfl⟩
theorem down_mod {R : Par} {j : Id} (c : if R.kind = .reshare then 128 ≤ j.val else j.val < 128) :
    (down R j).val < 128 ∧ (down R j).val % 128 = j.val % 128 ∧ (R.kind = .reshare → down R j + 128 = j) := by
  by_cases k : R.kind = .reshare
  · rw [if_pos k] at c
    obtain ⟨a, rfl⟩ := PA.exists_new c
    rw [PA.down_new k]
    exact ⟨a.isLt, by simp [oldId, newId], fun _ => PA.up_old a⟩
  · rw [if_neg k] at c
    unfold down; rw [if_neg k]; exact ⟨c, rfl, fun z => absurd z k⟩

section
variable (B : Base G E nC cap h s)
include B
/-- The output of a place that has passed, in a run that is no resharing. -/
theorem out_of {n : Nat} {r i cs} (e : s.runs[n]? = some r) (k : r.1.R.kind ≠ .reshare) (p : (flat h).Passed n i cs) :
    i ∈ r.1.R.S ∧ Jd (flat h) n i ∧ s.v.out n i = (r.2.O i).add (r.2.W i) ∧ r.1.cs = some (cs.take (r.1.R.k + 6)) := by
  obtain ⟨a, b, c⟩ := (B.run n r e).pass i cs p
  rw [if_neg k] at a
  rcases c with c | ⟨c, d⟩
  · rw [(B.run n r e).md.1 k] at c; cases c
  · rw [if_neg k] at d
    exact ⟨a, b, by rw [c, outV, if_neg k], d⟩
theorem key_of {n m k d R R'} {fam : Id → Sec} (par : (flat h).Parent n m k d) (e : (flat h).pars[n]? = some R) (e' : (flat h).pars[m]? = some R')
    (all : ∀ i p k', (flat h).Stored m i p k' d → (s.v.disk p).sec = fam (down R' i)) :
    R.f = sideDeg R' ∧ ∀ i ∈ R.S, Jd (flat h) n i → (s.v.key n i).sec = fam i := by
  have H := B.legal.hs
  obtain ⟨nk, fo⟩ := H.fol n m k d R R' par e e'
  refine ⟨fo.2.1, fun i hi ⟨src, ji⟩ => ?_⟩
  obtain ⟨R2, e2, -, sr⟩ := H.src n i src ji
  rw [e] at e2; cases e2
  rw [if_neg (fun c => c.elim nk fun c => c hi)] at sr
  obtain ⟨p, m2, j2, k2, d2, R'', rfl, s2, e2, dn⟩ := sr
  obtain ⟨rfl, rfl, rfl⟩ := H.par1 n _ _ _ _ _ _ par ⟨i, p, j2, ji, s2⟩
  rw [e'] at e2; cases e2
  rw [B.key n i _ ji, ← dn]; exact all j2 p _ s2
variable (V : Val (flat h) s)
include V
theorem kg_of {n : Nat} {r} (e : s.runs[n]? = some r) (k : r.1.R.kind = .keygen) (c : r.1.cs.isSome) : ∃ a0 w0 d, keyDraw.Supp d ∧
    secAt s n = some (newK a0 w0 d) ∧ FitS r.1.R.f olds r.2.O (newK a0 w0 d) ∧ ∀ i, (r.2.O i).add (r.2.W i) = r.2.O i := by
  obtain ⟨a, ft, z⟩ := V.kb n r e (by rw [k]; nofun) c
  obtain ⟨a0, w0, d, sd, rfl⟩ := z k
  refine ⟨a0, w0, d, sd, ?_, ft, fun i => by rw [((B.run n r e).low i).2.2 (by rw [k]; nofun), add_zero']⟩
  unfold secAt; rw [e, Option.bind_some, if_pos ⟨k, c⟩, sec_olds (B.legal.hs.ok n _ (par_of B e)).f_le ft]
/-- The disks of a sharing lie on one family over all 128 points. -/
theorem disk_fam {m n} (rt : (flat h).Root m n) : ∀ R i p k d, (flat h).pars[m]? = some R → (flat h).Stored m i p k d →
    ∃ a i0 p0 d0 fam, secAt s n = some a ∧ (flat h).Stored n i0 p0 k d0 ∧ FitS (sideDeg R) olds fam (stored .keygen a d0).sec ∧
      ∀ i' p' k', (flat h).Stored m i' p' k' d → (s.v.disk p').sec = fam (down R i') := by
  have H := B.legal.hs
  induction rt with
  | @self m R e0 c =>
    intro R0 i p k d e st
    obtain rfl : R = R0 := Option.some.inj (e0.symm.trans e)
    obtain ⟨r, er, rfl⟩ := run_of B e
    have nr : r.1.R.kind ≠ .reshare := by rw [c]; nofun
    obtain ⟨_, cs, -, ps, -⟩ := H.sto _ _ _ _ _ st
    obtain ⟨a0, w0, dd, -, a1, a2, a3⟩ := kg_of B V er c (by rw [(out_of B er nr ps).2.2.2]; rfl)
    refine ⟨_, i, p, d, fun j => (stored .keygen (r.2.O j) d).sec, a1, st, ?_, fun i' p' k' st' => ?_⟩
    · unfold sideDeg; rw [if_neg nr]; exact stored_fit _ a2 d
    · rcases (B.run m r er).store _ _ _ _ st' with z | z
      · rw [(B.run m r er).md.1 nr] at z; cases z
      · rw [z, outV, if_neg nr, a3, c, down, if_neg nr]
  | @step m m1 n k1 d1 par _ ih =>
    intro R i p k d e st
    obtain ⟨r, er, rfl⟩ := run_of B e
    have O := B.run m r er
    obtain ⟨_, p1, j1, -, s1⟩ := id par
    obtain ⟨R', _, e', -⟩ := H.sto _ _ _ _ _ s1
    obtain ⟨R1, cs, e1, ps, ls⟩ := sto_facts B.legal st
    rw [e] at e1; cases e1
    unfold LegalStore at ls
    rw [if_neg (H.fol _ _ _ _ _ _ par e e').1] at ls
    obtain ⟨c, rfl, m2, d2, par2⟩ := ls
    obtain ⟨rfl, rfl, rfl⟩ := H.par1 _ _ _ _ _ _ _ par par2
    obtain ⟨a, i0, p0, d0, fam, a1, a2, a3, a4⟩ := ih R' j1 p1 _ _ e' s1
    obtain ⟨k1, k2⟩ := key_of B par e e' a4
    have pa := (O.pass i cs ps).2.2
    rw [if_pos c] at pa
    obtain ⟨md, κ⟩ := V.rs m r er (pa.elim (fun z => by rw [z]; nofun) fun z => by rw [O.md.2 c z.2.1]; nofun) fam _ (k1 ▸ a3)
      fun j hj ⟨src, ji⟩ => by rw [O.key j src ji]; exact k2 j hj ⟨src, ji⟩
    have no : r.1.md ≠ some false := by rw [md]; nofun
    have ft := (pa.resolve_left no).2.2
    rw [κ, PC.stored_vec] at ft
    refine ⟨a, i0, p0, d0, fun j => (stored .reshare (r.2.O (j + 128)) (cs.getD 2 .nil).sum).sec, a1, a2, ?_, fun i' p' k' st' => ?_⟩
    · unfold sideDeg; rw [if_pos c]
      refine FitS.move ft fun j hj => ?_
      obtain ⟨u, rfl⟩ := PA.exists_old (mem_olds.1 hj)
      rw [PA.up_old]
      exact ⟨newId u, by simp [news', newId], by simp [oldId, newId], rfl⟩
    · obtain ⟨_, cs', -, ps', -⟩ := H.sto _ _ _ _ _ st'
      have mem := (O.pass i' cs' ps').1
      rw [if_pos c] at mem
      rw [(O.store _ _ _ _ st').resolve_left no, outV, if_pos c, c]
      dsimp only
      rw [(down_mod (by rw [if_pos c]; exact ((H.ok _ _ e).N_ok c).2.2.1 i' mem)).2.2 c]
/-- The loaded shares of a run with a root lie on one family of degree f. -/
theorem key_fam {n m n0 k d R} (par : (flat h).Parent n m k d) (rt : (flat h).Root m n0) (e : (flat h).pars[n]? = some R) :
    ∃ K b, FitS R.f olds K b ∧ ∀ i ∈ R.S, Jd (flat h) n i → (s.v.key n i).sec = K i := by
  obtain ⟨_, p1, j1, -, s1⟩ := id par
  obtain ⟨R', _, e', -⟩ := B.legal.hs.sto _ _ _ _ _ s1
  obtain ⟨a, _, _, d0, fam, -, -, a3, a4⟩ := disk_fam B V rt R' j1 p1 _ _ e' s1
  obtain ⟨k1, k2⟩ := key_of B par e e' a4
  exact ⟨fam, _, k1 ▸ a3, k2⟩
theorem batFit : BatFit (flat h) s := fun n r n0 er kb cs rt => by
  have H := B.legal.hs
  have e := par_of B er
  obtain ⟨m, k, d, par, rt'⟩ := H.root_has rt e (by rw [kb]; nofun)
  obtain ⟨K, b, f, c⟩ := key_fam B V par rt' e
  refine ⟨(V.kb n r er (by rw [kb]; nofun) cs).imp fun _ z => z.1, K, b, f, fun i p ji => c i (byContradiction fun z => ?_) ⟨_, ji⟩⟩
  obtain ⟨R2, e2, -, sr⟩ := H.src n i _ ji
  rw [e] at e2; cases e2
  rw [if_pos (.inr z)] at sr; cases sr

theorem truth : Truth E (flat h) s where
  passed n i cs R e c p := by
    obtain ⟨r, er, rfl⟩ := run_of B e
    obtain ⟨_, _, _, -, a, -⟩ := kg_of B V er c (by rw [(out_of B er (by rw [c]; nofun) p).2.2.2]; rfl)
    exact ⟨_, a⟩
  kg n R a e c sa := by
    obtain ⟨r, er, rfl⟩ := run_of B e
    have H := B.legal.hs
    have hR := H.ok _ _ e
    have cs : r.1.cs.isSome := byContradiction fun z => by
      unfold secAt at sa; rw [er, Option.bind_some, if_neg fun y => z y.2] at sa; cases sa
    obtain ⟨a0, w0, d, sd, a1, a2, a3⟩ := kg_of B V er c cs
    obtain rfl := Option.some.inj (a1.symm.trans sa)
    have ft : ∀ w e, (flat h).All r.1.R n w e → w.lin → Fits r.1.R e (form E (newK a0 w0 d) .zero w) := fun w en he hw u => by
      have key : ∀ i ∈ r.1.R.hon r.1.R.S, en i = form E (r.2.O i) Vec.nil.sec w := fun i hi => by
        obtain ⟨_, _, _, cs', -, -, -, -, ps, -⟩ := H.formed _ _ _ _ (he i hi)
        obtain ⟨-, ⟨src, ji⟩, o, -⟩ := out_of B er (by rw [c]; nofun) ps
        obtain ⟨R2, e2, -, sr⟩ := H.src n i src ji
        rw [e] at e2; cases e2
        rw [if_pos (.inl c)] at sr
        rw [B.form n i w _ (he i hi), o, a3, B.key n i src ji, sr]; rfl
      have := form_fit E (fit_sub (H := r.1.R.hon r.1.R.S) a2 fun j m => mem_olds.2 (hR.S_old j (PA.mem_hon.1 m).1)) (fitS_nil _ _) w (What.flat_of_lin hw) u
      exact ⟨this.1.congr fun i hi => by rw [key i hi], this.2.congr fun i hi => by rw [key i hi]⟩
    refine ⟨ft, a0, w0, d, sd, rfl, fun i p k' d' st => ?_⟩
    obtain ⟨R2, cs, e1, -, ls⟩ := sto_facts B.legal st
    rw [e] at e1; cases e1
    unfold LegalStore at ls
    rw [if_pos c] at ls
    obtain ⟨e1, e2, tt, W, al1, op1, al2, op2, kt⟩ := ls
    obtain ⟨l, v⟩ := longQ_true hR (fun u => (ft _ e1 al1 rfl u).2) op1
    obtain ⟨-, v2⟩ := short_true hR (fun u => (ft _ e2 al2 rfl u).1) op2
    have tp : (form E (newK a0 w0 d) .zero (.tee W)).p = tab 2 (fun n => (newK a0 w0 d).p (4480 + n)) ++
      tab 86 fun l => rowV W (newK a0 w0 d).p l + (newK a0 w0 d).p (4494 + l) := rfl
    have bit : ∀ u, u < 2 → testSum d.s u = ([1, 1] : List FP).getD u 0 := fun u hu => by
      have := v2 u hu
      rw [tp, List.getD_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (by rw [tab_len]; exact hu),
        ← List.getD_eq_getElem?_getD, tab_getD, if_pos hu] at this
      rw [this]
      simp only [newK]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    refine ⟨(sums_iff (PC.draw_short sd)).1 ⟨bit 0 (by omega), bit 1 (by omega)⟩, ?_⟩
    have l' : (form E (newK a0 w0 d) .zero (.tz k'.ρ d')).q.length = 1536 := (form_len E _ _ (.tz k'.ρ d') (fun _ _ _ e => by cases e)).2
    rw [kt, ext_getD 0 (l.trans l'.symm) fun u hu => v u (l ▸ hu)]
  disk m n R i p k d rt e st := by
    obtain ⟨a, i0, p0, d0, fam, a1, a2, a3, a4⟩ := disk_fam B V rt R i p k d e st
    have ok := B.legal.hs.ok _ _ e
    refine ⟨a, i0, p0, d0, fun j => fam (down R j), a1, a2, FitS.move a3 fun j hj => ?_, a4⟩
    have m := (PA.mem_hon.1 hj).1
    have z := down_mod (R := R) (j := j) (by
      split <;> rename_i c
      · rw [if_pos c] at m; exact (ok.N_ok c).2.2.1 j m
      · rw [if_neg c] at m; exact ok.S_old j m)
    exact ⟨down R j, mem_olds.2 z.1, z.2.1, rfl⟩
end

theorem partV : StV := fun E nC cap => ⟨VInv E nC cap, vinv_init, vinv_keeps, fun _ I => ⟨I.1, truth I.1 I.2⟩⟩
theorem partVF : StVF := fun E nC cap => ⟨VInv E nC cap, vinv_init, vinv_keeps, fun _ I => ⟨I.1, batFit I.1 I.2⟩⟩

end E2E.AS
