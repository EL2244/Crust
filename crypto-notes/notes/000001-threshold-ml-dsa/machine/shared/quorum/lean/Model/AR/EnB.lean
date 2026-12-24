import Model.AR.EnA
import Model.AR.EnM
import Model.AR.IdC
namespace E2E.AR.En
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.PL
attribute [local irreducible] unifT
variable {K : Kem1} {α : Type}

theorem no_open {c : Cx} {s : RWorld K} {x : SB K} {P m ρ} : ¬ Open c s x {} P m ρ := fun h => nomatch h.2
theorem sound0 : Sound (K := K) ({}, {}) := by
  constructor <;> constructor <;> first
    | rfl | (intros; rename_i h; cases h; done) | (intros; simp_all [look]; done) | (intro _ h; cases h; done) | (intro _ _ h; cases h; done)
theorem no_two {Q : RProc K} {rid : Y} : ¬ Two ({} : Sh K) Q rid := fun h => nomatch h.1
theorem rinv0 (c : Cx) : RInv (K := K) c {} ({}, {}) {} (z0 c.cap) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ h => (nomatch h), fun _ h => nomatch h⟩, rfl, fun _ h => (nomatch h), Nat.zero_le _⟩ <;> constructor
  case same => exact ⟨rfl, rfl, rfl, rfl, fun n k _ => by cases n <;> rfl, fun _ _ h => nomatch h⟩
  case sound => exact sound0
  case line => exact fun _ _ _ => ⟨fun h => (nomatch h), fun ⟨_, _, _, h, _⟩ => absurd h no_open⟩
  case waits => exact fun _ _ _ _ _ h => nomatch h.entry
  case unused => exact fun _ _ h => by simp [z0, iw0, h]
  case bats => exact ⟨List.nodup_nil, List.nodup_nil, Nat.zero_le _, fun _ h => (nomatch h), fun _ => 0, rfl, rfl,
    fun _ _ h => (nomatch h), fun _ h => nomatch h⟩
  case alts => exact ⟨Nat.le_refl _, fun _ h => (nomatch h), fun _ _ h => absurd h no_two⟩
  case ps => exact ⟨fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ _ _ _ h => nomatch h⟩
  case said => exact ⟨rfl, fun _ h => (nomatch h), fun _ _ _ _ _ h => nomatch h⟩
  case taught => exact ⟨fun _ h => (nomatch h), fun _ _ _ _ _ h => nomatch h⟩
  all_goals first
    | (simp [z0, iw0, look, VSt.init, LinkSrc]; done)
    | (intros; exact absurd ‹Open _ _ _ _ _ _ _› no_open)
    | (intros; exact absurd (And.left ‹Top _ _ _ _ _ _ _›) no_open)
    | (intros; exact absurd ‹Two _ _ _› no_two)
    | (intro _ h; cases h; done)
    | (intro _ _ h; cases h; done)
    | (intro _ _ _ h; cases h; done)

theorem liftB_run (cd : Codec) (nk cm : Nat) (P : Prog Bytes Y α) (x : SB K) (G : α → Rat) :
    ((liftB P).run (kse K cd nk cm) x).E (fun r => G r.1) = (P.run (lazy (univ Y)) x.1.τ).E fun r => G r.1 := by
  induction P generalizing x with
  | ret a => simp [liftB, run]
  | coin d k ih => simp only [liftB, run, E_bind]; exact E_congr _ fun b => ih b x
  | ask b k ih =>
    have st : ∀ F : BA K × SB K → Rat, (kse K cd nk cm x (.hash b)).E F =
        (lazy (univ Y) x.1.τ b).E fun r => F (.y r.1, ({ x.1 with τ := r.2 }, x.2)) := fun F => by
      have e : AK.boxL x.2.L (.q (.hash b)) = AK.low (.q (.hash b)) fun a => .ret (.a a, x.2.L) := rfl
      have e' : (AK.boxX (RO.early (boxI cd true)) nk cm).step (x.1, x.2.toKSt, x.2.log) (.q (.hash b)) =
        ((Prog.coin (lazy (univ Y) x.1.τ b) fun r => .ret (BA.y r.1, { x.1 with τ := r.2 })).run (kemSys K.toKem nk cm false).step x.2.toKSt).map
          fun r => (.a r.1.1, r.1.2, r.2, x.2.log) := rfl
      simp only [kse, ks, ksA, e, AK.low, kx, e', run, E_bind, E_map]
      refine (E_map _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans (E_congr _ fun r => (E_pure _ _).trans ?_)))
      simp only [run, E_pure]; rfl
    simp only [liftB, getY, Prog.bind, run, E_bind, st]
    exact E_congr _ fun r => ih r.1 _
variable {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K}
theorem born_of (H : RInv c s x σ z) {k : Key} (h : RBorn s k) : ∃ n, n < z.w.1.runs.length ∧ Born z.w.1 n k := by
  obtain ⟨hd, p, h1, h2⟩ := h
  obtain ⟨n, r, p', g1, g2, g3⟩ := H.inv.wrote hd p k h1
  exact ⟨n, (List.getElem?_eq_some_iff.1 g1).1, ⟨p', g3⟩, r, g1, g2.trans h2⟩
theorem E_false {Q A τ : Type} (st : Step τ Q A) (t : τ) : ((Prog.ret false : Prog Q A Bool).run st t).E (fun z => ind z.1) = 0 := by
  simp [run]
theorem end_forged (N : End) (H : RInv c s x σ z) (o : Key × Bytes × Bytes) :
    ((rforgedN N c.E o c.U s).run (kse K c.cd c.nk c.cm) x).E (fun u => ind u.1)
      ≤ ((forgedN N o z.w.1).run (vstN N c.E c.cap) z.w.2).Pr (·.1) := by
  unfold rforgedN Dist.Pr
  split
  case isFalse => rw [E_false]; exact E_nonneg _ fun _ => ind_nonneg _
  rename_i h
  obtain ⟨n, hn, hb⟩ := born_of H h.1
  unfold forgedN forged
  split
  · rename_i m _
    rw [if_neg fun g => h.2 (count_of H g), liftB_run c.cd c.nk c.cm _ x ind, H.inv.same.tau]
    generalize z.w = w
    obtain ⟨W, v, τ, L⟩ := w
    have e : ∀ G, (vstN N c.E c.cap (v, τ, L) (.forge m o.1 o.2.1 o.2.2)).E G =
        ((N.ver c.E o.1 o.2.1 o.2.2).run (lazy (univ Y)) τ).E fun r => G (.bit r.1, (v, (r.2, L))) := fun G =>
      (E_map _ _ _).trans ((E_run_map ..).trans (liftL_run ..))
    refine Rat.le_trans ?_ (le_of_eq' ((E_bind _ _ _).trans (e _)).symm)
    exact E_mono _ fun r => le_of_eq' (E_pure (r.1, v, r.2, L) fun z => ind z.1).symm
  · rename_i e
    exact absurd (decide_eq_true hb) (List.find?_eq_none.1 e n (List.mem_range.2 hn))

end E2E.AR.En
