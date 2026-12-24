import Model.PH.ShutI
import Model.PH.ShutS
import Model.PH.FitR
import Model.SB.Main
set_option exponentiation.threshold 400
/-! From the shares of the real processes to those in the vault. -/
namespace E2E.SR.Ft
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK
attribute [local irreducible] unifT zShare partOf
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {α : Type}

theorem vault_le (U : Setup) (cap : Caps) (B : Adv α) (G : World → VSt → Prop) :
    (envLaw.E fun E => ((B E).run (ist U cap E (unifT Om)) (iw0 cap)).E fun r => ind (decide (G r.2.1 r.2.2.1))) ≤
      playV (wide U cap) cap B (fun _ => G) eng := by
  have lo := SysClose.par (PG.sysClose_refl (oracleH RunOut)) (PG.sysClose_ansR (Fr.engL_close.vec cap.run))
  rw [Rat.zero_add, Rat.mul_zero] at lo
  refine E_mono _ fun E => Rat.le_trans (le_of_eq' ?_) (Rat.le_trans (lo _ _ _ (test_ind _)) (le_of_eq' (Rat.add_zero _)))
  have i0 : ∀ (n : Nat) (G : List LSt → Rat), (iid (Dist.pure (none : LSt)) n).E G = G (List.replicate n none) := fun n => by
    induction n with
    | zero => intro G; simp [iid]
    | succ n ih => intro G; simp only [iid, E_bind, E_pure, E_map, ih]; rfl
  have i2 : ∀ G : Fr.LS → Rat, (low engL cap.run).init.E G = G ([], List.replicate cap.run none) := fun G =>
    (E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (i0 _ _)))
  have a := E_run_via (vault E) (Fr.lst cap (unifT Om)) ((B E).via (ctrl (wide U cap) cap E false) {}) .init
    ([], List.replicate cap.run none) fun r : (α × World) × Fr.VS => ind (decide (G r.1.2 r.2.1))
  have b := E_run_via (ctrl (wide U cap) cap E false) (vst E cap (unifT Om)) (B E) {} (iw0 cap).2
    fun r : α × World × Fr.VS => ind (decide (G r.2.1 r.2.2.1))
  unfold Prog.out
  rw [E_map, E_bind]
  exact ((i2 _).trans (a.trans b)).symm
attribute [local irreducible] sstep in
theorem rplay_v (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (small : np ≤ 2 ^ 120) (A : RAdv K α) (ok : α → Sh K → Prop)
    (fin : Env → α → RWorld K → BP K Bool) (G : World → VSt → Prop)
    (ha : ∀ E, All (fun r => ok r.1 r.2.1) (simRun K cd U cap np nk cm false A E))
    (he : ∀ E o s x σ z, RInv ⟨cd, U, cap, E, np, nk, cm, false, small⟩ s x σ z → ok o σ → ¬ G z.w.1 z.w.2.1 → Never (fin E o s)) :
    rplay U cap np false (Borne U) A fin (boxESys K cd nk cm) ≤ playV (wide U cap) cap (simR K cd U cap np nk cm false A) (fun _ => G) eng := by
  refine Rat.le_trans ?_ (vault_le U cap _ G)
  unfold rplay rprog
  refine E_mono _ fun E => ?_
  have i1 : ∀ F : SB K → Rat, (boxESys K cd nk cm).init.E F = F ({}, {}) := fun F => (E_map _ _ _).trans (E_pure _ _)
  have a := En.val_le (c := ⟨cd, U, cap, E, np, nk, cm, false, small⟩) (fin := fin E)
    (G := fun o σ w => ind (decide (ok o σ → G w.1 w.2.1))) (keeps _) (fun q _ _ _ _ R => R.wake q) (fun _ _ _ => ind_nonneg _)
    (fun o s x σ z H => by
      by_cases y : ok o σ → G z.w.1 z.w.2.1
      · rw [decide_eq_true y]; exact E_test_le_one _ fun _ => ⟨ind_nonneg _, ind_le_one _⟩
      · exact Rat.le_trans (SB.never_run (he E o s x σ z H (Classical.byContradiction fun n => y fun k => absurd k n) fun g => y fun _ => g) _ _)
          (ind_nonneg _)) (A E) {} ({}, {}) {} (En.z0 cap) (En.rinv0 _)
  have b := stageS U cap E (simRun K cd U cap np nk cm false A E) (fun o w => ind (decide (ok o.1 o.2.1 → G w.1 w.2.1))) fun _ _ => ind_nonneg _
  have d := (all_fst implS (ha E) ([], [])).E_le (ist U cap E (unifT Om)) (iw0 cap)
    (g := fun r => ind (decide (ok r.1.1.1 r.1.1.2.1 → G r.2.1 r.2.2.1))) (g' := fun r => ind (decide (G r.2.1 r.2.2.1)))
    fun y t o => le_of_eq' (congrArg ind (decide_eq_decide.2 ⟨fun g => g o, fun g _ => g⟩))
  unfold simR
  rw [E_run_map]
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans a (Rat.le_trans b d))
  unfold Prog.out Dist.Pr
  rw [E_map, E_bind]
  exact (i1 _).trans (E_run_bind ..)

theorem one_key (H : RInv c s x σ z) (r : Rooted z.w.1) : OneKey s := fun P mP Q mQ kP kQ e => by
  obtain ⟨d, d1, d2, d3⟩ := loaded H mP kP
  obtain ⟨d', e1, e2, e3⟩ := loaded H mQ kQ
  obtain ⟨u, _, a1, a2, a3, -⟩ := SKC.disk_at H d1
  obtain ⟨v, _, b1, b2, b3, -⟩ := SKC.disk_at H e1
  rw [d3, e3, ← a3, ← b3, r.one_key a1 b1 (by rw [a2, b2, d2, e2, e])]
/-- A living process with a phase has its outputs and its share in the vault. -/
theorem in_vault (H : RInv c s x σ z) {P : RProc K} (m : P ∈ s.procs) {rid : Y} (r : P.rid = some rid) (d : P.dead = false) {cs}
    (n : P.cs = some cs) {φ} (f : φ ∈ P.phases) : z.w.2.1.out (σ.num rid) P.i = P.out ∧ z.w.2.1.key (σ.num rid) P.i = P.share ∧
      ∃ k, PhReal c s x σ P rid k cs φ := by
  have p := H.procs P m
  have kb : P.hd.kind ≠ .keygen := by
    obtain ⟨P₀, _, ρ, co, -, -, -, y⟩ := p.live rid r d (Bool.eq_false_iff.2 fun g => by rw [p.dead_t g] at n; cases n)
    rcases y with rfl | ⟨⟨b, -, -, -, _, -, -, y⟩, -⟩
    · rw [(H.inv.toInv0.says co).fresh.2.2.2.2] at f; cases f
    · rw [y]; show P₀.hd.kind ≠ _; rw [b]; nofun
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (p.static.kh kb).1
  obtain ⟨h, hP⟩ := List.getElem?_of_mem m
  obtain ⟨Q, _, ρ, _, _, He⟩ := here_of H hP d r n hk (.inr (List.ne_nil_of_mem f))
  have o := He.partySlot.out
  rw [He.hrid, He.eqs.1, He.eqs.2.2.2.2.1, He.eqs.2.2.2.2.2] at o
  exact ⟨o.1, o.2, k, He.phases φ f⟩
theorem said_of (H : RInv c s x σ z) {rid j w v} (h : (rid, j, w, v) ∈ σ.said) : z.w.1.Said (σ.num rid) j w v := by
  unfold World.Said
  rw [H.inv.said.same]
  exact List.mem_map.2 ⟨_, h, rfl⟩
theorem encResps_fit (H : RInv c s x σ z) (f : FitShut c.W z.w.1 z.w.2.1) (r : Rooted z.w.1) : REncResp c.U s := by
  refine ⟨one_key H r, fun hd rid p g => ?_⟩
  by_cases ex : ∃ name, RunAt c s σ z rid hd name
  · obtain ⟨_, a1, a2, -⟩ := ex
    have b := (f _ _ p g a2).1
    rw [H.inv.toInv0.par_eq a1] at b
    obtain ⟨fam, u, b1, b2⟩ := b
    refine ⟨fam, u, b1, ?_⟩
    rintro _ _ ⟨P, m, φ, mφ, d, n, rfl, e, rfl, rfl, r3, lt, rfl⟩
    obtain ⟨cs, n⟩ := Option.ne_none_iff_exists'.1 n
    obtain ⟨o1, o2, k, ph⟩ := in_vault H m e d n mφ
    obtain ⟨-, l, sd⟩ := ph.two (by omega)
    have q : φ.picks[g]? = some (φ.picks.getD g 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show g < φ.picks.length by omega)]; rfl
    have w : ∃ a t, (withKits φ.I ((c.U.par P.hd).kits cs φ.I) φ.picks)[g]? = some (a, t, φ.picks.getD g 0) := by
      rw [withKits, List.getElem?_map, List.getElem?_zipIdx, q]; exact ⟨_, _, rfl⟩
    obtain ⟨a, t, w⟩ := w
    exact b2 _ _ ⟨_, _, _, _, a, t, φ.picks.getD g 0, said_of H sd, rfl, w, by rw [o1, o2]⟩
  · exact ⟨fun _ _ => 0, fun _ => 0, fun _ => Fit.const _ _ _ _, fun j l ⟨P, m, _, _, d, n, e, y, _⟩ => absurd (e ▸ run_of H m y d n) ex⟩
theorem parts_fit (H : RInv c s x σ z) {o} (t : Rows2 c.U σ o) (f : FitShut c.W z.w.1 z.w.2.1) (r : Rooted z.w.1) : RPart c.U s o := by
  refine ⟨one_key H r, fun nd hd rid p g => ?_⟩
  have key : ∀ e ∈ o, e.2.2.2.p ≠ [] → ∀ P φ cs, s.procs[e.1.1]? = some P → P.rid = some rid → P.cs = some cs → P.phases[e.1.2.1]? = some φ →
      φ.r = 3 → P.dead = false ∧
        (rid, P.i, .row ((c.U.par P.hd).partySlot P.i) φ.I ((c.U.par P.hd).opens cs φ.I e.1.2.2.1.x.com.ents), e.2.2.2) ∈ σ.said := by
    intro e he ne P φ cs a1 a2 a3 a4 a5
    obtain ⟨P', rid', cs', ψ, ⟨b1, b2, b3, b4, b5⟩, b6⟩ := t nd e he ne
    rw [H.shadow, show (erase s).procs = s.procs.map eraseP from rfl, List.getElem?_map, a1] at b1
    cases Option.some.inj b1
    cases Option.some.inj (a2.symm.trans b3)
    cases Option.some.inj (a3.symm.trans b4)
    cases Option.some.inj (a4.symm.trans b5)
    exact ⟨b2, b6 a5⟩
  by_cases ex : ∃ name, RunAt c s σ z rid hd name
  · obtain ⟨_, a1, a2, -⟩ := ex
    have b := (f _ _ p g a2).2
    rw [H.inv.toInv0.par_eq a1] at b
    obtain ⟨n, fam, u, b1, b2⟩ := b
    refine ⟨n, fam, u, b1, ?_⟩
    rintro _ _ ⟨e, he, ne, P, φ, cs, m, rfl, e1, rfl, e2, e3, rfl, r3, lt, rfl⟩
    obtain ⟨d, sd⟩ := key e he ne P φ cs m e1 e2 e3 r3
    exact b2 _ _ ⟨_, _, _, _, said_of H sd, rfl, lt, by rw [(in_vault H (List.mem_of_getElem? m) e1 d e2 (List.mem_of_getElem? e3)).1]⟩
  · exact ⟨0, fun _ _ => 0, fun _ => 0, fun _ => Fit.const _ _ _ _, fun j l ⟨e, he, ne, P, φ, cs, m, e0, e1, _, e2, e3, _, r3, _⟩ =>
      absurd (e0 ▸ run_of H (List.mem_of_getElem? m) e1 (key e he ne P φ cs m e1 e2 e3 r3).1 (by rw [e2]; nofun)) ex⟩
end E2E.SR.Ft

namespace E2E.RO
open MM Fields Classical Skel E2E E2E.SR E2E.SR.Ft
variable {K : Kem1}

attribute [local irreducible] playV rplay sstep in
theorem encResp_ref (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (sm : np ≤ 2 ^ 120) {α : Type} (A : RAdv K α) :
    rplay U cap np false (Borne U) A (rlock U) (boxESys K cd nk cm) ≤ cap.run * (1 / 2 ^ 384) :=
  Rat.le_trans (rplay_v cd U cap np nk cm sm A (fun _ _ => True) _ (fun s v => ¬ (FitShut (wide U cap) s v ∧ Rooted s)) (fun _ => SK.All.triv _)
    fun _ _ _ _ _ _ H _ y => decide_eq_false fun n => y fun g => n (encResps_fit H g.1 g.2)) (fits_shut (wide U cap) cap _)
attribute [local irreducible] playV rplay sstep in
theorem part_ref (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (sm : np ≤ 2 ^ 120) {β : Type}
    (A : RAdv K (List (Nat × Nat × RReply × Bytes × Nat) × β)) (fin : Env → _ × β → RWorld K → BP K Bool)
    (h : ∀ E o s, RPart U s o.1 → Never (fin E o s)) :
    rplay U cap np false (Borne U) (fun E => (A E).bind fun a => (replay2 a.1).map (·, a.2)) fin (boxESys K cd nk cm) ≤
      cap.run * (1 / 2 ^ 384) :=
  Rat.le_trans (rplay_v cd U cap np nk cm sm _ (fun o σ => Rows2 U σ o.1) _ (fun s v => ¬ (FitShut (wide U cap) s v ∧ Rooted s))
    (fun E => all_rows cd U cap E np nk cm false (A E) _)
    fun E o s _ _ _ H t y => h E o s (Classical.byContradiction fun n => y fun g => n (parts_fit H t g.1 g.2))) (fits_shut (wide U cap) cap _)
end E2E.RO
