import Model.S2.SpDefs
import Model.S2.Join
import Model.TS.EnE
namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.RO E2E.RO.Open E2E.QM E2E.PG
open E2E.TR (Sh)
variable {K : Kem1} {R : Reg' K} {α β : Type}

def CallsE (K : Kem1) : Prop := ∀ (R : Reg' K) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (H : AnaL) (qH q qR qM qA : Nat)
    (g : Call K → Big) (g₂ : IX K → Big),
  (∀ named (A : Adv2 R _), Within2 A qH q qR qM qA → QT.Solvers (forgerQ (wide U cap) cap H false (simE cd U cap c g g₂ named A)
    (forged (Signed (wide U cap)))) (qH + 327156312 * qM + 10)) ∧
  (∀ A : Adv2 R _, Within2 A qH q qR qM qA →
    QT.Solvers (forgerQ (wide U cap) cap H false (simSE cd U cap c g g₂ A) guessed) (qH + 327156312 * qM + 10)) ∧
  ∀ named (A : Adv2 R _), Within2 A qH q qR qM qA → QT.Solvers (forgerQ (wide U cap) cap H false
    (keyToForgeQ (simE cd U cap c g g₂ named A)) (forged (Signed (wide U cap)))) (qH + 327156312 * qM + 10)

theorem bi_via {Q A Q' A' τ : Type} {c : Q → Nat} {c' : Q' → Nat} {P : α → Prop} {impl : τ → Q → Prog Q' A' (A × τ)}
    (hi : ∀ t q, BI c' (fun _ => True) (impl t q) (c q)) {T : Prog Q A α} {n : Nat} (h : BI c P T n) (t : τ) :
    BI c' (fun r => P r.1) (T.via impl t) n := by
  induction T generalizing n t with
  | ret x => exact h
  | ask q k ih =>
    have a := h.1
    exact ((hi t q).bind fun r _ => ih r.1 (h.2 r.1) r.2).mono (by omega)
  | coin d k ih => exact fun b hb => ih b (h b hb) t
theorem bi_map {Q A : Type} {c : Q → Nat} {P : α → Prop} {P' : β → Prop} {T : Prog Q A α} {n : Nat} {f : α → β} (h : BI c P T n)
    (hf : ∀ x, P x → P' (f x)) : BI c P' (T.map f) n := BI.bind (m := 0) h hf
theorem bi_coin {Q A γ : Type} {c : Q → Nat} {P : α → Prop} (d : Dist γ) {k : γ → Prog Q A α} {n : Nat} (h : ∀ x, BI c P (k x) n) :
    BI c P (.coin d k) n := fun x _ => h x
theorem implE_bud [Tb K] (g₂ : IX K → Big) (cd : Codec) (nk cm a b : Nat) (t) (x : TS.SQ K) :
    BI (TR.En.ccL a b) (fun _ => True) (implE g₂ cd nk cm t x) (TS.En.cq a b x) := by
  cases x with
  | gam k => rw [implE]; exact bi_coin _ fun _ => trivial
  | free k => rw [implE]; trivial
  | learn k v => rw [implE]; trivial
  | idl pl x => rw [implE]; exact bi_coin _ fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩
  | box x y => rw [implE]; exact bi_coin _ fun _ => trivial
theorem ok_wake [Tb K] {σ : Sh K} (h : TR.En.Ok σ) (q : RCmd K) : TR.En.Ok { σ with w := σ.w.wake q } := by cases q <;> exact h
theorem sstep_bud [Tb K] (a b : Nat) (cd : Codec) (U : Setup) (cap : Caps) (E : Env) (np nk cm : Nat) (named : Bool) (z) (q : RCmd K)
    (hz : TR.En.Ok z.1) : BI (TS.En.cq a b) (fun r => TR.En.Ok r.2.1) (TS.sstep cd U cap E np nk cm named z q)
      (a * q.isHash + (a * 512 + b * 2 ^ 18) * q.isMsg) := by
  unfold TS.sstep TS.sctrl
  exact bi_map ((TS.En.step_bud a b cd U cap E np nk cm named _ q (ok_wake hz q)).out z.2) fun _ h => h
section
variable (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (g : Call K → Big) (g₂ : IX K → Big) (named : Bool) (E : Env) (a b : Nat)
theorem step_bud (z : St K) (q : RCmd K) (hz : TR.En.Ok z.1.1) : BI (TR.En.ccL a b) (fun r => TR.En.Ok r.2.1.1)
    (stepE cd U cap c g g₂ named E z q) (a * q.isHash + (a * 512 + b * 2 ^ 18) * q.isMsg) := by
  unfold stepE
  exact bi_map (bi_via (@implE_bud K ⟨g⟩ g₂ cd c.nk c.cm a b) (@sstep_bud K ⟨g⟩ a b cd U cap E c.np c.nk c.cm named z.1 q hz) z.2)
    fun _ h => h
theorem run_bud {T : QP2 R (RCmd K) (RAns K) α} {n m : Nat} (h1 : T.Budget RCmd.isHash 1 0 n) (h2 : T.Budget RCmd.isMsg 0 0 m)
    (z : St K) (hz : TR.En.Ok z.1.1) :
    (runE cd U cap c g g₂ named E T z).Budget (TR.En.ccL a b) a (a * n + (a * 512 + b * 2 ^ 18) * m) := by
  induction T generalizing n m z with
  | ret x => trivial
  | coin d k ih => exact fun x hx => ih x (h1 x hx) (h2 x hx) z hz
  | meas I k ih => exact fun o => ih o (h1 o) (h2 o) z hz
  | qry' u k ih => exact fun _ => ih h1.2 h2.2 z hz
  | qry u k ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := h1.1; omega⟩
    exact ⟨by rw [Nat.mul_add]; omega, (ih h1.2 h2.2 z hz).mono (by
      simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.mul_add a n' 1]; omega)⟩
  | ask q k ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + q.isHash := ⟨n - q.isHash, by have := h1.1; omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + q.isMsg := ⟨m - q.isMsg, by have := h2.1; omega⟩
    refine (bi_bind (step_bud cd U cap c g g₂ named E a b z q hz) fun r hr => ih r.1 (h1.2 r.1) (h2.2 r.1) r.2 hr).mono ?_
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.mul_add a n', Nat.mul_add _ m']
    omega
theorem run_within {A : Adv2 R α} {qH q qR qM qA : Nat} (h : Within2 A qH q qR qM qA) (f) :
    QM.Within (fun E => (runE cd U cap c g g₂ named E (A E) z0).map (β := β) f) (qH + 600 * qM) (2 ^ 18 * qM) := fun E =>
  letI : Tb K := ⟨g⟩
  have o : TR.En.Ok (z0 (K := K)).1.1 := ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => nomatch h⟩
  ⟨(show TR.En.ccL 1 0 = Cmd.isHash by funext q; cases q <;> rfl) ▸
      ((run_bud cd U cap c g g₂ named E 1 0 (h E).1 (h E).2.2.2.1 z0 o).map f).mono (by omega),
   (show TR.En.ccL 0 1 = Cmd.isMsg by funext q; cases q <;> rfl) ▸
      ((run_bud cd U cap c g g₂ named E 0 1 (h E).1 (h E).2.2.2.1 z0 o).map f).mono (by omega)⟩
end
theorem callsE (K : Kem1) : CallsE K := fun R cd U cap c H qH q qR qM qA g g₂ =>
  have x := fun E M t => QM.calls R.toReg (wide U cap) cap H false (qH + 600 * qM) (2 ^ 18 * qM) E M t
  ⟨fun named A hA E M t =>
      have b := (x E M t).1 _ (run_within cd U cap c g g₂ named hA _)
      ⟨b.1.mono (by omega), b.2.mono (by omega)⟩,
   fun A hA E M t =>
      have b := (x E M t).2.1 _ (run_within cd U cap c g g₂ false hA _)
      ⟨b.1.mono (by omega), b.2.mono (by omega)⟩,
   fun named A hA E M t =>
      have b := (x E M t).2.2 _ (run_within cd U cap c g g₂ named hA _)
      ⟨b.1.mono (by omega), b.2.mono (by omega)⟩⟩

attribute [local irreducible] ctrl vaultSys readAll liftC in
theorem play_form {S : HReg} {γ : Env → Type} (U : Setup) (cap : Caps) (T : (E : Env) → QP S Cmd Ans (γ E)) (f : (E : Env) → γ E → β)
    (fin : Env → β → World → Prog VQ VA Bool) :
    play U cap false (QAdv.den fun E => (T E).map (f E)) fin eng = envLaw.E fun E => (vaultSys E eng cap.run).init.E fun s =>
      ((liftC (readAll S.y0 S.pts)).run (wrap (ctrl U cap E false) (vaultSys E eng cap.run).step) ({}, s)).E fun u =>
        (((T E).born u.1 S.v0).run (wrap (ctrl U cap E false) (vaultSys E eng cap.run).step) u.2).E fun r =>
          ((fin E (f E r.1) r.2.1).run (vaultSys E eng cap.run).step r.2.2).E fun y => ind y.1 := by
  unfold play
  refine E_congr _ fun E => ?_
  simp only [Dist.Pr, Prog.out, E_map, E_bind, id]
  refine E_congr _ fun s => ?_
  rw [E_run_bind]
  refine (E_run_via (ctrl U cap E false) _ _ {} s fun r => ((fin E r.1 r.2.1).run (vaultSys E eng cap.run).step r.2.2).E fun y => ind y.1).trans ?_
  unfold QAdv.den QP.den
  rw [E_run_bind]
  refine E_congr _ fun u => ?_
  have e : ((T E).map (f E)).born u.1 S.v0 = ((T E).born u.1 S.v0).map (f E) := QP.born_bind_ofProg u.1 (T E) (fun x => .ret (f E x)) _
  rw [e, E_run_map]
attribute [local irreducible] ctrl vaultSys readAll liftC simRun runE envLaw tabs play in
theorem play_sem (hs : StmtSem K) (cd : Codec) (U U' : Setup) (cap : Caps) (c : Caps2) (g : Call K → Big) (named : Bool) (A : Adv2 R α)
    (φ : α → Sh K → β) (fin : Env → β → World → Prog VQ VA Bool) : Ev fun zs₂ =>
    play U' cap false (QAdv.den fun E => (simRun cd U cap c g named A E).map fun r => φ r.1.1 r.1.2.1) fin eng =
      spare₂ zs₂ fun g₂ => play U' cap false (QAdv.den fun E => (runE cd U cap c g g₂ named E (A E) z0).map fun r => φ r.1 r.2.1.1) fin eng := by
  have x := Ev.supp (fun E => Ev.supp (fun s => Ev.supp (fun u : (Bytes → Y) × (World × (vaultSys E eng cap.run).σ) =>
    hs R cd U cap c g named α A E u.1 _ (wrap (ctrl U' cap E false) (vaultSys E eng cap.run).step) u.2
      fun a σ w => ((fin E (φ a σ) w.1).run (vaultSys E eng cap.run).step w.2).E fun y => ind y.1)
    ((liftC (readAll R.toReg.y0 R.toReg.pts)).run (wrap (ctrl U' cap E false) (vaultSys E eng cap.run).step) ({}, s)))
    (vaultSys E eng cap.run).init) envLaw
  refine x.mono fun zs _ h => ?_
  rw [play_form U' cap (fun E => simRun cd U cap c g named A E) (fun _ r => φ r.1.1 r.1.2.1)]
  refine Eq.trans ?_ (E_congr _ fun g₂ => (play_form U' cap (fun E => runE cd U cap c g g₂ named E (A E) z0) (fun _ r => φ r.1 r.2.1.1) fin).symm)
  rw [E_comm]
  refine E_congr_supp fun E hE => ?_
  rw [E_comm]
  refine E_congr_supp fun s h1 => ?_
  rw [E_comm]
  exact E_congr_supp fun u h2 => h E hE s h1 u h2

theorem spare₂_bound (zs : List (IX K)) (cap : Caps) (κ a : Rat) (qH qM : Nat) {V F : (IX K → Big) → Rat}
    (h : ∀ g, V g ≤ QT.keyPart cap κ a (F g) qH qM) : spare₂ zs V ≤ QT.keyPart cap κ a (spare₂ zs F) qH qM := by
  have m : (tabs (univ Big) (Classical.ofNonempty : Big) zs).mass = 1 := tabs_mass ⟨nodup_univ, mem_univ⟩ _ _
  refine Rat.le_trans (E_mono _ h) (le_of_eq' ?_)
  unfold QT.keyPart spare₂
  simp only [E_add, E_mul_left, E_const, m, Rat.one_mul]
theorem spare_supp (R : Reg' K) (zs : List (Call K)) (cap : Caps) (κ a : Rat) (qH qM : Nat) {V F : (Call K → Big) → Rat}
    (h : ∀ g, (tabs (univ Big) R.y0' zs).Supp g → V g ≤ QT.keyPart cap κ a (F g) qH qM) :
    spare R zs V ≤ QT.keyPart cap κ a (spare R zs F) qH qM :=
  Rat.le_trans (E_mono_supp h) (spare_bound R zs cap κ a qH qM fun _ => Rat.le_refl)
end E2E.S2.Sp
