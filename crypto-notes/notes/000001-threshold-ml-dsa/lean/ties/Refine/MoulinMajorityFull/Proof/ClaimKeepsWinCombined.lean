import Refine.MoulinMajorityFull.Proof.ClaimCombinedTop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWinForged
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWinGate
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWinGranted
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWinHeld
open Common Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ B W : Type}

theorem leaves_fixed {Z : Type} {V : Z → Type} {P : γ → Prop} (g : (z : Z) → V z) (p : Prog Z V γ) (h : Leaves P p) :
    ∀ x ∈ (fixed g p).support, P x := by
  induction p with
  | ret a => intro x hx; rw [(PMF.mem_support_pure_iff _ _).1 hx]; exact h
  | draw d k ih =>
    intro x hx
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
    exact ih b (h b) x hb
  | ask z k ih => exact ih (g z) (h (g z))
theorem bind_eq_one (p : PMF γ) (f : γ → PMF Bool) (h : ∀ a ∈ p.support, f a true = 1) : (p.bind f) true = 1 := by
  rw [PMF.bind_apply]
  calc ∑' a, p a * f a true = ∑' a, p a := tsum_congr fun a => by
        by_cases ha : a ∈ p.support
        · rw [h a ha, mul_one]
        · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul]
    _ = 1 := PMF.tsum_coe p
theorem HSame.spent {a b : Hosts G} (h : HSame a b) : a.spent = b.spent := by
  unfold HSame at h; have e := congrArg Hosts.spent h; exact e
theorem HSame.committees {a b : Hosts G} (h : HSame a b) : a.committees = b.committees := by
  unfold HSame at h; have e := congrArg Hosts.committees h; exact e
theorem HSame.opened {a b : Hosts G} (h : HSame a b) : a.opened = b.opened := by
  unfold HSame at h; have e := congrArg Hosts.opened h; exact e
theorem HSame.vouched {a b : Hosts G} (h : HSame a b) : a.vouched = b.vouched := by
  unfold HSame at h; have e := congrArg Hosts.vouched h; exact e
theorem HSame.disk {a b : Hosts G} (h : HSame a b) : a.disk = b.disk := by
  unfold HSame at h; have e := congrArg Hosts.disk h; exact e

theorem fixed_lost (g : (z : Ora) → z.Ans) (aim : OnBytes.Aim) (u : Bool × Win) (d : Hosts G) (s : State G) :
    fixed g (lost 0 (((aim, none, false) : End G), u, d) s) =
      (fixed g (outputWins u d s aim)).bind fun w => (fixed g (inconsistent () s)).bind fun b =>
        PMF.pure (w || b || decide (SharesMisfiled d s ∨ RunUnapproved d s) || false) := by
  show fixed g ((Prog.ret false).bind fun named => (outputWins u d s aim).bind fun w => (inconsistent () s).bind fun b =>
    Prog.ret (w || b || decide (SharesMisfiled d s ∨ RunUnapproved d s) || named)) = _
  rw [fixed_bind', show fixed g (Prog.ret false : Box.X Bool) = PMF.pure false from rfl, PMF.pure_bind]
  simp only [fixed_bind']
  rfl
theorem lost_of_ungranted (g : (z : Ora) → z.Ans) (aim : OnBytes.Aim) (u : Bool × Win) (d : Hosts G) (s : State G)
    (h : RunUnapproved d s) : fixed g (lost 0 (((aim, none, false) : End G), u, d) s) true = 1 := by
  rw [fixed_lost]
  refine bind_eq_one _ _ fun w _ => bind_eq_one _ _ fun b _ => ?_
  simp [h]
theorem lost_of_wins (g : (z : Ora) → z.Ans) (aim : OnBytes.Aim) (u : Bool × Win) (d : Hosts G) (s : State G)
    (h : fixed g (outputWins u d s aim) true = 1) :
    fixed g (lost 0 (((aim, none, false) : End G), u, d) s) true = 1 := by
  rw [fixed_lost]
  have hs : (fixed g (outputWins u d s aim)).support = {true} := (PMF.apply_eq_one_iff _ _).1 h
  refine bind_eq_one _ _ fun w hw => bind_eq_one _ _ fun b _ => ?_
  rw [hs, Set.mem_singleton_iff] at hw
  simp [hw]
theorem lost_of_broken (g : (z : Ora) → z.Ans) (aim : OnBytes.Aim) (u : Bool × Win) (d : Hosts G) (s : State G)
    (h : fixed g (inconsistent () s) true = 1) :
    fixed g (lost 0 (((aim, none, false) : End G), u, d) s) true = 1 := by
  rw [fixed_lost]
  have hs : (fixed g (inconsistent () s)).support = {true} := (PMF.apply_eq_one_iff _ _).1 h
  refine bind_eq_one _ _ fun w _ => bind_eq_one _ _ fun b hb => ?_
  rw [hs, Set.mem_singleton_iff] at hb
  simp [hb]

theorem leaves_map {Q δ : Type} {R : Q → Type} {P : δ → Prop} (f : γ → δ) (p : Prog Q R γ) (h : Leaves (P ∘ f) p) :
    Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem finEnd_pure (o : Named G) (s : St G) : ∃ aim, finEnd o s = pure ((aim, none, false) : End G) := by
  rcases o with (o | o | o)
  · rcases o with ⟨⟩ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem ungranted_same {d d' : Hosts G} {s : State G} (h : HSame d d') (hu : RunUnapproved d' s) : RunUnapproved d s := by
  unfold RunUnapproved at *
  rw [h.spent, h.committees]; exact hu

theorem unapproved_held {d d' : Hosts G} (h : HSame d d') (x : ℕ × Bytes × Sig) (u u' : Bool × Win) (s : State G) :
    unapproved (x, u, d) s = unapproved (x, u', d') s := by
  simp only [unapproved, h.opened]
theorem wins_forged (g : (z : Ora) → z.Ans) (u : Bool × Win) (d : Hosts G) (s : State G) (no : ℕ) (m : Bytes)
    (σ : Sig) (h : fixed g (unapproved ((no, m, σ), u, d) s) true = 1) :
    fixed g (outputWins u d s (.inl (.forged no m σ))) true = 1 := by
  have hq := pmf_eq_pure_of_one _ _ h
  show fixed g (Prog.bind ((· || ·) <$> adversaryWins false (.forged no m σ) s) fun f => f <$> unapproved ((no, m, σ), u, d) s) true = 1
  rw [fixed_bind']
  refine bind_eq_one _ _ fun f hf => ?_
  rw [fixed_fmap, hq, PMF.pure_map]
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (by rw [← fixed_fmap]; exact hf)
  simp
theorem verdict_found (X : Tables) (s : State G) (no : ℕ) (k : Pair) (y : Party G × KeyInfo × Vals) (hy : s.stored[no]? = some y)
    (hf : Finds (X.ora (.a y.2.1.rho)) y.2.1.t k) : fixed (fun z => X.ora z) (adversaryWins false (.key no k) s) true = 1 := by
  simp only [adversaryWins, hy, Option.elim]
  show (PMF.pure (decide (Finds (X.ora (.a y.2.1.rho)) y.2.1.t k))) true = 1
  simp [PMF.pure_apply, hf]
theorem verdict_modP (X : Tables) (s : State G) (no : ℕ) (x : Both Moulin.Fp) (y : Party G × KeyInfo × Vals) (hy : s.stored[no]? = some y)
    (hx : x = MoulinMajority.both fun i => (y.2.2 i).1) : fixed (fun z => X.ora z) (adversaryWins false (.shareModP no x) s) true = 1 := by
  show (PMF.pure (decide (∃ y ∈ s.stored[no]?, x = MoulinMajority.both fun i => (y.2.2 i).1))) true = 1
  simp only [hy, Option.mem_def, Option.some.injEq, exists_eq_left', hx, decide_true, PMF.pure_apply_self]
theorem verdict_modQ (X : Tables) (s : State G) (no : ℕ) (x : Vec 5 Fq) (y : Party G × KeyInfo × Vals) (hy : s.stored[no]? = some y)
    (hx : ∀ i, x i = (y.2.2 i).2) : fixed (fun z => X.ora z) (adversaryWins false (.shareModQ no x) s) true = 1 := by
  show (PMF.pure (decide (∃ y ∈ s.stored[no]?, ∀ i, x i = (y.2.2 i).2))) true = 1
  simp only [hy, Option.mem_def, Option.some.injEq, exists_eq_left']
  rw [decide_eq_true hx, PMF.pure_apply_self]

theorem won_one_of (k : Kit G) (N : ℕ) (X : Tables) (t : Beside k N (finEnd (G := G)) outEnd (lost 0)) (o : Named G)
    (aim : OnBytes.Aim) (hfin : finEnd o t.1 = pure ((aim, none, false) : End G))
    (hev : ∀ u d, HSame d t.2.1 → fixed (fun z => X.ora z) (lost 0 (((aim, none, false) : End G), u, d) t.state) true = 1) :
    (fedQ k N finEnd outEnd (lost 0)).won X o t := by
  rw [won_test k N finEnd outEnd (lost 0) X o t _ hfin (small_tested _ t.2.1).2.1]
  refine bind_eq_one _ _ fun told htold => ?_
  have hlv : told.1 = (aim, none, false) ∧ HSame told.2.2 t.2.1 := by
    refine leaves_fixed (P := fun told : LayerOutput G (End G) => told.1 = (aim, none, false) ∧ HSame told.2.2 t.2.1)
      (realAns X) _ ?_ told htold
    refine leaves_map _ _ ?_
    exact leaves_mono (so_tested aim t.2.1) fun r hr => ⟨rfl, hr⟩
  obtain ⟨⟨aim', acc, odd⟩, u, d⟩ := told
  obtain ⟨e1, hd⟩ := hlv
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl, rfl⟩ := e1
  exact hev u d hd

theorem won_one_val (k : Kit G) (N : ℕ) (X : Tables) (t : Beside k N (finEnd (G := G)) outEnd (lost 0)) (o : Named G)
    (aim : OnBytes.Aim) (hfin : finEnd o t.1 = pure ((aim, none, false) : End G)) (u : Bool × Win) (d : Hosts G)
    (hval : fixed (realAns X) ((fun r => ((((aim, none, false) : End G), r.1.getD (false, Win.shareModQ 0 0), r.2) :
      LayerOutput G (End G))) <$> outEnd ((aim, none, false) : End G) t.2.1) = PMF.pure (((aim, none, false) : End G), u, d))
    (hev : fixed (fun z => X.ora z) (lost 0 (((aim, none, false) : End G), u, d) t.state) true = 1) :
    (fedQ k N finEnd outEnd (lost 0)).won X o t := by
  rw [won_test k N finEnd outEnd (lost 0) X o t _ hfin (small_tested _ t.2.1).2.1, hval, PMF.pure_bind]
  exact hev
theorem cert_val (X : Tables) (no : ℕ) (f : File) (held : Hosts G) :
    ∃ u d, fixed (realAns X) ((fun r => ((((.inr (.inl (no, f)), none, false) : End G), r.1.getD (false, Win.shareModQ 0 0), r.2) :
      LayerOutput G (End G))) <$> outEnd ((.inr (.inl (no, f)), none, false) : End G) held) =
        PMF.pure ((((.inr (.inl (no, f)), none, false) : End G)), u, d) ∧
      u.1 = decide (f.1.Reads ∧ Tables.ev (fun z => X.ora z) (verify (fun y => (call (Ora.h y) : Box.X Common.Out))
        ⟨f.1.rho, X.ora (.a f.1.rho), high f.1.t⟩ (X.holding f.1.write) f.2)) ∧ HSame d held :=
  ⟨_, _, rfl, rfl, rfl⟩
abbrev certOk (X : Tables) (r : Report) (σ : Sig) : Prop :=
  r.Reads ∧ Tables.ev (fun z => X.ora z) (verify (fun y => (call (Ora.h y) : Box.X Common.Out))
    ⟨r.rho, X.ora (.a r.rho), high r.t⟩ (X.holding r.write) σ)
theorem trusted_val (X : Tables) (no : ℕ) (old new : Report) (σ : Sig) (held : Hosts G) :
    ∃ u d, fixed (realAns X) ((fun r => ((((.inr (.inr (no, old, (new, σ))), none, false) : End G), r.1.getD (false, Win.shareModQ 0 0), r.2) :
      LayerOutput G (End G))) <$> outEnd ((.inr (.inr (no, old, (new, σ))), none, false) : End G) held) =
        PMF.pure ((((.inr (.inr (no, old, (new, σ))), none, false) : End G)), u, d) ∧
      u.1 = decide (decide (certOk X new σ) = true ∧ new.origin = old.name ∧ X.keyHash new.rho new.t = X.keyHash old.rho old.t) ∧
      HSame d held :=
  ⟨_, _, rfl, rfl, rfl⟩
theorem fixed_mapM_reports (X : Tables) (l : List (Party G × KeyInfo)) :
    fixed (fun z => X.ora z) (l.mapM fun x => (x.2, ·) <$> (call (Ora.a x.2.rho) : Box.X _)) =
      PMF.pure (l.map fun x => (x.2, X.ora (.a x.2.rho))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mapM_cons, List.map_cons]
    show fixed _ (Prog.bind ((x.2, ·) <$> call (Ora.a x.2.rho)) fun a =>
      Prog.bind (l.mapM fun x => (x.2, ·) <$> (call (Ora.a x.2.rho) : Box.X _)) fun ys => Prog.ret (a :: ys)) = _
    rw [fixed_bind']
    show (PMF.pure ((x.2, X.ora (.a x.2.rho)))).bind _ = _
    rw [PMF.pure_bind, fixed_bind', ih, PMF.pure_bind]
    rfl
theorem fixed_broken (X : Tables) (s : State G) :
    fixed (fun z => X.ora z) (inconsistent () s) = PMF.pure (decide (∃ of, ¬ ∃ k, ∀ x ∈ s.reports.map (fun x => (x.2, X.ora (.a x.2.rho))),
      x.1.keyNo = of → s.Consistent x.2 x.1 k)) := by
  show fixed _ (Prog.bind (s.reports.mapM fun x => (x.2, ·) <$> (call (Ora.a x.2.rho) : Box.X _)) fun l =>
    Prog.ret (decide (∃ of, ¬ ∃ k, ∀ x ∈ l, x.1.keyNo = of → s.Consistent x.2 x.1 k))) = _
  rw [fixed_bind', fixed_mapM_reports, PMF.pure_bind]
  rfl
theorem win_broken (k : Kit G) {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
    {last : LayerOutput G β → State G → Box.X Bool} (X : Tables) (pq : QParts B W) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) X) (t : Beside k N fin out last) (ht : Tied k N fin out last X pq n hist w t)
    (hrk : ReportsKeyed k X t.state w) (hb : Broken k X () w) : fixed (fun z => X.ora z) (inconsistent () t.state) true = 1 := by
  rw [fixed_broken, decide_eq_true, PMF.pure_apply_self]
  obtain ⟨κ, hκ, hlink⟩ := hrk
  obtain ⟨rep, hrep, hno⟩ := hb
  obtain ⟨x, hx, -, -⟩ := hκ rep hrep
  refine ⟨x.2.keyNo, fun ⟨kk, hkk⟩ => hno ⟨kk, fun rep' hch => ?_⟩⟩
  have key : ∀ rep', Relation.ReflTransGen (fun a b => w.Reported a ∧ w.Reported b ∧ Linked a b) rep rep' →
      w.Reported rep' ∧ ∃ x', κ rep' = some x' ∧ x'.2.keyNo = x.2.keyNo := by
    intro rep' h
    induction h with
    | refl => exact ⟨hrep, x, hx, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨hb', xb, hxb, hof⟩ := ih
      obtain ⟨-, hc, hl⟩ := hbc
      obtain ⟨xc, hxc, -, -⟩ := hκ _ hc
      exact ⟨hc, xc, hxc, (hlink _ _ xb xc hb' hc hl hxb hxc).symm.trans hof⟩
  obtain ⟨hr', x', hx', hof⟩ := key rep' hch
  obtain ⟨x'', hx'', hmem, hk'⟩ := hκ rep' hr'
  rw [hx'] at hx''; obtain rfl := Option.some_inj.1 hx''
  have hw := hkk (x'.2, X.ora (.a x'.2.rho)) (List.mem_map_of_mem hmem) hof
  obtain ⟨hrho, hT, ⟨xr, hxr, hxr1, hxr2⟩, hrecs⟩ := hk'
  obtain ⟨hin, hpass, himg, c, hc0, hall⟩ := hw
  refine ⟨xr, hxr, hxr2, ?_⟩
  dsimp only
  rw [hxr1]
  refine ⟨hin, hpass, by rw [← hrho, ← hT]; exact himg, c, hc0, fun j hj => ?_⟩
  exact hrecs _ (hall j hj) rfl (Finset.mem_sdiff.1 hj).2
theorem verifies_ev {X : Tables} {pk : PK} {m : Bytes} {σ : Sig} (h : Verifies X pk m σ) :
    Tables.ev (fun z => X.ora z) (verify (fun y => (call (Ora.h y) : Box.X Common.Out)) pk m σ) := by
  have e : fixed (fun z => X.ora z) (verify (fun y => (call (Ora.h y) : Box.X Common.Out)) pk m σ) =
      PMF.pure (Tables.ev (fun z => X.ora z) (verify (fun y => (call (Ora.h y) : Box.X Common.Out)) pk m σ)) := rfl
  unfold Verifies at h
  rw [e, PMF.pure_apply] at h
  split_ifs at h with hc
  · rw [← hc]; trivial
  · exact absurd h zero_ne_one
theorem findIdx_of {δ : Type} (l : List δ) (p : δ → Bool) (i : ℕ) (e : δ) (hi : l[i]? = some e) (he : p e = true) :
    ∃ j e', l.findIdx? p = some j ∧ l[j]? = some e' ∧ p e' = true := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    by_cases ha : p a = true
    · exact ⟨0, a, by simp [List.findIdx?_cons, ha], rfl, ha⟩
    · cases i with
      | zero => simp at hi; subst hi; exact absurd he ha
      | succ i =>
        obtain ⟨j, e', h1, h2, h3⟩ := ih i hi
        refine ⟨j + 1, e', ?_, by simpa using h2, h3⟩
        simp [List.findIdx?_cons, ha, h1]

theorem win_one (k : Kit G) (N : ℕ) (X : Tables) (pq : QParts B W) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) X) (t : Beside k N (finEnd (G := G)) outEnd (lost 0))
    (ht : Tied k N finEnd outEnd (lost 0) X pq n hist w t) (hrt : ReportsKeyed k X t.state w)
    (hko : ∀ y ∈ t.state.stored, ∀ y' ∈ t.state.stored, y.2.1.keyNo = y'.2.1.keyNo → y.2.1.rho = y'.2.1.rho ∧ y.2.1.t = y'.2.1.t) (o : Named G) (hl : Lost k X o w) :
    (fedQ k N finEnd outEnd (lost 0)).won X o t := by
  obtain ⟨aim, hfin⟩ := finEnd_pure o t.1
  rcases hl with hw | hb | hg | hu
  · rcases o with (o | c | tr)
    · rcases o with ⟨h, a, m, σ⟩ | ⟨h, a, s⟩ | ⟨h, a, x⟩ | ⟨h, a, x⟩
      · refine won_one_of k N X t _ (.inl (.forged (t.1.placeOf h a) m σ)) rfl fun u d hd => lost_of_wins _ _ _ _ _ ?_
        refine wins_forged _ _ _ _ _ _ _ ?_
        rw [unapproved_held (hd.trans (HSame.refl _)) _ u u]
        exact win_unapproved k N finEnd outEnd (lost 0) X pq n hist w t ht hko h a m σ hw u
      · refine won_one_of k N X t _ (.inl (.key (t.1.placeOf h a) s)) rfl fun u d hd => lost_of_wins _ _ _ _ _ ?_
        obtain ⟨r, hr, hf⟩ := hw
        obtain ⟨y, hy, -, hrho, hT⟩ := ht.ledger.shares h a r hr
        exact verdict_found X t.state _ s y hy (by rw [hrho, hT]; exact hf)
      · refine won_one_of k N X t _ (.inl (.shareModP (t.1.placeOf h a) x)) rfl fun u d hd => lost_of_wins _ _ _ _ _ ?_
        obtain ⟨r, hr, hx⟩ := hw
        obtain ⟨y, hy, hs, -, -⟩ := ht.ledger.shares h a r hr
        exact verdict_modP X t.state _ x y hy (by rw [hx, hs])
      · refine won_one_of k N X t _ (.inl (.shareModQ (t.1.placeOf h a) x)) rfl fun u d hd => lost_of_wins _ _ _ _ _ ?_
        obtain ⟨r, hr, hx⟩ := hw
        obtain ⟨y, hy, hs, -, -⟩ := ht.ledger.shares h a r hr
        exact verdict_modQ X t.state _ x y hy fun i => by rw [hx i, hs]
    · obtain ⟨rep, hrep, hcert, ⟨h, a, r, hr, hrho, hT⟩, hvouch⟩ := hw
      have hfin' : finEnd (.inr (.inl c)) t.1 =
          pure ((.inr (.inl (t.1.placeKey rep.rho rep.t, (rep, c.2))), none, false) : End G) := by
        simp only [finEnd, finCombined, finCertified, hrep]; rfl
      obtain ⟨u, d, hval, hu1, hd⟩ := cert_val X (t.1.placeKey rep.rho rep.t) (rep, c.2) t.2.1
      refine won_one_val k N X t _ _ hfin' u d hval (lost_of_wins _ _ _ _ _ ?_)
      obtain ⟨y0, hy0, -, hyrho, hyT⟩ := ht.ledger.shares h a r hr
      obtain ⟨e0, he0⟩ : ∃ e0, t.st.stored[t.st.placeOf h a]? = some e0 := by
        have hl : t.st.placeOf h a < t.st.stored.length := by
          rw [ht.ledger.recs.1]; exact (List.getElem?_eq_some_iff.1 hy0).1
        exact ⟨_, List.getElem?_eq_getElem hl⟩
      obtain ⟨y1, hy1, -, hrho1, hT1⟩ := ht.ledger.recs.2 _ e0 he0
      have y1eq : y1 = y0 := Option.some.inj (hy1.symm.trans hy0)
      subst y1eq
      obtain ⟨i, e, hi, he, hpe⟩ := findIdx_of t.st.stored (fun e => decide (e.rho = rep.rho ∧ high e.t = high rep.t)) _ e0 he0
        (by simp only [decide_eq_true_eq]; rw [← hrho1, ← hT1, hyrho, hyT, hrho]; exact ⟨rfl, hT⟩)
      have hpk : t.st.placeKey rep.rho rep.t = i := by simp [St.placeKey, Beside.st] at hi ⊢; simp [hi]
      obtain ⟨y, hy, -, hrhoy, hTy⟩ := ht.ledger.recs.2 i e he
      simp only [decide_eq_true_eq] at hpe
      show (PMF.pure (decide (u.1 ∧ ∃ y ∈ t.state.stored[t.st.placeKey rep.rho rep.t]?, y.2.1.rho = rep.rho ∧ high y.2.1.t = high rep.t ∧
        ∀ e ∈ d.vouched, ¬ (e.2 = rep ∧ OnDisk d t.state e.1 y.2.1.keyNo rep)))) true = 1
      rw [decide_eq_true, PMF.pure_apply_self]
      refine ⟨?_, y, by rw [hpk]; exact hy, by rw [hrhoy]; exact hpe.1, by rw [hTy]; exact hpe.2, ?_⟩
      · rw [hu1]; simp only [decide_eq_true_eq]; exact ⟨hcert.1, verifies_ev hcert.2⟩
      · rintro ev hev ⟨hev2, htrue⟩
        rw [hd.vouched] at hev
        have hdisk : (ev.1, rep) ∈ t.held.disk := by show (ev.1, rep) ∈ t.2.1.disk; rw [← hd.disk]; exact htrue.1
        obtain ⟨a', r', hr', hrep'⟩ := ht.ledger.dutyRec ev.1 rep hdisk
        have hv := ht.ledger.vouched ev.1 rep (by rw [← hev2]; exact hev)
        exact hvouch _ hv ⟨a', r', hr', hrep'⟩
    · obtain ⟨old, new, hold, hnew, hcert, hname, hkey, ⟨h, a, r, hr, hrold⟩, hnone⟩ := hw
      have hfin' : finEnd (.inr (.inr tr)) t.1 =
          pure ((.inr (.inr (t.1.placeReport old, old, (new, tr.2.2))), none, false) : End G) := by
        simp only [finEnd, finCombined, finTrusted, hold, hnew]; rfl
      obtain ⟨u, d, hval, hu1, hd⟩ := trusted_val X (t.1.placeReport old) old new tr.2.2 t.2.1
      refine won_one_val k N X t _ _ hfin' u d hval (lost_of_wins _ _ _ _ _ ?_)
      obtain ⟨-, -, b, hb, hsv⟩ := hr
      obtain ⟨e, he, -, -, hehome, r', hsv', hrost, hrho', hT', hdisk'⟩ := (ht.disks h).toStored a b hb
      have hrr : r' = r := by
        obtain ⟨f1, c1, -, b1⟩ := savedIn_eq_some.1 hsv
        obtain ⟨f2, c2, n2, b2⟩ := savedIn_eq_some.1 hsv'
        exact Saved.bytes_inj f2 f1 c2 c1 (b2.trans b1.symm)
      subst hrr
      have hn2 : r'.called = e.called := (savedIn_eq_some.1 hsv').2.2.1
      obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.1 he
      obtain ⟨i, e1, hi, he1, hpe⟩ := findIdx_of t.st.stored
        (fun e => decide (e.committee = old.committee ∧ e.called = old.name ∧ e.rho = old.rho ∧ e.t = old.t)) i0 e hi0
        (by simp only [decide_eq_true_eq]; rw [← hrold]; exact ⟨hrost.symm, hn2.symm, hrho'.symm, hT'.symm⟩)
      have hpk : t.st.placeReport old = i := by simp [St.placeReport, Beside.st] at hi ⊢; simp [hi]
      simp only [decide_eq_true_eq] at hpe
      obtain ⟨y, hy, hyseat, hyrho, hyT⟩ := ht.ledger.recs.2 i e1 he1
      obtain ⟨rep1, hrep1, hr1, hn1, hrho1, hT1, hros1⟩ := ht.ledger.storedRep e1 (List.mem_of_getElem? he1)
      have hold' : rep1 = old := by
        have := ht.ledger.diskNames _ hrep1 _ hdisk' (by rw [hr1, hpe.1, ← hrold]) (by rw [hn1, hpe.2.1, ← hrold])
        exact this.trans hrold
      show (PMF.pure (decide (u.1 ∧ ∃ y ∈ t.state.stored[t.st.placeReport old]?, OnDisk d t.state y.1 y.2.1.keyNo old ∧
        ∀ j, ¬ OnDisk d t.state j y.2.1.keyNo new))) true = 1
      rw [decide_eq_true, PMF.pure_apply_self]
      refine ⟨?_, y, by rw [hpk]; exact hy, ⟨?_, ?_, y, List.mem_of_getElem? hy, rfl, rfl, ?_, ?_⟩, ?_⟩
      · rw [hu1]; simp only [decide_eq_true_eq]; exact ⟨⟨hcert.1, verifies_ev hcert.2⟩, hname, hkey⟩
      · rw [hd.disk, hyseat, ← hold']; exact hrep1
      · rw [hd.committees, hyseat, ← hpe.1]; exact hros1
      · rw [hyrho, hpe.2.2.1]
      · rw [hyT, hpe.2.2.2]
      · rintro j ⟨hjd, -, -⟩
        rw [hd.disk] at hjd
        obtain ⟨a', r'', hr'', hrep''⟩ := ht.ledger.dutyRec j new hjd
        exact hnone _ _ _ hr'' hrep''
  · exact won_one_of k N X t o aim hfin fun u d hd => lost_of_broken _ _ _ _ _ (win_broken k X pq n hist w t ht hrt hb)
  · exact won_one_of k N X t o aim hfin fun u d hd =>
      lost_of_ungranted _ _ _ _ _ (ungranted_same hd (win_granted k N finEnd outEnd (lost 0) X pq n hist w t ht hg))
  · exact absurd hu (not_unfiled k N finEnd outEnd (lost 0) X pq n hist w t ht)
end Refine.MoulinMajorityFull
