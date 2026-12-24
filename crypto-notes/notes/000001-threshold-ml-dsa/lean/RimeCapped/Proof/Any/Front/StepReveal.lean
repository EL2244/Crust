import RimeCapped.Proof.Any.Front.StepRevealAim
/-! # Any T of N: the step Reveal -/
noncomputable section
namespace RimeCapped.Any.Middle
open Classical Finset Function Common Row
open scoped ENNReal
open RimeCapped.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open RimeCapped.Front (found)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {key : Key G} {b b' h N Q : ℕ} {t : St G} {ω : Hidden G.ρ} {T T' W W' U U' : Table D}
  {g vw : Dig} {u w : Rec G} {S : Signers G} {n : Fin G.ρ.T} {msg mu : Bytes} {live : Fin G.ρ.K → Option G.ρ.Fine}
namespace Reveal

/-- The facts at hand once the last view is read: the session, its place, and the tables W and W' that hold the view. -/
structure Ready (a : Rho × Mat) (b : ℕ) (t : St G) (ω : Hidden G.ρ) (W W' : Table D) (h : ℕ) (u : Rec G) (g : Dig) (S : Signers G) (n : Fin G.ρ.T)
    (mu : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) (vw : Dig) : Prop where
  sane : t.Sane
  tabs : Tabs a b t ω W W'
  gid : t.gid = some g
  get : t.sessions[h]? = some u
  stage : u.stage = 3
  signers : u.S = some S
  place : S.at n = u.i
  listed : u.list n = (u.cm, u.cm')
  view : W'.view3 u.last mu live = some vw
namespace Ready
variable (R : Ready a b t ω W W' h u g S n mu live vw)
include R
theorem mem : u ∈ t.sessions := List.mem_of_getElem? R.get
theorem passed : u.passed = 3 := by have := (R.sane.well u R.mem).stage; have := R.stage; omega
theorem last : u.last = u.vw' := (R.sane.well u R.mem).three R.passed
/-- A session that revealed this view belongs to another party on the same first view. -/
theorem mate (hw : w ∈ t.sessions) (h4 : 4 ≤ w.passed) (e : w.last = vw) : w.vw = u.vw ∧ w.S = some S ∧ w.list = u.list ∧ w.i ≠ u.i := by
  have p := R.passed
  have su := R.tabs.shown g R.gid u R.mem
  have sw := R.tabs.shown g R.gid w hw
  have c1 := (R.tabs.toBase.clean'.view3 (e ▸ (sw.revealed h4).1) R.view).1
  have c2 := (view2_inj R.tabs.toBase.clean' sw su (by omega) p.ge (c1.trans R.last)).1
  obtain ⟨d1, d2, -⟩ := R.tabs.toBase.sound.view w hw u R.mem (by omega) (by omega) c2
  refine ⟨c2, d1.trans R.signers, d2, fun c => ?_⟩
  cases R.sane.one_view R.tabs.toBase.sound hw R.mem (by omega) (by omega) c2 c
  omega
theorem honest : u.i ∈ S.honest := (R.sane.well u R.mem).mem (by have := R.passed; omega) R.signers
theorem no_tag (l : Party G) : t.tags (vw, u.i, l) = none := by
  by_contra c
  obtain ⟨v, hv, v1, v2, v3⟩ := R.sane.tags vw u.i l c
  exact (R.mate hv v2 v3).2.2.2 v1
theorem no_aim : t.aims vw = none := by
  rcases e : t.aims vw with _ | X
  · rfl
  obtain ⟨⟨v, hv, v1, v2, v3, -⟩, all⟩ := R.sane.aims vw X e
  cases (R.mate hv v1 v2).2.1.symm.trans v3
  obtain ⟨y, hy, y1, y2, y3⟩ := all u.i R.honest
  exact ((R.mate hy y2 y3).2.2.2 y1).elim
theorem no_done (j : Fin G.ρ.K) : t.done (vw, j) = ∅ := eq_empty_of_forall_notMem fun l hl => by
  obtain ⟨v, hv, -, v2, v3, -⟩ := R.sane.done vw j l hl
  obtain ⟨X, hX, -⟩ := R.sane.ready v hv v2
  rw [v3, R.no_aim] at hX; cases hX
/-- If all other honest signers have revealed this view, then the first view was joined. -/
theorem joined (M : t.Mates S u.i fun v => 4 ≤ v.passed ∧ v.last = vw) : (t.joined u.vw).isSome := by
  have p := R.passed
  have o := R.tabs.toBase.sound
  have all : ∀ l ∈ S.honest, ∃ v ∈ t.sessions, v.i = l ∧ 3 ≤ v.passed ∧ v.vw = u.vw := fun l hl => by
    by_cases c : l = u.i
    · exact ⟨u, R.mem, c.symm, p.ge, rfl⟩
    · obtain ⟨v, hv, v1, v2, v3⟩ := M l (mem_erase.2 ⟨c, hl⟩)
      exact ⟨v, hv, v1, by omega, (R.mate hv v2 v3).1⟩
  rcases (R.tabs.guards g R.gid).opened u R.mem (by omega) S R.signers
    (fun l hl => let ⟨v, hv, v1, v2, v3⟩ := all l hl; ⟨v, hv, v1, by omega, v3⟩) with c | ⟨y, hy, y1, y2, -⟩ | ⟨m, c⟩
  · exact c
  · obtain ⟨v, hv, v1, v2, v3⟩ := all y.i ((R.sane.well y hy).mem y2.ge ((o.view y hy u R.mem y2.ge (by omega) y1).1.trans R.signers))
    cases R.sane.one_view o hv hy (by omega) y2.ge (v3.trans y1.symm) v1
    omega
  · exact (c _ _ (R.tabs.toBase.sub _ _ (((R.tabs.shown g R.gid u R.mem).refined p.ge S R.signers).2.1 m))).elim
/-- If all other honest signers have revealed this view and it is not aimed, then a digest has no preimage. -/
theorem stuck {sd} (M : t.Mates S u.i fun v => 4 ≤ v.passed ∧ v.last = vw) (e : completes t W' u g S n vw sd = none) :
    ∃ m, ∀ x p, W.high g (S.at m) x ≠ some ((u.list m).2, some p) := by
  rw [completes, if_pos ⟨R.joined M, M⟩] at e
  obtain ⟨m, hm, c⟩ := found_none e
  refine ⟨m, fun x p q => ?_⟩
  by_cases hC : S.at m ∈ G.C.1
  · refine c x p ((R.tabs.same _ ?_).symm.trans q)
    rintro (⟨_, e⟩ | ⟨v, hv, e⟩)
    · cases e
    · rcases List.mem_append.1 hv with hv | hv
      · exact (R.sane.well v hv).honest (e.2.1 ▸ hC)
      · exact R.sane.buried v hv (e.2.1 ▸ hC)
  · obtain ⟨v, hv, v1, v2, v3⟩ := M (S.at m) (mem_erase.2 ⟨fun c => hm (Signers.at_inj S (c.trans R.place.symm)), mem_sdiff.2 ⟨Signers.at_mem S m, hC⟩⟩)
    obtain ⟨-, c1, c2, -⟩ := R.mate hv v2 v3
    obtain ⟨S', m', d1, d2, d3⟩ := (R.sane.well v hv).listed (by omega)
    cases c1.symm.trans d1
    cases Signers.at_inj S (d2.trans v1)
    refine c v.sd' (highPads a.2 v.sent v.y v.fine) ?_
    rw [← c2, d3, ← v1]
    exact ((R.tabs.shown g R.gid v hv).revealed v2).2
theorem made (σ : Secret G.ρ) : (u.revealed mu live vw σ.sd' σ.fine).made σ = u.made σ := by
  simp [Rec.made, Rec.revealed, Rec.seed, Rec.seed', Rec.pads, Rec.nonces, R.passed]
/-- The relation after the step. -/
theorem after {k hit} (hk : t.key = some k) (hd : Digests W (.of a k) msg mu) (H : Tabs a b' t ω U U') (τ : Party G → Tag)
    (hr : (hit, U) ∈ (run (aims D a u n mu live (completes t W' u g S n vw (ω u.run).sd')) W).support)
    (hr' : (hit, U') ∈ (run (aims D a u n mu live (completes t W' u g S n vw (ω u.run).sd')) W').support) :
    let e := revealed a t U' h u g S msg mu live vw (ω u.run).sd' (completes t W' u g S n vw (ω u.run).sd') hit (ω u.run).fine τ
    ∀ v, e.1 = some v → Tabs a (b' + G.N) v.2 ω (puts G.N (fun l => sealed (.tag vw u.i l)) τ U) e.2 := by
  intro e v hv
  cases hv
  have p := R.passed
  set σ := ω u.run with hσ
  set u' := u.revealed mu live vw σ.sd' σ.fine with hu'
  set V := puts G.N (fun l => sealed (.tag vw u.i l)) τ U
  have inj : Injective fun l : Party G => sealed (.tag vw u.i l) := fun _ _ e => by simpa using e
  have none (l) : U (sealed (.tag vw u.i l)) = none := (H.seals.tags ..).trans (R.no_tag l)
  have cells (c : Cell G) : V (cell c) = U (cell c) := puts_other _ fun _ e => by cases e
  have masks (x j ct c i l) : V (sealed (.mask x j ct c i l)) = U (sealed (.mask x j ct c i l)) := puts_other _ fun _ e => by cases e
  have gr : Grows W U := run_grows _ _ _ hr
  have gr' : Grows W' U' := run_grows _ _ _ hr'
  have fr (l y) : U.high g l y = W.high g l y :=
    run_frame (o := (·.isRight)) (aims_calls (c := 0) fun _ => .call_zero rfl 0) _ hr (cell (.high g l y)) rfl
  have B1 := H.toBase.puts_hidden inj (fun l => .inl ⟨_, rfl⟩) none (fun _ _ _ _ _ _ e => by cases e) τ fun _ => rfl
  have own := B1.own g R.gid u R.mem
  have own' : Own a g σ V u' := by
    have := R.made σ
    simp only [Rec.made, Committed.mk.injEq, true_and] at this
    simp only [Own, hu', this.1, this.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
    exact own
  have high : V.high g u.i σ.sd' = some (u.cm', some (highPads a.2 u.sent u.y (u.fines σ.fine))) := by
    simpa [Own, Rec.seed', Rec.pads, Rec.nonces, p] using own.2
  have su := H.shown g R.gid u R.mem
  have up : Grows U' (update U' (cell (.high g u.i σ.sd')) (some (u.cm', some (highPads a.2 u.sent u.y (u.fines σ.fine))))) :=
    .update (H.blank (cell (.high g u.i σ.sd')) (.inr ⟨u, St.mem_all R.mem, R.gid, rfl, rfl, by omega⟩)) _
  have B2 := B1.show_high (u' := u') R.gid R.get ⟨rfl, rfl, rfl⟩ ⟨by omega, by omega, le_rfl⟩ high own'
    ⟨fun _ => (su.grows up).opened (by omega), fun _ => (su.grows up).refined p.ge, fun _ => ⟨up _ _ (gr' _ _ (R.last ▸ R.view)), update_self ..⟩⟩
    fun m j c => B1.unread u (St.mem_all R.mem) m j (.inr ⟨.inl R.stage, c.elim (fun c => by simp [hu', Rec.revealed] at c) And.right⟩)
  have new {x X} (hX : X ∈ (completes t W' u g S n vw σ.sd').elim t.aims (fun o => update t.aims vw (some ⟨S, u', fun m => (o m).1, hit⟩)) x) :
      X ∈ t.aims x ∨ ∃ o, completes t W' u g S n vw σ.sd' = some o ∧ x = vw ∧ X = ⟨S, u', fun m => (o m).1, hit⟩ := by
    rcases ho : completes t W' u g S n vw σ.sd' with _ | o <;> rw [ho] at hX
    · exact .inl hX
    by_cases c : x = vw
    · subst c; simp only [Option.elim_some, update_self] at hX; exact .inr ⟨o, rfl, rfl, (Option.some.inj hX).symm⟩
    · simp only [Option.elim_some, update_of_ne c] at hX; exact .inl hX
  refine ⟨B2.of_eq ⟨rfl, rfl, rfl, rfl⟩ B2.joined (fun g' hg x X hX => ?_) fun m hm => ?_, fun g' hg => ⟨?_, ?_⟩, fun x i l => ?_,
    fun x j ct c i l q => H.seals.unread x j ct c i l (masks .. ▸ q), fun x X hX j y hy => ?_⟩
  · rcases new hX with c | ⟨o, ho, -, rfl⟩
    · exact B2.aims g' hg x X c
    cases R.gid.symm.trans hg
    obtain ⟨o0, om⟩ : o n = (σ.sd', 0) ∧ ∀ m, m ≠ n → W'.high g (S.at m) (o m).1 = some ((u.list m).2, some (o m).2) := by
      have := ho; unfold completes at this
      split at this
      exacts [found_some this, nomatch this]
    refine ⟨update (fun l => (o l).2) n (highPads a.2 u.sent u.y (u.fines σ.fine)), fun m => ?_, fun j S' h1 v h2 => ?_⟩
    · by_cases c : m = n
      · subst c
        show Table.high _ g (S.at m) (o m).1 = some ((u.list m).2, _)
        rw [update_self, o0, R.place, R.listed]
        exact update_self ..
      · rw [update_of_ne c]; exact up _ _ (gr' _ _ (om m c))
    · obtain ⟨S₀, -, -, lo⟩ := su.opened (by omega)
      have lo' := (su.refined p.ge S R.signers).2.1 n
      rw [R.place, R.listed] at lo'
      obtain ⟨ct, c, c1, c2⟩ := mem_aims _ hr' j o S' v ho h1 h2
      rw [← bits_eq (f := σ.fine) (Option.some.inj (H.toBase.clean'.low lo' lo).2.2.2) (by rw [o0]) h2] at c1 c2
      exact ⟨ct, c, c1.grows up, c2⟩
  · exact (List.mem_cons.1 hm).elim (fun c => ⟨msg, List.mem_cons_self, k, hk, c ▸ (hd.grows gr).grows (.puts none τ)⟩) fun c =>
      let ⟨y, q, r⟩ := B2.aimed m c; ⟨y, List.mem_cons_of_mem _ q, r⟩
  · exact ((H.guards g' hg).opened.of_same fun _ _ => cells _).put H.shape R.get (u' := u') rfl (fun _ => id) rfl (fun _ => by omega)
      ⟨rfl, rfl, rfl⟩ fun c => by omega
  · cases R.gid.symm.trans hg
    refine Aims.of_same (T := U) (fun v hv h4 S' hS all => ?_) fun _ _ => cells _
    by_cases c : v.last = vw
    · have e1 : S' = S ∧ v.list = u.list := by
        rcases (St.mem_put H.shape R.get).1 hv with rfl | q
        · exact ⟨Option.some.inj ((show u.S = some S' from hS).symm.trans R.signers), rfl⟩
        · exact ⟨Option.some.inj ((show v.S = some S' from hS).symm.trans (R.mate q.1 h4 c).2.1), (R.mate q.1 h4 c).2.2.1⟩
      obtain ⟨rfl, e2⟩ := e1
      rw [c, e2]
      rcases ho : completes t W' u g S' n vw σ.sd' with _ | o
      · refine .inr ((R.stuck (fun l hl => ?_) ho).imp fun m q x y => fr _ _ ▸ q x y)
        obtain ⟨y, hy, y1, y2, y3⟩ := all l (mem_of_mem_erase hl)
        rcases (St.mem_put H.shape R.get).1 hy with rfl | q
        exacts [absurd y1.symm (ne_of_mem_erase hl), ⟨y, q.1, y1, y2, y3.trans c⟩]
      · exact .inl (by simp [ho])
    · have old {y} (hy : y ∈ (t.put h u').sessions) (q : y.last = v.last) : y ∈ t.sessions := by
        rcases (St.mem_put H.shape R.get).1 hy with rfl | r
        exacts [absurd q.symm c, r.1]
      refine ((H.guards g R.gid).revealed v (old hv rfl) h4 S' hS fun l hl => ?_).imp_left fun q => ?_
      · obtain ⟨y, hy, y1, y2, y3⟩ := all l hl
        exact ⟨y, old hy y3, y1, y2, y3⟩
      · rcases completes t W' u g S n vw σ.sd' with _ | o
        · exact q
        · simpa only [Option.elim_some, update_of_ne c] using q
  · show V.tag x i l = if x = vw ∧ i = u.i then some (τ l) else t.tags (x, i, l)
    split_ifs with c
    · obtain ⟨rfl, rfl⟩ := c; exact puts_self inj τ l
    · exact (puts_other _ fun _ e => c (by simpa using (by simpa using e : _ ∧ _ ∧ _).imp_right And.left)).trans (H.seals.tags x i l)
  · rcases new hX with c | ⟨o, -, rfl, rfl⟩
    · have := H.seals.masks x X c j y hy
      simp only [Masks, Table.mask, pairMask, masks] at this ⊢
      exact this
    · obtain ⟨z1, z2⟩ := R.sane.zero _ (R.no_done j)
      refine ⟨fun i hi => absurd (R.no_done j ▸ hi : i ∈ ∅) (notMem_empty i), ?_⟩
      show t.given _ = (fun p => Int.cast (t.owed _ p)) + ∑ i ∈ t.done _, _
      rw [R.no_done j, z1, z2, sum_empty, add_zero]; funext p; simp
end Ready

theorem run_tags {i : Party G} (τ : Party G → Tag) : run (each G.N fun l => if l ∈ S.honest.erase i then Code.seal D (.tag vw i l) else pure 0)
    (puts G.N (fun l => sealed (.tag vw i l)) τ U) = .pure (fun l => if l ∈ S.honest.erase i then τ l else 0, puts G.N (fun l => sealed (.tag vw i l)) τ U) :=
  run_each_pure fun l => by
    split_ifs
    · exact run_known (puts_self (c := fun l => sealed (.tag vw i l)) (fun _ _ e => by simpa using e) τ l)
    · rfl
theorem early {k} (s : t.Sane) (hg : t.gid = some g) (hu : t.sessions[h]? = some u) (h3 : u.stage = 3) (hS : u.S = some S) (hn : S.at n = u.i)
    (hl : u.list n = (u.cm, u.cm')) (hk : t.key = some k) (c : ∀ j, (live j).isSome → (u.kept j).isSome) (H : Tabs a b t ω T T')
    (hb : b + 2 + 1 + G.ρ.K * 2 + G.N ≤ b') (hQ : b' ≤ Q) (hN : t.count ≤ N) :
    Below (Ends a b' t h u ω) ((2 + (1 + G.ρ.K * 2) : ℕ) * clash Q N) (Direct.onReveal D a h msg live (t.real ω) u.i (u.fill (ω u.run))).run T
      (stepWith a t T' h u g S n k msg live (pure (ω u.run).sd') (pure (ω u.run).fine)) := by
  rw [fill_three h3 hS, run_real (s := t.real ω) hk, if_pos (by exact c), Nat.cast_add, add_mul, Nat.cast_add, add_mul]
  refine (lockstep H (open_digest _ _) (by omega) hN).bind ?_
  rintro ⟨mu, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, H1, hm, -⟩
  refine (lockstep H1 (open_ask not_covered_view3) (by omega) hN).bind ?_
  rintro ⟨vw, W⟩ ⟨_, W'⟩ ⟨rfl, H2, hw, hw'⟩
  have R : Ready a (b + 2 + 1) t ω W W' h u g S n mu live vw := ⟨s, H2, hg, hu, h3, hS, hn, hl, (mem_run_call hw').2⟩
  refine Below.congr ?_ rfl (PMF.pure_bind _ _)
  refine .early (aims D a u n mu live (completes t W' u g S n vw (ω u.run).sd')) ?_
  have ho : Open t ω (aims D a u n mu live (completes t W' u g S n vw (ω u.run).sd')) (G.ρ.K * 2) :=
    ⟨aims_calls fun y => (open_hash (t := t) (ω := ω) y).1, aims_calls (c := 0) fun y => (open_hash y).2⟩
  refine ((lockstep (Q := Q) R.tabs ho (by omega) hN).bind ?_).weaken (add_zero _).le
  rintro ⟨hit, U⟩ ⟨_, U'⟩ ⟨rfl, H3, hr, hr'⟩
  refine Below.congr ?_ rfl (PMF.pure_bind _ _)
  refine Below.puts (c := fun l => sealed (.tag vw u.i l)) (fun _ _ e => by simpa using e) (fun l => (H3.seals.tags ..).trans (R.no_tag l))
    (unif Tag) (fun _ v => v) (fun _ => (PMF.map_id _).symm) fun τ => ?_
  refine (Below.pure (And.intro ?_ ((R.after hk ((mem_digest hm).grows (mem_run_call hw).1) H3 τ hr hr' _ rfl).mono hb))).congr
    (by rw [run_bind, run_tags, PMF.pure_bind]) rfl
  have e := real_put' (t := t) (h := h) (ω := ω) (u.revealed mu live vw (ω u.run).sd' (ω u.run).fine)
  rw [fill_four (u := u.revealed mu live vw (ω u.run).sd' (ω u.run).fine) (S := S) rfl hS, Rec.seen, show (u.revealed mu live vw (ω u.run).sd' (ω u.run).fine).run = u.run from rfl, R.made] at e
  refine congrArg some (Prod.ext (Prod.ext ?_ rfl) (congrArg (fun s : State G => { s with approved := msg :: t.approved }) e))
  exact if_pos (R.passed ▸ by decide)
end Reveal

theorem step_reveal (h msg live) : StepAt D a key (.reveal h msg live) := by
  intro t T' b Q N s hQ hN
  have hc : cost (G := G) (.reveal h msg live) = G.N + 3 * G.ρ.K + 5 := rfl
  rw [hc] at hQ ⊢
  refine matches_take s h 3 (Direct.onReveal D a h msg live) (fun u g => reveal a t T' h u g msg live) le_self_add
    (fun _ _ v c => by cases v <;> first | rfl | simp [number] at c) fun u g hu h3 _ hg => ?_
  have w := s.well u (List.mem_of_getElem? hu)
  obtain ⟨S, n, hS, hn, hl⟩ := w.listed (by have := w.stage; omega)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (s.keyed (by simp [hg]))
  rw [Reveal.mid_eq hS hn hk]
  split_ifs with c
  · refine ⟨All.bind fun _ => All.bind fun _ => All.bind fun _ => All.bind fun _ => All.bind fun _ => All.bind fun _ => All.pure fun _ e => ?_,
      _, fun _ => _, fun ω T H => Reveal.early s hg hu h3 hS hn hl hk c H (by omega) hQ (le_self_add.trans hN),
      fun Φ hΦ => (Reveal.late s.shape hu Φ hΦ).le, ?_⟩
    · cases e; rfl
    · rw [mean_const]
      exact ((mul_le_mul' (Nat.cast_le.2 (by omega)) le_add_self).trans le_self_add).trans le_self_add
  · exact meets_fail hu le_self_add (fun ω => by rw [fill_three h3 hS, Reveal.run_real (s := t.real ω) hk, if_neg (by exact c)]) rfl
end RimeCapped.Any.Middle
