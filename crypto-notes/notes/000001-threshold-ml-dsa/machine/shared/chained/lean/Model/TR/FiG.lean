import Model.TR.FiF
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z v u : RW K} {h : Nat} {P Q Q' : RProc K} {rid rid' : Y}
  {ns : Id → Y} {cts : Id → K.CT} {m : Msg} {ω₀ ω : Om} {p : Pin} {t : RunSt} {r : List (GK K × Big)} {kn : Strm}

namespace FiCx
variable (F : FiCx c s x σ z h P Q rid ns cts m) (E : FiEnd c s x σ z h Q rid ns cts kn ω₀ ω p t r v u)
include F E
theorem same : Same x u := by
  have S := F.I0.same
  have e1 : u.x = z.x := by rw [E.eq]
  exact ⟨by rw [E.eq]; exact S.tau, by rw [e1]; exact S.rest, by rw [e1]; exact S.pend, by rw [e1]; exact S.fail,
    by rw [(used_eq E).2.1]; exact S.gam⟩
omit E in
theorem stat : ∀ Q' ∈ (fiW s h Q rid).procs, Static c (fiW s h Q rid) x Q' := fun Q' a => by
  rcases List.mem_or_eq_of_mem_set a with a | rfl
  · exact (F.I0.stat Q' a).grow (fi_ext ..) (.refl x)
  · exact F.core.static
theorem invS : InvS c none (fiW s h Q rid) x (fiS c s x σ h Q rid ns cts r) u := by
  have M := F.mono E
  refine (F.hold E).invS2 (F.same E) rfl F.twos rfl rfl (fun _ a => a) F.stat (fun Q' a => ?_) (known_same F.I0.ground M (.inl rfl))
    (fun _ a => .inl a) (seals_keep F.I0 M F.base (.inl rfl) rfl rfl rfl rfl rfl fun _ _ _ _ _ a => a) (.of_eq rfl _)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 a
  by_cases e : h = i
  · subst e; rw [F.get] at hi; cases hi
    exact ⟨Q, List.mem_iff_getElem?.2 ⟨h, List.getElem?_set_self (List.getElem?_eq_some_iff.1 F.get).1⟩, F.keep⟩
  · exact ⟨Q', List.mem_iff_getElem?.2 ⟨i, (List.getElem?_set_ne e).trans hi⟩, rfl, rfl⟩
theorem invI : InvI c (fiW s h Q rid) x (fiS c s x σ h Q rid ns cts r) u := by
  have I := F.I0; have B := I.ground; have M := F.mono E; have H := F.hold E; have KI := F.keyInv (r := r)
  have w1 : u.w.1 = { z.w.1 with runs := u.w.1.runs } := by rw [E.eq]
  have w2 : u.w.2.1 = { z.w.2.1 with kinds := u.w.2.1.kinds } := by rw [E.eq]
  have pr : u.w.1.procs = z.w.1.procs := by rw [w1]
  have tr : ∀ {Q' rid'}, Two σ Q' rid' → rid' ∈ s.rids := fun a => (B.two_lt a.1).2.2.2.1 _ a.2
  have py : ∀ {Q' rid'}, Two σ Q' rid' → partyI c (fiS c s x σ h Q rid ns cts r) rid' Q' = partyI c σ rid' Q' := fun a =>
    M.partyI B (tr a) (B.two_lt a.1).2.2.2.2
  have rs : ∀ a ∈ (fiW s h Q rid).rids, a = rid ∨ a ∈ s.rids := fun a g => by
    unfold fiW at g; dsimp only at g; split at g
    · exact .inr g
    · exact (List.mem_append.1 g).elim .inr fun q => .inl (List.mem_singleton.1 q)
  have twin : ∀ {Q₁ Q₂ rid'}, Two (fiS c s x σ h Q rid ns cts r) Q₁ rid' → Two σ Q₂ rid' → Q₁.i = Q₂.i →
      partyI c (fiS c s x σ h Q rid ns cts r) rid' Q₁ = partyI c σ rid' Q₂ := fun a b e => by
    obtain ⟨e1, e2⟩ := KI.hd_eq (two_old b) a
    rw [← py b]; unfold partyI; rw [e1, e2, e]
  refine { ridok := fun rid' a => (rs _ a).elim (fun e => ⟨eraseP Q, by rw [e]; exact F.two_new⟩) fun a => let ⟨Q', b⟩ := I.ridok rid' a; ⟨Q', two_old b⟩
           hs := fun rid' i h' e => ?_, iproc := by rw [pr]; exact I.iproc, top := fun P' m' ρ a b => ?_, fin := fun rid' i a => ?_
           marked := fun rid' i a => ?_, runs := ⟨E.runs.2.1, by rw [E.eq]; exact List.length_set.trans I.runs.2.1, E.runs.2.2.1, ?_, ?_⟩
           unused := fun n a b => ?_, kgs := ?_, bats := ?_
           names := fun a t n e => M.nameAt B (I.names a t n e), disk := fun p d a => M.diskOk B (I.disk p d a)
           idisk := fun p d a => ?_, marks := by rw [w1]; exact I.marks, quiet := by rw [w1]; exact I.quiet
           appr := I.appr, beg := fun κ i a => M.began B (I.beg κ i a)
           lau := ⟨I.lau.1, I.lau.2.1, fun κ a => let ⟨Q', b, d⟩ := I.lau.2.2 κ a; ⟨Q', two_old b, d⟩⟩, pm := I.pm, ret := I.ret
           begun := fun n i cs J b a => ?_, wrote := fun hd p k a => ?_, ptags := ?_ }
  · obtain ⟨Q', P', a1, a2, a3, a4, a5⟩ := I.hs rid' i h' e
    exact ⟨Q', P', two_old a1, a2, pr ▸ a3, M.alike B a4 (tr a1) (B.two_lt a1.1).2.2.2.2,
      a5.imp id fun ⟨P, m, ρ, o, g⟩ => ⟨P, m, ρ, H.opn o, g⟩⟩
  · obtain ⟨a1, P'', d, e⟩ := I.top P' m' ρ (H.top' a) b
    obtain ⟨_, co⟩ := (H.top' a).1.core
    have sy := I.says co
    refine ⟨a1, P'', pr ▸ d, M.curr B e sy.rid.2.1 sy.static (by rw [w2]) (fun _ => by rw [w2]) (fun R ω' p' t' g => ?_) id rfl (fun _ _ _ => rfl) fun _ h => h⟩
    by_cases q : ρ.rid = rid
    · have := E.old (q ▸ sy.rid.2.1)
      rw [← q, g] at this; cases this
      refine ⟨_, _, _, (congrArg (u.w.2.2.2[·]?) (show σ.num ρ.rid = (fiS c s x σ h Q rid ns cts r).num rid by
        rw [← F.num_old (r := r) sy.rid.2.1, q])).trans (F.at_new E), fun y pd => ⟨?_, fun n => ⟨if_pos pd, if_pos pd⟩⟩,
        ⟨rfl, fun pd a n => if_pos pd⟩, rfl, rfl, rfl⟩
      simp only [Pin.need, pd, Bool.true_or]
    · exact ⟨ω', p', t', (F.at_old E sy.rid.2.1 q).trans g, .refl ..⟩
  · obtain ⟨a1, P', m', ρ, b, d⟩ := I.fin rid' i a; exact ⟨a1, P', m', ρ, H.top b, d⟩
  · obtain ⟨a1, b⟩ := I.marked rid' i a
    refine ⟨a1, fun Q₁ q e => ?_⟩
    obtain ⟨_, P', _, ρ, tp, e1, e2, _⟩ := I.fin rid' i a1
    obtain ⟨_, _, _, an⟩ := tp.1.sent
    obtain ⟨_, co⟩ := tp.1.core
    obtain ⟨Q₂, g, _, _, _, g4, _⟩ := I.two_of co an
    rw [twin q (e1 ▸ g) (e.trans (e2.symm.trans g4.symm)), w1]
    exact b Q₂ (e1 ▸ g) (g4.trans e2)
  · show (if rid ∈ s.rids then s.rids else s.rids ++ [rid]).Nodup
    split
    · exact I.runs.2.2.2.1
    · rename_i q; exact List.nodup_append.2 ⟨I.runs.2.2.2.1, List.pairwise_singleton _ _, fun a ha b hb e => q (List.mem_singleton.1 hb ▸ e ▸ ha)⟩
  · show (if rid ∈ s.rids then s.rids else s.rids ++ [rid]).length ≤ _
    split
    · exact I.runs.2.2.2.2
    · rename_i q; have := F.cap.resolve_left q; simp; omega
  · have l : s.rids.length ≤ (fiW s h Q rid).rids.length := (fi_ext s h Q rid).rids.length_le
    have lt : (fiS c s x σ h Q rid ns cts r).num rid < (fiW s h Q rid).rids.length := List.idxOf_lt_length_of_mem (fi_rid_mem s h Q rid)
    rw [E.eq]; exact (List.getElem?_set_ne (by omega)).trans (I.unused n (by omega) b)
  · obtain ⟨a1, a2, a3, a4⟩ := I.kgs
    rw [w1]; exact ⟨a1, a2, a3, fun n g => let ⟨rid', b, d, e⟩ := a4 n g; ⟨rid', b, M.ext.rid d, by rw [F.num_old d]; exact e⟩⟩
  · obtain ⟨b1, b2, b3, b4, kOf, b5, b6, b7, b8⟩ := I.bats
    rw [w1]
    refine ⟨b1, b2, b3, fun a g => M.ext.rid (b4 a g), kOf, b5.trans (congrArg _ (List.map_congr_left fun a g => by rw [F.num_old (b4 a g)])),
      b6, fun Q₁ rid' a g => ?_, fun n g => let ⟨rid', d, e⟩ := b8 n g; ⟨rid', d, by rw [F.num_old (b4 _ d)]; exact e⟩⟩
    obtain ⟨Q₂, d⟩ := I.ridok rid' (b4 _ g)
    rw [F.num_old (b4 _ g), (KI.hd_eq (two_old d) a).1]; exact b7 Q₂ rid' d g
  · obtain ⟨a1, a2, Q', rid', b, d, e, f⟩ := I.idisk p d (by rw [w1] at a; exact a)
    exact ⟨a1, a2, Q', rid', two_old b, d, e, by rw [py b]; exact f⟩
  · obtain ⟨κ, g, e1, e2⟩ := I.begun n i cs J b (by rw [w1] at a; exact a)
    obtain ⟨Q', d, _⟩ := I.lau.2.2 κ g
    exact ⟨κ, g, by rw [F.num_old (tr d)]; exact e1, e2⟩
  · obtain ⟨n, r', p', b, d, e⟩ := I.wrote hd p k a; exact ⟨n, r', p', M.runs _ _ b, d, M.ilog _ e⟩
  · intro rid' i P' a b
    obtain ⟨h', e⟩ := Option.isSome_iff_exists.1 b
    obtain ⟨Q', _, d, _⟩ := I.hs rid' i h' e
    rw [F.num_old (tr d), w1]
    exact I.ptags rid' i P' (pr ▸ a) b
theorem rinv : RInv c (fiW s h Q rid) x (fiS c s x σ h Q rid ns cts r) u := by
  refine ⟨{ toInv0 := ⟨F.invS E, F.invG E, F.invI E⟩, msgs := F.inv.inv.msgs, burns := F.inv.inv.burns }, rfl, fun Q' a => ?_,
    Nat.le_trans (Nat.le_of_eq List.length_set) F.inv.len⟩
  rcases List.mem_or_eq_of_mem_set a with a | rfl
  · exact (F.mono E).pinv F.I0.ground (F.inv.procs Q' a)
  · refine ⟨F.core.static, fun q => ?_, fun rid' q _ _ => ?_, fun q => ?_⟩
    · rw [F.fst.hrid] at q; cases q
    · rw [F.fst.hrid] at q; cases q
      exact ⟨Q', m, _, F.core, rfl, ⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl F.round, .inl rfl⟩
    · rw [F.says.fresh.2.1] at q; cases q
end FiCx

theorem fi_peek (F : FiCx c s x σ z h P Q rid ns cts m) (M : JnMore (JnBad c x Q rid) z v) (f : Fetched x.1 rid (badCalls c.U Q) kn) :
    Tri c No (.ret ()) (idlMsg (planS c.U (fiS c s x σ h Q rid ns cts []).alts x.1 Q rid)
      (.peek ((fiS c s x σ h Q rid ns cts []).rid c.cap Q.hd Q.name rid).hd ((fiS c s x σ h Q rid ns cts []).rid c.cap Q.hd Q.name rid).name
        ((fiS c s x σ h Q rid ns cts []).rid c.cap Q.hd Q.name rid).ns Q.i (fun j => (kix (fiS c s x σ h Q rid ns cts []).alts x.1 Q j).isLeft)
        (withAlt c.U (fiS c s x σ h Q rid ns cts []).alts x.1 Q kn))) x v
      fun _ y a u => y = x ∧ a.1 = m ∧ RInv c (fiW s h Q rid) x (fiS c s x σ h Q rid ns cts a.2) u := by
  have I := F.I0
  have ev : v.used = z.used ∧ v.Γ = z.Γ ∧ v.w = z.w ∧ v.x = z.x := by rw [M.1]; exact ⟨rfl, rfl, rfl, rfl⟩
  generalize er : (fiS c s x σ h Q rid ns cts []).rid c.cap Q.hd Q.name rid = rI
  have nl := F.num_lt (r := [])
  have ix := jn_idx_le I Q.name
  have eh : rI.hd = hdI c.cap σ.names Q.hd Q.name ((fiS c s x σ h Q rid ns cts []).num rid) := by rw [← er]; rfl
  have hf : HeadForm c.W rI.hd := eh ▸ hdI_form (Nat.le_of_lt nl) ix F.fst.st.admit
  have ep : c.W.par rI.hd = c.U.par Q.hd := eh ▸ hdI_par (Nat.le_of_lt nl) ix
  have en : rI.ns = fun _ => (fiS c s x σ h Q rid ns cts []).num rid := by rw [← er]; rfl
  have nd : ∀ n : Nat, z.w.1.runs[n]? = some rI → n = (fiS c s x σ h Q rid ns cts []).num rid := fun n e =>
    (congrFun ((jn_ns I e).symm.trans en) Q.i)
  obtain ⟨ω₀, p, t, rs, ks, E, hr, ho, st⟩ : ∃ ω₀ p t rs ks, EPre c x σ z (c.U.par Q.hd) rid ω₀ p t ∧
      (z.w.1.runs <+: rs ∧ rs.length = (fiW s h Q rid).rids.length ∧ ks = rs.map (·.hd.kind) ∧
        rs[(fiS c s x σ h Q rid ns cts []).num rid]? = some rI) ∧
      (rid ∈ s.rids → z.w.2.2.2[σ.num rid]? = some (some (c.U.par Q.hd, ω₀, p, t))) ∧
      ∀ ω, ((c.U.par Q.hd).step (p.merge ω₀ ω) t (.peek Q.i (fiJ c x (fiS c s x σ h Q rid ns cts []).alts Q kn))).1 = .msg m →
        Steps c (.pure ω) z.w.1 z.w.2 (.peek rI.hd rI.name rI.ns Q.i (fun j => (kix (fiS c s x σ h Q rid ns cts []).alts x.1 Q j).isLeft)
          (withAlt c.U (fiS c s x σ h Q rid ns cts []).alts x.1 Q kn)) (.out (.msg m)) { z.w.1 with runs := rs }
          ({ z.w.2.1 with kinds := ks }, z.w.2.2.1, z.w.2.2.2.set ((fiS c s x σ h Q rid ns cts []).num rid)
            (after1 (c.U.par Q.hd) ω₀ ω p t (.peek Q.i (fiJ c x (fiS c s x σ h Q rid ns cts []).alts Q kn)))) := by
    by_cases a : rid ∈ s.rids
    · obtain ⟨Q₀, b⟩ := I.ridok rid a
      obtain ⟨e1, e2⟩ := F.hd_old b
      obtain ⟨ra, ω₀, p, t, g, _⟩ := I.eng Q₀ rid b
      rw [e1] at g
      have e3 : σ.rid c.cap Q₀.hd Q₀.name rid = rI := by
        rw [← er, e1, e2]; unfold Sh.rid; rw [F.num_old a]; rfl
      have ge : z.w.1.runs[(fiS c s x σ h Q rid ns cts []).num rid]? = some rI := by rw [F.num_old a, ← e3]; exact ra.2.1
      obtain ⟨p1, p2⟩ := I.pins rid a _ _ _ _ g
      refine ⟨ω₀, p, t, z.w.1.runs, z.w.2.1.kinds, ⟨fun Q' b' => ?_, fun y pd hn => p1 y pd hn.1 hn.2.1 hn.2.2, p2⟩,
        ⟨List.prefix_rfl, by rw [I.runs.1]; unfold fiW; rw [if_pos a], I.runs.2.2.1, ge⟩, fun _ => g, fun ω hm =>
          steps_peek hf (idxOf_get nd ge) (by rw [F.num_old a]; exact g) hm⟩
      obtain ⟨_, _, _, _, g', g1, g2⟩ := I.eng Q' rid b'
      rw [(F.hd_old b').1] at g' g1; rw [g] at g'; cases g'
      exact ⟨fun y rd hn => g1 y rd hn.1 hn.2.1 hn.2.2, g2⟩
    · have no : ∀ Q', ¬ Two σ Q' rid := fun Q' b => a ((I.ground.two_lt b.1).2.2.2.1 _ b.2)
      have ln := F.num_new (r := []) a
      rw [← I.runs.1] at ln
      have nr : rI ∉ z.w.1.runs := fun q => by
        obtain ⟨n, e⟩ := List.mem_iff_getElem?.1 q
        have := nd n e; have := (List.getElem?_eq_some_iff.1 e).1; omega
      refine ⟨zeroOm, .none, .init, z.w.1.runs ++ [rI], z.w.2.1.kinds ++ [rI.hd.kind], ⟨fun Q' b => absurd b (no Q'), fun _ pd => (nomatch pd),
        fun i => ⟨⟨fun q => absurd rfl q, fun q => ?_⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩,
        ⟨List.prefix_append _ _, by unfold fiW; rw [if_neg a]; simp [I.runs.1], by rw [I.runs.2.2.1]; simp, by rw [ln]; simp⟩,
        fun b => absurd b a, fun ω hm => ?_⟩
      · obtain ⟨h', e⟩ := Option.isSome_iff_exists.1 q
        obtain ⟨Q', _, b, _⟩ := I.hs rid i h' e
        exact absurd b (no Q')
      · rw [ln, ← ep]
        exact steps_peek_new hf nr (ln ▸ nl) (by rw [I.runs.2.2.1, List.length_map]) (I.unused _ (Nat.le_of_eq I.runs.1.symm) (ln ▸ nl))
          (by rw [ep]; exact hm)
  have pw : (planS c.U (fiS c s x σ h Q rid ns cts []).alts x.1 Q rid).Pairwise fun e e' => e.1 ≠ e'.1 ∧ e.2 ≠ e'.2 := by
    have nd := (fcalls_nodup F.fst.st.ok Q.pk Q.rk F.says.rk.1).sublist
      ((List.filter_sublist (p := fun e => !(c.U.par Q.hd).C (far Q.i e))).map _)
    refine List.pairwise_flatMap.2 ⟨fun a _ => ?_, (List.pairwise_map.1 nd).imp fun {a d} ne u hu w hw => ?_⟩
    · exact List.pairwise_pair.2 ⟨fun e => (by cases (fcall_inj (congrArg (·.2) e)).1), nofun⟩
    · have k : ∀ {p q}, (fcall rid p a.2.1 a.2.2.1 a.2.2.2 : KCall K) ≠ fcall rid q d.2.1 d.2.2.1 d.2.2.2 := fun e =>
        let g := fcall_inj e; ne (Prod.ext g.2.1 (Prod.ext g.2.2.1 g.2.2.2.1))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> refine ⟨fun e => k (congrArg (·.2) e), fun e => ?_⟩ <;>
        first | (injection e with _ e1 e2 e3; exact ne (Prod.ext e1 (Prod.ext e2 e3))) | cases e
  refine (Tri.idlMsg (R := fun a w => a = m ∧ ∃ ω, (∀ e ∈ fresh z.used (planS c.U (fiS c s x σ h Q rid ns cts []).alts x.1 Q rid),
      ∀ b, look z.Γ e.1 = some b → Has e.2 ω b) ∧ w = ({ z.w.1 with runs := rs }, { z.w.2.1 with kinds := ks }, z.w.2.2.1,
        z.w.2.2.2.set ((fiS c s x σ h Q rid ns cts []).num rid) (some (c.U.par Q.hd, p.merge ω₀ ω,
          p.need (c.U.par Q.hd) t (.peek Q.i (fiJ c x (fiS c s x σ h Q rid ns cts []).alts Q kn)), t))))
    ⟨List.pairwise_map.2 ((pw.filter _).imp (·.1)), List.pairwise_map.2 ((pw.filter _).imp (·.2)), fun e he => ?_⟩ (fun e he => ?_)
    fun ω hω => ?_).mono (fun _ y a u ⟨e1, e2, ⟨e3, ω, hω, e4⟩, e5⟩ => ⟨e1, e3, ?_⟩) fun _ _ q => q
  · have he := List.mem_filter.1 he
    exact F.fresh_ok M he.1 (ev.1 ▸ of_decide_eq_true he.2)
  · obtain ⟨d, hd, hc, b, rfl⟩ := plan_mem.1 (List.mem_filter.1 he).1
    obtain ⟨J, _, _, _, f, _⟩ := F.says.join
    have := jn_val f (fcalls_nodup F.fst.st.ok Q.pk Q.rk F.says.rk.1) hd
    rw [ev.2.1, F.gam hd hc b]
    cases b
    · obtain ⟨_, g, _⟩ := this.1; rw [g]; rfl
    · obtain ⟨_, g, _⟩ := this.2; rw [g]; rfl
  · rw [ev.1, ev.2.1] at hω
    have pm := F.peek_msg (r := []) E f hω
    have := st ω (by rw [pm])
    unfold after1 at this; rw [pm] at this
    exact ⟨m, _, ⟨rfl, ω, hω, rfl⟩, by rw [ev.2.2.1]; exact this.ist⟩
  · have q1 : u.w.1.runs = rs := by rw [e4]
    have q2 : u.w.2.1.kinds = ks := by rw [e4]
    refine F.rinv (kn := kn) (v := v) ⟨E, M, ?_, hω, ?_, ?_, ho⟩
    · unfold Rest at e5 ⊢; rw [ev.1, ev.2.1] at e5; exact e5
    · rw [q1, q2, e2, e4, M.1]; rfl
    · rw [q1, q2, ← er] at *; exact hr

end E2E.TR
