import Sylvanite.Proof.Math.Passwords.RaidClashInv
import Sylvanite.Proof.Math.Passwords.LawsMore
import Sylvanite.Proof.Math.Passwords.BridgeCostRun
/-! Clashes in the logs are rare, and honest records open without one. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model Sylvanite.Comp Clash
open Harden (Par Setting Bounded)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {L : Loss} {a c qH q : ℕ} {A : Adv M Leak Op Op.Ans α} {b : Bool} {u : M.E ⊕ Bytes → ℕ}

theorem Clash.before_logs (sy x s f) (a : Aux) :
    (before shape π sy x s f a).hlog = a.hlog ∧ (before shape π sy x s f a).plog = a.plog := by
  have e : ∀ k t, (exposeAt π sy f k t a).hlog = a.hlog ∧ (exposeAt π sy f k t a).plog = a.plog := fun k t => by
    unfold exposeAt; split
    · dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  cases x <;> dsimp only [before]
  case steal i => cases s.made[i]? <;> dsimp only [Option.elim] <;> (try split_ifs) <;> first | exact ⟨rfl, rfl⟩ | exact e ..
  any_goals exact ⟨rfl, rfl⟩
  all_goals
    split
    · split_ifs <;> first | exact ⟨rfl, rfl⟩ | exact e ..
    · exact ⟨rfl, rfl⟩

theorem Clash.after_logs (sy x old new) (s : TS ef ob blank X) :
    (after ef ob blank X π sy x old new s).2.2.2.hlog = s.2.2.2.hlog ∧
      (after ef ob blank X π sy x old new s).2.2.2.plog = s.2.2.2.plog := by
  unfold after guessAt
  split
  any_goals split
  any_goals dsimp only
  any_goals split_ifs
  all_goals exact ⟨rfl, rfl⟩

/-- A property of the site, the functionality's lists and the logs holds at the end of the raid if it holds at
the start, does not depend on the corrupt keys, and is kept by the parties' part of each step. -/
theorem Clash.tstep_keeps (ω) {I : Site ℕ St' ℕ → V → List (Bytes × Block) → List (Point × Bytes) → Prop}
    (ht : ∀ s v h p c, I s v h p → I { s with corrupt := c } v h p)
    (hs : ∀ x s (t : TS ef ob blank X), I s (V.of t.2.2.1) t.2.2.2.hlog t.2.2.2.plog →
      Sω ω (fun o => I o.1.2 (V.of o.2.2.2.1) o.2.2.2.2.hlog o.2.2.2.2.plog)
        ((Site.step shape rates b x s).sim (tcall ef ob blank hard S X ver π false) t))
    (h₀ : I {} (V.of {}) [] []) :
    ∀ o ∈ (ef.ev blank ω (via (realEnv ef ob blank hard) (top ef ob blank hard S X ver shape rates π false b A))).support,
      I o.2.1 (V.of o.2.2.2.2.1) o.2.aux.hlog o.2.aux.plog := fun o ho => by
  refine (Sω.sound hard ω (SP.sim (fit := fun _ _ => True) (fun s : GS ef ob blank X =>
    I s.1 (V.of s.2.2.2.1) s.aux.hlog s.aux.plog) ?_ (.of_cost (Cost.zero A)) h₀) o ho).2
  rintro (x | x | x) ⟨s, l, t, f, a⟩ h
  · refine (simA_view X π ω false (.inl x) t (f, a)).map (fun o e => ⟨trivial, ?_⟩) le_rfl
    change I _ (V.of o.2.2.1) o.2.2.2.hlog o.2.2.2.plog
    rw [e.1, e.2.1, e.2.2]
    exact ht _ _ _ _ _ h
  · have bl := before_logs (shape := shape) (π := π) false x s f a
    refine (hs x s (l, t, f, before shape π false x s f a) (by rw [bl.1, bl.2]; exact h)).bind fun o e => ?_
    have al := after_logs (π := π) false x s o.1.2 o.2
    rw [← al.1, ← al.2, ← after_fn π false x s o.1.2 o.2] at e
    refine SP.map (m := 0) (P := fun z => I z.1 (V.of z.2.2.2.1) z.aux.hlog z.aux.plog) ?_ (fun z e => ⟨trivial, e⟩) le_rfl
    unfold drawn
    split
    · exact (ask_ω ω _).map (fun _ _ => e) le_rfl
    · exact e
  · exact ⟨trivial, h⟩

theorem logs_hold (ω) : ∀ o ∈ (ef.ev blank ω (via (realEnv ef ob blank hard)
    (top ef ob blank hard S X ver shape rates π false b A))).support, Logged ω ob o.2.aux :=
  tstep_keeps ω (I := fun _ _ h p => (∀ u ∈ h, u.2 = ω (.inl (.inl u.1))) ∧ ∀ u ∈ p, u.2 = ob (ω (.inl (.inr u.1))))
    (fun _ _ _ _ _ h => h) (fun _ _ t h => (SP.sim (fit := fun _ _ => True) (fun t : TS ef ob blank X => Logged ω ob t.2.2.2)
      (fun q t h => (tcall_tr (fun _ => True) hard ver S X π ω q t).mono fun _ e => ⟨trivial, e.2.2 h⟩)
      (.of_cost (Cost.zero _)) h).mono fun _ e => e.2) (by simp)

/-- Without a clash the invariant holds, for the strings of the log. -/
theorem inv_holds [Ver shape ver] (ω) : ∀ o ∈ (ef.ev blank ω (via (realEnv ef ob blank hard)
    (top ef ob blank hard S X ver shape rates π false b A))).support, ¬ o.2.aux.Clash →
    Inv (fun b => ∃ r, (domain ++ b, r) ∈ o.2.aux.hlog) (fω ω) (Fω ω ob) hard shape o.2.1 (V.of o.2.2.2.2.1) := by
  intro o ho nc
  set N : Bytes → Prop := fun b => ∃ r, (domain ++ b, r) ∈ o.2.aux.hlog
  have ap : Apart N (fω ω) := fun x y ⟨r, hx⟩ ⟨r', hy⟩ e => by_contra fun ne =>
    nc (.inl ⟨_, hx, _, hy, fun e => ne (List.append_cancel_left e), by
      rw [(logs_hold ω o ho).1 _ hx, (logs_hold ω o ho).1 _ hy]; exact e⟩)
  refine (tstep_keeps ω (I := fun s v h _ => Inv N (fω ω) (Fω ω ob) hard shape s v ∨
    ∃ b r, (domain ++ b, r) ∈ h ∧ ¬ N b) (fun _ _ _ _ _ h => h.imp_left fun h =>
      ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩) (fun x s t h => Along.esc (fun t : TS ef ob blank X => V.of t.2.2.1)
      (fun t => Out N t.2.2.2) (fun q t => (tcall_tr N hard ver S X π ω q t).mono fun _ e =>
        ⟨e.1, fun ⟨b, r, m, n⟩ => ⟨b, r, e.2.1 m, n⟩⟩) (h.imp_left fun h => step_along ap h b x))
    (.inl ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, rfl⟩) o ho).resolve_right
    fun ⟨b, r, m, n⟩ => n ⟨r, m⟩

theorem failed_clash [Ver shape ver] (_ : S.nOut = 1) : Pr (runReal ef ob blank hard (top ef ob blank hard S X ver shape rates π false b A))
    (fun o => o.2.1.failed ∧ ¬ o.2.aux.Clash) = 0 :=
  le_antisymm (transfer₀ fun ω => (pr_eq_zero fun o ho e => by
    have := (inv_holds ω o ho e.2).fine; simp [this] at e).le) zero_le

section
variable {P β γ : Type} {RP : P → Type} [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]

/-- If on `E` the later reads `k` are sure to end in `G`, then `E` is no more likely than `G`. -/
theorem pr_le_after {d : (ef.model blank).Adv P RP β} {E : β → Prop} {k : β → (ef.model blank).Adv P RP γ} {G : γ → Prop}
    (h : ∀ ω, ∀ o ∈ (ef.ev blank ω d).support, E o → ∀ t, ∃ z, G z ∧ (k o).run (ef.stepAt blank ω) t = PMF.pure (z, t)) :
    Pr (runP _ d) E ≤ Pr (runP _ (d >>= k)) G := by
  rw [← add_zero (Pr (runP _ (_ >>= _)) _)]
  refine transfer₁ fun ω => ?_
  replace h := h ω
  simp only [Effect.ev, PMF.mem_support_map_iff] at h
  simp only [add_zero, Effect.ev, Privacy.Pr_map, Comp.run_bind]
  rw [pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun o ho => ?_
  split_ifs with e
  · obtain ⟨z, g, r⟩ := h _ ⟨o, ho, rfl⟩ e o.2
    rw [r, Privacy.Pr_pure, if_pos g]
  · exact zero_le

omit [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)] in
theorem run_read (ω : Fns O RP) (x : Pw.X) (t) :
    (alone (hon (Comp.ask (R := RX O) x)) : (ef.model blank).Adv P RP _).run (ef.stepAt blank ω) t =
      PMF.pure (ω (.inl x), t) := by
  change PMF.bind (PMF.pure (ω (.inl x), t)) (fun o => PMF.pure o) = _
  simp

open Classical in
/-- The result names two members that collide. -/
theorem coll_pair {T : Type} [Nonempty T] {ι : T → Pw.X} {g : ∀ s, RX O (ι s) → Bytes} {loss}
    (h : Coll (ef.model blank) ι g loss) {d : (ef.model blank).Adv P RP β} {n} (hd : Hashes d n)
    (l : β → List (T × Bytes)) (hl : ∀ ω, ∀ o ∈ (ef.ev blank ω d).support, ∀ u ∈ l o, u.2 = g u.1 (ω (.inl (ι u.1)))) :
    Pr (runP _ d) (fun o => ∃ u ∈ l o, ∃ v ∈ l o, u.1 ≠ v.1 ∧ u.2 = v.2) ≤ loss (n + 2) := by
  let pick (o : β) : List T := if e : ∃ u ∈ l o, ∃ v ∈ l o, u.1 ≠ v.1 ∧ u.2 = v.2 then
    [e.choose.1, e.choose_spec.2.choose.1] else []
  refine le_trans ?_ (h.listP (n := 2) (ef.pointwise blank) (c := (fun o => (o, pick o)) <$> d) (hd.map _))
  rw [bind_map_left]
  refine pr_le_after fun ω o ho e t => ?_
  obtain ⟨m, m', ne, eq⟩ := And.intro e.choose_spec.1 e.choose_spec.2.choose_spec
  obtain ⟨x, y, hp, ne, eq⟩ : ∃ x y, pick o = [x, y] ∧ x ≠ y ∧ g x (ω (.inl (ι x))) = g y (ω (.inl (ι y))) :=
    ⟨_, _, dif_pos e, ne, (hl ω o ho _ m).symm.trans (eq.trans (hl ω o ho _ m'))⟩
  refine ⟨((o, pick o), [g x (ω (.inl (ι x))), g y (ω (.inl (ι y)))]), ⟨by simp [hp], ?_⟩, ?_⟩
  · rw [hp]; exact ⟨_, .head _, _, .tail _ (.head _), ne, eq⟩
  · simp [hp, List.mapM_cons, run_read]
end

theorem clash_le (h : Setting ef ob blank S X L a c u) {lP} (hP : CollP (ef.model blank) ob lP) (hA : Bounded A qH q u) :
    Pr (runReal ef ob blank hard (top ef ob blank hard S X ver shape rates π false b A)) (fun o => o.2.aux.Clash) ≤
      L.coll (rtotal a c qH q) + lP (rtotal a c qH q) + L.search (rtotal a c qH q) (1 / 2 ^ num(digestBits)) := by
  classical
  set d := via (realEnv ef ob blank hard) (top ef ob blank hard S X ver shape rates π false b A).prune
  have hd : Hashes d (rtotal a c qH q - 2) := by
    refine Cost.mono (Cost.subst ?_ (top_cost hard S ver shape rates π h.cost hA false b 1 3).prune) ?_
    · rintro (x | x | x)
      · exact (Cost.ask _).mono (by simp [wt])
      · exact Cost.query' (n := 2) (fun _ => Cost.query' (n := 1) (fun _ => Cost.ask _) le_rfl) le_rfl
      · exact (Cost.ask _).mono (Nat.zero_le _)
    · unfold rtotal; apply Nat.le_sub_of_add_le; nlinarith
  have t2 : rtotal a c qH q - 2 + 2 = rtotal a c qH q := Nat.sub_add_cancel (by unfold rtotal; nlinarith)
  have lg : ∀ ω, ∀ o ∈ (ef.ev blank ω d).support, Logged ω ob o.2.aux := fun ω o ho =>
    logs_hold ω o (by rwa [Effect.ev, via, ← run_subst_prune])
  rw [runReal, via, ← runP_subst_prune]
  refine (Privacy.Pr_or _ _ _).trans ?_
  rw [add_assoc]
  refine add_le_add ?_ ((Privacy.Pr_or _ _ _).trans (add_le_add ?_ ?_))
  · refine le_trans (Privacy.Pr_mono _ fun o _ ⟨x, m, y, m', e⟩ => ?_) (t2 ▸ coll_pair h.laws.collH hd
      (fun o => o.2.aux.hlog.map (Prod.map id (first num(digestBytes)))) fun ω o ho x m => ?_)
    · exact ⟨_, List.mem_map_of_mem m, _, List.mem_map_of_mem m', e⟩
    · obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
      exact congrArg (first num(digestBytes)) ((lg ω o ho).1 y m')
  · have : Nonempty Point := ⟨(.own 0, [], [])⟩
    exact t2 ▸ coll_pair hP hd (fun o => o.2.aux.plog) fun ω o ho => (lg ω o ho).2
  · let pick (o : α × GS ef ob blank X) : Bytes :=
      if e : ∃ u ∈ o.2.aux.hlog, first num(digestBytes) u.2 = List.replicate num(digestBytes) 0 then e.choose.1 else []
    refine le_trans ?_ (h.laws.search (fun _ r => first num(digestBytes) r = List.replicate num(digestBytes) 0) _
      (fun _ => pr_first (n := num(digestBytes)) (by norm_num) _) (pick <$> d) _ ((hd.mono (Nat.sub_le ..)).map _))
    rw [bind_map_left]
    refine pr_le_after fun ω o ho e t => ⟨(pick o, ω (.inl (.inl (pick o)))), ?_, ?_⟩
    · rw [show pick o = _ from dif_pos e]
      exact (lg ω o ho).1 _ e.choose_spec.1 ▸ e.choose_spec.2
    · rw [Comp.run_bind, blk]; erw [run_read]; rw [PMF.pure_bind]; rfl

end Sylvanite.Pw.Raid
