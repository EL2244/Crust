import ExactSeeds.Joined.Proof.BesideDefs
import ExactSeeds.Joined.Proof.SignsRealRounds
/-! # The batch beside corrupt preparers on the real engine: the acts, and a round of messages -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Aside
open Classical Finset Function Common Setup OnEngine
open Shares (Engine)
open SeedEngine.Setting (Call Hash Plan Live Program)
open SeedEngine.Proof.Honest
open SeedEngine.Proof.Game (Tb Grown)
open Prep.Design (program)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {x : J.Session} {ν : J.E.H → J.E.Dg} {src : (s : J.E.S) → J.E.Car s → J.E.Dg × J.E.Out s}
  {lead : J.E.H} {k k' : ℕ} {hid : J.E.Table} {u : Top J} {T₀ : Tb J.E} {v : J.E.View} {e : J.E.Replies} {α β : Type}
  {st : J.State} {j : G.H} {rid : J.E.Dg}

theorem law_hashing (q : Prog J.E.Hash (Hash.Ans J.E) α) (u : Top J) : lawWith (OnEngine.top H C a s streams) (Setup.hashing q) u =
    (lawWith (orc J.E) q u.2.2.2).map fun r => (r.1, u.1, u.2.1, u.2.2.1, r.2) := by
  induction q generalizing u with
  | ret y => exact (PMF.pure_map (fun r : α × Tb J.E => (r.1, u.1, u.2.1, u.2.2.1, r.2)) (y, u.2.2.2)).symm
  | draw l f ih => exact (congrArg l.bind (funext fun b => ih b u)).trans (PMF.map_bind ..).symm
  | ask z f ih =>
    refine (lawWith_seq _ (call (R := J.Answers) (.inl (.inl z))) (fun y => Setup.hashing (f y)) u).trans ?_
    show _ = ((orc J.E z u.2.2.2).bind _).map _
    rw [law_hash, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 _)
theorem live_eq (l : J.E.H) : live ⟨program x.y, ν, src⟩ v = (plan x ν src lead).live ν l v := by
  unfold live Plan.live
  congr 1
theorem each_here {p : J.E.Plan} (f : G.H → J.Caller β) (A : G.H → J.Party × Loc J.E → Prop)
    (B : G.H → β → J.Party × Loc J.E → Tb J.E → Prop)
    (mono : ∀ j b l T T', SeedEngine.Proof.Game.Grows T T' → B j b l T → B j b l T')
    (step : ∀ j u, Glob p hid T₀ u.2.2 → A j (here u j) → ∀ r ∈ (lawWith (OnEngine.top H C a s streams) (f j) u).support,
      Glob p hid u.2.2.2 r.2.2.2 ∧ B j r.1 (here r.2 j) r.2.2.2.2 ∧ ∀ l ≠ j, here r.2 l = here u l)
    (hs : Glob p hid T₀ u.2.2) (hA : ∀ j, A j (here u j)) : ∀ r ∈ (lawWith (OnEngine.top H C a s streams) (each Γ.N f) u).support,
      Glob p hid T₀ r.2.2.2 ∧ ∀ j, B j (r.1 j) (here r.2 j) r.2.2.2.2 :=
  each_support _ (fun u => Glob p hid T₀ u.2.2) (fun j u => A j (here u j)) (fun j b u => B j b (here u j) u.2.2.2)
    (fun j u hs ha r hr => by
      obtain ⟨g, b, k⟩ := step j u hs ha r hr
      refine ⟨⟨g.hid, g.known, g.store, hs.keeps.trans g.keeps⟩, b, fun l ne => ?_⟩
      rw [k l ne]
      exact ⟨id, fun _ => mono _ _ _ _ _ g.keeps.1⟩) hs hA

/-- The party waits on its one batch, which has the name `rid`. -/
def Holding (rid : J.E.Dg) (q : J.Party) : Prop := ∃ B, q.books = [B] ∧ B.run = 1 ∧ B.rid = rid ∧ q.mind.joined 0 = some true
theorem Holding.waits {q : J.Party} (h : Holding rid q) : Waits q := h.imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩
theorem host_starts (F : x.Lays ∅ k) (hj : j ∈ J.preparers x.y) (hc : j ∉ C) (once : x.y.Ok) {name}
    (order : J.order name = some x.y) (online : J.online name = if Γ.fixed then some x.O else none)
    (books : (st.party j).books = []) (salts : (st.party j).salts = 1) (joined : (st.party j).mind.joined 0 = none) :
    ∃ K, host H C a s streams (.inr (.start j name)) st = engine (.start (J.holder j) name ()) >>= K ∧
      ∀ rid macs, ∃ q, K (some (rid, macs)) = pure (.named rid macs, st.put j q) ∧ Holding rid q := by
  have req : J.request name (st.party j).books.length (byName (st.party j).books) = some (batchOf x) := by
    simp only [request, order, books, online, batchOf, F.attempts.1, List.length_nil, Option.bind_eq_bind, Option.bind_some]
    generalize List.range k = l
    have : (l.map fun i => (((0, i), (0, i)) : Name × Name)).mapM (fun p => do
        pure (← (if p.1.1 = 0 then some (0, p.1.2) else (·, p.1.2) <$> byName ([] : List J.Book) (x.y.source p.1.1)),
          ← (if p.2.1 = 0 then some (0, p.2.2) else (·, p.2.2) <$> byName ([] : List J.Book) (x.y.source p.2.1)))) =
        some (l.map fun i => (((0, i), (0, i)) : Name × Name)) := by
      induction l with
      | nil => rfl
      | cons i l ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
    erw [this]
    rfl
  have len : (st.party j).mem.reqs.length = (st.party j).books.length := List.length_map _
  have may : j ∉ C ∧ Protocol.MayJoin Γ (alone ((st.party j).mem.reqs ++ [batchOf x]) (st.party j).mind) j
      (st.party j).mem.reqs.length (batchOf x) := by
    rw [len, books]
    refine ⟨hc, hj, F.sets.1, joined, ?_, fun i => ⟨once.once i, fun y hy => ?_⟩⟩
    · unfold batchOf
      split_ifs
      exacts [⟨x.O, rfl, F.sets.2.1, F.sets.2.2.1⟩, rfl]
    · have := F.attempts.2
      cases i <;> simp only [Protocol.partsOf, batchOf, F.attempts.1, List.map_map, List.mem_map, List.mem_range, List.not_mem_nil] at hy
      all_goals
        obtain ⟨i, hi, rfl⟩ := hy
        simp only [Function.comp, List.length_nil, if_true, Protocol.newOf, batchOf]
        omega
  simp only [host, req, Option.elim_some]
  rw [← len, rules_join, if_pos may, pure_bind]
  refine ⟨_, rfl, fun rid macs => ⟨_, rfl, ⟨name, (st.party j).salts, rid, batchOf x, none⟩, by simp [books], salts, rfl, ?_⟩⟩
  simp [ExactSeeds.Proof.joinAt, len, books]
theorem host_verdicts (w : Holding rid (st.party j)) (y) : ∃ K : Option J.E.Result → J.Code (J.Answer × J.State),
    host H C a s streams (.inr (.verdict j 0 y)) st =
      (engine (.verdict (J.holder j) 1 y) >>= fun _ => engine (.result (J.holder j) 1) >>= K) ∧
    ∀ out, ∃ o q B, K out = pure (o, st.put j q) ∧ q.books = [B] ∧ B.rid = rid ∧ B.out = out := by
  obtain ⟨B, e, run, name, joined⟩ := w
  rw [← run]
  simp only [host, if_pos joined, e, List.getElem?_cons_zero, Option.elim_some]
  exact ⟨_, rfl, fun out => ⟨_, _, { B with out := out }, ends_eq out joined (by rw [e]; rfl), by simp [e], name, rfl⟩⟩

/-- The premises on the set-up and the session, with the facts on the program. -/
structure Meets (x : J.Session) (A : Mat) (C : Finset G.H) (k k' : ℕ) : Prop where
  setup : J.Fits A C k'
  session : x.Lays ∅ k
  shape : (program x.y).Shape J.X
  separates : (program x.y).Separates
  targets : (program x.y).targets = (program x.y).preparers
/-- The messages by holder of the engine. -/
def byHolder (o : G.H → J.E.Sent) (l : J.E.H) : J.E.Sent := o (J.holder.symm l)
theorem byHolder_holder {o : G.H → J.E.Sent} (j : G.H) : byHolder o (J.holder j) = o j := by rw [byHolder, Equiv.symm_apply_apply]
variable {A : Mat} (M : Meets x A C k k') {o : G.H → J.E.Sent}
include M
theorem Meets.target : J.holder j ∈ (program x.y).targets ↔ j ∈ J.preparers x.y := by rw [M.targets, mem_prep]
theorem Meets.corrupt : J.holder j ∈ J.E.corrupt ↔ j ∈ C := by rw [M.setup.sets.2.1]; simp
theorem Meets.honest : (plan x ν src lead).Honest (J.holder j) ↔ j ∈ J.preparers x.y \ C :=
  (and_congr M.target M.corrupt.not).trans mem_sdiff.symm
theorem Meets.sums : sums (plan x ν src lead) v e (byHolder o) = ∑ j, (o j).msg := by
  have (y : J.E.Spot) : ∑ l, (byHolder o l).msg y = (∑ j, (o j).msg) y := by
    rw [Finset.sum_apply, ← J.holder.sum_comp]; simp only [byHolder_holder]
  funext y
  cases y <;> try exact this _
  rename_i z
  refine Eq.trans ?_ (this _)
  show (if _ then _ else _) = _
  split_ifs
  · rfl
  · rw [show (plan x ν src lead).prog.bundle z = none from M.session.unpacked z]; rfl

variable (C x ν src lead hid v e o rid) in
/-- All honest preparers wait on their batch, and all preparers have sent on the view. -/
def Spoke (u : Top J) : Prop :=
  (∀ j ∈ J.preparers x.y \ C, Holding rid (u.1.party j)) ∧ Ready J.X (plan x ν src lead) hid ν v e (byHolder o) u.2.2

/-- All preparers send on the view `v`. -/
theorem sendAll_support (y : G.H → J.Ask) (B : G.H → Loc J.E → Prop)
    (step : ∀ j ∈ J.preparers x.y \ C, ∀ u : Top J, Glob (plan x ν src lead) hid T₀ u.2.2 → Holding rid (u.1.party j) →
      B j (loc u.2.2.1 (J.holder j)) → ∃ (c : J.E.Call) (K : Call.Ans J.E c → _),
        host H C a s streams (.inr (y j)) u.1 = engine c >>= K ∧
        ∀ z ∈ (lawWith (orc J.E) (SeedEngine.Setting.engine J.X c u.2.2.1) u.2.2.2).support, ∃ w jn,
          ∃ r ∈ (lawWith (orc J.E) (Live.send J.X { (plan x ν src lead).live ν (J.holder j) v with sent := w } (u.2.2.1.table (program x.y))
            (J.holder j) ()) u.2.2.2).support, (r.1.1 ≠ .stop → K z.1.1 = pure (.batch r.1.1, u.1)) ∧
            z.1.2 = { u.2.2.1 with runs := SeedEngine.Setting.put u.2.2.1.runs (J.holder j) 1 (.live r.1.2), joined := jn } ∧ z.2 = r.2)
    (hs : Glob (plan x ν src lead) hid T₀ u.2.2)
    (hB : ∀ j ∈ J.preparers x.y \ C, Holding rid (u.1.party j) ∧ B j (loc u.2.2.1 (J.holder j))) :
    ∀ r ∈ (lawWith (OnEngine.top H C a s streams) (x.sendAll C ⟨program x.y, ν, src⟩ v y) u).support,
      Glob (plan x ν src lead) hid T₀ r.2.2.2 ∧ Spoke C x ν src lead hid v e rid r.1 r.2 := by
  intro r hr
  obtain ⟨g, b⟩ := each_here (p := plan x ν src lead) (hid := hid) (T₀ := T₀) _
    (fun j l => j ∈ J.preparers x.y \ C → Holding rid l.1 ∧ B j l.2)
    (fun j b l T => Said J.X (plan x ν src lead) hid ν v e T (J.holder j) b ∧ (j ∈ J.preparers x.y \ C → Holding rid l.1 ∧
      Keeping (plan x ν src lead) ν v (J.holder j) b (l.2.2.2 1)))
    (fun j b l T T' g ⟨sd, kp⟩ => ⟨by
      unfold Said at sd ⊢
      split_ifs at sd ⊢
      · exact sd.imp fun z k => ⟨k.1, fun a b => (k.2 a b).imp fun _ w => w.mono g⟩
      all_goals exact sd, kp⟩)
    (fun j u hs ha r hr => by
      split_ifs at hr with hj hc
      · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
        rw [law_hashing, PMF.mem_support_map_iff] at hz
        obtain ⟨z, hz, rfl⟩ := hz
        rw [live_eq (lead := lead) (J.holder j), show x.table = tab (plan x ν src lead) hid (J.holder j) from
          (if_pos (M.corrupt.2 hc)).symm] at hz
        obtain ⟨k, sd, -⟩ := said_of_send (a := e) (M.target.2 hj) 0 z hz
        exact ⟨⟨hs.hid, hs.known, hs.store, k⟩, ⟨sd, fun c => absurd hc (mem_sdiff.1 c).2⟩, fun _ _ => rfl⟩
      · obtain ⟨w, hb⟩ := ha (mem_sdiff.2 ⟨hj, hc⟩)
        obtain ⟨c, K, eq, h⟩ := step j (mem_sdiff.2 ⟨hj, hc⟩) u hs w hb
        obtain ⟨r, hr', rfl⟩ := mem_lawWith_map.1 hr
        obtain ⟨z, hz, y, hy, rfl⟩ := put_engine eq hr'
        obtain ⟨w', jn, r', hr', eK, e₁, e₂⟩ := h z hz
        rw [hs.table, ← show tab (plan x ν src lead) hid (J.holder j) = _ from if_neg (mt M.corrupt.1 hc)] at hr'
        obtain ⟨k, sd, kp⟩ := said_of_send (a := e) (M.target.2 hj) w' r' hr'
        have ne : r'.1.1 ≠ .stop := by
          unfold Said at sd
          rw [if_pos (show J.holder j ∈ (plan x ν src lead).prog.targets from M.target.2 hj)] at sd
          split_ifs at sd
          · obtain ⟨_, c, -⟩ := sd; rw [c]; nofun
          · rw [sd]; nofun
        rw [eK ne] at hy
        obtain rfl := mem_lawWith_pure.1 hy
        dsimp only
        rw [e₁, e₂]
        refine ⟨⟨hs.hid, hs.known, hs.store, k⟩, ⟨sd, fun _ => ⟨w, ?_⟩⟩, fun l ne => here_ne' ne fun i ne => ?_⟩
        · simpa only [here, loc, put_self, Answer.engine] using kp
        · exact Prod.ext rfl (Prod.ext rfl (put_ne _ ne _ _))
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨hs.now, ⟨(if_neg (mt M.target.1 hj)).mpr rfl, fun c => absurd (mem_sdiff.1 c).1 hj⟩, fun _ _ => rfl⟩) hs hB r hr
  refine ⟨g, fun j hj => ((b j).2 hj).1, fun l => ?_⟩
  obtain ⟨j, rfl⟩ := J.holder.surjective l
  rw [byHolder_holder]
  exact ⟨(b j).1, fun c => ((b j).2 (M.honest.1 c)).2⟩
end ExactSeeds.Joined.Proof.Aside
