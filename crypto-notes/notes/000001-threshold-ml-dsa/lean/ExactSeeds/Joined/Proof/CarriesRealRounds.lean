import ExactSeeds.Joined.Proof.CarriesRealHost
/-! # The rounds and the Verdict of a batch of the honest coordinator on the real engine -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.View
open Classical Finset Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (Call Hash Live Run Program advance)
open SeedEngine.Proof.Honest
open SeedEngine.Proof.Game (Tb Grown grows_update)
open Prep.Design (program)
open OnEngine (Top put put_engine put_pure mem_engine law_hash put_party no_target sent sent_holder mem_prep)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {x : J.Session} {A : Mat} {k' b : ℕ} {c : Extra J} {hid : J.E.Table} {u : Top J}
  {T₀ : Tb J.E} {v : J.E.View} {e : J.E.Replies} {o : G.H → J.Answer} {w : G.H → J.Party × ℕ}

variable (w) in
/-- The memory of a party and the count of its salts are those in `w`. -/
def Same (j : G.H) (l : Here J) : Prop := l.1 = (w j).1 ∧ l.2.1.1 = (w j).2
variable (x c hid v e o w) in
/-- All preparers have sent on the view. -/
def Sent (u : Top J) : Prop := (∀ j ∈ J.preparers x.y, Same w j (here u j)) ∧ Ready J.X (c.plan x) hid c.ν v e (sent o) u.2.2
variable (x c hid v w b) in
/-- The party has passed on the view, and keeps its outputs. -/
def Done (j : G.H) (l : Here J) : Prop :=
  let out := ((c.plan x).live c.ν (J.holder j) v).result (hid.mix x.table) (J.holder j)
  (∃ B, (w j).1.books[b]? = some B ∧ l.1.books = (w j).1.books.set b { B with out := some out }) ∧ l.1.salts = (w j).1.salts ∧
    l.2.1.1 = (w j).2 ∧ l.2.2 v.now = out.held
/-- The entries for names are `N`. An entry of the chain has the digest that `d` holds, or the one of this batch. -/
def Marks (d : ℕ → Option J.E.Dg) (N : J.E.Name → Option J.E.Dg) (n : ℕ) (T : Tb J.E) : Prop :=
  (∀ y, T (.name y) = N y) ∧ ∃ f : ℕ → J.E.Dg, ∀ r g e, T (.chain r g e) ≠ none → some g = d r ∨ (r ≤ n ∧ g = f r)
theorem Marks.keeps {d N n} {T T' : Tb J.E} (m : Marks d N n T) (k : Keeps T T') : Marks d N n T' :=
  ⟨fun y => (k.2 (.name y) trivial).trans (m.1 y), m.2.imp fun _ h r g e c => h r g e (k.2 (.chain r g e) trivial ▸ c)⟩

variable (M : Met x A C k') (W : ∀ j ∈ J.preparers x.y, Waits b c.run (w j).1)
include M W
/-- All preparers take a step that ends with their message on a view, which `Q` fixes. -/
theorem sends_all (y : G.H → J.Ask) (B : G.H → Loc J.E → Prop) (Q : J.E.View → Tb J.E → Prop)
    (mono : ∀ v T T', SeedEngine.Proof.Game.Grows T T' → Q v T → Q v T') (one : ∀ v v' T, Q v T → Q v' T → v = v')
    (step : ∀ j ∈ J.preparers x.y, ∀ u : Top J, Glob (c.plan x) hid T₀ u.2.2 → Waits b c.run (u.1.party j) →
      B j (loc u.2.2.1 (J.holder j)) → ∃ (d : J.E.Call) (K : Call.Ans J.E d → _),
        host H C a s streams (.inr (y j)) u.1 = engine d >>= K ∧
        ∀ z ∈ (lawWith (orc J.E) (SeedEngine.Setting.engine J.X d u.2.2.1) u.2.2.2).support, ∃ v T w jn, Keeps u.2.2.2 T ∧ Q v T ∧
          ∃ r ∈ (lawWith (orc J.E) (Live.send J.X { (c.plan x).live c.ν (J.holder j) v with sent := w } (u.2.2.1.table (program x.y))
            (J.holder j) ()) T).support, (r.1.1 ≠ .stop → K z.1.1 = pure (.batch r.1.1, u.1)) ∧
            z.1.2 = { u.2.2.1 with runs := SeedEngine.Setting.put u.2.2.1.runs (J.holder j) c.run (.live r.1.2), joined := jn } ∧
            z.2 = r.2)
    (hs : Glob (c.plan x) hid T₀ u.2.2) (hB : ∀ j ∈ J.preparers x.y, Same w j (here u j) ∧ B j (loc u.2.2.1 (J.holder j))) :
    ∀ r ∈ (lawWith (OnEngine.top H C a s streams) (toAll (J.preparers x.y) y) u).support,
      Glob (c.plan x) hid T₀ r.2.2.2 ∧ ∃ v, Q v r.2.2.2.2 ∧ Sent x c hid v e r.1 w r.2 := by
  intro r hr
  obtain ⟨g, b⟩ := toAll_each _ y (fun u => Glob (c.plan x) hid T₀ u.2.2) (fun j l => Same w j l ∧ B j l.2.1)
    (fun j b l T => Same w j l ∧ ∃ v, Q v T ∧ Said J.X (c.plan x) hid c.ν v e T (J.holder j) b.engine ∧
      Keeping (c.plan x) c.ν v (J.holder j) b.engine (l.2.1.2.2 c.run))
    (fun j b l T T' g ⟨w, v, q, sd, kp⟩ => ⟨w, v, mono _ _ _ g q, by
      unfold Said at sd ⊢
      split_ifs at sd ⊢
      · exact sd.imp fun z k => ⟨k.1, fun a b => (k.2 a b).imp fun _ w => w.mono g⟩
      all_goals exact sd, kp⟩)
    (fun j hj u hs ⟨sm, hb⟩ r hr => by
      obtain ⟨d, K, eq, h⟩ := step j hj u hs (by have := W j hj; rwa [← sm.1] at this) hb
      obtain ⟨z, hz, y, hy, rfl⟩ := put_engine eq hr
      obtain ⟨v, T, w', jn, kT, q, r', hr', eK, e₁, e₂⟩ := h z hz
      rw [hs.table, ← show tab (c.plan x) hid (J.holder j) = _ from if_neg (M.free hj)] at hr'
      obtain ⟨k, sd, kp⟩ := said_of_send (a := e) (M.target.2 hj) w' r' hr'
      have ne : r'.1.1 ≠ .stop := by
        unfold Said at sd
        rw [if_pos (show J.holder j ∈ (c.plan x).prog.targets from M.target.2 hj)] at sd
        split_ifs at sd
        · obtain ⟨_, c, -⟩ := sd; rw [c]; nofun
        · rw [sd]; nofun
      rw [eK ne] at hy
      obtain rfl := mem_lawWith_pure.1 hy
      dsimp only
      rw [e₁, e₂]
      refine ⟨⟨hs.hid, hs.known, hs.store, hs.keeps.trans (kT.trans k)⟩, (kT.trans k).1, ⟨sm, v, mono _ _ _ k.1 q, sd, ?_⟩,
        fun l ne => here_ne' ne fun i ne => ⟨?_, rfl⟩⟩
      · simpa only [here, loc, put_self, Answer.engine] using kp
      · exact Prod.ext rfl (Prod.ext rfl (put_ne _ ne _ _))) hs hB r hr
  obtain ⟨j₀, h₀⟩ : (J.preparers x.y).Nonempty := by
    obtain ⟨l, hl⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) M.shape.preparers.2)
    exact ⟨J.holder.symm l, mem_prep.2 (by simpa using hl)⟩
  obtain ⟨-, v, q, -⟩ := (b j₀).1 h₀
  refine ⟨g, v, q, fun j hj => ((b j).1 hj).1, fun l => ?_⟩
  obtain ⟨j, rfl⟩ := J.holder.surjective l
  rw [sent_holder]
  by_cases hj : j ∈ J.preparers x.y
  · obtain ⟨-, v', q', sd, kp⟩ := (b j).1 hj
    obtain rfl := one _ _ _ q q'
    exact ⟨sd, fun _ => kp⟩
  · rw [(b j).2 hj]
    exact ⟨(if_neg (mt M.target.1 hj)).mpr rfl, fun c => absurd (M.target.1 c.1) hj⟩

variable (S : Shared x c.car c.pts)
include S
/-- At the last view all preparers pass. -/
theorem verdicts (last : v.len = (program x.y).last) (al : Along (c.plan x) hid v e)
    (hs : Glob (c.plan x) hid T₀ u.2.2) (rd : Sent x c hid v e o w u) :
    ∀ r ∈ (lawWith (OnEngine.top H C a s streams) (x.roundsAt b 0 v.len v.now o) u).support, r.1 = v.now ∧
      Glob (c.plan x) hid T₀ r.2.2.2 ∧ ∀ j ∈ J.preparers x.y, Done x b c hid v w j (here r.2 j) := by
  intro r hr
  obtain ⟨r, hr', rfl⟩ := mem_lawWith_map.1 hr
  have good : (program x.y).Good x.y.matching J.X := Prep.Proof.matched _ _ M.setup.design _ _ M.shape M.separates
  have gap := gap_zero M.setup.design M.shape (follows_span (p := c.plan x) M.shape al last)
  have := toAll_each _ _ (fun u => Glob (c.plan x) hid T₀ u.2.2)
    (fun j l => Same w j l ∧ ∃ m, l.2.1.2.2 c.run = .live { (c.plan x).live c.ν (J.holder j) v with sent := m })
    (fun j _ l _ => Done x b c hid v w j l) (fun _ _ _ _ _ _ => id)
    (fun j hj u hs ⟨sm, m, hu⟩ r hr => ?_) hs (fun j hj => ⟨rd.1 j hj, ((rd.2 _).2 ⟨M.target.2 hj, M.free hj⟩).imp fun _ h => h.1⟩) r hr'
  · exact ⟨rfl, this.1, fun j hj => (this.2 j).1 hj⟩
  have e₀ : u.1.party j = (w j).1 := sm.1
  obtain ⟨K, eq, hK⟩ := host_verdict (H := H) (C := C) (a := a) (s := s) (streams := streams) (e₀ ▸ W j hj)
    (∑ i, (o i).engine.toward (J.holder j))
  obtain ⟨z, hz, y, hy, rfl⟩ := put_engine eq hr
  have hu : u.2.2.1.runs (J.holder j) c.run = _ := hu
  have zero := along_verdict (ν := c.ν) (o := sent o) M.setup.design.setting good (M.fits S) al last (fun _ => gap)
    (M.target.2 hj) fun l => by
      have := (rd.2 l).1
      unfold Said at this
      rw [if_neg (show ¬ v.len < (c.plan x).prog.last from last.not_lt)] at this
      split_ifs at this with ht
      · rw [this]; simp only [SeedEngine.Setting.Sent.toward, show J.holder j ∈ (c.plan x).prog.targets from M.target.2 hj, true_and]
      · rw [this, if_neg fun c => ht (M.shape.preparers.1 c.1)]; rfl
  rw [tab_honest (M.free hj), ← hs.table (P := program x.y), ← J.holder.sum_comp] at zero
  simp only [sent_holder] at zero
  simp only [SeedEngine.Setting.engine, hu] at hz
  rw [if_pos ⟨last, fun p c => (nomatch (no_target x.y p).symm.trans c), fun c _ => zero c⟩] at hz
  obtain rfl := mem_lawWith_pure.1 hz
  obtain ⟨z, hz, hy⟩ := mem_engine hy
  obtain rfl := mem_lawWith_pure.1 hz
  simp only [put_self, Run.result] at hy
  obtain ⟨b, q, B, eK, old, books, salts⟩ := hK (some _)
  rw [eK] at hy
  obtain rfl := mem_lawWith_pure.1 hy
  rw [hs.table, e₀] at *
  refine ⟨⟨hs.hid, hs.known, hs.store, hs.keeps⟩, .refl _, ⟨⟨B, old, by simp only [here, put_party]; exact books⟩,
    by simpa only [here, put_party] using salts, sm.2, ?_⟩,
    fun l ne => here_ne ne fun i ne => ⟨Prod.ext rfl (Prod.ext rfl (put_ne _ ne _ _)), update_of_ne ne ..⟩⟩
  simp only [here, update_self]
  exact update_self ..

theorem rounds_le (φ : J.E.Dg × Top J → ℝ≥0∞) (h1 : ∀ r, φ r ≤ 1) {ε κ : ℝ≥0∞} {d N rid}
    (hκ : ∀ r, mean (unif (J.E.Dg × J.E.Coins × J.E.Tail)) (fun y => ind (some y.1 = d r)) ≤ κ)
    (h0 : ∀ (r : J.E.Dg × Top J) (v : J.E.View), v.rid = rid → r.1 = v.now → Glob (c.plan x) hid r.2.2.2.2 r.2.2.2 →
      Marks d N v.len r.2.2.2.2 → (∀ j ∈ J.preparers x.y, Done x b c hid v w j (here r.2 j)) → φ r ≤ ε) (n : ℕ)
    (len : v.len + n = (program x.y).last) (ep : v.rid = rid) (al : Along (c.plan x) hid v e)
    (hs : Glob (c.plan x) hid u.2.2.2 u.2.2) (rd : Sent x c hid v e o w u) (new : Marks d N v.len u.2.2.2)
    (apart : some v.now ≠ d (v.len + 1)) :
    mean (lawWith (OnEngine.top H C a s streams) (x.roundsAt b n v.len v.now o) u) φ ≤
      SeedEngine.Proof.Honest.left (program x.y) v.len + n * κ + ε := by
  induction n generalizing v o e u with
  | zero =>
    refine mean_le _ fun r hr => le_add_left ?_
    obtain ⟨e₁, g, dn⟩ := verdicts M W S len al hs rd r hr
    exact h0 r v ep e₁ g.now (new.keeps g.keeps) dn
  | succ n ih =>
    have lt : v.len < (program x.y).last := by omega
    have ok := M.setup.design.setting
    obtain ⟨z, hz, tz⟩ := rd.2.coins lt
    set m := (program x.y).keep (v.len + 1) (sums (c.plan x) v e (sent o)) with hm
    have adv (l : J.E.H) : advance call J.X (program x.y) l v (sent o l).msg (x.write (v.len + 1) m) =
        call (Hash.chain (v.len + 1) v.now (x.write (v.len + 1) m)) >>= SeedEngine.Proof.Honest.tail (program x.y) l v m :=
      advance_eq (M.read _ _ (Nat.le_add_left ..) lt (keep_keep ..)) (keep_keep ..) fun y a b =>
        lists_stand (p := c.plan x) M.shape hz a b
    obtain ⟨names, f, hf⟩ := new
    have free : u.2.2.2 (.chain (v.len + 1) v.now (x.write (v.len + 1) m)) = none := by_contra fun c =>
      (hf _ _ _ c).elim apart fun c => by omega
    rw [Session.roundsAt, ← M.sums (c := c) (v := v) (e := e), ← hm]
    refine (mean_lawWith_seq _ _ _ _ _).le.trans ?_
    rw [law_hash, mean_map, show orc J.E _ _ = _ from ro_none _ free, mean_map]
    refine le_trans (mean_mono _ (g' := fun b : J.E.Dg × J.E.Coins × J.E.Tail =>
      (ind (Hits (program x.y) (v.len + 1) ((program x.y).coins (v.len + 1) b.2)) +
      SeedEngine.Proof.Honest.left (program x.y) (v.len + 1)) + (ind (some b.1 = d (v.len + 2)) + (n * κ + ε))) fun y₀ hb => ?_) ?_
    swap
    · rw [mean_add, mean_add_const, mean_add_const]
      refine (add_le_add (mean_hits M.shape.fair _) (add_le_add (hκ _) le_rfl)).trans_eq ?_
      push_cast
      ring
    by_cases hit : Hits (program x.y) (v.len + 1) ((program x.y).coins (v.len + 1) y₀.2)
    · rw [ind_pos hit]
      exact (mean_le_one _ h1).trans (le_self_add.trans le_self_add)
    by_cases met : some y₀.1 = d (v.len + 2)
    · rw [ind_pos met]
      exact (mean_le_one _ h1).trans (le_self_add.trans le_add_self)
    rw [ind_neg hit, ind_neg met, zero_add, zero_add, ← add_assoc]
    refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun r hr => ?_)
    set T₁ := update u.2.2.2 (.chain (v.len + 1) v.now (x.write (v.len + 1) m)) (some y₀) with hT
    have g₁ : SeedEngine.Proof.Game.Grows u.2.2.2 T₁ := grows_update fun _ c => by rw [free] at c; cases c
    obtain ⟨g', v', ⟨T', y, gT, hy, ey, gy⟩, rd'⟩ := sends_all (e := more (c.plan x) v e (sent o)) (T₀ := T₁)
      (u := (u.1, u.2.1, u.2.2.1, T₁)) M W _
      (fun j l => Keeping (c.plan x) c.ν v (J.holder j) (sent o (J.holder j)) (l.2.2 c.run))
      (fun v' T => ∃ T' y, SeedEngine.Proof.Game.Grows T₁ T' ∧
        y ∈ (lawWith (orc J.E) (SeedEngine.Proof.Honest.tail (program x.y) c.lead v m y₀) T').support ∧
        y.1 = some v' ∧ SeedEngine.Proof.Game.Grows y.2 T)
      (fun _ _ _ g ⟨T', y, g₁, hy, ey, g₂⟩ => ⟨T', y, g₁, hy, ey, g₂.trans g⟩)
      (fun _ _ T ⟨_, y, _, hy, ey, g⟩ ⟨_, y', _, hy', ey', g'⟩ => by
        have := (replay (tail_noDraw ..) hy g).symm.trans (replay (tail_noDraw ..) hy' g')
        have := (PMF.mem_support_pure_iff _ _).1 (this ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
        exact Option.some.inj (ey.symm.trans ((Prod.mk.inj this).1.trans ey')))
      (fun j hj u' hs' w ⟨w', hu, eu⟩ => by
        obtain ⟨K, eq, hK⟩ := host_round (H := H) (C := C) (a := a) (s := s) (streams := streams) w (x.write (v.len + 1) m)
        refine ⟨_, K, eq, fun z hz => ?_⟩
        have hu' : u'.2.2.1.runs (J.holder j) c.run =
          .live { (c.plan x).live c.ν (J.holder j) v with sent := (sent o (J.holder j)).msg } := eu lt ▸ hu
        simp only [SeedEngine.Setting.engine, hu'] at hz
        rw [if_pos (show ((c.plan x).live c.ν (J.holder j) v).view.len <
          ((c.plan x).live c.ν (J.holder j) v).req.prog.last from lt)] at hz
        obtain ⟨y, hy, hz⟩ := mem_lawWith_seq.1 hz
        have hy : y ∈ (lawWith (orc J.E) (SeedEngine.Proof.Honest.tail (program x.y) c.lead v m y₀) u'.2.2.2).support := by
          rw [SeedEngine.Proof.Honest.tail_eq hit c.lead (J.holder j)]
          have := adv (J.holder j) ▸ (show y ∈ (lawWith (orc J.E) (advance call J.X (program x.y) (J.holder j) v
            (sent o (J.holder j)).msg (x.write (v.len + 1) m)) u'.2.2.2).support from hy)
          rwa [lawWith_call_seq, show orc J.E _ _ = _ from ro_some _ (hs'.keeps.1 _ _ (update_self ..)), PMF.pure_bind] at this
        obtain ⟨ky, ex, z', -, ey⟩ := tail_support _ _ _ _ _ y hy
        rw [if_neg fun c => c.elim (fun c => c.2 trivial) fun c => hit c.2] at ey
        rw [ey] at hz
        obtain ⟨r, hr, hz⟩ := mem_lawWith_seq.1 hz
        obtain rfl := mem_lawWith_pure.1 hz
        exact ⟨_, y.2, (sent o (J.holder j)).msg, u'.2.2.1.joined, ky, ⟨_, y, hs'.keeps.1, hy, ey, .refl _⟩, r, hr, hK _, rfl, rfl⟩)
      ⟨hs.hid, hs.known, hs.store, .refl _⟩ (fun j hj => ⟨rd.1 j hj, (rd.2 _).2 ⟨M.target.2 hj, M.free hj⟩⟩) r hr
    obtain ⟨ky, ex, z', tz', ey'⟩ := tail_support _ _ _ _ _ y hy
    rw [if_neg fun c => c.elim (fun c => c.2 trivial) fun c => hit c.2, ey] at ey'
    obtain rfl := Option.some.inj ey'
    generalize (program x.y).coins (v.len + 1) y₀.2 = cn at *
    have e₁ := len_snoc v ((⟨m, cn, ex, z'⟩ : J.E.Step), y₀.1)
    have e₂ : SeedEngine.Setting.View.now ⟨v.rid, v.steps ++ [((⟨m, cn, ex, z'⟩ : J.E.Step), y₀.1)]⟩ = y₀.1 := by
      simp [SeedEngine.Setting.View.now]
    have := ih (v := ⟨v.rid, v.steps ++ [(⟨m, cn, ex, z'⟩, y₀.1)]⟩) (by rw [e₁]; omega) ep
      (along_step ok M.shape (M.fits S) al hz cn ex (fun e4 j hj => ?_) y₀.1) g'.now rd' (Marks.keeps ?_ g'.keeps) (by rwa [e₁, e₂])
    · rwa [e₁, e₂] at this
    · have ht := M.shape.preparers.1 (M.shape.dealers j hj).1
      obtain ⟨d, w⟩ := tz j ht e4 hj
      obtain ⟨d', w'⟩ := tz' e4 j hj
      refine (w'.unique (w.mono (g₁.trans (gT.trans ky.1))) fun i hi => ?_).2
      unfold SeedEngine.Setting.Msg.part
      split_ifs with hd
      · exact lists_stand (p := c.plan x) M.shape hz (by
          simp only [Program.when, show j ∈ (c.plan x).prog.dealers from hj,
            show i < SeedEngine.parts ((c.plan x).prog.layers j) from hi, and_self, if_true, e4]) rfl
      · rfl
    · rw [e₁]
      refine ⟨fun y => (update_of_ne (by nofun) _ _).trans (names y), update f (v.len + 1) v.now, fun r g e' c => ?_⟩
      by_cases eq : Hash.chain r g e' = .chain (v.len + 1) v.now (x.write (v.len + 1) m)
      · cases eq; exact .inr ⟨le_rfl, by rw [update_self]⟩
      · refine (hf r g e' (by rwa [hT, update_of_ne eq] at c)).imp id fun k => ⟨by omega, ?_⟩
        rw [update_of_ne (by omega), k.2]
end ExactSeeds.Joined.Proof.Carry.View
