import ExactSeeds.Joined.Proof.CarriesRealStay
/-! # One batch of the honest coordinator on the real engine, from a state after earlier batches -/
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
  {streams : J.State → G.H → G.Streams} {x : J.Session} {A : Mat} {k' b n : ℕ} {hid : J.E.Table} {u : Top J}
  {car : J.E.Cars} {pts : J.E.H → J.E.Cars} {d : ℕ → Option J.E.Dg} {N : J.E.Name → Option J.E.Dg}

variable (x hid) in
/-- The streams and the store of the engine. -/
def Base (u : Top J) : Prop := u.2.2.1.hid = hid ∧ u.2.2.1.known = (some fun _ => x.table) ∧ u.2.2.1.store = fun _ _ => none
variable (x pts N u) in
/-- Each list of salts gives a new input, whose carried wires the preparers hold with the points `pts`. -/
def Inputs : Prop := ∀ ν₁, ∃ ν src, J.X.parse (x.name ν₁) = some ⟨program x.y, ν, src⟩ ∧
  (∀ j ∈ (program x.y).targets, ν j = ν₁ j) ∧ N (x.name ν₁) = none ∧ ∀ j ∈ J.preparers x.y, ∀ k c,
    let held := ((program x.y).reads k c).bind fun _ => u.2.2.1.memory (J.holder j) (src k c).1 k (src k c).2
    held.bind (·.value) = none ∧ (held.map (·.point)).getD 0 = pts (J.holder j) k c
variable (H C a s streams x n u) in
/-- No wire is carried, and no preparer refuses the request by its rules. -/
def Sure : Prop := (∀ k c, (program x.y).reads k c = none) ∧ ∀ j ∈ J.preparers x.y, ∀ ν₁ (st : J.State),
  st.party j = { u.1.party j with salts := n + 1 } → host H C a s streams (.inr (.start j (x.name ν₁))) st ≠ pure (.refused, st)
variable (x hid n car pts d N u) in
/-- All preparers have passed, and they keep their outputs. -/
def After (r : (J.E.Dg × J.E.Dg) × Top J) : Prop := Base x hid r.2 ∧ ∃ ν₁ ν src lead, ∃ v : J.E.View, v.rid = r.1.1 ∧ v.now = r.1.2 ∧
  Marks d (update N (x.name ν₁) (some r.1.1)) v.len r.2.2.2.2 ∧ ∀ j ∈ J.preparers x.y,
    let out := ((Extra.plan ⟨ν, src, lead, car, pts, n + 1⟩ x).live ν (J.holder j) v).result (hid.mix x.table) (J.holder j)
    (∃ B, (r.2.1.party j).books = (u.1.party j).books ++ [B] ∧ B.out = some out) ∧ (r.2.1.party j).salts = n + 1 ∧
      r.2.2.2.1.count (J.holder j) = n + 1 ∧ r.2.2.2.1.memory (J.holder j) v.now = out.held

theorem batch_le (M : Met x A C k') (S : Shared x car pts) (φ : (J.E.Dg × J.E.Dg) × Top J → ℝ≥0∞) (h1 : ∀ r, φ r ≤ 1) {ε κ : ℝ≥0∞}
    (hκ : ∀ r, mean (unif (J.E.Dg × J.E.Coins × J.E.Tail)) (fun y => ind (some y.1 = d r)) ≤ κ)
    (hκ' : mean (unif J.E.Dg) (fun y => ind (some y = d 1)) ≤ κ) (base : Base x hid u) (marks : Marks d N 0 u.2.2.2)
    (pre : ∀ j ∈ J.preparers x.y, (u.1.party j).books.length = b ∧ (u.1.party j).salts = n ∧ u.2.2.1.count (J.holder j) = n)
    (inp : Inputs x u pts N) (h0 : ∀ r, After x n hid u car pts d N r → φ r ≤ ε)
    (stuck : Sure H C a s streams x n u ∨ ∀ r, (∃ j ∈ J.preparers x.y, (r.2.1.party j).books.length = b) →
      (∀ j ∈ J.preparers x.y, ∀ i < b, (r.2.1.party j).books[i]? = (u.1.party j).books[i]?) → φ r ≤ ε) :
    mean (lawWith (OnEngine.top H C a s streams) (x.batchAt b) u) φ ≤
      (program x.y).nodeChance + ((program x.y).last + 1 : ℕ) * κ + ε := by
  obtain ⟨lead, -⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) M.shape.preparers.2)
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun y₁ h₁ => ?_)
  obtain ⟨⟨g2, t2⟩, b2⟩ := toAll_each _ _ (fun w : Top J => Base x hid w ∧ w.2.2.2 = u.2.2.2) (fun j l => l = here u j)
    (fun j o l _ => ∃ g, o = .salt g ∧ l.1 = { u.1.party j with salts := n + 1 } ∧ l.2.1.1 = n + 1 ∧ l.2.1.2.1 = (some g, fun _ _ => none) ∧
      l.2.2 = u.2.2.1.memory (J.holder j))
    (fun _ _ _ _ _ _ => id) (fun j hj w ⟨hs, ht⟩ c r hr => by
      obtain ⟨K, e, hK⟩ := OnEngine.host_draw (H := H) (C := C) (a := a) (s := s) (streams := streams) (st := w.1) (j := j)
      obtain ⟨z, hz, y, hy, rfl⟩ := put_engine e hr
      simp only [SeedEngine.Setting.engine] at hz
      rw [if_pos ⟨M.free hj, by rw [hs.2.1]; rfl⟩] at hz
      obtain ⟨y', hy', rfl⟩ := mem_lawWith_map.1 hz
      rw [hK] at hy
      obtain rfl := mem_lawWith_pure.1 hy
      have e₂ := (mem_lawWith_sample.1 hy').2
      obtain ⟨c₁, c₂, c₃⟩ : w.1.party j = u.1.party j ∧ loc w.2.2.1 (J.holder j) = loc u.2.2.1 (J.holder j) ∧
        w.2.2.1.memory (J.holder j) = u.2.2.1.memory (J.holder j) := by simpa only [here, Prod.mk.injEq] using c
      have c₄ : w.2.2.1.count (J.holder j) = n := (congrArg (·.1) c₂).trans (pre j hj).2.2
      refine ⟨⟨hs, e₂.trans ht⟩, e₂ ▸ .refl _, ⟨y'.1, rfl, ?_⟩, fun l ne => here_ne ne fun i ne => by
        simp only [loc, update_of_ne ne, and_self]⟩
      simp [here, put_party, loc, c₁, c₃, c₄, (pre j hj).2.1, hs.2.2]) ⟨base, rfl⟩ (fun _ _ => rfl) y₁ h₁
  generalize hν : (fun j => match y₁.1 (J.holder.symm j) with | .salt g => g | _ => Classical.arbitrary _) = ν₁
  obtain ⟨ν, src, parse, same, fresh, held⟩ := inp ν₁
  let c : Extra J := ⟨ν, src, lead, car, pts, n + 1⟩
  have free : y₁.2.2.2.2 (.name (x.name ν₁)) = none := by rw [t2, marks.1, fresh]
  refine (mean_lawWith_seq _ _ _ _ _).le.trans ?_
  rw [law_hash, mean_map, show orc J.E _ _ = _ from ro_none _ free, mean_map]
  refine le_trans (mean_mono _ (g' := fun rid : J.E.Dg => ind (some rid = d 1) +
    ((program x.y).nodeChance + (program x.y).last * κ + ε)) fun rid _ => ?_) ?_
  swap
  · rw [mean_add_const]
    refine (add_le_add hκ' le_rfl).trans_eq ?_
    push_cast
    ring
  by_cases met : some rid = d 1
  · rw [ind_pos met]
    exact (mean_le_one _ h1).trans le_self_add
  rw [ind_neg met, zero_add]
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun y₂ h₂ => ?_)
  set T₁ := update y₁.2.2.2.2 (.name (x.name ν₁)) (some rid) with hT
  obtain ⟨g3, b3⟩ := toAll_each (u := (y₁.2.1, y₁.2.2.1, y₁.2.2.2.1, T₁)) _ _ (fun w : Top J => Glob (c.plan x) hid T₁ w.2.2)
    (fun j l => l.1 = { u.1.party j with salts := n + 1 } ∧ l.2.1.1 = n + 1 ∧ l.2.1.2.1 = (some (ν (J.holder j)), fun _ _ => none) ∧
      l.2.2 = u.2.2.1.memory (J.holder j))
    (fun j o l _ => (l.1.books = (u.1.party j).books ∧ ¬ Sure H C a s streams x n u) ∨
      ((o = .named rid fun w => if w ∈ (program x.y).targets ∧ w ≠ J.holder j then (hid.mix x.table).join rid (J.holder j) w else 0) ∧
        (∃ B, l.1.books = (u.1.party j).books ++ [B]) ∧ l.1.salts = n + 1 ∧ Waits b (n + 1) l.1 ∧ l.2.1.1 = n + 1 ∧
        l.2.1.2.2 (n + 1) = .joining ((c.plan x).live ν (J.holder j) ⟨rid, []⟩)))
    (fun _ _ _ _ _ _ => id) (fun j hj w hs ⟨(c₁ : w.1.party j = _), (c₂ : w.2.2.1.count _ = _), c₃, (c₄ : w.2.2.1.memory _ = _)⟩ r hr => by
      obtain ⟨c₃, c₅⟩ : w.2.2.1.salt (J.holder j) = _ ∧ w.2.2.1.stood (J.holder j) = _ := Prod.mk.inj c₃
      obtain e | ⟨K, e, k₀, hK⟩ := host_start (H := H) (C := C) (a := a) (s := s) (streams := streams) (st := w.1) (j := j) (x.name ν₁)
      · obtain rfl := put_pure e hr
        exact ⟨hs, .refl _, .inl ⟨by simp only [here, c₁], fun k => k.2 j hj ν₁ _ c₁ e⟩, fun _ _ => rfl⟩
      obtain ⟨z, hz, y, hy, rfl⟩ := put_engine e hr
      simp only [SeedEngine.Setting.engine, parse] at hz
      split_ifs at hz with fits
      swap
      · obtain rfl := mem_lawWith_pure.1 hz
        rw [k₀] at hy
        obtain rfl := mem_lawWith_pure.1 hy
        exact ⟨hs, .refl _, .inl ⟨by simp only [here, c₁], fun k => fits ⟨M.target.2 hj, c₃, trivial, fun _ l => l.elim,
          fun _ _ _ e => by simp [k.1] at e, fun _ _ _ e => by simp [k.1] at e⟩⟩, fun _ _ => rfl⟩
      rw [lawWith_call_seq, show orc J.E _ _ = _ from ro_some _ (hs.keeps.1 _ _ (update_self ..)), PMF.pure_bind] at hz
      obtain rfl := mem_lawWith_pure.1 hz
      obtain ⟨q, B, e, books, -, salts, wq⟩ := hK rid _
      rw [e] at hy
      obtain rfl := mem_lawWith_pure.1 hy
      rw [c₁] at books salts wq
      refine ⟨⟨hs.hid, hs.known, hs.store, hs.keeps⟩, .refl _, .inr ⟨by rw [hs.table]; rfl, ⟨B, by simpa only [here, put_party] using books⟩,
        by simpa only [here, put_party] using salts, by simpa only [here, put_party, (pre j hj).1] using wq, c₂, ?_⟩,
        fun l ne => here_ne ne fun i ne => ⟨Prod.ext rfl (Prod.ext (Prod.ext (update_of_ne ne ..) rfl) (put_ne _ ne _ _)), rfl⟩⟩
      simp only [here, loc, c₂, put_self, hs.store, Later.live, c₄]
      congr 2
      · funext k e; exact (held j hj k e).1
      · funext k e; exact (held j hj k e).2)
    ⟨g2.1, g2.2.1, g2.2.2, .refl _⟩ (fun j hj => by
      obtain ⟨g, e, c₁, c₂, c₃, c₄⟩ := (b2 j).1 hj
      refine ⟨c₁, c₂, c₃.trans ?_, c₄⟩
      rw [same _ (M.target.2 hj), ← hν]
      simp only [Equiv.symm_apply_apply, e]) y₂ h₂
  by_cases all : ∀ j ∈ J.preparers x.y, ¬ ((y₂.2.1.party j).books = (u.1.party j).books ∧ ¬ Sure H C a s streams x n u)
  swap
  · obtain ⟨j, hj, e, no⟩ : ∃ j ∈ J.preparers x.y, (y₂.2.1.party j).books = (u.1.party j).books ∧ ¬ Sure H C a s streams x n u := by
      simpa only [not_forall, not_not, exists_prop] using all
    refine mean_le _ fun r hr => le_add_left (stuck.resolve_left no r ?_ fun i hi m lt => ?_)
    all_goals have o := at_others (b := b) ((Only.toAll (ok := At b) fun _ _ => by exact rfl).bind fun _ => (at_rounds ..).map _) _ r hr
    · exact ⟨j, hj, (o j).1.trans (by rw [e, (pre j hj).1])⟩
    · rw [(o i).2 m lt.ne]
      obtain ⟨e, -⟩ | ⟨-, ⟨B, e⟩, -⟩ := (b3 i).1 hi
      · exact congrArg (·[m]?) e
      · exact (congrArg (·[m]?) e).trans (List.getElem?_append_left (by rwa [(pre i hi).1]))
  have b4 j hj := ((b3 j).1 hj).resolve_left (all j hj)
  let w (j : G.H) : J.Party × ℕ := (y₂.2.1.party j, n + 1)
  have W : ∀ j ∈ J.preparers x.y, Waits b c.run (w j).1 := fun j hj => (b4 j hj).2.2.2.1
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun o ho => ?_)
  obtain ⟨g4, _, rfl, rd⟩ := sends_all (e := 0) (w := w) M W _
    (fun j l => l.2.2 (n + 1) = .joining ((c.plan x).live ν (J.holder j) ⟨rid, []⟩)) (fun v _ => v = ⟨rid, []⟩)
    (fun _ _ _ _ => id) (fun _ _ _ e e' => e.trans e'.symm)
    (fun j hj u hs w (hu : u.2.2.1.runs _ (n + 1) = _) => by
      obtain ⟨K, e, hK⟩ := host_join (H := H) (C := C) (a := a) (s := s) (streams := streams) w
        (∑ i ∈ (J.preparers x.y).erase j, match y₂.1 i with | .named _ m => m (J.holder j) | _ => 0)
      refine ⟨_, K, e, fun z hz => ?_⟩
      simp only [SeedEngine.Setting.engine, c, hu] at hz
      rw [if_pos (by
        refine sum_equiv J.holder (fun i => ?_) fun i hi => ?_
        · simp only [mem_erase, ne_eq, EmbeddingLike.apply_eq_iff_eq]
          exact and_congr_right fun _ => M.target.symm
        · rw [(b4 i (mem_of_mem_erase hi)).1, hs.table]
          exact if_pos ⟨M.target.2 hj, J.holder.injective.ne (ne_of_mem_erase hi).symm⟩)] at hz
      obtain ⟨r, hr, hz⟩ := mem_lawWith_seq.1 hz
      obtain rfl := mem_lawWith_pure.1 hz
      exact ⟨_, _, 0, _, .refl _, rfl, r, hr, hK _, rfl, rfl⟩) g3
    (fun j hj => ⟨⟨rfl, (b4 j hj).2.2.2.2.1⟩, (b4 j hj).2.2.2.2.2⟩) o ho
  rw [mean_lawWith_map]
  refine (rounds_le (v := ⟨rid, []⟩) (d := d) (N := update N (x.name ν₁) (some rid)) (rid := rid) M W S
    (fun r => φ ((rid, r.1), r.2)) (fun _ => h1 _) hκ
    (fun r v ev er g m dn => h0 _ ⟨⟨g.hid, g.known, g.store⟩, ν₁, ν, src, lead, v, ev, er.symm, m, fun j hj => ?_⟩) _ (zero_add _) rfl
    (along_first (p := c.plan x) M.shape _) g4.now rd (Marks.keeps ?_ g4.keeps) met).trans (le_of_eq ?_)
  · obtain ⟨⟨B, old, books⟩, salts, count, mem⟩ := dn j hj
    obtain ⟨-, ⟨B', e⟩, sl, -⟩ := b4 j hj
    have e : (w j).1.books = _ := e
    refine ⟨⟨{ B with out := some _ }, books.trans ?_, rfl⟩, salts.trans sl, count, mem⟩
    rw [e, ← (pre j hj).1, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
  · refine ⟨fun y => ?_, marks.2.imp fun f hf r g e c => hf r g e (by rwa [hT, update_of_ne (by nofun), t2] at c)⟩
    by_cases e : y = x.name ν₁
    · subst e; rw [hT, update_self, update_self]
    · rw [hT, update_of_ne (by simpa using e), update_of_ne e, t2, marks.1]
  · simp only [SeedEngine.Proof.Honest.left, SeedEngine.Setting.View.len, List.length_nil, Nat.zero_sub, Nat.sub_zero,
      Program.nodeChance]
end ExactSeeds.Joined.Proof.Carry.View
