import RobustTables.Proof.Joined.Whole.KeepsBatchFrame

/-! # Moves on batches that change no point -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open Walk Framing
namespace Moving
variable {Z : Setup E J} {a : Under E J} {s : Inside E J.toJoint} {L : Book' C C' J} {ε : ℝ} {j : p.Party} {b : Name}

/-- What a move on batches must give. -/
def Went (Z : Setup E J) (a : Under E J) (s : Inside E J.toJoint) (L : Book' C C' J) (x : Batch.Turn Y E) (r : (x.Reply × Home Y) × Eng E) : Prop :=
  Kept Z a (onto s r.1.2 s.1.1.said r.2) (L.after Z.X (.batch x : Chain.Act E J.R) r.1.1) ∧ Grew s L (onto s r.1.2 s.1.1.said r.2) (L.after Z.X (.batch x : Chain.Act E J.R) r.1.1)
theorem still (k : Kept Z a s L) : Kept Z a (onto s s.1.1.home s.1.1.said s.2) L ∧ Grew s L (onto s s.1.1.home s.1.1.said s.2) L := ⟨k, grew_refl s L⟩

theorem on_hash (k : Kept Z a s L) (z) {r} (hr : r ∈ (turned Z a (.hash z) s.1.1.home s.2).support) : Went Z a s L (.hash z) r := by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  have := still k
  rwa [← mem_hash hy] at this
theorem on_read (k : Kept Z a s L) (rid S) {r} (hr : r ∈ (turned Z a (.read rid S) s.1.1.home s.2).support) : Went Z a s L (.read rid S) r := by
  rw [mem_lawWith_pure.1 hr]; exact still k
theorem on_fix (good : Good Z ε) (ran : RanStays) (k : Kept Z a s L) (n marks beside) {r} (hr : r ∈ (turned Z a (.fix n marks beside) s.1.1.home s.2).support) :
    Went Z a s L (.fix n marks beside) r := by
  simp only [turned, turn] at hr
  have t := k.ties.fixed
  split_ifs at hr with c
  · rw [mem_lawWith_pure.1 hr]
    have e : L.after Z.X (.batch (.fix n marks beside) : Chain.Act E J.R) () = L := by
      obtain ⟨dealt, _ | f, rest⟩ := L
      · rw [t] at c; cases c
      · rfl
    rw [Went, e]; exact still k
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨sound, count, does⟩ := mem_ask k.engine.sound hy
  have f : L.fixed = none := by rw [t] at c; simpa using c
  have known : s.2.2.known = none := by have := k.engine.known; rw [f] at this; simpa using this
  have e : y.2.2 = _ := does
  refine kept_quiet good ran k ⟨?_, count.trans k.engine.count, fun i m d c => ((k.engine.asked i m d c).1 f).elim, fun i m v c => ?_, sound⟩ rfl rfl rfl rfl
    (fun _ _ => .inl rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun c => (c f).elim) ⟨?_, k.ties.salts, k.ties.runs⟩
  · rw [e]; simp only [Log.after, known, f]; rfl
  · rw [e] at c; exact k.engine.live i m v c
  · simp only [Log.after, f]; rfl
theorem on_draw (good : Good Z ε) (ran : RanStays) (k : Kept Z a s L) (j) {r} (hr : r ∈ (turned Z a (.draw j) s.1.1.home s.2).support) : Went Z a s L (.draw j) r := by
  simp only [turned, turn] at hr
  split_ifs at hr with c
  · rw [mem_lawWith_pure.1 hr]; exact still k
  obtain ⟨⟨g, e⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨sound, count, does⟩ := mem_ask k.engine.sound hy
  have same : Same s.2.2 e.2 := does
  have fix := fun _ : L.fixed ≠ none => And.intro (rfl : L.fixed = L.fixed) (table_eq same.hid same.known)
  have plain (c : e.2.count = s.2.2.count) := kept_quiet good ran k (engine_same k.engine sound (c.trans k.engine.count) same) rfl rfl rfl rfl
    (fun _ _ => .inl rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩ fix ⟨k.ties.fixed, k.ties.salts, k.ties.runs⟩
  cases g with
  | salt g =>
    cases g with
    | none => exact plain count
    | some g =>
      exact kept_quiet good ran k (engine_same k.engine sound (count.trans (by simp only [Walk.counted, k.engine.count]; rfl)) same) rfl rfl rfl rfl
        (fun _ _ => .inl rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩ fix ⟨k.ties.fixed, by simp only [Log.after, k.ties.salts], k.ties.runs⟩
  | _ => exact plain count
theorem on_start (good : Good Z ε) (ran : RanStays) (k : Kept Z a s L) (j t) {r} (hr : r ∈ (turned Z a (.start j t) s.1.1.home s.2).support) :
    Went Z a s L (.start j t) r := by
  simp only [turned, turn] at hr
  split_ifs at hr with c
  swap
  · rw [mem_lawWith_pure.1 hr]; exact still k
  obtain ⟨⟨g, e⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨sound, count, ⟨rfl, same⟩ | ⟨rid, h, v, rfl, parse, view, hid, known, put⟩⟩ := mem_ask k.engine.sound hy
  · have same : Same s.2.2 e.2 := by rw [show e.2 = s.2.2 from same]; exact .refl _
    exact kept_quiet good ran k (engine_same k.engine sound (count.trans k.engine.count) same) rfl rfl rfl rfl
      (fun _ _ => .inl rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => ⟨rfl, table_eq same.hid same.known⟩) ⟨k.ties.fixed, k.ties.salts, k.ties.runs⟩
  obtain ⟨o, ho, req⟩ := Option.map_eq_some_iff.1 (show (Z.X.request t).map _ = some v.req from parse)
  have f : L.fixed ≠ none := fun f => by rw [k.ties.fixed, f] at c; cases c.1
  simp only [Went, Log.after, ho, Option.map_some]
  refine kept_quiet good ran k (engine_put k.engine sound (count.trans k.engine.count) known (k.engine.count ▸ put) ⟨f, t, ho⟩
      ⟨by rw [← req], by rw [view], by rw [view]; rfl, nofun⟩) rfl rfl rfl rfl
    (fun _ _ => .inl rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => ⟨rfl, table_eq hid known⟩) ⟨k.ties.fixed, k.ties.salts, fun i n => ?_⟩
  dsimp only
  rw [both_at, both_at, k.ties.salts]
  split_ifs
  exacts [rfl, k.ties.runs i n]

/-! ## Replies and locks -/
/-- The descriptions after a reply. -/
def posted (L : Book' C C' J) (j : p.Party) (n : ℕ) : Post E → E.Answer → p.Party → ℕ → Option (Told F)
  | .reply e, .round .. | .reply e, .commit _ => update L.runs j (update (L.runs j) n ((L.runs j n).map fun d => { d with replies := d.replies ++ [e] }))
  | _, _ => L.runs
theorem after_post (j n z) (g : E.Answer) (o) : L.after Z.X (.batch (.post j n z) : Chain.Act E J.R) (g, o) = { L with runs := posted L j n z g } := by
  cases z <;> cases g <;> rfl
theorem posted_ties (j n) (z : Post E) (g i m) : (posted L j n z g i m).map (fun d => (d.rid, d.order)) = (L.runs i m).map fun d => (d.rid, d.order) := by
  have e (y) : (update L.runs j (update (L.runs j) n ((L.runs j n).map fun d => { d with replies := d.replies ++ [y] })) i m).map (fun d => (d.rid, d.order)) =
      (L.runs i m).map fun d => (d.rid, d.order) := by
    rw [both_at]
    split_ifs with c
    · obtain ⟨rfl, rfl⟩ := c; cases L.runs i m <;> rfl
    · rfl
  cases z <;> cases g <;> first | rfl | exact e _
theorem engine_post (k : Kept Z a s L) (j n) (z : Post E) {r} (hr : r ∈ (lawWith (engine Z a) (lift ((ports E).ask (.inr (z.ask j n)))) s.2).support) :
    Engine Z L.fixed L.salts (posted L j n z r.1) r.2 ∧ r.2.2.table = s.2.2.table := by
  obtain ⟨sound, count, does⟩ := mem_ask k.engine.sound hr
  have plain (same : Same s.2.2 r.2.2) (c : r.2.2.count = s.2.2.count) : Engine Z L.fixed L.salts L.runs r.2 ∧ r.2.2.table = s.2.2.table :=
    ⟨engine_same k.engine sound (c.trans k.engine.count) same, table_eq same.hid same.known⟩
  cases z with
  | reply y =>
    obtain ⟨g, e⟩ := r
    rcases does with ⟨quiet, same⟩ | ⟨loud, v, v', c, req, took, hid, known, put⟩
    · cases g <;> first | exact plain same count | exact (quiet trivial).elim
    obtain ⟨d, hd, follows⟩ := k.engine.live j n v c
    have := engine_put k.engine sound (count.trans k.engine.count) known put (d := { d with replies := d.replies ++ [y] }) (k.engine.asked j n d hd)
      (follows_took follows req took)
    refine ⟨?_, table_eq hid known⟩
    cases g <;> first | exact loud.elim | (simp only [posted, hd, Option.map_some]; exact this)
  | _ => exact plain does count
theorem mem_party {α β : Type} {x : Y.firm.Whole α} {f : α → Batch.Code Y (Peeks E) Peeks.Val β} {e : Eng E} {r}
    (hr : r ∈ (lawWith (engine Z a) (party x >>= f) e).support) : ∃ v, r ∈ (lawWith (engine Z a) (f v) e).support := by
  rw [lawWith_seq, engine_party, PMF.bind_map] at hr
  obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  exact ⟨v, hr⟩
/-- The lock changes the stage, the Commits and the number of the run. -/
theorem mem_rooted {h : Home Y} {e : Eng E} {n rid o r} (hr : r ∈ (lawWith (engine Z a) (rooted false (ports E) Z.key h j n rid o) e).support) :
    r.2 = e ∧ ∃ rows, r.1.2 = { h.forms j rows with
      front := (h.forms j rows).front.move j (Y.lot rid o.crew) .locked, under := update h.under j (update (h.under j) (Y.lot rid o.crew) n) } := by
  simp only [rooted, Bool.false_eq_true, if_false, bind_map_left] at hr
  rw [lawWith_seq, engine_peek, PMF.pure_bind] at hr
  obtain ⟨rows, hr⟩ := mem_party hr
  obtain ⟨leaves, hr⟩ := mem_party hr
  obtain ⟨ρ, hr⟩ := mem_party hr
  rw [mem_lawWith_pure.1 hr]
  exact ⟨rfl, rows, rfl⟩
theorem on_post (good : Good Z ε) (ran : RanStays) (k : Kept Z a s L) (j n z) {r} (hr : r ∈ (turned Z a (.post j n z) s.1.1.home s.2).support) :
    Went Z a s L (.post j n z) r := by
  simp only [turned, turn] at hr
  obtain ⟨⟨g, e⟩, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨eng, table⟩ := engine_post k j n z hy
  have done {h : Home Y} (held : h.held = s.1.1.home.held) (mine : h.mine = s.1.1.home.mine) (takers : h.takers = s.1.1.home.takers) (set : h.set = s.1.1.home.set)
      (stage : ∀ j b, h.front.stage j b = s.1.1.home.front.stage j b ∨ s.1.1.home.front.stage j b = .fresh ∧ h.front.stage j b = .locked)
      (ties : h.fixed = s.1.1.home.fixed ∧ h.salts = s.1.1.home.salts ∧ h.runs = s.1.1.home.runs) (has : h.has = s.1.1.home.has) (o) : Went Z a s L (.post j n z) (((g, o), h), e) := by
    rw [Went, after_post]
    exact kept_quiet good ran k eng held mine takers set stage ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => ⟨rfl, table⟩)
      ⟨ties.1.trans k.ties.fixed, ties.2.1.trans k.ties.salts, fun i m => by rw [ties.2.2, k.ties.runs]; exact (posted_ties ..).symm⟩ has
  have plain (o) := done rfl rfl rfl rfl (fun _ _ => .inl rfl) ⟨rfl, rfl, rfl⟩ rfl o
  dsimp only at hr
  split at hr
  · rename_i y rid o _
    split_ifs at hr with c
    · obtain ⟨⟨⟨ρ, h⟩, e'⟩, hz, rfl⟩ := mem_lawWith_map.1 hr
      obtain ⟨rfl, rows, rfl⟩ := mem_rooted hz
      refine done ?_ ?_ ?_ ?_ (fun i b => ?stage) ⟨?_, ?_, ?_⟩ ?_ _
      any_goals rfl
      show update s.1.1.home.front.stage j (update (s.1.1.home.front.stage j) _ .locked) i b = _ ∨ _ ∧ update s.1.1.home.front.stage j (update (s.1.1.home.front.stage j) _ .locked) i b = _
      rw [both_at]
      split_ifs with d
      · obtain ⟨rfl, rfl⟩ := d; exact .inr ⟨c, rfl⟩
      · exact .inl rfl
    · rw [mem_lawWith_pure.1 hr]; exact plain _
  · rw [mem_lawWith_pure.1 hr]; exact plain _
end Moving

end RobustTables.Whole.Knit.Hop
