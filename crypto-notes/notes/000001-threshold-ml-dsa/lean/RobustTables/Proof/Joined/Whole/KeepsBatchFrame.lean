import RobustTables.Proof.Joined.Whole.KeepsBatchWalk

/-! # Moves on batches: what stays -/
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
open Walk
namespace Framing
variable {Z : Setup E J} {a : Under E J} {s s' : Inside E J.toJoint} {L L' : Book' C C' J} {ε : ℝ} {j : p.Party} {b : Name}

theorem grew_refl (s : Inside E J.toJoint) (L : Book' C C' J) : Grew s L s L := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem held_grow (g : Grew s L s' L') (f : L.fixed ≠ none) (d j) : heldOf Z s'.2 d j = heldOf Z s.2 d j := by
  simp only [heldOf, streamsOf, (g.fixed f).2]
theorem lifted_grow {H H' : Chain.Hall J.R} (h : Lifted a H L j b) (f : L'.fixed = L.fixed) (runs : H'.track.runs = H.track.runs) (recs : L'.records = L.records)
    (mine : ∀ n ∈ Y.firm.attempts b, H'.home.mine j (some (.attempt n)) = H.home.mine j (some (.attempt n))) : Lifted a H' L' j b := by
  obtain ⟨u, r, e, c⟩ := h
  refine ⟨runs ▸ u, r, recs ▸ e, fun n hn => ?_⟩
  rw [mine n hn, c n hn, pieceOf, pieceOf, f]
theorem said_grow (k : Own Z a s L) (g : Grew s L s' L') {c} (h : Said Z a s L j c) : Said Z a s' L' j c := by
  cases c with
  | sums n K u y =>
    obtain ⟨d, e, v⟩ := h
    have f := (k.kept _ _ d e).2.2.1
    refine ⟨d, (g.kept _ _ (e.trans_ne nofun)).trans e, ?_⟩
    rw [held_grow g f, keysAt, (g.fixed f).1]; exact v
  | keys n y => exact ⟨(g.fixed h.1).1.trans_ne h.1, by rw [keysAt, (g.fixed h.1).1]; exact h.2⟩
theorem fixed_of (k : Own Z a s L) (h : L.kept j b ≠ none) : L.fixed ≠ none :=
  let ⟨d, e⟩ := Option.ne_none_iff_exists'.1 h; (k.kept j b d e).2.2.1
/-- A move that changes no point, mark or description. -/
theorem kept_quiet (good : Good Z ε) (ran : RanStays) (k : Kept Z a s L) {h : Home Y} {e : Eng E} (eng : Engine Z L'.fixed L'.salts L'.runs e)
    (held : h.held = s.1.1.home.held) (mine : h.mine = s.1.1.home.mine) (takers : h.takers = s.1.1.home.takers) (set : h.set = s.1.1.home.set)
    (stage : ∀ j b, h.front.stage j b = s.1.1.home.front.stage j b ∨ s.1.1.home.front.stage j b = .fresh ∧ h.front.stage j b = .locked)
    (log : L'.dealt = L.dealt ∧ L'.kept = L.kept ∧ L'.known = L.known ∧ L'.offers = L.offers ∧ L'.records = L.records)
    (fix : L.fixed ≠ none → L'.fixed = L.fixed ∧ e.2.table = s.2.2.table)
    (ties : h.fixed = L'.fixed.map (·.2) ∧ h.salts = L'.salts ∧ ∀ j n, h.runs j n = (L'.runs j n).map fun d => (d.rid, d.order))
    (has : h.has = s.1.1.home.has := by rfl) :
    Kept Z a (onto s h s.1.1.said e) L' ∧ Grew s L (onto s h s.1.1.said e) L' := by
  obtain ⟨l₁, l₂, l₃, l₄, l₅⟩ := log
  have g : Grew s L (onto s h s.1.1.said e) L' := ⟨fun _ => l₁, fix, fun _ => rfl, fun _ _ => rfl, fun j b _ => congrFun₂ l₂ j b⟩
  have t := k.ties
  have o := k.own
  have same {j b} (c : h.front.stage j b ≠ .locked) : h.front.stage j b = s.1.1.home.front.stage j b := (stage j b).resolve_right fun d => c d.2
  have lift {j b} (c : L.kept j b ≠ none) (d : Lifted a s.1.1 L j b) : Lifted a (onto s h s.1.1.said e).1.1 L' j b :=
    lifted_grow d (fix (fixed_of o c)).1 rfl l₅ fun _ _ => congrFun₂ mine _ _
  refine ⟨⟨eng, ⟨ties.1, ties.2.1, ties.2.2, l₃.trans t.known, fun b => (congrFun l₄ b).trans (t.offers b), fun b => ?_, set.trans t.set, ?_, ?_, ?_, ?_⟩,
    ⟨fun m c => ?_, fun j b d c => ?_, fun j b c => ?_, fun j b c => ?_, fun j y c => ?_, fun j c hc => said_grow o g (o.said j c hc)⟩, ?_,
    ran _ _ _ _ _ _ _ Z ε good a s L _ L' k g rfl rfl l₅⟩, g⟩ <;> dsimp only at *
  · rw [takers, l₂]; exact t.takers b
  · rw [held]; exact t.named
  · rw [held]; exact t.keyed
  · rw [held, l₁]; exact t.dealt
  · rw [has, l₂]; exact t.has
  · rw [mine]; exact o.dealt m (l₁ ▸ c)
  · rw [l₂] at c
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := o.kept j b d c
    have z : h.front.stage j b = s.1.1.home.front.stage j b := (stage j b).resolve_right fun d => c₄ d.1
    exact ⟨c₁, c₂, (fix c₃).1.trans_ne c₃, z ▸ c₄, z ▸ c₅, fun y hy => by rw [mine, c₆ y hy]; exact congrFun (held_grow g c₃ d j).symm _⟩
  · rw [l₂]; refine o.ready j b ?_
    rwa [same (by rcases c with c | c <;> rw [c] <;> nofun)] at c
  · rw [same (by rw [c]; nofun)] at c
    exact lift (o.ready j b (.inr c)) (o.passed j b c)
  · rw [held] at c
    obtain ⟨c₁, c₂⟩ := o.marks j y c
    exact ⟨l₂ ▸ c₁, fun n hn => lift c₁ (c₂ n hn)⟩
  · rw [held, mine]; exact k.rear

/-! ## The record follows the parties -/
variable {e e' : Eng E} {fix salts salts' runs}
theorem table_eq (h : e'.2.hid = e.2.hid) (k : e'.2.known = e.2.known) : e'.2.table = e.2.table := by
  funext P; simp only [RobustTools.Extra.Held.table, h, k]
theorem follows_congr {X : Rules F C C'} {d : Told F} {v v' : (F.setting C C').Live} (h : Follows X d v) (r : v'.req = v.req) (w : v'.view = v.view) : Follows X d v' :=
  ⟨r ▸ h.prog, w ▸ h.rid, w ▸ h.len, by rw [r, w]; exact h.read⟩
theorem engine_same (h : Engine Z fix salts runs e) (sound : Leaves.Steadily.Sound e'.1 e'.2) (count : e'.2.count = salts') (same : Same e.2 e'.2) :
    Engine Z fix salts' runs e' := ⟨same.known ▸ h.known, count, h.asked, fun j n v' c =>
  let ⟨v, c₁, c₂, c₃⟩ := same.runs j n v' c; let ⟨d, d₁, d₂⟩ := h.live j n v c₁; ⟨d, d₁, follows_congr d₂ c₂ c₃⟩, sound⟩
theorem both_at {β : Type} (f : p.Party → ℕ → β) (i n v l k) : update f i (update (f i) n v) l k = if l = i ∧ k = n then v else f l k := by
  by_cases c : l = i <;> simp [c, update_apply]
/-- One run and its description change. -/
theorem engine_put (h : Engine Z fix salts runs e) (sound : Leaves.Steadily.Sound e'.1 e'.2) (count : e'.2.count = salts) (known : e'.2.known = e.2.known)
    {i n v d} (put : e'.2.runs = Setting.put e.2.runs i n (some v)) (asked : fix ≠ none ∧ ∃ y, Z.X.request y = some d.order) (follows : Follows Z.X d v) :
    Engine Z fix salts (update runs i (update (runs i) n (some d))) e' := by
  refine ⟨known ▸ h.known, count, fun l k d' c => ?_, fun l k v' c => ?_, sound⟩
  · rw [both_at] at c
    split_ifs at c
    · cases c; exact asked
    · exact h.asked l k d' c
  · rw [put, Setting.put, both_at] at c
    rw [both_at]
    split_ifs at c ⊢
    · cases c; exact ⟨d, rfl, follows⟩
    · exact h.live l k v' c
/-- The description takes the string that the view takes. -/
theorem follows_took {X : Rules F C C'} {d : Told F} {v v' : (F.setting C C').Live} {y} (h : Follows X d v) (r : v'.req = v.req)
    (t : Took X.profile v.req.prog v.view y v'.view) : Follows X { d with replies := d.replies ++ [y] } v' := by
  obtain ⟨m, z, read, w, c⟩ := t
  have len : v.view.steps.length = d.replies.length := h.len
  refine ⟨r ▸ h.prog, w ▸ h.rid, ?_, fun n hn => ?_⟩
  · rw [w]; simp only [View.len, List.length_append, len, List.length_singleton]
  rw [r, w]
  simp only [List.length_append, List.length_singleton] at hn
  by_cases lt : n < d.replies.length
  · have := h.read n lt
    simp only [List.getElem_append_left lt, View.seen, Seen.step, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, List.map_append] at this ⊢
    rw [List.getElem?_append_left (by simpa [len] using lt)]
    exact this
  · obtain rfl : n = d.replies.length := by omega
    rw [h.len] at read c
    simp only [List.getElem_concat_length, View.seen, Seen.step, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, List.map_append]
    rw [List.getElem?_append_right (by simp [len])]
    simp only [List.length_map, len, Nat.sub_self, List.map_cons, List.getElem?_cons_zero, Option.getD_some, c]
    exact congrArg (Option.map _) read
end Framing

end RobustTables.Whole.Knit.Hop
