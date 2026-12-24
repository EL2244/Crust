-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxMaskKeep`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxMaskFacts
open MoulinMajority MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {l : Trail G} {b : Box G} {g : Ghost} {c x : Call G} {τ no : ℕ}

def Call.pairs (c : Call G) : Finset (ℕ × ℕ) := c.live.toFinset.image (c.no, ·)
def Ghost.opens (g : Ghost) (no : ℕ) : Ghost := { g with x := update g.x no id }
def Ghost.after (g : Ghost) (c : Call G) (b : Box G) (v : Vals) : Ghost := let f := refix (g.fix c.no) c b v
  ⟨update g.fix c.no f, update g.x c.no (adj f #c.dg.task.signers), if stage c.step = 2 then g.two ∪ c.pairs else g.two,
    if stage c.step = 3 then g.three ∪ c.pairs else g.three⟩

theorem Facts.start : Facts ([] : Trail G) {} ⟨fun _ _ _ => (none, none), fun _ _ => 0, ∅, ∅⟩ :=
  ⟨trivial, fun _ _ => ⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩, fun _ => .inl ⟨rfl, fun ⟨_, h⟩ => nomatch h⟩,
    fun _ _ _ => ⟨(absurd rfl ·), (absurd rfl ·)⟩, fun _ h => (nomatch h), nofun, nofun⟩
theorem whole_open {d r} : Whole ((.inl no, r) :: l) d ↔ Whole l d := forall₂_congr fun _ _ => sent_open
theorem Facts.opens (T : Facts l b g) (o : Ok l (.inl no)) (y : ℕ → Vals) :
    Facts ((.inl no, false) :: l) { b with guards := y } (g.opens no) where
  good := ⟨o, T.good⟩
  marked j d := (T.marked j d).trans sent_open.symm
  form i := by
    by_cases e : i = no
    · subst e
      refine .inl ⟨((T.form i).resolve_right fun ⟨x, r, hx, e, _⟩ => ?_).1, fun _ => update_self ..⟩
      obtain ⟨_, s, z⟩ := T.good.ok hx
      obtain ⟨r', h⟩ := z.2.1
      exact o.2 r' (e ▸ s.subset h)
    · refine (T.form i).imp (fun h => ⟨h.1, fun ⟨r, hr⟩ => ?_⟩) fun ⟨x, r, hx, h1, h2⟩ =>
        ⟨x, r, List.mem_cons_of_mem _ hx, h1, (update_of_ne e ..).trans h2⟩
      refine (update_of_ne e ..).trans (h.2 ⟨r, (List.mem_cons.1 hr).resolve_left fun h => e ?_⟩)
      cases h; rfl
  src i τ e := ⟨fun h => ((T.src i τ e).1 h).cons, fun h => ((T.src i τ e).2 h).cons⟩
  veil x hx w := T.veil x ((List.mem_cons.1 hx).resolve_left nofun) (whole_open.1 w)
  done := ⟨fun p h => (T.done.1 p h).cons, fun p h => (T.done.2 p h).cons⟩
theorem form_cons {r} (T : Facts l b g) (i : ℕ) : (g.fix i = fun _ _ => (none, none)) ∧ ((∃ y, (.inl i, y) ∈ (.inr c, r) :: l) → g.x i = id) ∨
    ∃ x r', (.inr x, r') ∈ (.inr c, r) :: l ∧ x.no = i ∧ g.x i = adj (g.fix i) #x.dg.task.signers :=
  (T.form i).imp (fun h => ⟨h.1, fun ⟨y, hy⟩ => h.2 ⟨y, (List.mem_cons.1 hy).resolve_left nofun⟩⟩)
    fun ⟨x, r', hx, h⟩ => ⟨x, r', List.mem_cons_of_mem _ hx, h⟩
theorem Facts.still {r} {b' : Box G} (T : Facts l b g) (o : Ok l (.inr c)) (m : Marked ((.inr c, r) :: l) b') (n : b'.notes = b.notes)
    (h : r = true → ¬ b.Last c) : Facts ((.inr c, r) :: l) b' g where
  good := ⟨o, T.good⟩
  marked := m
  form := form_cons T
  src i τ e := ⟨fun h => ((T.src i τ e).1 h).cons, fun h => ((T.src i τ e).2 h).cons⟩
  veil x hx w := by
    have ne (e : r = true) (d : c.dg = x.dg) : False := h e (last_of_whole T.marked (d ▸ w))
    have := T.veil x ((List.mem_cons.1 hx).resolve_left fun e => by cases e; exact ne rfl rfl) (whole_of_ne w ne)
    simpa only [Box.delta, Box.err, n] using this
  done := ⟨fun p h => (T.done.1 p h).cons, fun p h => (T.done.2 p h).cons⟩
theorem Marked.quiet (m : Marked l b) : Marked ((.inr c, false) :: l) b := fun j d => (m j d).trans (by simp [sent_cons])
theorem Marked.sends (m : Marked l b) (u v : Vals) : Marked ((.inr c, true) :: l) (b.sends c u v).2 := fun j d => by
  rw [sent_cons, ← m j d]
  simp only [Box.sends, Box.formed]
  by_cases e : j = c.seat
  · subst e; by_cases e' : d = c.dg
    · subst e'; simp
    · simp [update_of_ne e', Ne.symm e']
  · simp [update_of_ne e, Ne.symm e]
theorem sends_notes (h : b.Last c) (u v : Vals) : (b.sends c u v).2.notes = update b.notes c.dg (c.true' + v) := if_pos h
theorem in_stage1 {e} (h : In1 c b τ e) : stage c.step = if e = 0 then 2 else 3 := by
  obtain ⟨-, h1, h2, -⟩ := h
  unfold Call.size at h2; unfold Call.start at h1 h2
  generalize stage c.step = s at *
  rcases s with _ | _ | _ | _ | s <;> simp at h1 h2 ⊢ <;> omega
theorem in_stage2 {e} (h : In2 c b τ e) : stage c.step = if e = 0 then 1 else 2 := by
  obtain ⟨-, h1, h2, -⟩ := h
  unfold Call.size at h2; unfold Call.start at h1 h2
  generalize stage c.step = s at *
  rcases s with _ | _ | _ | _ | s <;> simp at h1 h2 ⊢ <;> omega
theorem Facts.last (T : Facts l b g) (o : Ok l (.inr c)) (h : b.Last c) (u v : Vals) :
    Facts ((.inr c, true) :: l) (b.sends c u v).2 (g.after c b v) where
  good := ⟨o, T.good⟩
  marked := T.marked.sends u v
  form i := by
    by_cases e : i = c.no
    · subst e; exact .inr ⟨c, _, List.mem_cons_self, rfl, by simp [Ghost.after]⟩
    · simpa only [Ghost.after, update_of_ne e] using form_cons T i
  src i τ e := by
    have new {k} (hτ : τ ∈ c.live) (s : stage c.step = k) : Opened ((.inr c, true) :: l) c.no τ k :=
      ⟨c, List.mem_cons_self, rfl, whole_of_last T.marked h, live_ts hτ, s⟩
    by_cases n : i = c.no
    · subst n
      simp only [Ghost.after, update_self, refix]
      refine ⟨fun z => ?_, fun z => ?_⟩ <;> split_ifs at z with i
      exacts [new i.1 (in_stage1 i), ((T.src _ τ e).1 z).cons, new i.1 (in_stage2 i), ((T.src _ τ e).2 z).cons]
    · simp only [Ghost.after, update_of_ne n]
      exact ⟨fun h => ((T.src i τ e).1 h).cons, fun h => ((T.src i τ e).2 h).cons⟩
  veil x hx w τ hτ := by
    have gd : Good ((.inr c, true) :: l) := ⟨o, T.good⟩
    by_cases e : c.dg = x.dg
    · obtain ⟨no, st⟩ := gd.same hx List.mem_cons_self e.symm
      have hot := (gd.batch hx List.mem_cons_self no).2
      have lv : x.live = c.live := by simp only [Call.live, Call.ts, e, st]
      have er : (b.sends c u v).2.err x 0 = b.err c 0 := by
        rw [Box.err, Box.err, sends_notes h, ← e, update_of_ne (back_ne o.1)]
      rw [lv] at hτ
      simp only [Box.delta, st, lv, no, sends_notes h, ← e, update_self, element_add, Ghost.after, refix, Prod.fst_add, Prod.snd_add]
      refine ⟨fun k => ?_, fun k => ?_⟩
      · have z : (MacField.element c.true' (c.live.idxOf τ)).2 = 0 := (element_zero2 ..).2 fun n _ => (o.1.plain _).1 k
        have ts : x.ts = c.ts := by simp only [Call.ts, e, st]
        rw [if_pos ⟨hτ, by simp [Call.start, k], by simp [Call.start, Call.size, k], by simp [Bare, k]⟩, z, k, er, ts]
        refine congrArg some (funext fun κ => ?_)
        simp only [seen, plus, multK, k, Box.delta, Call.start, Nat.sub_self]
        rw [pick_one2 (by simp [Call.size, k])]; simp
      · have z : (MacField.element c.true' (c.live.idxOf τ)).1 = 0 := (element_zero1 ..).2 fun n _ => (o.1.plain _).2 k
        have gp (gv y) : x.gap gv y τ = c.gap gv y τ := by simp only [Call.gap, Call.acc, e, hot]
        rw [if_pos ⟨hτ, by simp [Call.start, k], by simp [Call.start, Call.size, k], by simp [Bare, k]⟩, z, er, gp]
        refine congrArg some (funext fun κ => ?_)
        simp only [seen, plus, multK, k, Call.start, Nat.sub_self]
        rw [pick_one1 (by simp [Call.size, k])]; simp
    · have hx' : (.inr x, true) ∈ l := (List.mem_cons.1 hx).resolve_left fun z => by cases z; exact e rfl
      have w' := whole_of_ne w fun _ => e
      have old := T.veil x hx' w' τ hτ
      have er (k : 0 < stage x.step) : (b.sends c u v).2.err x 0 = b.err x 0 := by
        rw [Box.err, Box.err, sends_notes h, update_of_ne fun z : back x.dg (0 + 1) = c.dg => o.shut (z ▸ T.good.whole_back hx' k w')]
      have nt : (b.sends c u v).2.notes x.dg = b.notes x.dg := by rw [sends_notes h, update_of_ne (Ne.symm e)]
      have clash (n : x.no = c.no) (hc : τ ∈ c.live) (s : stage x.step = stage c.step) : False :=
        o.unique T.good (live_ts hc) ⟨x, hx', n, w', live_ts hτ, s⟩
      refine ⟨fun k => ?_, fun k => ?_⟩
      · have := old.1 k
        rw [Box.delta, k] at this ⊢
        rw [er (by omega), nt, ← this]
        by_cases n : x.no = c.no
        · simp only [Ghost.after, n, update_self, refix]
          exact if_neg fun i => clash n i.1 (k.trans (by simpa using (in_stage2 i).symm))
        · simp only [Ghost.after, update_of_ne n]
      · rw [er (by omega), nt, ← old.2 k]
        by_cases n : x.no = c.no
        · simp only [Ghost.after, n, update_self, refix]
          exact if_neg fun i => clash n i.1 (k.trans (by simpa using (in_stage1 i).symm))
        · simp only [Ghost.after, update_of_ne n]
  done := by
    have new {k p} (hp : p ∈ c.pairs) (s : stage c.step = k) : Opened ((.inr c, true) :: l) p.1 p.2 k := by
      obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hp
      exact ⟨c, List.mem_cons_self, rfl, whole_of_last T.marked h, live_ts (List.mem_toFinset.1 hτ), s⟩
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> simp only [Ghost.after] at hp <;> split_ifs at hp with s
    exacts [(mem_union.1 hp).elim (fun z => (T.done.1 p z).cons) (new · s), (T.done.1 p hp).cons,
      (mem_union.1 hp).elim (fun z => (T.done.2 p z).cons) (new · s), (T.done.2 p hp).cons]
end MoulinHelped.Adaptive.Brief
