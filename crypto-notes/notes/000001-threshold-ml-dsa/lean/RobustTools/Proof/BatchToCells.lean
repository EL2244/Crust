import RobustTools.Proof.BatchToCellsClose
import RobustTools.Proof.BatchToCellsTwinTop
import RobustTools.Proof.BatchToTurnsInv
/-! Each call keeps what holds of the box, so a foul at the box comes with a clash or an act out of turn. -/
noncomputable section
namespace RobustTools.Proof.Batch.Boxed
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra Engine
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {i : G.H} {n : ℕ} {V : Set G.View}
  {α β : Type} {x : Hy E} {s : LowB E} {u : Course G} {m : E.Mem}

theorem sticks_done (p : Prog (AskM E) (AnsM E) (α × E.Sim × Prop)) (b : x.bad) : Leaves (·.2.bad) (doneH upM x p) :=
  leaves_seq _ fun _ => leaves_bind (P := fun y : Lay E => x.flag → y.2) (leaves_seq _ fun _ => leaves_seq _ fun _ => .inl)
    fun _ k => b.imp k .inl
theorem sticks : Keeps Hy.bad ((coreB (E := E) X M).core X) where
  fix _ _ _ b := leaves_seq _ fun _ => leaves_map (sticks_done _ b) fun _ => id
  draw _ _ b := sticks_done _ b
  start _ _ _ _ b := sticks_done _ b
  go i n x b := by simp only [GoalCore.core, coreB, hyb]; split <;> exact sticks_done _ b
  reply i n _ x b := by simp only [GoalCore.core, coreB, hyb]; split <;> exact sticks_done _ b
  entry _ _ _ _ _ _ b := leaves_bind (sticks_done _ b) fun _ k => leaves_seq _ fun _ => k
  finish _ _ _ b := leaves_map (sticks_done _ b) fun _ => id
  shows _ _ _ _ _ b := sticks_done _ b

/-- The views of all courses. -/
def views (m : E.Mem) : Set G.View := {v | ∃ i n u, m.runs i n = some u ∧ u.view = v}
theorem views_put (h : views m ⊆ V) (hu : u.view ∈ V) : views (m.put i n u) ⊆ V := fun v ⟨j, k, w, e, q⟩ => by
  simp only [Mem.put, put_is] at e
  split_ifs at e
  exacts [q ▸ Option.some.inj e ▸ hu, h ⟨j, k, w, e, q⟩]
theorem Good.less {V'} (h : Good X M V' x s) (e : V ⊆ V') : Good X M V x s :=
  let ⟨T, p⟩ := h; ⟨T, { p with named := fun v hv => p.named v (e hv) }⟩
variable (X M) in
/-- The program ends with a mark, or where all holds. -/
def Ends (p : Prog (AskM E) (AnsM E) (α × E.Mem × Hy E)) (s : LowB E) : Prop :=
  ∀ r ∈ ends X M p s, ¬ r.1.2.2.bad → Good X M (views r.1.2.1) r.1.2.2 r.2
theorem Ends.pure {a : α} (h : Good X M V x s) (e : views m ⊆ V) : Ends X M (pure (a, m, x)) s := fun r hr _ => by
  obtain rfl := mem_lawWith_pure.1 hr
  exact h.less e
theorem Ends.ite {c : Prop} [Decidable c] {p q : Prog (AskM E) (AnsM E) (α × E.Mem × Hy E)} (a : c → Ends X M p s) (b : ¬ c → Ends X M q s) :
    Ends X M (if c then p else q) s := by
  split_ifs with e
  exacts [a e, b e]
theorem Ends.seq {p : Prog (AskM E) (AnsM E) β} {f : β → Prog (AskM E) (AnsM E) (α × E.Mem × Hy E)}
    (k : ∀ r ∈ ends X M p s, Ends X M (f r.1) r.2) : Ends X M (p >>= f) s := fun r hr => by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  exact k y hy r hr
theorem Ends.act {p : Prog (AskM E) (AnsM E) β} {f : β → Prog (AskM E) (AnsM E) (α × E.Mem × Hy E)} (get : β → Hy E)
    (k : ∀ r ∈ ends X M p s, ¬ (get r.1).bad → Ends X M (f r.1) r.2) (stay : ∀ b, (get b).bad → Leaves (·.2.2.bad) (f b)) :
    Ends X M (p >>= f) s := .seq fun y hy r hr ok => k y hy (fun b => ok (lawWith_leaves (stay _ b) _ r hr)) r hr ok
theorem Ends.map {p : Prog (AskM E) (AnsM E) (β × E.Mem × Hy E)} (h : Ends X M p s) (f : β → α) :
    Ends X M ((fun r => (f r.1, r.2)) <$> p) s := fun r hr ok => by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  exact h y hy ok
theorem good_side (h : Good X M V x s) {Z : Type} (p : Prog Z (fun _ => G.Dg) α) (f : Z → E.Hash) :
    ∀ r ∈ ends X M (p.via fun z => hashM (f z)) s, Good X M V x r.2 := by
  rw [ends, lawWith_via]
  refine lawWith_inv (Inv := Good X M V x) (fun z s ⟨T, h⟩ r hr => ?_) p h
  rw [hashM, lawWith_call] at hr
  simp only [belowB, under, middle, lawWith_map, lawWith_call, deep, outer, Lock.beside, PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨w, -, rfl⟩ := hr
  exact ⟨T, h.grows, h.sane, h.kept, h.copies, h.named⟩

variable (fine : Fine E X M)
include fine
theorem ends_commits (h : Good X M V x s) (e : views m ⊆ V) (hu : u.view ∈ V) (c : Bool) :
    Ends X M (commits' X hashM ((coreB X M).core X) m i n c u x) s :=
  .ite (fun _ => .act (·.2) (fun r hr ok => .seq fun z hz => .pure (good_side (good_entry fine h hu hr ok) _ _ z hz) (views_put e hu))
    fun _ b => leaves_seq _ fun _ => b) fun _ => .pure h (views_put (u := { u with phase := .over }) e hu)

theorem ends_front (h : Good X M (views m) x s) (c : E.Call) : Ends X M (frontB X M c (m, x)) s := by
  have no : Ends X M (pure (Answer.refused (E := E), m, x)) s := .pure h subset_rfl
  have run (i n) (f : Course G → Prog (AskM E) (AnsM E) (E.Answer × E.Mem × Hy E)) (hf : ∀ u, u.view ∈ views m → Ends X M (f u) s) :
      Ends X M ((m.runs i n).elim (pure (.refused, m, x)) f) s := by
    cases e : m.runs i n
    exacts [no, hf _ ⟨i, n, _, e, rfl⟩]
  rcases c with (z | z) | c
  · intro r hr _
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    rw [below_hash, PMF.mem_support_map_iff] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨T, h⟩ := h
    exact ⟨T, h.grows.trans (tape_later _ _ w hw).tab, h.sane, h.kept, h.copies, h.named⟩
  · intro r hr _
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    exact good_side h (call z) id y (by rwa [via_call])
  obtain ⟨⟨real, aux⟩, ⟨T, tb⟩, B⟩ := s
  cases c with
  | fix a a' =>
    intro r hr ok
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨z, hz, hy'⟩ := mem_lawWith_seq.1 hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy'
    obtain ⟨_, hv, -, -, k⟩ := done_ends hw ok
    obtain rfl := mem_lawWith_pure.1 hv
    obtain ⟨T₀, h⟩ := h
    exact k _ (post_fix h hz)
  | draw i =>
    intro r hr ok
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨_, hv, -, -, k⟩ := done_ends hy ok
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hv
    obtain ⟨T₀, h⟩ := h
    exact k _ (post_draw h hz)
  | start i a a' =>
    refine .act (·.2) (fun r hr ok => ?_) ?_
    · obtain ⟨_, hv, -, ans, k⟩ := done_ends hr ok
      obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hv
      obtain ⟨T₀, h⟩ := h
      have g := k _ (post_start fine h hz)
      obtain ⟨⟨_ | ⟨n, y, rid⟩, x'⟩, s'⟩ := r
      · exact .pure g Set.subset_union_left
      · exact (ends_commits fine g Set.subset_union_left (.inr ⟨n, y, rid, ans.symm, rfl⟩) false).map (Answer.started rid)
    · rintro ⟨_ | ⟨n, y, rid⟩, x⟩ b
      exacts [b, leaves_map (keeps_commits sticks _ _ _ _ _ b) fun _ => id]
  | root i n ρ => exact run i n _ fun u _ => .ite (fun _ => .pure h subset_rfl) fun _ => no
  | list i n l =>
    refine run i n _ fun u hu => .ite (fun _ => .seq fun t ht => ?_) fun _ => no
    have g := good_side h _ _ t ht
    refine .ite (fun _ => .pure g subset_rfl) fun _ => .ite (fun _ => .pure g (views_put subset_rfl hu)) fun _ => .ite (fun _ => ?_) fun _ => ?_
    · simp only [latches, Functor.map_map]
      simp only [← bind_pure_comp]
      exact .seq fun z hz => .pure (good_side g _ _ z hz) (views_put subset_rfl hu)
    · simp only [latches, bind_map_left]
      exact .seq fun z hz => .act (·.2) (fun r hr ok => .pure (good_go fine (good_side g _ _ z hz) hr ok) (views_put subset_rfl hu)) fun _ => id
  | reply i n e =>
    refine run i n _ fun u hu => .ite (fun _ => .ite (fun _ => .pure h (views_put subset_rfl hu)) fun _ => .act (·.2) (fun r hr ok => ?_) ?_)
      fun _ => no
    · have g := good_reply fine h hr ok
      obtain ⟨⟨_ | ⟨v, _ | y⟩, x'⟩, s'⟩ := r
      · exact .pure g (views_put Set.subset_union_left (.inl hu))
      · exact (ends_commits fine g Set.subset_union_left (.inr ⟨_, rfl⟩) true).map Answer.commit
      · exact .pure g (views_put Set.subset_union_left (.inr ⟨_, rfl⟩))
    · rintro ⟨_ | ⟨v, _ | y⟩, x⟩ b
      exacts [b, leaves_map (keeps_commits sticks _ _ _ _ _ b) fun _ => id, b]
  | ready i n pre =>
    refine run i n _ fun u hu => .ite (fun _ => ?_) fun _ => no
    simp only [latches, bind_map_left]
    refine .seq fun z hz => .ite (fun _ r hr ok => ?_) fun _ => .pure (good_side h _ _ z hz) subset_rfl
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    exact (good_finish fine (good_side h _ _ z hz) hy ok).less (views_put subset_rfl hu)
  | «open» i n =>
    refine run i n _ fun u hu => .ite (fun _ r hr ok => ?_) fun _ => no
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    exact (good_shows fine h hu hy ok).less (views_put (u := { u with phase := .dead }) subset_rfl hu)
  | pads i n t =>
    refine run i n _ fun u hu => .ite (fun _ r hr _ => ?_) fun _ => no
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨T₀, h⟩ := h
    refine ⟨T₀, h.read (k := .pads) (fun a b e => ?_) (fun g e => ⟨_, (h.named _ hu).upto (t - 1), rfl, Eq.symm e⟩) ?_ hy⟩
    · obtain ⟨-, -, -, -, g₁, -, g₂⟩ := agree_at (cellwise_tableB x.sim u.req.prog u.view.rid _ _ _ e) rfl
      simp only [padsOf, g₁, g₂]
    · by_cases q : x.sim.world u.view.rid = none
      exacts [.inr fun _ _ => by simp only [tableB, q, Option.map_none, Option.getD_none], .inl q]
  | entry i n => exact run i n _ fun u _ => .ite (fun _ => .pure h subset_rfl) fun _ => no
  | result i n =>
    intro r hr _
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    have : y.2 = ((real, aux), (T, tb), B) := by
      rw [show ((coreB X M).core X).result i n x = upM (.result i n) from rfl, below_pure (c := .result i n) rfl, PMF.mem_support_pure_iff] at hy
      rw [hy]
    exact this ▸ h

omit fine in
theorem sticks_front (c : E.Call) (b : x.bad) : Leaves (·.2.2.bad) (frontB X M c (m, x)) := by
  have := keeps_front (X := X) (hash₂ := fun z => upM (.hash z)) (hash₂' := hashM) (sticks (X := X) (M := M)) True c m b
  rcases c with _ | c
  · exact this
  cases c with
  | pads i n r =>
    simp only [frontB]
    cases m.runs i n
    exacts [b, leaves_ite (leaves_any _ fun _ => b) b]
  | _ => exact this

omit fine in
theorem noFoul : NoFoul := fun G _ E X M fine α A _ _ w r hr f => by
  by_contra ok
  have := lawWith_inv (h := hostB X M true) (Inv := fun z => ¬ z.1.2.bad → Good X M (views z.1.1) z.1.2 z.2) (fun c z k r hr ok => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ends_front fine (k fun b => ok (lawWith_leaves (sticks_front c b) _ y hy)) c y hy ok) A (s := firstB E w)
    (fun _ => ⟨Tape.first, .refl _, Turns.sane_first _, ⟨id, nofun, nofun, nofun, fun _ c => c.elim (· rfl) id |>.elim, rfl, ⟨rfl, nofun⟩,
      fun _ _ _ => ⟨nofun, (· rfl |>.elim), fun _ => iff_of_true trivial ⟨nofun, nofun⟩⟩⟩, rfl, nofun⟩) r hr ok
  obtain ⟨_, k⟩ := this
  exact k.kept.fair f

end RobustTools.Proof.Batch.Boxed

/-- Streams that are drawn again at a spoil give the same distribution, off a clash and an act out of turn. -/
theorem RobustTools.Proof.Batch.hopCells : RobustTools.Proof.Batch.HopCells :=
  RobustTools.Proof.Batch.Boxed.hopCells_of RobustTools.Proof.Batch.Boxed.intoBox
    RobustTools.Proof.Batch.Boxed.outOfBox RobustTools.Proof.Batch.Boxed.noFoul
