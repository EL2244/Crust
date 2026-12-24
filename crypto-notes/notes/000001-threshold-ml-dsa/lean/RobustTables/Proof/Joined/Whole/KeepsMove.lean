import RobustTables.Proof.Joined.Whole.KeepsMoveStep
import RobustTables.Proof.Joined.Whole.Below

/-! # The moves of the holders after a batch keep all invariants -/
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
open Rearing
namespace Moving
variable {Z : Setup E J} {a : Under E J} {s : Inside E J.toJoint} {L : Book' C C' J} {ε : ℝ}

/-- What a move of the holders may change in their memory. -/
structure Mild (a : Under E J) (H H' : Home Y) (key : Key) : Prop where
  (fixed : H'.fixed = H.fixed) (salts : H'.salts = H.salts) (runs : H'.runs = H.runs) (takers : H'.takers = H.takers) (set : H'.set = H.set) (mine : H'.mine = H.mine)
  named : H'.held.desk.named = fun _ => none
  stage : ∀ j b, H'.front.stage j b = H.front.stage j b ∨ H'.front.stage j b = .gone
  along : Along H.front.MayHold H.held.desk.book H'.held.desk.book
  rear : Rear C key a.low H'.held H.mine
  has : H'.has = H.has
theorem Mild.refl (k : Kept Z a s L) : Mild a s.1.1.home s.1.1.home Z.key := ⟨rfl, rfl, rfl, rfl, rfl, rfl, k.ties.named, fun _ _ => .inl rfl, .refl .., k.rear, rfl⟩
/-- Such a change keeps all invariants. -/
theorem kept_home (ran : RanStays) (good : Good Z ε) (k : Kept Z a s L) {H : Home Y} (h : Mild a s.1.1.home H Z.key) {said : p.Party → Set Y.firm.Fore}
    (hs : ∀ j, ∀ c ∈ said j, c ∈ s.1.1.said j ∨ Said Z a s L j c) : Kept Z a (onto s H said s.2) L ∧ Grew s L (onto s H said s.2) L := by
  have g : Grew s L (onto s H said s.2) L := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have lifts {j b} (e : Lifted a s.1.1 L j b) : Lifted a (onto s H said s.2).1.1 L j b := ⟨e.1, by dsimp only; rw [h.mine]; exact e.2⟩
  have back {j b x} (ne : x ≠ Stage.gone) (e : H.front.stage j b = x) : s.1.1.home.front.stage j b = x :=
    (h.stage j b).elim (fun c => c.symm.trans e) fun c => (ne (e.symm.trans c)).elim
  refine ⟨⟨k.engine, ⟨h.fixed.trans k.ties.fixed, h.salts.trans k.ties.salts, fun j n => (congrFun₂ h.runs j n).trans (k.ties.runs j n), k.ties.known, k.ties.offers,
    fun b => ?_, h.set.trans k.ties.set, h.named, fun e => ?_, ?_, ?_⟩, ⟨fun n e => ?_, fun j b d e => ?_, fun j b e => k.own.ready j b (e.imp (back nofun) (back nofun)),
    fun j b e => lifts (k.own.passed j b (back nofun e)), fun j y e => ?_, fun j c e => (hs j c e).elim (k.own.said j c) id⟩, ?_,
    ran p F Y C C' E J Z ε good a s L _ L k g rfl rfl rfl⟩, g⟩
  · dsimp only; rw [h.takers]; exact k.ties.takers b
  · dsimp only at e ⊢; rw [h.along.keyed]; exact k.ties.keyed (h.along.key ▸ e)
  · dsimp only; rw [h.along.key]; exact k.ties.dealt
  · dsimp only; rw [h.has]; exact k.ties.has
  · dsimp only; rw [h.mine]; exact k.own.dealt n e
  · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := k.own.kept j b d e
    refine ⟨c₁, c₂, c₃, fun u => c₄ (back nofun u), fun u => c₅ (back nofun u), ?_⟩
    dsimp only; rw [h.mine]; exact c₆
  · rcases h.along.fresh j y e with c | ⟨c, -⟩
    · exact (k.own.marks j y c).imp_right fun u n v => lifts (u n v)
    · cases y with
      | attempt n => exact ⟨k.own.ready j _ (.inr c.1), fun _ _ => lifts (k.own.passed j _ c.1)⟩
      | kit n => exact ⟨k.own.ready j _ c, nofun⟩
      | coin n => exact ⟨k.own.ready j _ c, nofun⟩
  · dsimp only; rw [h.mine]; exact h.rear
/-- A move after the message, on the points of the party that acts. -/
theorem mild_stepped (k : Kept Z a s L) (x : Y.firm.Step) (hx : ∀ n, x ≠ .call .key n) (hh : ∀ j y n, x = .call (.hold j y) n → s.1.1.home.front.MayHold j y) {r}
    (hr : r ∈ (lawWith (engine Z a) (stepped (C := C) Z.N Z.key x s.1.1.home) s.2).support) : Mild a s.1.1.home r.1.2 Z.key ∧ r.1.2.front = s.1.1.home.front ∧ r.2 = s.2 := by
  rw [engine_stepped] at hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨t, hu⟩ := Pairs.mem_rear a.low hu
  obtain ⟨b, al⟩ := rear_step (rear_named k.rear fun y => (actor x).map (s.1.1.home.mine · y)) x hx (fun j e => by rw [e]; rfl) hu
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => .inl rfl,
    ⟨al.key, al.keyed, al.marks, fun j y c => (al.fresh j y c).imp_right fun ⟨⟨n, d⟩, d'⟩ => ⟨hh j y n d, d'⟩⟩, rear_named b _, rfl⟩, rfl, rfl⟩
theorem Mild.front {H H' : Home Y} {key} (h : Mild a H H' key) {G : Y.firm.Front} (e : ∀ j b, G.stage j b = H.front.stage j b ∨ G.stage j b = .gone) :
    Mild a H { H' with front := G } key := ⟨h.fixed, h.salts, h.runs, h.takers, h.set, h.mine, h.named, e, h.along, h.rear, h.has⟩
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem stage_late (G : Y.firm.Front) (x : Y.firm.Step) (j b) : (G.note ∅ (.late x)).stage j b = G.stage j b ∨ (G.note ∅ (.late x)).stage j b = .gone := by
  cases x with
  | call x n =>
    cases x with
    | restart i =>
      simp only [Front.note]
      by_cases e : j = i
      · subst e
        rw [update_self]
        split_ifs with c
        exacts [.inl c.symm, .inr rfl]
      · exact .inl (by rw [update_of_ne e])
    | _ => exact .inl rfl
  | _ => exact .inl rfl
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem stage_dismiss (G : Y.firm.Front) (i n j b) : (G.note ∅ (.dismiss i n)).stage j b = G.stage j b ∨ (G.note ∅ (.dismiss i n)).stage j b = .gone := by
  simp only [Front.note, Front.move]
  by_cases e : j = i
  · subst e
    rw [update_self]
    by_cases c : b = n
    · subst c; exact .inr (update_self ..)
    · exact .inl (update_of_ne c ..)
  · exact .inl (by rw [update_of_ne e])
theorem said_insert {j c} (h : Said Z a s L j c) : ∀ l, ∀ z ∈ update s.1.1.said j (insert c (s.1.1.said j)) l, z ∈ s.1.1.said l ∨ Said Z a s L l z := fun l z e => by
  by_cases u : l = j
  · subst u
    simp only [update_self] at e
    rcases e with rfl | e
    exacts [.inr h, .inl e]
  · simp only [update_of_ne u] at e; exact .inl e
theorem party_keys (n) (e : Eng E) : lawWith (engine Z a) (party (keysOf n)) e = .pure (a.low (.inr (.inr n)), e) := (engine_party Z a _ e).trans (PMF.pure_map _ _)
theorem party_early (z) (e : Eng E) : lawWith (engine Z a) (party (early z)) e = .pure (a.low (.inr (.inl z)), e) := (engine_party Z a _ e).trans (PMF.pure_map _ _)
/-- The outcomes of a move that stays. -/
theorem mild_moved (k : Kept Z a s L) (x : Y.firm.Move) (hx : Batch.Stays x) {r}
    (hr : r ∈ (lawWith (engine Z a) (Batch.moved (C := C) (C' := C') Z.N false Z.key x s.1.1.home) s.2).support) (np : ∀ j b K, x ≠ .pass j b K) :
    Mild a s.1.1.home r.1.2 Z.key ∧ r.2 = s.2 ∧
      ∀ j, ∀ c ∈ Chain.telling (E := E) s.1.1.home.front s.1.1.said (.move x) r.1.1 j, c ∈ s.1.1.said j ∨ Said Z a s L j c := by
  have same := Mild.refl k
  cases x with
  | name | spoil | shown | lock | ready | judge => exact hx.elim
  | pass j b K => exact (np j b K rfl).elim
  | ask z =>
    simp only [Batch.moved, k.ties.set, Option.elim_none] at hr
    rw [lawWith_map, party_early, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨same, rfl, fun _ _ => .inl⟩
  | keys n =>
    simp only [Batch.moved] at hr
    rw [lawWith_map, party_keys, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨same, rfl, fun _ _ => .inl⟩
  | hold j y =>
    simp only [Batch.moved] at hr
    split_ifs at hr with c
    · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
      obtain ⟨b, -, d⟩ := mild_stepped k _ (by rintro _ ⟨⟩) (by rintro _ _ _ ⟨⟩; exact c.1) hu
      exact ⟨b, d, fun _ _ => .inl⟩
    · rw [mem_lawWith_pure.1 hr]; exact ⟨same, rfl, fun _ _ => .inl⟩
  | commit j n =>
    rw [mem_lawWith_pure.1 hr]
    have next (B : Book p) (S) (al : Along s.1.1.home.front.MayHold s.1.1.home.held.desk.book B) (l : B.lists = s.1.1.home.held.desk.book.lists) :
        Mild a s.1.1.home { s.1.1.home with held := { s.1.1.home.held with desk := { s.1.1.home.held.desk with book := B, committed := S } } } Z.key :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, k.ties.named, fun _ _ => .inl rfl, al,
        rear_core (D := ⟨{ s.1.1.home.held.desk with book := B, committed := S }, s.1.1.home.held.seen⟩) k.rear al (fun i m o e => k.rear.lists i m o (l ▸ e))
          (fun _ _ _ => .inl) _, rfl⟩
    dsimp only
    split_ifs
    on_goal 5 => exact ⟨same, rfl, fun _ _ => .inl⟩
    all_goals exact ⟨next _ _ ⟨rfl, rfl, fun _ _ => id, fun _ _ => .inl⟩ rfl, rfl, fun _ _ => .inl⟩
  | audit j n =>
    simp only [Batch.moved] at hr
    split_ifs at hr
    · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
      rw [engine_party] at hu
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      exact ⟨same, rfl, fun _ _ => .inl⟩
    · rw [mem_lawWith_pure.1 hr]; exact ⟨same, rfl, fun _ _ => .inl⟩
  | sums j n t =>
    simp only [Batch.moved] at hr
    split_ifs at hr with c
    swap
    · rw [mem_lawWith_pure.1 hr]; exact ⟨same, rfl, fun _ _ => .inl⟩
    rw [lawWith_seq, party_keys, PMF.pure_bind, lawWith_seq, party_early, PMF.pure_bind] at hr
    rw [mem_lawWith_pure.1 hr]
    refine ⟨same.front fun _ _ => .inl rfl, rfl, said_insert ?_⟩
    obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 (k.own.ready j _ (.inr c.1.1))
    refine ⟨d, e, ?_⟩
    rw [← (k.own.kept j _ d e).2.2.2.2.2 (.attempt n) rfl, ← k.ties.keys]
    rfl
  | single j n =>
    simp only [Batch.moved] at hr
    split_ifs at hr with c
    swap
    · rw [mem_lawWith_pure.1 hr]; exact ⟨same, rfl, fun _ _ => .inl⟩
    rw [lawWith_map, party_keys, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr
    refine ⟨same, rfl, said_insert ?_⟩
    obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 (k.own.ready j _ (.inr c.1))
    exact ⟨(k.own.kept j _ d e).2.2.1, k.ties.keys a n j⟩
  | dismiss j b => rw [mem_lawWith_pure.1 hr]; exact ⟨same.front (stage_dismiss _ j b), rfl, fun _ _ => .inl⟩
  | late x =>
    obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨b, -, d⟩ := mild_stepped k x (by rintro _ rfl; exact hx) (by rintro _ _ _ rfl; exact hx.elim) hu
    exact ⟨b.front (stage_late _ x), d, fun _ _ => .inl⟩
end Moving
open Moving

theorem keepsMove_of (ran : RanStays) : KeepsMove := fun p F Y C C' E J _ _ Z ε good x a s L k r hr => by
  have still := kept_home ran good k (.refl k) (said := s.1.1.said) fun _ _ => .inl
  by_cases np : ∃ j b K, x = .pass j b K
  · obtain ⟨j, b, K, rfl⟩ := np
    rw [acted_pass, PMF.mem_support_pure_iff] at hr
    subst hr; exact still
  rw [acted_batch Z a (x := .move x) (by cases x <;> first | exact id | exact fun _ => np ⟨_, _, _, rfl⟩)] at hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  simp only [turned, turn] at hu
  split_ifs at hu with hx
  · obtain ⟨b, c, d⟩ := mild_moved k x hx hu fun j b K e => np ⟨j, b, K, e⟩
    rw [c]
    exact kept_home ran good k b d
  · rw [mem_lawWith_pure.1 hu]
    have e : Chain.telling (E := E) s.1.1.home.front s.1.1.said (.move x) none = s.1.1.said := by cases x <;> rfl
    dsimp only
    rw [e]
    exact still

end RobustTables.Whole.Knit.Hop
