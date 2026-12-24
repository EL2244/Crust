import Graupel.Adaptive.Whole.Proof.GatesBase
import Graupel.Moves.Proof.MemoryTie
import Graupel.Moves.Proof.NatVault
import Graupel.Moves.Proof.WaitServe
/-! # Across resharing: the hop Waits -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open scoped ENNReal
variable {E : Evaluator} {L : Line} (S : Source) (F : Primitives E) (rel : Bool)
namespace Wait

theorem countable : ∀ z : Table' L, Countable z.Ans
  | .top z => Falls.Wide.table_countable (.top z)
  | .own z => Falls.Wide.table_countable (.own z)
  | .seal z => Falls.Wide.table_countable (.seal z)
  | .coin _ | .fresh _ => inferInstanceAs (Countable Dig)
  | .gate _ => inferInstanceAs (Countable Seed)
  | .pad .. => inferInstanceAs (Countable Pads)
  | .place ⟨_, _, _, u, _⟩ => by cases u <;> exact Finite.to_countable
  | .deal (.inl _) | .deal (.inr _) => Finite.to_countable
section
variable {g : (z : Table' L) → z.Ans} {P P' : Setting E} {κ κ' : Dealt L} {W : Given L} {m m' : Memory E L} {a : Gate.State} {t : Late}
  {b : Right E L} {r : Rec}
/-- The flags of the memory stay set. -/
theorem flags (s : Step P m m') : (m.bad → m'.bad) ∧ ∀ c, (m.book c).bad → (m'.book c).bad := by
  cases s with
  | edge => exact ⟨id, fun c => (m.booked_grows { Book.Grows.refl _ with bad := fun h => by simp [Book.edge, h] } c).bad⟩
  | give => exact ⟨fun h => by simp [h], fun c => (m.booked_grows { Book.Grows.refl _ with bad := fun h => by simp [Book.edge, h] } c).bad⟩
  | look | coin | bind => exact ⟨fun h => by simp [h], fun _ => id⟩
  | settle =>
    exact ⟨id, m.booked_all (p := fun c b => (m.book c).bad → b.bad) (fun h => by simp [Book.all, (Book.grows_touch ..).bad h]) fun _ _ => id⟩
  | @«unseal» j B a =>
    refine ⟨id, ?_⟩
    obtain ⟨v, l, e⟩ := m.reads_eq (P := P) j B a
    dsimp only; split_ifs; exacts [fun _ => id, e ▸ m.booked_all (p := fun c b => (m.book c).bad → b.bad) l fun _ _ => id]
  | tell => exact ⟨id, fun c => (m.booked_grows (Book.grows_send ..) c).bad⟩
  | close => exact ⟨id, fun c => (m.booked_grows ((Book.grows_send ..).trans (Book.grows_send ..)) c).bad⟩
  | mark => exact ⟨id, m.booked_all (p := fun c b => (m.book c).bad → b.bad) id fun _ _ => id⟩
  | sync => exact ⟨id, fun c => (m.booked_grows (Book.grows_drop ..) c).bad⟩
  | _ => exact ⟨id, fun _ => id⟩
/-- Before the change the relation reads neither the table nor the shares. -/
theorem Rel.early (k : Rel g P κ W m a t b r) (e : Early m) {f} (G : Good P' { m with held := f }) :
    Rel g P' κ' W { m with held := f } a t b r := by
  obtain ⟨C, i, -, -, rfl⟩ := e
  have no {y v} (d : b.kept y = some v) : False := nomatch (k.sealing.kept d).1
  exact ⟨k.seals, k.gate, k.pads, G, ⟨k.sealing.apart, k.sealing.new, nofun, nofun, nofun, fun d => (no d).elim, k.sealing.plain⟩,
    ⟨k.tossed.bad, fun d => (no d).elim, fun p l => let ⟨_, _, d, _⟩ := k.tossed.due p l; (no d).elim, fun _ _ => .inr nofun,
      k.tossed.draws⟩, nofun, k.coin⟩
/-- A share may change at a machine that holds none. -/
theorem Rel.share (k : Rel g P κ W m a t b r) (h : ∀ i, (m.held i).isSome → κ'.2 i = κ.2 i) : Rel g P κ' W m a t b r := by
  have := k.shift (W' := W) (κ' := κ') fun {j B n u} e _ => by
    obtain ⟨a1, a2, -⟩ := at'_data e
    simp only [wOf, nonceOf, h (u.1.B.t.c, u.1.j) (by rw [a1, a2, k.good.slots.at'_holds e]; rfl)]
  rwa [← k.pads] at this
end
variable (g g' : (z : Table' L) → z.Ans)
def boxL : Up.Fix Unit Sealed Bool := .on (gBox g) (pure ((), .start _, fun _ => none)) (Commit.lastHost _) fun b s => pure (b && !s.1.clash)
def boxR : Up.Fix Unit TossReply Bool := .on (V := fun _ : Toss => Digest) (fun z => g (.coin z)) (pure ((), .start coins))
  (Toss.host coins call none) fun b s => pure (b && @decide (s.bad → s.hit) (propDecidable _))
/-- The relation on whole states, where late says whether the change has come. -/
def Linked (late : Bool) (κ : Up.Keys engine) (ρ : Dealing L) (m : Memory E L) (s : Left L) (b : Right E L) (w : Late × Rec) : Prop :=
  Tied ρ.1 m ∧ (late ∨ Early m) ∧ Rel g (setting F κ) (κ, ρ.2.share) s.2 m s.1 w.1 b w.2
theorem gives {α : Type} {T : Late × Rec → Prop} {p q} {a : α} (h : Gives (HL g g') p a) (h' : Gives (HR g g') q a) :
    (simJudge (HL g g') (HR g g')).Still (fun _ => T) 0 p q := still_pure a (at_ h) (at_ h')
theorem worth (hL : Sums.Sized L) (B) : ((boxL g).under (committed L S F rel) (gLeft g g')).worth B ≤
    ((boxR g).under (tossing L S F rel) (gRight g g')).worth B := by
  have top {T} (z) := gives g g' (T := T) (givesL g g' (.top z)) (givesR g g' (.top z))
  refine vault_worth S rel (boxL g) (boxR g) _ _ rfl rfl (Rel := Linked F g) (Lost := fun m _ t => Dead m t)
    ⟨fun _ _ _ _ _ _ _ _ _ _ => id, fun _ _ _ _ _ => top, fun _ _ _ _ _ z => gives g g' (givesL g g' (.deal z)) (givesR g g' (.deal z)),
      ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, fun _ _ _ _ => id, ?_⟩ (I := (· = ((.start _, fun _ => none), .start coins))) top ?_ rfl B
  · rintro x _ late κ ρ m ⟨a, W⟩ b ⟨t, r⟩ e d ⟨u, v, k⟩
    have late' : Leaves (fun y => late ∨ Early y.2.1) ((sealing (setting F κ) (κ, ρ.2.share)).serve (setting F κ) x (m, a, W)) := by
      cases late
      exacts [leaves_weak (serve_early _ _ (e.resolve_left nofun) (v.resolve_left nofun) _) fun _ => .inr,
        leaves_weak (leaves_true _) fun _ _ => .inl rfl]
    exact (simJudge ..).mono (leaves_post (post := fun y y' w => Post g _ _ (y, w.1) (y', w.2)) (serve_sim k d x)
      (leaves_and (u.serve _ _ x _) late')) fun _ _ _ h => h.2.imp id fun c => ⟨c.1, c.2.1, h.1.1, h.1.2, c.2.2⟩
  · rintro y c _ κ ρ m ⟨a, W⟩ b ⟨t, r⟩ ⟨e, d⟩ ⟨u, -, k⟩
    have same : keeper y c.1 = y.kept c.1 := by cases y <;> rfl
    have k' : Rel g (setting F κ) (κ, c.2.2.share) W m a t b r := k.share fun i h => by
      split at d
      · exact congrFun d.2 i
      · obtain ⟨n, -, -, v, d⟩ := d
        exact (congrFun d i).trans (update_of_ne (fun q => n (by rw [← q, u.held, h])) ..)
    refine ⟨u.stored e ?_, .inl rfl, ?_⟩
    · rw [same]; split at d <;> rename_i q <;> rw [q]; exacts [d.1, d.2.2.1]
    · have st := Step.stored (setting F κ) (m := m) y c.1 fun p q => by
        rw [same] at q; rw [q] at d; exact u.none.1 d.1
      rw [Memory.stored_eq] at st ⊢
      exact k'.still st rfl (fun _ _ _ => rfl) rfl rfl rfl rfl rfl
  · rintro y _ κ ρ m s b w ⟨u, v, k⟩
    exact ⟨u, v, k.early (v.resolve_left nofun) (v.resolve_left nofun).good⟩
  · rintro d name _ κ ρ m s b w ⟨u, v, k⟩
    exact ⟨u.dealt name, .inl rfl, k.early (v.resolve_left nofun) ((v.resolve_left nofun).dealt name)⟩
  · rintro o _ κ ρ m s b ⟨t, r⟩ ⟨-, -, k⟩
    refine pure_le fun h => ?_
    have := k.tossed.bad; have e := k.seals; have e' := k.pads
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', e, e'] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.1, by simp [h.2], h.1.2.1.2⟩, this⟩
  · intro κ x m s t d r l
    have st := flags (lawWith_leaves (serve_step _ (sealing _ κ) x m s) t r l)
    exact d.imp st.1 (.imp (.imp st.2) fun c => clash_stays g g' c r l)
  iterate 2 exact fun _ _ _ _ d r l => d.imp_right (.imp_right fun c => clash_stays g g' c r l)
  · intro o m s t d
    refine le_antisymm ((pure_le (b' := false) ?_).trans (by simp)) zero_le
    rcases d with d | ⟨c, d⟩ | d <;> simp_all [Memory.Clean]
    exact fun _ _ n => nomatch (n c).symm.trans d
  · rintro _ κ a rfl
    have n (c : L.Place) := (hL c).1
    exact ⟨tied_start, .inr (early_start n), rfl, rfl, rfl, good_start n, sealing_start,
      ⟨nofun, nofun, nofun, nofun, zero_le⟩, nofun, fun _ _ => rfl⟩
abbrev law (L : Line) := laws (Table'.law (L := L)) (Table'.law (L := L))
variable (L) in
def leftPart : Up.Part ((committed L S F rel).comp (Commit.last _)) (law L) where
  e | .inl (.top z) => .inr (.top z) | .inl (.own z) => .inr (.own z) | .inl (.seal z) => .inl (.seal z) | .inl (.coin z) => .inl (.coin z)
    | .inl (.gate z) => .inl (.gate z) | .inl (.pad c z) => .inl (.pad c z) | .inl (.place z) => .inl (.place z) | .inl (.deal z) => .inl (.deal z)
    | .inl (.fresh z) => .inl (.fresh z) | .inr (.inl z) => .inl (.top z) | .inr (.inr z) => .inl (.own z)
  m | .inl (.top _) | .inl (.own _) | .inl (.seal _) | .inl (.coin _) | .inl (.gate _) | .inl (.pad ..) | .inl (.place _) | .inl (.deal _)
    | .inl (.fresh _) | .inr (.inl _) | .inr (.inr _) => id
  inj := by rintro (a | a | a) (b | b | b) h <;> (try cases a) <;> (try cases b) <;> cases h <;> rfl
  law | .inl (.top _) | .inl (.own _) | .inl (.seal _) | .inl (.coin _) | .inl (.gate _) | .inl (.pad ..) | .inl (.place _) | .inl (.deal _)
      | .inl (.fresh _) | .inr (.inl _) | .inr (.inr _) => PMF.map_id _
variable (L) in
def rightPart : Up.Part ((tossing L S F rel).comp (Toss.real coins)) (law L) where
  e | .inl (.top z) => .inl (.top z) | .inl (.own z) => .inl (.own z) | .inl (.seal z) => .inl (.seal z) | .inl (.coin z) => .inr (.coin z)
    | .inl (.gate z) => .inl (.gate z) | .inl (.pad c z) => .inl (.pad c z) | .inl (.place z) => .inl (.place z) | .inl (.deal z) => .inl (.deal z)
    | .inl (.fresh z) => .inl (.fresh z) | .inr z => .inl (.coin z)
  m | .inl (.top _) | .inl (.own _) | .inl (.seal _) | .inl (.coin _) | .inl (.gate _) | .inl (.pad ..) | .inl (.place _) | .inl (.deal _)
    | .inl (.fresh _) | .inr _ => id
  inj := by rintro (a | a) (b | b) h <;> (try cases a) <;> (try cases b) <;> cases h <;> rfl
  law | .inl (.top _) | .inl (.own _) | .inl (.seal _) | .inl (.coin _) | .inl (.gate _) | .inl (.pad ..) | .inl (.place _) | .inl (.deal _)
      | .inl (.fresh _) | .inr _ => PMF.map_id _
end Wait
theorem waits : Waits := fun L S E F rel B hL => by
  have : ∀ z : Table' L ⊕ Table' L, Countable (Two Table'.Ans Table'.Ans z) := fun | .inl z | .inr z => Wait.countable z
  beta_reduce
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (Wait.leftPart L S F rel) (Wait.rightPart L S F rel) B B fun G => ?_
  convert Wait.worth S F rel (fun z => G (.inl z)) (fun z => G (.inr z)) hL B using 2
  · refine (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((Up.fix_on ..).trans ?_) (funext fun z => by cases z <;> rfl))
    exact congrArg (Up.Fix.on · _ _ _) (funext fun z => by cases z <;> rfl)
  · exact (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (Up.fix_on ..) (funext fun z => by cases z <;> rfl))
end Graupel.Reshare.Moves.Wide
