import RobustTables.Witness.Chain.Played.Plan
import RobustTables.Witness.Batches.Run.Rounds
import RobustTables.Witness.Batches.Run.Chance
import RobustTables.Proof.Batches.Program

/-! # An honest batch ends with all results taken, on one view and one table of streams -/
noncomputable section
namespace RobustTables.Chain.Witness.Played
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools RobustTools.Extra RobustTools.Witness.Batch
open SeedEngine.Proof.Honest hiding loc Loc
open RobustTables.Batch RobustTables.Batch.Witness.Run
open RobustTables.Batch.Leaves (zero_bind)
namespace Preparing
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {X : Rules F ∅ C'} {α β : Type}
  {Q : Type} {A : Q → Type} {N : ℕ} {late : Bool} {W : Ports E Q A} {key : Key} {υ : F.Dg → Finset p.Party → F.Rounds} {g : Fn E} {h : Host E A}
  {c : Choice Y E} {t : (F.setting ∅ C').Table × E.Marks} {s : Home Y} {e : E.Mem × E.Held} {lead : p.Party} {ν notes : p.Party → F.Dg}
  {v : (F.setting ∅ C').View}

/-! ## The coordinator is plain -/
theorem plain_all {S : Finset p.Party} {z : p.Party → β} {f : p.Party → Batch.Player Y E β} (k : ∀ j, Plain (f j)) : Plain (Batch.Witness.Run.all S z f) := by
  rw [Batch.Witness.Run.all]
  induction S.toList generalizing z with
  | nil => trivial
  | cons j l ih => rw [List.foldlM_cons]; exact zero_bind (Calls.map (k j)) fun _ => ih
theorem plain_post (j : p.Party) (z : Post E) : Plain (post (Y := Y) j z) := Calls.map (Calls.call_zero rfl 0)
theorem plain_tally (κ o) : Plain (Batch.Witness.Run.tally c κ o) :=
  zero_bind (Calls.call_zero rfl 0) fun _ => zero_bind (plain_all fun _ => plain_post ..) fun _ => plain_all fun _ => plain_post ..
theorem plain_rounds (notes) : ∀ n r d o, Plain (Batch.Witness.Run.rounds X c notes n r d o)
  | 0, _, _, _ => trivial
  | n + 1, _, _, _ => zero_bind (Calls.call_zero rfl 0) fun _ => zero_bind (plain_all fun _ => plain_post ..) fun _ => plain_rounds notes n ..
theorem plain_preparing : Plain (preparing X c) :=
  zero_bind (Calls.call_zero rfl 0) fun _ => zero_bind (Calls.call_zero rfl 0) fun _ => zero_bind (plain_all fun _ => Calls.map (Calls.call_zero rfl 0)) fun _ =>
    zero_bind (Calls.call_zero rfl 0) fun _ => zero_bind (plain_all fun _ => Calls.call_zero rfl 0) fun _ => zero_bind (plain_tally ..) fun _ =>
      zero_bind (plain_rounds ..) fun _ => zero_bind (plain_tally ..) fun _ => zero_bind (plain_all fun _ => plain_post ..) fun _ =>
        zero_bind (plain_all fun _ => Calls.call_zero rfl 0) fun _ => trivial

/-! ## The last steps, with what they leave -/
variable (b : Behind X W h)
include b
/-- The last tally, with the locks. Each run stands on the last view. -/
theorem goes_latch {o} (st : Steady υ c t s e) (zero : ∀ y ∈ (frame (E := E) X.profile true (c.prog X) v).rings, ∑ j ∈ c.o.crew, entry X υ c t lead ν j true v y = 0)
    (hs : ∀ j ∈ c.o.crew, Committed X υ g c t lead ν j true v notes (o j) (loc v.rid j s e)) :
    Goes X N late W key υ g h (Batch.Witness.Run.tally c (v.rid, some v.now) o) s e fun r s e => Steady υ c t s e ∧
      ∀ j ∈ c.o.crew, Latched X g c ν j v notes (r j) (loc v.rid j s e) ∧ ∃ a, (loc v.rid j s e).live 1 = some { (pl X υ c lead).live ν j v with sent := a } := by
  refine goes_roots (k := true) b st hs zero fun ρ l s e st fit hs => ?_
  refine (goes_all (loc v.rid) (I := Steady υ c t)
    (D := fun j r y => Latched X g c ν j v notes r y ∧ ∃ a, y.live 1 = some { (pl X υ c lead).live ν j v with sent := a })
    (B := fun j y => (l j).1 = entry X υ c t lead ν j true v ∧ Seated X υ g c t lead ν j true v notes (some ρ) (l j).2 y)
    (fun j _ s ⟨m, u⟩ st ⟨en, ho, ⟨n, co⟩, ⟨full, se⟩, ⟨x, li⟩, ⟨y, re⟩⟩ => goes_lock b ho.1 ho.2 ?_) st hs).mono fun r s e z => ⟨z.1, z.2.1⟩
  refine sure_lock co rfl se rfl ⟨id, id⟩ (Prod.ext en rfl) fit re.1 fun m' nx same => ⟨⟨_, rfl⟩, fun s' ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, a₆, a₇⟩ =>
    ⟨⟨a₁ ▸ st.key, a₂ ▸ st.fixed, st.hid, st.known⟩, ⟨⟨⟨(congrFun₂ a₄ j 1).trans ho.1, ?_, ?_⟩, ⟨_, nx.run⟩, ⟨_, li⟩, re.2⟩, _, li⟩, fun l ne => ?_⟩⟩
  · simp only [loc, a₆, update_self]
  · simp only [loc, a₇, update_self]
  · simp only [loc, a₃, a₄, a₅, a₆, a₇, update_of_ne ne, nx.runs l ne, next_other nx ne, same]
/-- A party takes its result. -/
theorem goes_collect {j Φ rid o out} (run : s.runs j 1 = some (rid, o)) (locked : s.front.stage j (Y.lot rid o.crew) = .locked) (under : s.under j (Y.lot rid o.crew) = 1)
    (ho : e.2.out j 1 = some out) (a : ∀ s' : Home Y, s'.salts = s.salts ∧ s'.runs = s.runs ∧ s'.under = s.under →
      s'.front.stage = update s.front.stage j (update (s.front.stage j) (Y.lot rid o.crew) .ready) →
      s'.has = update s.has j (s.has j ∪ {y | o.Makes Y rid y}) → s'.mine = update s.mine j (learn Y (s.mine j) rid o.crew out) →
      s'.takers = update s.takers (Y.lot rid o.crew) (insert j (s.takers (Y.lot rid o.crew))) → Φ True s' e) :
    Goes X N late W key υ g h (asks (.collect j 1)) s e Φ := by
  refine goes_asks ?_
  simp only [Batch.turn, run, Option.elim, if_pos (And.intro locked under)]
  refine .bind (always_ask b ?_)
  obtain ⟨m, u⟩ := e
  rw [show host X.profile (.inr (.result j 1)) (m, u) = pure (.result (u.out j 1), m, u) from rfl, show u.out j 1 = _ from ho]
  cases late
  · exact a _ ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl
  · exact Batch.Witness.Run.Always.bind (Batch.Witness.Run.Always.map (always_party fun _ => a _ ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl))

/-- The whole batch. -/
theorem goes_preparing (fits : c.Fits X) (miss : Misses (c.prog X) g) {ε} (J : Joined Y E X ε) (hk : KeyTest key.2) :
    Goes X N late W key υ g h (preparing X c) {} (begin t) fun y s e => ∃ ν, Taken X { c.o with salt := ν } y s e := by
  have ok := MoulinTables.Run.setting_ok F J.one J.fine.sub
  have gd (ν) := ((programGood p F ∅ C' X J.frame J.rules J.fine.ok.holders.2.1.ge).1.good _ _ (parse_eq fits ν)).1
  have sh := (gd c.o.salt).shape
  obtain ⟨lead, -⟩ : c.o.crew.Nonempty := card_pos.1 (Nat.succ_pos _ |>.trans_le sh.preparers.2)
  refine .bind (goes_asks ?_)
  simp only [Batch.turn, if_neg not_false, if_pos hk]
  refine always_pure (Goes.bind (goes_asks ?_))
  simp only [Batch.turn, Option.isSome_none, Bool.false_eq_true, if_false]
  refine .map (always_ask b ?_)
  refine sure_fix ?_
  refine (goes_all (fun j s e => (s.salts j, e.2.count j, e.2.salt j)) (B := fun _ l => l.1 = 0 ∧ l.2.1 = 0) (D := fun _ r l => l = (1, 1, some r))
    (I := fun s e => Steady υ c t s e ∧ e.1 = .start ∧ s.front.stage = fun _ _ => .fresh) (fun j _ s ⟨m, u⟩ ⟨st, a₁, a₂⟩ ⟨x, y⟩ => .map (goes_asks ?_))
    ⟨⟨Option.some_ne_none _, rfl, rfl, rfl⟩, rfl, rfl⟩ fun _ _ => ⟨rfl, rfl⟩).seq fun ν s ⟨m, u⟩ ⟨⟨st, a₁, a₂⟩, d, _⟩ => ?_
  · rw [Batch.turn, if_neg st.key]
    refine .map (always_ask b ?_)
    exact sure_draw (notMem_empty j) (by rw [show u.known = _ from st.known]; rfl) fun z => ⟨⟨⟨st.key, st.fixed, st.hid, st.known⟩, a₁, a₂⟩, by simp_all [Batch.Witness.Run.digest], fun l ne => by simp [update_of_ne ne]⟩
  refine .bind (goes_hash b ?_)
  set rid : F.Dg := g (.inl (.name (.inr (c.ask { c.o with salt := ν })))) with hr
  refine (goes_all (loc rid) (I := Steady υ c t) (D := fun j => Committed X υ g c t lead ν j false ⟨rid, []⟩ fun _ => rid)
    (B := fun j l => l.salts = 1 ∧ l.count = 1 ∧ l.salt = some (ν j) ∧ l.stage = (fun _ => .fresh) ∧ l.seat = (fun _ => none) ∧ l.noted = none)
    (fun j hj s ⟨m, u⟩ st ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ => goes_asks ?_) st fun j hj => ?_).seq fun o s e ⟨st, d, _⟩ => ?_
  · rw [Batch.turn, if_pos ⟨st.fixed, st.key⟩]
    refine .map (always_ask b (sure_start x₂ (parse_eq fits ν) ⟨hj, x₃, trivial, fun _ _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim⟩ (fun _ _ => rfl) ?_))
    change s.salts j = 1 at x₁
    simp only [fits.asks, x₁]
    refine sure_seated (k := false) (v := ⟨rid, []⟩) (lead := lead) (s := { s with runs := update s.runs j (update (s.runs j) 1 (some (rid, { c.o with salt := ν }))) })
      ⟨st.key, st.fixed, st.hid, st.known⟩ hj (congrFun x₅ _) (put_self u.runs j 1 _) ⟨by simp [loc], congrFun x₄ _⟩ ⟨x₆, fun _ => congrFun x₅ _⟩ fun d m' x k =>
      ⟨⟨st.key, st.fixed, st.hid, st.known⟩, x _ rfl, fun l ne => (k l ne).trans ?_⟩
    simp only [loc, Setting.put, update_of_ne ne]
  · have := d j hj
    dsimp only at a₁
    subst a₁
    exact ⟨congrArg (·.1) this, congrArg (·.2.1) this, congrArg (·.2.2) this, congrFun a₂ j, rfl, rfl⟩
  have lt : 0 < (c.prog X).last := sh.depth.trans (depth_le_last _)
  refine (goes_join b st lt d).seq fun o s e ⟨st, d, z⟩ => ?_
  refine (goes_rounds (v := ⟨rid, []⟩) b ok sh fits miss _ (zero_add _) (by exact along_first (p := pl X υ c lead) sh rid) st (fun j hj => (if_pos lt).mpr (d j hj)) z).seq
    fun ⟨_, o'⟩ s e ⟨v, a, e₁, e₂, e₃, al, st, d⟩ => ?_
  dsimp only at e₁ e₃ d ⊢
  subst e₃
  rw [← e₁] at d ⊢
  refine (goes_latch b st (check_zero ok (gd ν) (plan_fits fits) not_nonempty_empty al e₂ _) d).seq fun l s e ⟨st, d⟩ => ?_
  have opens j hj := (d j hj).1.opens
  let T := t.1.mix (known υ c (c.prog X))
  let out (j : p.Party) (a) := Live.result { (pl X υ c lead).live ν j v with sent := a } T j
  let lot := Y.lot v.rid c.o.crew
  let Out (j : p.Party) (y : Loc E) : Prop := (y.runs 1 = some (v.rid, { c.o with salt := ν }) ∧ y.stage lot = .locked ∧ y.under lot = 1) ∧ ∃ a, y.out 1 = some (out j a)
  refine (goes_all (loc v.rid) (I := Steady υ c t)
    (B := fun j y => Latched X g c ν j v _ (l j) y ∧ ∃ a, y.live 1 = some { (pl X υ c lead).live ν j v with sent := a }) (D := fun j _ => Out j)
    (fun j _ s ⟨m, u⟩ st ⟨⟨ho, ⟨k, co⟩, _, _⟩, a, li⟩ => goes_post b (sure_ready co rfl li opens ⟨nofun, ⟨st.key, st.fixed, st.hid, st.known⟩,
      ⟨ho, a, (put_self u.out j 1 _).trans (congrArg (fun T => some (Live.result _ T j)) (st.table _))⟩, fun l ne => by
      simp only [loc, Mem.put, Setting.put, update_of_ne ne]⟩)) st d).seq fun _ s e z => ?_
  refine (goes_all (fun j s e => (loc v.rid j s e, s.mine j, j ∈ s.takers lot)) (I := fun _ _ => True) (B := fun j y => Out j y.1)
    (D := fun j _ y => (y.1.stage lot = .ready ∧ y.1.under lot = 1 ∧ y.2.2 ∧ ∀ x, c.o.Makes Y v.rid x → x ∈ y.1.has) ∧
      ∃ a m, y.1.out 1 = some (out j a) ∧ y.2.1 = learn Y m v.rid c.o.crew (out j a))
    (fun j _ s e _ ⟨ho, a, x⟩ => goes_collect b ho.1 ho.2.1 ho.2.2 x fun s' ⟨a₁, a₂, a₃⟩ a₄ a₅ a₆ a₇ =>
      ⟨trivial, ⟨⟨?_, ?_, ?_, fun y hy => ?_⟩, a, s.mine j, x, ?_⟩, fun l ne => ?_⟩)
    trivial z.2.1).seq fun r s e z => always_pure ⟨ν, fun j hj => (z.2.1 j hj).1, v, T, rfl, rfl, fun j hj => ?last⟩
  case last =>
    obtain ⟨a, m, x, y⟩ := (z.2.1 j hj).2
    exact ⟨_, m, by rw [fits.layout]; rfl, rfl, rfl, rfl, rfl, x, y⟩
  · simp only [loc, a₄, update_self, lot]
  · exact (congrFun₂ a₃ j lot).trans ho.2.2
  · simp only [a₇, lot, update_self]; exact mem_insert_self ..
  · simp only [loc, a₅, update_self]; exact .inr hy
  · simp only [a₆, update_self]
  · simp only [loc, a₁, a₂, a₃, a₄, a₅, a₆, a₇, update_of_ne ne, lot, update_self, mem_insert, ne, false_or]
end Preparing

theorem prepares : Prepares := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b J fits miss hk =>
  ⟨Preparing.plain_preparing, Preparing.goes_preparing b fits miss J hk⟩

end RobustTables.Chain.Witness.Played
