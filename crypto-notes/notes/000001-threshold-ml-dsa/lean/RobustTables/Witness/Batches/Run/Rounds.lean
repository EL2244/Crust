import RobustTables.Witness.Batches.Run.Phases
import MoulinTables.Proof.Engine.Rules

/-! # An honest run of a batch on messages: the rounds, and the whole run -/
noncomputable section
namespace RobustTables.Batch.Witness.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools RobustTools.Extra RobustTools.Witness.Batch
open SeedEngine.Proof.Honest
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {X : Rules F ∅ C'} {α β : Type}
  {Q : Type} {A : Q → Type} {N : ℕ} {late : Bool} {W : Ports E Q A} {key : Key} {υ : F.Dg → Finset p.Party → F.Rounds} {g : Fn E} {h : Host E A}
  {c : Choice Y E} {t : (F.setting ∅ C').Table × E.Marks} {s : Home Y} {e : E.Mem × E.Held} {lead : p.Party} {ν notes : p.Party → F.Dg}
  {v : (F.setting ∅ C').View} {a : F.Values}

theorem parse_eq (fits : c.Fits X) (ν) : X.profile.parse (.inr (c.ask { c.o with salt := ν })) = some (req X c ν) :=
  (congrArg (Option.map _) (fits.asks ν)).trans (by rw [Option.map_some, fits.layout]; rfl)
theorem plan_fits (fits : c.Fits X) : (pl X υ c lead).Fits X.profile :=
  ⟨fun ν _ => parse_eq fits ν, fun _ x => x.elim, fun _ _ => trivial, fun _ _ x => x.elim, (fun _ _ _ _ x => nomatch x), fun r m _ _ _ => (fits.reads r m _).1, fits.back⟩
theorem gather_eq (o : p.Party → E.Answer) : (c.gather X fun j => sent (o j)) = sums (pl X υ c lead) v a fun j => .round (sent (o j)) := by
  funext y
  cases y with
  | prog x =>
    refine (if_neg fun ⟨x', _, _, _, _, _, z, r⟩ => ?_).symm
    cases z
    change c.o.role _ x = _ at r
    cases x <;> simp only [Request.role, Frame.Order.role] at r <;> (try split_ifs at r) <;> cases r
  | _ => rfl

variable (b : Behind X W h) (ok : (F.setting ∅ C').Ok) (sh : (c.prog X).Shape X.profile) (fits : c.Fits X) (miss : Misses (c.prog X) g)
variable (X υ g c t lead ν) in
/-- The preparer has spoken on the view, or has committed after the last round. -/
def Stands (v : (F.setting ∅ C').View) (a : F.Values) (notes : p.Party → F.Dg) (j : p.Party) (r : E.Answer) (l : Loc E) : Prop :=
  if v.len < (c.prog X).last then Speaking X υ g c t lead ν j v a notes r l else Committed X υ g c t lead ν j true v notes r l
include b ok sh fits miss
theorem goes_rounds (n : ℕ) {o} (len : v.len + n = (c.prog X).last) (al : Along (pl X υ c lead) t.1 v a) (st : Steady υ c t s e)
    (hs : ∀ j ∈ c.o.crew, Stands X υ g c t lead ν v a notes j (o j) (loc v.rid j s e)) (out : ∀ j ∉ c.o.crew, o j = .refused) :
    Goes X N late W key υ g h (rounds X c notes n (v.len + 1) v.now o) s e fun r s e => ∃ v' a', v'.rid = v.rid ∧ v'.len = (c.prog X).last ∧ r.1 = v'.now ∧
      Along (pl X υ c lead) t.1 v' a' ∧ Steady υ c t s e ∧ ∀ j ∈ c.o.crew, Committed X υ g c t lead ν j true v' notes (r.2 j) (loc v'.rid j s e) := by
  induction n generalizing v a o s e with
  | zero => exact ⟨v, a, rfl, len, rfl, al, st, fun j hj => (if_neg (by omega)).mp (hs j hj)⟩
  | succ n ih =>
    have lt : v.len < (c.prog X).last := by omega
    replace hs j hj := (if_pos lt).mp (hs j hj)
    have ho (j) : (Sent.round (sent (o j))).msg = if j ∈ (pl X υ c lead).prog.targets then msgOf (pl X υ c lead) t.1 ν v a j ((0 : p.Party → _) j) else 0 := by
      by_cases hj : j ∈ c.o.crew
      · exact (hs j hj).said.trans (if_pos hj).symm
      · rw [out j hj]; exact (if_neg hj).symm
    refine .bind (goes_hash b ?_)
    rw [gather_eq (υ := υ) (lead := lead) (v := v) (a := a)]
    set m := (c.prog X).keep (v.len + 1) (sums (pl X υ c lead) v a fun j => .round (sent (o j))) with hm
    set y : F.Dg × (F.setting ∅ C').Coins × (F.setting ∅ C').Tail := g (.inl (.chain (v.len + 1) v.now (c.write m notes))) with hy
    let v' := v.snoc m (y.1, (c.prog X).coins (v.len + 1) y.2)
    have len' : v'.len = v.len + 1 := len_snoc ..
    have al' : Along (pl X υ c lead) t.1 v' _ := along_step ok sh (plan_fits fits) al ho _ 0 (z' := 0) (fun _ _ _ => rfl) y.1
    refine (goes_all (loc v.rid) (I := Steady υ c t) (B := fun j => Speaking X υ g c t lead ν j v a notes (o j))
      (D := Stands X υ g c t lead ν v' (more (pl X υ c lead) v a fun j => .round (sent (o j))) notes)
      (fun j hj s ⟨m', u⟩ st ⟨hm', ⟨k, nt, co, hn⟩, li, _, ⟨z, no⟩, free⟩ => goes_post b ?_) st hs).seq fun o' s e ⟨st, d, z⟩ => ?_
    · refine sure_reply (notes := notes) co rfl li (by split_ifs with x; exacts [(fits.reads 0 _ _).2, hn x]) (congrArg (Option.map _) no.1) rfl (fits.reads _ _ _).1
        (keep_keep ..) (fun x w o => lists_stand sh ho w o) (fun _ _ => trivial) (fun ⟨r, _, _, _, x⟩ => miss _ _ _ r x) ?_
      change if v'.len < (c.prog X).last then _ else _
      unfold Stands
      split_ifs with lt'
      · refine ⟨nofun, ⟨st.key, st.fixed, st.hid, st.known⟩, ⟨hm', ⟨_, _, put_self m'.runs j 1 _, fun _ => rfl⟩, put_self u.runs j 1 _, ?_, ⟨z, no⟩, free⟩, fun l ne => ?_⟩
        · rw [msgOf, tab_eq, ← st.table]; rfl
        · simp only [loc, Mem.put, Setting.put, update_of_ne ne]
      · refine sure_seated (k := true) (v := v') (s := s) ⟨st.key, st.fixed, st.hid, st.known⟩ hj (free _) (put_self u.runs j 1 _) hm' ⟨z, no⟩ fun d m'' x k =>
          ⟨nofun, ⟨st.key, st.fixed, st.hid, st.known⟩, x _ rfl, fun l ne => (k l ne).trans ?_⟩
        simp only [loc, Setting.put, update_of_ne ne]; rfl
    · have := ih (v := v') (by omega) al' st d z
      rw [len', show v'.now = y.1 by simp [v', View.snoc, View.now]] at this
      exact this

omit ok sh
/-- The whole run. -/
theorem goes_coordinator (good : ProgramGood) {ε} (J : Joined Y E X ε) (hk : KeyTest key.2) :
    Goes X N late W key υ g h (coordinator X c) {} (begin t) fun r s _ => Collected c (r, s) := by
  have ok := MoulinTables.Run.setting_ok F J.one J.fine.sub
  have gd (ν) := ((good p F ∅ C' X J.frame J.rules J.fine.ok.holders.2.1.ge).1.good _ _ (parse_eq fits ν)).1
  have sh := (gd c.o.salt).shape
  obtain ⟨lead, -⟩ : c.o.crew.Nonempty := card_pos.1 (Nat.succ_pos _ |>.trans_le sh.preparers.2)
  refine .bind (goes_asks ?_)
  simp only [turn, if_neg not_false, if_pos hk]
  refine always_pure (Goes.bind (goes_asks ?_))
  simp only [turn, Option.isSome_none, Bool.false_eq_true, if_false]
  refine .map (always_ask b ?_)
  refine sure_fix ?_
  refine (goes_all (fun j s e => (s.salts j, e.2.count j, e.2.salt j)) (B := fun _ l => l.1 = 0 ∧ l.2.1 = 0) (D := fun _ r l => l = (1, 1, some r))
    (I := fun s e => Steady υ c t s e ∧ e.1 = .start ∧ s.front.stage = fun _ _ => .fresh) (fun j _ s ⟨m, u⟩ ⟨st, a₁, a₂⟩ ⟨x, y⟩ => .map (goes_asks ?_))
    ⟨⟨Option.some_ne_none _, rfl, rfl, rfl⟩, rfl, rfl⟩ fun _ _ => ⟨rfl, rfl⟩).seq fun ν s ⟨m, u⟩ ⟨⟨st, a₁, a₂⟩, d, _⟩ => ?_
  · rw [turn, if_neg st.key]
    refine .map (always_ask b ?_)
    exact sure_draw (notMem_empty j) (by rw [show u.known = _ from st.known]; rfl) fun z => ⟨⟨⟨st.key, st.fixed, st.hid, st.known⟩, a₁, a₂⟩, by simp_all [digest], fun l ne => by simp [update_of_ne ne]⟩
  refine .bind (goes_hash b ?_)
  set rid : F.Dg := g (.inl (.name (.inr (c.ask { c.o with salt := ν })))) with hr
  refine (goes_all (loc rid) (I := Steady υ c t) (D := fun j => Committed X υ g c t lead ν j false ⟨rid, []⟩ fun _ => rid)
    (B := fun j l => l.salts = 1 ∧ l.count = 1 ∧ l.salt = some (ν j) ∧ l.stage = (fun _ => .fresh) ∧ l.seat = (fun _ => none) ∧ l.noted = none)
    (fun j hj s ⟨m, u⟩ st ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ => goes_asks ?_) st fun j hj => ?_).seq fun o s e ⟨st, d, _⟩ => ?_
  · rw [turn, if_pos ⟨st.fixed, st.key⟩]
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
  have opens j hj := (d j hj).opens
  let Out (y : Loc E) : Prop := (y.runs 1 = some (v.rid, { c.o with salt := ν }) ∧ y.stage (Y.lot v.rid c.o.crew) = .locked ∧ y.under (Y.lot v.rid c.o.crew) = 1) ∧
    ∃ out, y.out 1 = some out
  refine (goes_all (loc v.rid) (I := fun _ _ => True) (B := fun j => Latched X g c ν j v _ (l j)) (D := fun _ _ => Out)
    (fun j _ s ⟨m, u⟩ _ ⟨ho, ⟨k, co⟩, ⟨L, li⟩, _⟩ => goes_post b (sure_ready co rfl li opens ⟨nofun, trivial, ⟨ho, _, put_self u.out j 1 _⟩, fun l ne => by
      simp only [loc, Mem.put, Setting.put, update_of_ne ne]⟩)) trivial d).seq fun _ s e z => ?_
  refine (goes_all (loc v.rid) (I := fun _ _ => True) (B := fun _ => Out)
    (D := fun j r y => r ∧ y.stage (Y.lot v.rid c.o.crew) = .ready ∧ ∀ x, c.o.Makes Y v.rid x → x ∈ y.has)
    (fun j _ s e _ ⟨ho, out, x⟩ => goes_collect b ho.1 ho.2.1 ho.2.2 x fun s' ⟨a₁, a₂, a₃⟩ a₄ a₅ => ⟨trivial, ⟨trivial, ?_, fun y hy => ?_⟩, fun l ne => ?_⟩)
    trivial z.2.1).mono fun r s e z => ⟨v.rid, z.2.1⟩
  · simp only [loc, a₄, update_self]
  · simp only [loc, a₅, update_self]; exact .inr hy
  · simp only [loc, a₁, a₂, a₃, a₄, a₅, update_of_ne ne]

end RobustTables.Batch.Witness.Run
