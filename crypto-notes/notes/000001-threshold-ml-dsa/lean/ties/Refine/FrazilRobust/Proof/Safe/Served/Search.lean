import Refine.FrazilRobust.Proof.Safe.Served.Basic
import Refine.FrazilRobust.Proof.Safe.Served.Replied
/-! # The search in a dead batch -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.relay (Relay)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.dispute (Search)
open frazil.batch (Lift Kits)
open frazil_robust.batch (Layout Opening)
open frazil_robust.watch (Watch Next Inquiry)
open seed_engine.firm.dispute (Basic)
open seed_engine.store (Data)
open Refine.SeedEngineFirm.Dispute
variable [X : Ext] {aes : Cipher} {t : Terms} {u : items.Source} {L : Layout} {G : Plan} {s : Search} {aid : dead.Aid}

omit X in
theorem bytesOf_le (b : Bytes) : (bytesOf b).val.length ≤ b.length := by
  rw [bytesOf_eq, Script.vec]; split <;> simp
omit X in
/-- The case and the sheets of a call for accounts. -/
theorem case_lt {α : Type} {l : List (ℕ × α)} {y} (f : List.Forall₂ (fun x => Cased t x.1) l y) :
    (bytesOf (y.getLast?.elim [] (·.1))).val.length < 2 ^ 24 := (bytesOf_le _).trans_lt (by
  cases e : y.getLast? with
  | none => simp
  | some a => obtain ⟨_, -, k⟩ := from_left f (List.mem_of_getLast? e); exact k.1.trans (by norm_num))
theorem inquiry_live {α : Type} {U ask case beside} {l : List α} {y} (hU : U < 2 ^ 32) (f : List.Forall₂ (fun x => Cased t x.1) ((rising U).zip l) y)
    (len : (rising U).length ≤ l.length) : LiveInquiry ⟨Script.set U, ask, case, beside, vec (y.map (·.2)), none⟩ := by
  have := rising_le U
  have := f.length_eq
  refine ⟨t, rising U, ?_, by rw [set_val hU]⟩
  rw [toVec_val (by simp at this ⊢; omega), ← List.map_fst_zip len, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact f.imp fun _ _ k => k.2
/-- A step of a search on the plan G, with the state s after it. -/
def Nexts (G : Plan) (s : Search) (aid : dead.Aid) : seed_engine.firm.dispute.Next → Prop
  | .Ask U x => U.val < 2 ^ G.terms.n.val ∧ x.val.length = 22 ∧ Seeking G s aid
  | .Key x => 147 ≤ x.val.length ∧ x.val.length < 2 ^ 14 ∧ Seeking G s aid
  | .End (.Named U) | .End (.Late U) => U.val < 2 ^ G.terms.n.val
  | .End .Order => True
  | .Accounts row l => l.val.length = (members (preparers G)).card ∧ ∀ d ∈ l.val,
      (row = .Join → ∃ v, AreRows (Batch.deg G) .K 1 d v) ∧ ∀ r, row = .Word r → r ∈ ringsOf G 0 ∧ ∃ v, AreRows (Batch.deg G) r 1 d v
theorem nexts_of {R T} [CommRing R] {C : Dead R T} {v : View R} {r y} (B : BatchPlan t u L G) (e : v.P = G) (ht : Tested C v)
    (rows : ∀ y d, C.Holds d [y] → ∃ z, AreRows (Batch.deg G) C.whole 1 d z) (h : IsNext C (Batch.deg G) r y.1) (w : y.1.Within G) (f : Formed C y)
    (k : Seeking G s aid) : Nexts G s aid r := by
  subst e
  have mem : C.whole ∈ ringsOf v.P 0 := by
    rw [← ht.2.1, View.t, getElem!_pos (SeedEngineFirm.tallies v.P)[0]!.tests.val _ ht.1]; exact List.mem_map_of_mem (List.getElem_mem _)
  have whole : IsWhole C.whole := by
    have := (tally_rings B).subset mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with q | q <;> rw [q] <;> trivial
  obtain ⟨y, _⟩ := y
  unfold Formed at f
  rcases r with ⟨U, x⟩ | x | ⟨row, l⟩ | _ | _ | _ <;> cases y <;> simp only [IsNext] at h
  · exact ⟨h.1 ▸ w.1, by simpa [← h.2] using w.2, k⟩
  · subst h; exact ⟨by simpa using f.1, by simpa using f.2, k⟩
  · obtain ⟨rfl, h⟩ := h
    refine ⟨h.length_eq.trans w, fun d m => ⟨?_, ?_⟩⟩
    · rintro rfl; exact f.elim
    · rintro _ rfl
      obtain ⟨rfl, rfl⟩ : _ = C.whole ∧ _ = C.whole := f
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      have := (List.forall₂_iff_get.1 h).2 i hi (h.length_eq ▸ hi)
      rw [Dead.IsLane, if_pos whole] at this
      exact ⟨mem, rows _ _ this⟩
  · exact h.trans_lt w
  · exact h.trans_lt w
  · trivial
theorem take_spec (B : BatchPlan t u L G) (h : Seeking G s aid) {R b} (hR : IsRoster R b) (U : U32) (x : Slice (Option (alloc.vec.Vec U8)))
    (hx : ∀ a, some a ∈ x.val → a.val.length < 2 ^ 56) : Search.take dead.Aid.Insts.Seed_engineFirmDisputeOuter s R aid U x ⦃ y =>
      y.2.plan = G ∧ Nexts G y.2 aid y.1 ⦄ := by
  obtain ⟨_, _, _, D, mk, v, W, n, on, bounds, rows, rfl, rules, shown, tested, full, outer, is⟩ := h
  refine spec_mono ((on v _ rules shown tested).2 _ _ aid s W n R b U x rfl full outer hR is hx) ?_
  rintro ⟨r, s'⟩ ⟨e1, -, e2, e3, k⟩
  refine ⟨e3.trans is.1.1, ?_⟩
  generalize n + _ = n' at k
  by_cases c : 32 < n'
  · rw [if_pos c] at k; obtain ⟨rfl, -⟩ := k; trivial
  rw [if_neg c] at k
  obtain ⟨a, -, walk⟩ := is.2.2.2.2.2
  exact nexts_of B rfl tested (rows _) k.1 ((bounds v _ rules shown tested).2.1 _ _ _ _ _ _ _ walk is.2.2.2.2.1 k.2.2.2.2.2.1)
    (formed_take walk is.2.2.2.2.1) ⟨_, _, _, D, mk, v, _, _, on, bounds, rows, rfl, e2 ▸ rules, shown, tested, e1 ▸ full, outer, k.2⟩
variable (O : Outside aes)
include O
/-- After a Join that has failed. -/
theorem join_spec {y : Relay} (h : FirmOk y.plan) (setup) {m} (hp : y.desk.passed = some false) (run : y.plan.run = false) (el : y.desk.log.val = [m])
    (lm : m.val.length = (members (preparers y.plan)).card) (hm : ∀ a ∈ m.val, 32 ≤ a.val.length) :
    Search.new y setup ⦃ x => x.1.plan = y.plan ∧ Nexts y.plan x.1 aid x.2 ⦄ := by
  unfold Search.new Search.begin seed_engine.relay.firm.Relay.passed seed_engine.relay.firm.Relay.into_parts
  simp only [hp, bind_tc_ok, uncurry_apply_pair, core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqBool.eq]
  refine spec_bind (cache_new O.1.words h.toFramed fun L m => line_names (h.lines L m).1) fun c _ => ?_
  rw [if_pos (by simp [run])]
  unfold Search.first
  dsimp only
  rw [if_pos (by simp [UScalar.eq_equiv, el])]
  simp only [bind_assoc]
  step as ⟨z, ez⟩
  obtain rfl : z = m := by simp [ez, el]
  refine spec_bind (joins_spec z.deref (by simpa using hm)) fun d hd => (spec_ok _).2 ⟨rfl, by simpa [lm] using hd.length_eq, fun a k => ⟨fun _ => ?_, nofun⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem k
  have := (List.forall₂_iff_get.1 hd).2 i hi (hd.length_eq ▸ hi)
  rw [Dead.IsLane, if_pos (by trivial)] at this
  obtain ⟨l, e, -, q⟩ := this
  rw [show d.val[i] = .K l from e]
  exact ⟨.k _, ⟨rfl, by simpa using congrArg List.length q, rfl⟩, nofun⟩
/-- After a last tally that has failed. -/
theorem new_spec {g} {y : Relay} {x m} (B : BatchPlan t u L y.plan) (sh : Shaped u L) (hg : FirmGroup g) (hu : IsSource g u)
    (K : SeedEngineFirm.Keeps y.plan y x) (F : Filled y.plan x) (full : x.views.length = Batch.rounds y.plan + 1) (hp : x.passed = some false)
    (em : x.log[Batch.rounds y.plan]! = m) (rev : Revealed y.plan (Batch.rounds y.plan) m false)
    (all : ∀ p < y.plan.publics.val.length, (x.publics p).There) (setup) : let A := epsilon (IsAid (heardIn y.publics) u L)
    Search.new y setup ⦃ z => z.1.plan = y.plan ∧ Nexts y.plan z.1 A z.2 ⦄ := by
  intro A
  have W := O.1.words
  have h := B.ok.1
  have two := (SeedEngineFirm.Proof.Bridge.batch_tally h B.ok.2.1).2.2.1
  have R := (replied_of K.engine.publics B all).1
  have hA : IsAid (heardIn y.publics) u L A := epsilon_spec ((spec_imp_exists (((describes_holds W _ _ y _ _ g u (hearing_holds.2 y) hg.row hu
    0#usize).1 L sh).2.2 R)).imp fun _ k => k.2)
  let b : Seen := ⟨y.plan, ⟨fun _ => .none, fun _ => .none, x.publics, fun _ => .none, []⟩, Slots.view y.desk.views.deref 0,
    Slots.view y.desk.views.deref, readsOf A, none⟩
  obtain ⟨outer, reads⟩ := outer_of B sh hg.row hu R hA W (b := b) rfl rfl
  have lv : y.desk.views.val.length = x.views.length := by simpa using congrArg List.length K.desk.1
  have rules : Dispute.Rules b y.desk.views.val.length :=
    ⟨⟨h, B.ok.2.1, by rw [lv, full]; exact Nat.le_succ _, B.sizes.1⟩, fun _ _ _ _ => F.values _, by simp [b, B.ok.2.2.2.2], reads⟩
  obtain ⟨i, hi, ei⟩ := failed_some h B.ok.2.1 (log := Dispute.logOf y.desk.log) (fun j => by
    rw [logOf_eq K, ← em]; simp [List.getD, List.getElem!_eq_getElem?_getD]; rfl) (em ▸ (F.log _ (by omega) (by omega)).2) rev
  have start {R T} [CommRing R] {D : ℕ → Dead R T} {mk} (on : SearchesOn D mk) (bounds : BoundsOn D)
      (rows : ∀ m y d, (D m).Holds d [y] → ∃ z, AreRows m (D m).whole 1 d z)
      (draws : ∀ m t n i, ∃ l j, (D m).draw t n i = some (l, j) ∧ l.length = n) (e : (ringsOf y.plan 0)[i]! = (D (Batch.deg y.plan)).whole) :
      Search.new y setup ⦃ z => z.1.plan = y.plan ∧ Nexts y.plan z.1 A z.2 ⦄ := by
    have T := tested_in (draws _) b hi e
    have fl := full_of h B.ok.2.1 K F full
    refine spec_mono ((on (viewIn _ b i) _ rules all T).1 y setup (K.desk.2.2.2.1.trans hp) rfl rfl fl (fun _ _ => rfl) rfl K.engine.publics ei) ?_
    rintro ⟨s, r⟩ ⟨k1, k2, k3, -, k4⟩
    exact ⟨k2.1.1, nexts_of B rfl T (rows _) k1 (bounds (viewIn _ b i) _ rules all T).1 trivial
      ⟨_, _, _, D, mk, viewIn _ b i, _, _, on, bounds, rows, rfl, k4 ▸ rules, all, T, k3 ▸ fl, outer, k2⟩⟩
  have S := (SeedEngineFirm.Proof.searches_holds _ aes O.1.cipher W).1
  have N := SeedEngineFirm.Proof.bounds_holds W
  have := (tally_rings B).subset (getElem!_pos (ringsOf y.plan 0) i hi ▸ List.getElem_mem hi : (ringsOf y.plan 0)[i]! ∈ _)
  have w22 : (deadL (Batch.deg y.plan)).whole = .L 22#usize := congrArg _ (UScalar.eq_of_val_eq Two.word22)
  rcases List.mem_pair.1 this with e | e
  · refine start S.1 N.1 ?_ (fun _ _ _ _ => ⟨_, _, rfl, by simp⟩) e
    rintro m y _ ⟨l, rfl, -, q⟩
    exact ⟨.k _, ⟨rfl, by simpa using congrArg List.length q, rfl⟩, nofun⟩
  · refine start S.2.2.2 N.2.2.2 ?_ (fun _ _ _ _ => ⟨_, _, rfl, List.length_map _ |>.trans List.length_range⟩) (e.trans w22.symm)
    rintro m y _ ⟨l, rfl, -, q⟩
    exact ⟨_, l, rfl, by simpa using congrArg List.length q, rfl⟩

/-- The row that the bytes name has the form of the claims. -/
theorem row_ok (B : BatchPlan t u L G) {row l} (h : Nexts G s aid (.Accounts row l)) :
    Ends (rowIn u G (askBytes row)) fun r => ∀ d ∈ l.val, RowOk (degreeOf t) r (some d) := by
  refine (rowIn_ends O B _).mono fun r k d m => ?_
  obtain ⟨a, b⟩ := h.2 d m
  rw [Batch.deg, B.ok.2.2.1] at a b
  cases r with
  | Join => cases row <;> simp [askBytes, le] at k; exact fun _ e => by cases e; exact a rfl
  | Word r =>
    cases row <;> simp only [askBytes] at k
    case Word r' =>
      obtain ⟨mem, v⟩ := b r' rfl
      clear a b
      obtain ⟨-, lt, rfl⟩ := k
      have n (c : ℕ) (hc : c < 2) : number (((le 1 1 ++ le 4 c ++ le 4 0).drop 1).take 4) = c := by
        obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
        all_goals decide
      rw [n _ (by split <;> omega)] at lt ⊢
      have sub := tally_rings B
      generalize ringsOf G 0 = l at *
      have : l[if r' = .K then 0 else 1]! = r' ∧ (r' = .K ∨ r' = .L 22#usize) := by
        rcases List.mem_pair.1 (sub.subset mem) with rfl | rfl <;> rcases List.sublist_cons_iff.1 sub with q | ⟨_, rfl, q⟩ <;>
          rcases List.sublist_singleton.1 q with rfl | rfl <;> simp_all
      rw [this.1]
      exact ⟨this.2, fun _ e => by cases e; exact v⟩
    all_goals simp [le] at k
  | Lane => trivial
  | Carried => exact ⟨_, k⟩
/-- The next step of the search, with the parts that go ahead of it. -/
theorem searching_passes {g w₀ w next before} {active : U32} (fit : IsSource g w.source ∧ Frazil.Serves w.terms g.profile)
    (e : w.source = w₀.source ∧ w.terms = w₀.terms) (B : BatchPlan w.terms w.source L G) (hs : s.plan = G) (h : Nexts G s aid next)
    (hb : Leads (crew w.source) before.val) (ha : active.val < 2 ^ g.profile.n.val) : Passes (searching s aid next active before) w (Followed g w₀) := by
  have n : G.terms.n = g.profile.n := B.ok.2.2.1 ▸ fit.2.1
  have one {U} {x : alloc.vec.Vec U8} (k : x.val.length < 2 ^ 14) : Bodies U (vec [x]) := by
    rw [Bodies, toVec_val (l := [x]) (by simp)]; exact ⟨.inl rfl, by simp [Rust.owned]; omega⟩
  have none : Followed g w₀ (ends 0 0) w := ⟨e.1, e.2, Nat.two_pow_pos _⟩
  refine .get ?_
  cases next with
  | Ask U x => exact .becomes (.pure ⟨e.1, e.2, ⟨⟨by simp, by simp [Answered], n ▸ h.1, one (by have := h.2.1; omega)⟩, e.1 ▸ hb, by simp⟩,
      n ▸ h.1, L, hs ▸ B, hs ▸ h.2.2⟩)
  | Key x => exact .becomes (.pure ⟨e.1, e.2, ⟨⟨by simp, by simp [Answered], ha, one h.2.1⟩, e.1 ▸ hb,
      fun _ => by rw [toVec_val (l := [x]) (by simp)]; simpa [Rust.owned] using h.1⟩, ha, L, hs ▸ B, hs ▸ h.2.2⟩)
  | End f => exact .pure ⟨e.1, e.2, by cases f <;> simp only [Nexts, n] at h <;> simp [endOf, h]⟩
  | Accounts row l =>
    refine .inside (.ask ((SeedEngineFirm.Proof.searches_holds _ aes O.1.cipher O.1.words).2.2.1 s).1) ?_
    rintro ⟨P, views⟩ ⟨rfl, -⟩
    subst hs
    have len : (Watching.all w).length = l.val.length := by
      rw [h.1, preparers, B.ok.2.2.2.1]; exact Batch.Proof.listed_length _
    refine .inside (before_sure O B _) fun last _ => .inside (.demand len.le) fun _ _ => .ending (row_ok O B h) (fun _ => .pure none) fun r k =>
      .map (.last ((inquiry_ends (R := fun x => Cased w.terms x.1) fun x m => basic_ends O B fit.1 (rising_32 (List.of_mem_zip m).1) _
        (k _ (List.of_mem_zip m).2)).mono ?_))
    rintro (_ | I) k
    · exact none
    obtain ⟨y, f, rfl⟩ := k I rfl
    have c32 : crew w.source < 2 ^ 32 := w.source.birth.preparers.hBounds
    refine ⟨e.1, e.2, ⟨e.1 ▸ hb, e.1 ▸ set_val c32, fun x m => ?_⟩, inquiry_live c32 f len.le⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact (bytesOf_le _).trans_lt (by cases row <;> simp [askBytes])
    · exact case_lt f
    · exact (bytesOf_le _).trans_lt (by simp)

end Refine.FrazilRobust.Proof.Served
