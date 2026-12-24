import Refine.SeedEngineFirm.Proof.Honest.Hands.Vector
import Refine.SeedEngineFirm.Proof.Honest.Hands.Forms
import Refine.SeedEngineFirm.Proof.Sheet.Run.Fit
/-! # The rows on a check or a closed attempt fit -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Hold
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Grid Star Book Six)
open Account Refine.SeedEngineFirm.Proof Refine.SeedEngineFirm.Proof.Sheet
open Run (Online Staged Fits placesOf)
open Slots (TestOk)
variable {A : ℕ} {B : Plan} {x : ℕ → Mem} {word : ℕ → ℕ → ℕ → Vec} {j : ℕ} {views : Slice (Array U8 64#usize)} {msg : ℕ → ℕ → Bytes} {a : ℕ}

theorem told_keeps (T : Cast A B x word) (ha : a ∈ members A) {n} (hn : n < (tallies B).length) (o : List Vec) {i}
    (hi : i < (tallies B)[n]!.tests.val.length) :
    Keeps (Inv A B (tallies B)[n]!.tests.val) fun l : In A => (scene B x j views msg word (some n) l).told n o i := fun w w' k e => by
  have e (l) := Run.told_cases (e l)
  have F := (T.plan.fits (Fit.at_mem hn)).2 _ (Fit.at_mem hi)
  have v := T.plan.laid.terms
  have pub : ∃ u, ∀ l : In A, (x l).publics = u := ⟨_, fun l => (T.same l l.2 a ha).1⟩
  simp only [show ∀ l, (scene B x j views msg word (some n) l).tests = (tallies B)[n]!.tests.val from fun _ => rfl] at e
  have ends := k.ends i
  generalize (tallies B)[n]!.tests.val[i]! = t at e F ends
  have whole (c) (hc : c ≤ t.levels.val.length + t.lasts.val.length) : Whole A B t.ring fun l => ((placesOf t).map (w l).rest ++ [(w l).ends[i]!])[c]! := by
    have len : (placesOf t).length = t.levels.val.length + t.lasts.val.length := by simp [placesOf]
    by_cases lt : c < (placesOf t).length
    · simpa [List.getElem?_append_left, lt, (F.place (List.getElem_mem lt)).2] using k.rest (placesOf t)[c]
    · simpa [show c = (placesOf t).length by omega] using ends
  have masks (c) (hc : c < t.levels.val.length) (b) (hb : b ∈ (step B (nats t.levels.val)[c]!).mask) : ∃ n, IsWire B b.val t.ring n := by
    obtain ⟨⟨q1, -, q3, -⟩, -⟩ := F.levels c hc
    exact ⟨_, q3 ▸ ((T.plan.place q1).rules.2.2.2.2.2.2.2.2.2.2.2.2.1 b hb).1⟩
  by_cases m : t.ring ∈ [program.Ring.K, .F, .P26, .L 17#usize]
  swap; · simpa [m] using e ⟨a, ha⟩
  simp only [if_pos m] at e
  choose z e1 e2 using e
  have ok (l) : (z l).1 = true ∧ w' l = { w l with book := (z l).2 } := by
    have := Prod.mk.inj (e2 l)
    exact ⟨by by_contra c; simp [c] at this, this.2⟩
  rw [funext fun l => (ok l).2]
  have go {R U : Type} [CommRing R] {C : Field R U} {pt slot : ℕ → R} {see : Book → Rows R} {put : Book → Rows R → Book} {y : ℕ → R}
      (L : Track.Sited C pt slot B) (ht : TestOk C B t) (S : Seen C (At B A y) B t fun l : In A => x l)
      (hr : RowsIn (At B A y) fun l => see (w l).book) (fine : ∀ l, Fine (see (w l).book) ∧ (see (w l).book).Closed)
      (hw : ∀ v, Whole A B t.ring v → ∀ i, At B A y fun l => (C.values (v l)).getD i 0) {o} (e : ∀ l : In A,
        (Scene.toldIn (scene B x j views msg word (some n) l) C t n ((placesOf t).map (w l).rest ++ [(w l).ends[i]!]) o (see (w l).book)).map
          (fun z => (z.1, put (w l).book z.2)) = some (z l)) :
      ∃ u, RowsIn (At B A y) u ∧ ∀ l, (Longer (see (w l).book) (u l) ∧ (u l).Closed) ∧ (z l).2 = put (w l).book (u l) := by
    simp only [Option.map_eq_some_iff] at e
    choose u e1 e2 using e
    have e3 (l) : (u l).1 = true := (congrArg Prod.fst (e2 l)).trans (ok l).1
    exact ⟨fun l => (u l).2, in_told L ht S hr (fun c hc => hw _ (whole c hc)) (fun c hc b hb => ht.ring ▸ masks c hc b hb) fun l => (e1 l).trans (by rw [← e3 l]),
      fun l => ⟨⟨(Run.toldIn_longer (e1 l)).1, (Run.toldIn_longer (e1 l)).2 (fine l).1 (fine l).2⟩, (congrArg Prod.snd (e2 l)).symm⟩⟩
  have g (l) := (k.good l).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with m | m | m | m <;> simp only [Run.inBook, m] at e1
  · have ht : TestOk fieldK B t := by rcases F.rules with h | h | h | ⟨_, -, h⟩ <;> first | exact h | cases m.symm.trans h.ring
    obtain ⟨u, a1, a2⟩ := go (see := (·.k)) (put := fun y u => { y with k := u }) (Track.sitedK v) ht ⟨lin_curve .., (lin_const ..).2,
      fun i mi w hw r => T.ks hw (.inl (r.trans (ht.small i mi).2.1)), fun w hw r => T.ks hw (.inr r), pub, F.plain⟩ k.book.rows.1
      (fun l => ⟨(g l).rows.1, (g l).closed.1⟩) (fun _ h => h.1) e1
    simpa only [fun l => (a2 l).2] using k.k a1 fun l => (a2 l).1
  · have ht : TestOk fieldF B t := by rcases F.rules with h | h | h | ⟨_, -, h⟩ <;> first | exact h | cases m.symm.trans h.ring
    obtain ⟨u, a1, a2⟩ := go (see := (·.f)) (put := fun y u => { y with f := u }) (Track.sitedF v) ht ⟨lin_curve .., (lin_const ..).2,
      fun i mi w hw r => (T.qs hw (r.trans (ht.small i mi).2.1)).map fun _ => curve_map (AdjoinRoot.of _), fun w hw r => T.fs hw r, pub, F.plain⟩
      k.book.rows.2.1 (fun l => ⟨(g l).rows.2.1, (g l).closed.2.1⟩) (fun _ h => h.2.1) e1
    simpa only [fun l => (a2 l).2] using k.f a1 fun l => (a2 l).1
  · have ht : TestOk fieldP B t := by rcases F.rules with h | h | h | ⟨_, -, h⟩ <;> first | exact h | cases m.symm.trans h.ring
    obtain ⟨u, a1, a2⟩ := go (see := (·.p)) (put := fun y u => { y with p := u }) (Track.sitedP v) ht ⟨lin_curve .., (lin_const ..).2,
      fun i mi w hw r => (T.ss hw (r.trans (ht.small i mi).2.1)).map fun _ => curve_map (AdjoinRoot.of _), fun w hw r => T.ts hw r, pub, F.plain⟩
      k.book.rows.2.2.1 (fun l => ⟨(g l).rows.2.2.1, (g l).closed.2.2.1⟩) (fun _ h => h.2.2.1) e1
    simpa only [fun l => (a2 l).2, List.append_nil] using k.p a1 (fun l => (a2 l).1) [] nofun
  · have ht : TestOk (fieldL (deg B) 17) B t := by
      rcases F.rules with h | h | h | ⟨b, le, h⟩
      on_goal 4 => exact (show b = 17 from ((congrArg (·.val) (Ring.L.inj (m.symm.trans h.ring))).trans (Build.word_val (by omega))).symm) ▸ h
      all_goals cases m.symm.trans h.ring
    obtain ⟨u, a1, a2⟩ := go (see := (·.a)) (put := fun y u => { y with a := u }) (Track.sitedL v (by omega)) ht ⟨lin_curve .., (lin_const ..).2,
      fun i mi w hw r => by
        obtain ⟨lt, ⟨b, rb, -⟩, -⟩ := ht.small i mi
        have b17 := T.wide _ (line_eq lt ▸ List.getElem_mem lt) b rb
        exact (funext fun l : In A => T.lifted hw (r.trans rb) b17 l.2).symm ▸ T.ls hw (.inl (r.trans rb)) b17,
      fun w hw r => T.ls hw (.inr r) (Build.word_val (by omega)), pub, F.plain⟩
      k.book.rows.2.2.2.1 (fun l => ⟨(g l).rows.2.2.2.1, (g l).closed.2.2.2.1⟩) (fun _ h => h.2.2.2 m) e1
    simpa only [fun l => (a2 l).2] using k.a a1 fun l => (a2 l).1
theorem all_keeps {check lines last} (T : Cast A B x word) (ha : a ∈ members A) (hc : ∀ n ∈ check, n < (tallies B).length)
    (S : 1 ≤ last → ∀ l ∈ members A, ∃ p st, Staged (scene B x j views msg word check l) p st lines last) (y : Log) :
    Keeps (Inv A B (bare B j views check).tests) fun l : In A => (scene B x j views msg word check l).all lines last y := by
  refine (Keeps.forM _ fun r hr => ?_).seq (Keeps.forM check.toList fun n hn w w' k e => ?_)
  · have := List.mem_range'_1.1 hr
    exact (Keeps.forM ((bare B j views check).taken lines r) fun i hi => vector_keeps T (S (by omega)) ha this.1 (by omega) hi).seq (ends_keeps T hc r)
  · obtain rfl : check = some n := by simpa using hn
    obtain ⟨o, u, e1, e2⟩ := ok_bind (b := fun _ => ()) e
    have e1 (l) := Prod.mk.inj (Option.some.inj (e1 l))
    obtain rfl : w = u := funext fun l => (e1 l).2
    obtain ⟨v, rfl⟩ : ∃ v, o = fun _ => v := ⟨_, funext fun l => Except.ok.inj ((e1 l).1.symm.trans (e1 ⟨a, ha⟩).1)⟩
    exact Keeps.forM (List.range (tallies B)[n]!.tests.val.length) (fun i hi => told_keeps T ha (hc n rfl) _ (List.mem_range.1 hi)) w w' k e2

theorem sheets_fit : SheetsFit := fun W aes P setup seed A k u p p' g ids lines check F R wide O H hp hl hc h => by
  rcases (members A).eq_empty_or_nonempty with e | ⟨a, ha⟩
  · exact ⟨⟨by simp [e], by simp [e]⟩, by simp [e], by simp [e], fun w hw => by
      cases (node P w).ring <;> exact fun _ _ => ⟨0, by simp, by simp [e]⟩⟩
  have pl (l) (m : l ∈ members A) := H.plans l m
  let B := bent P false
  let j := (p a).j
  let views := (u a).record.views.deref
  let last := min (logIn (u a).record).done (rounds P)
  let word (l r n : ℕ) := wordOf aes (k l) (roundLabel (logIn (u a).record) r) (preparers P) (asks B r) n j
  let wanted := (bare B j views check).wanted lines last
  have sc (l) (m : l ∈ members A) (y) : (u l).scene aes (p l) y check = ⟨B, y, j, views, ((u l).msg · j), some (word l), check⟩ ∧ (u l).last = last := by
    obtain ⟨e1, -, -, -, e2⟩ := h l m
    simp only [Reading.scene, Reading.last, Glass.bent, (pl l m).1, (pl l m).2.1, e1, (e2 a ha).1, (e2 a ha).2, Option.map_some]
    exact ⟨rfl, rfl⟩
  have rows (l) (m : l ∈ members A) : P.run = true ∧ j ∈ members (preparers P) ∧ (bare B j views check).commit ≤ last ∧
      ((u l).g.form aes (some (k l)) (ids.val.map (bytes ·.val)) wanted).1 = true ∧ ((u l).g.form aes (some (k l)) (ids.val.map (bytes ·.val)) wanted).2 = g l ∧
      ∃ z, (scene B (g · |>.mem) j views (fun l => ((u l).msg · j)) word check l).all lines last (logIn (u a).record) ⟨(p l).book, noVecs, [], []⟩ =
        some (.ok (), z) ∧ (p' l).book = z.book := by
    obtain ⟨e1, e2, -, e, e3⟩ := h l m
    simp only [Reading.rows, fun y => (sc l m y).1, (sc l m (u l).g.mem).2, (pl l m).1, e1, e2, (e3 a ha).1, (e3 a ha).2, (scene_eq ..).2.2.2.2.1, (scene_eq ..).2.2.2.2.2.2] at e
    split_ifs at e with c1 c2 c3
    · obtain ⟨z, e4, e5⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨e5, e6, e7⟩ : z.1 = .ok () ∧ _ = p' l ∧ _ = g l := by simpa using e5
      exact ⟨c1.2.1, c1.2.2.2.1, c1.2.2.2.2, c2, e7, z.2, by rw [e7] at e4; rw [← e5]; exact e4, e6 ▸ rfl⟩
    all_goals cases e
  obtain ⟨run, hj, cm, -⟩ := rows a ha
  have on : Online B := ⟨P, false, F, R, run, rfl⟩
  have lt (w) (m : w ∈ wanted) : w < P.nodes.val.length := Mirror.bent_len ▸ Run.wanted_lt (c := bare B j views check) on hl hc (min_le_right ..) w m
  have G := forms_fit W aes P setup seed A k (u · |>.g) ids wanted F run O H lt fun l m => (rows l m).2.2.2.1
  have G : Mirroring P A g := have e (l) (m : l ∈ members A) := (rows l m).2.2.2.2.1
    ⟨fun l m => e l m ▸ G.plans l m, fun l m i m' => e l m ▸ e i m' ▸ G.same l m i m', fun w hw => lie_congr (G.fit w hw) fun l m => by rw [e l m]⟩
  have st (l) (m : l ∈ members A) : ∃ st, Stands B st (g l).mem := by
    obtain ⟨e1, e2, M, k⟩ := G.plans l m
    exact ⟨_, by simpa only [Glass.bent, e1, e2] using k.store⟩
  have T : Cast A B (g · |>.mem) word := ⟨on, st, G.same, fun w hw => by
    simpa only [B, Mirror.bent_terms, Mirror.bent_ring, Mirror.bent_count] using G.fit w (Mirror.bent_len ▸ hw), fun r hr n hn =>
    ⟨(wordsCancel aes _ _ _ _ k _ _ _ F.terms O (Plans.asks_ok F hr) n hn).1 j (lt_of_member F.preparers_lt hj), fun l => word_has ..⟩, wide⟩
  have : Nonempty Making := ⟨⟨.empty, noVecs, [], []⟩⟩
  choose! z e1 e2 using fun l m => (rows l m).2.2.2.2.2
  have I := all_keeps T ha hc (fun pos l m => ?_) _ (fun l => ⟨(p l).book, noVecs, [], []⟩) (fun l => z l) ⟨hands_in hp ha,
    ⟨_, [], fun l => ⟨hands_shorts hp l ⟨a, ha⟩, rfl⟩⟩, fun l => ⟨.of (hp.books l l.2).1 (hp.books l l.2).2.1, nofun⟩, fun _ => whole_none _,
    fun _ => whole_none _⟩ fun l => e1 l l.2
  · have e (l : In A) : (p' l).book = (z l).book := e2 l l.2
    obtain ⟨n, _, same⟩ := I.same
    refine ⟨hands_of (fun l m => ?_) (by simp only [e]; exact I.book) fun l i => by rw [e, e, (same l).1, (same i).1], G⟩
    have good : Good (p' l).book := e ⟨l, m⟩ ▸ (I.good ⟨l, m⟩).1
    exact ⟨good.ok (lt_of_le_of_lt (Nat.le_add_right _ 0) (h l m).2.2.1.2.1), good.closed⟩
  · obtain ⟨s, hs⟩ := st l m
    have hP := (pl l m).1 ▸ firmMirrored_holds P F
    have no : ∀ w < (u l).g.plan.nodes.val.length, ∀ U, (node (u l).g.plan w).op ≠ .OfSet U := (pl l m).1 ▸ fun w lt =>
      ((show OnlineOk P by simpa [run] using F.mode).wires _ (node_eq lt ▸ List.getElem_mem lt)).2.1
    obtain ⟨a1, a2, -, a4, a5⟩ := Rows.form_gives hP no ((pl l m).1 ▸ lt) (rows l m).2.2.2.1
    rw [(rows l m).2.2.2.2.1] at a1 a2 a4 a5
    refine ⟨⟨P.terms, j, some ([], 0), .empty, []⟩, s, on, ⟨rfl, rfl, hj, by simp⟩, hs, fun w hw => ?_, ⟨hc, cm, min_le_right .., ?_⟩, hl⟩
    · by_cases n : Needs (u l).g wanted w
      · exact Rows.gives_there hP no ((pl l m).1 ▸ lt) (G.plans l m).2.2.choose_spec a1 a2 (fun _ => rfl) a4 a5 w n
      · exact a4 w n ▸ by_contra fun t => n (.wanted hw t)
    · have : last ≤ (u a).record.views.val.length - 1 := (min_le_left ..).trans (by simp [logIn, Log.done])
      show last < (u a).record.views.deref.val.length
      rw [deref_val]; omega

end Refine.SeedEngineFirm.Honest.Hold
