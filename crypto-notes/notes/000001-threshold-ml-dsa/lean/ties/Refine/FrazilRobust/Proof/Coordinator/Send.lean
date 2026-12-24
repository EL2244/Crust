import Refine.FrazilRobust.Proof.Coordinator.Books
import Refine.FrazilRobust.Proof.Letter
/-! # Letters -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
/-- One body for all or one for each. -/
def Fills (U : ℕ) (l : List Bytes) : Prop := (l.length = 1 ∨ card U ≤ l.length) ∧ ∀ x ∈ l, x.length < 2 ^ 44
omit X in
/-- A turn after which more parts can be owed. -/
def Gave' (g : Group) (t : Terms) (B : Board) (R : Roster) (y : Office × Said) (r : Turn × Coordinator) : Prop :=
  Gave g t B R y r ∧ ∀ l ∈ y.1.owed, l.length < 2 ^ 62
omit X in
/-- The state fits once it has its job. -/
theorem Inv.fits {w U n m} (h : Inv g t B a β O (listedIn w)) (fit : FitWork g t U β.isSome w ∨ O.broken ∧ w = .none) (hU : U < 2 ^ g.profile.n.val)
    (hc : w ≠ .none → ∀ j ∈ rising U, 0 < O.counted[j]! ∧ O.counted[j]! ≤ 256)
    (hs : ∀ o V, w = .salts o V → O.choice.audited.val < o.attempts.val ∧ o.attempts.val ≤ 128) :
    FitOffice g t B { O with work := w, asked := U, number := n, written := m } := by
  obtain ⟨s1, s2⟩ := (stock_iff { O with work := w, asked := U, number := n, written := m }).1 (h.beside.1 ▸ h.stock)
  refine ⟨h.fixed, by simpa using h.holders, ⟨Nat.or_lt_two_pow h.queue.1 hU, h.queue.2.1, h.queue.2.2.1, h.score.spent.1, h.line⟩, ⟨fun l m x k => ?_, hc⟩,
    ⟨h.free, s1⟩, s2, h.beside.1 ▸ fit, h.beside.1 ▸ h.beside.2, fun x m => (h.docket.2 x m).1, h.task, hs⟩
  simp only [List.mem_append] at m
  rcases m with (m | m) | m
  exacts [((h.owed l m).2 x k).1, ((h.riding l m).2 x k).1, ((h.again l m).2 x k).1]
omit X in
/-- With no job open and all items free or beside, the state fits. -/
theorem Inv.fit (h : Inv g t B a β O []) (k : β = none ∨ O.broken) : FitOffice g t B O := by
  have := h.fits (w := .none) (n := O.number) (m := O.written) (k.imp (by rintro rfl; simp [FitWork]) fun c => ⟨c, rfl⟩) h.asked (by simp) nofun
  rwa [← h.idle] at this

/-! ## One letter -/
omit X in
theorem partsIn_append (a b) : partsIn (a ++ b) = partsIn a ++ partsIn b := List.map_append
omit X in
theorem drop_min {α : Type} (l : List α) {m n} (h : m = l.length) : l.drop (min m n) = l.drop n := by
  rcases Nat.le_total m n with c | c
  · rw [min_eq_left c, List.drop_eq_nil_of_le h.ge, List.drop_eq_nil_of_le (h ▸ c)]
  · rw [min_eq_right c]
omit X in
theorem take_min {α : Type} (l : List α) {m n} (h : m = l.length) : l.take (min m n) = l.take n := by
  rcases Nat.le_total m n with c | c
  · rw [min_eq_left c, List.take_of_length_le h.ge, List.take_of_length_le (h ▸ c)]
  · rw [min_eq_right c]
omit X in
theorem set_get! {α : Type} [Inhabited α] (l : List α) {i} (h : i < l.length) (x : α) (j : ℕ) : (l.set i x)[j]! = if i = j then x else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split <;> simp [*]
omit X in
theorem sealUp_le (l : List Part) (h : ∀ x ∈ l, x.2.length < 2 ^ 44) : (sealUp l).length ≤ l.length * 2 ^ 45 := by
  induction l using sealUp.induct with
  | case1 => simp [sealUp]
  | case2 x => have := h x (by simp); simp [sealUp]; omega
  | case3 x l ne ih =>
    have := h x (by simp); have := ih fun y m => h y (List.mem_cons_of_mem _ m)
    rw [sealUp]
    · simp only [List.length_append, le_length, List.length_cons]; omega
    · exact ne
theorem seal_spec (G : Ground g t) (v : alloc.vec.Vec (U8 × alloc.vec.Vec U8)) (n : v.val.length ≤ 256)
    (h : ∀ x ∈ partsIn v.val, x.1 < 128 ∧ x.2.length < 2 ^ 44) : letter.seal v.deref ⦃ r => bytes r.val = sealUp (partsIn v.val) ⦄ := by
  have := sealUp_le _ fun x m => (h x m).2
  have k := (letters_holds G.words).2.2.1 v.deref (by rw [deref_val]; exact fun x m => (h _ (List.mem_map_of_mem m)).1)
    (by rw [deref_val]; simp [partsIn] at this ⊢; omega)
  rwa [deref_val] at k
theorem sorted_spec (G : Ground g t) (v : Slice (U8 × alloc.vec.Vec U8)) : coordinator.sorted v ⦃ n r =>
    n.val = (partsIn v.val).countP (Answered ·.1) ∧ partsIn r.val = (partsIn v.val).filter (¬ Answered ·.1) ⦄ := by
  unfold coordinator.sorted coordinator.sorted_loop
  have := v.property
  refine over_loop (partsIn v.val) _ (fun k (x : Usize × alloc.vec.Vec _) => x.1.val = k.countP (Answered ·.1) ∧ partsIn x.2.val = k.filter (¬ Answered ·.1))
    _ _ _ (by simp [partsIn]) ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' ⟨n, o⟩ hk e ⟨h1, h2⟩
    have hk' : k.val < v.val.length := by simpa [partsIn] using hk
    have l1 : n.val ≤ k.val := h1 ▸ List.countP_le_length.trans (List.length_take_le ..)
    have l2 : o.val.length ≤ k.val := by simpa [partsIn] using (congrArg List.length h2).trans_le ((List.length_filter_le ..).trans (List.length_take_le ..))
    simp only [coordinator.sorted_loop.body, e, bind_tc_ok, clone_pair]
    step as ⟨i, y, hi⟩
    have ek : (partsIn v.val)[k.val] = (i.val, bytes y.val) := by simp [partsIn, ← hi]
    step with (letters_holds G.words).1 i as ⟨b, hb⟩
    rw [List.countP_append, List.filter_append, ← h1, ← h2, ek]
    split
    · step as ⟨n', hn⟩
      exact ⟨_, rfl, by simp [hn, hb.1 ‹_›], by simp [hb.1 ‹_›]⟩
    · step as ⟨p, hp⟩
      step as ⟨o', ho⟩
      exact ⟨_, rfl, by simp [mt hb.2 ‹_›], by simp [ho, hp, ← hi, partsIn, mt hb.2 ‹_›]⟩
  · rintro it it' ⟨n, o⟩ e h
    simp only [coordinator.sorted_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
omit X in
/-- The state after the letter to j, and its parts. -/
def lettered (N : Office) (j kind : ℕ) (b : Bytes) : Office × List Part :=
  let due := N.again[j]! ++ N.owed[j]!; let parts := due.take 255 ++ [(kind, b)]
  ({ N with again := N.again.set j [], owed := N.owed.set j (due.drop 255), counted := N.counted.set j (parts.countP (Answered ·.1))
            riding := N.riding.set j (parts.filter (¬ Answered ·.1)) }, parts)
omit X in
theorem Light.set {L} (h : Light a L) (j) {l : List Part} (k : l.length < 2 ^ 60 + a ∧ ∀ x ∈ l, x.1 < 128 ∧ x.2.length < 2 ^ 44) : Light a (L.set j l) :=
  fun y m => (List.mem_or_eq_of_mem_set m).elim (h y) fun e => e ▸ k
theorem letter_spec (h : St g t B R (2 ^ 61) β C O E) (j : Usize) (hj : j.val < g.profile.n.val) (room : O.again[j.val]!.length + O.owed[j.val]!.length < 2 ^ 61 + 2 ^ 60)
    (kind : U8) (hk : kind.val < 128) (b : alloc.vec.Vec U8) (hb : b.val.length < 2 ^ 44) :
    Coordinator.letter C j kind b ⦃ r C' => let y := lettered O j.val kind.val (bytes b.val)
      bytes r.val = sealUp y.2 ∧ St g t B R (2 ^ 61) β C' y.1 E ∧ C'.number = C.number ⦄ := by
  have G := h.ground; have M := G.max; have f := h.fields; have n := h.inv.holders
  have l1 : j.val < C.again.val.length := by have := congrArg List.length f.again; simp at this; omega
  have l2 : j.val < C.owed.val.length := by have := congrArg List.length f.owed; simp at this; omega
  have l3 : j.val < C.counted.val.length := by have := congrArg List.length f.counted; simp at this; omega
  have l4 : j.val < C.riding.val.length := by have := congrArg List.length f.riding; simp at this; omega
  unfold Coordinator.letter lettered
  step as ⟨u, back, hu, hback⟩
  simp only [take_eq, bind_tc_ok, uncurry_apply_pair]
  step as ⟨v, back1, hv, hback1⟩
  have eu : partsIn u.val = O.again[j.val]! := hu ▸ map_at! f.again _ l1
  have ev : partsIn v.val = O.owed[j.val]! := hv ▸ map_at! f.owed _ l2
  have small : ∀ x ∈ O.again[j.val]! ++ O.owed[j.val]!, x.1 < 128 ∧ x.2.length < 2 ^ 44 := fun x m =>
    (List.mem_append.1 m).elim ((h.inv.again.get _).2 x) ((h.inv.owed.get _).2 x)
  rw [← List.length_append] at room
  rw [← eu, ← ev, ← partsIn_append] at room small ⊢
  step with append_spec u v (by simp [partsIn] at room; omega) as ⟨w, w', hw, hw'⟩
  rw [← hw] at room small ⊢
  step as ⟨i, hi⟩
  · simp [letter.MOST_PARTS]
  have : i.val = 255 := by rw [hi]; simp [letter.MOST_PARTS]
  step with min_spec as ⟨k, ek⟩
  step with split_off_spec w k (by simp at ek; omega) as ⟨x, y, hx, hy⟩
  have ex : partsIn x.val = (partsIn w.val).drop 255 := by
    rw [hx, partsIn, List.map_drop, ek, this]; exact drop_min _ (by simp)
  have ey : partsIn y.val = (partsIn w.val).take 255 := by
    rw [hy, partsIn, List.map_take, ek, this]; exact take_min _ (by simp)
  have : j.val < (back1 w').val.length := by simpa [hback1] using l2
  step as ⟨_, back2, _, hback2⟩
  have ly : y.val.length ≤ 255 := by simpa [partsIn] using (congrArg List.length ey).trans_le (List.length_take_le ..)
  step as ⟨z, hz⟩
  have ez : partsIn z.val = (partsIn w.val).take 255 ++ [(kind.val, bytes b.val)] := by rw [hz, partsIn_append, ey]; rfl
  have sz : ∀ x ∈ partsIn z.val, x.1 < 128 ∧ x.2.length < 2 ^ 44 := fun x m => (List.mem_append.1 (ez ▸ m)).elim
    (fun m => small x (List.mem_of_mem_take m)) fun m => by cases List.mem_singleton.1 m; exact ⟨hk, by simpa⟩
  have lz : z.val.length ≤ 256 := by simp [hz]; omega
  step with sorted_spec G as ⟨c, s, hc, hs⟩
  step as ⟨_, back3, _, hback3⟩
  step as ⟨_, back4, _, hback4⟩
  step with seal_spec G z lz sz as ⟨o, ho⟩
  rw [deref_val] at hc hs
  rw [← ez, ← ex, ← hc, ← hs]
  refine ⟨ho, h.move { f with
    again := by rw [← f.again, hback]; simp [partsOf, List.map_set, partsIn]
    owed := by rw [← f.owed, hback2, hback1]; simp [partsOf, List.map_set]
    counted := by rw [← f.counted, hback3]; simp [nats, List.map_set]
    riding := by rw [← f.riding, hback4]; simp [partsOf, List.map_set] } { h.inv with
      holders := by simpa using n
      again := h.inv.again.set _ ⟨by show 0 < _; omega, nofun⟩
      owed := h.inv.owed.set _ ⟨by rw [ex, List.length_drop]; omega, fun p m => small p (List.mem_of_mem_drop (ex ▸ m))⟩
      riding := h.inv.riding.set _ ⟨by have := hs ▸ List.length_filter_le _ (partsIn z.val); simp [partsIn] at this ⊢; omega,
        fun p m => sz p (List.mem_of_mem_filter (hs ▸ m))⟩ }⟩

theorem send_spec' {w} (h : St g t B R a β C O (listedIn w)) (ha : a < 2 ^ 59) (job : Job) (U : U32) (kind : U8) (l : Slice (alloc.vec.Vec U8))
    (hw : IsWork job w) (fit : FitWork g t U.val β.isSome w) (hU : U.val < 2 ^ g.profile.n.val) (hk : kind.val < 128 ∧ Answered kind.val)
    (hl : Fills U.val (owned l.val))
    (hs : ∀ o V, w = .salts o V → O.choice.audited.val < o.attempts.val ∧ o.attempts.val ≤ 128 := by nofun) :
    Coordinator.send C job U kind l ⦃ Gave' g t B R (O.send w U.val kind.val (owned l.val)) ⦄ := by
  have G := h.ground; have M := G.max; have := G.sizes
  unfold Coordinator.send Coordinator.send_loop
  step with members_spec as ⟨all, hall⟩
  set step := fun (x : Office × List (ℕ × Bytes)) (a : ℕ × ℕ) => let y := lettered x.1 a.1 kind.val (Office.bodyFor (owned l.val) a.2)
    (y.1, x.2 ++ [(a.1, sealUp y.2)]) with hstep
  refine spec_bind (Pₘ := fun x => let y := (rising U.val).zipIdx.foldl step (O, [])
    St g t B R (2 ^ 61) β x.1 y.1 (listedIn w) ∧ x.2.val.map (fun x => (x.1.val, bytes x.2.val)) = y.2 ∧ x.1.number = C.number ∧
      y.1.choice = O.choice ∧ ∀ j ∈ rising U.val, 0 < y.1.counted[j]! ∧ y.1.counted[j]! ≤ 256) ?_ ?_
  · refine over_loop (rising U.val).zipIdx _ (fun k (x : Coordinator × alloc.vec.Vec _) => let y := k.foldl step (O, [])
      St g t B R (2 ^ 61) β x.1 y.1 (listedIn w) ∧ x.2.val.map (fun x => (x.1.val, bytes x.2.val)) = y.2 ∧ x.1.number = C.number ∧ y.1.choice = O.choice ∧
        (∀ j ∈ k.map (·.1), 0 < y.1.counted[j]! ∧ y.1.counted[j]! ≤ 256) ∧ x.2.val.length = k.length ∧
        ∀ j : ℕ, y.1.again[j]!.length + y.1.owed[j]!.length < 2 ^ 61 + 2 ^ 60)
      _ _ _ (by simp [← hall]) ⟨h.mono (by omega), rfl, rfl, rfl, nofun, rfl, fun j => by
        have := (h.inv.again.get j).1; have := (h.inv.owed.get j).1; dsimp only [List.foldl]; omega⟩ ?_ ?_
    · rintro i it it' ⟨C', o⟩ hi e ⟨h1, h2, h3, h4, h5, h6, h7⟩
      have hi' : i.val < all.val.length := by simpa [← hall] using hi
      obtain ⟨hi'', ej, lt, -, -⟩ := member_at hall hU _ hi'
      simp only [Coordinator.send_loop.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      step as ⟨j', hj'⟩
      obtain rfl : j' = j := by rw [hj, hj']
      step with body_for_spec l i (hl.1.imp (by simp [owned]) fun c => by simp [owned, card] at c; omega) as ⟨b, hb, mb⟩
      rw [← hj] at ej lt
      step with letter_spec h1 j' lt (h7 _) kind hk.1 b (by simpa using hl.2 _ (List.mem_map_of_mem mb)) as ⟨x, C'', hx, h'', same⟩
      have : o.val.length ≤ 32 := by dsimp only at h6; rw [h6]; exact (List.length_take_le' ..).trans (by simpa using rising_le _)
      step as ⟨o', ho'⟩
      have n := h1.inv.holders
      rw [List.foldl_concat, List.getElem_zipIdx, ← ej, Nat.zero_add]
      generalize List.foldl step _ _ = y at *
      simp only [hstep, ← hb]
      refine ⟨_, rfl, h'', by simp [ho', ← h2, hx], same.trans h3, h4, fun k m => ?_, by simp [ho', ← h6], fun k => ?_⟩
      · simp only [lettered, set_get! _ (n.2.2.1 ▸ lt)]
        split
        · exact ⟨by rw [List.countP_append]; simp [hk.2], List.countP_le_length.trans (by simp)⟩
        · exact h5 k (by simpa [Ne.symm ‹_›] using m)
      · have := h7 k
        simp only [lettered, set_get! _ (n.2.1 ▸ lt), set_get! _ (n.2.2.2.2 ▸ lt)]
        split
        · subst_vars; simp only [List.length_drop, List.length_append, List.length_nil]; omega
        · exact this
    · rintro it it' ⟨C', o⟩ e ⟨h1, h2, h3, h4, h5, -⟩
      simp only [Coordinator.send_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h1, h2, h3, h4, by simpa using h5⟩
  rintro ⟨C', o⟩ ⟨h1, h2, h3, h4, h5⟩
  have e : O.send w U.val kind.val (owned l.val) = let y := (rising U.val).zipIdx.foldl step (O, [])
    ({ y.1 with work := w, asked := U.val, number := O.number + 1, written := y.1.written ||| U.val }, .send (O.number + 1) y.2) := rfl
  rw [e]
  generalize List.foldl step _ _ = y at *
  have := h.inv.numbers.2.1; have en := h.fields.number
  dsimp only at h3 ⊢
  step as ⟨n, hn⟩
  have en' : n.val = O.number + 1 := by rw [hn, h3, en]
  have ew : (C'.written ||| U).val = y.1.written ||| U.val := by rw [UScalar.val_or, h1.fields.written]
  simp only [Std.lift, bind_tc_ok, spec_ok]
  refine ⟨⟨by simp only [said, lettersIn, en', h2], h1.is.move { h1.fields with number := en', asked := rfl, written := ew } rfl ⟨hw, h1.is.work.2⟩, h1.roster,
    h1.inv.fits (.inl fit) hU (fun _ => h5) (h4 ▸ hs)⟩, fun x m => by have := (h1.inv.owed x m).1; omega⟩
theorem send_spec {w} (h : St g t B R a β C O (listedIn w)) (ha : a < 2 ^ 59) (job : Job) (U : U32) (kind : U8) (l : Slice (alloc.vec.Vec U8))
    (hw : IsWork job w) (fit : FitWork g t U.val β.isSome w) (hU : U.val < 2 ^ g.profile.n.val) (hk : kind.val < 128 ∧ Answered kind.val)
    (hl : Fills U.val (owned l.val))
    (hs : ∀ o V, w = .salts o V → O.choice.audited.val < o.attempts.val ∧ o.attempts.val ≤ 128 := by nofun) :
    Coordinator.send C job U kind l ⦃ Gave g t B R (O.send w U.val kind.val (owned l.val)) ⦄ :=
  spec_mono (send_spec' h ha job U kind l hw fit hU hk hl hs) fun _ k => k.1
theorem repeat_spec (v : Slice (U8 × alloc.vec.Vec U8)) (w : alloc.vec.Vec (U8 × alloc.vec.Vec U8)) (h : w.val.length + v.val.length ≤ Usize.max) :
    coordinator.repeat v w ⦃ r => partsIn r.val = partsIn w.val ++ (partsIn v.val).filter (6 < ·.1) ⦄ := by
  unfold coordinator.repeat coordinator.repeat_loop
  refine over_loop (partsIn v.val) _ (fun k (x : alloc.vec.Vec _) => partsIn x.val = partsIn w.val ++ k.filter (6 < ·.1)) _ _ _ (by simp [partsIn])
    (by simp) ?_ ?_
  · intro k it it' o hk e h2
    have hk' : k.val < v.val.length := by simpa [partsIn] using hk
    have l2 : o.val.length ≤ w.val.length + k.val := by
      have := congrArg List.length h2
      have := (List.length_filter_le (6 < ·.1) _).trans (List.length_take_le k.val (partsIn v.val))
      simp only [partsIn, List.length_append, List.length_map] at *; omega
    simp only [coordinator.repeat_loop.body, e, bind_tc_ok, clone_pair]
    step as ⟨i, y, hi⟩
    have ek : (partsIn v.val)[k.val] = (i.val, bytes y.val) := by simp [partsIn, ← hi]
    have := kind_ABANDON
    rw [List.filter_append, ← List.append_assoc, ← h2, ek]
    split
    · step as ⟨p, hp⟩
      step as ⟨o', ho⟩
      exact ⟨_, rfl, by simp [ho, hp, ← hi, partsIn, show 6 < i.val by scalar_tac]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [show ¬ 6 < i.val by scalar_tac]⟩
  · intro it it' o e h
    simp only [coordinator.repeat_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
omit X in
theorem modify_eq {α : Type} [Inhabited α] (l : List α) (i : ℕ) (f : α → α) : l.modify i f = l.set i (f l[i]!) := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_set, List.getElem_modify]
  split <;> subst_vars <;> simp [show j < l.length by simpa using h1]
theorem owed_to_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 60) (j : Usize) (hj : j.val < g.profile.n.val) :
    Coordinator.owed_to C j ⦃ r C' => let parts := O.owed[j.val]!.take 256
      bytes r.val = sealUp parts ∧ C'.number = C.number ∧ St g t B R (a + 256) β C' { O with
        owed := O.owed.modify j.val (·.drop 256), again := O.again.modify j.val (· ++ parts.filter (6 < ·.1)), written := O.written ||| 2 ^ j.val } E ⦄ := by
  have G := h.ground; have M := G.max; have f := h.fields; have n := h.inv.holders; have := G.sizes
  have l1 : j.val < C.again.val.length := by have := congrArg List.length f.again; simp at this; omega
  have l2 : j.val < C.owed.val.length := by have := congrArg List.length f.owed; simp at this; omega
  unfold Coordinator.owed_to
  step as ⟨w, back, hw, hback⟩
  simp only [take_eq, bind_tc_ok, uncurry_apply_pair]
  have ew : partsIn w.val = O.owed[j.val]! := hw ▸ map_at! f.owed _ l2
  have : letter.MOST_PARTS.val = 256 := by simp [letter.MOST_PARTS]
  step with min_spec as ⟨k, ek⟩
  step with split_off_spec w k (by simp at ek; omega) as ⟨x, y, hx, hy⟩
  have ex : partsIn x.val = O.owed[j.val]!.drop 256 := by rw [hx, partsIn, List.map_drop, ek, this, ← ew]; exact drop_min _ (by simp)
  have ey : partsIn y.val = O.owed[j.val]!.take 256 := by rw [hy, partsIn, List.map_take, ek, this, ← ew]; exact take_min _ (by simp)
  have : j.val < (back (.new _)).val.length := by simpa [hback] using l2
  step as ⟨_, back1, _, hback1⟩
  step as ⟨u, back2, hu, hback2⟩
  have eu : partsIn u.val = O.again[j.val]! := hu ▸ map_at! f.again _ l1
  have ly : y.val.length ≤ 256 := by simpa [partsIn] using (congrArg List.length ey).trans_le (List.length_take_le ..)
  obtain ⟨a1, a2⟩ := h.inv.again.get j.val
  obtain ⟨o1, o2⟩ := h.inv.owed.get j.val
  step with repeat_spec y.deref u (by rw [← eu] at a1; simp [partsIn] at a1 ⊢; omega) as ⟨z, hz⟩
  step with bit_spec j (by omega) as ⟨bit, hbit⟩
  simp only [Std.lift, bind_tc_ok]
  step with seal_spec G y ly (fun p m => o2 p (List.mem_of_mem_take (ey ▸ m))) as ⟨o, ho⟩
  rw [deref_val, ey, eu] at hz
  rw [modify_eq, modify_eq, ← ex, ← hz]
  refine ⟨ho.trans (by rw [ey]), h.move { f with
    again := by rw [← f.again, hback2]; simp [partsOf, List.map_set]
    written := by rw [← f.written, ← hbit]; exact UScalar.val_or ..
    owed := by rw [← f.owed, hback1, hback]; simp [partsOf, List.map_set] } { h.inv.mono (Nat.le_add_right ..) with
      holders := by simpa using n
      again := (h.inv.again.mono (Nat.le_add_right ..)).set _ ⟨?_, fun p m => ?_⟩
      owed := (h.inv.owed.mono (Nat.le_add_right ..)).set _ ⟨by rw [ex, List.length_drop]; omega, fun p m => o2 p (List.mem_of_mem_drop (ex ▸ m))⟩ }⟩
  · have := (List.length_filter_le (6 < ·.1) _).trans (List.length_take_le 256 O.owed[j.val]!)
    rw [hz, List.length_append]; omega
  · exact (List.mem_append.1 (hz ▸ m)).elim (a2 p) fun m => o2 p (List.mem_of_mem_take (List.mem_of_mem_filter m))
theorem rest_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) :
    Coordinator.rest C ⦃ r C' => lettersIn r = (O.rest g).2 ∧ St g t B R (a + 2 ^ 14) β C' (O.rest g).1 E ⦄ := by
  have G := h.ground; have M := G.max; have := G.sizes
  unfold Coordinator.rest Office.rest
  step with active_spec h as ⟨U, hU⟩
  step with members_spec as ⟨all, hall⟩
  have lt : U.val < 2 ^ g.profile.n.val := hU ▸ ldiff_lt (unnamed_lt ..) _
  rw [if_neg (by simp [h.inv.idle]), ← hU, h.job]
  simp only [bind_tc_ok, if_true, uncurry_apply_pair]
  rw [← h.job]
  set step := fun (x : Office × List (ℕ × Bytes)) (j : ℕ) => let parts := x.1.owed[j]!.take 256
    (({ x.1 with owed := x.1.owed.modify j (·.drop 256), again := x.1.again.modify j (· ++ parts.filter (6 < ·.1)), written := x.1.written ||| 2 ^ j } : Office),
      x.2 ++ [(j, sealUp parts)]) with hstep
  refine spec_bind (Pₘ := fun x => let y := ((rising U.val).filter (O.owed[·]! ≠ [])).foldl step (O, [])
    St g t B R (a + 2 ^ 13) β x.1 y.1 E ∧ x.2.val.map (fun x => (x.1.val, bytes x.2.val)) = y.2 ∧ x.1.number = C.number) ?_ ?_
  · unfold Coordinator.rest_loop
    refine over_loop (rising U.val) _ (fun k (x : Coordinator × alloc.vec.Vec _) => let y := (k.filter (O.owed[·]! ≠ [])).foldl step (O, [])
      St g t B R (a + 256 * k.length) β x.1 y.1 E ∧ x.2.val.map (fun x => (x.1.val, bytes x.2.val)) = y.2 ∧ x.1.number = C.number ∧
        x.2.val.length ≤ k.length ∧ ∀ j ∉ k, y.1.owed[j]! = O.owed[j]!) _ _ _ (by simp [← hall]) ⟨h, rfl, rfl, le_rfl, fun _ _ => rfl⟩ ?_ ?_
    · rintro i it it' ⟨C', o⟩ hi e ⟨h1, h2, h3, h6, h7⟩
      have hi' : i.val < all.val.length := by simpa [← hall] using hi
      obtain ⟨hi'', ej, lt, -, -⟩ := member_at hall lt _ hi'
      have i32 := rising_le U.val
      have fresh : (rising U.val)[i.val] ∉ (rising U.val).take i.val := fun m => by
        obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.1 m
        rw [List.getElem_take, (rising_nodup _).getElem_inj_iff] at ek
        simp at hk; omega
      rw [List.length_take_of_le hi.le] at h1 h6
      dsimp only at h1 h2 h3 h6
      rw [List.filter_append, List.foldl_append, List.length_append, List.length_take_of_le hi.le, ← ej]
      rw [← ej] at fresh
      generalize List.foldl step _ _ = y at *
      have n := h1.inv.holders
      have l2 : all.val[i.val].val < C'.owed.val.length := by have := congrArg List.length h1.fields.owed; simp at this; omega
      simp only [Coordinator.rest_loop.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      rw [← hj] at lt l2 fresh ⊢
      step as ⟨v, hv⟩
      step as ⟨b, hb⟩
      have ev : partsIn v.val = O.owed[j.val]! := by rw [← h7 _ fresh, hv]; exact map_at! h1.fields.owed _ l2
      split
      · have : O.owed[j.val]! = [] := by rw [← ev, List.isEmpty_iff.1 (hb.symm.trans ‹b = true›)]; rfl
        rw [List.filter_cons_of_neg (by simpa using this)]
        exact (spec_ok _).2 ⟨_, rfl, h1.mono (by simp), h2, h3, by simp; omega, fun k m => h7 k fun c => m (List.mem_append_left _ c)⟩
      · have : O.owed[j.val]! ≠ [] := fun c => ‹¬ b = true› (by rw [hb, List.isEmpty_iff]; exact List.map_eq_nil_iff.1 (ev.trans c))
        rw [List.filter_cons_of_pos (by simpa using this)]
        step as ⟨j1, hj1⟩
        step as ⟨j2, hj2⟩
        obtain ⟨rfl, rfl⟩ : j1 = j ∧ j2 = j := by simp [hj, hj1, hj2]
        step with owed_to_spec h1 (by omega) j2 lt as ⟨x, C'', hx, same, h''⟩
        step as ⟨o', ho'⟩
        refine ⟨_, rfl, h''.mono (by simp; omega), by simp [hstep, ho', ← h2, hx], same.trans h3, by simp [ho']; omega, fun k m => ?_⟩
        simp only [List.mem_append, List.mem_singleton, not_or] at m
        simp only [hstep, List.filter_nil, List.foldl_cons, List.foldl_nil, modify_eq, set_get! _ (n.2.1 ▸ lt), if_neg (Ne.symm m.2), h7 k m.1]
    · rintro it it' ⟨C', o⟩ e ⟨h1, h2, h3, -⟩
      simp only [Coordinator.rest_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h1.mono (by have := rising_le U.val; omega), h2, h3⟩
  rintro ⟨C', o⟩ ⟨h1, h2, h3⟩
  generalize List.foldl step _ _ = y at *
  have := h.inv.numbers.2.1; have en := h.fields.number
  dsimp only at h3 ⊢
  step as ⟨one, hone⟩
  step as ⟨n, hn⟩
  have en' : n.val = O.number + 1 := by rw [hn, h3, en, hone]; rfl
  have m := h1.inv.mono (a' := a + 2 ^ 14) (by omega)
  exact ⟨by simp only [lettersIn, en', h2], h1.move { h1.fields with number := en' }
    { m with numbers := ⟨m.numbers.1, by show O.number + 1 < _; omega, m.numbers.2.2⟩ }⟩
/-- The end of a task. -/
theorem signed_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 59) (σ : alloc.vec.Vec U8) :
    Coordinator.rest { C with task := none } ⦃ l C' => Gave g t B R (O.signed g (bytes σ.val)) (.Signed σ l, C') ⦄ :=
  spec_mono (rest_spec (h.move { h.fields with task := rfl } (O' := { O with task := none }) { h.inv with task := nofun }) ha) fun ⟨l, C'⟩ ⟨e, k⟩ =>
    ⟨by simp only [said, Office.signed, ← e], k.is, k.roster, k.inv.fit (.inl rfl)⟩
omit X in
/-- Parts that are owed after a turn. -/
theorem Gave.more {y u} {C : Coordinator} (h : Gave g t B R y (u, C)) (v) {L : List (List Part)} (e : partsOf v = List.zipWith (· ++ ·) y.1.owed L)
    (hL : L.length = g.profile.n.val ∧ ∀ l ∈ L, ∀ x ∈ l, x.1 < 128) :
    Gave g t B R ({ y.1 with owed := List.zipWith (· ++ ·) y.1.owed L }, y.2) (u, { C with owed := v }) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have n := h4.holders
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n
  refine ⟨h1, h2.move { h2.fields with owed := e } rfl h2.work, h3, { h4 with holders := by simp [n, hL.1], parts := ⟨fun l m x k => ?_, h4.parts.2⟩ }⟩
  simp only [List.mem_append] at m
  rcases m with (m | m) | m
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 m
    rw [List.getElem_zipWith, List.mem_append] at k
    exact k.elim (h4.parts.1 _ (by simp) x) (hL.2 _ (List.getElem_mem _) x)
  all_goals exact h4.parts.1 l (by simp [m]) x k

end Refine.FrazilRobust.Proof.Bureau
