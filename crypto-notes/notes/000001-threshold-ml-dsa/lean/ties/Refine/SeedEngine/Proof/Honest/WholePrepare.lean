import Refine.SeedEngine.Proof.Honest.WholeDefs
/-! # Join, gifts and the steps before a message -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys} {done : ℕ} {g : Bytes} {x z x' y : ℕ → Party} {m reply : ℕ → Bytes}
  {c c' : Coordinator}

/-! ## Steps that keep the view, the claims and the weights -/
structure Alike (a b : Party) : Prop where
  plan : b.plan = a.plan
  me : b.me = a.me
  done : b.done = a.done
  g : b.g = a.g
  rid : b.rid = a.rid
  link : ∀ y ∈ b.link, ∃ y' ∈ a.link, y.weights = y'.weights
theorem Alike.refl (a : Party) : Alike a a := ⟨rfl, rfl, rfl, rfl, rfl, fun y h => ⟨y, h, rfl⟩⟩
theorem Alike.trans {a b c : Party} (h : Alike a b) (h' : Alike b c) : Alike a c :=
  ⟨h'.plan.trans h.plan, h'.me.trans h.me, h'.done.trans h.done, h'.g.trans h.g, h'.rid.trans h.rid, fun y hy => by
    obtain ⟨u, hu, e⟩ := h'.link y hy
    obtain ⟨w, hw, e'⟩ := h.link u hu
    exact ⟨w, hw, e.trans e'⟩⟩
def Stays (a b : Party) : Prop := Alike a b ∧ b.coins = a.coins ∧ b.claims = a.claims
theorem Stays.refl (a : Party) : Stays a a := ⟨.refl a, rfl, rfl⟩

theorem Inv.alike (h : Inv P T x c done) (e : ∀ j ∈ allTargets P, Alike (x j) (z j))
    (coins : ∃ o, ∀ j ∈ members (preparers P), (z j).coins = o)
    (claims : (∀ j ∈ members (preparers P), (z j).claims = []) ∨ Tracked P T z done) : Inv P T z c done := by
  obtain ⟨id, hid⟩ := h.rid
  obtain ⟨w, hw⟩ := h.weights
  refine ⟨fun j hj => ?_, h.next, ⟨id, fun j hj => (e j hj).rid.trans (hid j hj)⟩, coins, ⟨w, fun j hj y hy => ?_⟩, claims⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.state j hj
    exact ⟨(e j hj).plan.trans a1, (e j hj).me.trans a2, (e j hj).done.trans a3, (e j hj).g.trans a4⟩
  · obtain ⟨u, hu, eu⟩ := (e j (target_of hj)).link y hy
    exact eu.trans (hw j hj u hu)
theorem Inv.stays (h : Inv P T x c done) (e : ∀ j ∈ allTargets P, Alike (x j) (z j))
    (e' : ∀ j ∈ members (preparers P), (z j).coins = (x j).coins ∧ (z j).claims = (x j).claims) : Inv P T z c done := by
  obtain ⟨o, ho⟩ := h.coins
  refine h.alike e ⟨o, fun j hj => (e' j hj).1.trans (ho j hj)⟩ (h.claims.imp (fun a j hj => (e' j hj).2.trans (a j hj)) ?_)
  rintro ⟨a, cl, b, t⟩
  exact ⟨a, cl, fun j hj => (e' j hj).2.trans (b j hj), t⟩
theorem Inv.update (h : Inv P T x c done) {j : ℕ} {a : Party} (e : Stays (x j) a) : Inv P T (Function.update x j a) c done := by
  have all (l : ℕ) : Stays (x l) (Function.update x j a l) := by
    by_cases d : l = j
    · subst d; rw [Function.update_self]; exact e
    · rw [Function.update_of_ne d]; exact .refl _
  exact h.stays (fun l _ => (all l).1) fun l _ => (all l).2

theorem inv_join {s : ℕ → name.Salt} {q held u} (h : ∀ j ∈ allTargets P, start (k j) (s j) q held P = .ok (x j, m j) ∧
    (x j).take aes (k j) (x j).kept = .ok (.ok (), y j)) (me : ∀ j ∈ allTargets P, (k j).me.val = j) :
    Inv P T y ⟨rid q held, some 1, u⟩ 0 := by
  have each : ∀ j ∈ allTargets P, (y j).plan = P ∧ (y j).me = j ∧ (y j).done = 0 ∧ (y j).g = rid q held ∧ (y j).rid = rid q held ∧
      (y j).coins = none ∧ (∀ l ∈ (y j).link, l.weights = []) ∧ (y j).claims = [] := fun j hj => by
    obtain ⟨e1, e2⟩ := h j hj
    have st : (x j).plan = P ∧ (x j).me = j ∧ (x j).done = 0 ∧ (x j).g = rid q held ∧ (x j).rid = rid q held ∧ (x j).coins = none ∧
        (x j).link = none ∧ (x j).claims = [] ∧ (x j).stage = .Joined := by
      unfold start at e1
      split at e1
      · rw [← (Prod.mk.inj (Except.ok.inj e1)).1]
        exact ⟨rfl, me j hj, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases e1
    generalize x j = a at *
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := st
    obtain ⟨b, e3, e4⟩ := halts_map.1 e2
    obtain ⟨e5, e6⟩ := Prod.mk.inj (Party.ends_ok e4)
    rw [← e6]
    split at e3
    · unfold Party.joined at e3
      split at e3
      · rw [← halts_pure.1 e3] at e5; cases e5
      split at e3
      · rw [← halts_pure.1 e3] at e5; cases e5
      dsimp only at e3
      split at e3
      · rw [← halts_pure.1 (need_bind.1 e3).2]
        exact ⟨s1, s2, s3, s4, s5, s6, fun l hl => by cases hl; rfl, s8⟩
      · rw [← halts_pure.1 e3]
        exact ⟨s1, s2, s3, s4, s5, s6, fun l hl => by simp [s7] at hl, s8⟩
    · rw [if_neg (by rw [s9]; simp)] at e3
      rw [← halts_pure.1 e3] at e5; cases e5
  exact ⟨fun j hj => ⟨(each j hj).1, (each j hj).2.1, (each j hj).2.2.1, (each j hj).2.2.2.1⟩, rfl,
    ⟨_, fun j hj => (each j hj).2.2.2.2.1⟩, ⟨none, fun j hj => (each j (target_of hj)).2.2.2.2.2.1⟩,
    ⟨[], fun j hj => (each j (target_of hj)).2.2.2.2.2.2.1⟩, .inl fun j hj => (each j (target_of hj)).2.2.2.2.2.2.2⟩
theorem inv_gift (h : Inv P T x c done) {j : ℕ} {a : Party} (e : Gift (x j) a) : Inv P T (Function.update x j a) c done := by
  refine h.update ?_
  cases e with
  | factors i l _ =>
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, fun y hy => ?_⟩, rfl, rfl⟩
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨u, hu, rfl⟩
  | _ => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, fun y h => ⟨y, h, rfl⟩⟩, rfl, rfl⟩
theorem form_stays (a : Party) : Stays a a.form := ⟨⟨rfl, rfl, rfl, rfl, rfl, fun y h => ⟨y, h, rfl⟩⟩, rfl, rfl⟩
theorem inv_settle (h : Inv P T x c done) {j : ℕ} (e : (x j).settle.1 = .ok ()) : Inv P T (Function.update x j (x j).settle.2) c done := by
  refine h.update ?_
  unfold Party.settle at e ⊢
  split
  · exact form_stays _
  · rename_i d; rw [if_neg d] at e; cases e

/-! ## The parts of prepare -/
theorem bind_ite {α β : Type} {c : Prop} [Decidable c] (m n : Halts α) (f : α → Halts β) :
    (if c then m >>= f else n >>= f) = (if c then m else n) >>= f := by split <;> rfl
theorem link_stays {a b : Party} {e} (g : (if a.Prepares then a.linkStep else pure (.ok (), a)) = .ok (e, b)) : Stays a b := by
  unfold Party.linkStep at g
  repeat' split at g
  all_goals simp only [need_bind, draws_bind, halts_pure] at g
  all_goals first
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj g; exact .refl _)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj g.2; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, fun y h => ⟨y, h, rfl⟩⟩, rfl, rfl⟩)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj g.2
       exact ⟨⟨rfl, rfl, rfl, rfl, rfl, fun y h => ⟨_, ‹a.link = some _›, by cases h; rfl⟩⟩, rfl, rfl⟩)
    | (obtain ⟨-, u, hu, g⟩ := g
       obtain ⟨-, rfl⟩ := Prod.mk.inj g
       refine ⟨⟨rfl, rfl, rfl, rfl, rfl, fun y h => ⟨_, ‹a.link = some _›, ?_⟩⟩, rfl, rfl⟩
       cases h
       unfold linkProve at hu
       dsimp only at hu
       split at hu <;> cases hu
       rfl)
theorem prepare_parts {a b : Party} (g : a.prepare = .ok (.ok (), b)) : ∃ u w, Stays a u ∧
    (if a.Prepares ∧ a.done = a.plan.weighed.val then u.weighRows else pure u) = .ok w ∧
    (w.claims ≠ [] → ∀ f ∈ w.plan.folds.val, GroupsThere w.plan f w.mem (w.done - w.plan.weighed.val)) ∧
    b = { w with stage := .Prepared, mem.handed := (w.plan.folds.val.zip w.claims).foldl w.handIn w.mem.handed } := by
  simp only [Party.prepare, bind_ite] at g
  split at g
  · cases halts_pure.1 g
  split at g
  · cases halts_pure.1 g
  obtain ⟨⟨e1, u⟩, g1, g⟩ := halts_bind.1 g
  have s := link_stays g1
  split at g
  · rename_i c; cases halts_pure.1 g; exact absurd rfl c
  split at g
  · cases halts_pure.1 g
  obtain ⟨w, g2, g⟩ := halts_bind.1 g
  obtain ⟨n, g⟩ := need_bind.1 g
  exact ⟨u, w, ⟨(form_stays a).1.trans s.1, s.2.1, s.2.2⟩, g2, fun c => (n c).2, (Prod.mk.inj (halts_pure.1 g)).2.symm⟩
theorem weigh_parts {u w : Party} (g : u.weighRows = .ok w) : (u.coins = none ∧ w = u) ∨ ∃ t i a, u.coins = some (t, i) ∧
    (∀ f ∈ u.plan.folds.val, RowsThere u.plan f u.mem) ∧
    u.plan.folds.val.foldlM (fun (s : List Claimed × ℕ) f => (batch u.plan f u.mem t s.2).map fun b => (s.1 ++ [b.1], b.2)) ([], i) = some a ∧
    w = { u with claims := a.1, coins := some (t, a.2) } := by
  unfold Party.weighRows at g
  split at g
  · exact .inl ⟨‹_›, (halts_pure.1 g).symm⟩
  · rename_i c hc
    obtain ⟨n, g⟩ := need_bind.1 g
    obtain ⟨a, e, g⟩ := draws_bind.1 g
    exact .inr ⟨c.1, c.2, a, hc, n.2, e, (halts_pure.1 g).symm⟩

/-! ## The first claims -/
section Ring
variable {R : Type} [CommRing R] {C : Checks R} {pt slot : ℕ → R} {f : Folds}
omit [CommRing R] in
theorem order_lt (hf : FoldsOk C P f) {i : ℕ} (hi : i ∈ order f) : i < P.lines.val.length := by
  rcases List.mem_append.1 hi with hi | hi
  exacts [List.mem_range.1 (List.mem_of_mem_filter (hf.small.subset hi)), List.mem_range.1 (List.mem_of_mem_filter (hf.whole.subset hi))]
theorem rows_on (pl : Placed P) (so : T.Sound P) (hm : f ∈ P.folds.val) (hf : FoldsOk C P f) {X : ℕ → Mem}
    (spread : ∀ w, Spread P w → ∀ s < P.terms.slots.val, OnCurve pt (slot s) (preparers P) P.terms.f.val
      (fun j => (C.values (T.points j w)).getD s 0) ((C.values (T.values w)).getD s 0))
    (hX : ∀ j ∈ members (preparers P), T.Covers j (X j) ∧ RowsThere P f (X j)) : RowsOn C pt slot P f (preparers P) X T.mem := by
  refine ⟨fun i hi => ?_, fun a ha => ?_⟩
  · have lt := order_lt hf hi
    have mem : line P i ∈ P.lines.val := line_eq lt ▸ List.getElem_mem lt
    have ok := (hf.lines i hi).2.2
    dsimp only
    split
    · rename_i s hs
      simp only [RowOk, hs] at ok
      refine ⟨fun w hw => ?_, fun u hu j hj => (hX j hj).1.publics _ (((hX j hj).2.1 i hi).2.2 u hu)⟩
      obtain ⟨e1, e2⟩ := pl.lines _ mem s hs w hw
      have wire : IsWire P w (line P i).ring (line P i).count.val ∧ ∀ j ∈ members (preparers P), ((X j).points w).There := by
        rcases List.mem_append.1 hw with d | d
        · exact ⟨ok.2.2.1.2.2 w d, fun j hj => ((hX j hj).2.1 i hi).1 w (List.mem_append_left _ d)⟩
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 d
          have ha : a ∈ (line P i).wire := by simpa using ha
          exact ⟨ok.2.2.2.1 a ha, fun j hj => ((hX j hj).2.1 i hi).2.1 a ha⟩
      have := so.shared w wire.1.1 e2
      rw [Table.Shares, wire.1.2.1, wire.1.2.2, e1] at this
      exact this.congr (fun j hj => ((hX j hj).1.points w (wire.2 j hj)).symm) rfl
    · rename_i hs
      intro a ha s hs'
      have ha : (line P i).form.linear = some a := ha
      refine (spread a.val ⟨_, mem, hs, by rw [ha]; rfl⟩ s hs').congr (fun j hj => ?_) rfl
      rw [(hX j hj).1.points a.val (((hX j hj).2.1 i hi).1 _ (by simp [reads, formWires, ha]))]
  · have l := hf.last
    have ha' : f.last = some a := ha
    simp only [ha'] at l
    obtain ⟨e1, e2, -⟩ := (pl.folds f hm).1 a ha
    have := so.shared _ l.2.1.1 e2
    rw [Table.Shares, l.2.1.2.1, l.2.1.2.2, e1] at this
    exact this.congr (fun j hj => ((hX j hj).1.points _ ((hX j hj).2.2.1 a ha)).symm) rfl
theorem first_in (hb : P.run = false) (hf : FoldsOk C P f) (B : BatchIn C pt slot P f (preparers P)) {X : ℕ → Mem} (on : RowsOn C pt slot P f (preparers P) X T.mem)
    (hold : Check.RowsHold C P f T.mem) (t : Tape) (i : ℕ) : (∀ j, Side.batch C P f (X j) t i = none) ∨ ∃ (σ : ℕ → Side R) (n : ℕ),
      (∀ j, Side.batch C P f (X j) t i = some (σ j, n)) ∧ TrIn P T C pt slot f (level P f P.weighed.val) P.weighed.val σ := by
  have := B X T.mem t i on hold
  split at this
  · exact .inl this
  · rename_i a ha
    obtain ⟨σ, e, tr⟩ := this
    have l0 : level P f P.weighed.val = 0 := by simp [level]
    have hw := hf.levels.2.1 hb
    refine .inr ⟨σ, a.2, e, a.1, l0 ▸ tr, ⟨fun _ => t, fun _ => i, fun _ => a.2, fun _ => a.1, ha, fun n hn => ?_, rfl⟩, fun b hb hr => ?_⟩
    · omega
    · have l := hf.last
      have hb' : f.last = some b := hb
      simp only [hb'] at l
      have := hw ▸ l.2.2.2
      omega
end Ring

theorem tr_batch (ok : RunOk P) (hP : OnFields P) (pl : Placed P) (so : T.Sound P) {f : Folds} (hm : f ∈ P.folds.val) {X : ℕ → Mem}
    (hX : ∀ j ∈ members (preparers P), T.Covers j (X j) ∧ RowsThere P f (X j)) (t : Tape) (i : ℕ) :
    (∀ j, batch P f (X j) t i = none) ∨ ∃ (cl : ℕ → Claimed) (n : ℕ), (∀ j, batch P f (X j) t i = some (cl j, n)) ∧
      Tr P T f P.weighed.val cl := by
  have B := batchTracks_holds P hP ok.check f hm (preparers P)
  have H := so.rows f hm
  unfold batch Tr
  by_cases r : f.ring = .K
  · simp only [if_pos r] at B H ⊢
    have F := Check.Proof.foldsK ok.check hm r
    simp only [r]
    rcases first_in ok.batch F B (rows_on pl so hm F (fun w hw s hs => (so.spread w hw s hs).1) hX) H t i with e | ⟨σ, n, e, tr⟩
    · exact .inl fun j => by rw [e j]; rfl
    · exact .inr ⟨fun j => .k (σ j), n, fun j => by rw [e j]; rfl, σ, fun _ _ => rfl, tr⟩
  · simp only [if_neg r] at B H ⊢
    have rF := (hP.rings_whole (List.mem_map_of_mem (f := (·.ring)) hm)).resolve_left r
    have F := Check.Proof.foldsF ok.check hm rF
    simp only [rF]
    rcases first_in ok.batch F B (rows_on pl so hm F (fun w hw s hs => (so.spread w hw s hs).2) hX) H t i with e | ⟨σ, n, e, tr⟩
    · exact .inl fun j => by rw [e j]; rfl
    · exact .inr ⟨fun j => .f (σ j), n, fun j => by rw [e j]; rfl, σ, fun _ _ => rfl, tr⟩
theorem Tr.congr {f : Folds} {cl cl' : ℕ → Claimed} (h : Tr P T f done cl) (e : ∀ j ∈ members (preparers P), cl' j = cl j) :
    Tr P T f done cl' := by
  unfold Tr at h ⊢
  split <;> rename_i r <;> simp only [r, if_true, if_false] at h <;> obtain ⟨σ, a, b⟩ := h <;>
    exact ⟨σ, fun j hj => (e j hj).trans (a j hj), b⟩

/-! ## What is handed in -/
theorem fold_places (ok : RunOk P) (hP : OnFields P) {f : Folds} (hm : f ∈ P.folds.val) :
    (∀ l < f.levels.val.length, (step P (nats f.levels.val)[l]!).ring = f.ring ∧ (step P (nats f.levels.val)[l]!).kind = .Kept) ∧
    ∀ a ∈ f.last, (step P a.2.val).ring = f.ring ∧ (step P a.2.val).kind = .Open := by
  have main {R : Type} [CommRing R] {C : Checks R} (F : FoldsOk C P f) (e : C.whole = f.ring) :
      (∀ l < f.levels.val.length, (step P (nats f.levels.val)[l]!).ring = f.ring ∧ (step P (nats f.levels.val)[l]!).kind = .Kept) ∧
      ∀ a ∈ f.last, (step P a.2.val).ring = f.ring ∧ (step P a.2.val).kind = .Open := by
    refine ⟨fun l hl => ?_, fun a ha => ?_⟩
    · have := (F.levels.2.2 l (F.levels.1 ▸ hl)).1
      exact ⟨this.2.2.1.trans e, this.2.1⟩
    · have l := F.last
      have ha' : f.last = some a := ha
      simp only [ha'] at l
      exact ⟨l.2.2.1.2.2.1.trans e, l.2.2.1.2.1⟩
  rcases hP.rings_whole (List.mem_map_of_mem (f := (·.ring)) hm) with r | r
  exacts [main (Check.Proof.foldsK ok.check hm r) r.symm, main (Check.Proof.foldsF ok.check hm r) r.symm]
theorem handIn_other {w : Party} (ok : RunOk w.plan) (hP : OnFields w.plan) (h : ℕ → Vec) {d : Folds × Claimed} (hm : d.1 ∈ w.plan.folds.val) {p : ℕ}
    (hp : (step w.plan p).ring ≠ d.1.ring) : w.handIn h d p = h p := by
  obtain ⟨a1, a2⟩ := fold_places ok hP hm
  have first : (if w.done - w.plan.weighed.val < d.1.levels.val.length ∧ w.plan.parties.wide.val.testBit w.me then
      Function.update h (nats d.1.levels.val)[w.done - w.plan.weighed.val]! (values w.plan d.1 w.mem (w.done - w.plan.weighed.val) d.2) else h) p =
      h p := by
    split
    · rename_i c; exact Function.update_of_ne (fun e => hp (by rw [e]; exact (a1 _ c.1).1)) _ _
    · rfl
  unfold Party.handIn
  cases e : d.1.last with
  | none => exact first
  | some a =>
    simp only [Option.elim]
    split
    · rw [Function.update_of_ne fun e' => hp (by rw [e']; exact (a2 a e).1)]; exact first
    · exact first
theorem foldl_handIn {w : Party} (ok : RunOk w.plan) (hP : OnFields w.plan) {p : ℕ} : ∀ (L : List (Folds × Claimed)) (h : ℕ → Vec), (∀ d ∈ L, d.1 ∈ w.plan.folds.val) →
    ((∀ d ∈ L, (step w.plan p).ring ≠ d.1.ring) → L.foldl w.handIn h p = h p) ∧
    (L.Pairwise (fun a b => a.1.ring ≠ b.1.ring) → ∀ d ∈ L, (step w.plan p).ring = d.1.ring → ∃ h', L.foldl w.handIn h p = w.handIn h' d p)
  | [], h, _ => ⟨fun _ => rfl, fun _ d hd => by cases hd⟩
  | a :: L, h, hm => by
    have ih := foldl_handIn ok hP (p := p) L (w.handIn h a) fun d hd => hm d (List.mem_cons_of_mem _ hd)
    refine ⟨fun n => ?_, fun pw d hd e => ?_⟩
    · rw [List.foldl_cons, ih.1 fun d hd => n d (List.mem_cons_of_mem _ hd), handIn_other ok hP h (hm a (by simp)) (n a (by simp))]
    · rw [List.pairwise_cons] at pw
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨h, ih.1 fun b hb => e ▸ pw.1 b hb⟩
      · exact ih.2 pw.2 d hd e
theorem hands_of {w : Party} (ok : RunOk w.plan) (hP : OnFields w.plan) (need : w.claims ≠ [] → ∀ f ∈ w.plan.folds.val,
    GroupsThere w.plan f w.mem (w.done - w.plan.weighed.val)) {i : ℕ} (hi : i < w.plan.folds.val.length) {cl} (e : w.claims[i]? = some cl) :
    HandsIn w.plan w.plan.folds.val[i]! w.done w.me
      { w.mem with handed := (w.plan.folds.val.zip w.claims).foldl w.handIn w.mem.handed } cl := by
  rw [getElem!_pos w.plan.folds.val i hi]
  have hm := List.getElem_mem hi
  obtain ⟨a1, a2⟩ := fold_places ok hP hm
  have mem : (w.plan.folds.val[i], cl) ∈ w.plan.folds.val.zip w.claims :=
    List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem hi, e⟩⟩
  have pw : (w.plan.folds.val.zip w.claims).Pairwise fun a b => a.1.ring ≠ b.1.ring := by
    have nd : (w.plan.folds.val.map (·.ring)).Nodup := hP.ringsF.2.nodup (by simp)
    have sub : ((w.plan.folds.val.zip w.claims).map (·.1.ring)).Sublist (w.plan.folds.val.map (·.ring)) := by
      generalize w.plan.folds.val = A
      generalize w.claims = B
      induction A generalizing B with
      | nil => simp
      | cons a A ih => cases B with
        | nil => simp
        | cons b B => simpa using ih B
    exact List.pairwise_map.1 (sub.nodup nd)
  have at' (p) (hp) := (foldl_handIn ok hP (p := p) _ w.mem.handed fun d hd => (List.of_mem_zip hd).1).2 pw _ mem hp
  refine ⟨need (by rintro n; simp [n] at e) _ hm, fun hl hw => ?_, fun a ha hr hs => ?_⟩
  · obtain ⟨h', eh⟩ := at' _ (a1 _ hl).1
    refine eh.trans ?_
    have first : (if w.done - w.plan.weighed.val < w.plan.folds.val[i].levels.val.length ∧ w.plan.parties.wide.val.testBit w.me then
        Function.update h' (nats w.plan.folds.val[i].levels.val)[w.done - w.plan.weighed.val]!
          (values w.plan w.plan.folds.val[i] w.mem (w.done - w.plan.weighed.val) cl) else h')
        (nats w.plan.folds.val[i].levels.val)[w.done - w.plan.weighed.val]! =
        values w.plan w.plan.folds.val[i] w.mem (w.done - w.plan.weighed.val) cl := by
      rw [if_pos ⟨hl, hw⟩, Function.update_self]
    refine Eq.trans ?_ (first.trans (by cases cl <;> rfl))
    unfold Party.handIn
    cases e' : w.plan.folds.val[i].last with
    | none => rfl
    | some a =>
      simp only [Option.elim]
      split
      · exact Function.update_of_ne (fun d => by have := (a1 _ hl).2; rw [d, (a2 a e').2] at this; cases this) _ _
      · rfl
  · obtain ⟨h', eh⟩ := at' _ (a2 a ha).1
    refine eh.trans ?_
    have ha' : w.plan.folds.val[i].last = some a := ha
    unfold Party.handIn
    simp only [ha', Option.elim]
    rw [if_pos ⟨hr, hs⟩, Function.update_self]
    cases cl <;> rfl

theorem inv_prepare (ok : RunOk P) (hP : OnFields P) (pl : Placed P) (so : T.Sound P) (h : Inv P T x c done)
    (e : ∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem) : Inv P T z c done ∧ Hands P z done := by
  have parts (j) (hj : j ∈ allTargets P) := prepare_parts (e j hj).1
  have : Nonempty Party := ⟨x 0⟩
  choose! u w s1 s2 s3 s4 using parts
  have wu (j) (hj : j ∈ allTargets P) : Alike (u j) (w j) ∧ (w j).mem = (u j).mem := by
    have := s2 j hj
    split at this
    · rcases weigh_parts this with ⟨-, e⟩ | ⟨t, i, a, -, -, -, e⟩ <;> rw [e]
      · exact ⟨.refl _, rfl⟩
      · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, fun y h => ⟨y, h, rfl⟩⟩, rfl⟩
    · rw [← halts_pure.1 this]; exact ⟨.refl _, rfl⟩
  have zw (j) (hj : j ∈ allTargets P) : Stays (w j) (z j) := by
    rw [s4 j hj]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, fun y h => ⟨y, h, rfl⟩⟩, rfl, rfl⟩
  have all (j) (hj : j ∈ allTargets P) : Alike (x j) (z j) := ((s1 j hj).1.trans (wu j hj).1).trans (zw j hj).1
  have prep (j) (hj : j ∈ members (preparers P)) : (x j).Prepares := by
    obtain ⟨a1, a2, -⟩ := h.state j (target_of hj)
    rw [Party.Prepares, a1, a2]
    exact (Finset.mem_filter.1 hj).2
  refine ⟨?_, fun j hj i hi cl ec => ?_⟩
  · have same (q : ∀ j ∈ members (preparers P), w j = u j) : Inv P T z c done := h.stays all fun j hj => by
      have t := target_of hj
      rw [(zw j t).2.1, (zw j t).2.2, q j hj]
      exact (s1 j t).2
    by_cases d : done = P.weighed.val
    swap
    · refine same fun j hj => ?_
      obtain ⟨a1, -, a3, -⟩ := h.state j (target_of hj)
      have := s2 j (target_of hj)
      rw [if_neg (by rw [a1, a3]; exact fun c => d c.2)] at this
      exact (halts_pure.1 this).symm
    have wr (j) (hj : j ∈ members (preparers P)) : (u j).weighRows = .ok (w j) := by
      obtain ⟨a1, -, a3, -⟩ := h.state j (target_of hj)
      have := s2 j (target_of hj)
      rwa [if_pos ⟨prep j hj, by rw [a1, a3, d]⟩] at this
    obtain ⟨o, ho⟩ := h.coins
    have uo (j) (hj : j ∈ members (preparers P)) : (u j).coins = o := (s1 j (target_of hj)).2.1.trans (ho j hj)
    cases o with
    | none =>
      refine same fun j hj => ?_
      rcases weigh_parts (wr j hj) with ⟨-, e⟩ | ⟨t, i, a, e, -⟩
      · exact e
      · rw [uo j hj] at e; cases e
    | some o =>
      obtain ⟨t, i⟩ := o
      have run (j) (hj : j ∈ members (preparers P)) : (∀ f ∈ P.folds.val, T.Covers j (u j).mem ∧ RowsThere P f (u j).mem) ∧
          ∃ a, P.folds.val.foldlM (fun (s : List Claimed × ℕ) f => (batch P f (u j).mem t s.2).map fun b => (s.1 ++ [b.1], b.2)) ([], i) =
            some a ∧ (z j).claims = a.1 ∧ (z j).coins = some (t, a.2) := by
        have tj := target_of hj
        have up : (u j).plan = P := (s1 j tj).1.plan.trans (h.state j tj).1
        have cov : T.Covers j (u j).mem := by
          have := (e j tj).2
          rw [s4 j tj] at this
          rw [← (wu j tj).2]
          exact ⟨this.points, this.values, this.publics⟩
        rcases weigh_parts (wr j hj) with ⟨e, -⟩ | ⟨t', i', a, e1, e2, e3, e4⟩
        · rw [uo j hj] at e; cases e
        · rw [uo j hj] at e1
          cases e1
          rw [up] at e2 e3
          exact ⟨fun f hf => ⟨cov, e2 f hf⟩, a, e3, by rw [(zw j tj).2.2, e4], by rw [(zw j tj).2.1, e4]⟩
      rcases Check.Proof.batch_all Check.Proof.blank (fun j f i => batch P f (u j).mem t i)
        (fun f c _ => ∃ cl, (∀ j, c j = some (cl j)) ∧ Tr P T f P.weighed.val cl) P.folds.val
        (fun f hf i => (tr_batch ok hP pl so hf (fun j hj => (run j hj).1 f hf) t i).imp_right fun ⟨cl, n, a, b⟩ =>
          ⟨cl, n, Check.Proof.blank, a, cl, fun _ => rfl, b⟩) i (fun _ => []) with n | ⟨cs, n, -, a, b⟩
      · obtain ⟨j, hj⟩ := Finset.card_pos.1 (by have := ok.plain.preparers_card; omega : 0 < (members (preparers P)).card)
        obtain ⟨a, ea, -⟩ := (run j hj).2
        rw [n j] at ea; cases ea
      · have got (j) (hj : j ∈ members (preparers P)) : (z j).claims = cs j ∧ (z j).coins = some (t, n) := by
          obtain ⟨r, er, b⟩ := (run j hj).2
          rw [(a j).1] at er
          obtain rfl := Option.some.inj er
          exact b
        refine h.alike all ⟨_, fun j hj => (got j hj).2⟩ (.inr ⟨d.ge, fun i j => (cs j).getD i Check.Proof.blank, fun j hj => ?_, fun i hi => ?_⟩)
        · rw [(got j hj).1]
          exact List.ext_getElem (by simp [(a j).2]) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, h1]
        · obtain ⟨cl, e1, e2⟩ := b i hi
          rw [getElem!_pos P.folds.val i hi, d]
          exact e2.congr fun j _ => by simp [List.getD_eq_getElem?_getD, e1 j]
  · have tj := target_of hj
    have a := (s1 j tj).1.trans (wu j tj).1
    obtain ⟨a1, a2, a3, -⟩ := h.state j tj
    have p1 : (w j).plan = P := a.plan.trans a1
    have := hands_of (w := w j) (p1 ▸ ok) (p1 ▸ hP) (s3 j tj) (p1 ▸ hi) ((zw j tj).2.2 ▸ ec)
    rw [s4 j tj]
    rw [a.done.trans a3, a.me.trans a2] at this
    subst p1
    exact this

end Refine.SeedEngine.Batch.Proof.Whole
