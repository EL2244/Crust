import MoulinTables.Proof.Engine.Unread
import Common.HintMlwe.Proof.Sample

/-! # The streams of a name are drawn when it first appears, with keys from the tables -/
noncomputable section
namespace MoulinTables.Run.Late
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Kernel Unread
open MoulinCores (coupled_maps coupled_binds coupled_seq)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : ℕ) (X : F.Rules C C') {α β : Type}

/-- The state after the first appearance of a name. -/
def born (s : Left F C C') (rid : F.Dg) (h : F.Sources × F.Values) (υ : F.Rounds) : Left F C C' :=
  (s.1, { s.2.1 with hid := update s.2.1.hid rid h, known := s.2.1.known.map fun n P => update (n P) rid (withRounds (n P rid) υ) }, update s.2.2 rid (some υ))
def touchP (s : Left F C C') (rid : F.Dg) : O F C C' (Left F C C') := if (s.2.2 rid).isSome then pure s else
  (fun b => born s rid b.2 b.1) <$> sample (unif (F.Rounds × (F.Sources × F.Values)))
/-- The late host, for each way to draw the streams of a new name. -/
def lateBy (touch : Left F C C' → F.Dg → O F C C' (Left F C C')) (key : Key) :
    (x : Move' F C C') → Left F C C' → O F C C' (x.Reply ℕ (Adv.Ans _) × Left F C C')
  | .read rid, s => if s.1.fixed ∧ s.1.desk.book.key ≠ none then (fun s => (s.2.2 rid, s)) <$> touch s rid else pure (none, s)
  | .start j x, s => left N X key 0 (.start j x) (s.1, s.2.1) >>= fun r : Option (F.Dg × ℕ) × _ =>
    r.1.elim (pure (none, r.2.1, r.2.2, s.2.2)) fun b => (some b, ·) <$> touch (r.2.1, r.2.2, s.2.2) b.1
  | x, s => lateLeft N X key x s
theorem late_eq (key : Key) : lateLeft N X key = lateBy N X touchL key := by
  funext x s
  cases x
  case start j x =>
    refine congrArg (left N X key 0 (.start j x) (s.1, s.2.1) >>= ·) (funext ?_)
    rintro ⟨_ | b, r⟩ <;> rfl
  all_goals rfl
variable (key : Key)
theorem by_shared (touch) (x : Move' F C C') (hx : Shared x) (s : Left F C C') :
    lateBy N X touch key x s = (fun r => (r.1, r.2.1, r.2.2, s.2.2)) <$> left N X key 0 x (s.1, s.2.1) := by
  cases x <;> first | exact hx.elim | rfl

/-! ## The moves of the left side -/
section Forms
variable (υ : F.Dg → F.Rounds) (s : F.Home) (f : (F.setting C C').Func)
theorem left_shared (x : Move' F C C') (hx : Shared x) : left N X key υ x (s, f) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (turnBy N (F.runPorts C C') key 0 x s).serve (runs X) f := by
  rw [Over.left, serveRuns_eq, turn_same N key υ s x hx]
theorem left_fix (k) : left N X key υ (.fix k) (s, f) = pure (if s.fixed then ((), s, f) else
    ((), { s with fixed := True }, { f with known := some (f.known.getD fun _ rid => withRounds (k.src rid) (υ rid)) })) := by
  simp only [Over.left, serveRuns_eq, turnBy]; split_ifs <;> rfl
theorem left_read (rid) : left N X key υ (.read rid) (s, f) = pure (if s.fixed ∧ s.desk.book.key ≠ none then some (υ rid) else none, s, f) := rfl
/-- The memory after a start. -/
def started (j : p.Party) (x : F.Order ⊕ Bytes) (b : Option (F.Dg × ℕ)) : F.Home := match b, x with
  | some b, .inl o => { s with runs := update s.runs j (update (s.runs j) (s.salts j) (some (b.1, o))) }
  | _, _ => s
theorem left_start (j x) : left N X key υ (.start j x) (s, f) = if s.fixed ∧ s.desk.book.key ≠ none then
    (fun r => (r.1, started s j x r.1, r.2)) <$> port (user X.profile (.start j x ()) f) else pure (none, s, f) := by
  simp only [Over.left, serveRuns_eq, turnBy]; split_ifs
  · rw [serve_map, Functor.map_map]
    simp only [runPorts, port, via_call, serve_call, runs]
    refine congrArg (· <$> _) (funext ?_)
    rintro ⟨_ | b, f⟩ <;> cases x <;> rfl
  · rfl
theorem started_fixed (j x b) : (started s j x b).fixed = s.fixed := by rcases b with _ | b <;> cases x <;> rfl
theorem start_kept (j x) : Leaves (fun r => r.2.hid = f.hid ∧ r.2.known = f.known ∧
    ∀ rid, (r.2.records rid).isSome → (f.records rid).isSome ∨ ∃ b ∈ (r.1 : Option (F.Dg × ℕ)), b.1 = rid) (user X.profile (.start j x ()) f) := by
  simp only [user]
  split
  · exact ⟨rfl, rfl, fun _ => .inl⟩
  · split_ifs
    · refine leaves_bind (leaves_true _) fun rid _ => ?_
      show (fun r : Option (F.Dg × ℕ) × (F.setting C C').Func => r.2.hid = f.hid ∧ r.2.known = f.known ∧
        ∀ rid, (r.2.records rid).isSome → (f.records rid).isSome ∨ ∃ b ∈ r.1, b.1 = rid) (ite _ _ _)
      split_ifs
      · refine ⟨rfl, rfl, fun r e => ?_⟩
        by_cases d : r = rid
        · exact .inr ⟨_, rfl, d.symm⟩
        · exact .inl (by simpa [Func.note, update_of_ne d] using e)
      · exact ⟨rfl, rfl, fun _ => .inl⟩
    · exact ⟨rfl, rfl, fun _ => .inl⟩
end Forms

/-! ## Late draws -/
abbrev Cells (F : Frame p) := F.Dg → F.Rounds × (F.Sources × F.Values)
def hidOf (c : Cells F) (ρ : F.Dg → Option F.Rounds) (t : F.Dg → F.Sources × F.Values) : F.Dg → F.Sources × F.Values :=
  fun rid => if (ρ rid).isSome then t rid else (c rid).2
def knownOf (c : Cells F) (ρ : F.Dg → Option F.Rounds) (n : Known F) : Known F :=
  fun rid => if (ρ rid).isSome then n rid else withRounds (n rid) (c rid).1
def roundsOf (c : Cells F) (ρ : F.Dg → Option F.Rounds) : F.Dg → F.Rounds := fun rid => (ρ rid).getD (c rid).1
variable (F C C') in
abbrev Early := (F.Home × (F.setting C C').Func) × (F.Dg → F.Rounds)
def fill (c : Cells F) (u : Left F C C') : Early F C C' := ((u.1, refill (hidOf c u.2.2 u.2.1.hid) (knownOf c u.2.2) u.2.1), roundsOf c u.2.2)
def early (x : Move' F C C') (s : Early F C C') : O F C C' (x.Reply ℕ (Adv.Ans _) × Early F C C') :=
  (fun r => (r.1, r.2, s.2)) <$> left N X key s.2 x s.1
structure Inv (u : Left F C C') : Prop where
  records : ∀ rid, (u.2.1.records rid).isSome → (u.2.2 rid).isSome
  fixed : u.1.fixed ↔ u.2.1.known.isSome
  touched : ∀ rid, (u.2.2 rid).isSome → u.1.fixed
theorem off {u : Left F C C'} (h : Inv u) (c : Cells F) :
    Off (fun rid => (u.2.2 rid).isSome) (hidOf c u.2.2 u.2.1.hid) (knownOf c u.2.2) u.2.1 :=
  ⟨fun rid B e => h.records rid (by rw [e]; rfl), fun rid e P => by
    simp only [Func.streams, refill]
    cases u.2.1.known <;> simp only [Option.map, Option.getD, hidOf, knownOf, if_pos e]⟩
theorem fill_born {u : Left F C C'} {rid} (no : ¬ (u.2.2 rid).isSome) (c : Cells F) (b) :
    fill c (born u rid b.2 b.1) = fill (update c rid b) u := by
  refine Prod.ext (Prod.ext rfl ?_) (funext fun r => ?_)
  · simp only [fill, born, refill, Option.map_map]
    congr 1
    · funext r
      by_cases e : r = rid
      · subst e; simp [hidOf, no]
      · simp [hidOf, update_of_ne e]
    · congr 1; funext n P r
      by_cases e : r = rid
      · subst e; simp [knownOf, no]
      · simp [knownOf, update_of_ne e]
  · by_cases e : r = rid
    · subst e; simp [fill, born, roundsOf, Option.not_isSome_iff_eq_none.1 no]
    · simp [fill, born, roundsOf, update_of_ne e]
theorem born_inv {u : Left F C C'} {rid} (a : ∀ r, (u.2.1.records r).isSome → (u.2.2 r).isSome ∨ r = rid) (b : u.1.fixed ↔ u.2.1.known.isSome)
    (c : u.1.fixed) (h υ) : Inv (born u rid h υ) :=
  ⟨fun r e => by
    by_cases d : r = rid
    · simp [born, d]
    · simpa [born, update_of_ne d] using (a r e).resolve_right d, by simpa [born] using b, fun _ _ => c⟩
theorem touch_inv {u : Left F C C'} {rid} (a : ∀ r, (u.2.1.records r).isSome → (u.2.2 r).isSome ∨ r = rid) (b : u.1.fixed ↔ u.2.1.known.isSome)
    (c : u.1.fixed) : Leaves (fun v => Inv v ∧ (v.2.2 rid).isSome) (touchP u rid) := by
  unfold touchP; split_ifs with e
  · exact ⟨⟨fun r d => (a r d).elim id (· ▸ e), b, fun _ _ => c⟩, e⟩
  · exact leaves_map (leaves_all _ fun _ => ⟨born_inv a b c _ _, by simp [born]⟩)
/-- A uniform table of cells, read after the first appearance of a name. -/
theorem touch_same (u : Left F C C') (rid) (k : Early F C C' → α) :
    (sample (unif (Cells F)) >>= fun c => (pure (k (fill c u)) : O F C C' α)).Same
      (touchP u rid >>= fun v => sample (unif (Cells F)) >>= fun c => pure (k (fill c v))) := by
  unfold touchP; split_ifs with e
  · exact .refl _
  · rw [bind_map_left]
    simp only [fill_born e]
    exact same_update rid _
theorem keeps (x : Move' F C C') (u : Left F C C') (h : Inv u) : Leaves (fun r => Inv r.2) (lateBy N X touchP key x u) := by
  by_cases hx : Shared x
  · rw [by_shared N X key _ x hx, left_shared N X key _ _ _ x hx]
    refine leaves_map (leaves_map (leaves_mono (leaves_and (serve_quiet X _ (turn_quiet N key 0 u.1 x hx) u.2.1).1
      (leaves_serve (turn_fixed N key 0 u.1 x hx) _ _)) fun r e => ?_))
    exact ⟨fun rid d => h.records rid (e.1.2.2 rid d), by rw [e.2, e.1.2.1]; exact h.fixed, fun rid d => e.2 ▸ h.touched rid d⟩
  cases x <;> try exact (hx trivial).elim
  case fix k => exact ⟨h.records, iff_of_true trivial rfl, fun _ _ => trivial⟩
  case read rid =>
    simp only [lateBy]; split_ifs with c
    · exact leaves_map (leaves_mono (touch_inv (fun r e => .inl (h.records r e)) h.fixed c.1) fun _ e => e.1)
    · exact h
  case start j x =>
    simp only [lateBy, left_start]; split_ifs with c
    · rw [bind_map_left]
      refine leaves_bind (leaves_via (start_kept X u.2.1 j x) _) ?_
      rintro ⟨_ | b, f⟩ ⟨-, e, d⟩
      · exact ⟨fun r a => h.records r ((d r a).resolve_right (by simp)), by rw [e]; exact h.fixed, h.touched⟩
      · refine leaves_map (leaves_mono (touch_inv (fun r a => (d r a).imp (h.records r) ?_) ?_ ?_) fun _ e => e.1)
        · rintro ⟨_, ⟨⟩, rfl⟩; rfl
        · rw [started_fixed, e]; exact h.fixed
        · rw [started_fixed]; exact c.1
    · exact h
theorem step (x : Move' F C C') (u : Left F C C') (h : Inv u) : (sample (unif (Cells F)) >>= fun c => early N X key x (fill c u)).Same
    (lateBy N X touchP key x u >>= fun r => sample (unif (Cells F)) >>= fun c => pure (r.1, fill c r.2)) := by
  by_cases hx : Shared x
  · obtain ⟨a, -, b⟩ := serve_quiet X _ (turn_quiet N key 0 u.1 x hx) u.2.1
    rw [by_shared N X key _ x hx, left_shared N X key _ _ _ x hx, Functor.map_map, bind_map_left]
    refine .trans (Prog.Same.right _ fun c => ?_) ((Prog.Same.sample_comm _ _ fun c r => pure (r.1.1, fill c (r.1.2, { r.2 with hid := u.2.1.hid }, u.2.2))).trans
      (same_right a fun r e => .of_eq (by rw [← e.1])))
    rw [early, fill, left_shared N X key _ _ _ x hx, Functor.map_map]
    refine ((b _ _ _ (off h c)).map _).trans (.of_eq ?_)
    rw [Functor.map_map, map_eq_pure_bind]; rfl
  cases x <;> try exact (hx trivial).elim
  case fix k =>
    refine .of_eq (congrArg _ (funext fun c => ?_))
    obtain ⟨s, f, ρ⟩ := u
    simp only [early, fill, left_fix, map_pure]
    refine congrArg pure (Prod.ext rfl (Prod.ext ?_ rfl))
    split_ifs with e
    · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (h.fixed.1 e)
      refine Prod.ext ?_ ?_
      · cases s; simp only [Home.mk.injEq, true_and, and_true]; exact eq_true e
      · cases f; cases hn; rfl
    · have no : ρ = fun _ => none := funext fun rid => Option.not_isSome_iff_eq_none.1 fun d => e (h.touched rid d)
      have hn : f.known = none := Option.not_isSome_iff_eq_none.1 fun d => e (h.fixed.2 d)
      subst no
      cases f; cases hn; rfl
  case read rid =>
    have e (c : Cells F) : early N X key (.read rid) (fill c u) =
        pure (if u.1.fixed ∧ u.1.desk.book.key ≠ none then some ((fill c u).2 rid) else none, fill c u) := rfl
    simp only [lateBy, e]
    split_ifs with c
    · rw [bind_map_left]
      refine (touch_same u rid fun v => (some (v.2 rid), v)).trans (same_right (touch_inv (fun r e => .inl (h.records r e)) h.fixed c.1) fun v e => .of_eq ?_)
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 e.2
      simp only [fill, roundsOf, hw, Option.getD_some]
    · exact .refl _
  case start j x =>
    simp only [lateBy, early, left_start, fill]
    split_ifs with c
    · simp only [user_refill X (.start j x ()) (fun _ _ _ e => by cases e), port, via_map, Functor.map_map, bind_map_left, bind_assoc]
      refine .trans (.of_eq (congrArg _ (funext fun c => map_eq_pure_bind ..))) ((Prog.Same.sample_comm _ _ _).trans
        (same_right (leaves_via (start_kept X u.2.1 j x) _) ?_))
      rintro ⟨_ | b, f⟩ ⟨e, -⟩
      · exact .of_eq (by simp only [← e]; rfl)
      · simp only [Option.elim, bind_map_left, ← e]
        exact touch_same (started u.1 j x (some b), f, u.2.2) b.1 (some b, ·)
    · exact .refl _

def gameP (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); Over.whole (P w) key (lateBy N X touchP key) (·.1.desk.book) firstLeft
theorem serve_early (D : F.RunPlayer C C' α) (υ) (s : F.Home × (F.setting C C').Func) :
    D.serve (Over.host (early N X key)) (s, υ) = (fun r => (r.1, r.2, υ)) <$> D.serve (Over.host (left N X key υ)) s := by
  induction D generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x k ih =>
    show (Over.host (early N X key) x (s, υ) >>= fun r => (k r.1).serve _ r.2) = _ <$> (Over.host (left N X key υ) x s >>= fun r => (k r.1).serve _ r.2)
    have : Over.host (early N X key) x (s, υ) = (fun r => (r.1, r.2, υ)) <$> Over.host (left N X key υ) x s := by
      cases x
      · simp only [Over.host, Functor.map_map]
      · rfl
    rw [this, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem early_same (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : (gameL N X P).Same (gameP N X P) := by
  refine Prog.Same.right _ fun key => Prog.Same.right _ fun w => ?_
  generalize P w = P
  have a := serve_fill (k := Over.host (early N X key)) (k' := Over.host (lateBy N X touchP key)) (unif (Cells F)) fill Inv
    (by rintro (z | x) u h
        exacts [leaves_map (leaves_all _ fun _ => h), keeps N X key x u h])
    (by rintro (z | x) u h
        · simp only [Over.host, map_eq_pure_bind, bind_assoc, pure_bind]; exact Prog.Same.sample_comm _ _ _
        · exact step N X key x u h) P firstLeft ⟨by simp [firstLeft, first], by simp [firstLeft, first], by simp [firstLeft]⟩
  have b := a.left fun r => Over.last (F := F) (C := C) (C' := C') key r.1 r.2.1.1.desk.book
  simp only [bind_assoc, pure_bind] at b
  refine .trans ?_ (b.trans (.trans (Prog.Same.right _ fun r => Prog.Same.sample_const _ (Over.last key r.1 r.2.1.desk.book)) (.of_eq (whole_eq P key _ (fun u : Left F C C' => u.1.desk.book) _).symm)))
  refine (Prog.Same.sample_pair _ _ _).trans ?_
  rw [← unif_prod]
  refine (Prog.Same.sample_unif_equiv (Equiv.arrowProdEquivProdArrow ..) _).symm.trans (.of_eq (congrArg _ (funext fun c => ?_)))
  rw [whole_eq, show fill c firstLeft = (({}, first fun r => (c r).2), fun r => (c r).1) from rfl, serve_early, bind_map_left]
  rfl

/-! ## Keys from the tables -/
/-- The values of the tables that a stream gives. -/
def back (C' : Sets p.Party p.f) (k : F.Streams) (ck : F.Index → CoinKeys F.R) (kk : F.Index → KitKeys F.R) (h : F.Sources × F.Values) :
    (F.Index → CoinKeys F.R) × (F.Index → KitKeys F.R) :=
  let own {β : Type} [AddCommGroup β] (l : p.Party) (v : β) (g : F.Sources → β) : β :=
    if l ∈ C'.1 then v else g h.1 + ∑ U with U ≠ C' ∧ l ∉ U.1, g (k U).1
  let all {β : Type} [AddCommGroup β] (g : F.Sources → β) : β := g h.1 + ∑ U with U ≠ C', g (k U).1
  (fun a l => (own l (ck a l).1 (·.toss a (.inr (l, 0))), all (·.toss a (.inr (l, 1))), all (·.toss a (.inr (l, 2)))),
    fun a l => ((own l (kk a l).1.1 (·.seed a l false), own l (kk a l).1.2 (·.seed a l true)), own l (kk a l).2.1 (·.guard a l false),
      all (·.guard a l true)))
theorem keyed_unif (k : F.Streams) (φ : F.Sources × F.Values → ENNReal) :
    (mean (unif (F.Index → CoinKeys F.R)) fun ck => mean (unif (F.Index → KitKeys F.R)) fun kk =>
      mean (unif (F.Sources × F.Values)) fun h => φ (keyed C' k ck kk h)) = mean (unif (F.Sources × F.Values)) φ := by
  let f (x : ((F.Index → CoinKeys F.R) × (F.Index → KitKeys F.R)) × F.Sources × F.Values) := (back C' k x.1.1 x.1.2 x.2, keyed C' k x.1.1 x.1.2 x.2)
  have inv : Involutive f := by
    rintro ⟨⟨ck, kk⟩, h, m⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ rfl)
    · funext a l; by_cases c : l ∈ C'.1 <;> simp [f, back, keyed, c]
    · funext a l; by_cases c : l ∈ C'.1 <;> simp [f, back, keyed, c]
    · cases h
      simp only [f, back, keyed, Sources.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_⟩
      · funext a l b; by_cases c : l ∈ C'.1 <;> cases b <;> simp [c]
      · funext a l b; by_cases c : l ∈ C'.1 <;> cases b <;> simp [c]
      · funext a x
        rcases x with b | ⟨l, i⟩
        · rfl
        · by_cases c : l ∈ C'.1 <;> fin_cases i <;> simp [c]
  have := mean_unif_equiv inv.toPerm fun x => φ x.2
  rw [mean_unif_prod, mean_unif_prod, mean_unif_prod] at this
  simpa only [mean_const, Involutive.coe_toPerm, f] using this
theorem name_inj {r r' : F.Dg} {a a' : F.Index} (e : F.name r a = F.name r' a') : r = r' ∧ a = a' := by
  have m := congrArg (· % F.most) e
  simp only [Frame.name, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2] at m
  simp only [Frame.name, m, Nat.add_right_cancel_iff] at e
  exact ⟨(Fintype.equivFin _).injective (Fin.ext (Nat.eq_of_mul_eq_mul_right a.pos e)), Fin.ext m⟩
/-- The tables agree off the cells of keys, and the second has no such cell under a name that has not appeared. -/
def Tabs (ρ : F.Dg → Option F.Rounds) (T T' : Tab (ZV F C C')) : Prop := (∀ z, keyCell z = false → T z = T' z) ∧
  ∀ rid a, ¬ (ρ rid).isSome → T' (.inr (.coinKeys (F.name rid a))) = none ∧ T' (.inr (.kitKeys (F.name rid a))) = none
theorem quiet_tabs {x : O F C C' α} (h : x.Calls keyCell 0) {ρ T T'} (t : Tabs ρ T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs ρ r.2 r'.2) 1 0 (lawWith (ro ν) x T) (lawWith (ro ν) x T') :=
  (apart ν keyCell x h t.1).mono (fun _ _ e => ⟨e.1, e.2.1, fun rid a n =>
    ⟨(e.2.2 _ rfl).trans (t.2 rid a n).1, (e.2.2 _ rfl).trans (t.2 rid a n).2⟩⟩) le_rfl le_rfl
theorem touch_tabs (u : Left F C C') (rid) {T T'} (t : Tabs u.2.2 T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs r.1.2.2 r.2 r'.2) 1 0 (lawWith (ro ν) (touchP u rid) T) (lawWith (ro ν) (touchL u rid) T') := by
  unfold touchP touchL; split_ifs with e
  · exact Coupled.pure ⟨rfl, t⟩
  have e₁ : lawWith (ro ν) ((fun b => born u rid b.2 b.1) <$> sample (unif (F.Rounds × (F.Sources × F.Values))) : O F C C' _) T =
      (each F.most fun _ => unif (CoinKeys F.R)).bind fun ck => (each F.most fun _ => unif (KitKeys F.R)).bind fun kk =>
        (unif (F.Sources × F.Values)).bind fun h => (unif F.Rounds).map fun υ => (born u rid (keyed C' (Frame.under u.2.1 rid) ck kk h) υ, T) := by
    refine ext_mean fun φ => ?_
    rw [mean_lawWith_map, mean_lawWith_sample, mean_unif_prod, mean_comm]
    simp only [mean_bind, mean_map, HintMlwe.each_unif]
    exact (keyed_unif _ fun h => mean (unif F.Rounds) fun υ => φ (born u rid h υ, T)).symm
  rw [e₁, lawWith_seq]
  refine coupled_seq (fresh ν _ (fun a => .inr (.coinKeys (F.name rid a))) _ (fun a a' d => (name_inj (by simpa using d)).2)
    (fun a T h => fresh_one ν _ T h) T' fun a => (t.2 rid a e).1) ?_
  rintro ck ⟨_, T₁⟩ ⟨rfl, o₁⟩
  rw [lawWith_seq]
  refine coupled_seq (fresh ν _ (fun a => .inr (.kitKeys (F.name rid a))) _ (fun a a' d => (name_inj (by simpa using d)).2)
    (fun a T h => fresh_one ν _ T h) T₁ fun a => (o₁ _ fun _ => by simp).trans (t.2 rid a e).2) ?_
  rintro kk ⟨_, T₂⟩ ⟨rfl, o₂⟩
  rw [lawWith_sample_seq]
  refine coupled_binds _ fun h _ => ?_
  rw [lawWith_sample_seq]
  refine coupled_binds _ fun υ _ => Coupled.pure ⟨rfl, fun z hz => ?_, fun r a n => ?_⟩
  · exact (t.1 z hz).trans ((o₂ z fun i d => by subst d; cases hz).trans (o₁ z fun i d => by subst d; cases hz)).symm
  · have d : r ≠ rid := fun d => n (by simp [born, d])
    have n' : ¬ (u.2.2 r).isSome := by simpa [born, update_of_ne d] using n
    have ne (i : F.Index) : F.name r a ≠ F.name rid i := fun c => d (name_inj c).1
    exact ⟨((o₂ _ fun i => by simp).trans (o₁ _ fun i => by simpa using ne i)).trans (t.2 r a n').1,
      ((o₂ _ fun i => by simpa using ne i).trans (o₁ _ fun i => by simp)).trans (t.2 r a n').2⟩
theorem move_tabs (x : Move' F C C') (u : Left F C C') {T T'} (t : Tabs u.2.2 T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs r.1.2.2.2 r.2 r'.2) 1 0
      (lawWith (ro ν) (lateBy N X touchP key x u) T) (lawWith (ro ν) (lateBy N X touchL key x u) T') := by
  by_cases hx : Shared x
  · rw [by_shared N X key _ x hx, by_shared N X key _ x hx, left_shared N X key _ _ _ x hx, Functor.map_map, lawWith_map, lawWith_map]
    exact Coupled.map ((quiet_tabs (serve_quiet X _ (turn_quiet N key 0 u.1 x hx) u.2.1).2.1 t).mono
      (fun _ _ e => ⟨by rw [e.1], e.2⟩) le_rfl le_rfl)
  cases x <;> try exact (hx trivial).elim
  case fix k => exact Coupled.pure ⟨rfl, t⟩
  case read rid =>
    simp only [lateBy]; split_ifs
    · rw [lawWith_map, lawWith_map]
      exact Coupled.map ((touch_tabs u rid t).mono (fun _ _ e => ⟨by rw [e.1], e.2⟩) le_rfl le_rfl)
    · exact Coupled.pure ⟨rfl, t⟩
  case start j x =>
    simp only [lateBy, left_start]; split_ifs
    · rw [bind_map_left, bind_map_left, lawWith_seq, lawWith_seq]
      refine coupled_seq (quiet_tabs (port_quiet _) t) ?_
      rintro ⟨⟨_ | b, f⟩, U⟩ ⟨_, U'⟩ ⟨rfl, e⟩
      · exact Coupled.pure ⟨rfl, e⟩
      · simp only [Option.elim, lawWith_map]
        exact Coupled.map ((touch_tabs (_, f, u.2.2) b.1 e).mono (fun _ _ e => ⟨by rw [e.1], e.2⟩) le_rfl le_rfl)
    · exact Coupled.pure ⟨rfl, t⟩
theorem tables_le (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) :
    lazy ν (gameP N X P) (fun _ => none) True ≤ lazy ν (gameLL N X P) (fun _ => none) True := by
  rw [gameP, gameLL]
  simp only [late_eq]
  rw [← mean_ind_true, ← mean_ind_true, MoulinCores.Blur.lazy_ro, MoulinCores.Blur.lazy_ro, mean_map, mean_map,
    mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine mean_mono _ fun key _ => ?_
  rw [mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine mean_mono _ fun w _ => ?_
  generalize P w = P
  have S : MoulinCores.Sim (fun a b : Left F C C' × Tab (ZV F C C') => a.1 = b.1 ∧ Tabs a.1.2.2 a.2 b.2)
      (Common.under (ro ν) (Over.host (lateBy N X touchP key))) (Common.under (ro ν) (Over.host (lateBy N X touchL key))) := by
    rintro (z | x) ⟨u, T⟩ ⟨_, T'⟩ ⟨rfl, t⟩
    · simp only [Common.under, Over.host, lawWith_map, PMF.map_comp]
      exact Coupled.map ((quiet_tabs (x := hashed z) (Prog.Calls.call_zero rfl 0) t).mono (fun _ _ e => ⟨e.1, rfl, e.2⟩) le_rfl le_rfl)
    · exact Coupled.map ((move_tabs N X key x u t).mono (fun _ _ e => ⟨by rw [e.1], by rw [e.1], e.2⟩) le_rfl le_rfl)
  let φ (r : (Bytes × Sig) × Left F C C' × Tab (ZV F C C')) :=
    mean (lawWith (ro ν) (Over.last (F := F) (C := C) (C' := C') key r.1 r.2.1.1.desk.book) r.2.2) fun y => ind y.1
  have := S.run P (s := (firstLeft, fun _ => none)) (t := (firstLeft, fun _ => none)) ⟨rfl, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩ φ φ
    (fun _ => mean_le_one _ fun _ => ind_le_one _) fun a b e => by
      have q : (Over.last (F := F) (C := C) (C' := C') key b.1 b.2.1.1.desk.book).Calls keyCell 0 :=
        zero_bind (by simpa using Prog.Calls.accepts (k := 0) (fun z => Prog.Calls.call_zero rfl 0) ..) fun _ => trivial
      simpa [φ, e.1, e.2.1] using (quiet_tabs q e.2.2).mean_fst_le (fun _ _ d => d.1) ind_le_one
  rw [one_mul, add_zero] at this
  simp only [whole_eq, mean_lawWith_seq]
  exact (mean_lawWith_serve _ _ _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).trans_le
    (this.trans_eq (mean_lawWith_serve _ _ _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm)
end Late

theorem stepLate [Draws] : StepLate := fun _ _ _ _ X N P => ((Late.early_same N X P).lazy_eq Over.ν _ ▸ Late.tables_le N X P :)

end MoulinTables.Run
