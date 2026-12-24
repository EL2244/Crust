import MoulinTables.Witness.Two.Engine.Honest.MirrorSend
import MoulinTables.Witness.Two.Wire.Rows
import MoulinTables.Proof.Two.Honest.Reach

/-! # After the batch the moves around the engine are those of `Two/Wire/Game` -/
noncomputable section
namespace MoulinTables.Two.Run.Honest.Mirror
open Common Common.KeyOnly Finset Function Classical SeedEngine
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Wire.Witness _root_.MoulinTables.Two.Wire.Clerk
open _root_.MoulinTables.Two.Run.Frame
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {N : ℕ} {ε : ℝ} {H : Bytes → Out} {g g₀ : (z : Wire.Table F.R) → z.Val}
  {Q Z β τ α : Type} {A : Q → Type} {B : Z → Type} {E : Ports F ∅ C' Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)} {key : Key} {υ : F.Dg → F.Rounds}
  {V : Vault p} {u : τ} {nm : Name} {Y : Cell p → p.Party → F.R.K} {ex : Prop}

theorem noise_full {R : Rings p} (ok : p.Ok) (m : Mine R) (j a y) : y ∈ (m.noise j a).support :=
  MoulinTables.Honest.mem_indep (fun _ => Gauss.mem_support_gauss (Two.Honest.dev_ne ok).1 _ _) fun _ => Gauss.mem_support_gauss (Two.Honest.dev_ne ok).2 _ _
variable (ex nm C' key V g Y) in
/-- What the moves keep. The points of the nonce are the true ones if `ex` holds. -/
structure Level (s : F.Home) : Prop where
  book : Narrowed nm s.desk.committed key.pub s.desk.book
  named : ∀ y, s.desk.at' y = {}
  holds : ∀ j ∈ p.preparers, Holds C'.1 key V g j (s.mine j) nm Y ∧ (ex → Exact C'.1 V j (s.mine j) nm)
  keys : ∀ j, (j, nm) ∈ s.desk.committed → ∀ b, (s.mine j).keys nm b = Named.bunch ∅ C'.1 {} (Clerk.hiddenAt g nm) nm j b
theorem Level.setting {s : F.Home} (i : Level C' g key V nm Y ex s) (chals) : s.desk.setting chals = bare key.1.2 chals := by
  simp only [Desk.setting, i.named, i.book.key, bare]; rfl
theorem step_turn (x s u) : stepOn N H g₀ E h key υ (.inr x) (s, u) =
    (lawWith h (plainOn H g₀ (turn N E key υ x s)) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
/-- A step of the book around the engine. -/
theorem law_beside (c : Two.Code p α) (W : Vault p) :
    lawWith h (plainOn (F := F) H g₀ (Frame.beside key c W)) u = (lawWith (faint H key) c W).map (·, u) := by
  rw [Frame.beside]
  induction c generalizing W with
  | ret a => exact (PMF.pure_map (fun r : α × Vault p => (r, u)) (a, W)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b W)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    erw [plainOn, via_bind, lawWith_seq]
    show _ = ((faint H key y W).bind _).map _
    rw [PMF.map_bind]
    rcases y with y | y
    · exact (PMF.pure_bind _ _).trans ((ih _ _).trans (PMF.pure_bind (H y, W) fun r => (lawWith (faint H key) (k r.1) r.2).map (·, u)).symm)
    · simp only [faint]
      split_ifs
      · rw [via_sample, lawWith_sample, PMF.bind_map]; exact congrArg _ (funext fun r => ih _ _)
      · rw [PMF.pure_bind]; exact (PMF.pure_bind _ _).trans (ih _ _)
variable (ex nm C' key V g Y u) in
/-- The two sides of a move draw noise from `ν` and `ν'`, and go on alike. -/
def Twins {ρ : Type} (l : PMF (ρ × F.Home × τ)) (l' : PMF (ρ × Desk F.R × Vault p)) : Prop :=
  ∃ (ν ν' : PMF Pair) (k : Pair → PMF (ρ × F.Home)), l = ν.bind (fun y => (k y).map fun r => (r.1, r.2, u)) ∧
    l' = ν'.bind (fun y => (k y).map fun r => (r.1, r.2.desk, { V with shifts := r.2.shifts })) ∧
    (∀ y, ∀ r ∈ (k y).support, Level C' g key V nm Y ex r.2) ∧ (ex → ν = ν') ∧ ν'.support ⊆ ν.support
theorem Twins.of {ρ : Type} {l l'} (k : PMF (ρ × F.Home)) (i : ∀ r ∈ k.support, Level C' g key V nm Y ex r.2) (e : l = k.map fun r => (r.1, r.2, u))
    (e' : l' = k.map fun r => (r.1, r.2.desk, { V with shifts := r.2.shifts })) : Twins C' g key V u nm Y ex l l' :=
  ⟨.pure 0, .pure 0, fun _ => k, by rw [PMF.pure_bind, e], by rw [PMF.pure_bind, e'], fun _ => i, fun _ => rfl, subset_rfl⟩
theorem Twins.pure {ρ : Type} {r : ρ} {f : F.Home} {l l'} (i : Level C' g key V nm Y ex f) (e : l = .pure (r, f, u))
    (e' : l' = .pure (r, f.desk, { V with shifts := f.shifts })) : Twins C' g key V u nm Y ex l l' :=
  .of (.pure (r, f)) (fun _ hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact i) (by rw [e, PMF.pure_map]) (by rw [e', PMF.pure_map])
theorem law_turn {x s r} {f : F.Home} (e : turn N E key υ x s = pure (r, f)) :
    lawWith (stepOn N H g₀ E h key υ) (askOn β B (.inr x)) (s, u) = .pure (r, f, u) := by
  rw [askOn, lawWith_call, step_turn, e]; exact PMF.pure_map ..
theorem step_eq {D : Book p} {k : Public} {G : Finset p.Party} (e : D.key = some k) (x : Call p) : Book.step ∅ G N x D = D.act ∅ G N k x := by
  simp only [Book.step, e]
theorem at_list {cm j} {o : Open p} (z : Fits nm cm j o) {i : ℕ} (hi : i < o.sent) : attemptAt o.view i = nm := by
  have lt := hi.trans_le z.2.2.2.2.2.1
  rw [attemptAt, List.getD_eq_getElem _ _ lt]
  exact z.2.2.2.1 _ (List.getElem_mem lt)

variable (hp : p.Ok) (hR : F.R.Ok ε) (near : Near C'.1 g₀ g Y nm) {s : F.Home} (i : Level C' g key V nm Y ex s)
include hp hR near i
theorem commit_move (j a) : Twins C' g key V u nm Y ex (lawWith (stepOn N H g₀ E h key υ) (askOn β B (.inr (.commit j a))) (s, u))
    (wire H g key ∅ C'.1 N (.inr (.commit j a)) (s.desk, { V with shifts := s.shifts })) := by
  rw [wire, move]
  by_cases w : s.desk.Waits j a
  swap
  · rw [if_neg w]
    exact .pure i (law_turn (by rw [turn, if_neg fun c => w c.1])) rfl
  obtain ⟨hj, rfl, -⟩ := (i.book.at' w.1).attempt
  have sums := split_sums hp hR (empty_subset C'.1) C'.2 ({} : Named F.R) a
  let D := s.desk.book
  let D' : Book p := if a ∈ D.committed then D else { D with committed := insert a D.committed, tries := D.tries + 1 }
  have b : ∃ y, lawWith (faint H key) (Book.step ∅ C'.1 N (.commit a (Named.split (R := F.R) C'.1 {} a)) D) { V with shifts := s.shifts } =
      .pure ((y, if a ∈ D.committed ∨ D.tries < N then D' else D), { V with shifts := s.shifts }) := by
    simp only [Book.step, show D.key = _ from i.book.key, Book.act, show D.made = _ from i.book.made, Set.mem_univ, sums, true_and, and_true, D']
    by_cases c : a ∈ D.committed
    · exact ⟨none, by simp only [c, not_true, false_and, if_false, true_or, if_true, lawWith_pure]⟩
    · by_cases c' : D.tries < N
      · exact ⟨_, by simp only [c, c', not_false_eq_true, and_self, if_true, or_true, if_false, lawWith_map, vault, lawWith_call, faint, Stays,
          Bool.false_eq_true, PMF.pure_map]; rfl⟩
      · exact ⟨none, by simp only [c, c', and_false, if_false, or_self, lawWith_pure]⟩
  obtain ⟨y₀, b⟩ := b
  simp only [w, if_true, i.named]
  rw [fixed_bind, fixed_beside, i.named, b, PMF.pure_bind]
  dsimp only
  by_cases c : a ∈ D.committed ∨ D.tries < N
  swap
  · rw [if_neg c, if_neg fun e => c (.inl e)]
    exact .pure i (law_turn (by rw [turn, if_neg fun e => c e.2])) rfl
  have in' : a ∈ D'.committed := by simp only [D']; split_ifs with e; exacts [e, Set.mem_insert ..]
  obtain ⟨hm, he⟩ := i.holds j hj
  let m := s.mine j
  let f : F.Home := { s with
    desk := { s.desk with book := D', committed := insert (j, a) s.desk.committed }
    mine := update s.mine j { m with keys := update m.keys a (m.bunch ∅ j (asideAt g a) a) } }
  let out (y : Pair) : Option (Message F.R) := some ⟨.commit a, sentAt g ∅ C'.1 ⟨bare key.1.2 [], values key V, 0, fun _ => y⟩ j (.commit a)⟩
  have lv : Level C' g key V a Y ex f := by
    have nb := i.book.grow (Set.subset_insert (j, a) _)
    refine ⟨by simp only [f, D']; split_ifs; exacts [nb, ⟨nb.key, nb.made, nb.marks, nb.lists⟩], i.named, fun l hl => ?_, fun l hl b => ?_⟩ <;>
      by_cases e : l = j <;> simp only [f]
    · subst e; rw [update_self]; exact ⟨⟨hm.slot, hm.key', hm.mask, hm.test, hm.bit, hm.seeds, hm.coin⟩, he⟩
    · rw [update_of_ne e]; exact i.holds l hl
    · subst e; rw [update_self]; dsimp only; rw [update_self]; exact bunch_eq hm b
    · rw [update_of_ne e]; exact i.keys l (hl.resolve_left fun x => e (congrArg Prod.fst x)) b
  rw [if_pos c, if_pos in', fixed_bind, fixed_sample]
  refine ⟨m.noise j a, _, fun y => .pure (out y, f), ?_, congrArg _ (funext fun y => ?_), fun y r hr => ?_, fun x => noise_eq hm.slot (he x),
    fun y _ => noise_full hp _ _ _ _⟩
  · rw [askOn, lawWith_call, step_turn, turn, if_pos ⟨w, c⟩, plainOn, via_bind, via_sample, lawWith_sample_seq, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    have e {f : (x : (Q ⊕ Bytes) ⊕ Wire.Table F.R) → Prog Q A (Two (Two A fun _ => Out) Table.Val x)} (hf : ∀ z, f (.inr z) = pure (g₀ z)) :
        (aside' a : F.Code Q A _).via f = pure (asideAt g a) := by
      rw [aside', via_map, Wire.look, via_call, hf, ← near.side]; rfl
    rw [via_bind, e fun _ => rfl, pure_bind, via_bind, via_send hm key.1.2 [] near (fun _ => rfl) y (l := .commit a) ⟨rfl, rfl⟩ 0, pure_bind]
    exact (PMF.pure_map ..).trans (PMF.pure_map (fun r : Option (Message F.R) × F.Home => (r.1, r.2, u)) (out y, f)).symm
  · rw [fixed_bind, i.setting]
    erw [fixed_send g ∅ C'.1 ⟨bare key.1.2 [], values key V, 0, fun _ => y⟩ H j (.commit a)]
    rw [PMF.pure_bind, PMF.pure_map]; rfl
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact lv
omit hp hR near in
theorem show_move (j n l k) : Twins C' g key V u nm Y ex (lawWith (stepOn N H g₀ E h key υ) (askOn β B (.inr (.show j n l k))) (s, u))
    (wire H g key ∅ C'.1 N (.inr (.show j n l k)) (s.desk, { V with shifts := s.shifts })) := by
  have e := wire_show H g key ∅ C'.1 N j n l k s.desk { V with shifts := s.shifts }
  rw [Clerk.play, lawWith_call] at e
  rw [e]
  cases a : s.desk.sentAt j n l with
  | none => exact .pure i (law_turn (by rw [turn, if_neg (by simp [a])])) rfl
  | some κ =>
    obtain ⟨o, ho, ek⟩ := Option.bind_eq_some_iff.1 a
    have z := i.book.lists j n o ho
    obtain rfl : κ = nm := by split_ifs at ek with c; exact (Option.some.inj ek).symm.trans (at_list z c)
    rw [Option.elim_some, i.named, ← i.keys j z.2.1]
    split_ifs with c
    · have st : Book.step ∅ univ N (.reclaim j n l) s.desk.book = pure ((), still ∅ univ N s.desk.book (.reclaim j n l)) := by
        simp only [still, Book.step, i.book.key, Book.act]; rfl
      have ok := (act_keeps i.book ∅ univ N (x := .reclaim j n l) trivial).2
      rw [← step_eq i.book.key, st] at ok
      rw [st, lawWith_pure, PMF.pure_map]
      exact .pure (f := { s with desk := { s.desk with book := still ∅ univ N s.desk.book (.reclaim j n l) } }) ⟨ok.1, i.named, i.holds, i.keys⟩
        (law_turn (by rw [turn, if_pos ⟨κ, a, c⟩])) rfl
    · exact .pure i (law_turn (by rw [turn, if_neg (by simpa [a] using c)])) rfl
omit hp hR in
theorem late_move {x : Call p} (late : Frame.Late x) (named) : Twins C' g key V u nm Y ex (lawWith (stepOn N H g₀ E h key υ) (askOn β B (.inr (.late x))) (s, u))
    (wire H g key ∅ C'.1 N (.inr (.call x named)) (s.desk, { V with shifts := s.shifts })) := by
  have plain (z) : (fun | .inl (.inl z) => call z | .inl (.inr z) => pure (H z) | .inr z => pure (g₀ z) :
      (x : (Q ⊕ Bytes) ⊕ Wire.Table F.R) → Prog Q A (Two (Two A fun _ => Out) Table.Val x)) (.inr z) = pure (g₀ z) := rfl
  have same : wire H g key ∅ C'.1 N (.inr (.call x named)) (s.desk, { V with shifts := s.shifts }) =
      lawWith (wire H g key ∅ C'.1 N) (relay' x) (s.desk, { V with shifts := s.shifts }) := by
    have nn (D y) : s.desk.note named D x y = s.desk.note (fun _ => {}) D x y := by
      cases x <;> first | exact late.elim | rfl | cases y <;> rfl
    rw [relay', Clerk.play, lawWith_call, wire, wire, move, move]
    simp only [nn]
  rw [same]
  by_cases ad : s.desk.Admits x
  swap
  · rw [wire_refused _ _ _ _ _ _ _ _ _ ad]
    exact .pure i (law_turn (by rw [turn, if_neg fun c => ad c.2])) rfl
  have kp := act_keeps i.book ∅ C'.1 N (x := x) (by cases x <;> first | exact late.elim | exact ad | trivial)
  rw [← step_eq i.book.key] at kp
  have facts (o) (ho : o ∈ (lawWith (faint H key) (Book.step ∅ C'.1 N x s.desk.book) { shifts := s.shifts }).support) :
      Narrowed nm s.desk.committed key.pub o.1.2 ∧ (s.desk.note (fun _ => {}) o.1.2 x o.1.1).1 = { s.desk with book := o.1.2 } ∧
      ∀ m ∈ (s.desk.note (fun _ => {}) o.1.2 x o.1.1).2, m.1 ∈ p.preparers ∧ Reads C'.1 g nm m.1 (s.mine m.1) 0 m.2 := by
    obtain ⟨nb, tk⟩ := lawWith_leaves kp.2 _ o ho
    obtain ⟨⟨y, D⟩, W⟩ := o
    refine ⟨nb, ?_⟩
    dsimp only at nb tk ⊢
    cases x
    case list => cases y; exacts [⟨rfl, fun _ hm => nomatch hm⟩, ⟨rfl, fun m hm => by cases hm; exact tk⟩]
    case step => cases y; exacts [⟨rfl, fun _ hm => nomatch hm⟩, ⟨rfl, fun m hm => by
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hm
      have z := nb.lists _ _ o ho
      exact ⟨z.1, z.2.2.1, z.2.2.2.2.1 ▸ z.2.2.2.2.2.1.trans z.2.2.2.2.2.2, fun n hn => at_list z (z.2.2.2.2.1 ▸ hn), i.keys _ z.2.1⟩⟩]
    all_goals first | exact late.elim | exact ⟨rfl, fun _ hm => nomatch hm⟩
  let home (D : Book p) (W : Vault p) : F.Home := { s with desk := { s.desk with book := D }, shifts := W.shifts }
  let k : PMF ((x.Reply × Option (Message F.R)) × F.Home) :=
    (lawWith (faint H key) (Book.step ∅ C'.1 N x s.desk.book) { shifts := s.shifts }).bind fun o =>
      (s.desk.note (fun _ => {}) o.1.2 x o.1.1).2.elim (.pure ((o.1.1, none), home o.1.2 o.2)) fun m =>
        (lawWith (faint H key) ((home o.1.2 o.2).desk.picks m.2) o.2).map fun c =>
          ((o.1.1, some ⟨m.2, sentAt g ∅ C'.1 ⟨bare key.1.2 c.1, values key V, 0, fun _ => 0⟩ m.1 m.2⟩), home o.1.2 c.2)
  have soft (o) (ho : o ∈ (lawWith (faint H key) (Book.step ∅ C'.1 N x s.desk.book) { shifts := s.shifts }).support) : o.2 = { shifts := o.2.shifts } := by
    have := faint_law H key kp.1 {} s.shifts
    rw [this] at ho
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    rfl
  refine .of k (fun r hr => ?_) ?_ ?_
  · obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have lv (W) : Level C' g key V nm Y ex (home o.1.2 W) := ⟨(facts o ho).1, i.named, i.holds, i.keys⟩
    cases e : (s.desk.note (fun _ => {}) o.1.2 x o.1.1).2 <;> rw [e] at hr
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact lv _
    · obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact lv _
  · rw [askOn, lawWith_call, step_turn, turn, if_pos ⟨late, ad⟩, plainOn, via_bind, lawWith_seq]
    erw [law_beside]
    rw [PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine bind_congr_support _ fun o ho => ?_
    obtain ⟨-, n₁, nt⟩ := facts o ho
    obtain ⟨⟨y, D⟩, W⟩ := o
    simp only [comp_apply] at n₁ nt ⊢
    rcases e : s.desk.note (fun _ => {}) D x y with ⟨W', _ | ⟨j, l⟩⟩ <;> simp only [e] at n₁ nt ⊢ <;> subst n₁
    · rw [Option.elim_none, PMF.pure_map]; exact PMF.pure_map ..
    · obtain ⟨hj, z⟩ := nt _ rfl
      rw [via_bind, lawWith_seq]
      erw [law_beside]
      rw [PMF.bind_map, PMF.map_bind, Option.elim_some, PMF.map_comp, ← PMF.bind_pure_comp]
      refine congrArg _ (funext fun c => ?_)
      simp only [comp_apply]
      rw [via_map, via_send (i.holds j hj).1 key.1.2 c.1 near plain 0 z 0]
      exact PMF.pure_map ..
  · rw [wire_call _ _ _ _ _ _ _ _ _ ad, faint_law H key kp.1, PMF.bind_map, PMF.map_bind]
    refine bind_congr_support _ fun o ho => ?_
    obtain ⟨nb, n₁, -⟩ := facts o ho
    have sf := soft o ho
    obtain ⟨⟨y, D⟩, W⟩ := o
    simp only [comp_apply] at n₁ nb sf ⊢
    rcases e : s.desk.note (fun _ => {}) D x y with ⟨W', _ | ⟨j, l⟩⟩ <;> simp only [e] at n₁ ⊢ <;> subst n₁
    · rw [Option.elim_none, Option.elim_none, PMF.pure_map]
    · have st (c) : Desk.setting ({ s.desk with book := D } : Desk F.R) c = bare key.1.2 c :=
        Level.setting (s := home D W) (ex := ex) ⟨nb, i.named, i.holds, i.keys⟩ c
      simp only [Option.elim_some]
      rw [faint_law H key (picks_soft _ _), PMF.map_comp, PMF.map_comp, ← sf]
      refine congrArg (PMF.map · _) (funext fun c => ?_)
      simp only [comp_apply, jobAt, st]
      rfl
/-- One move. -/
theorem one_move {x : Bytes ⊕ Move F.R} (hx : After x) : Twins C' g key V u nm Y ex (lawWith (stepOn N H g₀ E h key υ) (lateOn β B x) (s, u))
    (wire H g key ∅ C'.1 N x (s.desk, { V with shifts := s.shifts })) := by
  rcases x with z | z | ⟨j, a⟩ | ⟨j, n, l, k⟩ | ⟨x, named⟩
  · refine .pure (r := H z) i ?_ rfl
    rw [lateOn, askOn, lawWith_call]; exact PMF.pure_map ..
  · refine .pure (r := g (.hash z)) i ?_ rfl
    rw [lateOn, askOn, lawWith_call, step_turn, ← near.hash]; exact PMF.pure_map ..
  · exact commit_move hp hR near i j a
  · exact show_move i j n l k
  · exact late_move near i hx named
end Mirror
open Mirror

theorem sameLaw : SameLaw := by
  intro p F C' N ε H g₀ g Q Z β τ α A B E h key υ s u V n P hp hR a₁ a₂ a₃ hs hV hm hP
  have near : Near C'.1 g₀ g 0 n := near_of a₁ a₂ a₃
  have i : Level C' g key V n 0 True s := ⟨hs ▸ filled_narrowed, fun y => by rw [hs]; rfl, fun j hj => (hm j hj).imp_right fun x _ => x,
    fun j hj => by rw [hs] at hj; exact hj.elim⟩
  have e : V = { V with shifts := s.shifts } := by rw [hV]
  rw [e]
  clear hs hV hm e
  induction P generalizing s with
  | ret a => exact (PMF.pure_map ..).trans (PMF.pure_map (fun r : α × Wire.Desk F.R × Vault p => (r.1, r.2.1, r.2.2.shifts))
      (a, s.desk, { V with shifts := s.shifts })).symm
  | draw l k ih => exact (PMF.map_bind ..).trans ((Common.bind_congr_support l fun b hb => ih b s (hP b hb) i).trans (PMF.map_bind ..).symm)
  | ask x k ih =>
    obtain ⟨ν, ν', c, e, e', lv, same, -⟩ := one_move (N := N) (H := H) (E := E) (h := h) (υ := υ) (u := u) hp hR near i hP.1
    erw [Common.lawWith_seq]
    show _ = ((Wire.Witness.wire H g key ∅ C'.1 N x _).bind _).map _
    rw [e, e', same trivial, PMF.bind_bind, PMF.bind_bind, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    rw [PMF.bind_map, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    exact Common.bind_congr_support _ fun r hr => ih _ r.2 (hP.2 _) (lv y r hr)
theorem reaches : Reaches := by
  intro p F C' N ε H g Q Z β τ α A B E h key υ s u V n P Y hp hR hs hV hm hP
  obtain ⟨g₀, near⟩ := exists_near (C' := C'.1) (g := g) (Y := Y) (nm := n) hR C'.2
  refine ⟨g₀, ?_⟩
  have i : Level C' g key V n Y False s := ⟨hs ▸ filled_narrowed, fun y => by rw [hs]; rfl, fun j hj => ⟨hm j hj, False.elim⟩,
    fun j hj => by rw [hs] at hj; exact hj.elim⟩
  have e : V = { V with shifts := s.shifts } := by rw [hV]
  rw [e]
  clear hs hV hm e
  induction P generalizing s with
  | ret a => intro e he; rw [Common.mem_lawWith_pure.1 he]; exact ⟨_, Common.mem_lawWith_pure.2 rfl, rfl, rfl⟩
  | draw l k ih =>
    intro e he
    obtain ⟨b, hb, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    exact (ih b s (hP b hb) i e he).imp fun _ x => ⟨(PMF.mem_support_bind_iff ..).2 ⟨b, hb, x.1⟩, x.2⟩
  | ask x k ih =>
    intro e he
    obtain ⟨r, hr, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    obtain ⟨ν, ν', c, e₁, e₂, lv, -, sub⟩ := one_move (N := N) (H := H) (E := E) (h := h) (υ := υ) (u := u) hp hR near i hP.1
    rw [e₂] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨f, hf, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (ih _ f.2 (hP.2 _) (lv y f hf) e he).imp fun _ x => ⟨Common.mem_lawWith_seq.2 ⟨(f.1, f.2, u), by
      rw [e₁]; exact (PMF.mem_support_bind_iff ..).2 ⟨y, sub hy, (PMF.mem_support_map_iff ..).2 ⟨f, hf, rfl⟩⟩, x.1⟩, x.2⟩

end MoulinTables.Two.Run.Honest
