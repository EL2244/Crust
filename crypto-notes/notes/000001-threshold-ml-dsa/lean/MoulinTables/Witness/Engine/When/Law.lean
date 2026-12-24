import MoulinTables.Witness.Engine.When.Send
import MoulinTables.Witness.Wire.Signs

/-! # After the batch the moves around the engine have the distribution of those of `Wire/Game` -/
noncomputable section
namespace MoulinTables.Run.When
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire Wire.Witness Wire.Clerk Frame
open Run.Honest (plainOn stepOn askOn lateOn After step_turn)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {N : ℕ} {ε : ℝ} {H : Bytes → Out} {g g₀ : (z : Wire.Table F.R) → z.Val}
  {Q Z β τ α : Type} {A : Q → Type} {B : Z → Type} {E : Ports F ∅ C' Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)} {key : Key} {υ : F.Dg → F.Rounds}
  {V : Vault p} {u : τ} {nm : Name}

/-- What the moves keep. -/
structure Level (nm : Name) (C' : Sets p.Party p.f) (key : Key) (V : Vault p) (g : (z : Wire.Table F.R) → z.Val) (s : F.Home) : Prop where
  book : Narrowed nm key.pub s.desk.book
  named : ∀ y, s.desk.at' y = {}
  holds : ∀ j ∈ p.preparers, HoldsAt C'.1 key V g j (s.mine j) nm
theorem Level.setting {s : F.Home} (i : Level nm C' key V g s) (chals) : s.desk.setting chals = Honest.bare key.1.2 chals := by
  simp only [Desk.setting, i.named, i.book.key, Honest.bare]; rfl
/-- A step of the book around the engine. -/
theorem law_serve (c : MoulinTables.Code p α) (W : Vault p) : lawWith h (plainOn (F := F) H g₀ (c.serve (σ := Vault p) (fun
      | .inl z, V => (·, V) <$> Frame.hashed z
      | .inr z, V => if Stays z then sample (Vault.answer key z V) else pure (blank z, V)) W)) u = (lawWith (faint H key) c W).map (·, u) := by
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
/-- The state after a move. -/
def after (s : F.Home) (t : Desk F.R × Vault p) : F.Home := { s with desk := t.1, shifts := t.2.shifts }
/-- The two sides of a move, from a distribution of replies, desks and tables of shifts. -/
def Twins (s : F.Home) (x : Bytes ⊕ Move F.R) (l : PMF (Two (fun _ => Out) Move.Reply x × F.Home × τ)) (l' : PMF (Two (fun _ => Out) Move.Reply x × Desk F.R × Vault p))
    (nm : Name) (C' : Sets p.Party p.f) (key : Key) (V : Vault p) (g : (z : Wire.Table F.R) → z.Val) (u : τ) : Prop :=
  l = l'.map (fun r => (r.1, after s r.2, u)) ∧ ∀ r ∈ l'.support, r.2.2 = { V with shifts := r.2.2.shifts } ∧ Level nm C' key V g (after s r.2)
theorem Twins.pure {s : F.Home} {x r D} {l l'} (i : Level nm C' key V g { s with desk := D }) (e : l = .pure (r, { s with desk := D }, u))
    (e' : l' = .pure (r, D, { V with shifts := s.shifts })) : Twins s x l l' nm C' key V g u := by
  subst e e'
  exact ⟨by rw [PMF.pure_map]; rfl, fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨rfl, i⟩⟩
theorem law_turn {x s r} {f : F.Home} (e : turn N E key υ x s = pure (r, f)) :
    lawWith (stepOn N H g₀ E h key υ) (askOn β B (.inr x)) (s, u) = .pure (r, f, u) := by
  rw [askOn, lawWith_call, step_turn, e]; exact PMF.pure_map ..

/-- One move. -/
theorem one_move (hp : p.Ok) (hR : F.R.Ok ε) (a₁ : ∀ z, g₀ (.hash z) = g (.hash z)) (a₂ : ∀ l, g₀ (.pads l) = g (.pads l)) {s : F.Home}
    (i : Level nm C' key V g s) {x : Bytes ⊕ Move F.R} (hx : After x) :
    Twins s x (lawWith (stepOn N H g₀ E h key υ) (lateOn β B x) (s, u)) (wire H g key ∅ C'.1 N x (s.desk, { V with shifts := s.shifts })) nm C' key V g u := by
  have plain (z) : (fun | .inl (.inl z) => call z | .inl (.inr z) => pure (H z) | .inr z => pure (g₀ z) :
      (x : (Q ⊕ Bytes) ⊕ Wire.Table F.R) → Prog Q A (Two (Two A fun _ => Out) Table.Val x)) (.inr z) = pure (g₀ z) := rfl
  rcases x with z | z | ⟨j, a⟩ | ⟨j, n, l, k⟩ | ⟨x, named⟩
  · refine .pure (D := s.desk) (r := H z) i ?_ rfl
    rw [lateOn, askOn, lawWith_call]; exact PMF.pure_map ..
  · refine .pure (D := s.desk) (r := g (.hash z)) i ?_ rfl
    rw [lateOn, askOn, lawWith_call, step_turn, ← a₁]; exact PMF.pure_map ..
  · rw [wire, move, lateOn]
    by_cases w : s.desk.Waits j a
    swap
    · rw [if_neg w]
      exact .pure (D := s.desk) i (law_turn (by rw [turn, if_neg fun c => w c.1])) rfl
    obtain ⟨hj, z⟩ := i.book.marks j (.attempt a) (by simp [w.1])
    obtain rfl : a = nm := by simpa [Under] using z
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
    rw [fixed_bind, fixed_booked, i.named, b, PMF.pure_bind]
    dsimp only
    by_cases c : a ∈ D.committed ∨ D.tries < N
    swap
    · rw [if_neg c, if_neg fun e => c (.inl e)]
      exact .pure (D := s.desk) i (law_turn (by rw [turn, if_neg fun e => c e.2])) rfl
    have in' : a ∈ D'.committed := by simp only [D']; split_ifs with e; exacts [e, Set.mem_insert ..]
    let W' : Desk F.R := { s.desk with book := D', committed := insert (j, a) s.desk.committed }
    let out (y : Pair) : Option (Message F.R) := some ⟨.commit a, sentAt g ∅ C'.1 ⟨Honest.bare key.1.2 [], values key V, 0, fun _ => y⟩ j (.commit a)⟩
    have lv : Level a C' key V g { s with desk := W' } := ⟨by
      simp only [W', D']; split_ifs
      exacts [⟨i.book.key, i.book.made, i.book.marks, i.book.lists⟩, ⟨i.book.key, i.book.made, i.book.marks, i.book.lists⟩], i.named, i.holds⟩
    have right : ∀ y, fixed (oracles H g) (do
        let u ← send ∅ C'.1 (s.desk.setting []) (values key { V with shifts := s.shifts }) y j (.commit a)
        pure ((some ⟨.commit a, u⟩ : Option (Message F.R)), W', ({ V with shifts := s.shifts } : Vault p))) = .pure (out y, W', { V with shifts := s.shifts }) := fun y => by
      rw [fixed_bind, i.setting]
      erw [fixed_send g ∅ C'.1 ⟨Honest.bare key.1.2 [], values key V, 0, fun _ => y⟩ H j (.commit a)]
      rw [PMF.pure_bind]; rfl
    rw [if_pos c, if_pos in', fixed_bind, fixed_sample]
    erw [funext right]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [askOn, lawWith_call, step_turn, turn, if_pos ⟨w, c⟩, plainOn, via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, PMF.map_bind,
        noise_eq (i.holds j hj)]
      refine congrArg _ (funext fun y => ?_)
      rw [via_bind, via_send (i.holds j hj) key.1.2 [] plain a₁ a₂ y (l := .commit a) rfl 0, pure_bind, PMF.pure_map]
      exact PMF.pure_map ..
    · obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      rw [(PMF.mem_support_pure_iff ..).1 hr]
      exact ⟨rfl, lv⟩
  · have e := wire_show H g key ∅ C'.1 N j n l k s.desk { V with shifts := s.shifts }
    rw [Clerk.play, lawWith_call] at e
    rw [e, lateOn]
    cases a : s.desk.kitAt j n l with
    | none => exact .pure (D := s.desk) i (law_turn (by rw [turn, if_neg (by simp [a])])) rfl
    | some κ =>
      obtain ⟨o, ho, ek⟩ := Option.bind_eq_some_iff.1 a
      obtain ⟨hj, z⟩ := i.book.lists j n o ho
      have ek' : κ = (position o.view l).kit := by split_ifs at ek; exact (Option.some.inj ek).symm
      have acc : (s.mine j).accept κ = ({} : Named F.R).accept C'.1 (g (.kitKeys κ)) j := by
        subst ek'; simp only [Mine.accept, (kept (i.holds j hj) z.1 l).seeds.2.2.1]; rfl
      rw [Option.elim_some, i.named, ← acc]
      split_ifs with c
      · have st : Book.step ∅ univ N (.reclaim j n l) s.desk.book = pure ((), still ∅ univ N s.desk.book (.reclaim j n l)) := by
          simp only [still, Book.step, i.book.key, Book.act]; rfl
        have ok := (act_keeps i.book ∅ univ N (x := .reclaim j n l) trivial).2
        rw [← step_eq i.book.key, st] at ok
        rw [st, lawWith_pure, PMF.pure_map]
        exact .pure (D := { s.desk with book := still ∅ univ N s.desk.book (.reclaim j n l) }) ⟨ok.1, i.named, i.holds⟩
          (law_turn (by rw [turn, if_pos ⟨κ, a, c⟩])) rfl
      · exact .pure (D := s.desk) i (law_turn (by rw [turn, if_neg (by simpa [a] using c)])) rfl
  · have late : Frame.Late x := hx
    have same : wire H g key ∅ C'.1 N (.inr (.call x named)) (s.desk, { V with shifts := s.shifts }) =
        lawWith (wire H g key ∅ C'.1 N) (relay' x) (s.desk, { V with shifts := s.shifts }) := by
      have nn (D y) : s.desk.note named D x y = s.desk.note (fun _ => {}) D x y := by
        cases x <;> first | exact late.elim | rfl | cases y <;> rfl
      rw [relay', Clerk.play, lawWith_call, wire, wire, move, move]
      simp only [nn]
    rw [same, lateOn]
    by_cases ad : s.desk.Admits x
    swap
    · rw [wire_refused _ _ _ _ _ _ _ _ _ ad]
      exact .pure (D := s.desk) i (law_turn (by rw [turn, if_neg fun c => ad c.2])) rfl
    have kp := act_keeps i.book ∅ C'.1 N (x := x) (by cases x <;> first | exact late.elim | trivial)
    rw [← step_eq i.book.key] at kp
    rw [wire_call _ _ _ _ _ _ _ _ _ ad, faint_law H key kp.1, PMF.map_comp]
    have facts (o) (ho : o ∈ (lawWith (faint H key) (Book.step ∅ C'.1 N x s.desk.book) { shifts := s.shifts }).support) :
        Narrowed nm key.pub o.1.2 ∧ (s.desk.note (fun _ => {}) o.1.2 x o.1.1).1 = { s.desk with book := o.1.2 } ∧
        ∀ m ∈ (s.desk.note (fun _ => {}) o.1.2 x o.1.1).2, m.1 ∈ p.preparers ∧ UnderLabel nm m.2.1 := by
      obtain ⟨nb, tk⟩ := lawWith_leaves kp.2 _ o ho
      obtain ⟨⟨y, D⟩, W⟩ := o
      refine ⟨nb, ?_⟩
      dsimp only at nb tk ⊢
      cases x
      case list => cases y; exacts [⟨rfl, fun _ hm => nomatch hm⟩, ⟨rfl, fun m hm => by cases hm; exact tk⟩]
      case step => cases y; exacts [⟨rfl, fun _ hm => nomatch hm⟩, ⟨rfl, fun m hm => by
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hm; have := nb.lists _ _ o ho; exact ⟨this.1, this.2.1, this.2.2.2.1⟩⟩]
      all_goals first | exact late.elim | exact ⟨rfl, fun _ hm => nomatch hm⟩
    refine ⟨?_, fun r hr => ?_⟩
    · rw [askOn, lawWith_call, step_turn, turn, if_pos ⟨late, ad⟩, plainOn, via_bind, lawWith_seq]
      erw [law_serve]
      rw [PMF.bind_map, PMF.map_bind, PMF.map_comp, ← PMF.bind_pure_comp]
      refine bind_congr_support _ fun o ho => ?_
      obtain ⟨nb, n₁, nt⟩ := facts o ho
      obtain ⟨⟨y, D⟩, W⟩ := o
      have i' : Level nm C' key V g { s with desk := { s.desk with book := D }, shifts := W.shifts } := ⟨nb, i.named, i.holds⟩
      simp only [comp_apply] at n₁ nt ⊢
      rcases e : s.desk.note (fun _ => {}) D x y with ⟨W', _ | ⟨j, l, chals⟩⟩ <;> simp only [e] at n₁ nt ⊢ <;> subst n₁
      · exact PMF.pure_map ..
      · obtain ⟨hj, z⟩ := nt _ rfl
        rw [via_map, via_send (i.holds j hj) key.1.2 chals plain a₁ a₂ 0 z (V.coins 0)]
        have := i'.setting chals
        dsimp only at this
        simp only [Option.map_some, mailed, jobAt, this]
        exact PMF.pure_map ..
    · obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨nb, n₁, -⟩ := facts o ho
      refine ⟨rfl, ?_⟩
      simp only [comp_apply, after, n₁]
      exact ⟨nb, i.named, i.holds⟩

theorem sameLaw : SameLaw := by
  intro p F C' N ε H g₀ g Q Z β τ α A B E h key υ s u V n P hp hR a₁ a₂ hs hV hm hP
  have i : Level n C' key V g s := ⟨hs ▸ filled_narrowed, fun y => by rw [hs]; rfl, hm⟩
  have e : V = { V with shifts := s.shifts } := by rw [hV]
  rw [e]
  clear hs hV hm e
  induction P generalizing s with
  | ret a => exact (PMF.pure_map (fun r : α × Desk F.R × Vault p => (r.1, after s r.2, u)) (a, s.desk, { V with shifts := s.shifts })).symm
  | draw l k ih => exact (bind_congr_support l fun b hb => ih b s (hP b hb) i).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    obtain ⟨e, ok⟩ := one_move (N := N) (H := H) (E := E) (h := h) (υ := υ) (u := u) hp hR a₁ a₂ i hP.1
    erw [lawWith_seq]
    rw [e, PMF.bind_map]
    show _ = ((wire H g key ∅ C'.1 N x _).bind _).map _
    rw [PMF.map_bind]
    refine bind_congr_support _ fun r hr => ?_
    obtain ⟨e₁, i'⟩ := ok r hr
    refine (ih _ (after s r.2) (hP.2 _) i').trans ?_
    rw [show ((after s r.2).desk, ({ V with shifts := (after s r.2).shifts } : Vault p)) = r.2 from Prod.ext rfl e₁.symm]
    rfl

end MoulinTables.Run.When
