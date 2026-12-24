import MoulinTables.Witness.Engine.Honest.MirrorSend
import MoulinTables.Witness.Wire.Signs

/-! # After the batch the moves around the engine are those of `Wire/Game` -/
noncomputable section
namespace MoulinTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire Wire.Witness Wire.Clerk Frame
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {N : ℕ} {ε : ℝ} {H : Bytes → Out} {g : (z : Wire.Table F.R) → z.Val}
  {Q Z β τ α : Type} {A : Q → Type} {B : Z → Type} {E : Ports F ∅ C' Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)} {key : Key} {υ : F.Dg → F.Rounds}
  {V : Vault p} {u : τ}

/-- What the moves keep. -/
structure Level (C' : Sets p.Party p.f) (key : Key) (V : Vault p) (g : (z : Wire.Table F.R) → z.Val) (s : F.Home) : Prop where
  book : Narrowed key.pub s.desk.book
  named : ∀ y, s.desk.at' y = {}
  holds : ∀ j ∈ p.preparers, Holds C'.1 key V g j (s.mine j)
theorem Level.setting {s : F.Home} (i : Level C' key V g s) (chals) : s.desk.setting chals = bare key.1.2 chals := by
  simp only [Desk.setting, i.named, i.book.key, bare]; rfl
theorem mem_step {x s r} {f : F.Home} (e : ((r, f), u) ∈ (lawWith h (plainOn H g (turn N E key υ x s)) u).support) :
    (r, f, u) ∈ (lawWith (stepOn N H g E h key υ) (askOn β B (.inr x)) (s, u)).support := by
  rw [askOn, lawWith_call]; exact (PMF.mem_support_map_iff ..).2 ⟨_, e, rfl⟩
/-- A step of the book around the engine. -/
theorem mem_serve {c : MoulinTables.Code p α} {W : Vault p} {r} (e : r ∈ (lawWith (faint H key) c W).support) :
    (r, u) ∈ (lawWith h (plainOn (F := F) H g (c.serve (σ := Vault p) (fun
      | .inl z, V => (·, V) <$> Frame.hashed z
      | .inr z, V => if Stays z then sample (Vault.answer key z V) else pure (blank z, V)) W)) u).support := by
  induction c generalizing W with
  | ret a => rw [mem_lawWith_pure.1 e]; exact mem_lawWith_pure.2 rfl
  | draw l k ih =>
    obtain ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b e⟩
  | ask y k ih =>
    obtain ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    erw [plainOn, via_bind, mem_lawWith_seq]
    refine ⟨(b, u), ?_, ih _ e⟩
    rcases y with y | y
    · rw [(PMF.mem_support_pure_iff ..).1 hb]; exact mem_lawWith_pure.2 rfl
    · simp only [faint] at hb ⊢
      split_ifs at hb ⊢
      · rw [via_sample, lawWith_sample]; exact (PMF.mem_support_map_iff ..).2 ⟨b, hb, rfl⟩
      · rw [(PMF.mem_support_pure_iff ..).1 hb]; exact mem_lawWith_pure.2 rfl

/-- One move. -/
theorem one_move (hp : p.Ok) (hR : F.R.Ok ε) {s : F.Home} (i : Level C' key V g s) {x : Bytes ⊕ Move F.R} (hx : After x) :
    ∀ r ∈ (wire H g key ∅ C'.1 N x (s.desk, { V with shifts := s.shifts })).support, ∃ f : F.Home, r.2 = (f.desk, { V with shifts := f.shifts }) ∧
      Level C' key V g f ∧ (r.1, f, u) ∈ (lawWith (stepOn N H g E h key υ) (lateOn β B x) (s, u)).support := by
  intro r hr
  have plain (z) : (fun | .inl (.inl z) => call z | .inl (.inr z) => pure (H z) | .inr z => pure (g z) :
      (x : (Q ⊕ Bytes) ⊕ Wire.Table F.R) → Prog Q A (Two (Two A fun _ => Out) Table.Val x)) (.inr z) = pure (g z) := rfl
  rcases x with z | z | ⟨j, a⟩ | ⟨j, n, l, k⟩ | ⟨x, named⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
    refine ⟨s, rfl, i, ?_⟩
    rw [lateOn, askOn, lawWith_call]; exact (PMF.mem_support_map_iff ..).2 ⟨_, mem_lawWith_pure.2 rfl, rfl⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
    exact ⟨s, rfl, i, mem_step (mem_lawWith_pure.2 rfl)⟩
  · rw [wire, move] at hr
    by_cases w : s.desk.Waits j a
    swap
    · rw [if_neg w] at hr
      rw [(PMF.mem_support_pure_iff ..).1 hr]
      exact ⟨s, rfl, i, mem_step (by rw [turn, if_neg fun c => w c.1]; exact mem_lawWith_pure.2 rfl)⟩
    obtain ⟨hj, z⟩ := i.book.marks j (.attempt a) (by simp [w.1])
    obtain rfl : a = 0 := by simpa [Zeroed] using z
    have sums := split_sums hp hR (empty_subset C'.1) C'.2 ({} : Named F.R) 0
    let D := s.desk.book
    let D' : Book p := if 0 ∈ D.committed then D else { D with committed := insert 0 D.committed, tries := D.tries + 1 }
    have b : ∃ y, lawWith (faint H key) (Book.step ∅ C'.1 N (.commit 0 (Named.split (R := F.R) C'.1 {} 0)) D) { V with shifts := s.shifts } =
        .pure ((y, if 0 ∈ D.committed ∨ D.tries < N then D' else D), { V with shifts := s.shifts }) := by
      simp only [Book.step, show D.key = _ from i.book.key, Book.act, show D.made = _ from i.book.made, Set.mem_univ, sums, true_and, and_true, D']
      by_cases c : 0 ∈ D.committed
      · exact ⟨none, by simp only [c, not_true, false_and, if_false, true_or, if_true, lawWith_pure]⟩
      · by_cases c' : D.tries < N
        · exact ⟨_, by simp only [c, c', not_false_eq_true, and_self, if_true, or_true, if_false, lawWith_map, vault, lawWith_call, faint, Stays,
            Bool.false_eq_true, PMF.pure_map]; rfl⟩
        · exact ⟨none, by simp only [c, c', and_false, if_false, or_self, lawWith_pure]⟩
    obtain ⟨y₀, b⟩ := b
    simp only [w, if_true, i.named] at hr
    rw [fixed_bind, fixed_booked, i.named, b, PMF.pure_bind] at hr
    dsimp only at hr
    by_cases c : 0 ∈ D.committed ∨ D.tries < N
    swap
    · rw [if_neg c, if_neg fun e => c (.inl e)] at hr
      rw [(PMF.mem_support_pure_iff ..).1 hr]
      exact ⟨s, rfl, i, mem_step (by rw [turn, if_neg fun e => c e.2]; exact mem_lawWith_pure.2 rfl)⟩
    have in' : 0 ∈ D'.committed := by simp only [D']; split_ifs with e; exacts [e, Set.mem_insert ..]
    rw [if_pos c, if_pos in', fixed_bind, fixed_sample] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [fixed_bind, i.setting] at hr
    erw [fixed_send g ∅ C'.1 ⟨bare key.1.2 [], values key V, 0, fun _ => y⟩ H j (.commit 0)] at hr
    rw [PMF.pure_bind] at hr
    rw [(PMF.mem_support_pure_iff ..).1 hr]
    refine ⟨{ s with desk := { s.desk with book := D', committed := insert (j, 0) s.desk.committed } }, rfl, ⟨?_, i.named, i.holds⟩, mem_step ?_⟩
    · simp only [D']; split_ifs
      exacts [i.book, ⟨i.book.key, i.book.made, i.book.marks, i.book.lists⟩]
    · rw [turn, if_pos ⟨w, c⟩, plainOn, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
      refine ⟨y, noise_eq (i.holds j hj) ▸ hy, ?_⟩
      rw [via_bind, via_send (i.holds j hj) key.1.2 [] plain y (l := .commit 0) rfl 0, pure_bind]
      exact mem_lawWith_pure.2 rfl
  · have e := wire_show H g key ∅ C'.1 N j n l k s.desk { V with shifts := s.shifts }
    rw [Clerk.play, lawWith_call] at e
    rw [e] at hr
    cases a : s.desk.kitAt j n l with
    | none =>
      rw [a] at hr
      rw [(PMF.mem_support_pure_iff ..).1 hr]
      exact ⟨s, rfl, i, mem_step (by rw [turn, if_neg (by simp [a])]; exact mem_lawWith_pure.2 rfl)⟩
    | some κ =>
      obtain ⟨o, ho, ek⟩ := Option.bind_eq_some_iff.1 a
      obtain ⟨hj, z⟩ := i.book.lists j n o ho
      obtain rfl : κ = 0 := by split_ifs at ek; exact (Option.some.inj ek).symm.trans (position_zero z l).2
      have acc : (s.mine j).accept 0 = ({} : Named F.R).accept C'.1 (g (.kitKeys 0)) j := by
        simp only [Mine.accept, (i.holds j hj).seeds.2.2.1]; rfl
      rw [a, Option.elim_some, i.named, ← acc] at hr
      split_ifs at hr with c
      · have st : Book.step ∅ univ N (.reclaim j n l) s.desk.book = pure ((), still ∅ univ N s.desk.book (.reclaim j n l)) := by
          simp only [still, Book.step, i.book.key, Book.act]; rfl
        have ok := (act_keeps i.book ∅ univ N (x := .reclaim j n l) trivial).2
        rw [← step_eq i.book.key, st] at ok
        rw [st, lawWith_pure, PMF.pure_map] at hr
        rw [(PMF.mem_support_pure_iff ..).1 hr]
        exact ⟨{ s with desk := { s.desk with book := still ∅ univ N s.desk.book (.reclaim j n l) } }, rfl, ⟨ok.1, i.named, i.holds⟩,
          mem_step (by rw [turn, if_pos ⟨0, a, c⟩]; exact mem_lawWith_pure.2 rfl)⟩
      · rw [(PMF.mem_support_pure_iff ..).1 hr]
        exact ⟨s, rfl, i, mem_step (by rw [turn, if_neg (by simpa [a] using c)]; exact mem_lawWith_pure.2 rfl)⟩
  · have late : Frame.Late x := hx
    have same : wire H g key ∅ C'.1 N (.inr (.call x named)) (s.desk, { V with shifts := s.shifts }) =
        lawWith (wire H g key ∅ C'.1 N) (relay' x) (s.desk, { V with shifts := s.shifts }) := by
      have nn (D y) : s.desk.note named D x y = s.desk.note (fun _ => {}) D x y := by
        cases x <;> first | exact late.elim | rfl | cases y <;> rfl
      rw [relay', Clerk.play, lawWith_call, wire, wire, move, move]
      simp only [nn]
    rw [same] at hr
    by_cases ad : s.desk.Admits x
    swap
    · rw [wire_refused _ _ _ _ _ _ _ _ _ ad] at hr
      rw [(PMF.mem_support_pure_iff ..).1 hr]
      exact ⟨s, rfl, i, mem_step (by rw [turn, if_neg fun c => ad c.2]; exact mem_lawWith_pure.2 rfl)⟩
    rw [wire_call _ _ _ _ _ _ _ _ _ ad] at hr
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have kp := act_keeps i.book ∅ C'.1 N (x := x) (by cases x <;> first | exact late.elim | trivial)
    rw [← step_eq i.book.key] at kp
    obtain ⟨e₁, e₂⟩ := faint_shifts H key kp.1 V _ o ho
    obtain ⟨nb, tk⟩ := lawWith_leaves kp.2 _ o ho
    obtain ⟨⟨y, D⟩, W⟩ := o
    dsimp only at e₁ e₂ nb tk ⊢
    have nt : (s.desk.note (fun _ => {}) D x y).1 = { s.desk with book := D } ∧
        ∀ m ∈ (s.desk.note (fun _ => {}) D x y).2, m.1 ∈ p.preparers ∧ ZeroLabel m.2.1 := by
      cases x
      case list => cases y; exacts [⟨rfl, fun _ hm => nomatch hm⟩, ⟨rfl, fun m hm => by cases hm; exact tk⟩]
      case step => cases y; exacts [⟨rfl, fun _ hm => nomatch hm⟩, ⟨rfl, fun m hm => by
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hm; exact nb.lists _ _ o ho⟩]
      all_goals first | exact late.elim | exact ⟨rfl, fun _ hm => nomatch hm⟩
    have i' : Level C' key V g { s with desk := { s.desk with book := D }, shifts := W.shifts } := ⟨nb, i.named, i.holds⟩
    refine ⟨_, by rw [nt.1]; exact Prod.ext rfl e₁, i', mem_step ?_⟩
    rw [turn, if_pos ⟨late, ad⟩, plainOn, via_bind, mem_lawWith_seq]
    refine ⟨_, mem_serve e₂, ?_⟩
    rcases e : s.desk.note (fun _ => {}) D x y with ⟨W', _ | ⟨j, l, chals⟩⟩ <;> simp only [e] at nt ⊢ <;> obtain ⟨rfl, nt⟩ := nt
    · exact mem_lawWith_pure.2 rfl
    · obtain ⟨hj, z⟩ := nt _ rfl
      rw [via_map, via_send (i.holds j hj) key.1.2 chals plain 0 z (W.coins 0)]
      refine mem_lawWith_pure.2 ?_
      have := i'.setting chals
      dsimp only at this
      simp only [Option.map_some, mailed, jobAt, this]
      rw [e₁]; rfl

theorem mirrors : Mirrors := by
  intro p F C' N ε H g Q Z β τ α A B E h key υ s u V P hp hR hs hV hm hP
  have i : Level C' key V g s := ⟨hs ▸ filled_narrowed, fun y => by rw [hs]; rfl, hm⟩
  have e : V = { V with shifts := s.shifts } := by rw [hV]
  rw [e]
  clear hs hV hm e
  induction P generalizing s with
  | ret a => intro e he; rw [mem_lawWith_pure.1 he]; exact ⟨_, mem_lawWith_pure.2 rfl, rfl, rfl⟩
  | draw l k ih =>
    intro e he
    obtain ⟨b, hb, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    exact (ih b s (hP b hb) i e he).imp fun _ x => ⟨(PMF.mem_support_bind_iff ..).2 ⟨b, hb, x.1⟩, x.2⟩
  | ask x k ih =>
    intro e he
    obtain ⟨r, hr, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    obtain ⟨f, e₁, i', m⟩ := one_move (E := E) (h := h) (υ := υ) (u := u) hp hR i hP.1 r hr
    rw [e₁] at he
    exact (ih _ f (hP.2 _) i' e he).imp fun _ x => ⟨mem_lawWith_seq.2 ⟨_, m, x.1⟩, x.2⟩

end MoulinTables.Run.Honest
