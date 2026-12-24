import MoulinTables.Witness.Engine.Honest.Mail
import MoulinTables.Witness.Engine.Honest.Mirror

/-! # Sharings of zero on the points are taken up by the pads -/
noncomputable section
namespace MoulinTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire Wire.Witness Wire.Clerk Frame
open MoulinCores (Chal)
open MoulinTables.Honest (leaves_bind leaves_all)

/-- Values that sum to zero are sums of signed pads. -/
theorem exists_pads {ι M : Type} [LinearOrder ι] [AddCommGroup M] (S : Finset ι) (a : ι → M) (h : ∑ j ∈ S, a j = 0) :
    ∃ w : Sym2 ι → M, ∀ j ∈ S, a j + ∑ i ∈ S.erase j, signed j i (w s(j, i)) = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨0, nofun⟩
  let w : Sym2 ι → M := fun z => ∑ i ∈ S.erase c, if z = s(i, c) then signed i c (-a i) else 0
  have at' (i) (hi : i ∈ S.erase c) : w s(i, c) = signed i c (-a i) :=
    (sum_eq_single_of_mem i hi fun l hl ne => if_neg (by simp [ne.symm, (mem_erase.1 hi).1])).trans (if_pos rfl)
  refine ⟨w, fun j hj => ?_⟩
  by_cases e : j = c
  · subst e
    rw [sum_congr rfl (g := a) fun i hi => ?_, add_sum_erase _ _ hj, h]
    have := Proof.Pad.signed_swap (mem_erase.1 hi).1.symm (signed i j (-a i))
    rw [Proof.Pad.signed_signed] at this
    rw [Sym2.eq_swap, at' i hi]; exact add_neg_eq_zero.1 this
  · rw [sum_eq_single_of_mem c (mem_erase.2 ⟨Ne.symm e, hc⟩) fun i hi ne => ?_, at' j (mem_erase.2 ⟨e, hj⟩), Proof.Pad.signed_signed, add_neg_cancel]
    rw [show w s(j, i) = 0 from sum_eq_zero fun l _ => if_neg (by simp [e, ne]), Proof.Pad.signed_zero]

section Send
variable {p : Profile} {R : Rings p} (C' : Finset p.Party) (g : (z : Wire.Table R) → z.Val) (Y : Named R)
/-- What the sharings of zero add to the term of `j`. -/
def extra (v : View p) (j : p.Party) : Terms R :=
  let S := v.list.signers; let s : KitKeys R := g (.kitKeys 0); let d := R.ptsL.fill 0 C' 0 Y.mask j
  (0, fun _ => R.pr (R.ptsL.weight 0 S j * d),
    fun l => R.ptsL.weight 0 S j * ∑ _i ∈ univ.filter fun i : Fin 16 => Released v i, R.ptsL.fill 0 C' (s l).2.2 0 j * d,
    fun i l => R.ptsK.weight (R.slotK default) S j * (R.ptsK.fill (R.slotK default) C' 0 (Y.bit (cellOf p (reported v i))) j *
      R.ptsK.fill (R.slotK default) C' (Named.seeds C' {} s l).2 0 j))
/-- The oracles with the pads of steps moved. -/
def shifted : (z : Wire.Table R) → z.Val
  | .pads (.step v) => (g (.pads (.step v)) : Sym2 p.Party → Terms R) +
      epsilon fun w : Sym2 p.Party → Terms R => ∀ j ∈ v.list.signers, extra C' g Y v j + ∑ i ∈ v.list.signers.erase j, signed j i (w s(j, i)) = 0
  | z => g z
variable {C' g Y} {ε : ℝ} {key : Key} {V : Vault p} {j : p.Party} {m m₀ : Mine R}
theorem sum_extra (hR : R.Ok ε) (hf : #C' = p.f) {v : View p} (hv : #v.list.signers = p.T) : ∑ j ∈ v.list.signers, extra C' g Y v j = 0 := by
  have := hR.majority
  have two {A : Type} [CommRing A] (π : Points p.Party A) {a : A} (ha : π.Slot a) (x : A) (y z) :
      ∑ j ∈ v.list.signers, π.weight a v.list.signers j * (π.fill a C' 0 y j * π.fill a C' x z j) = 0 := by
    simpa using ((Points.shares_fill ha Set.univ C' 0 y).mul (Points.shares_fill ha Set.univ C' x z)).interpolate (Set.subset_univ _) (by omega)
  refine Prod.ext (by simp [Prod.fst_sum, extra]) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun l => ?_) (funext fun i => funext fun l => ?_))) <;>
    simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, extra, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply]
  · rw [← map_sum, (Points.shares_fill hR.zero.2.1 Set.univ C' 0 Y.mask).interpolate (Set.subset_univ _) (by omega), map_zero]
  · simp only [mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun _ _ => by simpa only [mul_comm (R.ptsL.fill 0 C' 0 Y.mask _)] using two R.ptsL hR.zero.2.1 _ Y.mask 0
  · exact two R.ptsK (hR.slots _).1 ..
/-- The sender of a step is one of `T` signers. -/
def Among (j : p.Party) : Label p → Prop | .step v => j ∈ v.list.signers ∧ #v.list.signers = p.T | _ => True
theorem term_moved (h : Holds C' key V g j m₀) (mv : Moved C' Y j m m₀) (A chals y) {v : View p} (z : ZeroList v.list) :
    m.term j chals A y (.step v) v.list.signers = m₀.term j chals A y (.step v) v.list.signers + extra C' g Y v j := by
  have k (i) : m.masked chals v i = m₀.masked chals v i + R.ptsL.fill 0 C' 0 Y.mask j := by
    rw [mv]; simp only [Mine.masked, (position_zero z i).2, update_self, add_assoc]
  simp only [Mine.term, k]
  rw [mv]
  simp only [fun n => (position_zero z n).2, update_self, h.seeds.1, h.seeds.2.1, h.slots.2, extra, Prod.mk_add_mk, add_zero]
  refine congrArg _ (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun l => ?_) (funext fun i => funext fun l => ?_))) <;> simp only [Pi.add_apply]
  · rw [mul_add, map_add]
  · rw [← mul_add, add_assoc, ← sum_add_distrib]
    exact congrArg _ (congrArg _ (sum_congr rfl fun _ _ => by ring))
  · ring
theorem via_moved (hR : R.Ok ε) (hf : #C' = p.f) (h : Holds C' key V g j m₀) (mv : Moved C' Y j m m₀) (A : Mat) (chals : List Chal)
    {X Q : Type} {W : X → Type} {B : Q → Type} {f : (x : X ⊕ Wire.Table R) → Prog Q B (Two W Table.Val x)}
    (hs : ∀ z, f (.inr z) = pure (shifted C' g Y z)) (y : Pair) {l : Label p} (z : ZeroLabel l) (am : Among j l) (n : Toss) :
    (m.send (Y := W) ∅ j chals A y l).via f = pure (sentAt g ∅ C' ⟨bare A chals, values key V, n, fun _ => y⟩ j l) := by
  have h' : Holds C' key V (shifted C' g Y) j m₀ := ⟨h.slots, h.key', h.nonce, h.mask, h.test, h.seeds, h.coin⟩
  have old := via_send (C := ∅) h' A chals hs y z n
  have one (x : Wire.Table R) : (look (A := W) x).via f = pure (shifted C' g Y x) := (via_call ..).trans (hs x)
  have cov : m.covers (Y := W) j chals l = m₀.covers j chals l := by rw [mv]; cases l <;> rfl
  cases l with
  | commit a => rw [show m.send (Y := W) ∅ j chals A y (.commit a) = m₀.send ∅ j chals A y (.commit a) by rw [mv]; rfl]; exact old
  | list l => rw [show m.send (Y := W) ∅ j chals A y (.list l) = m₀.send ∅ j chals A y (.list l) by rw [mv]; rfl]; exact old
  | step v =>
    have sp := epsilon_spec (exists_pads _ _ (sum_extra (g := g) (Y := Y) hR hf am.2)) j am.1
    rw [Mine.send, via_bind, one, pure_bind, via_bind] at old ⊢
    rw [cov]
    obtain ⟨c, hc⟩ : ∃ c, (m₀.covers (Y := W) j chals (.step v)).via f = pure c := by
      generalize (m₀.covers (Y := W) j chals (.step v)).via f = c at old
      cases c with
      | ret c => exact ⟨c, rfl⟩
      | _ => cases old
    rw [hc, pure_bind, via_pure] at old ⊢
    have e := Prog.ret.inj old
    refine congrArg pure ?_
    have f₁ := congrArg Prod.fst e; have f₂ := congrArg Prod.snd e
    simp only [sentAt, Pads.plain, Prod.fst_add, Prod.snd_add, add_left_inj, ← term_eq h' A chals y z] at f₁ f₂
    refine Prod.ext ?_ f₂
    have c₁ : c.1 = (streamsAt g C' ⟨bare A chals, values key V, n, fun _ => y⟩ j (.step v)).1 := add_left_cancel f₁
    simp only [sentAt, Pads.plain, Prod.fst_add, c₁, add_left_inj, ← term_eq h A chals y z]
    have k : m.term j chals A y (.step v) v.list.signers + ∑ i ∈ (v.list.signers \ ∅).erase j, signed j i (shifted C' g Y (.pads (.step v)) s(j, i)) =
        m₀.term j chals A y (.step v) v.list.signers + ∑ i ∈ (v.list.signers \ ∅).erase j, signed j i (g (.pads (.step v)) s(j, i)) := by
      simp only [term_moved h mv A chals y z, shifted, sdiff_empty, Pi.add_apply, Proof.Pad.signed_add, sum_add_distrib]
      rw [add_add_add_comm, sp, add_zero]
    simp only [Label.gather, k]
theorem noise_full (ok : p.Ok) (m : Mine R) (j a y) : y ∈ (m.noise j a).support := by
  have s₁ : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s₂ : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  have pos : p.dev.1 ≠ 0 ∧ p.dev.2 ≠ 0 := ⟨fun e => by have := ok.widths.2.2.1; rw [e] at this; nlinarith, fun e => by
    have := ok.widths.2.2.2; rw [e] at this; nlinarith⟩
  rw [PMF.mem_support_iff, Mine.noise, Gauss.indep₂_apply]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos pos.1 _ _).ne') (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos pos.2 _ _).ne')
end Send

section Book
variable {p : Profile} {B : Book p}
/-- Each list has `T` signers, among them its holder. -/
def Signed (B : Book p) : Prop := ∀ j n o, B.lists j n = some o → j ∈ o.view.list.signers ∧ #o.view.list.signers = p.T
theorem Signed.put (h : Signed B) {B' : Book p} (j n) {u : Option (Open p)} (e : B'.lists = update B.lists j (update (B.lists j) n u))
    (hu : ∀ o, u = some o → j ∈ o.view.list.signers ∧ #o.view.list.signers = p.T) : Signed B' := fun i m o x => by
  rw [e] at x
  by_cases a : i = j
  · subst a
    by_cases b : m = n
    · subst b; exact hu o (by simpa using x)
    · exact h i m o (by simpa [b] using x)
  · exact h i m o (by simpa [a] using x)
theorem Signed.leave (h : Signed B) (j n keep) : Signed (B.leave j n keep) := h.put j n (u := none) rfl nofun
theorem act_sized (h : Signed B) (k : Public) (C D : Finset p.Party) (Q : ℕ) {x : Call p} (hx : Later x) :
    Leaves (fun r => Signed r.2 ∧ True) (B.act C D Q k x) := by
  have ite' {α : Type} {P : α → Prop} {a b : MoulinTables.Code p α} {c : Prop} [Decidable c] (ha : c → Leaves P a) (hb : Leaves P b) :
      Leaves P (if c then a else b) := by split; exacts [ha ‹_›, hb]
  cases x <;> first | exact hx.elim | simp only [Book.act]
  · exact fun _ => ⟨h, trivial⟩
  · refine ⟨?_, trivial⟩
    show Signed (ite _ _ _)
    split_ifs
    exacts [h, h]
  · next j l =>
    refine ite' (fun c => ?_) ⟨h, trivial⟩
    have n {B' : Book p} (e : B'.lists = update B.lists j (update (B.lists j) l.coin (some { view := { list := l } }))) : Signed B' :=
      h.put j l.coin e fun _ e => Option.some.inj e ▸ ⟨c.2.2.1, c.2.1⟩
    exact ite' (fun _ κ => ⟨n rfl, trivial⟩) ⟨n rfl, trivial⟩
  · next j n toss reply more =>
    cases e : B.lists j n with
    | none => exact ⟨h, trivial⟩
    | some o =>
      refine ite' (fun _ => (leaves_bind _ _).2 (leaves_all _ fun picks => ite' (fun _ => ⟨h.leave _ _ _, trivial⟩) ?_)) ⟨h, trivial⟩
      generalize hB : Book.send _ _ _ _ = B'
      have m : Signed B' := hB ▸ h.put j n rfl fun _ x => Option.some.inj x ▸ h j n o e
      cases B'.records n with
      | none => exact ⟨m, trivial⟩
      | some r => exact ite' (fun _ => (leaves_bind _ _).2 (leaves_all _ fun _ => ⟨m, trivial⟩)) ⟨m, trivial⟩
  · refine ⟨?_, trivial⟩
    dsimp only
    split
    · split_ifs
      exacts [h.leave _ _ _, h]
    · exact h
  · exact ⟨h.leave _ _ _, trivial⟩
  · refine ⟨?_, trivial⟩
    dsimp only
    split
    exacts [h.leave _ _ _, h.leave _ _ _, h, h]
  · next j =>
    refine ⟨fun i m o x => ?_, trivial⟩
    by_cases a : i = j
    · subst a; simp at x
    · exact h i m o (by simpa [a, Book.setMarks] using x)
end Book

variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {N : ℕ} {ε : ℝ} {H : Bytes → Out} {g : (z : Wire.Table F.R) → z.Val}
  {Q Z β τ α : Type} {A : Q → Type} {B : Z → Type} {E : Ports F ∅ C' Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)} {key : Key} {υ : F.Dg → F.Rounds}
  {V : Vault p} {u : τ} {Y : Named F.R}
/-- What the moves keep. -/
structure Shifted (C' : Sets p.Party p.f) (key : Key) (V : Vault p) (g : (z : Wire.Table F.R) → z.Val) (Y : Named F.R) (s : F.Home) : Prop where
  book : Narrowed key.pub s.desk.book
  sized : Signed s.desk.book
  named : ∀ y, s.desk.at' y = {}
  holds : ∀ j ∈ p.preparers, ∃ m₀, Holds C'.1 key V g j m₀ ∧ Moved C'.1 Y j (s.mine j) m₀
theorem Shifted.setting {s : F.Home} (i : Shifted C' key V g Y s) (chals) : s.desk.setting chals = bare key.1.2 chals := by
  simp only [Desk.setting, i.named, i.book.key, bare]; rfl

/-- One move. -/
theorem moved_move (hp : p.Ok) (hR : F.R.Ok ε) {s : F.Home} (i : Shifted C' key V g Y s) {x : Bytes ⊕ Move F.R} (hx : After x) :
    ∀ r ∈ (wire H g key ∅ C'.1 N x (s.desk, { V with shifts := s.shifts })).support, ∃ f : F.Home, r.2 = (f.desk, { V with shifts := f.shifts }) ∧
      Shifted C' key V g Y f ∧ (r.1, f, u) ∈ (lawWith (stepOn N H (shifted C'.1 g Y) E h key υ) (lateOn β B x) (s, u)).support := by
  intro r hr
  have plain (z) : (fun | .inl (.inl z) => call z | .inl (.inr z) => pure (H z) | .inr z => pure (shifted C'.1 g Y z) :
      (x : (Q ⊕ Bytes) ⊕ Wire.Table F.R) → Prog Q A (Two (Two A fun _ => Out) Table.Val x)) (.inr z) = pure (shifted C'.1 g Y z) := rfl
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
    refine ⟨{ s with desk := { s.desk with book := D', committed := insert (j, 0) s.desk.committed } }, rfl, ⟨?_, ?_, i.named, i.holds⟩, mem_step ?_⟩
    · simp only [D']; split_ifs
      exacts [i.book, ⟨i.book.key, i.book.made, i.book.marks, i.book.lists⟩]
    · simp only [D']; split_ifs
      exacts [i.sized, i.sized]
    · rw [turn, if_pos ⟨w, c⟩, plainOn, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
      obtain ⟨m₀, hm, mv⟩ := i.holds j hj
      refine ⟨y, noise_full hp _ _ _ _, ?_⟩
      rw [via_bind, via_moved hR C'.2 hm mv key.1.2 [] plain y (l := .commit 0) rfl trivial 0, pure_bind]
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
        obtain ⟨m₀, hm, mv⟩ := i.holds j hj
        rw [mv]; simp only [Mine.accept, hm.seeds.2.2.1]; rfl
      rw [a, Option.elim_some, i.named, ← acc] at hr
      split_ifs at hr with c
      · have st : Book.step ∅ univ N (.reclaim j n l) s.desk.book = pure ((), still ∅ univ N s.desk.book (.reclaim j n l)) := by
          simp only [still, Book.step, i.book.key, Book.act]; rfl
        have ok := (act_keeps i.book ∅ univ N (x := .reclaim j n l) trivial).2
        have ok' := act_sized i.sized key.pub ∅ univ N (x := .reclaim j n l) trivial
        rw [← step_eq i.book.key, st] at ok ok'
        rw [st, lawWith_pure, PMF.pure_map] at hr
        rw [(PMF.mem_support_pure_iff ..).1 hr]
        exact ⟨{ s with desk := { s.desk with book := still ∅ univ N s.desk.book (.reclaim j n l) } }, rfl, ⟨ok.1, ok'.1, i.named, i.holds⟩,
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
    have kq := act_sized i.sized key.pub ∅ C'.1 N (x := x) (by cases x <;> first | exact late.elim | trivial)
    rw [← step_eq i.book.key] at kp kq
    obtain ⟨e₁, e₂⟩ := faint_shifts H key kp.1 V _ o ho
    obtain ⟨nb, tk⟩ := lawWith_leaves kp.2 _ o ho
    obtain ⟨ns, ts⟩ := lawWith_leaves kq _ o ho
    obtain ⟨⟨y, D⟩, W⟩ := o
    dsimp only at e₁ e₂ nb tk ns ts ⊢
    have nt : (s.desk.note (fun _ => {}) D x y).1 = { s.desk with book := D } ∧
        ∀ m ∈ (s.desk.note (fun _ => {}) D x y).2, (m.1 ∈ p.preparers ∧ ZeroLabel m.2.1) ∧ Among m.1 m.2.1 := by
      cases x
      case list => cases y; exacts [⟨rfl, fun _ hm => nomatch hm⟩, ⟨rfl, fun m hm => by cases hm; exact ⟨tk, trivial⟩⟩]
      case step => cases y; exacts [⟨rfl, fun _ hm => nomatch hm⟩, ⟨rfl, fun m hm => by
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hm; exact ⟨nb.lists _ _ o ho, ns _ _ o ho⟩⟩]
      all_goals first | exact late.elim | exact ⟨rfl, fun _ hm => nomatch hm⟩
    have i' : Shifted C' key V g Y { s with desk := { s.desk with book := D }, shifts := W.shifts } := ⟨nb, ns, i.named, i.holds⟩
    refine ⟨_, by rw [nt.1]; exact Prod.ext rfl e₁, i', mem_step ?_⟩
    rw [turn, if_pos ⟨late, ad⟩, plainOn, via_bind, mem_lawWith_seq]
    refine ⟨_, mem_serve e₂, ?_⟩
    rcases e : s.desk.note (fun _ => {}) D x y with ⟨W', _ | ⟨j, l, chals⟩⟩ <;> simp only [e] at nt ⊢ <;> obtain ⟨rfl, nt⟩ := nt
    · exact mem_lawWith_pure.2 rfl
    · obtain ⟨⟨hj, z⟩, am⟩ := nt _ rfl
      obtain ⟨m₀, hm, mv⟩ := i.holds j hj
      rw [via_map, via_moved hR C'.2 hm mv key.1.2 chals plain 0 z am (W.coins 0)]
      refine mem_lawWith_pure.2 ?_
      have := i'.setting chals
      dsimp only at this
      simp only [Option.map_some, mailed, jobAt, this]
      rw [e₁]; rfl

theorem mirrorsMoved : MirrorsMoved := by
  intro p F C' N ε H g Q Z β τ α A B E h key υ s u V P Y hp hR hs hV hm hP
  refine ⟨shifted C'.1 g Y, ?_⟩
  have i : Shifted C' key V g Y s := ⟨hs ▸ filled_narrowed, by rw [hs]; nofun, fun y => by rw [hs]; rfl, hm⟩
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
    obtain ⟨f, e₁, i', m⟩ := moved_move (E := E) (h := h) (υ := υ) (u := u) hp hR i hP.1 r hr
    rw [e₁] at he
    exact (ih _ f (hP.2 _) i' e he).imp fun _ x => ⟨mem_lawWith_seq.2 ⟨_, m, x.1⟩, x.2⟩

end MoulinTables.Run.Honest
