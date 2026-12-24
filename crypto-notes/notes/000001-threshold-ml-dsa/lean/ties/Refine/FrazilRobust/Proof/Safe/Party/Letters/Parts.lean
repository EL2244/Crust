import Refine.FrazilRobust.Proof.Safe.Party.Letters.Lists
import Refine.SeedEngine.Proof.Name
import Refine.FrazilRobust.Proof.Safe.Served
/-! # Parts and letters return -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Letters
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open Common (Bytes)
open frazil_robust.ahead (Ahead)
variable [X : Ext] {aes : Cipher} {M N : Memory} {u : ℕ}

/-- The end of a part of this kind. -/
def Firm (aes : Cipher) (M : Memory) (u kind : ℕ) (r : Except Abort Bytes) (N : Memory) : Prop := Well aes N (u + 512) ∧ Brief r ∧
  (M.Unclashed → N.Unclashed ∨ kind = 1 ∧ ∀ A ∈ N.work, Early A) ∧ (¬ Answered kind → N.work = none ∨ N.work = M.work)
theorem Soft.firm {r kind} (h : Soft aes M u r N) : Firm aes M u kind r N := ⟨h.1, h.2.1, fun c => .inl (h.2.2.unclashed c), fun _ => h.2.2.1⟩
theorem Well.idle (W : Well aes M u) : Well aes M.abandon u ∧ Quiet M M.abandon :=
  ⟨⟨Fits.abandon_fit W.fit, W.live, fun _ c => (by cases c), W.marks⟩, quiet_of (.inl rfl) (Fits.abandon_still (Fits.fit_iff.1 W.fit).1).1⟩
theorem Well.spend (W : Well aes M u) (short) {kind} (hk : kind < 4) : Well aes (M.spend short kind) u ∧ Quiet M (M.spend short kind) :=
  Fits.spend_ind hk (fun N => Well aes N u ∧ Quiet M N) (fun _ q => (Fits.fit_iff.1 q.1.fit).1) (fun _ i q => ⟨(q.1.close i none).1, q.2.trans (q.1.close i none).2⟩)
    (fun N _ q l t _ => ⟨⟨Fits.fit_iff.2 ⟨l, (Fits.fit_iff.1 q.1.fit).2⟩, q.1.live, q.1.busy, q.1.marks⟩, q.2.trans (quiet_of (M := N) (.inr rfl) t)⟩) ⟨W, .refl M⟩
/-- The memory after steps on the batch in work. -/
theorem Well.after (W : Well aes M u) {A t} (e : M.work = some A) (a : After aes ⟨A, M.holder, M.shelf⟩ u t) (f : FitBench t)
    (s : t.shelf = M.shelf ∨ (∃ v r, (stepped aes v).run ⟨A, M.holder, M.shelf⟩ = .ok (r, t)) ∨ ∃ v r, (takes v).run ⟨A, M.holder, M.shelf⟩ = .ok (r, t)) :
    let N : Memory := { M with work := some t.work, holder := t.holder, shelf := t.shelf }; Well aes N (u + 512) ∧ (M.Unclashed → N.Unclashed) := by
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := a
  refine ⟨⟨Fits.work_fit W.fit e f (by rw [a1]) s, a2, ?_, by rw [a1]; exact W.marks⟩, fun c B m x mx q => ?_⟩
  · rintro _ ⟨⟩; rw [a1]; exact a3
  · cases m
    rcases a5 x mx with z | ⟨y, my, z⟩
    exacts [z.trans a4.symm, (z.trans (c A e y my (by rw [← z, q, a4]))).trans a4.symm]
omit X in
theorem onWork_tends {α : Type} {C} {x : Acts Bench α} {Q} (h0 : Q (.error .Order) M) (h : ∀ A, M.work = some A → Tends C x ⟨A, M.holder, M.shelf⟩
    fun r t => Q r { M with work := some t.work, holder := t.holder, shelf := t.shelf }) : Tends C (onWork x) M Q := by
  rcases e : M.work with _ | A
  · exact .inl ⟨(.error .Order, M), by show (match M.work with | none => _ | some A => _) = _; rw [e], h0⟩
  rcases h A e with ⟨y, q, p⟩ | ⟨c, q⟩
  · exact .inl ⟨_, by show (match M.work with | none => _ | some A => _) = _; rw [e]; dsimp only; rw [q]; exact bind_tc_ok .., p⟩
  · refine .inr ⟨c, fun _ _ v => ?_⟩
    change (match M.work with | none => _ | some A => _) = _ at v
    rw [e] at v
    obtain ⟨y, w, -⟩ := map_ok v
    exact q _ _ w
omit X in
theorem holderActs_goes {α : Type} {x : Acts holder.Holder α} {P} (h : Goes x M.holder P) :
    Goes (holderActs x) M fun r N => ∃ t, P r t ∧ N = { M with holder := t } :=
  let ⟨y, q, p⟩ := h; ⟨(y.1, { M with holder := y.2 }), by show thenMap _ _ = _; rw [q]; exact bind_tc_ok .., _, p, rfl⟩

variable (O : Outside aes) (hu : u < 2 ^ 62) (W : Well aes M u)
include O hu W
theorem onPart_tends (kind) {b : Bytes} (hb : b.length < 2 ^ 40) : Tends (kind = 2 → M.Unclashed ∨ ∀ A ∈ M.work, Early A) (onPart aes kind b) M (Firm aes M u kind) := by
  have no {k} (e : Abort) : Firm aes M u k (.error e) M := (W.soft (.refl M) (brief_error e)).firm
  have big := SeedEngine.Batch.Proof.umax O.1.words
  have hv : (sliceOf (bytesOf b)).val.length < 2 ^ 40 := by rw [← bytes_length, sliceOf_val, bytes_bytesOf (by omega)]; exact hb
  have calm {k C} {x : Acts Bench Bytes} (a : Answered k) (g : ∀ A, M.work = some A → Goes x ⟨A, M.holder, M.shelf⟩ fun r t => After aes ⟨A, M.holder, M.shelf⟩ u t ∧ Brief r)
      (c : ∀ b, Fits.Ends x b fun _ => Fits.Calmed aes b) : Tends C (onWork x) M (Firm aes M u k) :=
    onWork_tends (no _) fun A e => .inl ((both (g A e) (c _)).mono fun r t ⟨⟨p, br⟩, q⟩ =>
      have z := W.after e p (q.2.1 O.1 W.fit.holder.1 (W.fit.work A e)) (.inl q.1.1); ⟨z.1, br, fun c => .inl (z.2 c), (absurd a ·)⟩)
  have still {k} {x : Calling Bytes} (h : Ends x (·.length < 2 ^ 50)) : Goes (inside x) M (Firm aes M u k) :=
    .ends h (fun _ p => (W.soft (.refl M) (brief_ok p)).firm) no
  have rc : Recalls (degreeOf M.holder.keys.terms) M.work := by
    rcases e : M.work with _ | A
    · exact fun _ c => by cases c
    · exact (W.fit.work A e).source.2
  unfold onPart
  refine .get ?_
  dsimp only
  split
  · refine .inl (.inside .test (fun _ _ => .inside .test (fun _ _ => (holderActs_goes (Work.coins_goes W.live O.1.words hu)).bind ?_ ?_) no) no)
    · rintro c _ ⟨t, ⟨-, p, l⟩, rfl⟩
      have w := W.signed ⟨p, l.mono (by omega)⟩
      exact Work.asks (SeedEngine.Proof.salts_holds.1 _ _ _) fun s _ => .modify (.pure (Soft.firm
        ⟨⟨⟨w.fit.holder, w.fit.work, w.fit.lists, w.fit.apart⟩, w.live, w.busy, w.marks⟩, brief_ok (by simp), .inr rfl, (Quiet.refl M).2⟩))
    · rintro _ _ ⟨_, ⟨⟨_, ⟨⟩⟩, -⟩, -⟩
  · refine .inl (.inside .test (fun _ c => .inside (P := fun _ => True) (.plainly fun _ _ => trivial) (fun salt _ => .becomes
      ((holderActs_goes (M := { M with salt := none }) (both (joins_goes O hu W.live salt hv) (Fits.joins_ends (aes := aes) salt _ _))).bind ?_ ?_)) no) no)
    all_goals
      rintro y _ ⟨t, ⟨⟨p, l, q⟩, -, f⟩, rfl⟩
      have g := Fits.holder_fit W.fit t.signer t.crew
      rw [← p] at g
    · obtain ⟨q1, q2, q3, -⟩ := q y rfl
      refine .modify (.pure ⟨⟨⟨g.holder, ?_, g.lists, g.apart⟩, l, ?_, W.marks⟩, brief_ok q3, fun _ => .inr ⟨rfl, by rintro _ ⟨⟩; exact q2⟩, by simp [Answered]⟩)
      · rintro _ ⟨⟩
        rw [p]; exact Fits.bench_holder ((f y rfl).2 O.1 W.fit.holder.1 _ W.fit.holder.2 c.2) _ _
      · rintro _ ⟨⟩
        rw [p]; exact q1.mono (by omega)
    · exact Soft.firm ⟨⟨⟨g.holder, g.work, g.lists, g.apart⟩, l, by simp [c.1], W.marks⟩, brief_error _, .inr rfl, (Quiet.refl M).2⟩
  · refine onWork_tends (no _) fun A e => ?_
    have F := W.fit.work A e
    rcases stepped_tends O hu (b := ⟨A, M.holder, M.shelf⟩) W.live F (W.busy A e) hv with ⟨⟨r, t⟩, q, p, br⟩ | ⟨c, q⟩
    · have z := W.after e p (Fits.stepped_fit O.1 W.fit.holder.1 F q).1 (.inr (.inl ⟨_, _, q⟩))
      exact .inl ⟨_, q, z.1, br, fun c => .inl (z.2 c), by simp [Answered]⟩
    · exact .inr ⟨fun z => c ((z rfl).elim (fun y => .inr (y A e)) fun y => .inl (y A e)), q⟩
  · exact calm (by simp [Answered]) (fun A e => summing_goes O hu W.live (W.fit.work A e) (W.busy A e) b) (Fits.summing_ends _)
  · exact calm (by simp [Answered]) (fun A e => keying_goes O hu W.live (W.fit.work A e) (W.busy A e) b) (Fits.keying_ends _)
  · refine Tends.bind (P := fun _ t => t = M) (.inl (.ends .test (fun _ _ => rfl) fun _ => rfl)) ?_ fun _ _ p => p ▸ no _
    intro _ _ p
    rw [p]
    refine .caught (P := fun _ N => Well aes N (u + 512)) (onWork_tends (W.mono (by omega)) fun A e => .inl ?_) fun r t w => .modify (.inl (.map ?_))
    · obtain ⟨⟨r, t⟩, q, p⟩ := takes_goes O hu (b := ⟨A, M.holder, M.shelf⟩) W.live (W.fit.work A e) (W.busy A e) b
      exact ⟨_, q, (W.after e p (Fits.takes_fit O.1 W.fit.holder.1 (W.fit.work A e) q) (.inr (.inr ⟨_, _, q⟩))).1⟩
    · have z (r) (br : Brief r) : Firm aes M u 5 r t.abandon := ⟨w.idle.1, br, fun _ => .inl fun _ c => (by cases c), fun _ => .inl rfl⟩
      exact .ends (P := fun _ => True) (.plainly fun _ _ => trivial) (fun _ _ => z _ brief_nil) fun _ => z _ (brief_error _)
  · have w : Well aes { M with salt := none } u := ⟨⟨W.fit.holder, W.fit.work, W.fit.lists, W.fit.apart⟩, W.live, W.busy, W.marks⟩
    exact .inl (.inside .test (fun _ _ => .becomes (.pure (w.idle.1.soft w.idle.2 brief_nil).firm)) no)
  · exact .inl (.inside .test (fun _ c => .becomes (.pure ((W.spend _ c.2).1.soft (W.spend _ c.2).2 brief_nil).firm)) no)
  · exact .inl (.map (.ends (pairOn_ends O W.live hu hb) (fun _ p => (W.soft (.refl M) (brief_ok (p.2.trans (by norm_num)))).firm) no))
  · split
    · exact calm (by simp [Answered]) (fun A e => accounting_goes O hu W.live (W.fit.work A e) (W.busy A e) hb) (Fits.accounting_ends _)
    refine .inl (.inside .test (fun _ _ => .inside (.plainly fun _ q => q) (fun i q => ?_) no) no)
    obtain ⟨o, e⟩ := Fits.find_some (Fits.orElse_ok q)
    exact (onHeld_goes W e (account_moves O W.live hu (W.list e) _) (Fits.light_account _ _ _) fun _ => fit_account (W.list e)).mono fun _ _ => Soft.firm
  · refine .inl (.inside .test (fun _ c => .inside (.plainly fun _ q => q) (fun l q => still ?_) no) no)
    have q := Fits.orElse_ok q
    have := (Work.valid W.live).2.2.1
    exact (valuesOn_ends O W.live hu rfl rc ⟨by rw [splitUp_length q]; omega, fun x m => (Served.split_le q x m).trans_lt (by simp; omega)⟩).mono
      fun _ p => p.trans (by norm_num)
  · exact calm (by simp [Answered]) (fun A e => asking_goes O hu W.live (W.fit.work A e) (W.busy A e) hv) (Fits.asking_ends _)
  · exact .inl (.map (.ends (point_ends O W.live hu hb) (fun _ p => (W.soft (.refl M) (brief_ok (by rw [bytes_length]; omega))).firm) no))
  · refine .inl ((sealing_goes O W.live hu rfl rc hb).mono fun r N ⟨p, s, br⟩ => ?_)
    rw [p]; exact Soft.firm ⟨W.signed s, br, .inr rfl, (Quiet.refl M).2⟩
  · refine .inl (.inside .test (fun _ _ => ?_) no)
    split
    · obtain ⟨o, e⟩ := Fits.find_some ‹_›
      exact (onList_goes O hu W _ _ e).mono fun _ _ => Soft.firm
    · exact Work.ite (fun _ => .throw (no _)) fun _ => .pure (W.soft (.refl M) brief_nil).firm
omit O hu W X in
/-- Names do not clash, or no later part of the letter locks the batch. -/
def Clear (M : Memory) (l : List Part) : Prop := l.countP (Answered ·.1) ≤ 2 ∧
  (M.Unclashed ∨ l.countP (Answered ·.1) ≤ 1 ∧ (∀ A ∈ M.work, Early A) ∨ l.countP (Answered ·.1) = 0)
theorem takesPart_tends {C : Prop} (a) (x : Part) (l) (hb : x.2.length < 2 ^ 40) (hc : C → Clear M (x :: l)) :
    Tends C (takesPart aes a x) M fun r N => Well aes N (u + 512) ∧ (C → Clear N l) ∧
      ∀ c, r = .ok c → c.1.length ≤ a.1.length + 1 ∧ ∀ v ∈ c.1, v ∈ a.1 ∨ v.length < 2 ^ 50 := by
  have w : Well aes (Fits.served M x.1) u := ⟨⟨W.fit.holder, W.fit.work, W.fit.lists, W.fit.apart⟩, W.live, W.busy, W.marks⟩
  refine .modify (.caught (P := Firm aes (Fits.served M x.1) u x.1) ?_ fun r N ⟨p, br, k1, k2⟩ => .inl ?_)
  · split
    · exact .inl ((listing_goes O hu w _).mono fun _ _ => Soft.firm)
    · refine (onPart_tends O hu w x.1 hb).mono (fun c e => ?_) fun _ _ => id
      rcases (hc c).2 with z | z | z
      exacts [.inl z, .inr z.2, by simp [e, Answered] at z]
  have cl (c : C) : Clear N l := by
    obtain ⟨h1, h2⟩ := hc c
    by_cases z : Answered x.1 <;> simp only [List.countP_cons, z, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, Nat.add_zero] at h1 h2
    · refine ⟨by omega, ?_⟩
      rcases h2 with h | h | h
      exacts [(k1 h).imp_right fun y => .inl ⟨by omega, y.2⟩, .inr (.inr (by omega)), by omega]
    · refine ⟨h1, ?_⟩
      rcases h2 with h | h | h
      · exact (k1 h).imp_right fun y => absurd (by simp [y.1, Answered]) z
      · exact .inr (.inl ⟨h.1, fun A m => (k2 z).elim (fun e => by simp [e] at m) fun e => h.2 A (e ▸ m)⟩)
      · exact .inr (.inr h)
  cases r with
  | ok v =>
    refine .pure ⟨p, cl, ?_⟩
    rintro _ ⟨⟩
    split
    exacts [⟨by simp, List.forall_mem_append.2 ⟨fun _ => .inl, by simpa using .inr (br v rfl)⟩⟩, ⟨Nat.le_succ _, fun _ => .inl⟩]
  | error e =>
    refine Work.ite (fun _ => .pure ⟨p, cl, ?_⟩) fun _ => Work.ite (fun _ => .pure ⟨p, cl, ?_⟩) fun _ => .throw ⟨p, cl, fun _ c => by cases c⟩ <;> rintro _ ⟨⟩
    exacts [⟨Nat.le_succ _, fun _ => .inl⟩, ⟨by simp, List.forall_mem_append.2 ⟨fun _ => .inl, by simp⟩⟩]
omit hu in
theorem answers_tends (hu : u < 2 ^ 61) (n) {b : Bytes} (hb : b.length < 2 ^ 40) : Tends M.Unclashed (answers aes n b) M fun _ N => Well aes N (u + 2 ^ 17) := by
  have w := W.mono (Nat.le_add_right u (2 ^ 17))
  have rd : Tends M.Unclashed (reads aes b) M fun _ N => Well aes N (u + 2 ^ 17) := by
    refine Tends.bind (P := fun r t => t = M ∧ ∀ l, r = .ok l → openUp b = some l) (.inl (.ends (.plainly fun _ q => Fits.orElse_ok q)
      (fun _ q => ⟨rfl, fun _ c => by cases c; exact q⟩) fun _ => ⟨rfl, fun _ c => by cases c⟩)) ?_ fun _ _ p => p.1 ▸ w
    rintro l t ⟨p, q⟩
    obtain ⟨q1, q2⟩ := Option.filter_eq_some_iff.1 (q l rfl)
    obtain ⟨len, small⟩ := parts_small q1
    rw [p]
    refine (Tends.fold (fun k (a : List Bytes × Option Abort) N => ∃ j, j + k.length ≤ 256 ∧ (∀ x ∈ k, x.2.length < 2 ^ 40) ∧ Well aes N (u + 512 * j) ∧
      (M.Unclashed → Clear N k) ∧ a.1.length ≤ j ∧ ∀ v ∈ a.1, v.length < 2 ^ 50) (Well aes · (u + 2 ^ 17)) l
      ⟨0, by omega, fun x m => (small x m).trans_lt hb, W, fun c => ⟨of_decide_eq_true q2, .inl c⟩, by simp⟩ ?_).bind ?_ fun _ _ => id
    · rintro x k a N ⟨j, j1, j2, j3, j4, j5, j6⟩
      rw [List.length_cons] at j1
      refine (takesPart_tends O (by omega) j3 a x k (j2 x (by simp)) j4).mono id fun r N' ⟨p1, p2, p3⟩ => ?_
      cases r with
      | error _ => exact p1.mono (by omega)
      | ok c => exact ⟨j + 1, by omega, fun y m => j2 y (by simp [m]), p1.mono (by omega), p2, (p3 c rfl).1.trans (by omega), fun v m => ((p3 c rfl).2 v m).elim (j6 v) id⟩
    · rintro a N ⟨j, j1, -, j3, -, j5, j6⟩
      have z := j3.mono (u' := u + 2 ^ 17) (by simp at j1; omega)
      have := Sheets.joinUp_le (n := 2 ^ 50) fun v m => (j6 v m).le
      refine .inl (Work.demands (this.trans_lt ((Nat.mul_le_mul_right _ (j5.trans (show j ≤ 256 from j1))).trans_lt (by norm_num))) ?_)
      split
      exacts [Work.ite (fun _ => .throw z) fun _ => .pure z, .pure z]
  have last {N} (z : Well aes N (u + 2 ^ 17)) : Goes (do
      let M ← get
      inside (test (n = M.last.1 ∧ digest "frazil-robust/letter" b = M.last.2.1) .Order)
      inside (plainly M.last.2.2.1) : Acts Memory Bytes) N fun _ N => Well aes N (u + 2 ^ 17) :=
    .get (.inside .test (fun _ _ => .ends (P := fun _ => True) (.plainly fun _ _ => trivial) (fun _ _ => z) fun _ => z) fun _ => z)
  unfold answers
  refine .get ?_
  dsimp only
  split
  · exact .caught rd fun _ _ z => .modify (.inl (last ⟨⟨z.fit.holder, z.fit.work, z.fit.lists, z.fit.apart⟩, z.live, z.busy, z.marks⟩))
  · exact .inl (last w)

end Refine.FrazilRobust.Proof.Letters
