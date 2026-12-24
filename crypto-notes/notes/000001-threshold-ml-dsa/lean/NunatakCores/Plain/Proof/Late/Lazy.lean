import NunatakCores.Plain.Proof.Late.Code
import NunatakCores.Plain.Proof.Detach.Record
/-! # Over cells that are drawn late, an attempt is drawn when it is settled or spoiled -/
noncomputable section
namespace NunatakCores.Plain.Late
open Classical Function Common Common.KeyOnly
open NunatakCores.Late (coupled_both Cell Cells asNonce asCore blank reads sets run run_reads run_reads_pure run_reads_map
  run_sets_late run_sets_early)
open Plain.Store (Turn turned)
open scoped ENNReal
variable {p : Profile} {ω : Widths} {α : Type} {Q : ℕ} {s : Seen p} {key : Key}

/-- What is public of the items of an entered attempt stays, unless `g` shows on its nonce. -/
theorem start_note (w : s.Wf ω Q) {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {a : Name} (n : (s.tries a).number ≠ none)
    (hx : ∀ v U, x ≠ .arc (s.tries a).plan.nonce v U) : (s.note x r).start (s.tries a).plan = s.start (s.tries a).plan := by
  have nonce {m} (e : s.hold (.nonce m) = .unborn) : (s.tries a).plan.nonce ≠ m := fun e' => (w.born a _ n (.inl rfl)).1 (e' ▸ e)
  cases x with
  | nonce m => simp only [Seen.start, Seen.note, Seen.mark, update_of_ne (nonce h.1)]
  | early m => simp only [Seen.start, Seen.note, Seen.mark, update_of_ne (nonce h)]
  | arc m v U => simp only [Seen.start, Seen.note, update_of_ne fun e : (s.tries a).plan.nonce = m => hx v U (e ▸ rfl)]
  | block b =>
    have : ∀ z, (s.tries a).plan.block z ≠ b := fun z e' => (w.born a _ n (.inr ⟨z, rfl⟩)).1 (e' ▸ h)
    simp only [Seen.start, Seen.note, Seen.mark, update_of_ne (this _)]
  | _ => rfl
theorem waiting_note (w : s.Wf ω Q) {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {a : Name} (n : (s.tries a).number ≠ none)
    (hx : ∀ v U, x ≠ .arc (s.tries a).plan.nonce v U) : waiting ω key (s.note x r) a = waiting ω key s a := by
  obtain ⟨-, e1, e2, -⟩ := Seen.note_entered h r n
  rw [waiting, e1, e2, start_note w h r n hx, waiting]
/-- The scene of a settled attempt stays. -/
theorem scene_note (w : s.Wf ω Q) {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {a : Name} (n : (s.tries a).chal ≠ none) (A : Mat) :
    (s.note x r).tries a = s.tries a ∧ ∀ ν, (s.note x r).scene ω A a ν = s.scene ω A a ν := by
  have e : (s.note x r).tries a = s.tries a := by
    cases x with
    | enter a' π => exact update_of_ne (fun e : a = a' => w.entered n (e ▸ h.1)) ..
    | settle a' => exact update_of_ne (fun e : a = a' => n (e ▸ h.1)) ..
    | _ => rfl
  have := start_note w h r (w.entered n) (by rintro v U rfl; exact (w.settled a n).1 h.2.1)
  simp only [Seen.start, Start.mk.injEq] at this
  exact ⟨e, fun ν => by simp only [Seen.scene, e, this.1, this.2]⟩
/-- An attempt that waits after a call waited before, or was entered by it. -/
theorem Waits.back (w : s.Wf ω Q) {x : Ask p} (h : s.Allows ω Q x) {r : x.Shows} {a : Name} (l : Waits (s.note x r) a)
    (hx : ∀ π, x ≠ .enter a π) : Waits s a ∧ x ≠ .spoil a := by
  have pl := (Seen.note_static (s := s) r hx).2.1
  obtain ⟨l1, l2⟩ := l
  rw [pl] at l2
  have ch : (s.tries a).chal = none := by_contra fun e => e ((scene_note w h r e 0).1 ▸ l1)
  have mk {P : Item p → Prop} {k : Hold} (e : (s.mark P k).hold (.nonce (s.tries a).plan.nonce) = .held a) (hk : k ≠ .held a) :
      s.hold (.nonce (s.tries a).plan.nonce) = .held a := by
    rw [Seen.mark_hold] at e; split_ifs at e
    exacts [absurd e hk, e]
  refine ⟨⟨ch, ?_⟩, by rintro rfl; exact absurd ((if_pos (Plan.names_nonce _)).symm.trans l2) nofun⟩
  cases x with
  | enter a' π => exact mk l2 fun e => hx π (by cases e; rfl)
  | arc | settle | release => exact l2
  | nonce n | early n => exact mk (P := (· = .nonce n)) (k := .free) l2 nofun
  | block b => exact mk (P := (· = .block b)) (k := .free) l2 nofun
  | _ => exact mk l2 nofun

variable (ω key) in
/-- The cells follow the record and the outcomes. -/
structure Follows (s : Seen p) (u : Unit × Cells p) (O : Name → Outcome) : Prop where
  nonces : ∀ n, s.Takes (.nonce n) → u.2 (.inl (.nonce n)) = (s.births n).again.map asNonce
  cores : ∀ b, s.Takes (.block b) → u.2 (.inl (.block b)) = (newCore (s.named b)).map asCore
  waits : ∀ a, Waits s a → u.2 (.inr a) = waiting ω key s a
  settled : ∀ a c, (s.tries a).chal = some c → ∃ x, u.2 (.inr a) = .pure x ∧
    O a = ((s.scene ω key.1.2 a (s.tries a).known).view x key.2 c, released ω key s a x)

/-- One call keeps the relation, if it sets the cells that it changes as the record asks. -/
theorem Follows.step (w : s.Wf ω Q) {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {c c' : Cells p} {O O' : Name → Outcome}
    (f : Follows ω key s ((), c) O)
    (nonces : ∀ n, (s.note x r).Takes (.nonce n) → c' (.inl (.nonce n)) = ((s.note x r).births n).again.map asNonce ∨
      s.Takes (.nonce n) ∧ (s.note x r).births n = s.births n ∧ c' (.inl (.nonce n)) = c (.inl (.nonce n)))
    (cores : ∀ b, (s.note x r).Takes (.block b) → c' (.inl (.block b)) = (newCore ((s.note x r).named b)).map asCore ∨
      s.Takes (.block b) ∧ (s.note x r).named b = s.named b ∧ c' (.inl (.block b)) = c (.inl (.block b)))
    (waits : ∀ a, Waits (s.note x r) a → c' (.inr a) = waiting ω key (s.note x r) a ∨
      (∀ π, x ≠ .enter a π) ∧ (∀ v U, x ≠ .arc (s.tries a).plan.nonce v U) ∧ (x ≠ .spoil a → c' (.inr a) = c (.inr a)))
    (settled : ∀ a, (s.tries a).chal ≠ none → c' (.inr a) = c (.inr a) ∧ O' a = O a)
    (new : ∀ a ch, (s.tries a).chal = none → ((s.note x r).tries a).chal = some ch → ∃ y, c' (.inr a) = .pure y ∧
      O' a = (((s.note x r).scene ω key.1.2 a ((s.note x r).tries a).known).view y key.2 ch, released ω key (s.note x r) a y)) :
    Follows ω key (s.note x r) ((), c') O' := by
  refine ⟨fun n l => (nonces n l).elim id fun e => ?_, fun b l => (cores b l).elim id fun e => ?_,
    fun a l => (waits a l).elim id fun e => ?_, fun a ch e => ?_⟩
  · rw [e.2.1]; exact e.2.2.trans (f.nonces n e.1)
  · rw [e.2.1]; exact e.2.2.trans (f.cores b e.1)
  · obtain ⟨l', ns⟩ := l.back w h e.1
    rw [waiting_note w h r (w.held _ _ l'.2).1 e.2.1]; exact (e.2.2 ns).trans (f.waits a l')
  · by_cases n : (s.tries a).chal = none
    · exact new a ch n e
    · obtain ⟨e1, e2⟩ := scene_note w h r n key.1.2
      obtain ⟨y, f1, f2⟩ := f.settled a ch (e1 ▸ e)
      exact ⟨y, (settled a n).1.trans f1, by rw [(settled a n).2, f2]; simp only [released, e1, e2]⟩
theorem takes_mark {P : Item p → Prop} {k : Hold} {y : Item p} (l : (s.mark P k).Takes y) (h1 : k ≠ .free) (h2 : ∀ a, k ≠ .held a) :
    ¬ P y ∧ s.Takes y := by
  by_cases e : P y
  · simp [Seen.Takes, Seen.mark, e, h1, h2] at l
  · exact ⟨e, by simpa [Seen.Takes, Seen.mark, e] using l⟩
theorem takes_born {y z : Item p} (l : (s.mark (· = z) .free).Takes y) (e : y ≠ z) : s.Takes y := by
  simpa [Seen.Takes, Seen.mark, e] using l

theorem lazy_le (Q : ℕ) (g : Bytes → Out) (key : Key) (D : Asker p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    value ω Q (onStore (fun _ => True) (code ω g key .put)) blank D F ≤ value ω Q (lateAns ω g key) (fun _ => (0, none)) D F := by
  refine value_le' (Rel := Follows ω key) ?_ ⟨fun _ l => by simp [Seen.Takes] at l, fun _ l => by simp [Seen.Takes] at l,
    fun _ l => by simp [Waits] at l, fun _ _ l => by simp at l⟩ D one
  rintro x s ⟨⟨⟩, c⟩ O w h rel
  rw [onStore_code]
  have quiet {a ch} {P : Prop} (e : (s.tries a).chal = none) (e' : (s.tries a).chal = some ch) : P := by rw [e] at e'; cases e'
  have birth {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {n B} (hx : s.note x r = { s.mark (· = .nonce n) .free with
      births := update s.births n B }) (h1 : ∀ a π, x ≠ .enter a π) (h2 : ∀ m v U, x ≠ .arc m v U) :
      Follows ω key (s.note x r) ((), update c (.inl (.nonce n)) (B.again.map asNonce)) O := by
    refine rel.step w h r (fun n' l => ?_) (fun b l => .inr ⟨takes_born (z := .nonce n) (by rwa [hx] at l) nofun, by rw [hx]; rfl, update_of_ne (by simp) ..⟩)
      (fun a _ => .inr ⟨h1 a, h2 _, fun _ => update_of_ne (by simp) ..⟩) (fun a _ => ⟨update_of_ne (by simp) .., rfl⟩)
      fun a ch e e' => quiet e (by rwa [hx] at e')
    by_cases e : n' = n
    · subst e; exact .inl (by rw [hx]; simp only [update_self])
    · exact .inr ⟨takes_born (z := .nonce n) (by rwa [hx] at l) (by simpa using e), by rw [hx]; exact update_of_ne e .., update_of_ne (by simpa using e) ..⟩
  have ends {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {P k} (hx : s.note x r = s.mark P k) (k1 : k ≠ .free) (k2 : ∀ a, k ≠ .held a)
      (h1 : ∀ a π, x ≠ .enter a π) (h2 : ∀ m v U, x ≠ .arc m v U) {c' : Cells p} (items : ∀ y, ¬ P y → c' (.inl y) = c (.inl y))
      (tries : ∀ a, x ≠ .spoil a ∨ (s.tries a).chal ≠ none → c' (.inr a) = c (.inr a)) : Follows ω key (s.note x r) ((), c') O :=
    rel.step w h r (fun n l => .inr ⟨(takes_mark (P := P) (by rwa [hx] at l) k1 k2).2, by rw [hx]; rfl, items _ (takes_mark (P := P) (by rwa [hx] at l) k1 k2).1⟩)
      (fun b l => .inr ⟨(takes_mark (P := P) (by rwa [hx] at l) k1 k2).2, by rw [hx]; rfl, items _ (takes_mark (P := P) (by rwa [hx] at l) k1 k2).1⟩)
      (fun a _ => .inr ⟨h1 a, h2 _, fun e => tries a (.inl e)⟩) (fun a e => ⟨tries a (.inr e), rfl⟩) fun a ch e e' => quiet e (by rwa [hx] at e')
  cases x with
  | nonce n v v' U =>
    rw [code, run_sets_late, lateAns]
    exact coupled_both _ _ _ fun y _ => ⟨rfl, birth h y rfl nofun nofun⟩
  | early n v =>
    rw [code, run_sets_late, lateAns, PMF.pure_map]
    exact .pure ⟨rfl, birth (B := ⟨v, none⟩) h () rfl nofun nofun⟩
  | arc n v U =>
    obtain ⟨a, ha⟩ := h.1
    simp only [run, code, arcing, Seen.holder_eq ha, lawWith_seq, lawWith_sample, law_put_late (fun _ => True) trivial, PMF.pure_bind,
      PMF.bind_map, comp_def, lawWith_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, lateAns]
    refine coupled_both _ _ _ fun r _ => ⟨rfl, rel.step w h r (fun n' l => ?_) (fun b l => .inr ⟨l, rfl, by simp⟩) (fun a' l => ?_)
      (fun a' e => ⟨?_, rfl⟩) fun a ch e e' => quiet e e'⟩
    · by_cases e : n' = n
      · subst e; exact .inl (by simp only [update_self, Seen.note, turned])
      · exact .inr ⟨l, update_of_ne e .., by simp [e]⟩
    · by_cases e : a' = a
      · subst e; exact .inl (by simp)
      · refine .inr ⟨nofun, fun _ _ f => e ?_, fun _ => by simp [e]⟩
        cases f; exact Hold.held.inj ((show s.hold _ = _ from l.2).symm.trans ha)
    · have : a' ≠ a := by rintro rfl; exact (w.settled _ e).1 ((w.holder ha).2 ▸ h.2.1)
      simp [this]
  | block b v =>
    rw [code, run_sets_late, lateAns, PMF.pure_map]
    refine .pure ⟨rfl, rel.step w h () (fun n l => .inr ⟨takes_born (z := .block b) l nofun, rfl, update_of_ne (by simp) ..⟩) (fun b' l => ?_)
      (fun a _ => .inr ⟨nofun, nofun, fun _ => update_of_ne (by simp) ..⟩) (fun a _ => ⟨update_of_ne (by simp) .., rfl⟩) fun a ch e e' => quiet e e'⟩
    by_cases e : b' = b
    · subst e; exact .inl (by simp only [update_self, Seen.note])
    · exact .inr ⟨takes_born (z := .block b) l (by simpa using e), update_of_ne e .., update_of_ne (by simpa using e) ..⟩
  | enter a π =>
    rw [code, run_sets_late, lateAns]
    have live (o) (y : Item p) (l : (s.note (.enter a π) o).Takes y) : s.Takes y := by
      by_cases e : π.Names y
      · exact h.2.2 y e
      · simpa [Seen.Takes, Seen.note, Seen.mark, e] using l
    refine coupled_both _ _ _ fun d _ => ⟨rfl, rel.step w h d (fun n l => .inr ⟨live _ _ l, rfl, update_of_ne (by simp) ..⟩)
      (fun b l => .inr ⟨live _ _ l, rfl, update_of_ne (by simp) ..⟩) (fun a' _ => ?_) (fun a' e => ⟨update_of_ne ?_ .., rfl⟩) fun a' ch e e' => ?_⟩
    · by_cases e : a' = a
      · subst e; exact .inl (by simp [waiting, Seen.note, Seen.start, Seen.mark])
      · exact .inr ⟨fun _ f => e (by cases f; rfl), nofun, fun _ => update_of_ne (by simpa using e) ..⟩
    · rintro ⟨⟩; exact w.entered e h.1
    · by_cases f : a' = a <;> simp [Seen.note, f] at e'
      exact quiet e e'
  | showNonce n =>
    rw [code, run_reads_map _ _ (rel.nonces n h), lateAns]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, ends h _ rfl nofun nofun nofun nofun (fun y e => update_of_ne (by simpa using e) ..)
      fun a _ => update_of_ne (by simp) ..⟩
  | showBlock b =>
    rw [code, run_reads_map _ _ (rel.cores b h), lateAns]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, ends h _ rfl nofun nofun nofun nofun (fun y e => update_of_ne (by simpa using e) ..)
      fun a _ => update_of_ne (by simp) ..⟩
  | spoil a =>
    rw [code, run_reads_map _ _ ((rel.waits a ⟨h.1, h.2 _ (.inl rfl)⟩).trans (PMF.map_id _).symm), lateAns]
    refine coupled_both _ _ _ fun x _ => ⟨rfl, ends h _ rfl nofun nofun nofun nofun (fun y e => update_of_ne (by simp) ..)
      fun a' e => update_of_ne ?_ ..⟩
    rintro ⟨⟩
    exact e.elim (· rfl) (· h.1)
  | settle a msg ν =>
    obtain ⟨arc, ha⟩ := Option.ne_none_iff_exists'.1 h.2.2.1
    have cell : c (.inr a) = ((s.scene ω key.1.2 a ν).start.behind ω key.1.2 ((s.scene ω key.1.2 a ν).own ω key.1.2)).map id := by
      rw [PMF.map_id, show c (.inr a) = _ from rel.waits a ⟨h.1, h.2.1 _ (.inl rfl)⟩]
      simp only [waiting, Seen.scene, Scene.start, Scene.own, add_sub_cancel_right, Seen.start, ha, Option.getD_some]
      rw [← ha]
    have valid : (s.scene ω key.1.2 a ν).Valid ω := ⟨by simpa only [Seen.scene, ha, Option.getD_some] using w.arcs _ _ ha, h.2.2.2⟩
    rw [code, run_reads_map _ _ cell, lateAns]
    refine coupled_both _ _ _ fun x _ => ⟨rfl, rel.step w h _ (fun n l => .inr ⟨l, rfl, update_of_ne (by simp) ..⟩)
      (fun n l => .inr ⟨l, rfl, update_of_ne (by simp) ..⟩) (fun a' l => .inr ⟨nofun, nofun, fun _ => update_of_ne ?_ ..⟩)
      (fun a' e => ?_) fun a' ch e e' => ?_⟩
    · rintro ⟨⟩; simp [Waits, Seen.note] at l
    · have : a' ≠ a := by rintro rfl; exact e h.1
      exact ⟨update_of_ne (by simpa using this) .., update_of_ne this ..⟩
    · by_cases f : a' = a
      · subst f
        obtain rfl : chalOf g key.pub.pk msg ((s.scene ω key.1.2 a' ν).top x) = ch := by simpa [Seen.note] using e'
        refine ⟨x, update_self .., (update_self ..).trans ?_⟩
        have t (r : High × Chal) : (s.note (.settle a' msg ν) r).tries a' = { s.tries a' with known := ν, chal := some r.2 } := update_self ..
        have sc (r) : (s.note (.settle a' msg ν) r).scene ω key.1.2 a' ν = s.scene ω key.1.2 a' ν := by
          simp only [Seen.scene, Seen.note, update_self]
        simp only [id, released, t, sc, Option.getD_some, Scene.settled, valid, true_and, chalOf]
        split_ifs with h1 h2 h2
        exacts [rfl, absurd h1 h2, absurd h2 h1, rfl]
      · exact quiet e (by simpa [Seen.note, f] using e')
  | low a b ch =>
    obtain ⟨c₀, e⟩ := Option.ne_none_iff_exists'.1 h.1
    obtain ⟨x, e1, e2⟩ := rel.settled a c₀ e
    have : opening (s.tries a) ch (O a).1.2.1 = opening (s.tries a) ch ((s.scene ω key.1.2 a (s.tries a).known).low x key.2 ch) := by
      unfold opening
      split_ifs with t
      · obtain rfl : c₀ = ch := Option.some.inj (e.symm.trans t)
        rw [e2]; rfl
      · rfl
    rw [code, run_reads_pure _ _ e1, lateAns, this, PMF.map_comp]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, ends h _ rfl nofun nofun nofun nofun (fun _ _ => rfl) fun _ _ => rfl⟩
  | resp a ch =>
    obtain ⟨c₀, e⟩ := Option.ne_none_iff_exists'.1 h.1
    obtain ⟨x, e1, e2⟩ := rel.settled a c₀ e
    have : opening (s.tries a) ch (O a).1.2.2 = opening (s.tries a) ch (x.resp key.2 ch) := by
      unfold opening
      split_ifs with t
      · obtain rfl : c₀ = ch := Option.some.inj (e.symm.trans t)
        rw [e2]; rfl
      · rfl
    rw [code, run_reads_pure _ _ e1, lateAns, this]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, ends h _ rfl nofun nofun nofun nofun (fun _ _ => rfl) fun _ _ => rfl⟩
  | release a =>
    obtain ⟨c₀, e, -⟩ := h
    obtain ⟨x, e1, e2⟩ := rel.settled a c₀ e
    rw [code, run_reads_pure _ _ e1, lateAns, PMF.pure_map, e2]
    exact .pure ⟨rfl, rel⟩
end NunatakCores.Plain.Late
