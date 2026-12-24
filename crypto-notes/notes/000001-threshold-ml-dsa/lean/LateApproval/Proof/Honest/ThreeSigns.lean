import LateApproval.Proof.Honest.Three
import MoulinTables.Main

/-! # Three rounds: one request after the approval, and the claims on the late run -/
noncomputable section
namespace LateApproval.Three
open Common Common.KeyOnly Finset Function Classical
open MoulinTables MoulinTables.Book MoulinTables.Honest
open MoulinTables.Wire (sent done)
variable {p : Profile} {α β : Type} {C C' : Finset p.Party} {Q : ℕ} {B B' : Book p} {H : Bytes → Out} {key : Key}

/-- A later request to `j` on the coin 0. -/
def asked (j : p.Party) : Bytes ⊕ Call p → Bool
  | .inr (.step i n ..) => decide (i = j ∧ n = 0)
  | _ => false
theorem calls_le {X : Type} {R : X → Type} {o : X → Bool} {c : Prog X R α} {a b : ℕ} (h : Law.Calls o c a) (le : a ≤ b) : Law.Calls o c b := by
  induction c generalizing a b with
  | ret a => trivial
  | draw l k ih => exact fun x e => ih x (h x e) le
  | ask x k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (by omega)⟩
theorem calls_seq {X : Type} {R : X → Type} {o : X → Bool} {c : Prog X R α} {f : α → Prog X R β} {a b : ℕ} (hc : Law.Calls o c a)
    (hf : ∀ x, Law.Calls o (f x) b) : Law.Calls o (c >>= f) (a + b) := by
  induction c generalizing a with
  | ret x => exact calls_le (hf x) (by omega)
  | draw l k ih => exact fun x e => ih x (hc x e)
  | ask x k ih => exact ⟨by have := hc.1; omega, fun r => calls_le (ih r (hc.2 r)) (by have := hc.1; omega)⟩
theorem calls_none {X : Type} {R : X → Type} {o : X → Bool} {c : Prog X R α} (h : Only (o · = false) c) : Law.Calls o c 0 := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun x e => ih x (h x e)
  | ask x k ih => exact ⟨by rw [h.1]; rfl, fun r => calls_le (ih r (h.2 r)) (Nat.zero_le _)⟩
theorem On.unasked {l : Listing p} (ne : l.coin ≠ 0) (j) {x} (h : On l x) : asked j x = false := by
  unfold asked
  split
  · exact decide_eq_false fun e => ne ((h.2 _ _ _ _ _ rfl).symm.trans e.2)
  · rfl
theorem calls_off (j) {c : Adversary p α} (h : Only Off c) : Law.Calls (asked j) c 0 :=
  calls_none (only_mono h fun _ e => (e ⟨∅, [], 1, []⟩).unasked one_ne_zero j)
theorem calls_round (j : p.Party) {S : List p.Party} (nd : S.Nodup) (n κ D more) :
    Law.Calls (asked j) (S.mapM fun i => ask (.step i n κ D more)) (if j ∈ S then 1 else 0) := by
  induction S with
  | nil => rw [List.mapM_nil]; trivial
  | cons i S ih =>
    rw [List.mapM_cons]
    have one : Law.Calls (asked j) (ask (.step i n κ D more)) (if i = j then 1 else 0) :=
      ⟨by by_cases e : i = j <;> by_cases z : n = 0 <;> simp [asked, e, z], fun _ => trivial⟩
    refine calls_le (calls_seq one fun _ => calls_seq (ih (List.nodup_cons.1 nd).2) (b := 0) fun _ => trivial) ?_
    by_cases e : i = j
    · subst e; simp [(List.nodup_cons.1 nd).1]
    · simp [e, Ne.symm e]
theorem calls_rounds (j : p.Party) {S : List p.Party} (nd : S.Nodup) (n κ plan D i) : Law.Calls (asked j) (rounds S n κ plan D i) plan.length := by
  induction plan generalizing D i with
  | nil => trivial
  | cons more plan ih =>
    refine calls_le (calls_seq (calls_round j nd ..) fun _ => calls_seq (calls_off j (asks_off ..)) (b := plan.length) fun _ => ?_) ?_
    · split; exacts [trivial, ih ..]
    · rw [List.length_cons]; split_ifs <;> omega
theorem calls_coordinate (j : p.Party) (v : Choices p) (msg msg' : Bytes) : Law.Calls (asked j) (coordinate C v msg msg') (v.plan.length + 1) := by
  rw [coordinate]
  refine calls_le (calls_seq (calls_off j (only_call fun _ => ⟨nofun, nofun⟩)) (b := v.plan.length + 1) fun k => ?_) (by omega)
  split; swap; · trivial
  refine calls_le (calls_seq (calls_off j (stock_off ..)) (b := v.plan.length + 1 + 0) fun sums => calls_seq ?_ fun r => ?_) (by omega)
  · rw [serveList_eq]
    refine calls_le (calls_seq (calls_none (only_mono (lists_on ..) fun x e => ?_)) fun _ => calls_seq (calls_rounds j (nodup_toList _) ..)
      fun _ => calls_off j (finish_off ..)) (by simp)
    unfold asked
    split
    · exact (e.2 _ _ _ _ _ rfl).elim
    · rfl
  · split; swap; · trivial
    exact calls_seq (a := 0) (b := 0) (calls_none (only_mono (serve_on ..) fun _ e => e.unasked (by exact one_ne_zero) j)) fun _ => trivial

/-- With `m` of two requests left, the views on the coin 0 are short, and at most one releases positions. -/
structure Few (j : p.Party) (m : ℕ) (B : Book p) : Prop where
  le : m ≤ 2
  coin : ∀ n o, B.lists j n = some o → o.view.list.coin = n ∧ (n = 0 → o.view.steps.length + m ≤ 2)
  short : ∀ w ∈ B.called j, w.list.coin = 0 → w.steps.length + m ≤ 2
  one : ∀ w ∈ B.called j, ∀ w' ∈ B.called j, w.list.coin = 0 → w'.list.coin = 0 → Opening w → Opening w' → w = w'
theorem Opening.long {w : View p} (h : Opening w) : 2 ≤ w.steps.length := by_contra fun n => by
  have : w.steps.dropLast = [] := List.length_eq_zero_iff.1 (by simp; omega)
  simp [Opening, done, this] at h
theorem Few.less {j m m'} (h : Few j m B) (le : m' ≤ m) : Few j m' B := ⟨le.trans h.le,
  fun n o e => ⟨(h.coin n o e).1, fun z => by have := (h.coin n o e).2 z; omega⟩, fun w e z => by have := h.short w e z; omega, h.one⟩
theorem Few.effect {j m x r} (h : Few j m B) (le : (asked j (.inr x)).toNat ≤ m) (e : Effect B x r B') : Few j (m - (asked j (.inr x)).toNat) B' := by
  have h' := h.less (Nat.sub_le m (asked j (.inr x)).toNat)
  rcases e with ⟨-, hc, hl⟩ | ⟨i, l, -, -, hc, hl⟩ | ⟨i, n, toss, reply, more, o, chals, rfl, ho, -, -, hc, hl⟩
  · exact ⟨h'.le, fun n o e => h'.coin n o (hl j n o e), hc ▸ h'.short, hc ▸ h'.one⟩
  · refine ⟨h'.le, fun n o e => ?_, fun w e z => ?_, fun w e w' e' z z' a a' => ?_⟩
    · rw [hl, listed, send_lists] at e
      split_ifs at e with a
      · obtain rfl := Option.some.inj e; exact ⟨a.2.symm, fun _ => by simpa using h'.le⟩
      · exact h'.coin n o e
    · rcases (listed_called ..).1 (hc ▸ e) with ⟨-, rfl⟩ | e
      exacts [by simpa using h'.le, h'.short w e z]
    · rcases (listed_called ..).1 (hc ▸ e) with ⟨-, rfl⟩ | e
      · exact absurd a (Nat.not_lt_zero _)
      rcases (listed_called ..).1 (hc ▸ e') with ⟨-, rfl⟩ | e'
      exacts [absurd a' (Nat.not_lt_zero _), h.one w e w' e' z z' a a']
  · have new (e : j = i) (z : n = 0) : (next o toss reply more).steps.length + (m - (asked j (.inr (.step i n toss reply more))).toNat) ≤ 2 ∧ 1 ≤ m := by
      subst e z
      have := (h.coin _ o ho).2 rfl
      simp only [asked, and_self, decide_true, Bool.toNat_true, List.length_append, List.length_singleton] at le ⊢
      omega
    have cn (e : j = i) : o.view.list.coin = n := (h.coin n o (e ▸ ho)).1
    have old (e : j = i) (z : n = 0) {w} (a : w ∈ B.called j) (b : w.list.coin = 0) : ¬ Opening w := fun c => by
      have := h.short w a b; have := c.long; have := (new e z).2; omega
    refine ⟨h'.le, fun k t e => ?_, fun w e z => ?_, fun w e w' e' z z' a a' => ?_⟩
    · rw [hl, stepped, send_lists] at e
      split_ifs at e with a
      · obtain rfl := Option.some.inj e; exact ⟨(cn a.1).trans a.2.symm, fun z => (new a.1 (a.2.symm.trans z)).1⟩
      · exact h'.coin k t e
    · rcases (stepped_called ..).1 (hc ▸ e) with ⟨a, rfl⟩ | e
      exacts [(new a ((cn a).symm.trans z)).1, h'.short w e z]
    · rcases (stepped_called ..).1 (hc ▸ e) with ⟨b, rfl⟩ | e <;> rcases (stepped_called ..).1 (hc ▸ e') with ⟨b', rfl⟩ | e'
      exacts [rfl, (old b ((cn b).symm.trans z) e' z' a').elim, (old b' ((cn b').symm.trans z') e z a).elim, h.one w e w' e' z z' a a']
theorem few_run {G : Guide p} {g : Draws p} (j : p.Party) {A : Adversary p α} (h : Law.Calls (asked j) A 2) :
    All H key C C' Q G g A ({}, {}) fun _ t => ∃ m, Few j m t.1 :=
  lawWith_inv_calls (Inv := fun m (s : Book p × Vault p) => Few j m s.1) (fun x s m le i r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rcases x with x | x
    · exact lawWith_leaves (P := fun r => Few j m r.2) (Ends.fmap _ fun _ => i) _ y hy
    · exact i.effect le (lawWith_leaves (step_effect C' x s.1) _ y hy)) h ⟨le_rfl, nofun, nofun, nofun⟩

/-! ## The claims -/
theorem run_orders (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (A : Late p α) : ∀ r ∈ (run C C' Q H key A).support,
    Kept C r.1.2 r.1.1.2 ∧ ∀ msg, Released r.1.2 msg → SignedLate C r.1.2 msg := Ends.fixed (Ends.served (orders p C C' Q α A ok hC hf) (keeper key) {}) H
theorem mem_late {v : Choices p} {msg msg' r} (hr : r ∈ (run C C' Q H key (door.prompt (coordinate C v msg msg'))).support) :
    ((r.1.1.1, r.1.2), r.2) ∈ (honestRun C C' Q v H key msg msg').support := by
  rw [honestRun, ← run_prompt]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
theorem honest_facts {v : Choices p} {msg msg' r} (hr : r ∈ (honestRun C C' Q v H key msg msg').support) :
    (r.1.1.first ≠ none → Released r.1.2 msg) ∧ (r.1.1.second ≠ none → Released r.1.2 msg') ∧ (v.plan = [v.stock] → ∀ j, ∃ m, Few j m r.1.2) := by
  obtain ⟨G, run⟩ := (mem_honestRun C C' Q).1 hr
  obtain ⟨a, b⟩ := coordinate_released v msg msg' _ run
  exact ⟨a, b, fun pl j => few_run j (by simpa [pl] using calls_coordinate (C := C) j v msg msg') _ run⟩
theorem excused_all {G : Gate p} (kept : Kept C B G) (late : ∀ m, Released B m → SignedLate C B m) {m} (e : Released B m) (ν) : Excused C B G m ν := by
  cases ν
  exacts [e, late m e, kept.2 m (late m e)]
theorem signsLate : SignsLate := fun p C C' Q v H key msg msg' h hC hf r hr => by
  obtain ⟨kept, late⟩ := run_orders h.1 hC hf _ r hr
  obtain ⟨a, b, c⟩ := honest_facts (mem_late hr)
  have s := signsWhen p C C' Q v H key msg msg' h _ (mem_late hr)
  refine ⟨s, fun ν => ⟨fun e => excused_all kept late (a e) ν, fun e => excused_all kept late (b e) ν⟩, fun pl j w e w' e' z z' => ?_⟩
  obtain ⟨m, few⟩ := c pl j
  exact few.one w e w' e' (congrArg Listing.coin z) (congrArg Listing.coin z')
theorem maySignLate : MaySignLate := by
  intro p C C' Q v H key msg msg' i h a b c d e f g
  obtain ⟨r, hr, x⟩ := MoulinTables.Main.maySign p C C' Q v H key msg msg' i h a b c d e f g
  rw [honestRun, ← run_prompt] at hr
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨t, ht, x⟩

end LateApproval.Three
