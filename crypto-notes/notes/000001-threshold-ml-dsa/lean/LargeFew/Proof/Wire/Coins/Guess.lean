import LargeFew.Proof.Wire.Coins.Fixed

/-! # A guess at a seed that has not left, or at a MAC that is unsent, holds with chance 2^-256 -/
noncomputable section
namespace LargeFew.Wire.Coins'
open Common Finset Function Classical Toss
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Signer}

/-- The cells that a post reads. -/
def Reads (M : Coins p) : Post R → Table R → Prop
  | .other y, z => z = y
  | .hash j n i e, z => M.set (j, n, i, e) = none ∧ z = hc j n i e
  | .draw j n _, z => ∃ i : Fin p.most, z = .seal j n i
  | .macs a x, z => ∃ j, z = .mac x a j
  | .take j x .., z => ∃ a, z = .mac x a j
  | .list j l _, z => (∃ i ∈ insert j l.signers, z = .seal i (l.coin.1.salt i) l.coin.2) ∨ z = .seed j (l.coin.1.salt j) l.coin.2
  | .test _ l _ e _, z => ∃ i ∈ l.signers, M.set (i, l.coin.1.salt i, l.coin.2, e i) = none ∧ z = hc i (l.coin.1.salt i) l.coin.2 (e i)
theorem only_read {P : Table R → Prop} (M : Coins p) {j n i e} (h : M.set (j, n, i, e) = none → P (hc j n i e)) : Only P (onCells (M.read j n i e)) := by
  unfold Coins.read
  rcases u : M.set (j, n, i, e) with _ | c
  exacts [⟨h u, fun _ => trivial⟩, trivial]
theorem only_barred {P : Table R → Prop} (M : Coins p) {l : Listing p} (j) (h : ∀ i ∈ l.signers, P (.seal i (l.coin.1.salt i) l.coin.2)) : Only P (onCells (M.barred Cs l j)) := by
  simp only [Coins.barred, onCells_bind, onCells_each, onCells_ite]
  refine Only.bind (only_each fun i => ?_) fun _ => trivial
  split_ifs with m; exacts [⟨h i (mem_sdiff.1 m).1, fun _ => trivial⟩, trivial]
theorem only_mid (cut : Prop) (x : Post R) (M : Coins p) : Only (Reads M x) (mid C Cs cut x M) := by
  cases x <;> simp only [mid, lean, Coins.test, macs, macsHold, opening, onCells_bind, onCells_map, onCells_each, onCells_ite]
  case other => exact ⟨rfl, fun _ => trivial⟩
  case hash => exact (only_read M fun u => ⟨u, rfl⟩).map _
  case draw | macs => refine Only.map _ (only_each fun i => ?_); split_ifs; exacts [⟨⟨_, rfl⟩, fun _ => trivial⟩, trivial]
  case take => refine Only.map _ (Only.map _ (only_each fun i => ?_)); split_ifs; exacts [⟨⟨_, rfl⟩, fun _ => trivial⟩, trivial]
  case list =>
    split_ifs
    · exact (only_barred M _ fun i m => .inl ⟨i, mem_insert_of_mem m, rfl⟩).bind fun _ => ⟨.inr rfl, fun _ => ⟨.inl ⟨_, mem_insert_self .., rfl⟩, fun _ => trivial⟩⟩
    · exact ⟨.inr rfl, fun _ => ⟨.inl ⟨_, mem_insert_self .., rfl⟩, fun _ => trivial⟩⟩
  case test =>
    refine Only.map _ (Only.map _ (only_each fun i => ?_)); split_ifs with m
    exacts [only_read M fun u => ⟨i, m, u, rfl⟩, trivial]

def Key.get (T : Cells R) : Key p → Option Word | seed j n i => T (.seed j n i) | mac x a j => T (.mac x a j)
def entry (T : Cells R) (y : Key p × Word) : ℝ≥0∞ := (y.1.get T).elim (1 / 2 ^ 256) fun v => ind (v = y.2)
def risk (L : Log p) (T : Cells R) : ℝ≥0∞ := (L.map (entry T)).sum
theorem mean_word (w : Word) : mean (unif Word) (fun v => ind (v = w)) = 1 / 2 ^ 256 := by
  rw [mean_ind_eq, unif_apply, show Fintype.card Word = 2 ^ 256 by simp]; norm_num
theorem entry_look (y : Key p × Word) (T : Cells R) : mean (lawWith (ro Table.law) y.1.look T) (fun r => ind (r.1 = y.2)) = entry T y := by
  obtain ⟨k, w⟩ := y
  cases k <;> simp only [Key.look, cell, lawWith_call, entry, Key.get]
  all_goals
    generalize h : T _ = o
    cases o
    · rw [ro_none _ h, mean_map]; exact mean_word w
    · rw [ro_some _ h, mean_pure]; rfl
theorem entry_ro (y : Key p × Word) (z : Table R) (T : Cells R) : mean (ro Table.law z T) (fun r => entry r.2 y) ≤ entry T y := by
  rcases h : T z with _ | v; swap; · rw [ro_some _ h, mean_pure]
  rw [ro_none _ h, mean_map]
  obtain ⟨k, w⟩ := y
  cases k with
  | seed j n i =>
    by_cases e : Table.seed j n i = z
    · subst e; simp only [entry, Key.get, update_self, h, Option.elim]; exact (mean_word w).le
    · simp only [entry, Key.get, update_of_ne e, mean_const, le_refl]
  | mac x a j =>
    by_cases e : Table.mac x a j = z
    · subst e; simp only [entry, Key.get, update_self, h, Option.elim]; exact (mean_word w).le
    · simp only [entry, Key.get, update_of_ne e, mean_const, le_refl]
theorem risk_run {α : Type} (L : Log p) (c : OnCells R α) (T : Cells R) : mean (lawWith (ro Table.law) c T) (fun r => risk L r.2) ≤ risk L T := by
  refine mean_lawWith_le_potential (Ψ := risk L) (fun z T => ?_) c T
  induction L with
  | nil => simp [risk]
  | cons y L ih => simp only [risk, List.map_cons, List.sum_cons, mean_add] at ih ⊢; exact add_le_add (entry_ro y z T) ih
theorem anyTrue_le (L : Log p) (T : Cells R) : mean (lawWith (ro Table.law) (anyTrue L) T) (fun r => ind r.1) ≤ risk L T := by
  induction L generalizing T with
  | nil => simp [anyTrue, mean_lawWith_pure]
  | cons y L ih =>
    simp only [anyTrue, mean_lawWith_seq, mean_lawWith_pure, risk, List.map_cons, List.sum_cons]
    rw [← entry_look]
    refine le_trans (mean_mono _ fun r _ => ?_) ((mean_add _ (fun r => ind (r.1 = y.2)) fun r => risk L r.2).le.trans (add_le_add_right (risk_run L _ T) _))
    refine (mean_mono _ fun u _ => ind_or_le _ _).trans ?_
    rw [mean_add, mean_const]; exact add_le_add_right (ih _) _

/-- Hidden words are unread. -/
structure Unread (B : Rec p) (T : Cells R) : Prop where
  seed : ∀ j n i, B.left (j, n, i) = none → T (.seed j n i) = none
  mac : ∀ x a j, (a, x) ∉ B.sent → (j, x) ∉ B.tried → T (.mac x a j) = none
  size : ∀ t l e, B.left t = some (l, e) → #l.signers = p.T
def cost (p : Profile) : Post R → ℕ | .hash .. => 1 | .take .. => 1 | .test .. => p.T | _ => 0
theorem seedOn_left {B : Rec p} {l i e} (h : B.seedOn l i = some e) : B.left (i, l.coin.1.salt i, l.coin.2) = some (l, e) := by
  obtain ⟨y, a, b⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at b with c; cases b; subst c; exact a
theorem Unread.next {B : Rec p} {M : Coins p} {T T' : Cells R} {x : Post R} (h : Unread B T) (a : B.Allows C Cs x) (o : ∀ z, ¬ Reads M x z → T' z = T z) (r) :
    Unread (B.after Cs x r) T' := by
  cases x with
  | other z => exact ⟨fun j n i e => (o _ fun w => a (by cases w; trivial)).trans (h.seed j n i e),
      fun x b j e e' => (o _ fun w => a (by cases w; trivial)).trans (h.mac x b j e e'), h.size⟩
  | hash | draw => exact ⟨fun j n i e => (o _ (by simp [Reads])).trans (h.seed j n i e), fun x b j e e' => (o _ (by simp [Reads])).trans (h.mac x b j e e'), h.size⟩
  | macs b y => exact ⟨fun j n i e => (o _ (by simp [Reads])).trans (h.seed j n i e), fun x b j e e' =>
      (o _ fun ⟨_, w⟩ => by cases w; exact e (.inl rfl)).trans (h.mac x b j (fun w => e (.inr w)) e'), h.size⟩
  | take j y => exact ⟨fun j n i e => (o _ (by simp [Reads])).trans (h.seed j n i e), fun x b j e e' =>
      (o _ fun ⟨_, w⟩ => by cases w; exact e' (.inl rfl)).trans (h.mac x b j e fun w => e' (.inr w)), h.size⟩
  | list j l last =>
    refine ⟨fun j' n i e => ?_, fun x b j e e' => (o _ (by simp [Reads])).trans (h.mac x b j e e'), fun t l' e u => ?_⟩
    · simp only [Rec.after, update_apply] at e
      split_ifs at e with w
      exact (o _ (by rintro (⟨_, _, ⟨⟩⟩ | u); cases u; exact w rfl)).trans (h.seed j' n i e)
    · simp only [Rec.after, update_apply] at u
      split_ifs at u with w
      · cases u; exact a.2.1
      · exact h.size t l' e u
  | test =>
    have : Unread B T' := ⟨fun j n i e => (o _ (by simp [Reads])).trans (h.seed j n i e), fun x b j e e' => (o _ (by simp [Reads])).trans (h.mac x b j e e'), h.size⟩
    simp only [Rec.after]; split_ifs; exacts [⟨this.seed, this.mac, this.size⟩, this]
theorem wp_probing {B : Rec p} {M L} {T : Cells R} {x : Post R} (h : Unread B T) (a : B.Allows C Cs x) :
    Wp Table.law (probing C Cs x (B, M, L)) T fun r T' => r.2.1 = B.after Cs x r.1 ∧ Unread r.2.1 T' ∧
      ∃ N, r.2.2.2 = N ++ L ∧ N.length ≤ cost p x ∧ ∀ y ∈ N, y.1.get T' = none := by
  have plain : Wp Table.law (along C Cs x (B, M, L)) T fun r T' => r.2.1 = B.after Cs x r.1 ∧ Unread r.2.1 T' ∧
      ∃ N, r.2.2.2 = N ++ L ∧ N.length ≤ cost p x ∧ ∀ y ∈ N, y.1.get T' = none := by
    refine Wp.map (((only_mid False x M).wp T).mono fun r T' o => ⟨rfl, h.next a o.2 _, _, rfl, ?_, ?_⟩)
    · cases x <;> simp only [news, cost, List.length_nil, zero_le, le_refl]
      · split_ifs <;> simp
      · rw [List.length_map, length_toList, ← h.size _ _ _ (seedOn_left a.1)]; exact card_filter_le _ _
    · cases x <;> simp only [news, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
      · split_ifs with e; swap; · nofun
        rintro y hy; cases List.mem_singleton.1 hy
        exact (o.2 _ (by simp [Reads])).trans (h.seed _ _ _ e)
      · intro y hy
        obtain ⟨i, m, rfl⟩ := List.mem_map.1 hy
        exact (o.2 _ (by simp [Reads])).trans (h.seed _ _ _ (mem_filter.1 (mem_toList.1 m)).2)
  cases x
  case take j y mac ok =>
    simp only [probing]
    rcases u : (unsent C B j y).filter fun _ => decide (¬ ok) with _ | a₀
    · exact plain
    have m := mem_filter.1 (mem_of_min (Option.filter_eq_some_iff.1 u).1)
    have o : Only (fun z : Table R => ∃ a ≠ a₀, z = .mac y a j)
        (each p.N fun a => if a ≠ a₀ ∧ a ∈ y.helpers \ C ∧ p.self j ≠ some a then cell (R := R) (.mac y a j) else (pure 0 : OnCells R Word)) :=
      only_each fun a => by split_ifs with e; exacts [⟨⟨a, e.1, rfl⟩, fun _ => trivial⟩, trivial]
    refine Wp.map ((o.wp T).mono fun r T' w => ⟨rfl, h.next (M := M) a (fun z n => w.2 z fun ⟨b, _, e⟩ => n ⟨b, e⟩) False, [_], rfl, le_rfl, fun z hz => ?_⟩)
    cases List.mem_singleton.1 hz
    exact (w.2 _ fun ⟨b, ne, e⟩ => by cases e; exact ne rfl).trans (h.mac _ _ _ m.2.2 a.1)
  all_goals exact plain
theorem budget {n a b g u : ℕ} (K : ℕ) (ha : a ≤ g) (hb : b ≤ u) (h : n ≤ a + K * b) : n + (g - a + K * (u - b)) ≤ g + K * u := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_sub_cancel_left, mul_add]; omega
theorem guess_run {D : Prog (Post R) Post.Reply Prop} {B : Rec p} {M L} {T : Cells R} {g u} (f : Fair (Rec.Allows C Cs) (fun _ _ => True) (Rec.after Cs) D B)
    (c : Calls D g u) (h : Unread B T) : mean (lawWith (under (ro Table.law) (probing C Cs)) D ((B, M, L), T)) (fun r => risk r.2.1.2.2 r.2.2) ≤
      risk L T + (g + (p.T + 1) * u : ℕ) * (1 / 2 ^ 256) := by
  induction D generalizing B M L T g u with
  | ret a => simp only [lawWith, mean_pure]; exact le_self_add
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_le _ fun b hb => ih b (f b hb) ⟨c.1 b hb, c.2 b hb⟩ h
  | ask x k ih =>
    simp only [lawWith, mean_bind, under, mean_map]
    refine le_trans (mean_mono _ fun r hr => ?_) ((mean_add_const _ (fun r => risk L r.2) _).le.trans (add_le_add_left (risk_run L _ T) _))
    obtain ⟨a, b, N, e, len, new⟩ := wp_probing (M := M) (L := L) h f.1 r hr
    refine (ih r.1.1 (B := r.1.2.1) (M := r.1.2.2.1) (L := r.1.2.2.2) (a ▸ f.2 _ trivial) ⟨c.1.2 _, c.2.2 _⟩ b).trans ?_
    have : risk r.1.2.2.2 r.2 = N.length * (1 / 2 ^ 256) + risk L r.2 := by
      rw [e, risk, List.map_append, List.sum_append, List.map_congr_left (g := fun _ => 1 / 2 ^ 256) fun y hy => by rw [entry, new y hy]; rfl]
      simp [risk]
    rw [this, add_comm (_ * _), add_assoc, ← add_mul, ← Nat.cast_add]
    refine add_le_add_right (mul_le_mul_left (Nat.cast_le.2 (budget _ c.1.1 c.2.1 (len.trans ?_))) _) _
    cases x <;> simp [cost]
theorem guess_le {D : Prog (Post R) Post.Reply Prop} {g u} (f : Fair (Rec.Allows C Cs) (fun _ _ => True) (Rec.after Cs) D {}) (c : Calls D g u) :
    lazy Table.law (D.serve (probing C Cs) ({}, {}, []) >>= fun r => anyTrue r.2.2.2) (fun _ => none) True ≤ (g + (p.T + 1) * u : ℕ) * (1 / 2 ^ 256) := by
  rw [← mean_ind_true, mean_lazy, mean_lawWith_seq]
  refine (mean_mono _ fun r _ => anyTrue_le _ _).trans ?_
  rw [mean_lawWith_serve]
  simpa only [risk, List.map_nil, List.sum_nil, zero_add] using guess_run (M := {}) (L := []) f c ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, nofun⟩

end LargeFew.Wire.Coins'
