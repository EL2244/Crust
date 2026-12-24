import OutsideTables.Proof.Wire.Parts.Sends
import OutsideTables.Proof.Wire.Parts.Touch

/-! # Tokens and seeds are single values, and the messages for `y` and for the wraps are uniform -/
set_option synthInstance.maxSize 4096
noncomputable section
namespace OutsideTables.Wire.Parts
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur Sim coupled_seq coupled_maps)
open MoulinTables (Name Item Fp)
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)

/-! ## What the board keeps -/
/-- The item belongs to a batch for `S`. -/
def Has (jobs : Name → Option (Job R)) (S : Finset p.Holder) (y : Item) : Prop := ∃ J ∈ jobs (batch y), J.order.Has (batch y) y ∧ J.order.signers = S
def Inside : Label R → Prop | .list _ => True | .mask l i .. | .open l i .. | .answer l i .. | .respond l i .. => i < l.positions.length
def Good (jobs : Name → Option (Job R)) (l : Label R) : Prop :=
  Has jobs l.listing.signers (.coin l.listing.coin) ∧ (∀ y ∈ l.listing.items, Has jobs l.listing.signers y) ∧ Inside l
structure Inv (B : Board R) : Prop where
  jobs : ∀ b J, B.jobs b = some J → J.order.Fits ∧ J.Fine C
  who : ∀ l j, j ∈ B.who l → Good B.jobs l
/-- The jobs by the names of items. -/
def jobAt (jobs : Name → Option (Job R)) (n : Name) : Option (Job R) := if n.unpair.2 < p.most then jobs n.unpair.1 else none
variable {C Cs cap}
theorem good_of {B : Board R} (I : Inv C B) {j l} (h : B.Sends C j l) : Good B.jobs l := by
  have w {S y} (h : B.Holds C S y) : Has B.jobs S y := let ⟨J, a, b, c, _⟩ := h; ⟨J, a, b, c⟩
  cases l with
  | list l => exact ⟨w h.2.1, fun y hy => w (h.2.2.1 y hy), trivial⟩
  | mask l i π => exact ⟨(I.who _ _ h.1).1, (I.who _ _ h.1).2.1, h.2.1⟩
  | «open» l i π v => exact I.who (.mask l i π) _ h.1
  | answer l i π v e => exact I.who (.open l i π v) _ h.1
  | respond l i π v => obtain ⟨e, h⟩ := h; exact I.who (.answer l i π v e) _ h
theorem Has.job {B : Board R} (I : Inv C B) {S y} (h : Has B.jobs S y) :
    ∃ J, B.jobs (named y).unpair.1 = some J ∧ jobAt B.jobs (named y) = some J ∧ J.order.signers = S ∧ J.Fine C := by
  obtain ⟨J, a, b, c⟩ := h
  have f := (I.jobs _ J a).1
  refine ⟨J, a, (if_pos (b.2.trans_le ?_)).trans a, c, (I.jobs _ J a).2⟩
  cases y
  exacts [f.2.1, f.2.2.1, f.2.2.2]
theorem attempt_mem {l : Listing p} {i : ℕ} (h : i < l.positions.length) : Item.attempt (l.at i).attempt ∈ l.items :=
  List.mem_flatMap.2 ⟨l.positions[i], List.getElem_mem h, by simp [Listing.at, List.getElem?_eq_getElem h]⟩

/-! ## One step on drawn cells -/
variable {g : Fn R}
abbrev Drawn (T : Cells R) (z : Cell R) : Prop := Late z → T z ≠ none
theorem drawn_shared {α : Type} {T : Cells R} {q : Work R α} (h : Only (¬ Late ·) q) : Only (Drawn T) q := only_mono (fun _ a b => (a b).elim) h
theorem lay_shared (T : Cells R) (c : Cell R) (h : ¬ Late c) : lay Late g T c = g c := if_neg h
theorem step {α : Type} {q q' : Work R α} {T T' : Cells R} {P : α → Prop} (h : Only (Drawn T) q) (h' : Only (Drawn T') q')
    (e : fixed (lay Late g T) q = fixed (lay Late g T') q') (l : Leaves P q) :
    Coupled (fun r r' => r.1 = r'.1 ∧ P r.1 ∧ r.2 = T ∧ r'.2 = T') 1 0 (lawWith (host g) q T) (lawWith (host g) q' T') := by
  rw [mixed_drawn _ _ g T h, mixed_drawn _ _ g T' h', ← e]
  exact coupled_maps _ fun a ha => ⟨rfl, leaves_fixed _ l a ha, rfl, rfl⟩
theorem shared_read (M : Notes R) (z : Oracle R) : Only (¬ Late ·) (M.read z : Work R _) := by
  unfold Notes.read
  cases M.set z
  exacts [only_call id, trivial]
theorem only_handBy {P : Cell R → Prop} (hP : ∀ c, ¬ Late c → P c) {gift commit a b x} {B : Board R} (hg : ∀ i : Fin p.most, Only P (gift (nameOf b i)))
    (hc : ∀ i : Fin p.most, Only P (commit (nameOf b i))) : Only P (handBy C Cs gift (fun t => rowsOf (.kits b t) a) commit a b x B) :=
  only_bind (only_each fun i => only_ite (fun _ => only_bind (hg i) fun _ => only_bind (only_sample _) fun _ => trivial) fun _ => trivial) fun _ =>
    only_bind (only_each fun _ => only_ite (fun _ => only_mono hP (shared_rows ..)) fun _ => trivial) fun _ =>
      only_bind (only_each fun i => only_ite (fun _ => hc i) fun _ => trivial) fun _ =>
        only_bind (only_each fun _ => only_ite (fun _ => only_call (hP _ id)) fun _ => trivial) fun _ => trivial
theorem leaves_handBy {gift kits commit a b x} (B : Board R) :
    Leaves (fun r => r.2.jobs = B.jobs ∧ r.2.who = B.who) (handBy C Cs gift kits commit a b x B) :=
  leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => ⟨rfl, rfl⟩

variable (C Cs) in
/-- The form with rows, where List reads the streams of its coin alone. -/
def cleanForm : Form R := { rowForm C Cs with send := sendBy Cs (cleanTotal C Cs) }
theorem hand_step (ok : p.Ok) {a : p.Helper} (ha : a ∉ C) {b : Name} {J : Job R} {B : Board R} (hJ : B.jobs b = some J) {T T' : Cells R}
    (h : Both C Cs g (jobAt B.jobs) T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ (r.1.2.jobs = B.jobs ∧ r.1.2.who = B.who) ∧ r.2 = T ∧ r'.2 = T') 1 0
      (lawWith (host g) ((cleanForm C Cs).hand a b J B) T) (lawWith (host g) ((partForm C Cs).hand a b J B) T') := by
  have k (i : Fin p.most) := At.laid (show At C Cs g (nameOf b i) T T' (some J) by simpa [jobAt, hJ] using h (nameOf b i))
  have e := hand_eq C Cs (lay_shared T) (lay_shared T') ok ha b J B hJ fun i => (k i).2.2
  simp only [cleanForm, rowForm, partForm, partHand] at e ⊢
  refine step (only_handBy (fun _ a b => (a b).elim) (fun i => ?_) fun i => ?_) (only_handBy (fun _ a b => (a b).elim) (fun i => ?_) fun i => ?_)
    e (leaves_handBy B)
  · refine only_bind ?_ fun _ => only_bind (drawn_shared (shared_rows ..)) fun _ => trivial
    by_cases e : Keeps (nameOf b i) a <;> simp only [gift, if_pos, if_neg, e, not_false_eq_true]
    · exact ⟨False.elim, fun _ => ⟨fun _ => (k i).1.1, fun _ => ⟨fun _ => (k i).1.2.1, fun _ => ⟨False.elim, fun _ => ⟨False.elim, fun _ =>
        ⟨False.elim, fun _ => ⟨False.elim, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩
    · exact ⟨False.elim, fun _ => ⟨fun _ => (k i).1.1, fun _ => ⟨fun _ => (k i).1.2.1, fun _ => trivial⟩⟩⟩
  · unfold sealing
    split_ifs
    exacts [⟨fun _ => (k i).1.2.2, fun _ => ⟨False.elim, fun _ => trivial⟩⟩, trivial]
  · exact only_bind (drawn_shared (shared_rows ..)) fun _ => only_bind (only_call fun _ => (k i).2.1.2.1) fun _ => only_ite
      (fun _ => ⟨fun _ => (k i).2.1.1, fun _ => ⟨False.elim, fun _ => ⟨False.elim, fun _ => trivial⟩⟩⟩) fun _ => trivial
  · exact only_ite (fun _ => ⟨fun _ => (k i).2.1.2.2, fun _ => ⟨False.elim, fun _ => trivial⟩⟩) fun _ => trivial
theorem totals (ok : p.Ok) {B : Board R} (I : Inv C B) {l : Label R} (G : Good B.jobs l) {T T' : Cells R} (h : Both C Cs g (jobAt B.jobs) T T') (u) :
    Only (Drawn T) (cleanTotal C Cs l u B) ∧ Only (Drawn T') (partTotal C l u B) ∧
      fixed (lay Late g T) (cleanTotal C Cs l u B) = fixed (lay Late g T') (partTotal C l u B) := by
  obtain ⟨Jc, -, c₁, c₂, -⟩ := G.1.job I
  have c := At.laid (c₁ ▸ h l.listing.coin)
  have other (i) (hi : i < l.listing.positions.length) (hp : l.position = l.listing.at i) : ∃ J, B.jobs (l.listing.at i).attempt.unpair.1 = some J ∧
      J.order.signers = l.listing.signers ∧ J.Fine C ∧ Only (Drawn T) (rowTotal C Cs l u B) ∧
      (T' (ofHidden (.tokens (l.listing.at i).attempt)) ≠ none ∧ T' (.inr (.gifts (l.listing.at i).attempt)) ≠ none) ∧
      Linked C Cs g J (l.listing.at i).attempt (leftOf (lay Late g T) (l.listing.at i).attempt) (rightOf (lay Late g T') (l.listing.at i).attempt) := by
    obtain ⟨J, a₀, a₁, a₂, a₃⟩ := (G.2.1 _ (attempt_mem hi)).job I
    have a := At.laid (a₁ ▸ h (l.listing.at i).attempt)
    exact ⟨J, a₀, a₂, a₃, ⟨False.elim, fun _ => ⟨False.elim, fun _ => ⟨fun _ => hp ▸ a.1.2.1, fun _ => ⟨fun _ => c.1.2.2, fun _ =>
      only_bind (q := rest C B.desk l) (drawn_shared (shared_rest ..)) fun _ => trivial⟩⟩⟩⟩, ⟨a.2.1.1, a.2.1.2.1⟩, a.2.2⟩
  have rest' {α : Type} (l : Label R) (f : l.Msg → α) : Only (Drawn T') (rest C B.desk l >>= fun r => (pure (f r) : Work R α)) :=
    only_bind (drawn_shared (shared_rest ..)) fun _ => trivial
  cases l with
  | list l => exact ⟨only_map _ (only_call fun _ => c.1.2.2), only_map _ (only_call fun _ => c.2.1.2.2), list_eq C Cs l u B c₂ c.2.2⟩
  | mask l i π =>
    obtain ⟨J, -, -, -, a, t, -⟩ := other i G.2.2 rfl
    exact ⟨a, ⟨False.elim, fun _ => ⟨False.elim, fun _ => ⟨fun _ => t.1, fun _ => rest' _ _⟩⟩⟩,
      plain_eq C Cs (lay_shared T) (lay_shared T') _ (.inl ⟨_, _, _, rfl⟩) u B⟩
  | «open» l i π v =>
    obtain ⟨J, -, -, -, a, t, -⟩ := other i G.2.2 rfl
    exact ⟨a, ⟨False.elim, fun _ => ⟨False.elim, fun _ => ⟨fun _ => t.1, fun _ => rest' _ _⟩⟩⟩,
      plain_eq C Cs (lay_shared T) (lay_shared T') _ (.inr ⟨_, _, _, _, rfl⟩) u B⟩
  | answer l i π v y =>
    obtain ⟨J, j, s, -, a, t, k⟩ := other i G.2.2 rfl
    refine ⟨a, ⟨False.elim, fun _ => ⟨False.elim, fun _ => ⟨fun _ => t.1, fun _ => only_bind (q := B.wraps C (l.at i).attempt) ?_ fun _ => rest' _ _⟩⟩⟩,
      answer_eq C Cs (lay_shared T) (lay_shared T') j s k π v y u⟩
    exact ⟨fun _ => t.1, fun _ => ⟨fun _ => t.2, fun _ => only_each fun _ => only_ite (fun _ => trivial) fun _ => only_map _ (only_call False.elim)⟩⟩
  | respond l i π v =>
    obtain ⟨J, j, s, f, a, t, k⟩ := other i G.2.2 rfl
    exact ⟨a, ⟨fun _ => t.1, fun _ => ⟨fun _ => t.2, fun _ => only_bind (q := rest C B.desk (.respond l i π v)) (drawn_shared (shared_rest ..)) fun _ =>
        only_bind (only_each fun _ => only_ite (fun _ => trivial) fun _ => only_call False.elim) fun _ => trivial⟩⟩,
      respond_eq C Cs (lay_shared T) (lay_shared T') j s k ok f π v u⟩
theorem send_step (ok : p.Ok) {B : Board R} (I : Inv C B) {j : p.Holder} {l : Label R} (G : Good B.jobs l) {T T' : Cells R}
    (h : Both C Cs g (jobAt B.jobs) T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ (r.1.2 = B ∨ ∃ m, r.1.2 = B.note j l m) ∧ r.2 = T ∧ r'.2 = T') 1 0
      (lawWith (host g) (sendBy Cs (cleanTotal C Cs) j l B) T) (lawWith (host g) (sendBy Cs (partTotal C) j l B) T') := by
  have o {P} {t : (l : Label R) → l.Msg → Board R → Work R l.Msg} (ht : ∀ u, Only P (t l u B)) : Only P (sendBy Cs t j l B) :=
    only_ite (fun _ => trivial) fun _ => only_bind (only_sample _) fun u =>
      only_ite (fun _ => only_bind (only_map _ (ht u)) fun _ => trivial) fun _ => trivial
  refine step (P := fun r => r.2 = B ∨ ∃ m, r.2 = B.note j l m) (o fun u => (totals ok I G h u).1) (o fun u => (totals ok I G h u).2.1) ?_ ?_
  · simp only [sendBy]
    split_ifs
    · rfl
    · simp only [fixed_bind, fixed_map, fixed_sample, fixed_pure, (totals ok I G h _).2.2]
    · rfl
  · simp only [sendBy]
    split_ifs
    exacts [.inl rfl, leaves_bind _ fun _ => leaves_bind _ fun _ => Or.inr ⟨_, rfl⟩, fun _ => Or.inr ⟨_, rfl⟩]

/-! ## The two boards with early reads -/
variable (C Cs cap) in
/-- The first hand-off on a name reads all cells under it. -/
def early (t : Name → Work R Unit) (F : Form R) : Host R := fun x B => (match x with
  | .hand a b J => if B.jobs b = none ∧ B.Allows C Cs cap (.hand a b J) then touchAll t b p.most else pure ()
  | _ => pure ()) >>= fun _ => board C Cs cap F x B
variable (C Cs g) in
def Rel (s t : Board R × Cells R) : Prop := s.1 = t.1 ∧ Inv C s.1 ∧ Both C Cs g (jobAt s.1.jobs) s.2 t.2
theorem inv_job {B : Board R} (I : Inv C B) {a b J} (h : B.Allows C Cs cap (.hand a b J)) : Inv C (B.withJob b J) ∧ (B.withJob b J).jobs b = some J := by
  unfold Board.withJob
  split_ifs with e
  · have m {S y} (h : Has B.jobs S y) : Has (update B.jobs b (some J)) S y :=
      let ⟨K, a, b, c⟩ := h; ⟨K, (update_of_ne (fun d => by simp [d, e] at a) ..).trans a, b, c⟩
    refine ⟨⟨fun c K hK => ?_, fun l j hj => let G := I.who l j hj; ⟨m G.1, fun y hy => m (G.2.1 y hy), G.2.2⟩⟩, update_self ..⟩
    by_cases d : c = b
    · subst d
      obtain rfl : J = K := by simpa using hK
      exact ⟨h.2.2.1, h.2.2.2.2.1⟩
    · exact I.jobs c K ((update_of_ne d ..).symm.trans hK)
  · exact ⟨I, h.2.2.2.2.2.resolve_right fun d => e d.1⟩
theorem sim (ok : p.Ok) (hC : #C ≤ p.h) (few : #Cs < p.T) :
    Sim (Rel C Cs g) (under (host g) (early C Cs cap touchL (cleanForm C Cs))) (under (host g) (early C Cs cap touchR (partForm C Cs))) := by
  rintro x ⟨B, T⟩ ⟨_, T'⟩ ⟨rfl, I, h⟩
  dsimp only at I h
  refine Coupled.map ?_
  have shared {q : Work R (x.Reply × Board R)} (o : Only (¬ Late ·) q) (l : Leaves (fun r => r.2.jobs = B.jobs ∧ r.2.who = B.who) q) :
      Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Rel C Cs g (r.1.2, r.2) (r'.1.2, r'.2)) 1 0 (lawWith (host g) q T) (lawWith (host g) q T') :=
    (step (drawn_shared o) (drawn_shared o) (same (lay_shared T) (lay_shared T') o) l).mono (by
      rintro ⟨r, _⟩ ⟨_, _⟩ ⟨rfl, ⟨a, b⟩, rfl, rfl⟩
      exact ⟨rfl, rfl, ⟨a ▸ I.jobs, by rw [a, b]; exact I.who⟩, by rw [a]; exact h⟩) le_rfl le_rfl
  by_cases al : B.Allows C Cs cap x
  swap
  · cases x <;> simp only [early, board, if_neg al, al, and_false, if_false, pure_bind] <;> exact Coupled.pure ⟨by trivial, rfl, I, h⟩
  cases x with
  | hand a b J =>
    obtain ⟨I', hJ⟩ := inv_job I al
    have pre : Coupled (fun r r' => Both C Cs g (jobAt (B.withJob b J).jobs) r.2 r'.2) 1 0
        (lawWith (host g) (if B.jobs b = none ∧ B.Allows C Cs cap (.hand a b J) then touchAll touchL b p.most else pure ()) T)
        (lawWith (host g) (if B.jobs b = none ∧ B.Allows C Cs cap (.hand a b J) then touchAll touchR b p.most else pure ()) T') := by
      by_cases e : B.jobs b = none
      · rw [if_pos ⟨e, al⟩, if_pos ⟨e, al⟩]
        refine (touch_all ok hC few al.2.2.1 (fun i => by simp [jobAt, e]) h p.most).mono (fun _ _ h => ?_) le_rfl le_rfl
        convert h using 1
        funext n
        by_cases d : n.unpair.1 = b <;> by_cases d' : n.unpair.2 < p.most <;> simp [jobAt, upTo, Board.withJob, e, d, d']
      · rw [if_neg fun d => e d.1, if_neg fun d => e d.1, Board.withJob, if_neg e]; exact Coupled.pure h
    simp only [early, board, if_pos al, lawWith_seq, map_eq_pure_bind]
    refine coupled_seq pre fun r r' h => coupled_seq (hand_step ok al.1 hJ h) ?_
    rintro ⟨r, _⟩ ⟨_, _⟩ ⟨rfl, ⟨a, b⟩, rfl, rfl⟩
    exact Coupled.pure ⟨rfl, rfl, ⟨a ▸ I'.jobs, by dsimp only; rw [a, b]; exact I'.who⟩, by dsimp only; rw [a]; exact h⟩
  | send j l =>
    simp only [early, board, if_pos al, pure_bind]
    refine (send_step ok I (good_of I al.2) h).mono ?_ le_rfl le_rfl
    rintro ⟨⟨m, B'⟩, _⟩ ⟨_, _⟩ ⟨rfl, rfl | ⟨m', rfl⟩, rfl, rfl⟩
    · exact ⟨rfl, rfl, I, h⟩
    · refine ⟨rfl, rfl, ⟨I.jobs, fun l' i hi => ?_⟩, h⟩
      by_cases e : l' = l
      · subst e; exact good_of I al.2
      · exact I.who l' i (by simpa [Board.note, update_of_ne e] using hi)
  | oracle z =>
    simp only [early, board, if_pos al, pure_bind]
    exact shared (only_map _ (shared_read ..)) (leaves_bind _ fun _ => ⟨rfl, by cases z <;> rfl⟩)
  | mac b a j s => simp only [early, board, if_pos al, pure_bind]; exact shared (only_map _ (only_call id)) fun _ => ⟨rfl, rfl⟩
  | key K => simp only [early, board, if_pos al, pure_bind]; exact Coupled.pure ⟨trivial, rfl, ⟨I.jobs, I.who⟩, h⟩
  | enrol a S => simp only [early, board, if_pos al, pure_bind]; exact shared (only_map _ (shared_rows ..)) fun _ => ⟨rfl, rfl⟩
  | seeds j l e =>
    have w (c : p.Place → Long) (L : List p.Place) (M : Notes R) :
        (L.foldl (fun M t => M.hear (.commit l.coin (p.keeper (.coin l.coin) t) (e t)) (c t)) M).who = M.who := by
      induction L generalizing M with
      | nil => rfl
      | cons t L ih => exact ih _
    simp only [early, board, if_pos al, pure_bind, Notes.reads, Functor.map_map]
    exact shared (only_map _ (only_each fun _ => shared_read ..)) (leaves_bind _ fun _ => ⟨rfl, w ..⟩)
  | «show» j l i b κ c =>
    simp only [early, board, if_pos al, pure_bind]
    exact shared (only_map _ (only_each fun _ => shared_read ..)) (leaves_bind _ fun _ => ⟨rfl, rfl⟩)

instance (c : Cell R) : Countable (c.Val R) := by
  rcases c with (z | z) | z
  · cases z <;> exact Finite.to_countable
  · rcases z with (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> exact Finite.to_countable
  · rcases z with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> exact Finite.to_countable
theorem blur_clean (x : Post R) (B : Board R) : Blur (Cell.law R) (board C Cs cap (rowForm C Cs) x B) (board C Cs cap (cleanForm C Cs) x B) := by
  cases x
  case send j l =>
    simp only [board, row_send, cleanForm, sendBy]
    split_ifs
    any_goals exact Blur.refl _
    exact Blur.right _ fun u => Blur.left (Blur.left (blur_total C Cs l u B) _) _
  all_goals exact Blur.refl _
theorem odds_blur {h h' : Host R} (e : ∀ x B, Blur (Cell.law R) (h x B) (h' x B)) (E : Caller R Prop) : odds h E = odds h' E :=
  congrArg (fun l : PMF Prop => (l True).toReal) (Blur.serve e E {} _ (fun r => pure r.1) _)

theorem stepParts : StepParts := fun p R C C' Cs cap ε ε' E g u fine _ => by
  rw [add_zero, odds_blur (h' := early C Cs cap touchL (cleanForm C Cs)) fun x B => (blur_clean x B).trans (Blur.drop _ _).symm,
    odds_blur (h := board C Cs cap (partForm C Cs)) (h' := early C Cs cap touchR (partForm C Cs)) fun x B => (Blur.drop _ _).symm]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_of_mixed _ Late _ _ fun g => ?_)
  rw [mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  exact (sim fine.ok (fine.card ▸ card_le_card fine.sub) fine.few).under
    ⟨rfl, ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩, fun n => by simp [jobAt, At, heldL, heldR]⟩ _ E ind ind_le_one

end OutsideTables.Wire.Parts
