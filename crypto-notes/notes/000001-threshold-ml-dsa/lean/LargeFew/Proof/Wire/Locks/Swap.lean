import LargeFew.Proof.Wire.Locks.Late

/-! # The streams of bodies and tags in cells of their own, until a guess at a shut key holds -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_seq coupled_maps coupled_binds)
open MoulinCores.Wire.Locks (Reads)
open LargeTables.Wire.Thin (reads_each reads_ite reads_via reads_foldlM)
open MoulinCores.Wire.Pads (ro_eq)
open LargeFew.Wire.Sum (Rec Post)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Signer} {k : ℕ} (g : (c : Cell R) → c.Val) {α : Type}

/-- The cells that are no stream of a body, no tag and no cell in their place. -/
def Base : Cell R → Prop | .table (.hash (.body ..)) | .table (.hash (.tell ..)) | .spot _ => False | _ => True
structure Swapped (T K : Cells R) : Prop where
  base : ∀ c, Base c → T c = K c
  body : ∀ v i j c, T (hashAt (.body v i j c)) = if c = trueChain g v i j then K (.spot (.body v i j)) else K (hashAt (.body v i j c))
  tell : ∀ v i j c, T (hashAt (.tell v i j c)) = if c = sig g v i j true then K (.spot (.tell v i j)) else K (hashAt (.tell v i j c))
variable {g} {T K : Cells R} {v : View p} {i : ℕ} {j : p.Signer}
/-- Code that reads cells on which two tables agree. -/
theorem mix_same {A : Cell R → Prop} {q : OnC R α} (h : Reads A q) (e : ∀ c, A c → T c = K c) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ c, A c → r.2 c = r'.2 c) ∧ ∀ c, ¬ A c → r.2 c = T c ∧ r'.2 c = K c) 1 0 (law g q T) (law g q K) := by
  induction q generalizing T K with
  | ret a => exact Coupled.pure ⟨rfl, e, fun _ _ => ⟨rfl, rfl⟩⟩
  | draw l f ih => exact coupled_binds l fun b _ => ih b (h b) e
  | ask z f ih =>
    refine coupled_seq (Rel := fun r r' => r.1 = r'.1 ∧ (∀ y, A y → r.2 y = r'.2 y) ∧ ∀ y, ¬ A y → r.2 y = T y ∧ r'.2 y = K y) ?_ ?_
    · by_cases s : Soft z
      · rw [mix_soft s, mix_soft s, ro_eq, ro_eq, e z h.1]
        refine coupled_maps _ fun v _ => ⟨rfl, fun y hy => ?_, fun y hy => have n : y ≠ z := fun c => hy (c ▸ h.1); ⟨update_of_ne n .., update_of_ne n ..⟩⟩
        by_cases c : y = z
        · subst c; simp
        · simp [update_of_ne c, e y hy]
      · rw [mix_hard s, mix_hard s]; exact Coupled.pure ⟨rfl, e, fun _ _ => ⟨rfl, rfl⟩⟩
    · rintro ⟨v, U⟩ ⟨v', U'⟩ ⟨rfl, b, c⟩
      exact (ih v (h.2 v) b).mono (fun r r' k => ⟨k.1, k.2.1, fun y hy => ⟨(k.2.2 y hy).1.trans (c y hy).1, (k.2.2 y hy).2.trans (c y hy).2⟩⟩) le_rfl le_rfl
theorem Swapped.run (h : Swapped g T K) {q : OnC R α} (r : Reads Base q) : Coupled (fun a b => a.1 = b.1 ∧ Swapped g a.2 b.2) 1 0 (law g q T) (law g q K) :=
  (mix_same r h.base).mono (fun a b ⟨e, x, y⟩ => ⟨e, x, fun v i j c => by rw [(y (hashAt (.body ..)) id).1, (y (hashAt (.body ..)) id).2, (y (.spot _) id).2, h.body],
    fun v i j c => by rw [(y (hashAt (.tell ..)) id).1, (y (hashAt (.tell ..)) id).2, (y (.spot _) id).2, h.tell]⟩) le_rfl le_rfl
/-- A write at a cell of the first table, and at the cell that stands for it. -/
theorem Swapped.write (h : Swapped g T K) {c c' : Cell R} {y y'} (nb : ¬ Base c) (nb' : ¬ Base c')
    (body : ∀ v i j x, (c = hashAt (.body v i j x) ↔ c' = if x = trueChain g v i j then .spot (.body v i j) else hashAt (.body v i j x)) ∧
      (c = hashAt (.body v i j x) → HEq y y'))
    (tell : ∀ v i j x, (c = hashAt (.tell v i j x) ↔ c' = if x = sig g v i j true then .spot (.tell v i j) else hashAt (.tell v i j x)) ∧
      (c = hashAt (.tell v i j x) → HEq y y')) : Swapped g (update T c y) (update K c' y') := by
  refine ⟨fun d b => by rw [update_of_ne (by rintro rfl; exact nb b), update_of_ne (by rintro rfl; exact nb' b), h.base d b], fun v i j x => ?_, fun v i j x => ?_⟩
  · obtain ⟨a, b⟩ := body v i j x
    by_cases q : c = hashAt (.body v i j x)
    · have := a.1 q
      subst q; split_ifs at this ⊢ <;> subst this <;> rw [update_self, update_self, eq_of_heq (b rfl)]
    · rw [update_of_ne (Ne.symm q), h.body]
      split_ifs at a ⊢ <;> rw [update_of_ne fun z => q (a.2 z.symm)]
  · obtain ⟨a, b⟩ := tell v i j x
    by_cases q : c = hashAt (.tell v i j x)
    · have := a.1 q
      subst q; split_ifs at this ⊢ <;> subst this <;> rw [update_self, update_self, eq_of_heq (b rfl)]
    · rw [update_of_ne (Ne.symm q), h.tell]
      split_ifs at a ⊢ <;> rw [update_of_ne fun z => q (a.2 z.symm)]
theorem Swapped.body_spot (h : Swapped g T K) : Coupled (fun a b => a.1 = b.1 ∧ Swapped g a.2 b.2) 1 0
    (ro Cell.law (hashAt (.body v i j (trueChain g v i j))) T) (ro Cell.law (.spot (.body v i j)) K) := by
  rw [ro_eq, ro_eq, h.body, if_pos rfl]
  refine coupled_maps _ fun y _ => ⟨rfl, h.write id id (fun v' i' j' x => ⟨?_, fun _ => .rfl⟩) fun v' i' j' x => ⟨?_, nofun⟩⟩
  · split_ifs with q
    · subst q; exact ⟨fun e => by cases e; rfl, fun e => by cases e; rfl⟩
    · exact ⟨fun e => by cases e; exact (q rfl).elim, nofun⟩
  · split_ifs <;> exact ⟨nofun, nofun⟩
theorem Swapped.tell_spot (h : Swapped g T K) : Coupled (fun a b => a.1 = b.1 ∧ Swapped g a.2 b.2) 1 0
    (ro Cell.law (hashAt (.tell v i j (sig g v i j true))) T) (ro Cell.law (.spot (.tell v i j)) K) := by
  rw [ro_eq, ro_eq, h.tell, if_pos rfl]
  refine coupled_maps _ fun y _ => ⟨rfl, h.write id id (fun v' i' j' x => ⟨?_, nofun⟩) fun v' i' j' x => ⟨?_, fun _ => .rfl⟩⟩
  · split_ifs <;> exact ⟨nofun, nofun⟩
  · split_ifs with q
    · subst q; exact ⟨fun e => by cases e; rfl, fun e => by cases e; rfl⟩
    · exact ⟨fun e => by cases e; exact (q rfl).elim, nofun⟩
theorem reads_readH {A : Cell R → Prop} (M : Sums R) {z : Hash R} (h : A (hashAt z)) : Reads A (readH M z) := by
  cases z with
  | lock v i j c => refine reads_onC ?_; unfold Sums.read; cases M.set (v, i, j, c); exacts [⟨h, fun _ => trivial⟩, trivial]
  | _ => exact ⟨h, fun _ => trivial⟩
theorem Swapped.apart (h : Swapped g T K) (M : Sums R) {z : Hash R} (n : ¬ Real g z) :
    Coupled (fun a b => a.1 = b.1 ∧ Swapped g a.2 b.2) 1 0 (law g (readH M z) T) (law g (readH M z) K) := by
  cases z with
  | commit | lock => exact h.run (reads_readH M trivial)
  | body v i j c =>
    refine coupled_congr (law_soft trivial) (law_soft trivial) ?_
    rw [ro_eq, ro_eq, h.body, if_neg (show ¬ c = _ from n)]
    refine coupled_maps _ fun y _ => ⟨rfl, h.write id id (fun v' i' j' x => ⟨?_, fun _ => .rfl⟩) fun v' i' j' x => ⟨?_, nofun⟩⟩
    · split_ifs with q
      · exact ⟨fun e => by cases e; exact (n q).elim, nofun⟩
      · rfl
    · split_ifs <;> exact ⟨nofun, nofun⟩
  | tell v i j c =>
    refine coupled_congr (law_soft trivial) (law_soft trivial) ?_
    rw [ro_eq, ro_eq, h.tell, if_neg (show ¬ c = _ from n)]
    refine coupled_maps _ fun y _ => ⟨rfl, h.write id id (fun v' i' j' x => ⟨?_, nofun⟩) fun v' i' j' x => ⟨?_, fun _ => .rfl⟩⟩
    · split_ifs <;> exact ⟨nofun, nofun⟩
    · split_ifs with q
      · exact ⟨fun e => by cases e; exact (n q).elim, nofun⟩
      · rfl
theorem law_check (q : Guess R) : law g (q.check fun _ => none) T = .pure (q.Holds g, T) := by
  cases q with
  | xi v l c => exact law_hard_seq (.table (.xi v l)) id _
  | sigma v i l b c => exact law_hard_seq (.table (.sigma v i l b)) id _
theorem law_all (l : List (Guess R)) : law g (allTrue l) T = .pure (∀ q ∈ l, q.Holds g, T) := by
  induction l with
  | nil => simp [allTrue, law]
  | cons q l ih => rw [allTrue, law_seq, law_check, PMF.pure_bind, law_seq, ih, PMF.pure_bind, List.forall_mem_cons]; rfl
theorem law_any (l : List (Guess R)) : law g (anyTrue (fun _ => none) l) T = .pure (Bad g l, T) := by
  induction l with
  | nil => simp [anyTrue, law, Bad]
  | cons q l ih => rw [anyTrue, law_seq, law_check, PMF.pure_bind, law_seq, ih, PMF.pure_bind, Bad, Bad, List.exists_mem_cons_iff]; rfl

/-- The cells that the last message reads. -/
theorem reads_close {A : Cell R → Prop} {mid : Mid R} {sh : Shares R} {d : Shown} {y} (M : Sums R) (rows : A (.table (.rows v.list.coin.1)))
    (hm : ∀ N, Reads A (mid N v)) (hs : ∀ (i : Fin 16) Z, (d.2 i).join ≠ none → Reads A (sh v i j Z))
    (keys : ∀ (i : Fin 16) z, d.2 i = some z → ∀ o ∈ honest Cs v, A (.table (.sigma v i o z.isSome))) (ahead : ∀ i o, A (.table (.ahead v i o))) :
    Reads A (closeBy C Cs mid sh M y j v d) := by
  refine Reads.bind (p := onC (front C M y _ v)) ⟨rows, fun _ _ _ => trivial⟩ fun f => (hm _).bind fun _ =>
    Reads.bind (p := sample _) (fun _ => trivial) fun _ => Reads.bind (p := sample _) (fun _ => trivial) fun u =>
    Reads.bind (p := onC (shownKeys Cs f.2 v d u)) (reads_onC (reads_each fun i => ?_)) fun _ => Reads.bind (reads_foldlM (fun N i => ?_) _ _) fun _ => trivial
  · rcases e : d.2 i with _ | z
    · trivial
    · rw [Option.filter]; split_ifs
      swap; · trivial
      refine reads_each fun o => Reads.map _ ?_
      split_ifs with m
      exacts [⟨keys i z e o m, fun _ => trivial⟩, trivial]
  · rcases e : (d.2 i).join with _ | Z
    · trivial
    refine (hs i _ (by rw [e]; nofun)).bind fun z => reads_onC ?_
    have key : ∀ o ∈ (honest Cs v).toList, A (.table (.sigma v i o true)) := fun o m => keys i (some Z) (Option.join_eq_some_iff.1 e) o (mem_toList.1 m)
    unfold setLocks
    generalize (honest Cs v).toList = L at key
    induction L generalizing N with
    | nil => trivial
    | cons o L ih => exact ⟨key o List.mem_cons_self, fun _ => ⟨ahead i o, fun _ => ih _ fun o m => key o (List.mem_cons_of_mem _ m)⟩⟩
theorem swap_bodies (h : Swapped g T K) : Coupled (fun a b => a.1 = b.1 ∧ Swapped g a.2 b.2) 1 0 (law g (bodiesBy ownTrue v j) T) (law g (bodiesBy ownSpot v j) K) := by
  simp only [bodiesBy, law_seq]
  refine coupled_seq (coupled_each (fun _ => Swapped g) (fun _ => Eq) (fun i T₁ T₂ t => ?_) h) fun r r' ⟨e, t⟩ => Coupled.pure ⟨by rw [funext e], t⟩
  split_ifs
  swap; · exact Coupled.pure ⟨rfl, t⟩
  rw [← law, ← law, law_seq, law_seq, law_tell, ownSpot, law_soft (c := .spot _) trivial]
  refine coupled_seq t.tell_spot ?_
  rintro ⟨tag, T₃⟩ ⟨_, T₄⟩ ⟨rfl, t'⟩
  rw [law_map, law_map, law_body, ownSpot, law_soft (c := .spot _) trivial]
  exact Coupled.map (t'.body_spot.mono (fun r r' ⟨e, t⟩ => ⟨by rw [e], t⟩) le_rfl le_rfl)
variable (C Cs) in
abbrev secondBoard := board (R := R) C Cs true (midKeys Cs) (byStreams C Cs)
theorem swap_step (x : Post R) (s : St R) (h : Swapped g T K) :
    Coupled (fun r r' => Bad g r'.1.2.log ∨ r.1 = r'.1 ∧ Swapped g r.2 r'.2) 1 0 (law g (lateBoard C Cs x s) T) (law g (secondBoard C Cs x s) K) := by
  have run {β : Type} {q : OnC R (β × St R)} (r : Reads Base q) :
      Coupled (fun r r' => Bad g r'.1.2.log ∨ r.1 = r'.1 ∧ Swapped g r.2 r'.2) 1 0 (law g q T) (law g q K) := (h.run r).mono (fun _ _ => .inr) le_rfl le_rfl
  cases x with
  | other z =>
    refine run (Reads.map _ ?_)
    split_ifs with m
    · exact ⟨by rcases z with (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact m.elim | trivial, fun _ => trivial⟩
    · exact fun _ => trivial
  | hand => exact run (Reads.map _ (reads_handing (fun _ => trivial) ..))
  | respond => exact run (Reads.map _ ⟨trivial, fun _ => trivial⟩)
  | «show» j v i c ok =>
    simp only [lateBoard, secondBoard, board, Bool.false_eq_true, if_false, if_true]
    split_ifs
    · exact run (Reads.map _ ⟨trivial, fun _ => trivial⟩)
    · refine coupled_congr (law_hard_seq (.table (.sigma v i j true)) id _) rfl (Coupled.pure ?_)
      by_cases e : c = sig g v i j true
      · exact .inl ⟨_, List.mem_cons_self, e⟩
      · exact .inr ⟨Prod.ext (eq_false fun x => e x.1) rfl, h⟩
  | step j v y d =>
    simp only [lateBoard, secondBoard, board, Bool.false_eq_true, if_false, if_true]
    refine coupled_congr (law_seq ..) (law_seq ..) (coupled_seq (h.run ?_) ?_)
    · cases d with
      | none => exact fun _ => trivial
      | some d =>
        exact Reads.map _ (reads_close _ trivial (fun _ => reads_mid fun _ _ _ => trivial) (fun _ _ _ => ⟨trivial, fun _ => trivial⟩) (fun _ _ _ _ _ => trivial)
          fun _ _ => trivial)
    · rintro ⟨r, T₁⟩ ⟨_, K₁⟩ ⟨rfl, t⟩
      exact coupled_congr (law_seq ..) (law_seq ..) (coupled_seq (swap_bodies t) fun b b' ⟨e, t'⟩ => Coupled.pure (.inr ⟨by rw [e], t'⟩))
  | hash z =>
    simp only [lateBoard, secondBoard, board, Bool.false_eq_true, false_and, if_false, true_and]
    rw [law_map, law_map]
    refine Coupled.map ?_
    by_cases re : Real g z
    · obtain ⟨sp, all⟩ := real_iff.1 re
      rcases q : shut Cs s.B z with _ | q'
      swap; · exact Coupled.of_forall _ fun b _ _ => .inl ⟨q', List.mem_cons_self, all _ (shut_some q).1⟩
      rw [if_pos ⟨sp, rfl⟩, law_seq, law_all, PMF.pure_bind, if_pos all]
      refine Coupled.mono (Rel := fun a b => a.1 = b.1 ∧ Swapped g a.2 b.2) ?_ (fun _ _ e => .inr ⟨by rw [e.1], e.2⟩) le_rfl le_rfl
      cases z with
      | commit => exact re.elim
      | lock => exact h.run (reads_readH _ trivial)
      | body => cases re; exact coupled_congr (law_soft trivial) (law_soft trivial) h.body_spot
      | tell => cases re; exact coupled_congr (law_soft trivial) (law_soft trivial) h.tell_spot
    · refine coupled_congr rfl (b' := law g (readH s.M z) K) ?_ ((h.apart s.M re).mono (fun _ _ e => .inr ⟨by rw [e.1], e.2⟩) le_rfl le_rfl)
      split_ifs with c
      · rw [law_seq, law_all, PMF.pure_bind, if_neg fun all => re (real_iff.2 ⟨c.1, all⟩)]
      · rfl
theorem swap_le (D : Prog (Post R) Post.Reply Prop) :
    mean (lawWith (under (mix Cell.law Soft g) (lateBoard C Cs)) D ({}, fun _ => none)) (fun r => ind (Bad g r.2.1.log)) ≤
      mean (lawWith (under (mix Cell.law Soft g) (secondBoard C Cs)) D ({}, fun _ => none)) fun r => ind (Bad g r.2.1.log) := by
  have fair (D : Prog (Post R) Post.Reply Prop) : Fair (fun (_ : Unit) _ => True) (fun _ _ => True) (fun _ _ _ => ()) D () := by
    induction D with
    | ret => trivial
    | draw l f ih => exact fun b _ => ih b
    | ask x f ih => exact ⟨trivial, fun r _ => ih r⟩
  refine (fair_le (Inv := fun _ (s t : St R × Cells R) => s.1 = t.1 ∧ Swapped g s.2 t.2) (Bad := fun t : St R × Cells R => Bad g t.1.log) (Ψ := fun _ => 0)
    (fun _ x s t _ h => ⟨0, fun _ => by simp, Coupled.map ?_⟩) (bad_stays _ _ _) (fun _ => ind_le_one _) (fun _ _ s t e => by dsimp only; rw [e.1])
    (fun r b => (ind_pos b).ge) D (fair D) ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => by split_ifs <;> rfl, fun _ _ _ _ => by split_ifs <;> rfl⟩).trans_eq (add_zero _)
  rw [h.1]
  exact (swap_step x t.1 h.2).mono (fun r r' e => e.imp_right fun ⟨a, b⟩ => ⟨by rw [a], by rw [a], b⟩) le_rfl le_rfl

end LargeFew.Wire.Locks
