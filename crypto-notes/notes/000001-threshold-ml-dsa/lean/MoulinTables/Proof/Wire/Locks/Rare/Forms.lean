import MoulinTables.Proof.Wire.Locks.Rare.Modes

/-! # The calls of the last board one by one, and the reads that may go -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {B : Board R} {S : Side R} {j : p.Party} {v : View p} {J : Job R}
  {K : Cells R} {s : Secrets R}

theorem serve_seq {Q Q' α β σ : Type} {A : Q → Type} {A' : Q' → Type} (h : (x : Q) → σ → Prog Q' A' (A x × σ)) (q : Prog Q A α) (f : α → Prog Q A β)
    (t : σ) : (q >>= f).serve h t = q.serve h t >>= fun r => (f r.1).serve h r.2 := by
  induction q generalizing t with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b t)
  | ask x k ih =>
    show (h x t >>= fun r => (k r.1 >>= f).serve h r.2) = (h x t >>= fun r => (k r.1).serve h r.2) >>= _
    rw [bind_assoc]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem serve_op (x : Op R) (S : Side R) : (op x).serve (onCells C' false) S = onCells C' false x S := serve_call _ _ _
theorem full_refuse {x : Post R} (h : ¬ B.Allows C x) : full C C' x (B, S) = pure (x.refuse, B, S) := by
  simp only [full, lockO, boardO, if_neg h]; rfl
theorem full_set {z y} (e : B.set z = some y) : full C C' (.hash z) (B, S) = pure (y, B, S) := by
  simp only [full, lockO, boardO, Board.Allows, if_true, e]; rfl
theorem full_hash {z} (e : B.set z = none) : full C C' (.hash z) (B, S) = (fun r => (r.1, B, r.2)) <$> onCells C' false (.hash z) S := by
  simp only [full, lockO, boardO, Board.Allows, if_true, e, Option.elim, map_eq_pure_bind, serve_seq, bind_assoc]; erw [serve_op]; rfl
theorem full_test {i k} (h : B.Allows C (.show j v i k)) (n : j ∉ C') : full C C' (.show j v i k) (B, S) =
    (fun r => (r.1 ∧ (j ∈ C' ∨ (v.list, i.val) ∈ B.passed), B, r.2)) <$> onCells C' false (.test (position v i).kit j k) S := by
  simp only [full, lockO, boardO, if_pos h, if_neg n, map_eq_pure_bind, serve_seq, bind_assoc]; erw [serve_op]; rfl
theorem full_kit {i k} (h : B.Allows C (.show j v i k)) (n : j ∈ C') : full C C' (.show j v i k) (B, S) = kitCells (position v i).kit >>= fun _ =>
    pure (k = ((B.jobs (.step v)).elim {} (·.setting.kit v i)).accept C' 0 j ∧ (j ∈ C' ∨ (v.list, i.val) ∈ B.passed), B, S) := by
  simp only [full, lockO, boardO, if_pos h, if_pos n, map_eq_pure_bind, serve_seq, bind_assoc, Named.accept, Named.seeds]
  erw [serve_op]; simp only [onCells, map_eq_pure_bind, bind_assoc]; rfl
theorem full_send {l} (h : B.Allows C (.send j l J)) : full C C' (.send j l J) (B, S) =
    (fun r => (r.1.1, B.note r.1.2 j l J, r.2)) <$> (lockSend C C' j l J B.toNotes).serve (onCells C' false) S := by
  simp only [full, lockO, boardO, if_pos h, map_eq_pure_bind, serve_seq, bind_assoc]; rfl
theorem lockSend_plain {l} (hl : ∀ v, l ≠ .step v) (M : Notes R) : lockSend C C' j l J M = fakeS C C' 0 J.setting (J.notes C M l) j l := by
  cases l with
  | step v => exact absurd rfl (hl v)
  | _ => exact bind_pure _

/-! ## Secrets that are drawn -/
variable (C' v s) in
/-- The two callers run alike on tables that hold the secrets `s`. -/
def Alike {α : Type} (E E' : Ops R α) : Prop := ∀ S K, Gives K v s →
  lawWith (ro (Cell.law R)) (E.serve (onCells C' false) S) K = lawWith (ro (Cell.law R)) (E'.serve (onCells C' false) S) K
theorem Alike.bind {α β : Type} {E E' : Ops R α} {f f' : α → Ops R β} (h : Alike C' v s E E') (h' : ∀ a, Alike C' v s (f a) (f' a)) :
    Alike C' v s (E >>= f) (E' >>= f') := fun S K g => by
  rw [serve_seq, serve_seq, lawWith_seq, lawWith_seq, h S K g]
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean_bind]
  exact mean_congr _ fun r hr => by rw [h' _ _ _ (g.keep fun _ _ => keeps_drawn hr)]
theorem alike_secrets {β : Type} (f : Secrets R → Ops R β) : Alike C' v s (op (.secrets v) >>= f) (f s) := fun S K g => by
  rw [serve_seq, serve_op, onCells, lawWith_seq, lawWith_map, g.run, PMF.pure_map, PMF.pure_bind]
theorem alike_fold {α β : Type} {f f' : β → α → Ops R β} (h : ∀ b a, Alike C' v s (f b a) (f' b a)) (l : List α) (b : β) :
    Alike C' v s (l.foldlM f b) (l.foldlM f' b) := by
  induction l generalizing b with
  | nil => exact fun _ _ _ => rfl
  | cons a l ih => exact (h b a).bind ih
theorem alike_send (M : Notes R) : Alike C' v s (lockSend C C' j (.step v) J M)
    (core C C' s j v J M >>= fun r => opening C J r.2 (.step v) >>= fun _ => pure r) := by
  unfold core
  rw [bind_assoc]
  refine Alike.bind (alike_secrets _) fun r => ?_
  rw [bind_assoc]
  refine Alike.bind (alike_fold (fun M i => ?_) _ _) fun M => fun _ _ _ => rfl
  unfold askS
  dsimp only
  split_ifs
  · exact alike_secrets _
  · exact fun _ _ _ => rfl
theorem full_drawn (a : B.Allows C (.send j (.step v) J)) (g : Gives K v s) :
    lawWith (ro (Cell.law R)) (full C C' (.send j (.step v) J) (B, S)) K = lawWith (ro (Cell.law R)) (rest C C' B j v J S s) K := by
  rw [full_send a, rest, lawWith_map, alike_send _ S K g, serve_seq, lawWith_seq, lawWith_map]
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_bind, mean_map]
  refine mean_congr _ fun r hr => ?_
  have w := serve_leaves (who_core s j v J B.toNotes) S K r hr
  simp only [opening, after, w, update_self]
  split_ifs
  · exact mean_pure _ _
  · exact mean_pure _ _

theorem blur_read (F : Fine (R := R) C C' ε) (x : Post R) (t : Board R × Side R) : Blur (Cell.law R) (full C C' x t) (lean C C' .read x t) := by
  obtain ⟨B, S⟩ := t
  unfold lean; split_ifs with h
  swap
  · exact .refl _
  split
  · rename_i j v J
    refine blur_of_drawn (secretCells v) fun K r hr => ?_
    have g := gives_of_run hr
    rw [full_drawn h.2 g, lawWith_seq, g.by (h.1.formed h.2).1, PMF.pure_bind, rest, rest, ← core_patch F h.1 h.2]
  · split_ifs with n
    · rw [full_kit h.2 n]; exact .drop _ _
    · exact .refl _
  · exact .refl _
theorem blur_each {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {n : ℕ} {f f' : Fin n → Prog Z V α} (h : ∀ i, Blur ν (f i) (f' i)) :
    Blur ν (each n f) (each n f') := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).left _
theorem blur_free (x : Post R) (t : Board R × Side R) : Blur (Cell.law R) (lean C C' .touch x t) (lean C C' .free x t) := by
  unfold lean; split_ifs with h
  swap
  · exact .refl _
  split
  · refine .left (.bind (blur_each fun l => ?_) fun _ => .left (blur_each fun g => ?_) _) _
    · unfold gateBy; split_ifs; exacts [.drop _ _, .refl _]
    · unfold guardBy; split_ifs; exacts [.drop _ _, .refl _]
  · exact .refl _
  · exact .refl _

/-! ## What the other calls read and change -/
/-- Streams and open keys. -/
def Seen (U : Set (Key p)) (c : Cell p) : Prop := IsSpot c ∨ ∃ k ∈ U, c = .key k
theorem reads_allTrue {U : Set (Key p)} {l : List (Guess R)} (h : ∀ g ∈ l, g.1 ∈ U) : Reads (Seen U) (allTrue l) := by
  induction l with
  | nil => trivial
  | cons g l ih => exact ⟨.inr ⟨_, h g (by simp), rfl⟩, fun _ => (ih fun g hg => h g (by simp [hg])).bind fun _ => trivial⟩
/-- The side after a call or a showing: at most one more guess, at a key that is not open. -/
def Grows (S S' : Side R) : Prop := S'.opened = S.opened ∧ (S'.log = S.log ∨ ∃ g, g.1 ∉ S.opened ∧ S'.log = g :: S.log)
theorem leaves_apart (z : Hash R) (S : Side R) : Leaves (fun r => r.2.opened = S.opened ∧ r.2.log = S.log) (apartCall z S) := fun _ => ⟨rfl, rfl⟩
theorem hash_reads (z : Hash R) (S : Side R) :
    Reads (Seen S.opened) (onCells C' false (.hash z) S) ∧ Leaves (fun r => Grows S r.2) (onCells C' false (.hash z) S) := by
  simp only [onCells]
  split_ifs
  · exact ⟨fun _ => trivial, fun _ => ⟨rfl, .inl rfl⟩⟩
  split
  · rename_i g e
    exact ⟨fun _ => trivial, fun _ => ⟨rfl, .inr ⟨g, by simpa using List.find?_some e, rfl⟩⟩⟩
  · rename_i e
    refine ⟨(reads_allTrue fun g hg => by simpa using List.find?_eq_none.1 e g hg).bind fun t => ?_, leaves_bind (leaves_all _) fun t _ => ?_⟩ <;>
      split_ifs
    exacts [⟨.inl trivial, fun _ => trivial⟩, fun _ => trivial, fun _ => ⟨rfl, .inl rfl⟩, fun _ => ⟨rfl, .inl rfl⟩]
theorem test_reads (κ j k) (S : Side R) :
    Reads (Seen S.opened) (onCells C' false (.test κ j k) S) ∧ Leaves (fun r => Grows S r.2) (onCells C' false (.test κ j k) S) := by
  simp only [onCells, Bool.false_eq_true, if_false, pure_bind]
  split_ifs with o
  · exact ⟨⟨.inr ⟨_, o, rfl⟩, fun _ => trivial⟩, fun _ => ⟨rfl, .inl rfl⟩⟩
  · exact ⟨trivial, rfl, .inr ⟨_, o, rfl⟩⟩
theorem run_leaves {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P : α → Prop} {q : Prog Z V α} (h : Leaves P q) (K : Tab V) :
    ∀ r ∈ (lawWith (ro ν) q K).support, P r.1 := by
  induction q generalizing K with
  | ret a => intro r hr; cases mem_lawWith_pure.1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) K r hr
  | ask x k ih => intro r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih _ (h _) _ r hr

end MoulinTables.Wire.Locks
