import MoulinTables.Proof.Two.Wire.Ends.Relay.Hosts

/-! # One message on both sides -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinCores.Wire.Relay (both byG)
open MoulinTables.Wire.Ends.Relay (bind_same bind_rel)
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

/-- The message, and the streams that are set after it. -/
def tail {X : Type} {A : X → Type} (σ : Setting R) (M : Notes R) (j : p.Party) (l : Label p) : With R X A ((l.Msg R × Bare R) × Notes R) :=
  fake C C' σ M j l >>= fun r => (r.1, ·) <$> unlockAll C C' σ r.2 l
def relaySend (σ : Setting R) (M : Notes R) (j : p.Party) (l : Label p) : Relay R ((l.Msg R × Bare R) × Notes R) :=
  (match l with | .step v => (List.finRange 16).foldlM (askR C j v) M | _ => pure M) >>= fun M => tail C C' σ M j l
theorem below_send {j l} {J : Job R} {Bd : Board R} (h : Bd.Allows C (.send j l J) ∧ ¬ Bd.broken) (u) :
    lawWith (below g C C') (post (.inr (.send j l J))) (Bd, u) =
      (lawWith (both Table.law (byG g)) (tail C C' J.setting (J.answered C (J.notes C Bd.toNotes l) j l) j l) u).map
        fun r => (r.1.1, Bd.note C r.1.2 j l J, r.2) := by
  rw [below_call, lockBoard, board]
  simp only [if_pos h, lawWith_map, PMF.map_comp]
  rfl
theorem note_notes (Bd : Board R) (M j l J) : (Bd.note C M j l J).toNotes = M := by cases l <;> rfl
/-- An answer on a view stands only once all honest signers have sent on it. -/
def Quiet (M : Notes R) : Prop := ∀ v i, M.answers v i ≠ none → v.list.signers \ C ⊆ M.who (.step v)
/-- The lists that the board has opened are complete, and a claimed attempt is live in its list. -/
structure Marked (Bd : Board R) (B : Book p) (V : Vault p) : Prop where
  opened : ∀ l ∈ Bd.opened, ∃ r, B.records l.coin = some r ∧ r.list = l
  claimed : ∀ a l, Bd.claimed a = some l → ∃ r i, B.records l.coin = some r ∧ r.list = l ∧ At l a i ∧ LiveAt g key V l i
/-- What the right side keeps after a message of `j` under `l`. -/
structure After (B : Book p) (V : Vault p) (M : Notes R) (j : p.Party) (l : Label p) (B' : Book p) (M' : Notes R) : Prop where
  book : ∃ ρ P, B' = { B with records := ρ, passed := P }
  stay : Stay B B'
  ideal : Ideal C C' B'
  known : Known g key B' V M'.toss rest
  sums : M'.sums = M.sums
  who : M'.who = update M.who l (insert j (M.who l))
  passed : M'.passed ⊆ B'.passed
  quiet : Quiet C M'
/-- The two sides after a message. -/
def Sent (B : Book p) (V : Vault p) (M : Notes R) (j : p.Party) (l : Label p) (a : ((l.Msg R × Bare R) × Notes R) × Cells R × Unit)
    (b : ((l.Msg R × Bare R) × Notes R) × Cells R × Book p × Vault p) : Prop :=
  a.1.1 = b.1.1 ∧ Alike a.1.2 b.1.2 ∧ a.2.1 = b.2.1 ∧ b.2.2.2 = V ∧ After g C C' key B V M j l b.2.2.1 b.1.2

variable {g C C' Q key} {B B' : Book p} {V V' : Vault p} {M M' M₀ : Notes R} {j : p.Party} {l : Label p} {σ σ' : Setting R} {Bd : Board R}
theorem Marked.frame {τ e} (h : Marked g key Bd B V) (k : Known g key B V τ e) (s : Stay B B') (u : Keeps' B V V') : Marked g key Bd B' V' :=
  ⟨fun l a => let ⟨r, b, c⟩ := h.opened l a; let ⟨r', d, e⟩ := s _ r b; ⟨r', d, e.trans c⟩, fun a l b =>
    let ⟨r, i, c, d, e, f⟩ := h.claimed a l b; let ⟨r', c', d'⟩ := s _ r c; ⟨r', i, c', d'.trans d, e, f.keeps (d ▸ (k _ r c).made) u⟩⟩
/-- The message itself, after the questions. -/
theorem send_tail (a : ∀ v, l = .step v → Agree v σ σ' ∧ ∀ i, M'.answers v i ≠ none → Released v i)
    (a' : ∀ b, l = .commit b → σ.named (.attempt b) = σ'.named (.attempt b)) (m : Alike M M') (e : msgOf C C' σ M j l = msgOf C C' σ' M' j l)
    (book : ∃ ρ P, B' = { B with records := ρ, passed := P }) (stay : Stay B B') (h : Ideal C C' B') (k : Known g key B' V M'.toss rest)
    (sums : M'.sums = M₀.sums) (who : M'.who = M₀.who) (ps : M'.passed ∪ Passing M' l ⊆ B'.passed)
    (qt : ∀ v i, M'.answers v i ≠ none → v.list.signers \ C ⊆ update M₀.who l (insert j (M₀.who l)) (.step v)) (T) :
    Coupled (Sent g C C' key B V M₀ j l) 1 0 (lawWith (both Table.law (byG g)) (tail C C' σ M j l) (T, ()))
      (lawWith (above g C C' Q key) (tail C C' σ' M' j l) (T, B', V)) := by
  have tw : Twin (A := fun _ : Bytes => Out) (A' := Two (fun _ : Bytes => Out) (Call.Reply (p := p))) (fun r r' => r.1 = r'.1 ∧ Alike r.2 r'.2 ∧ Knows M' r'.2 ∧
      r'.2.who = update M'.who l (insert j (M'.who l)) ∧ r'.2.passed ⊆ M'.passed ∪ Passing M' l) (tail C C' σ M j l) (tail C C' σ' M' j l) := by
    refine (twin_fake C C' (fun v e => (a v e).1) a' m e).bind fun r r' ⟨b₁, b₂, b₃, b₄, b₅⟩ => ?_
    refine (twin_unlockAll C C' (fun v e => ⟨(a v e).1, b₃.answers ▸ (a v e).2⟩) b₂).map fun s s' ⟨c₁, c₂, c₃, c₄⟩ =>
      ⟨b₁, c₁, ⟨c₂.sums.trans b₃.sums, c₂.toss.trans b₃.toss, c₂.answers.trans b₃.answers⟩, c₃.trans b₅, c₄.trans (le_of_eq ?_)⟩
    rw [b₄]; cases l <;> simp only [Passing, b₃.answers]
  refine (tw.coupled _ _ T _ _).mono (fun x y ⟨⟨b₁, b₂, b₃, b₄, b₅⟩, c, _, d⟩ => ?_) le_rfl le_rfl
  refine ⟨b₁, b₂, c, by rw [d], ?_⟩
  rw [d]
  exact ⟨book, stay, h, b₃.toss ▸ k, b₃.sums.trans sums, by rw [b₄, who], b₅.trans ps, fun v i u => by rw [b₄, who]; exact qt v i (b₃.answers ▸ u)⟩
theorem Quiet.grow (q : Quiet C M) (j l) (v i) (u : M.answers v i ≠ none) : v.list.signers \ C ⊆ update M.who l (insert j (M.who l)) (.step v) := by
  refine (q v i u).trans ?_
  by_cases e : .step v = l
  · subst e; rw [update_self]; exact subset_insert ..
  · rw [update_of_ne e]
/-- A message of Commit or List. -/
theorem send_plain (hl : ∀ v, l ≠ .step v) {J : Job R} (a' : ∀ b, l = .commit b → J.setting.named (.attempt b) = σ.named (.attempt b)) (m : Alike M M')
    (e : msgOf C C' J.setting (J.notes C M l) j l = msgOf C C' σ M' j l) (h : Ideal C C' B) (k : Known g key B V M'.toss rest)
    (ps : M'.passed ⊆ B.passed) (q : Quiet C M') (T) :
    Coupled (Sent g C C' key B V M' j l) 1 0 (lawWith (both Table.law (byG g)) (tail C C' J.setting (J.answered C (J.notes C M l) j l) j l) (T, ()))
      (lawWith (above g C C' Q key) (relaySend C C' σ M' j l) (T, B, V)) := by
  have : J.answered C (J.notes C M l) j l = J.notes C M l ∧ relaySend C C' σ M' j l = tail C C' σ M' j l ∧ Passing M' l = ∅ ∧ Alike (J.notes C M l) M' := by
    cases l with
    | step v => exact (hl v rfl).elim
    | _ => exact ⟨rfl, rfl, rfl, m.who, m.sent, m.points, m.passed, m.set, m.answers⟩
  rw [this.1, this.2.1]
  exact send_tail (fun v e => (hl v e).elim) a' this.2.2.2 e ⟨_, _, rfl⟩ (.same rfl) h k rfl rfl (by rw [this.2.2.1, Set.union_empty]; exact ps)
    (q.grow j _) T
variable {W : Desk R} {v : View p} {cs : List Chal} (pk : Picked g key V v cs) (sh : v.steps.sum ≤ v.list.positions.length) (m : Alike M M')
  (tv : (v.list.signers \ C).erase j ⊆ M'.who (.step v) → V.coins v.list.coin = M'.toss v.list.coin) (q : Quiet C M')
  (hj : j ∈ v.list.signers \ C ∧ j ∉ M'.who (.step v)) (ps : M'.passed ⊆ B.passed)
include pk sh m tv q hj ps
/-- A message on a view after which nothing is answered. -/
theorem send_idle (h : Ideal C C' B) (k : Known g key B V M'.toss rest)
    (no : ¬ ((v.list.signers \ C).erase j ⊆ M'.who (.step v) ∧ v.toss = V.coins v.list.coin)) (T) : let J := listJob key W V v.list cs
    Coupled (Sent g C C' key B V M' j (.step v)) 1 0
      (lawWith (both Table.law (byG g)) (tail C C' J.setting (J.answered C (J.notes C M (.step v)) j (.step v)) j (.step v)) (T, ()))
      (lawWith (above g C C' Q key) (relaySend C C' (W.setting cs) M' j (.step v)) (T, B, V)) := by
  intro J
  have none' (i) : M'.answers v i = none := by_contra fun u => hj.2 (q v i u hj.1)
  have al : Alike (J.answered C (J.notes C M (.step v)) j (.step v)) M' := by
    refine ⟨m.who, m.sent, m.points, m.passed, m.set, ?_⟩
    simp only [Job.answered, Job.notes, m.answers]
    refine update_eq_self_iff.2 (funext fun i => (if_neg fun e => no ⟨m.who ▸ e.2.1, e.2.2.1⟩).trans (none' i).symm)
  rw [relaySend, lawWith_seq, walk_idle (.inr fun r hr => by
    have b := (k _ r hr).under; exact (Classical.em _).imp_right fun u => (b.2.2.2.1 u).ge) none', PMF.pure_bind]
  refine send_tail (fun _ e => by cases e; exact ⟨job_agree sh, fun i u => (u (none' i)).elim⟩) (fun _ e => by cases e) al
    (msg_step C C' (job_agree sh) al fun e => (update_self ..).trans (tv e)) ⟨_, _, rfl⟩ (.same rfl) h k rfl rfl
    (Set.union_subset ps fun a ⟨i, x, z, u, _⟩ => by rw [none'] at u; cases u) (q.grow j _) T
/-- The last message on a view with the true coin. -/
theorem send_walk (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (h : Ideal C C' B) (hk : B.key ≠ none)
    (k : Known g key B V M'.toss (upto v.list.coin (sent v) 0)) (all : (v.list.signers \ C).erase j ⊆ M'.who (.step v))
    (rc : ∃ r, B.records v.list.coin = some r ∧ r.list = v.list ∧ r.toss = v.toss ∧ r.ready.length = v.steps.sum) (s16 : v.list.positions.length ≤ 16) (T) :
    let J := listJob key W V v.list cs
    Coupled (Sent g C C' key B V M' j (.step v)) 1 0
      (lawWith (both Table.law (byG g)) (tail C C' J.setting (J.answered C (J.notes C M (.step v)) j (.step v)) j (.step v)) (T, ()))
      (lawWith (above g C C' Q key) (relaySend C C' (W.setting cs) M' j (.step v)) (T, B, V)) := by
  intro J
  have none' (i) : M'.answers v i = none := by_contra fun u => hj.2 (q v i u hj.1)
  obtain ⟨B', N, law, w⟩ := walk (Q := Q) (W := W) ok hC hf pk hk all (List.finRange 16) 0 (by simp [List.range_eq_range'])
    ⟨⟨_, _, rfl⟩, ⟨.same rfl, le_rfl⟩, h, k, rc, by
      rw [show (fun i : Fin 16 => if i.val < 0 ∧ Released v i ∧ J.Live v i then some (J.number v i, J.answer v i) else none) = M'.answers v from
        funext fun i => by simp [none'], update_eq_self], fun i x z u => by rw [none'] at u; cases u⟩ T
  have an (i) : N.answers v i = if Released v i ∧ J.Live v i then some (J.number v i, J.answer v i) else none := by
    rw [w.notes]; simp only [update_self]; exact if_congr (and_iff_right (by simp)) rfl rfl
  have al : Alike (J.answered C (J.notes C M (.step v)) j (.step v)) N := by
    rw [w.notes]
    refine ⟨m.who, m.sent, m.points, m.passed, m.set, ?_⟩
    simp only [Job.answered, Job.notes, m.answers]
    congr 1; funext i
    exact if_congr ⟨fun e => ⟨by simp, e.1, e.2.2⟩, fun e => ⟨e.2.1, m.who ▸ all, e.2.2⟩⟩ rfl rfl
  have nt : N.toss = M'.toss := by rw [w.notes]
  rw [relaySend, lawWith_seq, law, PMF.pure_bind]
  refine send_tail (fun _ e => by cases e; exact ⟨job_agree sh, fun i u => by_contra fun z => u (by rw [an, if_neg fun e => z e.1])⟩)
    (fun _ e => by cases e) al (msg_step C C' (job_agree sh) al fun _ => (update_self ..).trans (nt ▸ tv all)) w.book w.stay.1 w.ideal
    ?_ (by rw [w.notes]) (by rw [w.notes])
    (Set.union_subset (by rw [w.notes]; exact ps.trans w.stay.2) fun a ⟨i, x, z, u, e⟩ => e ▸ w.passed i x z u) (fun u i e => ?_) T
  · rw [nt]
    refine w.known.shift fun n r c => ?_
    suffices upto v.list.coin (sent v) (0 + (List.finRange 16).length) n r.ready.length = r.ready.length by
      rw [this]; exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
    simp only [upto]
    split_ifs with u
    · obtain ⟨r', a, -, -, b⟩ := w.record
      obtain rfl : r' = r := Option.some.inj (by rw [← a, ← u, c])
      simp only [List.length_finRange]; omega
    · rfl
  · by_cases z : u = v
    · subst z; rw [update_self]; exact subset_insert_iff.2 all
    · rw [w.notes] at e
      exact q.grow j _ u i (by simpa only [update_of_ne z] using e)

end MoulinTables.Two.Wire.Ends.Relay
