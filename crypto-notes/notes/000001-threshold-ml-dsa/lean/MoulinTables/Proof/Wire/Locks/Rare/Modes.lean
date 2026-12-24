import MoulinTables.Proof.Wire.Locks.Rare.Same

/-! # The last board with the reads that it uses -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

/-- `read`: a sum under a false value reads key and blind. `touch`: it is uniform, and the key is read in vain. `free`: the key is not read. -/
inductive Mode | read | touch | free
instance (c : Key p) : Zero (c.Val R) := match c with | .gate .. | .rej .. | .acc .. | .guard .. => inferInstance
def keyIf (U : Set (Key p)) (c : Key p) : Code R (c.Val R) := if c ∈ U then cell (.key c) else pure 0
def valIf (U : Set (Key p)) (c : Key p) (x : c.Val R) : c.Val R := if c ∈ U then x else 0
/-- The open keys, and the blinds of `C⁺`. -/
def openRead (U : Set (Key p)) (v : View p) : Code R (Secrets R) := do
  pure (← each p.N fun l => do pure (← keyIf U (.gate v.list.coin l), ← if l ∈ C' then cell (.blind v.list.coin l) else pure 0),
    ← each 16 fun i => each p.N fun l => do
      let κ := (position v i).kit
      let a : R.K ← keyIf U (.rej κ l); let b : R.K ← keyIf U (.acc κ l)
      pure ((a, b - a), ← keyIf U (.guard κ l), ← if l ∈ C' then cell (.shade κ l) else pure 0))
def veil (U : Set (Key p)) (v : View p) (s : Secrets R) : Secrets R :=
  (fun l => (valIf U (.gate v.list.coin l) (s.1 l).1, if l ∈ C' then (s.1 l).2 else 0), fun i l =>
    let κ := (position v i).kit
    let a : R.K := valIf U (.rej κ l) (s.2 i l).1.1; let b : R.K := valIf U (.acc κ l) ((s.2 i l).1.1 + (s.2 i l).1.2)
    ((a, b - a), valIf U (.guard κ l) (s.2 i l).2.1, if l ∈ C' then (s.2 i l).2.2 else 0))
variable (B : Board R) (j : p.Party) (v : View p) (J : Job R)
/-- The message completes the view. -/
def Last : Prop := (v.list.signers \ C).erase j ⊆ B.who (.step v)
def off : R.K × R.K := R.enc J.coin - R.enc v.toss
def err (i : ℕ) : R.L := R.up (J.number v i - reported v i)
def FalseCoin (l : p.Party) : Prop := Last C B j v ∧ (sent v = 0 ∧ 0 < done v) ∧ l ∈ v.list.signers \ C' ∧ v.toss ≠ J.coin
def FalseNumber (g : p.Party) : Prop :=
  Last C B j v ∧ sent v < done v ∧ g ∈ keepers v.list.signers \ C' ∧ ∃ i : Fin 16, Released v i ∧ reported v i ≠ J.number v i
/-- A position with a false number. -/
def wrong : Fin 16 := if h : ∃ i : Fin 16, Released v i ∧ reported v i ≠ J.number v i then h.choose else 0
def gateBy (mode : Mode) (l : p.Party) : Code R R.K := if FalseCoin C C' B j v J l then match mode with
    | .read => do
      let x : R.K ← cell (.key (.gate v.list.coin l)); let β : R.K × R.K ← cell (.blind v.list.coin l)
      pure (x + β.1 * (off v J).1 + β.2 * (off v J).2)
    | .touch => do let _ ← cell (.key (.gate v.list.coin l)); sample (unif R.K)
    | .free => sample (unif R.K)
  else pure 0
def guardBy (mode : Mode) (g : p.Party) : Code R R.L := if FalseNumber C C' B j v J g then match mode with
    | .read => do
      let x : R.L ← cell (.key (.guard (position v (sent v)).kit g))
      let β : Fin 16 → R.L ← each 16 fun i => if Released v i ∧ i ≠ wrong v J then cell (.shade (position v i).kit g) else pure 0
      let β₀ : R.L ← cell (.shade (position v (wrong v J)).kit g)
      pure (x + ∑ i, β i * err v J i + β₀ * err v J (wrong v J))
    | .touch => do let _ ← cell (.key (.guard (position v (sent v)).kit g)); sample (unif R.L)
    | .free => sample (unif R.L)
  else pure 0
def patch (s : Secrets R) (γ : p.Party → R.K) (η : p.Party → R.L) : Secrets R :=
  (fun l => if FalseCoin C C' B j v J l then (γ l, 0) else s.1 l,
    fun i g => if i = .ofNat 16 (sent v) ∧ FalseNumber C C' B j v J g then ((s.2 i g).1, η g, 0) else s.2 i g)
def secretsBy (mode : Mode) (U : Set (Key p)) : Code R (Secrets R) := do
  let γ ← each p.N (gateBy C C' B j v J mode); let η ← each p.N (guardBy C C' B j v J mode)
  pure (patch C C' B j v J (← openRead C' U v) γ η)
/-- The rest of a later request on the secrets `s`. -/
def rest (S : Side R) (s : Secrets R) : Code R ((Terms R × (Fin 16 → Vec 5 Fq)) × Board R × Side R) :=
  (fun r => (r.1.1, B.note r.1.2 j (.step v) J, { r.2 with opened := after C B r.2.opened j J (.step v) })) <$>
    (core C C' s j v J B.toNotes).serve (onCells C' false) S
/-- One call of the last board, on cells. -/
def full (x : Post R) (s : Board R × Side R) : Code R (x.Reply × Board R × Side R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lockO C C' x s.1).serve (onCells C' false) s.2
def lean (mode : Mode) (x : Post R) (s : Board R × Side R) : Code R (x.Reply × Board R × Side R) :=
  if Inv C s.1 s.2.opened ∧ s.1.Allows C x then match x with
    | .send j (.step v) J => secretsBy C C' s.1 j v J mode (after C s.1 s.2.opened j J (.step v)) >>= rest C C' s.1 j v J s.2
    | .show j v i k => if j ∈ C' then pure (k = ((s.1.jobs (.step v)).elim {} (·.setting.kit v i)).accept C' 0 j ∧
        (j ∈ C' ∨ (v.list, i.val) ∈ s.1.passed), s) else full C C' (.show j v i k) s
    | x => full C C' x s
  else full C C' x s

variable {C C' B j v J} {ε : ℝ} {U : Set (Key p)} {K : Cells R} {s : Secrets R}
/-! ## Under drawn secrets -/
theorem keyIf_drawn {c : Key p} {x} (h : K (.key c) = some x) : lawWith (ro (Cell.law R)) (keyIf U c) K = .pure (valIf U c x, K) := by
  unfold keyIf valIf; split_ifs; exacts [cell_drawn h, rfl]
theorem Gives.open (h : Gives K v s) : lawWith (ro (Cell.law R)) (openRead C' U v) K = .pure (veil C' U v s, K) := by
  have b {c : Cell p} [Zero (c.Val R)] {x} (e : K c = some x) (l : p.Party) : lawWith (ro (Cell.law R)) (if l ∈ C' then cell c else pure 0) K =
      .pure (if l ∈ C' then x else 0, K) := by split_ifs; exacts [cell_drawn e, rfl]
  unfold openRead
  rw [lawWith_seq, each_held (a := (veil C' U v s).1) fun l => ?_, PMF.pure_bind, lawWith_seq,
    each_held (a := (veil C' U v s).2) fun i => each_held fun l => ?_, PMF.pure_bind]
  · rfl
  · obtain ⟨x₁, x₂, x₃, x₄⟩ := h.2 i l
    by_cases c : l ∈ C' <;> simp only [lawWith_seq, keyIf_drawn x₁, keyIf_drawn x₂, keyIf_drawn x₃, PMF.pure_bind, cell_drawn x₄,
      lawWith_pure, veil, c, if_true, if_false]
  · by_cases c : l ∈ C' <;> simp only [lawWith_seq, keyIf_drawn (h.1 l).1, PMF.pure_bind, cell_drawn (h.1 l).2, lawWith_pure, veil, c, if_true, if_false]
variable (C C' B j v J) in
def gateOf (s : Secrets R) (l : p.Party) : R.K :=
  if FalseCoin C C' B j v J l then (s.1 l).1 + (s.1 l).2.1 * (off v J).1 + (s.1 l).2.2 * (off v J).2 else 0
variable (C C' B j v J) in
def guardOf (s : Secrets R) (g : p.Party) : R.L := if FalseNumber C C' B j v J g then (s.2 (.ofNat 16 (sent v)) g).2.1 +
    ∑ i : Fin 16, (if Released v i ∧ i ≠ wrong v J then (s.2 i g).2.2 else 0) * err v J i + (s.2 (wrong v J) g).2.2 * err v J (wrong v J) else 0
theorem Gives.by (f : Formed v J) (h : Gives K v s) : lawWith (ro (Cell.law R)) (secretsBy C C' B j v J .read U) K =
    .pure (patch C C' B j v J (veil C' U v s) (gateOf C C' B j v J s) (guardOf C C' B j v J s), K) := by
  unfold secretsBy
  rw [lawWith_seq, each_held (a := gateOf C C' B j v J s) fun l => ?_, PMF.pure_bind, lawWith_seq,
    each_held (a := guardOf C C' B j v J s) fun g => ?_, PMF.pure_bind, lawWith_seq, h.open, PMF.pure_bind]
  · rfl
  · unfold guardBy guardOf; split_ifs with c
    · have k := (h.2 (.ofNat 16 (sent v)) g).2.2.1
      rw [show (position v (Fin.ofNat 16 (sent v))).kit = (position v (sent v)).kit from (f.lt ⟨le_rfl, c.2.1⟩).2] at k
      dsimp only
      rw [lawWith_seq, cell_drawn k, PMF.pure_bind, lawWith_seq,
        each_held (a := fun i => if Released v i ∧ i ≠ wrong v J then (s.2 i g).2.2 else 0) fun i => ?_, PMF.pure_bind, lawWith_seq,
        cell_drawn (h.2 _ g).2.2.2, PMF.pure_bind]
      · rfl
      · split_ifs; exacts [cell_drawn (h.2 i g).2.2.2, rfl]
    · rfl
  · unfold gateBy gateOf; split_ifs with c
    · dsimp only; rw [lawWith_seq, cell_drawn (h.1 l).1, PMF.pure_bind, lawWith_seq, cell_drawn (h.1 l).2, PMF.pure_bind]; rfl
    · rfl

theorem notes_mask (f : Formed v J) {M : Notes R} {i : ℕ} (r : Released v i) : (J.notes C M (.step v)).mask (position v i).kit = J.number v i := by
  have l : i < v.list.positions.length := lt_of_lt_of_le r.2 ((done_le_total v).trans f.fits)
  have e : ∃ k < v.list.positions.length, (position v k).kit = (position v i).kit := ⟨i, l, rfl⟩
  show (if h : ∃ k < v.list.positions.length, (position v k).kit = (position v i).kit then J.number v h.choose else _) = _
  rw [dif_pos e, kit_inj f.nodup e.choose_spec.1 l e.choose_spec.2]
theorem gateSum_eq {M : Notes R} (l) : gateSum C' J.setting (J.notes C M (.step v)) v s l =
    (J.setting.coin v).gateKey C' s.1 l + (s.1 l).2.1 * (off v J).1 + (s.1 l).2.2 * (off v J).2 := by
  simp only [gateSum, Notes.total, Job.notes, update_self, off]
theorem guardSum_eq (f : Formed v J) {M : Notes R} (g) : guardSum C' J.setting (J.notes C M (.step v)) v s g =
    (J.setting.kit v (sent v)).guardKey C' (s.2 (.ofNat 16 (sent v))) g + ∑ i ∈ univ.filter fun i : Fin 16 => Released v i, (s.2 i g).2.2 * err v J i :=
  congrArg (_ + ·) (sum_congr rfl fun i hi => by rw [notes_mask f (mem_filter.1 hi).2]; rfl)
theorem wrong_spec (h : ∃ i : Fin 16, Released v i ∧ reported v i ≠ J.number v i) :
    Released v (wrong v J) ∧ reported v (wrong v J) ≠ J.number v (wrong v J) := by unfold wrong; rw [dif_pos h]; exact h.choose_spec
theorem after_last (c : Last C B j v) : after C B U j J (.step v) = U ∪ {c ∈ shows J v | c.In v} := if_pos (subset_insert_iff.2 c)
theorem last_complete (c : Last C B j v) {M : Notes R} (hM : M.who = update B.who (.step v) (insert j (B.who (.step v)))) :
    Complete C (B.note M j (.step v) J) v J := ⟨by simp [Board.note], by
  show _ ⊆ M.who _
  rw [hM, update_self]; exact subset_insert_iff.2 c⟩
/-- The message reads the open keys, the blinds of `C⁺` and the sums under false values alone. -/
theorem core_patch (F : Fine (R := R) C C' ε) (h : Inv C B U) (a : B.Allows C (.send j (.step v) J)) : core C C' s j v J B.toNotes =
    core C C' (patch C C' B j v J (veil C' (after C B U j J (.step v)) v s) (gateOf C C' B j v J s) (guardOf C C' B j v J s)) j v J B.toNotes := by
  have f := (h.formed a).1
  have h' := h.send a (M := { B.toNotes with who := update B.who (.step v) (insert j (B.who (.step v))) }) rfl
  have sh (c : Last C B j v) {k} (x : k ∈ shows J v) : k ∈ after C B U j J (.step v) := after_last c ▸ .inr ⟨x, f.shows_in x⟩
  refine core_same F (Last C B j v) Iff.rfl (fun c a l hl => ?_) (fun c a g hg => ?_) fun c i r L g hg => ?_
  · rw [gateSum_eq, gateSum_eq]
    by_cases x : FalseCoin C C' B j v J l
    · have n := (mem_sdiff.1 x.2.2.1).2
      simp [patch, gateOf, x, Named.gateKey, n]
    by_cases n : l ∈ C'
    · simp [patch, x, veil, Named.gateKey, n]
    · have t : v.toss = J.coin := by_contra fun t => x ⟨c, a, mem_sdiff.2 ⟨hl, n⟩, t⟩
      have o := sh c (k := .gate v.list.coin l) ⟨rfl, hl, a.1, a.2, t⟩
      simp [patch, x, veil, Named.gateKey, n, valIf, o, off, t]
  · rw [guardSum_eq f, guardSum_eq f]
    by_cases x : FalseNumber C C' B j v J g
    · have n := (mem_sdiff.1 x.2.2.1).2
      have w := wrong_spec x.2.2.2
      have z (i : Fin 16) : ((patch C C' B j v J (veil C' (after C B U j J (.step v)) v s) (gateOf C C' B j v J s) (guardOf C C' B j v J s)).2 i g).2.2 = 0 := by
        simp only [patch, veil, if_neg n]; split_ifs <;> rfl
      simp only [z, zero_mul, sum_const_zero, add_zero, Named.guardKey, if_neg n]
      simp only [patch, x, and_self, if_true, guardOf, add_assoc]
      rw [← sum_erase_add _ _ (mem_filter.2 ⟨mem_univ (wrong v J), w.1⟩)]
      congr 2
      rw [← filter_ne', filter_filter, sum_filter]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    by_cases n : g ∈ C'
    · simp [patch, x, veil, Named.guardKey, n]
    · have t (i : ℕ) (r : Released v i) : reported v i = J.number v i :=
        by_contra fun t => x ⟨c, a, mem_sdiff.2 ⟨hg, n⟩, ⟨i, (f.lt r).1⟩, r, t⟩
      have o := sh c (k := .guard (position v (sent v)).kit g) ⟨rfl, hg, a, t⟩
      rw [← show (position v (Fin.ofNat 16 (sent v))).kit = (position v (sent v)).kit from (f.lt ⟨le_rfl, a⟩).2] at o
      have z (y : Fin 16 → R.L) : ∑ i ∈ univ.filter fun i : Fin 16 => Released v i, y i * err v J i = 0 :=
        sum_eq_zero fun i hi => by rw [err, t i (mem_filter.1 hi).2, sub_self, map_zero, mul_zero]
      rw [z, z]
      simp only [patch, x, and_false, if_false, veil, Named.guardKey, if_neg n, valIf, if_pos o]
  · have x (l) : ¬ FalseCoin C C' B j v J l := fun x => x.2.2.2 L.1
    have y (l) : ¬ FalseNumber C C' B j v J l := fun ⟨_, _, _, k, r, t⟩ => t (L.2.1 k r.2)
    have e : patch C C' B j v J (veil C' (after C B U j J (.step v)) v s) (gateOf C C' B j v J s) (guardOf C C' B j v J s) =
        veil C' (after C B U j J (.step v)) v s := by simp only [patch, x, y, and_false, if_false]
    rw [e]
    by_cases n : g ∈ C'
    · exact ⟨chain_named n _, by simp only [Named.accept, Named.seeds, if_pos n, ite_self]⟩
    have o := h'.chain_open (last_complete c rfl) r L hg
    refine ⟨?_, ?_⟩
    · simp only [Setting.chain, Named.gateKey, Named.guardKey, Named.seeds, if_neg n, veil, valIf]
      refine Prod.ext (if_pos (o (.inl rfl))).symm (Prod.ext ?_ (List.map_congr_left fun m hm => ?_))
      · dsimp only; split_ifs with k
        · exact List.map_congr_left fun m hm => (if_pos (o (.inr (.inl ⟨k, m, hm, rfl⟩)))).symm
        · rfl
      · exact (if_pos (o (.inr (.inr ⟨m, List.mem_range.1 hm, rfl⟩)))).symm
    · split_ifs with t
      · have o := sh c (k := .acc (position v i).kit g) ⟨hg, i, r, rfl, L, t⟩
        simp only [Named.accept, Named.seeds, if_neg n, veil, valIf, if_pos o, add_sub_cancel]
      · have o := sh c (k := .rej (position v i).kit g) ⟨hg, i, r, rfl, L, t⟩
        simp only [Named.seeds, if_neg n, veil, valIf, if_pos o]

end MoulinTables.Wire.Locks
