import Ml87.ShortLived.Proof.EnvSets
import Ml87.Common.Tools.Coupled
-- A copy of `ShortLived.Proof.EnvClears` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The step from the real game of `Env` to game 1: a session's point that a write holds

The real signer reads `H` at its point through the table of writes; the clearing signer of `clearGame` clears the point
first. The two differ only when a write already holds the point. Both are read as one host with a flag for that event,
which differs only once the flag is up, and the flag goes up at a session with probability at most the number of
written points times the largest mass of a point. -/
noncomputable section
namespace ShortLived.Env.ClearsE
open Common Classical Function ShortLived ShortLived.Plan ShortLived.Sets ShortLived.Env.Steps ShortLived.Steps
open scoped ENNReal
variable (S : Signer) (a : Rho × Mat) {α : Type} (fin : Env.Test α)

/-! ## One host with a flag -/
/-- The signer's state, the table of writes, the points written, and whether a session's point was one that a write
held. -/
structure Fl (S : Signer) where (st : State S) (T : Bytes → Option Out) (L : List Bytes) (bad : Bool)
def record (x : Bytes) (L : List Bytes) : List Bytes := if x.length = 1088 then x :: L else L
/-- The point of a session. -/
def zOf (g : ZMod 512) (o : S.Off) (y : Pair) (mu : Bytes) : Bytes := mu ++ w1Encode (S.point o (S.form (image a.2 (rotP g y))))
/-- The rest of a session, once its nonce and digest are drawn: the real signer (`clear = false`) reads `H` at its point
through the table, the clearing one clears the point first. The flag goes up if a write holds the point. -/
def tail (clear : Bool) (k : ℕ) (g : ZMod 512) (o : S.Off) (u : Fl S) (p : Pair × Bytes) : Prg (Option S.X × Fl S) :=
  let z := zOf S a g o p.1 p.2
  let T := if clear then update u.T z none else u.T
  do
    let out ← look T z
    let c ← look T (take 64 out)
    pure (some (S.form (image a.2 (rotP g p.1))),
      ⟨{ u.st with sessions := update u.st.sessions k (some ⟨p.2, sampleInBall c, p.1.1, g⟩) }, T, u.L,
        u.bad || (u.T z).isSome⟩)
def openB (clear : Bool) (k : ℕ) (msg : Bytes) (g : ZMod 512) (o : S.Off) (u : Fl S) (t : Vec 8 Fq) :
    Prg (Option S.X × Fl S) :=
  (do let y ← sample S.nonce; let mu ← digest (look u.T) (PK.of a t) msg; pure (y, mu)) >>= tail S a clear k g o u
def hostB (clear : Bool) : (x : Env.Move S.X S.Off) → Fl S → Prg (x.Reply × Fl S)
  | .core (.open k msg g o), u => match u.st.t, u.st.sessions k with
    | some t, none => if k < S.cap then openB S a clear k msg g o u t else pure (none, u)
    | _, _ => pure (none, u)
  | .core m, u => (fun r => (r.1, (⟨r.2, u.T, u.L, u.bad⟩ : Fl S))) <$> Many.stepWith S (look u.T) a m u.st
  | .program x v, u => pure ((), ⟨u.st, write x v u.T, record x u.L, u.bad⟩)

/-- The signer's state and the table. -/
def drop (u : Fl S) : State S × (Bytes → Option Out) := (u.st, u.T)
theorem proj_env (x : Env.Move S.X S.Off) (u : Fl S) :
    Env.step S a x (drop S u) = (fun r => (r.1, drop S r.2)) <$> hostB S a false x u := by
  obtain ⟨st, T, L, b⟩ := u
  cases x with
  | program x v => rfl
  | core m =>
  cases m with
  | hash y => simp only [Env.step, hostB, drop, Functor.map_map]
  | key r o => simp only [Env.step, hostB, drop, Functor.map_map]
  | answer k => simp only [Env.step, hostB, drop, Functor.map_map]
  | «open» k msg g o =>
    rcases ht : st.t with _ | t <;> rcases hs : st.sessions k with _ | e <;>
      simp only [Env.step, hostB, Many.stepWith, drop, ht, hs] <;> try rfl
    by_cases hk : k < S.cap <;> simp only [hk, if_true, if_false] <;> try rfl
    simp only [openB, tail, zOf, challengeOf, Bool.false_eq_true, if_false, _root_.map_bind, LawfulMonad.bind_assoc,
      pure_bind, map_pure]
    rw [ht]
theorem proj_clear (x : Env.Move S.X S.Off) (u : Fl S) :
    clearStep S a x (drop S u) = (fun r => (r.1, drop S r.2)) <$> hostB S a true x u := by
  obtain ⟨st, T, L, b⟩ := u
  cases x with
  | program x v => rfl
  | core m =>
  cases m with
  | hash y => simp only [clearStep, Env.step, hostB, drop, Functor.map_map]
  | key r o => simp only [clearStep, Env.step, hostB, drop, Functor.map_map]
  | answer k => simp only [clearStep, Env.step, hostB, drop, Functor.map_map]
  | «open» k msg g o =>
    rcases ht : st.t with _ | t <;> rcases hs : st.sessions k with _ | e <;>
      simp only [clearStep, hostB, drop, ht, hs] <;> try rfl
    by_cases hk : k < S.cap <;> simp only [hk, if_true, if_false] <;> try rfl
    simp only [openB, tail, zOf, challengeOf, if_true, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure]
    rw [ht]

/-! ## The two games with the flag -/
variable {S a} in
theorem tail_eq (k : ℕ) (g : ZMod 512) (o : S.Off) (u : Fl S) (p : Pair × Bytes) (h : u.T (zOf S a g o p.1 p.2) = none) :
    tail S a false k g o u p = tail S a true k g o u p := by
  have e : update u.T (zOf S a g o p.1 p.2) none = u.T := by rw [← h]; exact Function.update_eq_self _ _
  simp only [tail, Bool.false_eq_true, if_false, if_true, e]
variable {S a} in
theorem tail_bad (c : Bool) (k : ℕ) (g : ZMod 512) (o : S.Off) (u : Fl S) (p : Pair × Bytes)
    (h : u.T (zOf S a g o p.1 p.2) ≠ none) : Leaves (fun r => r.2.bad = true) (tail S a c k g o u p) := by
  refine leaves_seq' _ fun _ => leaves_seq' _ fun _ => ?_
  show (u.bad || (u.T (zOf S a g o p.1 p.2)).isSome) = true
  rw [Option.isSome_iff_ne_none.2 h, Bool.or_true]
variable {S a} in
theorem tail_keeps (c : Bool) (k : ℕ) (g : ZMod 512) (o : S.Off) (u : Fl S) (p : Pair × Bytes) (h : u.bad = true) :
    Leaves (fun r => r.2.bad = true) (tail S a c k g o u p) :=
  leaves_seq' _ fun _ => leaves_seq' _ fun _ => show (u.bad || _) = true by rw [h, Bool.true_or]
/-- The flag stays up under the clearing host. -/
theorem stays_bad (x : Env.Move S.X S.Off) (u : Fl S) (h : u.bad = true) (c : Bool) :
    Leaves (fun r => r.2.bad = true) (hostB S a c x u) := by
  cases x with
  | program x v => exact h
  | core m =>
  cases m with
  | hash y => exact leaves_map _ fun _ => h
  | key r o => exact leaves_map _ fun _ => h
  | answer k => exact leaves_map _ fun _ => h
  | «open» k msg g o =>
    simp only [hostB]
    split
    · split
      · exact leaves_seq' _ fun p => tail_keeps c k g o u p h
      · exact h
    · exact h

/-! ## Identical until the flag -/
abbrev Tbl := Tab fun _ : Bytes => Out
abbrev Hh : (z : Bytes) → Tbl → PMF (Out × Tbl) := ro fun _ => unif Out
/-- The host of the game with the flag and the random oracle. -/
abbrev hostU (c : Bool) := under Hh (hostB S a c)
theorem map_zero_of_leaves {β γ : Type} {P : β → Prop} {q : Prg β} (hq : Leaves P q) (T : Tbl) (f : β × Tbl → γ)
    {r : γ} (hr : ∀ b T', P b → f (b, T') ≠ r) : ((lawWith Hh q T).map f) r = 0 := by
  rw [PMF.map_apply]
  refine ENNReal.tsum_eq_zero.2 fun w => ?_
  by_cases hw : w ∈ (lawWith Hh q T).support
  · rw [if_neg (hr w.1 w.2 (lawWith_leaves hq T w hw)).symm]
  · rw [PMF.apply_eq_zero_iff _ _ |>.2 hw]; simp
theorem bind_agree {β γ δ : Type} (P : Prg β) (f f' : β → Prg γ) (F : γ × Tbl → δ) (T : Tbl) (r : δ)
    (h : ∀ b T', (lawWith Hh (f b) T').map F r = (lawWith Hh (f' b) T').map F r) :
    (lawWith Hh (P >>= f) T).map F r = (lawWith Hh (P >>= f') T).map F r := by
  rw [lawWith_seq, lawWith_seq, PMF.map_bind, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  exact tsum_congr fun p => congrArg _ (h p.1 p.2)
theorem agree (x : Env.Move S.X S.Off) (s : Fl S × Tbl) (r : x.Reply × Fl S × Tbl) (hr : r.2.1.bad = false) :
    hostU S a false x s r = hostU S a true x s r := by
  obtain ⟨u, T⟩ := s
  cases x with
  | program x v => rfl
  | core m =>
  cases m with
  | hash y => rfl
  | key r o => rfl
  | answer k => rfl
  | «open» k msg g o =>
    simp only [hostU, under, hostB]
    split
    · split
      · unfold openB
        refine bind_agree _ _ _ _ _ _ fun p T' => ?_
        by_cases hz : u.T (zOf S a g o p.1 p.2) = none
        · rw [tail_eq k g o u p hz]
        · rw [map_zero_of_leaves (tail_bad false k g o u p hz) T' _ fun b T' hb e => by
              rw [← e] at hr; simp [hb] at hr,
            map_zero_of_leaves (tail_bad true k g o u p hz) T' _ fun b T' hb e => by
              rw [← e] at hr; simp [hb] at hr]
      · rfl
    · rfl
theorem stays (x : Env.Move S.X S.Off) (s : Fl S × Tbl) (hs : s.1.bad = true) :
    ∀ r ∈ (hostU S a true x s).support, r.2.1.bad = true := fun r hr => by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves (stays_bad S a x s.1 hs true) s.2 w hw

/-! ## How often the flag goes up -/
theorem mean_point_le (A : Mat) (g : ZMod 512) (o : S.Off) (d : Bytes) :
    mean S.nonce (fun y => ind (w1Encode (S.point o (S.form (image A (rotP g y)))) = d)) ≤ top S A := by
  rw [mean_ind]
  by_cases h : ∃ w, w1Encode w = d
  · obtain ⟨w, rfl⟩ := h
    refine le_trans ?_ (le_iSup_of_le o (le_iSup_of_le g (le_iSup_of_le w le_rfl)))
    refine le_of_eq (congrArg _ (Set.ext fun y => ?_))
    exact ⟨fun e => w1Encode_injective e, fun e => congrArg w1Encode e⟩
  · have : {y : Pair | w1Encode (S.point o (S.form (image A (rotP g y)))) = d} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y e => h ⟨_, e⟩
    rw [this, MeasureTheory.measure_empty]
    exact zero_le

theorem leaves_digest64 (h : Bytes → Prg Out) (pk : PK) (msg : Bytes) : Leaves (·.length = 64) (digest h pk msg) :=
  leaves_seq' _ fun _ => leaves_seq' _ fun _ => length_take (by norm_num) _
theorem drop_zOf (g : ZMod 512) (o : S.Off) (y : Pair) {mu : Bytes} (hm : mu.length = 64) :
    (zOf S a g o y mu).drop 64 = w1Encode (S.point o (S.form (image a.2 (rotP g y)))) := by
  unfold zOf; rw [← hm, List.drop_left]
/-- At a session, the chance that a write holds the point is at most the number of written points times the largest
mass of a point. -/
theorem mean_hit_le (g : ZMod 512) (o : S.Off) (T0 : Bytes → Option Out) (L : List Bytes) (hT : ∀ z, T0 z ≠ none → z ∈ L)
    (pk : PK) (msg : Bytes) (T : Tbl) :
    mean (lawWith Hh (do let y ← sample S.nonce; let mu ← digest (look T0) pk msg; pure (y, mu)) T)
      (fun r => ind (T0 (zOf S a g o r.1.1 r.1.2) ≠ none)) ≤ L.length * top S a.2 := by
  rw [lawWith_sample_seq, mean_bind]
  calc mean S.nonce (fun y => mean (lawWith Hh (digest (look T0) pk msg >>= fun mu => pure (y, mu)) T)
          fun r => ind (T0 (zOf S a g o r.1.1 r.1.2) ≠ none))
      ≤ mean S.nonce (fun y => ∑ x ∈ L.toFinset, ind (w1Encode (S.point o (S.form (image a.2 (rotP g y)))) = x.drop 64)) := by
        refine mean_mono _ fun y _ => mean_le _ fun r hr => ?_
        have hl := lawWith_leaves (leaves_seq (leaves_digest64 (look T0) pk msg) fun mu hm =>
          show Leaves (fun r : Pair × Bytes => r.1 = y ∧ r.2.length = 64) (pure (y, mu)) from ⟨rfl, hm⟩) T r hr
        refine (ind_mono fun hz => ?_).trans (ind_exists_mem_le _ _)
        refine ⟨_, List.mem_toFinset.2 (hT _ hz), ?_⟩
        rw [drop_zOf S a g o _ hl.2, hl.1]
    _ = ∑ x ∈ L.toFinset, mean S.nonce fun y => ind (w1Encode (S.point o (S.form (image a.2 (rotP g y)))) = x.drop 64) :=
        mean_sum _ _ _
    _ ≤ ∑ _x ∈ L.toFinset, top S a.2 := Finset.sum_le_sum fun x _ => mean_point_le S a.2 g o _
    _ ≤ L.length * top S a.2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast List.toFinset_card_le L

/-- The potential: the flag, and `K` for each free slot. -/
def Ψf (K : ℝ≥0∞) (u : Fl S) : ℝ≥0∞ := ind (u.bad = true) + (free S u.st : ℝ≥0∞) * K
/-- The invariant, with `n` writes left of `qw`: the points written and the table's points among them. -/
def InvB (qw : ℕ) (n : ℕ) (s : Fl S × Tbl) : Prop := s.1.L.length + n ≤ qw ∧ ∀ z, s.1.T z ≠ none → z ∈ s.1.L
theorem record_length (x : Bytes) (L : List Bytes) : (record x L).length ≤ L.length + 1 := by
  unfold record; split <;> simp
theorem write_mem {x : Bytes} {v : Out} {T : Bytes → Option Out} {L : List Bytes} (h : ∀ z, T z ≠ none → z ∈ L) :
    ∀ z, write x v T z ≠ none → z ∈ record x L := fun z hz => by
  unfold write at hz; unfold record
  split at hz
  · rename_i hx; rw [if_pos hx]
    by_cases c : z = x
    · exact c ▸ List.mem_cons_self
    · rw [update_of_ne c] at hz; exact List.mem_cons_of_mem _ (h z hz)
  · rename_i hx; rw [if_neg hx]; exact h z hz
theorem leaves_mono' {β : Type} {P P' : β → Prop} {p : Prg β} (h : Leaves P p) (i : ∀ b, P b → P' b) : Leaves P' p := by
  rw [← bind_pure p]; exact leaves_seq h i
/-- What a step keeps: the flag (but a session's), the sessions (but a session's), the points written (one more at a
write), and the table's points among them. -/
theorem keeps (x : Env.Move S.X S.Off) (u : Fl S) (hT : ∀ z, u.T z ≠ none → z ∈ u.L) :
    Leaves (fun r => r.2.L.length ≤ u.L.length + (isWrite x).toNat ∧ (∀ z, r.2.T z ≠ none → z ∈ r.2.L) ∧
      ((∀ k msg g o, x ≠ .core (.open k msg g o)) → r.2.bad = u.bad ∧ r.2.st.sessions = u.st.sessions))
      (hostB S a true x u) := by
  obtain ⟨st, T, L, b⟩ := u
  cases x with
  | program x v => exact ⟨record_length x L, write_mem hT, fun _ => ⟨rfl, rfl⟩⟩
  | core m =>
  cases m with
  | hash y =>
    show Leaves _ ((fun r => (r.1, (⟨r.2, T, L, b⟩ : Fl S))) <$> ((·, st) <$> look T y))
    rw [Functor.map_map]
    exact leaves_map _ fun _ => ⟨by simp [isWrite], hT, fun _ => ⟨rfl, rfl⟩⟩
  | key r o =>
    simp only [hostB, Many.stepWith]
    split <;> exact ⟨by simp [isWrite], hT, fun _ => ⟨rfl, rfl⟩⟩
  | answer k =>
    simp only [hostB, Many.stepWith]
    split
    · split <;> exact ⟨by simp [isWrite], hT, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨by simp [isWrite], hT, fun _ => ⟨rfl, rfl⟩⟩
  | «open» k msg g o =>
    refine leaves_mono' (P := fun r => r.2.L = L ∧ ∀ z, r.2.T z ≠ none → z ∈ r.2.L) ?_
      fun r h => ⟨by rw [h.1]; simp [isWrite], h.2, fun hx => (hx k msg g o rfl).elim⟩
    simp only [hostB]
    split
    · split
      · refine leaves_seq' _ fun p => leaves_seq' _ fun _ => leaves_seq' _ fun _ => ⟨rfl, fun z hz => ?_⟩
        simp only [if_true] at hz
        by_cases c : z = zOf S a g o p.1 p.2
        · subst c; simp at hz
        · rw [update_of_ne c] at hz; exact hT z hz
      · exact ⟨rfl, hT⟩
    · exact ⟨rfl, hT⟩

variable {S a} in
theorem tail_shape (c : Bool) (k : ℕ) (g : ZMod 512) (o : S.Off) (u : Fl S) (p : Pair × Bytes) :
    Leaves (fun w => w.2.bad = (u.bad || (u.T (zOf S a g o p.1 p.2)).isSome) ∧
      ∃ e, w.2.st = { u.st with sessions := update u.st.sessions k (some e) }) (tail S a c k g o u p) :=
  leaves_seq' _ fun _ => leaves_seq' _ fun _ => ⟨rfl, _, rfl⟩
theorem ind_bor (b b' : Bool) : ind ((b || b') = true) ≤ ind (b = true) + ind (b' = true) := by
  rw [Bool.or_eq_true]; exact ind_or_le _ _
theorem open_psi (qw : ℕ) (k : ℕ) (msg : Bytes) (g : ZMod 512) (o : S.Off) (u : Fl S) (t : Vec 8 Fq)
    (hs : u.st.sessions k = none) (hk : k < S.cap) (hL : u.L.length ≤ qw) (hT : ∀ z, u.T z ≠ none → z ∈ u.L) (T : Tbl) :
    mean (lawWith Hh (openB S a true k msg g o u t) T) (fun w => Ψf S (qw * top S a.2) w.1.2) ≤ Ψf S (qw * top S a.2) u := by
  have hf := fun e => free_open S hk hs e
  obtain ⟨f', hf0⟩ : ∃ f', free S { u.st with sessions := update u.st.sessions k (some ⟨[], 0, 0, 0⟩) } = f' := ⟨_, rfl⟩
  have hf' : ∀ e, free S { u.st with sessions := update u.st.sessions k (some e) } = f' := fun e =>
    (Nat.add_right_cancel ((hf e).trans (hf ⟨[], 0, 0, 0⟩).symm)).trans hf0
  have hu : free S u.st = f' + 1 := by rw [← hf ⟨[], 0, 0, 0⟩, hf0]
  unfold openB
  rw [lawWith_seq, mean_bind]
  calc _ ≤ mean (lawWith Hh (do let y ← sample S.nonce; let mu ← digest (look u.T) (PK.of a t) msg; pure (y, mu)) T)
          (fun p => ind (u.bad = true) + ind (u.T (zOf S a g o p.1.1 p.1.2) ≠ none) + f' * (qw * top S a.2)) := by
        refine mean_mono _ fun p _ => mean_le _ fun w hw => ?_
        obtain ⟨hb, e, he⟩ := lawWith_leaves (tail_shape true k g o u p.1) p.2 w hw
        unfold Ψf
        rw [hb, he, hf' e]
        gcongr
        refine (ind_bor _ _).trans (le_of_eq ?_)
        congr 1
        exact ind_congr Option.isSome_iff_ne_none
    _ = ind (u.bad = true) + mean (lawWith Hh (do let y ← sample S.nonce; let mu ← digest (look u.T) (PK.of a t) msg; pure (y, mu)) T)
          (fun p => ind (u.T (zOf S a g o p.1.1 p.1.2) ≠ none)) + f' * (qw * top S a.2) := by
        rw [mean_add_const, mean_add, mean_const]
    _ ≤ ind (u.bad = true) + u.L.length * top S a.2 + f' * (qw * top S a.2) := by
        gcongr; exact mean_hit_le S a g o u.T u.L hT _ msg T
    _ ≤ ind (u.bad = true) + qw * top S a.2 + f' * (qw * top S a.2) := by gcongr
    _ = Ψf S (qw * top S a.2) u := by
        unfold Ψf; rw [hu]; push_cast; try ring

theorem step_psi (qw : ℕ) (x : Env.Move S.X S.Off) (s : Fl S × Tbl) (n : ℕ) (hs : InvB S qw n s) :
    mean (hostU S a true x s) (fun r => Ψf S (qw * top S a.2) r.2.1) ≤ Ψf S (qw * top S a.2) s.1 := by
  obtain ⟨u, T⟩ := s
  have hL : u.L.length ≤ qw := le_trans (Nat.le_add_right _ _) hs.1
  simp only [hostU, under]
  rw [mean_map]
  by_cases hx : ∀ k msg g o, x ≠ .core (.open k msg g o)
  · refine mean_le _ fun r hr => le_of_eq ?_
    obtain ⟨-, -, h⟩ := lawWith_leaves (keeps S a x u hs.2) T r hr
    obtain ⟨hb, hss⟩ := h hx
    simp only [Ψf, hb, free, hss]
  · push Not at hx
    obtain ⟨k, msg, g, o, rfl⟩ := hx
    rcases ht : u.st.t with _ | t <;> rcases hss : u.st.sessions k with _ | e <;> simp only [hostB, ht, hss] <;>
      try simp
    by_cases hk : k < S.cap
    · simp only [hk, if_true]; exact open_psi S a qw k msg g o u t hss hk hL hs.2 T
    · simp [hk]
theorem step_inv (qw : ℕ) (x : Env.Move S.X S.Off) (s : Fl S × Tbl) (n : ℕ) (hn : (isWrite x).toNat ≤ n)
    (hs : InvB S qw n s) : ∀ r ∈ (hostU S a true x s).support, InvB S qw (n - (isWrite x).toNat) r.2 := fun r hr => by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨h1, h2, -⟩ := lawWith_leaves (keeps S a x s.1 hs.2) s.2 w hw
  have h1' : w.1.2.L.length ≤ s.1.L.length + (isWrite x).toNat := h1
  exact ⟨by show w.1.2.L.length + _ ≤ qw; have := hs.1; omega, h2⟩
theorem calls_none {β : Type} (p : Prog (Env.Move S.X S.Off) Env.Move.Reply β) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret _ => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp, fun r => ih r⟩
/-- **The flag.** It goes up at most with the chance `cap qw top`. -/
theorem bad_le (qw : ℕ) {β : Type} (p : Prog (Env.Move S.X S.Off) Env.Move.Reply β) (hc : Law.Calls isWrite p qw)
    (st : State S) (T : Tbl) :
    mean (lawWith (hostU S a true) p (⟨st, fun _ => none, [], false⟩, T)) (fun r => ind (r.2.1.bad = true)) ≤
      free S st * (qw * top S a.2) := by
  have := mean_lawWith_le_calls (h := hostU S a true) (o := fun _ => false) (δ := 0)
    (Ψ := fun s : Fl S × Tbl => Ψf S (qw * top S a.2) s.1) (Inv := InvB S qw) (c := isWrite)
    (fun x s n hn hs => step_inv S a qw x s n hn hs)
    (fun x s n _ hs => (step_psi S a qw x s n hs).trans (by simp)) (calls_none S p) hc
    (s := (⟨st, fun _ => none, [], false⟩, T)) ⟨by simp, fun z hz => (hz rfl).elim⟩
  refine le_trans (mean_mono _ fun r _ => ?_) (this.trans (by simp [Ψf]))
  exact le_self_add

/-! ## The step -/
def gameB (c : Bool) (𝒜 : Env.Adversary S α) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (hostB S a c) ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none, [], false⟩
  (fin r.1 r.2.st.t (Env.digests r.2.st.sessions)).via (look r.2.T)
theorem pr_of_lazy {p p' : Prg Prop} (h : lazy H p (fun _ => none) = lazy H p' fun _ => none) : Pr p = Pr p' := by
  rw [Pr, Pr, older.1, older.1, h]
theorem lazy_follow {σ τ : Type} (h : (x : Env.Move S.X S.Off) → σ → Prg (x.Reply × σ))
    (h' : (x : Env.Move S.X S.Off) → τ → Prg (x.Reply × τ)) (φ : τ → σ) (e : ∀ x t, h x (φ t) = (fun r => (r.1, φ r.2)) <$> h' x t)
    (p : Prog (Env.Move S.X S.Off) Env.Move.Reply α) (t : τ) (K : α × σ → Prg Prop) (T) :
    lazy H (p.serve h (φ t) >>= K) T = lazy H (p.serve h' t >>= fun r => K (r.1, φ r.2)) T := by
  rw [lazy_bind, lazy_bind, follows h h' φ (fun x t T => by rw [e]) p t T, lazyT_map, PMF.bind_map]
  rfl
theorem pr_env (𝒜 : Env.Adversary S α) : Env.chance S fin 𝒜 = Pr (gameB S fin false 𝒜) := by
  refine pr_of_lazy ?_
  show (unif (Rho × Mat)).bind (fun a => S.share.bind fun s => _) = (unif (Rho × Mat)).bind (fun a => S.share.bind fun s => _)
  exact congrArg _ (funext fun a => congrArg _ (funext fun s => lazy_follow S (Env.step S a) (hostB S a false) (drop S)
    (proj_env S a) (𝒜 a) ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none, [], false⟩ _ _))
theorem pr_clear (𝒜 : Env.Adversary S α) : Pr (clearGame S fin 𝒜) = Pr (gameB S fin true 𝒜) := by
  refine pr_of_lazy ?_
  show (unif (Rho × Mat)).bind (fun a => S.share.bind fun s => _) = (unif (Rho × Mat)).bind (fun a => S.share.bind fun s => _)
  exact congrArg _ (funext fun a => congrArg _ (funext fun s => lazy_follow S (clearStep S a) (hostB S a true) (drop S)
    (proj_clear S a) (𝒜 a) ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none, [], false⟩ _ _))

theorem free_start (s : Pair) : free S (⟨s, none, 0, fun _ => none⟩ : State S) = S.cap := by
  simp [free]
theorem clears_le {W : Widths} {eS μ : ℝ} (fit : S.Fit W eS μ) (𝒜 : Env.Adversary S α) (qw : ℕ)
    (hc : ∀ a, Law.Calls isWrite (𝒜 a) qw) :
    Pr (gameB S fin false 𝒜) ≤ Pr (gameB S fin true 𝒜) + S.cap * qw * μ := by
  rw [pr_eq, pr_eq]
  have key : oddsAt (gameB S fin false 𝒜) (fun _ => none) ≤
      oddsAt (gameB S fin true 𝒜) (fun _ => none) + S.cap * qw * ENNReal.ofReal μ := by
    unfold gameB
    simp only [oddsAt_sample]
    calc _ ≤ mean (unif (Rho × Mat)) (fun a => mean S.share fun s =>
            oddsAt ((𝒜 a).serve (hostB S a true) ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none, [], false⟩ >>= fun r =>
              (fin r.1 r.2.st.t (Env.digests r.2.st.sessions)).via (look r.2.T)) fun _ => none) +
            mean (unif (Rho × Mat)) (fun a => S.cap * qw * top S a.2) := by
          rw [← mean_add]
          refine mean_mono _ fun a _ => ?_
          have hs : mean S.share (fun _ : Pair => S.cap * qw * top S a.2) = S.cap * qw * top S a.2 := mean_const _ _
          rw [← hs, ← mean_add]
          refine mean_mono _ fun s _ => ?_
          rw [oddsAt_seq, oddsAt_seq, mean_lawWith_serve, mean_lawWith_serve]
          refine (mean_lawWith_until_bad (Bad := fun u : Fl S × Tbl => u.1.bad = true)
            (fun x u _ r hr => agree S a x u r (by simpa using hr)) (fun x u hu => stays S a x u hu) (𝒜 a) _
            fun r => mean_ind_le_one _ _).trans (add_le_add le_rfl ?_)
          refine (bad_le S a qw (𝒜 a) (hc a) _ _).trans (le_of_eq ?_)
          rw [free_start]; ring
      _ ≤ _ := by
          gcongr
          rw [mean_mul, mean_unif_prod]
          exact mul_le_mul_right (mean_le _ fun _ _ => fit.mass) _
  have f1 : oddsAt (gameB S fin true 𝒜) (fun _ => none) ≠ ⊤ := oddsAt_ne_top _ _
  have f2 : (S.cap : ℝ≥0∞) * qw * ENNReal.ofReal μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top
  calc (oddsAt (gameB S fin false 𝒜) fun _ => none).toReal
      ≤ (oddsAt (gameB S fin true 𝒜) (fun _ => none) + S.cap * qw * ENNReal.ofReal μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, f2⟩) key
    _ = _ := by
        rw [ENNReal.toReal_add f1 f2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal fit.mass_nonneg]
        simp
end ShortLived.Env.ClearsE

namespace ShortLived.Env.Steps
open Common ShortLived
theorem clears : Clears := fun S W eS μ fit α fin 𝒜 qw hc => by
  rw [ClearsE.pr_env S fin 𝒜, ClearsE.pr_clear S fin 𝒜]
  exact ClearsE.clears_le S fin fit 𝒜 qw hc
end ShortLived.Env.Steps
