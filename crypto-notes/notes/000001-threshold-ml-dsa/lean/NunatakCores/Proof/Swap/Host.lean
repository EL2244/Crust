import NunatakCores.Proof.Late.Room
import Common.Tools.Encoding
/-! # The host that writes challenges over the hash, under a fixed function -/
noncomputable section
namespace NunatakCores.Swap
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} (g : Bytes → Out) (Q : ℕ) (k : Public)

variable (p) in
abbrev St := (Seen p × (Name → Outcome)) × List Bytes × Table
def progHost (settle : Settle p) (x : Bytes ⊕ Ask p) (s : St p) : PMF (Two (fun _ => Out) Ask.Reply x × St p) :=
  fixed (V := fun _ => Out) g (simHost (programmed Q fun _ => settle) k x s)
/-- The hash as the adversary sees it. -/
def rd (T : Table) (x : Bytes) : Out := (T x).getD (g x)
theorem fixed_read (T : Table) (x : Bytes) : fixed (V := fun _ => Out) g (read T x) = .pure (rd g T x) := by
  unfold KeyOnly.read rd
  cases T x <;> rfl
def muT (T : Table) (pk : PK) (msg : Bytes) : Bytes := take 64 (rd g T (take 64 (rd g T pk.encode) ++ msg))
theorem fixed_digest (T : Table) (pk : PK) (msg : Bytes) :
    fixed (V := fun _ => Out) g (digest (read T) pk msg) = .pure (muT g T pk msg) := by
  simp only [digest, fixed_seq, fixed_read, PMF.pure_bind, fixed_ret, muT]
/-- The first 48 bytes. -/
def seedOf (o : Out) : Seed := fun i => o (i.castLE (by norm_num))
/-- The replies to all calls but a settling. -/
def plainLaw : (x : Ask p) → Seen p → (Name → Outcome) → PMF x.Shows
  | .key, _, _ => pure k
  | .nonce .., _, _ => unif _
  | .block .., _, _ => pure ()
  | .enter .., _, _ => (unif _).map p.cells
  | .showNonce n, s, _ => (s.births n).again
  | .showBlock b, s, _ => newCore (s.named b)
  | .spoil a, s, _ => (p.fill (s.tries a).own >>= (s.tries a).setting.behind k.1.2).map fun x => (x.items, x.dither)
  | .settle .., _, _ => pure (0, 0)
  | .low a b c, s, O => (if (s.tries a).chal = some c then pure (O a).1.2.1 else unif _ : PMF (Vec 6 Fq)).map (onSlot b)
  | .resp a c, s, O => if (s.tries a).chal = some c then pure (O a).1.2.2 else unif _
  | .release a, _, O => pure (O a).2
def Settles : Ask p → Prop | .settle .. => True | _ => False
/-- Reply and state after a settling with the value `o` and the outcome `y`. -/
def settled (a : Name) (msg : Bytes) (ρ : Round p) (s : St p) (o : Out) (y : Outcome) : Option (High × Chal) × St p :=
  let r := (y.1.1, sampleInBall (g (List.ofFn (seedOf o))))
  (some r, (s.1.1.note (.settle a msg ρ) r, update s.1.2 a y), msg :: s.2.1,
    update s.2.2 (muT g s.2.2 k.pk msg ++ w1Encode y.1.1) (some o))

variable (settle : Settle p) {Q}
theorem host_hash (x : Bytes) (s : St p) : progHost g Q k settle (.inl x) s = .pure (rd g s.2.2 x, s) := by
  simp only [progHost, simHost, fixed_fmap, fixed_read, PMF.pure_map]
theorem host_no {x : Ask p} {s : St p} (h : ¬ s.1.1.Allows Q x) : progHost g Q k settle (.inr x) s = .pure (none, s) := by
  simp only [progHost, simHost, if_neg h]; rfl
theorem fixed_quiet {β γ σ : Type} (l : PMF γ) (f : γ → β) (n : β → σ) (u : List Bytes × Table) :
    fixed (V := fun _ => Out) g (do
      let r ← ((fun r : (β × Writes) × Unit => ((some r.1.1, r.1.2), n r.1.1)) <$> ((fun v => ((f v, []), ())) <$> sample l :
        Prog Seed (fun _ => Out) _)).via fun ct => (call (List.ofFn ct) : P Out)
      pure (r.1.1, r.2, ← record k.pk r.1.2 u)) = (l.map f).map fun r => (some r, n r, u) := by
  rw [PMF.map_comp]; rfl
theorem host_plain {x : Ask p} {s : St p} (h : s.1.1.Allows Q x) (n : ¬ Settles x) : progHost g Q k settle (.inr x) s =
    (plainLaw k x s.1.1 s.1.2).map fun r => (some r, (s.1.1.note x r, s.1.2), s.2) := by
  simp only [progHost, simHost, if_pos h]
  cases x with
  | settle => exact (n trivial).elim
  | key | block | release => refine Eq.trans ?_ (PMF.pure_map _ _).symm; rfl
  | nonce | showNonce | showBlock => rfl
  | enter a π R => exact fixed_quiet g k _ p.cells (fun r => (s.1.1.note (.enter a π R) r, s.1.2)) _
  | spoil a => exact fixed_quiet g k _ (fun x : Draw p => (x.items, x.dither)) (fun r => (s.1.1.note (.spoil a) r, s.1.2)) _
  | low a b c => exact fixed_quiet g k _ (onSlot b) (fun r => (s.1.1.note (.low a b c) r, s.1.2)) _
  | resp a c => rfl
theorem host_settle {a msg ρ} {s : St p} (h : s.1.1.Allows Q (.settle a msg ρ)) : progHost g Q k settle (.inr (.settle a msg ρ)) s =
    (unif Out).bind fun o => (settle ((s.1.1.tries a).number.getD 0) { s.1.1.tries a with round := ρ }
      (sampleInBall (g (List.ofFn (seedOf o))))).map (settled g k a msg ρ s o) := by
  simp only [progHost, simHost, if_pos h]
  refine congrArg (unif Out).bind (funext fun o => congrArg (PMF.bind _) (funext fun y => ?_))
  show fixed (V := fun _ => Out) g ((digest (read s.2.2) k.pk msg >>= fun mu => pure (msg :: s.2.1, put s.2.2 mu [(y.1.1, o)])) >>=
    fun l => pure (_, _, l)) = _
  simp only [fixed_seq, fixed_digest, PMF.pure_bind, fixed_ret]
  rfl

/-! ## What holds along a run -/
variable (Q) in
structure Fine (s : St p) : Prop where
  wf : s.1.1.Wf Q
  logged : s.1.1.Logged
  log : s.2.1 = s.1.1.signed
  table : ∀ x, x.length ≠ 832 → s.2.2 x = none
theorem Fine.start : Fine Q ((({} : Seen p), fun _ => (0, none)), [], fun _ => none) := ⟨.start Q, .start, rfl, fun _ _ => rfl⟩
theorem length_point (T : Table) (pk : PK) (msg : Bytes) (w : High) : (muT g T pk msg ++ w1Encode w).length = 832 := by
  rw [List.length_append, muT, length_take64, length_w1Encode]
variable {g k} in
theorem Fine.settled {a msg ρ} {s : St p} (f : Fine Q s) (h : s.1.1.Allows Q (.settle a msg ρ)) (o y) :
    Fine Q (settled g k a msg ρ s o y).2 :=
  ⟨f.wf.note h _, f.logged.note f.wf h _, congrArg (msg :: ·) f.log, fun x n => by
    have : x ≠ muT g s.2.2 k.pk msg ++ w1Encode y.1.1 := fun e => n (e ▸ length_point ..)
    exact (update_of_ne this ..).trans (f.table x n)⟩
theorem signed_plain {x : Ask p} (n : ¬ Settles x) (s : Seen p) (r : x.Shows) : (s.note x r).signed = s.signed := by
  cases x with
  | settle => exact (n trivial).elim
  | _ => rfl
theorem Settles.cases (x : Ask p) : ¬ Settles x ∨ ∃ a msg ρ, x = .settle a msg ρ := by
  cases x with
  | settle a msg ρ => exact .inr ⟨a, msg, ρ, rfl⟩
  | _ => exact .inl id
/-- A step keeps the state, or notes an allowed call. -/
theorem host_support {P : St p → Prop} (x : Bytes ⊕ Ask p) (s : St p) (h0 : P s)
    (h1 : ∀ y r, s.1.1.Allows Q y → ¬ Settles y → P ((s.1.1.note y r, s.1.2), s.2))
    (h2 : ∀ a msg ρ o y, s.1.1.Allows Q (.settle a msg ρ) → P (settled g k a msg ρ s o y).2) :
    ∀ r ∈ (progHost g Q k settle x s).support, P r.2 := by
  intro r hr
  rcases x with x | x
  · rw [host_hash, PMF.mem_support_pure_iff] at hr; rw [hr]; exact h0
  by_cases h : s.1.1.Allows Q x
  · rcases Settles.cases x with n | ⟨a, msg, ρ, rfl⟩
    · rw [host_plain g k settle h n, PMF.mem_support_map_iff] at hr
      obtain ⟨y, -, rfl⟩ := hr
      exact h1 x y h n
    · rw [host_settle g k settle h, PMF.mem_support_bind_iff] at hr
      obtain ⟨o, -, hr⟩ := hr
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact h2 a msg ρ o y h
  · rw [host_no g k settle h, PMF.mem_support_pure_iff] at hr; rw [hr]; exact h0
theorem host_fine (x : Bytes ⊕ Ask p) (s : St p) (f : Fine Q s) : ∀ r ∈ (progHost g Q k settle x s).support, Fine Q r.2 :=
  host_support g k settle x s f
    (fun _ r h n => ⟨f.wf.note h r, f.logged.note f.wf h r, f.log.trans (signed_plain n _ r).symm, f.table⟩)
    fun _ _ _ o y h => f.settled h o y

/-- Attempt `j` is settled. -/
def Done (j : ℕ) (s : St p) : Prop := ∃ a, (s.1.1.tries a).number = some j ∧ (s.1.1.tries a).chal ≠ none
theorem host_done (j : ℕ) (x : Bytes ⊕ Ask p) (s : St p) (d : Done j s) : ∀ r ∈ (progHost g Q k settle x s).support, Done j r.2 := by
  obtain ⟨a, e, c⟩ := d
  refine host_support g k settle x s ⟨a, e, c⟩ (fun y r h n => ⟨a, ?_⟩) fun b msg ρ o y h => ⟨a, ?_⟩
  · cases y with
    | settle => exact (n trivial).elim
    | enter b π R =>
      have : a ≠ b := fun z => by have := h.1; rw [← z, e] at this; cases this
      simpa only [Seen.note, update_of_ne this] using And.intro e c
    | _ => exact ⟨e, c⟩
  · have : a ≠ b := fun z => c (z ▸ h.2.1)
    simpa only [settled, Seen.note, update_of_ne this] using And.intro e c
/-- Two rules for outcomes give one step, unless they differ at the number of an attempt that is settled in it. -/
theorem host_congr {settle' : Settle p} (x : Bytes ⊕ Ask p) (s : St p)
    (e : ∀ a msg ρ, x = .inr (.settle a msg ρ) → s.1.1.Allows Q (.settle a msg ρ) →
      settle ((s.1.1.tries a).number.getD 0) = settle' ((s.1.1.tries a).number.getD 0)) :
    progHost g Q k settle x s = progHost g Q k settle' x s := by
  rcases x with x | x
  · rw [host_hash, host_hash]
  by_cases h : s.1.1.Allows Q x
  · rcases Settles.cases x with n | ⟨a, msg, ρ, rfl⟩
    · rw [host_plain g k _ h n, host_plain g k _ h n]
    · rw [host_settle g k _ h, host_settle g k _ h, e a msg ρ rfl h]
  · rw [host_no g k _ h, host_no g k _ h]
/-- A call settles attempt `j`, which was not settled, or it does not read the rule at `j`. -/
theorem settles_cases (j : ℕ) (x : Bytes ⊕ Ask p) {s : St p} (f : Fine Q s) :
    (∀ a msg ρ, x = .inr (.settle a msg ρ) → s.1.1.Allows Q (.settle a msg ρ) → (s.1.1.tries a).number.getD 0 ≠ j) ∨
    ∃ a msg ρ, x = .inr (.settle a msg ρ) ∧ s.1.1.Allows Q (.settle a msg ρ) ∧ (s.1.1.tries a).number.getD 0 = j ∧ ¬ Done j s ∧
      ∀ o y, Done j (settled g k a msg ρ s o y).2 := by
  by_cases h : ∃ a msg ρ, x = .inr (.settle a msg ρ) ∧ s.1.1.Allows Q (.settle a msg ρ) ∧ (s.1.1.tries a).number.getD 0 = j
  · obtain ⟨a, msg, ρ, e, h, n⟩ := h
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (f.wf.entered h.1)
    obtain rfl : i = j := by rwa [hi] at n
    refine .inr ⟨a, msg, ρ, e, h, n, fun ⟨b, e1, e2⟩ => e2 (f.wf.unique a b i hi e1 ▸ h.2.1), fun o y => ⟨a, ?_⟩⟩
    simp [settled, Seen.note, hi]
  · exact .inl fun a msg ρ e h' n => h ⟨a, msg, ρ, e, h', n⟩
end NunatakCores.Swap
