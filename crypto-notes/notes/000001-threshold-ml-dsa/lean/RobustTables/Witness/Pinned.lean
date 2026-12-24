import RobustTables.Witness
import RobustTables.Witness.Signs.Most

/-! # A pin for progress

`Progress` is a claim on blame and on sound ends, which a rule that rests meets. Here the written rules are shown to work at each step, and to sign after an event under drawn keys. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Rows
open MoulinCores (bits)
open scoped ENNReal
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}

/-- Each of the `n` steps ran a batch or a list. -/
def Works (n : ℕ) (B : Books p) : Prop := B.batches.length + B.lists.length = n
/-- **The rule does not rest.** Take a setting that meets `Met` with `f ≤ 8`, any cheaters with at most `2^20` calls of each kind for each word, each function for `H`, each sampler, a key that
passes its test, and `n ≤ 2^30` steps under a cap of `36 n` or more. But for `2^-61` the end is sound, each step ran a batch or a list, and about half of them were lists. -/
theorem rule_works (h : Met p d X) (hf : p.f ≤ 8) {C C' : Finset p.Party} (fine : X.Fine C C' (bits 256)) {Z : X.Cheats} (hZ : EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20))
    {Q k n : ℕ} (k1 : 1 ≤ k) (k5 : k ≤ 5) (msg : Books p → Bytes) (hn : n ≤ 2 ^ 30) (cap : 36 * n ≤ Q) (H : Bytes → Out) (ν : Shares → PMF Pair) {key : Key} (hk : KeyTest key.2) :
    (ends C Z C' Q H ν key (rule X k msg) n).toOuterMeasure
      {r | ¬ (Sound C (rule X k msg) H key r.1.1 r.1.2 r.2.1 r.2.2 ∧ Works n r.1.1 ∧ Halved n r.1.1)} ≤ .ofReal (bits 61) := by
  have small := (card_le_card fine.sub).trans fine.card.le
  obtain ⟨-, calls, slip, -⟩ := progress_met h hf C small Z hZ Q k msg hn
  have unsound := (Main.progress p X C C' Z Q _ H ν key _ n _ _ _ fine calls).trans (ENNReal.ofReal_le_ofReal slip.le)
  have busy := ends_holds (P := Busy X Q k n) (fun c => session_busy h.laid h.ok k1 k5 msg c Q n) C C' Z H ν hk
  have works := ends_holds (next := rule X k msg) (Q := Q) (n := n) (P := fun B => B.tries ≤ 36 * n ∧ (36 * n ≤ Q → p.T ≤ #B.active → Works n B)) (fun c => by
    have := session_keeps h.laid (Q := Q) (next := rule X k msg) (I := fun t B => B.tries ≤ 36 * t ∧ (36 * t ≤ Q → p.T ≤ #B.active → Works t B))
      (fun t B a i => ⟨by omega, fun c hT => (a (rule_admitted h.laid k1 k5 msg B hT fun _ => by omega)).elim⟩) (fun t B b size r _ _ i _ => ?_) (fun t B l plan r _ _ i => ?_) c n
      (t := 0) (B := {}) ⟨le_rfl, fun _ _ => rfl⟩
    · rwa [Nat.zero_add] at this
    · have len : (X.attempts b).length = 36 := by simp [h.laid.attempts]
      have act : (B.afterBatch X b r).active ⊆ B.active := by cases r; exacts [suffer_active B _, Subset.rfl]
      have ⟨a₁, a₂, a₃⟩ : (B.afterBatch X b r).tries = B.tries + (X.attempts b).length ∧ (B.afterBatch X b r).batches.length = B.batches.length + 1 ∧
        (B.afterBatch X b r).lists = B.lists := by cases r <;> exact ⟨rfl, rfl, rfl⟩
      refine ⟨by omega, fun c hT => ?_⟩
      have := i.2 (by omega) (hT.trans (card_le_card act))
      unfold Works at this ⊢; rw [a₂, a₃]; omega
    · have act : (B.afterList l r).active ⊆ B.active := by
        cases r
        case event e _ => exact suffer_active { B with attempts := _, kits := _, coins := _, lists := _ } e
        all_goals exact Subset.rfl
      have ⟨a₁, a₂, a₃⟩ : (B.afterList l r).tries = B.tries ∧ (B.afterList l r).lists.length = B.lists.length + 1 ∧ (B.afterList l r).batches = B.batches := by
        cases r <;> exact ⟨rfl, rfl, rfl⟩
      refine ⟨by omega, fun c hT => ?_⟩
      have := i.2 (by omega) (hT.trans (card_le_card act))
      unfold Works at this ⊢; rw [a₂, a₃]; omega) C C' Z H ν hk
  rw [← mean_ind] at unsound ⊢
  refine (mean_ind_mono _ fun r hr bad sound => bad ?_).trans unsound
  have hT := enough_active h.ok small sound.blame
  exact ⟨sound, (works r hr).2 cap hT, (busy r hr).halved cap hT sound.events sound.lists⟩
/-- **Control: the rule that rests** is sound at each end of each run, and does no work. -/
theorem rest_idle (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) {n : ℕ} (hn : 1 ≤ n) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key) :
    ∀ r ∈ (ends C Z C' Q H ν key (fun _ => .rest) n).support, Sound C (fun _ => .rest) H key r.1.1 r.1.2 r.2.1 r.2.2 ∧ ¬ Works n r.1.1 := by
  have idle (k m) : session (X := X) k Q (fun _ => .rest) m {} = pure {} := by
    induction m with
    | zero => rfl
    | succ m ih => rw [session, if_neg (show ¬ Books.Admits {} X Q .rest from id), pure_bind]; exact ih
  have office : Holds free (· = {}) (coordinator X Q (fun _ => .rest) n) := Holds.seq _ fun | Option.none => Holds.pure rfl | Option.some k => by rw [Option.elim, idle]; exact Holds.pure rfl
  have run : Holds free (fun r => r.1.1 = {}) (played C C' Q key (together C Z Q (fun _ => .rest) n)) :=
    Holds.served (P := fun r : Books p × X.Net Z.σ => r.1 = {}) _ (Holds.served _ office _) _
  intro r hr
  have e : r.1.1 = {} := Holds.fixed (P := fun r : (Books p × X.Net Z.σ) × X.State × (Name → p.Party → Sent) => r.1.1 = {}) _
    (Holds.aside _ (Holds.aside _ (Holds.aside _ (run.bind fun r hr => Holds.seq _ fun _ => by exact hr)))) r hr
  rw [e]
  exact ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp [Books.given], Nat.zero_le _⟩, fun w => by simp [Works] at w; omega⟩

/-- The first batch ended with an event that counts `j` as late, and no list has `j` as a signer. -/
def After (j : p.Party) (B : Books p) : Prop := (∃ b e, B.batches.getLast? = some (b, .inl e) ∧ j ∈ e.late) ∧ ∀ y ∈ B.lists, j ∉ y.1.signers
namespace Rows
attribute [local irreducible] Holds in
theorem session_after {ε : ℝ} (hX : X.Ok ε) {j : p.Party} (k Q next) (n : ℕ) {B : Books p} (h : Silent.Late j B ∧ After j B) :
    Holds (Mute X j) (After j) (session k Q next n B) := by
  induction n generalizing B with
  | zero => exact Holds.pure h.2
  | succ n ih =>
    obtain ⟨h, ⟨b₀, e₀, last, m₀⟩, out⟩ := h
    unfold session
    dsimp only
    split
    · next a =>
      split
      · next b size e =>
        rw [e] at a
        refine (Holds.map (P' := fun B => Silent.Late j B ∧ After j B) ((prepare_spare hX (fun m => h.idle (a.2.1 m)) _ _).holds.mono fun r hr => ?_)).bind fun _ => ih
        have keep (x) : (x :: B.batches).getLast? = some (b₀, .inl e₀) := by rw [List.getLast?_cons, last]; rfl
        cases r; exacts [⟨h.suffer (hr.2 _ rfl), ⟨_, _, keep _, m₀⟩, out⟩, ⟨h, ⟨_, _, keep _, m₀⟩, out⟩]
      · next l plan e =>
        rw [e] at a
        refine (Holds.map (P' := fun B => Silent.Late j B ∧ After j B) ((serve_spare _ _ (fun m => h.idle (a.1 m)) _).mono fun r hr => ⟨h.afterList l hr, ?_⟩)).bind fun _ => ih
        cases r <;> exact ⟨⟨_, _, last, m₀⟩, List.forall_mem_cons.2 ⟨fun m => h.idle (a.1 m), out⟩⟩
      · exact (Holds.pure ⟨h, ⟨_, _, last, m₀⟩, out⟩).bind fun _ => ih
    · exact (Holds.pure ⟨h, ⟨_, _, last, m₀⟩, out⟩).bind fun _ => ih
theorem ran_after (h : Met p d X) {C : Finset p.Party} (C') {Q n : ℕ} (hn : 1 ≤ n) (cap : 36 * n ≤ Q) (msg ν) {key : Key} (hk : KeyTest key.2) :
    ∀ r ∈ (ranVerified C (mute X) C' Q ν key (single X msg) n).support, (∀ j ∈ C, After j r.1) ∧ r.2 ≤ n := by
  have hT : p.T ≤ #({} : Books p).active := enough_active h.ok (C := ∅) (Nat.zero_le _) (by simp)
  have e : single X msg {} = .batch (fresh X {}) 1 := if_neg fun e => e.2.2 rfl
  have one (j : C) (k) : Holds (Mute X j.1) (After j.1) (session k Q (single X msg) n {}) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [session, if_pos (single_admitted h.laid msg {} hT fun _ => show 0 + 36 ≤ Q by omega), e]
    refine (Holds.map (P' := fun B => Silent.Late j.1 B ∧ After j.1 B) ((prepare_ends (by rw [(fresh_mem h.laid hT).2]; simp [Books.active]) _ _).mono ?_)).bind
      fun _ => session_after h.ok _ _ _ _
    rintro _ ⟨e, rfl, m, z⟩
    have n : j.1 ∉ ∅ ∪ e.named := by simp [z]
    exact ⟨⟨mem_sdiff.2 ⟨mem_union_right _ m, n⟩, n, le_rfl⟩, ⟨_, e, rfl, m⟩, nofun⟩
  refine holds_law (Holds.bind (P := fun r : (Books p × X.Net (mute X).σ) × X.State => (∀ j ∈ C, After j r.1.1) ∧ r.1.1.lists.length ≤ n)
    (Holds.aside _ (Holds.aside _ (Holds.aside _ ?_))) fun r hr => Holds.map (Holds.map ?_)) _
  · rw [Firm.played, together, coordinator, serve_seq, order, serve_call, network, aloud, signers, play, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, serve_seq, serve_call]
    refine (key_shown C' Q hk _).bind fun r hr => Holds.served (P := fun r : Books p × X.Net (mute X).σ => (∀ j ∈ C, After j r.1) ∧ r.1.lists.length ≤ n) _ ?_ _
    simp only [LawfulMonad.bind_assoc, pure_bind, hr]
    refine Holds.seq _ fun _ => Holds.seq _ fun _ => Holds.serve (ok := fun x r => ∀ j : C, Mute X j.1 x r) (P := fun B : Books p => (∀ j ∈ C, After j B) ∧ B.lists.length ≤ n)
      (fun x N => Signs.holds_all fun j : C => network_mute j.2 (mute_quiet j.1) x N) (Signs.holds_and ?_ ?_) _
    · exact (Signs.holds_all fun j : C => Signs.holds_under (one j _) fun _ _ m => m j).mono fun B a j hj => a ⟨j, hj⟩
    · exact Signs.holds_under ((session_steady h.laid h.ok msg _ Q n).mono fun B i => i.few) fun _ _ _ => trivial
  · have len {α β : Type} (f : α → P β) (l : List α) : Holds free (·.length = l.length) (l.mapM f) := by
      induction l with
      | nil => exact rfl
      | cons a l ih => rw [List.mapM_cons]; exact Holds.seq _ fun _ => ih.bind fun _ e => Holds.pure (congrArg (· + 1) e)
    exact (len _ _).mono fun l e => ⟨hr.1, List.countP_le_length.trans (e.le.trans hr.2)⟩
end Rows

/-- **An event, and then signatures but for hints, under drawn keys.** Take one of the eight profiles of specs/frazil-robust.md, noise from the picked chains or exact noise, `H` as a random
oracle, a usable key that passes its test, cheaters that answer nothing, and `1 ≤ n ≤ 2^30` steps of the rule with lists of one position under a cap of `36 n` to `2^65`. At each end the first
batch has ended with an event on all cheaters and no list has one as a signer. With a chance of at least `0.348 - 458/n` a list has given a signature but for the count of hints, and the mean
number of such lists is at least `0.348 n - 458`. -/
def SignsAfterEventDrawn : Prop := ∀ x ∈ [(1, 2, 11), (2, 3, 12), (3, 5, 12), (4, 6, 12), (5, 7, 12), (6, 9, 12), (7, 10, 12), (8, 12, 12)],
  ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p), (p.N, p.f, p.T₁, p.T₂, X.digits) = (3 * x.1 + 1, x.1, x.2.1, 2 * x.1 + 1, x.2.2) ∧ Met p d X ∧
    ∀ ν ∈ [drawn 17 d, (exactNoise 17 p.dev · 0)], ∀ (C C' : Finset p.Party) (Q n : ℕ) (msg : Books p → Bytes) (key : Key),
      X.Fine C C' (bits 256) → 1 ≤ n → n ≤ 2 ^ 30 → 36 * n ≤ Q → Q ≤ 2 ^ 65 → Usable key → KeyTest key.2 →
      let μ := ranVerified C (mute X) C' Q ν key (single X msg) n
      (∀ r ∈ μ.support, ∀ j ∈ C, After j r.1) ∧ .ofReal (0.348 - 458 / n) ≤ μ.toOuterMeasure {r | 1 ≤ r.2} ∧ .ofReal (0.348 * n - 458) ≤ mean μ (·.2)
theorem signs_after_event_drawn : SignsAfterEventDrawn := by
  intro x hx
  obtain ⟨p, d, X, e, h, -, all⟩ := verified_on_all_rows x hx
  refine ⟨p, d, X, e, h, fun ν hν C C' Q n msg key fine n1 hn cap hQ hk ht => ?_⟩
  have many := (all ν hν).2 C C' (mute X) Q n msg key fine (fun _ _ => ⟨trivial, trivial, trivial⟩) hn cap hQ hk ht
  have ends := ran_after h (C := C) C' n1 cap msg ν ht
  refine ⟨fun r hr => (ends r hr).1, ?_, many⟩
  have pos : (0 : ℝ) < n := by exact_mod_cast n1
  have top : mean (ranVerified C (mute X) C' Q ν key (single X msg) n) (·.2) ≤ n * mean (ranVerified C (mute X) C' Q ν key (single X msg) n) fun r => ind (1 ≤ r.2) := by
    rw [← mean_mul]
    refine mean_mono _ fun r hr => ?_
    by_cases c : 1 ≤ r.2
    · rw [ind_pos c, mul_one]; exact_mod_cast (ends r hr).2
    · rw [show r.2 = 0 by omega, Nat.cast_zero]; exact zero_le
  rw [← mean_ind]
  refine (ENNReal.mul_le_mul_iff_right (a := n) (by exact_mod_cast pos.ne') (ENNReal.natCast_ne_top n)).1 (le_trans (le_of_eq ?_) (many.trans top))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul pos.le]
  congr 1; field_simp

end RobustTables.Witness
