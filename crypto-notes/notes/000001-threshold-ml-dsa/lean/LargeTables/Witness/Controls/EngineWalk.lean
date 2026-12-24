import LargeTables.Witness.Controls.EngineLeaks

/-! # Controls for the engine: a whole run of the one holder

The environment hands each message back as the reply. Only the slices of round 2 are its own choice. -/
noncomputable section
namespace LargeTables.Witness.Controls
open Finset Function Classical Common SeedEngine LargeTables.Setting LargeTables.Proof
open scoped ENNReal

variable {G : Setting} [Unique G.H] [Unique G.Rg]
/-- The message as a reply. -/
def back : G.Sent → G.Reply
  | .note n => .notes fun _ => n | .level a => .level a | .form _ a o => .form 0 (fun _ => a) fun ρ _ => o ρ | .blind a => .blind a
  | .last _ a => .last 0 fun _ => a | _ => .echo 0
def backs : ℕ → G.Sent → Prog G.Call (Call.Ans G) G.Sent
  | 0, m => pure m
  | n + 1, m => do backs n (← call (R := Call.Ans G) (Call.reply default 1 (back m)))
/-- Two rounds, one level. -/
structure Short (P : G.Program) : Prop where
  depth : P.depth = 2
  rings : P.rings = univ
  level : (P.blocks default).length = 1
  shown : ∀ d, G.shown d = univ
  top : 1 ≤ G.top
variable {P : G.Program} {X : G.Profile}
theorem Short.height (h : Short P) : P.height = 1 := by simp [Program.height, h.rings, h.level]
theorem Short.mem (h : Short P) (ρ) : ρ ∈ P.rings := h.rings ▸ mem_univ _
theorem no_other : (univ : Finset G.H).erase default = ∅ := by simp
/-- The state of the run after k replies. -/
def at' (P : G.Program) (rid : G.Dg) (priv : G.Priv) (given : (ρ : G.Rg) → G.Wire ρ → G.P ρ) (k : ℕ) (sl : G.Pts) (seen : G.Seen) (now : G.Dg)
    (note : G.Mac) (c : G.Coins) : G.Live := ⟨P, rid, priv, given, k, sl, seen, now, note, c⟩
section Takes
variable (h : Short P) (t : G.Table) (rid : G.Dg) (priv : G.Priv) (given : (ρ : G.Rg) → G.Wire ρ → G.P ρ) (sl : G.Pts) (now : G.Dg)
  (note : G.Mac) (c : G.Coins)
include h
theorem take_two (y : G.Pts) : (at' P rid priv given 1 0 [] rid 0 0).take t default (.slices 0 y) =
    (fun n => some (at' P rid priv given 2 (fun ρ x => if P.slice x = 2 then y ρ x else 0) [] rid n 0)) <$> sample (unif G.Mac) := by
  simp [Live.take, at', h.depth, no_other]
  congr!
theorem take_notes : let L := at' P rid priv given 2 sl [] now note c
    L.take t default (back (L.message t default)) = (fun a : G.Dg × G.Coins => some (at' P rid priv given 3 sl [(.notes fun _ => note, a.2)] a.1 note c)) <$>
      call (Hash.chain 0 now (.notes fun _ => note)) := by
  simp [Live.take, at', Live.message, h.depth, back, Live.chain]
theorem take_level (v) : let L := at' P rid priv given 3 sl [v] now note c
    ∃ e, (∀ m, e default m = (P.levelTerm default (L.points t default) [v] 0 default m).getD 0) ∧ L.take t default (back (L.message t default)) = (fun a : G.Dg × G.Coins => if Meets (G.kind default).node (a.2 default).2 then none else
      some (at' P rid priv given 4 sl [v, (.level e, a.2)] a.1 note c)) <$> call (Hash.chain 1 now (.level e)) := by
  refine ⟨fun ρ m => (P.levelTerm default ((at' P rid priv given 3 sl [v] now note c).points t default) [v] 0 ρ m).getD 0, fun m => rfl, ?_⟩
  simp [Live.take, at', Live.message, h.depth, h.height, back, Live.chain, Live.levels, padded, no_other, h.rings, h.level, Seen.coins, show 0 < G.top from h.top,
    Unique.exists_iff]
theorem take_echo (v) : let L := at' P rid priv given 4 sl v now note c
    L.take t default (back (L.message t default)) = (fun c' : G.Coins => some (at' P rid priv given 5 sl v now note c')) <$> call (Hash.form now) := by
  simp [Live.take, at', Live.message, h.depth, h.height, back, Live.levels, no_other]
theorem listAt_one {ρ} (d) (y : G.Ver) (z) : listAt (G := G) ρ d (fun _ => y) z = y ρ := by simp [listAt, Points.weight, h.shown]
theorem take_form (v) : let L := at' P rid priv given 5 sl v now note c
    ∃ y, L.message t default = .form 0 y (P.openTerm (L.points t default) v (L.drafts t default)) ∧ let e := Pub.opened (fun _ => y) fun ρ _ => P.openTerm (L.points t default) v (L.drafts t default) ρ
      L.take t default (back (L.message t default)) = (fun a : G.Dg × G.Coins => some (at' P rid priv given 6 sl (v ++ [(e, a.2)]) a.1 note c)) <$> call (Hash.chain v.length now e) := by
  intro L
  have m : L.message t default = .form 0 (L.listed t default false) (P.openTerm (L.points t default) v (L.drafts t default)) := by
    simp only [Live.message, L, at', h.depth, h.height, Live.levels]
    simp; funext l; simp [Subsingleton.elim l default]
  have k : L.computed G.f' (fun _ => L.listed t default false) = fun _ => L.listed t default false := by
    funext l ρ; exact (if_pos (h.mem ρ)).trans (listAt_one h ..)
  refine ⟨_, m, ?_⟩
  rw [m, back, Live.take, if_pos ⟨by simp [L, at', Live.levels, h.depth, h.height], by rw [Live.Holds, k]; simp [no_other]⟩, k]
  simp [Live.chain, L, at']
theorem take_blind (v) : let L := at' P rid priv given 6 sl v now note c; let e := Pub.blind (P.blindTerm default (L.points t default) v L.opened)
    L.take t default (back (L.message t default)) = (fun a : G.Dg × G.Coins => some (at' P rid priv given 7 sl (v ++ [(e, a.2)]) a.1 note c)) <$> call (Hash.chain v.length now e) := by
  simp [Live.take, at', Live.message, h.depth, h.height, back, Live.levels, Live.chain, padded, no_other, h.mem]
theorem take_last (v) : let L := at' P rid priv given 7 sl v now note c
    P.lastPoint (L.points t default) default + L.blinded default = 0 → L.take t default (back (L.message t default)) = pure (some (at' P rid priv given 8 sl v now note c)) := by
  intro L z
  have m : ∃ a, L.message t default = .last a (L.listed t default true) := ⟨_, by simp only [Live.message, L, at', h.depth, h.height, Live.levels]; simp; rfl⟩
  have k : L.computed G.f (fun _ => L.listed t default true) = fun _ => L.listed t default true := by
    funext l ρ; exact (if_pos (h.mem ρ)).trans (listAt_one h ..)
  obtain ⟨a, m⟩ := m
  rw [m, back, Live.take, if_pos ⟨by simp [L, at', Live.levels, h.depth, h.height], by rw [Live.Holds, k]; simp [no_other],
    fun ρ _ => by rw [listAt_one h, Subsingleton.elim ρ default]; exact z⟩]
  rfl
end Takes

/-- The run of the holder is live in the state L, on the table t. -/
def Here (s : G.Real) (t : G.Table) (L : G.Live) : Prop := s.parties.runs default 1 = .live L ∧ s.parties.table ∅ ∅ L.prog = t
/-- A reply that makes one call or one draw q, and goes on or stops. -/
theorem mean_step {β : Type} {s : G.Real} {t : G.Table} {L : G.Live} (hL : Here s t L) {e : G.Reply} {q : G.Code β} {g : β → Option G.Live}
    (hq : L.take t default e = g <$> q) (T) (φ : G.Sent × G.State → ℝ≥0∞) (ψ : β × Tab (Hash.Ans G) → ℝ≥0∞) (one : ∀ b T', g b = none → 1 ≤ ψ (b, T')) (le : ∀ r, φ r ≤ 1)
    (h : ∀ b T' L', g b = some L' → L'.prog = L.prog ∧ L'.taken ≠ L.levels + 4 ∧ ∀ s', Here s' t L' → φ (L'.message t default, s', T') ≤ ψ (b, T')) :
    mean (host ∅ X (.reply default 1 e) (s, T)) φ ≤ mean (lawWith (ro (Hash.law G)) q T) ψ := by
  obtain ⟨mem, e'⟩ := host_reply (C' := ∅) (X := X) (s := (s, T)) hL.1 e
  rw [e', mean_map, hL.2, hq, mean_lawWith_map]
  refine mean_mono _ fun p _ => ?_
  rcases e₁ : g p.1 with _ | L'
  · exact (le _).trans (one _ _ e₁)
  · obtain ⟨a, b, c⟩ := h p.1 p.2 L' e₁
    simp only [Live.after, if_neg b]
    exact c _ ⟨put_self .., a ▸ hL.2⟩
/-- The mean of ε on coins with W and 1 on the others. -/
def chance (G : Setting) (W : G.Coins → Prop) (ε : ℝ≥0∞) : ℝ≥0∞ := mean (unif (G.Dg × G.Coins)) fun a => if W a.2 then ε else 1
theorem chance_all {W : G.Coins → Prop} (h : ∀ c, W c) (ε) : chance G W ε ≤ ε := mean_le _ fun _ _ => (if_pos (h _)).le
theorem three_le' (h : Short P) (W : G.Coins → Prop) {α : Type} {s : G.Real} {t rid priv given sl note T} (hs : Here s t (at' P rid priv given 2 sl [] rid note 0))
    (hT : ∀ i g e, T (Hash.chain i g e) = none) (k : G.Sent → Prog G.Call (Call.Ans G) α) (φ : α × G.State → ℝ≥0∞) (le : ∀ r, φ r ≤ 1)
    (z : ∀ s' T' v e ζ now c, let L := at' P rid priv given 5 sl [v, (.level e, ζ)] now note c; W v.2 → Here s' t L →
      (∀ m, e default m = (P.levelTerm default (L.points t default) [v] 0 default m).getD 0) → ¬ Meets (G.kind default).node (ζ default).2 →
      mean (lawWith (host ∅ X) (k (L.message t default)) (s', T')) φ = 0) :
    mean (lawWith (host ∅ X) (backs 3 ((at' P rid priv given 2 sl [] rid note 0).message t default) >>= k) (s, T)) φ ≤ chance G W (.ofReal (15 * P.load)) := by
  have lv : ∀ n sl v now c, (at' P rid priv given n sl v now note c).levels = 4 := fun _ _ _ _ _ => by simp [Live.levels, at', h.depth, h.height]
  have b (A : Prog G.Call (Call.Ans G) α) (u) : mean (lawWith (host ∅ X) A u) φ ≤ 1 := mean_le_one _ le
  simp only [backs, bind_assoc, pure_bind, mean_lawWith_call_seq]
  refine (mean_step hs (take_notes h t rid priv given sl rid note 0) T _ (fun r => if W r.1.2 ∧ ∀ g e, r.2 (Hash.chain 1 g e) = none then .ofReal (15 * P.load) else 1)
    nofun (fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => b ..) ?_).trans ?_
  · rintro a T' _ ⟨⟩
    refine ⟨rfl, by rw [lv]; simp [at'], fun s' hs' => ?_⟩
    split_ifs with f; swap
    · exact mean_le_one _ fun _ => mean_le_one _ fun _ => b ..
    obtain ⟨e, he, hq⟩ := take_level h t rid priv given sl a.1 note 0 (.notes fun _ => note, a.2)
    refine (mean_step hs' hq T' _ (fun r => ind (Meets (G.kind default).node (r.1.2 default).2)) (fun a' _ n => ?_) (fun _ => mean_le_one _ fun _ => b ..) ?_).trans ?_
    · split_ifs at n with m; exact (ind_pos m).ge
    · intro a' T'' L' n
      split_ifs at n with m; cases n
      refine ⟨rfl, by rw [lv]; simp [at'], fun s'' hs'' => ?_⟩
      refine (mean_step hs'' (take_echo h t rid priv given sl a'.1 note 0 _) T'' _ (fun _ => 0) nofun (fun _ => b ..) ?_).trans (by simp)
      rintro c T₃ _ ⟨⟩
      exact ⟨rfl, by rw [lv]; simp [at'], fun s₃ h₃ => (z s₃ T₃ _ e a'.2 a'.1 c f.1 h₃ he m).le⟩
    · rw [lawWith_call, ro_none _ (f.2 ..), mean_map]
      refine le_trans (mean_mono _ fun a _ => ind_mono fun m => ⟨default, h.rings ▸ mem_univ _, trivial, m⟩) (mean_meets_any P fun _ => True)
  · rw [lawWith_call, ro_none _ (hT ..), mean_map]
    refine mean_mono _ fun a _ => (if_congr (and_iff_left fun g e => ?_) rfl rfl).le
    exact (update_of_ne (by simp) ..).trans (hT ..)
theorem three_le (h : Short P) {α : Type} {s : G.Real} {t rid priv given sl note T} (hs : Here s t (at' P rid priv given 2 sl [] rid note 0))
    (hT : ∀ i g e, T (Hash.chain i g e) = none) (k : G.Sent → Prog G.Call (Call.Ans G) α) (φ : α × G.State → ℝ≥0∞) (le : ∀ r, φ r ≤ 1)
    (z : ∀ s' T' v e ζ now c, let L := at' P rid priv given 5 sl [v, (.level e, ζ)] now note c; Here s' t L →
      (∀ m, e default m = (P.levelTerm default (L.points t default) [v] 0 default m).getD 0) → ¬ Meets (G.kind default).node (ζ default).2 →
      mean (lawWith (host ∅ X) (k (L.message t default)) (s', T')) φ = 0) :
    mean (lawWith (host ∅ X) (backs 3 ((at' P rid priv given 2 sl [] rid note 0).message t default) >>= k) (s, T)) φ ≤ .ofReal (15 * P.load) :=
  (three_le' h (fun _ => True) hs hT k φ le fun s' T' v e ζ now c _ => z s' T' v e ζ now c).trans (chance_all (fun _ => trivial) _)

end LargeTables.Witness.Controls
