import Glaze.Finer.Game.Proof.Generated.PlantWritesDefs
-- A copy of `Glaze.Game.Proof.Generated.PlantWritesPlain` for cells of 11 bits and more signers.
/-! # Writing a deal into the oracles: the calls that are answered alike at both levels -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {σ : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ}
namespace Plain

/-- The calls that read cells of a deal. -/
def loud : (Hash₃ Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ → Bool
  | .inl (.inr (.coin ..)) | .inl (.inr (.commit ..)) | .inl (.inr (.digest ..)) => false | .inl (.inr _) => true | _ => false
variable (C) in
/-- A host that agrees with the levels 3 and 4 on the other calls. -/
def calm (i : Party Γ.ρ) : (y : (Hash₃ Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ) → Mach Γ R → OnHash Γ (Two (Hashes₅ Γ) Ask₅.Ans y × Mach Γ R)
  | .inl (.inl z), m => (·, m) <$> call z
  | .inl (.inr (.digest v U s)), m => if C ⊆ U.1 then
      (fun r => (r.1, { m with hidden := r.2 })) <$> cell m.hidden (v, U) (sample (Common.unif Dig)) else m.read (.digest v U s)
  | .inl (.inr z), m => (·, m) <$> sample z.law
  | .inr x, m => m.ask C (some i) x
theorem low_calm {k : ℕ} (hk : 3 ≤ k) (i v y) (m : Mach Γ R) (h : ¬ loud y) : low C k i v y m = calm C i y m := by
  have h2 : 2 ≤ k := by omega
  rcases y with (z | z) | x
  · rfl
  · cases z <;> first | exact (h rfl).elim | (simp only [low, calm, hk, h2, true_and, if_true]; try rfl)
  · rfl
theorem read_strip (z) (m : Mach Γ R) : (fun r => (r.1, strip r.2)) <$> m.read z = (strip m).read z := by
  unfold Mach.read
  rw [show (strip m).table z = m.table z from rfl]
  cases m.table z <;> rfl
theorem ask_strip (c x) (m : Mach Γ R) : (fun r => (r.1, strip r.2)) <$> m.ask C c x = (strip m).ask C c x := by
  simp only [Mach.ask, Functor.map_map]; rfl
theorem calm_strip (i y) (m : Mach Γ R) : (fun r => (r.1, strip r.2)) <$> calm C i y m = calm C i y (strip m) := by
  rcases y with (z | z) | x
  · rfl
  · cases z <;> try rfl
    simp only [calm]; split
    · simp only [Functor.map_map]; rfl
    · exact read_strip ..
  · exact ask_strip ..
/-- Only the board, the hidden digests and points that are no cells of a deal have changed. -/
def Frame (m m' : Mach Γ R) : Prop := ∃ T b d, m' = { m with table := T, board := b, hidden := d } ∧ ∀ z, (Cell.ora z).Lazy → T z = m.table z
theorem calm_frame (m₀ : Mach Γ R) (i y) (m) (h : Frame m₀ m) : Leaves (fun r => Frame m₀ r.2) (calm C i y m) := by
  have keep {β : Type} (p : OnHash Γ β) : Leaves (fun r => Frame m₀ r.2) ((·, m) <$> p) := leaves_map (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => h
  obtain ⟨T, b, d, rfl, e⟩ := id h
  rcases y with (z | z) | x
  · exact keep _
  · cases z <;> try exact keep _
    next v U s =>
    simp only [calm]; split
    · exact leaves_map (leaves_all (P := fun _ => True) _ fun _ => trivial) fun r _ => ⟨T, b, r.2, rfl, e⟩
    · unfold Mach.read
      rcases c : T (.digest v U s) with _ | a
      · simp only [c]
        exact fun a => ⟨update T (.digest v U s) (some a), b, d, rfl, fun z l => (update_of_ne (by rintro rfl; exact l) ..).trans (e z l)⟩
      · simp only [c]; exact h
  · exact leaves_map (leaves_all (P := fun _ => True) _ fun _ => trivial) fun r _ => ⟨T, r.2, d, rfl, e⟩

/-- The operations that run the party's code and read no cell of a deal. -/
def Coded : Op₅ Γ → Prop | .ora _ | .coin _ | .commit .. | .open _ => False | _ => True
theorem calls_across {Q ι α : Type} {A : Q → Type} [Fintype ι] {o : Q → Bool} {f : ι → Prog Q A α} (h : ∀ j, (f j).Calls o 0) :
    (across f).Calls o 0 := .map (by simpa using Prog.Calls.each fun k => h ((Fintype.equivFin ι).symm k))
theorem quiet (i run) (x : Op₅ Γ) (h : Coded x) (s) : (operate₅ test i run x s).Calls loud 0 := by
  have ask (x : Ask₅ Γ) : (ask₅ x).Calls loud 0 := .call_zero rfl 0
  cases x with
  | ora | coin | commit | «open» => exact h.elim
  | sign | check => exact .map (ask _)
  | toss => exact .sample_bind fun c => .map (.call_zero rfl 0)
  | deal v => exact .sample_bind fun x => .bind (b := 0) (calls_across fun _ => .ite (ask _) (.pure ..)) fun _ => .pure ..
  | digests v =>
    refine .bind (b := 0) (calls_across fun _ => .ite (.pure ..) (ask _)) fun seeds => .ite (.map (calls_across fun U => ?_)) (.pure ..)
    cases seeds U
    exacts [.pure .., .call_zero rfl 0]
  | test | load => exact .pure ..
  | session x y =>
    simp only [operate₅]
    cases s.2 x
    · exact .pure ..
    · refine .map (Prog.Calls.via (k := 0) (m := 0) (o := fun _ => false) (fun z => ?_) (.none _ 0))
      cases z
      exacts [.call_zero rfl _, ask _]
theorem unfresh (i run) (x : Op₅ Γ) (h : Coded x) (s : Secrets Γ.ρ) (L) : operate₅ test i run x ({ s with fresh := 0 }, L) =
    (fun r => (r.1, { r.2.1 with fresh := 0 }, r.2.2)) <$> operate₅ test i run x (s, L) := by
  cases x with
  | ora | coin | commit | «open» => exact h.elim
  | sign | check | toss | test | load => rfl
  | deal v => simp only [operate₅, _root_.map_bind, map_pure]
  | digests v =>
    simp only [operate₅, _root_.map_bind]
    refine congrArg _ (funext fun seeds => ?_)
    split
    · simp only [Functor.map_map]
    · rfl
  | session x y =>
    simp only [operate₅]
    cases L x
    · rfl
    · simp only [Option.elim_some, Functor.map_map]
theorem byCode_calm {k : ℕ} (hk : 3 ≤ k) (i run v) (x : Op₅ Γ) (h : Coded x) (m : Mach Γ R) : byCode test C k i run v x m =
    (fun r => (r.1.1, { r.2 with secrets := update r.2.secrets (i, run) r.1.2.1, keys := update r.2.keys i r.1.2.2 })) <$>
      (operate₅ test i run x (m.secrets (i, run), m.keys i)).serve (calm C i) m := by
  rw [byCode, serve_only (fun y s e => low_calm hk i v y s e) (quiet i run x h _)]
theorem byCode_strip (i run v) (x : Op₅ Γ) (h : Coded x) (m : Mach Γ R) :
    (fun r => (r.1, strip r.2)) <$> byCode test C 3 i run v x m = byCode test C 4 i run v x (strip m) := by
  rw [byCode_calm le_rfl _ _ _ _ h, byCode_calm (by omega) _ _ _ _ h]
  refine .trans ?_ (congrArg (fun p => _ <$> Prog.serve _ p _) (unfresh i run x h (m.secrets (i, run)) (m.keys i)).symm)
  rw [serve_map, ← serve_abs strip (calm_strip i)]
  simp only [Functor.map_map]
  refine congrArg (· <$> _) (funext fun r => Prod.ext rfl ?_)
  have e : (fun p => ({ update r.2.secrets (i, run) r.1.2.1 p with fresh := 0 } : Secrets Γ.ρ)) =
      update (fun p => { r.2.secrets p with fresh := 0 }) (i, run) { r.1.2.1 with fresh := 0 } :=
    comp_update (fun s : Secrets Γ.ρ => ({ s with fresh := 0 } : Secrets Γ.ρ)) ..
  simp only [strip, e]
/-- The calls other than those that open a coin or commit. -/
def Other : Inner Γ → Prop | .act _ _ (.coin _) | .act _ _ (.commit ..) => False | _ => True
theorem answer_strip (X X' : Fin R → Full Γ) (y) (h : Other y) (m : Mach Γ R) :
    (fun r => (r.1, strip r.2)) <$> answer test C 3 X y m = answer test C 4 X' y (strip m) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · rfl
  · exact read_strip ..
  · exact ask_strip ..
  · cases x with
    | coin | commit => exact h.elim
    | ora => exact read_strip ..
    | «open» t => rfl
    | _ => exact byCode_strip _ _ _ _ (by trivial) _
theorem before_strip (y) (m : Mach Γ R) : (strip m).before C y = strip (m.before C y) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try cases x
  all_goals rfl
theorem after_strip (y a) (m : Mach Γ R) : (strip m).after y a = strip (m.after y a) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try cases x
  all_goals first | rfl | (simp only [Mach.after]; split <;> rfl) | (cases a <;> rfl)
theorem machine_strip (X X' : Fin R → Full Γ) (y) (h : Other y) {m : Mach Γ R} (a : m.Allows C n Qr R₀ y) :
    machine test C n Qr R₀ 4 X' y (strip m) = (fun r => (r.1, strip r.2)) <$> machine test C n Qr R₀ 3 X y m := by
  rw [machine_of test a, machine_of test ((allows_strip m y).2 a), before_strip, ← answer_strip X X' y h]
  simp only [Functor.map_map, after_strip]

/-! ## The invariant stays -/
/-- What these calls keep, where `c` bounds the new names. -/
structure Kept (c : ℕ) (m m' : Mach Γ R) : Prop where
  number : m'.number = m.number
  count : m'.count = m.count
  coins : m'.coins = m.coins
  made : m'.made = m.made
  pieces : m'.pieces = m.pieces
  noises : m'.noises = m.noises
  pairs : m'.pairs = m.pairs
  table : ∀ z a, (Cell.ora z).Lazy → m.table z = some a → m'.table z = some a
  size : (names m'.table).encard ≤ (names m.table).encard + c
  got : ∀ x s, m.got x = some s → m'.got x = some s
theorem inv_of {Q q c μ ν} {m m' : Mach Γ R} (h : Inv C R₀ Q (q + c) μ ν m) (g : Good C R₀ m') (k : Kept c m m') : Inv C R₀ Q q μ ν m' := by
  have ext : Ext (cells m) (cells m') := fun x a l e => by
    cases x with
    | ora z => exact k.table z a l e
    | piece x => exact (congrFun k.pieces x).trans e
    | noise x => exact (congrFun k.noises x).trans e
    | pair x => exact (congrFun k.pairs x).trans e
  refine ⟨g, ?_, fun x hx v r e => ?_, k.count ▸ h.deals, k.number ▸ k.made ▸ h.noises⟩
  · refine le_trans ?_ h.size
    rw [Nat.cast_add, add_comm (q : ℕ∞), ← add_assoc]
    gcongr; exact k.size
  · obtain ⟨salt, a, b, d⟩ := h.fits x hx v r (k.number ▸ e)
    refine ⟨salt, k.coins ▸ k.table _ _ trivial a, k.table _ _ trivial b, fun i hi => ?_⟩
    obtain ⟨s, d, d'⟩ := d i hi
    exact ⟨s, k.got _ _ d, d'.mono ext⟩
theorem read_inv {Q q μ ν} {m : Mach Γ R} (h : Inv C R₀ Q (q + 1) μ ν m) (z) :
    Leaves (fun r => Inv C R₀ Q q μ ν r.2 ∧ r.2.count = m.count) (m.read z) := by
  have g := h.good
  unfold Mach.read
  rcases c : m.table z with _ | a
  · refine fun a => ⟨inv_of h ⟨g.run, g.tosses, g.owner, g.got, g.opened, g.number, g.count, g.apart⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun w b _ e => ?_, names_update .., fun _ _ => id⟩, rfl⟩
    exact (update_of_ne (by rintro rfl; simp [c] at e) ..).trans e
  · exact ⟨inv_of h g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => id, le_self_add, fun _ _ => id⟩, rfl⟩
/-- What an operation does to the secrets of the run. -/
def Post (i : Party Γ.ρ) (s : Secrets Γ.ρ) : (x : Op₅ Γ) → x.Ans → Secrets Γ.ρ → Prop
  | .toss, _, _ => True
  | .digests _, a, s' => (a = none → s' = s) ∧ (a ≠ none → ∀ U, s'.seeds U = none ↔ i ∈ U.1)
  | _, _, s' => s' = s
theorem post (i run) (x : Op₅ Γ) (h : Coded x) (s L) : Leaves (fun r => Post i s x r.1 r.2.1) (operate₅ test i run x (s, L)) := by
  have any {α : Type} (p : Calls₅ Γ α) : Leaves (fun _ => True) p := leaves_all _ fun _ => trivial
  cases x with
  | ora | coin | commit | «open» => exact h.elim
  | sign | check => exact leaves_map (any _) fun _ _ => rfl
  | toss => exact any _
  | deal v => exact leaves_bind (any _) fun _ _ => leaves_bind (any _) fun _ _ => rfl
  | digests v =>
    refine leaves_bind (leaves_across (P := fun U a => i ∈ U.1 → a = none) fun U => ?_) fun seeds e => ?_
    · split
      · exact fun _ => rfl
      · next c => exact leaves_all _ fun _ c' => (c c').elim
    · split
      · next c => exact leaves_map (any _) fun d _ => ⟨nofun, fun _ U => ⟨fun a => by_contra fun b => c U b a, e U⟩⟩
      · exact ⟨fun _ => rfl, fun c => (c rfl).elim⟩
  | test | load => exact rfl
  | session x y =>
    simp only [operate₅]
    cases L x
    · exact rfl
    · exact leaves_map (any _) fun _ _ => rfl
theorem byCode_leaves (i run v) (x : Op₅ Γ) (h : Coded x) (m : Mach Γ R) : Leaves (fun r => ∃ T b d s L,
    r.2 = { m with table := T, board := b, hidden := d, secrets := update m.secrets (i, run) s, keys := L } ∧
    (∀ z, (Cell.ora z).Lazy → T z = m.table z) ∧ Post i (m.secrets (i, run)) x r.1 s) (byCode test C 3 i run v x m) := by
  rw [byCode_calm le_rfl _ _ _ _ h]
  refine leaves_map (leaves_serve (calm_frame m i) (post i run x h _ _) ⟨_, _, _, rfl, fun _ _ => rfl⟩) fun r ⟨a, T, b, d, e, l⟩ => ?_
  exact ⟨T, b, d, _, _, by rw [e], l, a⟩
theorem coded_inv {Q q μ ν} {m : Mach Γ R} {i run} {x : Op₅ Γ} (hx : Coded x) {c} (h : Inv C R₀ Q (q + c) μ ν m)
    (al : m.Allows C n Qr R₀ (.act i run x)) {T : Tab Ora₅.Ans} {b d s L} (l : ∀ z, (Cell.ora z).Lazy → T z = m.table z) {a}
    (p : Post i (m.secrets (i, run)) x a s) :
    let m' := (Mach.after { m with table := T, board := b, hidden := d, secrets := update m.secrets (i, run) s, keys := L } (.act i run x) a)
    Inv C R₀ Q q μ ν m' ∧ m'.count = m.count := by
  have g := h.good
  have tab (z a) (e : (Cell.ora z).Lazy) (e' : m.table z = some a) : T z = some a := (l z e).trans e'
  have size : (names T).encard ≤ (names m.table).encard + c := (names_congr l ▸ le_rfl : _ ≤ (names m.table).encard).trans le_self_add
  have same (e : s = m.secrets (i, run)) (P : Set _) (P' : Set _) (w) : Inv C R₀ Q q μ ν { m with
      table := T, board := b, hidden := d, secrets := update m.secrets (i, run) s, keys := L, passed := P, loaded := P', logs := w } := by
    subst e; rw [update_eq_self]
    exact inv_of h ⟨g.run, g.tosses, g.owner, g.got, g.opened, g.number, g.count, g.apart⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, tab, size, fun _ _ => id⟩
  cases x with
  | ora | coin | commit | «open» => exact hx.elim
  | sign | check | load => exact ⟨same p .., rfl⟩
  | test =>
    simp only [Mach.after]; split <;> exact ⟨same p .., rfl⟩
  | session => cases a <;> exact ⟨same p .., rfl⟩
  | toss =>
    obtain ⟨-, lt, free⟩ := al
    refine ⟨inv_of h ⟨g.run, fun j => ?_, fun v j r e => ⟨?_, (g.owner v j r e).2⟩, fun v j s' e => ?_, g.opened, g.number, g.count, g.apart⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, tab, size, fun _ _ => id⟩, rfl⟩
    · show update m.tosses i (m.tosses i + 1) j ≤ R₀ ∧
        {r | update m.sent (i, run) (some a) (j, r) ≠ none}.encard ≤ update m.tosses i (m.tosses i + 1) j
      by_cases e : j = i
      · subst e; rw [update_self]
        refine ⟨lt, (Set.encard_le_encard (t := insert run {r | m.sent (j, r) ≠ none}) fun r hr => ?_).trans
          ((Set.encard_insert_le ..).trans (by rw [Nat.cast_succ]; gcongr; exact (g.tosses j).2))⟩
        by_cases e : r = run
        · exact .inl e
        · exact .inr (by simpa [update_of_ne, e] using hr)
      · simpa [update_of_ne, e] using g.tosses j
    · show update m.sent (i, run) (some a) (j, r) ≠ none
      rw [update_apply]; split
      exacts [nofun, (g.owner v j r e).1]
    · obtain ⟨⟨r, o, e'⟩, u⟩ := g.got v j s' e
      refine ⟨⟨r, o, ?_⟩, u⟩
      show (update m.secrets (i, run) s (j, r)).seeds = s'
      rwa [update_of_ne fun c : (j, r) = (i, run) => (g.owner v j r o).1 (c ▸ free)]
  | deal v =>
    obtain ⟨-, sent, new, free⟩ := al
    obtain rfl : s = _ := p
    have keep {v' j r} (e : m.owner (v', j) = some r) : update m.owner (v, i) (some run) (v', j) = some r :=
      (update_of_ne (fun c => by simp [c, free] at e) ..).trans e
    have back {v' j r} (e : update m.owner (v, i) (some run) (v', j) = some r) : v' = v ∧ j = i ∧ r = run ∨ m.owner (v', j) = some r := by
      rw [update_apply] at e; split at e
      · next c => cases c; cases e; exact .inl ⟨rfl, rfl, rfl⟩
      · exact .inr e
    simp only [Mach.after, update_eq_self]
    refine ⟨inv_of h ⟨g.run, g.tosses, fun v' j r e => ?_, fun v' j s e => ?_, g.opened, g.number, fun j hj => ?_, g.apart⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, tab, size, fun _ _ => id⟩, trivial⟩
    · rcases back e with ⟨rfl, rfl, rfl⟩ | e
      · exact ⟨by simp [sent], fun w e => (back e).elim (·.1) fun e => (new w e).elim⟩
      · exact ⟨(g.owner v' j r e).1, fun w e' => (back e').elim (fun ⟨_, a, b⟩ => (new v' (a ▸ b ▸ e)).elim) ((g.owner v' j r e).2 w)⟩
    · obtain ⟨⟨r, o, e'⟩, u⟩ := g.got v' j s e
      exact ⟨⟨r, keep o, e'⟩, u⟩
    · obtain ⟨S, a, b⟩ := g.count j hj
      exact ⟨S, a, fun r hr => let ⟨w, x, y⟩ := b r hr; ⟨w, x, keep y⟩⟩
  | digests v =>
    obtain ⟨-, own, free, -⟩ := al
    simp only [Mach.after]; split
    · next c => exact ⟨same (p.1 c) .., rfl⟩
    next c =>
    simp only [update_self]
    have keep (x s') (e : m.got x = some s') : update m.got (v, i) (some s.seeds) x = some s' :=
      (update_of_ne (fun c => by simp [c, free] at e) ..).trans e
    refine ⟨inv_of h ⟨g.run, g.tosses, g.owner, fun v' j s' e => ?_, fun v' j c s' e => ?_, g.number, g.count, g.apart⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, tab, size, keep⟩, trivial⟩
    · change update m.got (v, i) (some s.seeds) (v', j) = some s' at e
      rw [update_apply] at e; split at e
      · next c' => cases c'; cases e; exact ⟨⟨run, own, congrArg Secrets.seeds (update_self ..)⟩, p.2 c⟩
      next c' =>
      obtain ⟨⟨r, o, e'⟩, u⟩ := g.got v' j s' e
      refine ⟨⟨r, o, ?_⟩, u⟩
      show (update m.secrets (i, run) s (j, r)).seeds = s'
      rwa [update_of_ne fun c => by cases c; exact c' (by rw [(g.owner _ _ _ own).2 _ o])]
    · obtain ⟨a, b⟩ := g.opened v' j c s' e
      refine ⟨keep _ _ a, fun l hl U x y => ?_⟩
      obtain ⟨s₀, e₀, e₁⟩ := Option.map_eq_some_iff.1 (b l hl U x y)
      exact Option.map_eq_some_iff.2 ⟨s₀, keep _ _ e₀, e₁⟩
theorem machine_inv {Q q μ ν} {m : Mach Γ R} (X) (y) (o : Other y) (h : Inv C R₀ Q (q + cost y) μ ν m) (al : m.Allows C n Qr R₀ y) :
    Leaves (fun r => Inv C R₀ Q q μ ν r.2 ∧ r.2.count = m.count) (machine test C n Qr R₀ 3 X y m) := by
  have g := h.good
  have any {α : Type} (p : OnHash Γ α) : Leaves (fun _ => True) p := leaves_all _ fun _ => trivial
  rw [machine_of test al]
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact leaves_map (leaves_map (P' := fun r => r.2 = m) (any _) fun _ _ => rfl) fun r e => by
      obtain ⟨a, m'⟩ := r; cases e; exact ⟨h, rfl⟩
  · exact leaves_map (read_inv h z) fun _ => id
  · exact leaves_map (leaves_map (P' := fun r => ∃ b, r.2 = { m with board := b }) (any _) fun r _ => ⟨r.2, rfl⟩) fun r ⟨b, e⟩ => by
      obtain ⟨a, m'⟩ := r; cases e
      exact ⟨inv_of h ⟨g.run, g.tosses, g.owner, g.got, g.opened, g.number, g.count, g.apart⟩
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => id, le_self_add, fun _ _ => id⟩, rfl⟩
  · have coded (hx : Coded x) (e : answer test C 3 X (.act i run x) (m.before C (.act i run x)) = byCode test C 3 i run (fun _ => {}) x m) :
        Leaves (fun r => Inv C R₀ Q q μ ν r.2 ∧ r.2.count = m.count) ((fun r => (r.1, r.2.after (.act i run x) r.1)) <$>
          answer test C 3 X (.act i run x) (m.before C (.act i run x))) := by
      rw [e]
      refine leaves_map (byCode_leaves i run _ x hx m) fun r ⟨T, b, d, s, L, e, l, p⟩ => ?_
      simp only [e]; exact coded_inv hx h al l p
    cases x with
    | coin | commit => exact o.elim
    | ora z => exact leaves_map (read_inv h z) fun _ => id
    | «open» t =>
      have l (x s a) (z) (l : (Cell.ora z).Lazy) : update m.table (.commit i (t.take 4) x s) a z = m.table z :=
        update_of_ne (by rintro rfl; exact l) ..
      exact fun fresh => ⟨inv_of h ⟨g.run, g.tosses, g.owner, g.got, g.opened, g.number, g.count, g.apart⟩
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun z a c e => (l _ _ _ z c).trans e, 
          (Set.encard_le_encard (names_congr (l _ _ _)).le).trans le_self_add, fun _ _ => id⟩, rfl⟩
    | _ => exact coded (by trivial) rfl

end Plain
open Plain in
theorem step_plain (y : Inner Γ) (h : ∀ i run v, y ≠ .act i run (.coin v)) (h' : ∀ i run t salt A, y ≠ .act i run (.commit t salt A)) :
    Step test C n Qr R₀ y := by
  have o : Other y := by
    rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try trivial
    cases x <;> first | trivial | exact h _ _ _ rfl | exact h' _ _ _ _ _ rfl
  intro R σ H X₀ Q q F F' m t μ ν next inv al
  simp only [machine_strip X₀ _ y o al, mean_lawWith_map]
  refine (mean_mono _ (g' := fun r => both C μ ν (fun X => F' X ((r.1.1, strip r.1.2), r.2)) + left R₀ Q m) fun r hr => ?_).trans (le_of_eq ?_)
  · obtain ⟨a, b⟩ := lawWith_leaves (machine_inv X₀ y o inv al) t r hr
    simpa only [left, b] using next.le r.1.1 r.1.2 r.2 μ ν a
  · rw [mean_add_const]
    refine congrArg (· + _) ?_
    simp only [both]
    exact (mean_comm ..).trans (congrArg _ (funext fun x => mean_comm ..))

end Glaze.Game.Generated.Plant.Writing
