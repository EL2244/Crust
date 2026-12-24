import MoulinTables.Proof.Engine.Opened.StepRuns
import MoulinCores.Proof.Engine.Runs.Entries

/-! # A result of the functionality comes after a salt of each honest target -/
noncomputable section
namespace MoulinTables.Layer
open Finset Function Classical Common Common.Prog SeedEngine SeedEngine.Setting Opened.Step
open MoulinCores.Run.Enters (both)
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {S : Finset G.H} {D : Set G.H} {f f' : G.Func}

/-- The run has gone on. -/
def Gone : G.Stand → Prop | .going .. | .passed _ => True | _ => False
variable (S D f) in
/-- Salts and private values lie at parties of `D`, the parties of `S` are honest targets of each record, and a run goes on only if all of `S` lie in `D`. -/
structure Drew : Prop where
  salt : ∀ j, f.salt j ≠ none → j ∈ D
  priv : ∀ rid B, f.records rid = some B → (∀ j, B.priv j ≠ none → j ∈ D) ∧ ∀ j ∈ S, j ∈ B.req.prog.targets ∧ j ∉ G.corrupt
  stand : ∀ j n, Gone (f.stand j n) → ↑S ⊆ D
omit [G.Chosen] in
theorem gone_put {s : G.H → ℕ → G.Stand} {i n v} {P : Prop} (a : ∀ j m, Gone (s j m) → P) (b : Gone v → P) (j m) (h : Gone (put s i n v j m)) : P := by
  rw [Setting.put] at h
  by_cases e : j = i
  · subst e
    rw [update_self] at h
    by_cases e' : m = n
    · subst e'; rw [update_self] at h; exact b h
    · rw [update_of_ne e'] at h; exact a _ _ h
  · rw [update_of_ne e] at h; exact a _ _ h
namespace Drew
omit [G.Chosen]
theorem mono {D' : Set G.H} (h : Drew S D f) (s : D ⊆ D') : Drew S D' f :=
  ⟨fun j e => s (h.salt j e), fun r B e => ⟨fun j a => s ((h.priv r B e).1 j a), (h.priv r B e).2⟩, fun j n e => (h.stand j n e).trans s⟩
theorem same (h : Drew S D f) (a : f'.salt = f.salt) (b : f'.records = f.records) (c : ∀ j n, Gone (f'.stand j n) → ↑S ⊆ D) : Drew S D f' :=
  ⟨a ▸ h.salt, b ▸ h.priv, c⟩
theorem note (h : Drew S D f) {rid B B'} (e : f.records rid = some B) (a : f'.salt = f.salt) (b : f'.records = update f.records rid (some B'))
    (p : B'.priv = B.priv) (q : B'.req = B.req) (c : ∀ j n, Gone (f'.stand j n) → ↑S ⊆ D) : Drew S D f' := by
  refine ⟨a ▸ h.salt, fun r E k => ?_, c⟩
  rw [b] at k
  by_cases z : r = rid
  · subst z; rw [update_self] at k; cases k; rw [p, q]; exact h.priv _ _ e
  · rw [update_of_ne z] at k; exact h.priv _ _ k
theorem joined (h : Drew S D f) {rid B} (e : f.records rid = some B) (j : B.Joined) : ↑S ⊆ D := fun l hl =>
  (h.priv _ _ e).1 l (Option.isSome_iff_ne_none.1 (j l ((h.priv _ _ e).2 l hl).1 ((h.priv _ _ e).2 l hl).2))
end Drew

theorem drew_adversary (h : Drew S D f) (z : G.Adv) : Leaves (fun r => Drew S D r.2) (adversary M z f) := by
  have ends (i n) : Drew S D { f with stand := put f.stand i n .over } := h.same rfl rfl (gone_put h.stand nofun)
  cases z with
  | hash z => exact leaves_map _ fun _ => h
  | fix k => exact h.same rfl rfl h.stand
  | points | «show» => exact h
  | go i m =>
    show Drew S D (Prod.snd (_, _)); dsimp only; repeat' split
    all_goals first | exact h | exact h.same rfl rfl (gone_put h.stand fun _ => h.joined ‹f.records _ = some _› ‹_›)
  | name rid e =>
    show Drew S D (Prod.snd (_, _)); dsimp only; repeat' split
    all_goals first | exact h | exact h.note ‹f.records _ = some _› rfl rfl (by rfl) (by rfl) h.stand
  | spoil rid =>
    show Drew S D (Prod.snd _); repeat' split
    all_goals first | exact h | exact h.note ‹f.records _ = some _› rfl rfl (by rfl) (by rfl) h.stand
  | enter i m e o =>
    simp only [adversary]; repeat' split
    all_goals first
      | exact h
      | exact leaves_map _ fun _ => h.note ‹f.records _ = some _› rfl rfl (by rfl) (by rfl)
          (gone_put h.stand fun _ => h.stand i m (by rw [‹f.stand i m = _›]; trivial))
  | judge i m o =>
    show Drew S D (Prod.snd (_, _)); dsimp only; repeat' split
    all_goals first
      | exact h | exact ends _ _
      | exact h.note ‹f.records _ = some _› rfl rfl (by rfl) (by rfl) (gone_put h.stand fun _ => h.stand i m (by rw [‹f.stand i m = _›]; trivial))
theorem drew_start (hX : ∀ x y, X.parse x = some y → ∀ j ∈ S, j ∈ y.prog.targets ∧ j ∉ G.corrupt) (h : Drew S D f) (i x priv) :
    Leaves (fun r => Drew S D r.2) (user X (.start i x priv) f) := by
  simp only [user]
  split
  · exact h
  rename_i y hy
  split_ifs with fits
  swap
  · exact h
  have mem : i ∈ D := h.salt i (by rw [fits.2.1]; nofun)
  have salt (j) (e : update f.salt i none j ≠ none) : j ∈ D := by
    by_cases a : j = i
    exacts [a ▸ mem, h.salt j (by rwa [update_of_ne a] at e)]
  refine leaves_seq _ fun rid => ?_
  show Drew S D (Prod.snd (ite _ _ _))
  split
  · refine ⟨salt, fun r E k => ?_, gone_put h.stand nofun⟩
    simp only [Func.note] at k
    by_cases z : r = rid
    · subst z
      rw [update_self] at k; cases k
      have old (B₀ : G.Record) (a : B₀.priv = fun _ => none) (b : B₀.req = y) : (∀ j, ((f.records r).getD B₀).priv j ≠ none → j ∈ D) ∧
          ∀ j ∈ S, j ∈ ((f.records r).getD B₀).req.prog.targets ∧ j ∉ G.corrupt := by
        rcases e : f.records r with _ | B
        exacts [⟨fun j c => absurd (congrFun a j) c, b ▸ hX x y hy⟩, h.priv _ _ e]
      refine ⟨fun j a => ?_, (old _ rfl rfl).2⟩
      by_cases b : j = i
      exacts [b ▸ mem, (old _ rfl rfl).1 j fun c => a ((update_of_ne b ..).trans c)]
    · rw [update_of_ne z] at k; exact h.priv _ _ k
  · exact ⟨salt, h.priv, h.stand⟩
/-- The call draws a salt. -/
def isDraw : G.Both → Bool | .inl (.draw _) => true | _ => false
theorem drew_both (hX : ∀ x y, X.parse x = some y → ∀ j ∈ S, j ∈ y.prog.targets ∧ j ∉ G.corrupt) (h : Drew S D f) (c : G.Both) (e : isDraw c = false) :
    Leaves (fun r => Drew S D r.2) (both X M c f) := by
  rcases c with (_ | _ | _ | _ | _ | _) | z
  case inl.draw => cases e
  case inl.start => exact drew_start hX h ..
  case inr => exact drew_adversary h z
  all_goals exact h.same rfl rfl h.stand
theorem drew_draw (h : Drew S D f) (i) : Leaves (fun r => Drew S (if r.1.isSome then insert i D else D) r.2) (user X (.draw i) f) := by
  simp only [user]
  split_ifs
  · have k := h.mono (Set.subset_insert i D)
    refine leaves_map _ fun a => ⟨fun j e => ?_, k.priv, k.stand⟩
    by_cases a : j = i
    exacts [a ▸ Set.mem_insert .., k.salt j fun c => e ((update_of_ne a ..).trans c)]
  · exact h

end MoulinTables.Layer
