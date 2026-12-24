import MoulinTables.Proof.Two.FlatCommit
import MoulinTables.Proof.Flat.Lens

/-! # Two rounds: the mask is drawn at Commit, and then the summed image first -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Function Classical Flat
open MoulinCores (smoothFactor one_le_smoothFactor)
open scoped ENNReal
variable {p : Profile}
namespace Masks

abbrev State (p : Profile) := Seen₂ p × Vault p
def maskOf (s : State p) (a : Name) : Vec 5 Fq := (s.2.attempts a).mask
def withMasks (s : State p) (m : Name → Vec 5 Fq) : State p := (s.1, { s.2 with attempts := fun a => { s.2.attempts a with mask := m a } })
def clean (s : State p) : State p := (s.1, { (withMasks s 0).2 with shifts := fun _ => none })
/-- The mask of an attempt that is made and not committed is unread. -/
def post (s : State p) (a : Name) : PMF (Vec 5 Fq) := if s.1.covers a ≠ none ∧ s.1.commits a = none then unif _ else .pure (maskOf s a)
/-- The sums that Commit shows under the mask `μ`. -/
def sums (A : Mat) (μ : Vec 5 Fq) (y : Fin p.N → Pair) : Vec 5 Fq × Vec 6 Fq := (modq (∑ j, y j).1 - μ, modq (∑ j, y j).2 + A.app μ)
def draws (s : State p) (a : Name) (C : Finset p.Party) (v : Split p) : PMF (Fin p.N → Pair) :=
  each p.N fun j => if j ∈ C then pure 0 else v.noise a (s.2.attempts a).x j
/-- The state after a Commit that showed `r` under the mask `μ`. -/
def committed (s : State p) (a : Name) (v : Moves) (r : Vec 5 Fq × Vec 6 Fq) (μ : Vec 5 Fq) : State p :=
  (s.1.note (.commit a v) r, { s.2 with attempts := update s.2.attempts a { s.2.attempts a with mask := μ } })
/-- Commit draws a new mask. -/
def mid (key : Key) : (x : Ask p) → State p → PMF (x.Reply × State p)
  | .commit a C v, s => (unif (Vec 5 Fq)).bind fun μ => (draws s a C v).map fun y =>
      (sums key.1.2 μ y, committed s a (v.moves C a) (sums key.1.2 μ y) μ)
  | x, s => plainAnswer key x s

theorem sound_noteBoth {s : Seen₂ p} (i : Sound s) {Q : ℕ} {x : Ask p} (al : Rules s Q x) (r : x.Reply) (o : Drawn) : Sound (noteBoth s x r o) := by
  cases x with
  | key => exact i.note (x := .key) (Q := Q) trivial r []
  | attempt a v => exact (i.note al.1 _ []).note (x := .kit a ()) (Q := Q) al.2 _ []
  | coin n => exact i.note (x := .coin n) (Q := Q) al _ []
  | commit a C v => exact i.note (x := .commit a (v.moves C a)) (Q := Q) al r []
  | plus κ l j => exact i.note (x := .plus κ l j) (Q := Q) trivial r []
  | complete l => exact i.note (x := .complete l) (Q := Q) al r o
  | answer a c =>
    obtain ⟨fit, no, e, at', h1, h2⟩ := al
    exact (i.note (x := .mask a a c) (Q := Q) ⟨fit, no, e, _, at'⟩ r.1 []).note (x := .verdict a a c r.1) (Q := Q)
      ⟨by simp [Seen.note, Seen.after], e, at', h1, h2⟩ r.2 []
end Masks
open Masks

variable {N : Counts} {ball : Seed → Out} {key : Key}
/-- The record after a call is that of the reply. -/
theorem seen_after {h : (x : Ask p) → State p → PMF (x.Reply × State p)} (e : ∀ x s, ∀ r ∈ (h x s).support, r.2.1 = noteBoth s.1 x r.1 [])
    (x : Ask p) (s : State p) : ∀ r ∈ (vaultAnswer ball key.1.2 h x s).support, ∀ t ∈ r.2, ∃ o, t.1 = noteBoth s.1 x r.1.1 o := by
  intro r hr t ht
  cases x with
  | complete l =>
    simp only [vaultAnswer] at hr
    split_ifs at hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      exact nomatch ht
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain rfl := Option.some.inj ht
      exact ⟨w.2, rfl⟩
  | _ =>
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain rfl := Option.some.inj ht
    exact ⟨[], e _ _ w hw⟩
theorem mid_seen (x : Ask p) (s : State p) : ∀ r ∈ (mid key x s).support, r.2.1 = noteBoth s.1 x r.1 [] := by
  intro r hr
  cases x with
  | commit a C v =>
    obtain ⟨μ, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rfl
  | _ =>
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rfl

theorem late_mask (D : Prog (Ask p) Ask.Shown Prop) :
    (kept (vaultWith (p := p) N ball key.1.2 (plainAnswer key)) ({}, {})).odds D = (kept (vaultWith N ball key.1.2 (mid key)) ({}, {})).odds D := by
  refine kept_late maskOf withMasks clean post (fun s => Sound s.1) (fun _ _ => Iff.rfl) (fun x s => ?_) (fun x s i al r hr t ht => ?_) (fun x s i al => ?_)
    ({}, {}) sound_start (fun _ => if_neg fun h => h.1 rfl) D
  · cases x with
    | complete l =>
      refine ext_mean fun φ => ?_
      by_cases g : s.1.Guessed (s.2.coins l.coin) l
      · have g' : (withMasks (clean s) (maskOf s)).1.Guessed ((withMasks (clean s) (maskOf s)).2.coins l.coin) l := g
        simp only [vaultAnswer, if_pos g, if_pos g', mean_map, mean_pure']
        rfl
      · have g' : ¬ (withMasks (clean s) (maskOf s)).1.Guessed ((withMasks (clean s) (maskOf s)).2.coins l.coin) l := g
        simp only [vaultAnswer, if_neg g, if_neg g', mean_map, mean_map']
        rfl
    | _ => rfl
  · obtain ⟨o, e⟩ := seen_after mid_seen x s r hr t ht
    exact e ▸ sound_noteBoth i al.1 _ o
  cases x with
  | key =>
    refine .inl ⟨fun m => ext_mean fun φ => ?_, fun r hr t ht => ?_⟩
    · simp only [vaultAnswer, mid, plainAnswer, Vault.answer, mean_map, mean_map', mean_pure']
      rfl
    · simp only [vaultAnswer, mid, plainAnswer, Vault.answer, map_pure] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      obtain rfl := Option.some.inj ht
      rfl
  | coin n =>
    refine .inl ⟨fun m => ext_mean fun φ => ?_, fun r hr t ht => ?_⟩
    · simp only [vaultAnswer, mid, plainAnswer, Vault.answer, mean_map, mean_map', mean_bind', mean_pure']
      rfl
    · obtain ⟨w, h₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨w', h₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₁
      obtain ⟨κ, -, h₃⟩ := (PMF.mem_support_bind_iff _ _ _).1 h₂
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 h₃
      obtain rfl := Option.some.inj ht
      rfl
  | plus κ l j =>
    refine .inl ⟨fun m => ext_mean fun φ => ?_, fun r hr t ht => ?_⟩
    · simp only [vaultAnswer, mid, plainAnswer, Vault.answer, mean_map, mean_map']
      rfl
    · obtain ⟨w, h₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨w', h₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₁
      obtain ⟨w'', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₂
      obtain rfl := Option.some.inj ht
      rfl
  | complete l =>
    refine .inl ⟨fun m => ext_mean fun φ => ?_, fun r hr t ht => ?_⟩
    · by_cases g : s.1.Guessed (s.2.coins l.coin) l
      · have g' : (withMasks (clean s) m).1.Guessed ((withMasks (clean s) m).2.coins l.coin) l := g
        simp only [vaultAnswer, if_pos g, if_pos g', mean_map, mean_pure']
        rfl
      · have g' : ¬ (withMasks (clean s) m).1.Guessed ((withMasks (clean s) m).2.coins l.coin) l := g
        simp only [vaultAnswer, if_neg g, if_neg g', mean_map, mean_map']
        rfl
    · simp only [vaultAnswer] at hr
      split_ifs at hr
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact nomatch ht
      · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        obtain rfl := Option.some.inj ht
        rfl
  | attempt a v =>
    have c0 : s.1.covers a = none := al.1.1
    have m0 : s.1.commits a = none := by_contra fun h => i.made a h c0
    let L := plainAnswer key (.attempt a v) s
    have shape : ∀ r ∈ L.support, ∃ t, r.2 = (noteBoth s.1 (.attempt a v) r.1 [],
        { s.2 with attempts := update s.2.attempts a t, shifts := s.1.shifts }) := fun r hr => by
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      simp only [Vault.answer, Monad.toBind, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hw
      obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hw
      exact ⟨_, rfl⟩
    refine .inr ⟨a, fun _ => L.map fun r => ((r.1, []), clean r.2, maskOf r.2 a), L.map fun r => ((r.1, []), r.2), by rw [PMF.map_comp]; rfl,
      fun m => ext_mean fun φ => ?_, ?_, fun r hr b hb => ?_⟩
    · simp only [L, vaultAnswer, plainAnswer, Vault.answer, mean_map, mean_map', mean_bind', mean_pure']
      refine congrArg _ (funext fun x => congrArg _ (funext fun υ => congrArg _ (funext fun h => congrArg _ (funext fun d =>
        congrArg _ (funext fun E => congrArg _ (funext fun o => congrArg _ (funext fun μ => congrArg φ ?_)))))))
      refine Prod.ext rfl (congrArg some (Prod.ext (Prod.ext rfl ?_) (funext fun b => ?_)))
      · simp only [parts, clean, withMasks]
        congr 1
        funext b
        by_cases e : b = a <;> simp [e]
      · by_cases e : b = a <;> simp [maskOf, withMasks, e]
    · rw [PMF.bind_const]
      refine ext_mean fun φ => ?_
      have now : ∀ r ∈ L.support, post r.2 a = unif _ := fun r hr => by
        obtain ⟨t, e⟩ := shape r hr
        rw [post, e, if_pos ⟨by simp [noteBoth, Seen.note, Seen.after], m0⟩]
      rw [PMF.bind_map, bind_congr_support L (g := fun r => (unif _).map fun b => ((r.1, []), clean r.2, b)) fun r hr => by
        simp only [comp_def, now r hr], mean_bind]
      simp only [L, plainAnswer, Vault.answer, mean_map, mean_map', mean_bind', mean_pure']
      refine congrArg _ (funext fun x => congrArg _ (funext fun υ => congrArg _ (funext fun h => congrArg _ (funext fun d =>
        congrArg _ (funext fun E => congrArg _ (funext fun o => ?_))))))
      have same (c : Cover p.row p.seeds) (μ) (S : Seen₂ p) :
          clean (S, ⟨update s.2.attempts a ⟨c, x, h, d, E, μ⟩, s.2.coins, s.1.shifts⟩) =
            (S, ⟨update (clean s).2.attempts a ⟨c, x, h, d, E, 0⟩, s.2.coins, fun _ => none⟩) := by
        simp only [clean, withMasks]
        congr 2
        funext b
        by_cases e : b = a <;> simp [e]
      simp only [maskOf, update_self, same, mean_const]
    · obtain ⟨w, h₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨t, e⟩ := shape w h₁
      simp [post, e, maskOf, noteBoth, Seen.note, Seen.after, hb]
  | commit a C v =>
    have now : post s a = unif _ := if_pos ⟨al.1.1, al.1.2.1⟩
    have cl (r μ) : clean (committed s a (v.moves C a) r μ) = clean (s.1.note (.commit a (v.moves C a)) r, s.2) := by
      simp only [clean, withMasks, committed]
      congr 2
      funext b
      by_cases e : b = a <;> simp [e]
    refine .inr ⟨a, fun μ => (draws s a C v).map fun y => ((sums key.1.2 μ y, []), clean (s.1.note (.commit a (v.moves C a)) (sums key.1.2 μ y), s.2), μ),
      (mid key (.commit a C v) s).map fun r => ((r.1, []), r.2), by rw [PMF.map_comp]; rfl, fun m => ext_mean fun φ => ?_, ?_, fun r hr b hb => ?_⟩
    · simp only [vaultAnswer, plainAnswer, Vault.answer, mean_map, mean_map', mean_bind', mean_pure', update_eq_self]
      rfl
    · rw [now]
      refine ext_mean fun φ => ?_
      have after (r μ) : post (committed s a (v.moves C a) r μ) a = .pure μ := by
        rw [post, if_neg fun h => by simpa [committed, Seen.note, Seen.after] using h.2]
        simp [maskOf, committed]
      simp only [mid, mean_bind, mean_map, after, mean_pure, cl]
    · obtain ⟨w, h₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨μ, -, h₂⟩ := (PMF.mem_support_bind_iff _ _ _).1 h₁
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₂
      simp [post, committed, maskOf, Seen.note, Seen.after, hb]
  | answer a c =>
    obtain ⟨-, -, e, at', -⟩ := al.1
    have now (S : Seen₂ p) (V : Vault p) (h : S.commits = s.1.commits) : post (S, V) a = .pure (V.attempts a).mask :=
      if_neg fun g => i.at at' (h ▸ g.2)
    let t := s.2.attempts a; let v := t.value c
    let z (μ : Vec 5 Fq) : Fm p.seeds × Option (Vec 5 Fq) :=
      (v, if t.Passes (arc p.row p.digit v) then some (μ + modq (scale c key.2.1)) else none)
    refine .inr ⟨a, fun μ => pure ((z μ, []), clean (noteBoth s.1 (.answer a c) (z μ) [], s.2), μ),
      pure ((z t.mask, []), noteBoth s.1 (.answer a c) (z t.mask) [], { s.2 with shifts := s.1.shifts }), ext_mean fun φ => ?_,
      fun m => ext_mean fun φ => ?_, ext_mean fun φ => ?_, fun r hr b _ => ?_⟩
    · simp only [vaultAnswer, mid, plainAnswer, Vault.answer, mean_map, mean_map', mean_pure']
      rfl
    · simp only [vaultAnswer, plainAnswer, Vault.answer, mean_map, mean_map', mean_pure', update_eq_self]
      rfl
    · rw [now s.1 s.2 rfl]
      simp only [mean_bind, mean_map, mean_pure, mean_pure']
      rw [now (noteBoth s.1 (.answer a c) (z t.mask) []) _ rfl, mean_pure]
      rfl
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      rfl

theorem stepFlat : StepFlat := by
  intro p N ball key ok g D
  rw [late_mask]
  have tries (s : Seen₂ p) (x : Ask p) (r o) (h : ∀ a C v, x ≠ .commit a C v) : (noteBoth s x r o).tries = s.tries := by
    cases x with
    | commit a C v => exact absurd rfl (h a C v)
    | _ => rfl
  refine kept_ratio one_le_smoothFactor (fun s : State p => N.tries - s.1.tries) (fun x s al => ?_) ({}, {}) D
  by_cases h : ∃ a C v, x = .commit a C v
  · obtain ⟨a, C, v, rfl⟩ := h
    have lt : s.1.tries < N.tries := al.1.2.2.1
    refine .inr ⟨?_, by omega, fun r hr t ht => ?_⟩
    · have := (commit_near ok v al.1.2.2.2.1 al.1.2.2.2.2 g.1 (s.2.attempts a).x).map
        fun y => (((y.1, []), some (committed s a (v.moves C a) y.1 y.2)) : (Ask.commit a C v).Shown × Option (State p))
      convert this using 1 <;> refine ext_mean fun φ => ?_
      · simp only [vaultAnswer, mid, mean_map, mean_map', mean_bind]
        rfl
      · simp only [vaultAnswer, flatAnswer, imageFirst, mean_map, mean_map', mean_bind, mean_bind', mean_pure']
        exact congrArg _ (funext fun e => mean_comm _ _ _)
    · obtain ⟨o, e⟩ := seen_after mid_seen _ s r hr t ht
      have : t.1.tries = s.1.tries + 1 := e ▸ rfl
      omega
  · push_neg at h
    refine .inl ⟨?_, fun r hr t ht => ?_⟩
    · cases x with
      | commit a C v => exact absurd rfl (h a C v)
      | _ => simp only [vaultAnswer, mid, flatAnswer]
    · obtain ⟨o, e⟩ := seen_after mid_seen x s r hr t ht
      rw [e, tries _ _ _ _ h]

end MoulinTables.Two
