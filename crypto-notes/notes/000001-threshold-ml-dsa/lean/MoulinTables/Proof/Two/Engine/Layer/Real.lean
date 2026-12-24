import MoulinTables.Proof.Two.Engine.Layer.Turns
import Common.HintMlwe.Proof.Sample

/-! # The game on keys is the common program over the cells -/
noncomputable section
namespace MoulinTables.Two.Run.Keying
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Layer
open MoulinCores (coupled_maps coupled_binds)
open MoulinCores.Run.Swap (lift aside_serve)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (ν : Shares → PMF Pair)
variable {α β σ τ : Type} (a : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)) (κ κ₀ : (F.setting C C').KeyName → L.Secret) (g : (z : A L) → AV L z)
variable (N : ℕ) (key : Key)

/-- The answers from the cells. -/
def cells : Wants L ν where
  own l := (scheme L ν).read _ l (g ((scheme L ν).cell (κ ((scheme L ν).ix l)) l))
  draw := drawn' g
/-- The keys of the game, from those of the common program. -/
def refill (k : L.Rings) : L.Rings := fun j => (k j).map (fill κ j)
theorem refill_none (k : L.Rings) (j) : refill κ k j = none ↔ k j = none := Option.map_eq_none_iff
theorem refill_update (k : L.Rings) (j r) : refill κ (update k j (some (fill κ₀ j r))) = update (refill κ k) j (some (fill κ j r)) := by
  funext l
  by_cases e : l = j
  · subst e; simp only [refill, update_self, Option.map_some]
    exact congrArg some (funext fun i => by unfold fill; split_ifs <;> rfl)
  · simp only [refill, update_of_ne e]
variable {κ} in
theorem refill_at {k : L.Rings} {j r} (e : k j = some r) : (refill κ k).at j = fill κ j (k.at j) := by simp only [Layers.Rings.at, refill, e, Option.map_some, Option.getD_some]
theorem pad_cells (r : L.Ring) (j l) : (fun i => padV g (fill κ j r i) j l i) = padW g (cells ν κ g) r j l := funext fun i => by
  unfold fill padW; split_ifs <;> rfl
theorem part_out (r : L.Ring) (j n) : (fun l => partV g (fill κ j r l) n j l) = fun l => partW g (cells ν κ g) (r l) n j l := funext fun i => by
  unfold fill partW; split_ifs <;> rfl
theorem part_back (r : L.Ring) (j n) : (fun i => partV g (fill κ j r i) n i j) = fun i => partW g (cells ν κ g) (r i) n i j := funext fun i => by
  unfold fill partW
  by_cases b : Both C j i
  · rw [if_pos b, dif_pos b.symm, show Layers.pair (F := F) (C := C) (C' := C') j i = Layers.pair i j from congrArg (fun a => Sum.inr (Sum.inl a)) Sym2.eq_swap]; rfl
  · rw [if_neg b, dif_neg fun e => b e.symm]

def RelR (x y : (F.Home × L.Rings) × Set p.Party × σ) : Prop := x.1.1 = y.1.1 ∧ x.1.2 = refill κ y.1.2 ∧ x.2 = y.2 ∧ Inv y.1.1 y.1.2 y.2.1
theorem step_real (x : F.Turn C C' L.Post) (hx : L.Allows x) {s k D} (u : σ) (h : Inv s k D) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ RelR κ (r.1.2, r.2) (r'.1.2, r'.2)) 1 0 (onKeys a κ g N key s (refill κ k) D u x)
      (common a κ₀ g N key s k D u (cells ν κ g) x) := by
  cases x with
  | fix | read => exact hx.elim
  | hash z => rw [common_eq (h := trivial), turn_hash, turn_hash]; exact Coupled.pure ⟨rfl, rfl, rfl, rfl, h⟩
  | key named ring gram =>
    rw [common_eq (h := trivial), turn_key, turn_key]
    by_cases e : s.desk.book.keyed
    · rw [if_pos e, if_pos e]; exact Coupled.pure ⟨rfl, rfl, rfl, rfl, h⟩
    · rw [if_neg e, if_neg e]; exact coupled_maps _ fun _ _ => ⟨rfl, rfl, rfl, rfl, h⟩
  | draw j =>
    rw [common_eq (h := trivial), turn_draw, turn_draw]
    split_ifs
    · exact Coupled.pure ⟨rfl, rfl, rfl, rfl, h⟩
    refine coupled_binds _ fun r _ => ?_
    have f := h.fades (busy_drew j r.1)
    by_cases c : Option.isSome r.1 ∧ k j = none
    · rw [if_pos c, if_pos ⟨c.1, (refill_none κ k j).2 c.2⟩]
      exact coupled_maps _ fun q _ => ⟨rfl, rfl, (refill_update κ κ₀ k j q.1).symm, rfl, f.grow (by simp) fun l e => by
        by_cases d : l = j <;> simp [d, e]⟩
    · rw [if_neg c, if_neg fun e => c ⟨e.1, (refill_none κ k j).1 e.2⟩]
      refine Coupled.pure ⟨rfl, rfl, rfl, rfl, ?_⟩
      dsimp only; split_ifs with d
      exacts [f.grow (fun e => c ⟨d, e⟩) fun _ e => e, f]
  | start j x =>
    rw [common_eq (h := trivial), turn_start, turn_start]
    split_ifs
    · exact coupled_maps _ fun r _ => ⟨rfl, rfl, rfl, rfl, h.fades fun l b => book_began (s := s) j r.1 x ▸ b⟩
    · exact Coupled.pure ⟨rfl, rfl, rfl, rfl, h⟩
  | collect j n ρ =>
    rw [common_eq (h := trivial), turn_collect, turn_collect]
    cases s.runs j n
    · exact Coupled.pure ⟨rfl, rfl, rfl, rfl, h⟩
    refine coupled_maps _ fun o _ => ?_
    split_ifs with e
    · rcases o with ⟨_ | out, o⟩
      exacts [⟨rfl, rfl, rfl, rfl, h⟩, ⟨rfl, rfl, rfl, rfl, h.took N e ..⟩]
    · exact ⟨rfl, rfl, rfl, rfl, h⟩
  | commit j n =>
    rw [common_commit, turn_commit]
    split_ifs with c
    · obtain ⟨-, r, e⟩ := h.reads (.inl ⟨_, c.busy⟩)
      rw [refill_at e, pad_cells ν, part_out ν, part_back ν]
      exact coupled_maps _ fun y _ => ⟨rfl, rfl, rfl, rfl, h.fades (busy_committed j n _)⟩
    · exact Coupled.pure ⟨rfl, rfl, rfl, rfl, h⟩
  | «show» j n i b => rw [common_eq (h := trivial), turn_show, turn_show]; exact Coupled.pure ⟨rfl, rfl, rfl, rfl, h.fades (fades_showed N j n i b).1⟩
  | late x =>
    rw [common_late, turn_late]
    refine Coupled.map ((late_coupled g N key x ⟨rfl, rfl⟩ (φ := id) rfl fun j c l b _ _ => ?_).mono (fun r r' e => ?_) le_rfl le_rfl)
    · obtain ⟨-, r, e⟩ := h.reads b
      rw [refill_at e, pad_cells ν]; rfl
    · rcases e.2 with ⟨b, c⟩ | ⟨B, W, f, b, c⟩
      · exact ⟨e.1, b.trans c.symm, rfl, rfl, c ▸ h⟩
      · exact ⟨e.1, b.trans c.symm, rfl, rfl, c ▸ h.fades f.1⟩
  | engine z =>
    rcases z with z | z
    · rw [common_eq (h := trivial), turn_post (h := hx), turn_post (h := hx)]; exact coupled_maps _ fun _ _ => ⟨rfl, rfl, rfl, rfl, h⟩
    · rw [common_eq (h := trivial), turn_ask, turn_ask]; exact Coupled.pure ⟨rfl, rfl, rfl, rfl, h⟩

/-! ## The whole run -/
variable (L) in
def hostR : (x : Move L) → F.Home × L.Rings → F.Code L.Call L.Ans (x.Ans × F.Home × L.Rings)
  | .inl z, s => (·, s) <$> hashed z | .inr x, s => L.turn N key 0 x.1 s
def bodyR (P : KeyShown → L.Player (Bytes × Sig)) : F.Code L.Call L.Ans Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let r ← (P w).serve (hostR L N key) ({ fixed := True }, fun _ => none)
  last key r.1 r.2.1.desk.book
theorem play_eq (P : KeyShown → L.Player (Bytes × Sig)) : L.play N P = aside L.law (aside (fun _ => unif Out) (aside Table.law (bodyR N P))) := by
  rw [Layers.play, bodyR]; congr 9
/-- The last test under the fixed hash. -/
def won (m : Bytes × Sig) (B : Book p) : ℝ≥0∞ := mean (fixed (gH g) (accepts call 55 key.pub.pk m.1 m.2)) fun b => ind (b ∧ B.key ≠ none ∧ m.1 ∉ B.signed)
theorem mean_common (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ)) (ω : Wants L ν) (P) (t : τ) :
    mean (lawWith (HD h g ω) (bodyD L ν N P) t) (fun r => ind r.1) = mean (ideal Stock.key) fun key => mean (maskedKey key.2) fun w =>
      mean (lawWith (under (HD h g ω) (hostD L ν N key)) (P w) (({ fixed := True }, fun _ => none), t)) fun r => won g key r.1 r.2.1.1.desk.book := by
  rw [bodyD, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun w _ => ?_
  rw [mean_lawWith_seq]
  refine Eq.trans (mean_congr _ fun r _ => ?_) (mean_lawWith_serve _ (hostD L ν N key) _ _ _ fun r => won g key r.1.1 r.1.2.1.desk.book)
  rw [law_up, law_last key g fun _ _ => rfl, mean_map]; rfl
theorem real_le (P) (u : σ) : mean (lawWith (H₁ (sh a κ) g) (bodyR N P) (∅, u)) (fun r => ind r.1) ≤
    mean (lawWith (HD (sh a κ₀) g (cells ν κ g)) (bodyD L ν N P) (∅, u)) fun r => ind r.1 := by
  rw [mean_common, bodyR, mean_lawWith_sample_seq]
  refine mean_mono _ fun key _ => ?_
  rw [mean_lawWith_sample_seq]
  refine mean_mono _ fun w _ => ?_
  have S : MoulinCores.Sim (RelR κ) (under (H₁ (sh a κ) g) (hostR L N key)) (under (HD (sh a κ₀) g (cells ν κ g)) (hostD L ν N key)) := by
    rintro x ⟨⟨s, _⟩, t⟩ ⟨⟨_, k⟩, D, u⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, h⟩
    rcases x with z | ⟨x, hx⟩
    · simp only [Common.under, hostR, hostD, law_up, lawWith_map, hashed, lawWith_call, H₁, PMF.pure_map]
      exact Coupled.pure ⟨rfl, rfl, rfl, rfl, h⟩
    · exact Coupled.map (step_real ν a κ κ₀ g N key x hx u h)
  have := S.run (P w) (s := (({ fixed := True }, fun _ => none), ∅, u)) (t := (({ fixed := True }, fun _ => none), ∅, u))
    ⟨rfl, rfl, rfl, fun j b => by rcases b with ⟨_, b⟩ | ⟨_, b⟩ <;> exact (b rfl).elim, nofun⟩
    (fun r => won g key r.1 r.2.1.1.desk.book) (fun r => won g key r.1 r.2.1.1.desk.book) (fun _ => mean_le_one _ fun _ => ind_le_one _)
    fun r r' e => by rw [e.1, e.2.1]
  rw [one_mul, add_zero] at this
  rw [mean_lawWith_seq]
  refine (Eq.trans (mean_congr _ fun r _ => ?_) (mean_lawWith_serve _ (hostR L N key) _ _ _ fun r => won g key r.1.1 r.1.2.1.desk.book)).trans_le this
  rw [law_last key g fun _ _ => rfl, mean_map]; rfl

end MoulinTables.Two.Run.Keying
