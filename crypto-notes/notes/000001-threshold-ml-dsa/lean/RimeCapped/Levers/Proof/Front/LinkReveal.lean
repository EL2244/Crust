import RimeCapped.Levers.Proof.Front.LinkOpen
import Common.Tools.Encoding
/-! # Reveal in the middle game and in the front -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open RimeCapped.Mid (Hashes hashHost mean_each_succ folds folds_inv getD_set getD_snoc mean_each_pair mean_each_both)
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} (i : Fin ρ.T) (a : Rho × Mat) (x : Pair)

theorem need_seq {α β : Type} (v : α) (k : α → Step D β) : (need (some v) >>= k).run = (k v).run := rfl
theorem lift_seq {α β : Type} (d : Code D α) (k : α → Step D β) : (liftM d >>= k).run = d >>= fun v => (k v).run :=
  bind_assoc d (fun v => pure (some v)) _
/-- The core's state after Reveal on the attempt n. -/
def aimedAt (n : ℕ) (u : Core.Attempt ρ) (mu : Bytes) (v : Fin ρ.k × Option (Fin ρ.k → Option (Ready ρ))) (s : Core.State ρ) : Core.State ρ :=
  { s.stage n u ((v.2.bind (· v.1)).elim .done .aimed) with aimed := v.2.elim s.aimed fun _ => mu :: s.aimed }
theorem via_challenges (mu : Bytes) (I : ρ.Places) (w : Vec 6 ℤ) :
    (challenges call mu I w : P _).via (Code.hash D) = challenges (Code.hash D) mu I w := by
  have e {α : Type} {n : ℕ} (d : Fin n → P α) : (each n d).via (Code.hash D) = each n fun j => (d j).via (Code.hash D) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [each_succ, via_bind, ih, via_pure]
  simp only [challenges, e, ← bind_pure_comp, via_bind, via_pure, via_challengeOf', via_call]
/-- A draw, then code that does not read it. -/
def withDraw {α β : Type} (p : PMF α) (d : Code D β) : Code D (α × β) := sample p >>= fun v => (v, ·) <$> d
theorem mean_withDraw {α β : Type} (p : PMF α) (d : Code D β) (T : Table D) (F : (α × β) × Table D → ℝ≥0∞) :
    mean (run (withDraw p d) T) F = mean p fun v => mean (run d T) fun r => F ((v, r.1), r.2) := by
  simp only [withDraw, mean_run_bind, mean_run_sample, mean_run_map]
/-- The draws of a loop may come last. -/
theorem mean_each_withDraw {α β : Type} {n : ℕ} (p : PMF α) (d : Fin n → Code D β) (T : Table D) (F : (Fin n → α × β) × Table D → ℝ≥0∞) :
    mean (run (each n fun j => withDraw p (d j)) T) F =
      mean (run (each n d) T) fun r => mean (each n fun _ => p) fun w => F (fun j => (w j, r.1 j), r.2) := by
  induction n generalizing T with
  | zero => simp only [each_zero, mean_run_pure, mean_pure']; exact congrArg (fun v => F (v, T)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [mean_each_succ]
    simp only [each_succ, mean_run_bind, mean_withDraw, ih, mean_run_pure]
    rw [mean_comm]
    refine congrArg _ (funext fun r => (mean_comm _ _ _).trans (congrArg _ (funext fun r' => congrArg _ (funext fun v => congrArg _ (funext fun w => ?_)))))
    exact congrArg (fun x => F (x, r'.2)) (funext fun j => Fin.cases rfl (fun _ => rfl) j)
theorem reveal_one (u : Refined ρ) (sent : Fin ρ.K → ρ.Index) {mu : Bytes} (hmu : mu.length = 64) (live : Fin ρ.K → Option ρ.Fine)
    (others : Option (Fin ρ.T → Seed × HighPads ρ)) (j : Fin ρ.K) (kept : Option ρ.Fine) {s : Core.State ρ} {n slot : ℕ} {base keys g}
    (hs : s.attempts n = some ⟨slot, base, keys, u.y j, g⟩)
    (hg : u.kept j = none ∧ kept = none ∧ (g = .drawn ∨ g = .dropped) ∨ ∃ e I r, u.kept j = some ⟨e, I, (u.y j).1, (u.y j).2 + r⟩ ∧
      kept = some (u.fine j + steps I r) ∧ g = .kept e I r) (f : Front.State D) (T : Table D) Φ :
    after a.2 x (Front.core D (.reveal n (do
      let o ← others; let S' ← live j
      pure ⟨mu, u.S j - sent j - ∑ l ∈ univ.erase i, pad (u.lows l j) ((o l).2 j).1, S' - (← kept) - ∑ l, ((o l).2 j).2,
        ρ.rate u.pk⟩))) (world T f s) Φ =
    mean (run (withDraw (residue ρ.k) (aim (D := D) i a u sent mu live others j).run) T) fun r => Φ (some (idx a.2 (u.y j), kept.map (· - u.fine j), r.1.1))
      (world r.2 f (aimedAt n ⟨slot, base, keys, u.y j, g⟩ mu r.1 s)) := by
  rw [after_core, mean_withDraw]
  simp only [world, Core.answer, hs]
  rcases hg with ⟨h1, rfl, h3⟩ | ⟨e, I, r, h1, rfl, rfl⟩
  · have : (aim (D := D) i a u sent mu live others j).run = pure none := by
      rw [aim, h1]; cases others <;> cases live j <;> rfl
    simp only [this, mean_run_pure]
    rcases h3 with rfl | rfl <;> exact (mean_lawWith_map ..).trans (mean_lawWith_sample ..)
  simp only [Option.map_some, add_sub_cancel_left]
  refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun m => ?_))
  rcases others with _ | o
  · rw [show (aim (D := D) i a u sent mu live none j).run = pure none from rfl, mean_run_pure]; exact mean_pure _ _
  rcases hl : live j with _ | S'
  · have : (aim (D := D) i a u sent mu live (some o) j).run = pure none := by rw [aim, hl]; rfl
    rw [this, mean_run_pure]; exact mean_pure _ _
  let w := position e I (u.S j - (sent j - idx a.2 (u.y j)) - ∑ l ∈ univ.erase i, pad (u.lows l j) ((o l).2 j).1)
    (S' - u.fine j - ∑ l, ((o l).2 j).2)
  have e1 : (aim (D := D) i a u sent mu live (some o) j).run = (challenges call mu I w).via (Code.hash D) >>= fun cs =>
      pure (some (chosen u.pk mu ⟨e, I, (u.y j).1, (u.y j).2 + r⟩ w cs)) := by
    rw [aim, hl, h1, need_seq, need_seq, need_seq, via_challenges]
    exact lift_seq _ _
  have e2 : position e I (index (image a.2 (u.y j)) + (u.S j - sent j - ∑ l ∈ univ.erase i, pad (u.lows l j) ((o l).2 j).1))
      (steps I r + (S' - (u.fine j + steps I r) - ∑ l, ((o l).2 j).2)) = w := by
    congr 1
    · unfold idx; abel
    · abel
  rw [e1, mean_run_bind]
  simp only [mean_run_pure, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.filter_some, hmu, decide_true, if_true,
    Option.elim_some, e2, mean_lawWith_seq, mean_lawWith_pure]
  refine Eq.trans (congrArg _ (funext fun v => ?_)) (mean_run_via (challenges call mu I w) T fun cs t h =>
    Φ (some (idx a.2 (u.y j), some (steps I r), m)) ({ f with table := t }, aimedAt n ⟨slot, base, keys, u.y j, .kept e I r⟩ mu
      (m, some (chosen u.pk mu ⟨e, I, (u.y j).1, (u.y j).2 + r⟩ w cs)) s, h)).symm
  simp only [aimedAt, chosen, Option.bind_some, Option.elim_some]
  rcases picked (ρ.rate u.pk) mu I w v.1 m with _ | z <;> rfl
theorem leaves_all {α : Type} {P : α → Prop} (h : ∀ v, P v) (d : Code D α) : Leaves P d := by
  induction d with
  | ret v => exact h v
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem aim_live (u : Refined ρ) (sent : Fin ρ.K → ρ.Index) (mu : Bytes) (live : Fin ρ.K → Option ρ.Fine)
    (others : Option (Fin ρ.T → Seed × HighPads ρ)) (j : Fin ρ.K) :
    Leaves (fun v => v.isSome → (live j).isSome) (aim (D := D) i a u sent mu live others j).run := by
  rw [aim]
  cases others <;> cases live j <;> cases u.kept j <;> first | exact fun h => h | exact leaves_all (fun _ _ => rfl) _
theorem leaves_each {α : Type} {n : ℕ} {d : Fin n → Code D α} {P : Fin n → α → Prop} (h : ∀ j, Leaves (P j) (d j)) (T : Table D) :
    ∀ r ∈ (run (each n d) T).support, ∀ j, P j (r.1 j) := by
  induction n generalizing T with
  | zero => exact fun _ _ j => j.elim0
  | succ n ih =>
    intro r hr
    obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    exact Fin.cases (lawWith_leaves (h 0) T v hv) (ih (fun j => h j.succ) _ w hw)

theorem after_ranks (T : Table D) (f : Front.State D) (c : Core.State ρ) (vw : Dig) (others : Option (Fin ρ.T → Seed × HighPads ρ))
    (ns : Fin ρ.K → Fin ρ.k) (Φ : World D → ℝ≥0∞) : after a.2 x (each ρ.K fun j => (others.map fun o l => (o l).1).elim (pure ()) fun sds =>
      Front.write D (.rank vw sds j) (ns j)) (world T f c) (fun _ s => Φ s) = Φ (world (ranked T vw others ns) f c) := by
  rcases others with _ | o
  · exact ((Mirrors.each fun _ => Mirrors.pure ()) _ _ _ _).trans (by rw [each_pure, mean_run_pure]; rfl)
  · exact after_writes _ _ (fun j => .rank vw (fun l => (o l).1) j) ns _
theorem reveal_sim (hn : 1 ≤ ρ.ns) {t : St ρ} {f : Front.State D} {c : Core.State ρ} (L : Tied t f c) (T : Table D) (h : ℕ) (msg : Bytes)
    (live : Fin ρ.K → Option ρ.Fine) : Sim a.2 x (answer D i a x (.reveal h msg live) (t, T)) (Front.answer D i a (.reveal h msg live))
      (world T f c) Moved := by
  refine take_sim hn L T h 3 _ _ (fun k sh g hk hs hst hg => ?_) fun k hk hs => ?_
  swap
  · have m := L.recs h k hk
    rcases e : f.sessions.getD h none with _ | sh <;> rw [e] at m hs <;> cases hl : t.log k <;> rw [hl] at m <;>
      first | rfl | exact m.elim | exact absurd m.1 (hs sh rfl)
  have m := L.recs h k hk
  have far := L.far_own hs (by omega)
  have room := L.room h sh hs (by omega)
  rw [hs] at m
  cases hl : t.log k <;> rw [hl] at m <;> try (first | exact m.elim | (have := m.1; omega))
  rename_i u sent'
  obtain ⟨key, hkey⟩ := Option.isSome_iff_exists.1 (L.keyed (by simp [hg]))
  obtain ⟨_, cm, _, sent, _, start, _, _, _, _, seeds, seeds', _, kept, live', flags⟩ := sh
  obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, m⟩ := m
  choose base keys st m hm using m
  have same : ∀ j, (kept j).isSome = (u.kept j).isSome := fun j => by
    rcases hm j with ⟨h1, h2, -⟩ | ⟨e, I, r, h1, h2, -⟩ <;> simp only at h2 <;> simp [h1, h2]
  intro F Φ hF
  simp only [hg, hkey, Option.elim_some, reveal, after_obind, after_test, same]
  split_ifs with q
  swap
  · rw [mean_pure']; exact hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
  simp only [Option.elim_some, after_oget, after_need, after_lift, show (world T f c).1.key = some key from L.key.trans hkey]
  rw [Mirrors.digest, mean_bind']
  refine mean_mono _ fun d hd => ?_
  have hmu : d.1.length = 64 := lawWith_leaves (P := fun mu : Bytes => mu.length = 64)
    (p := digest (Code.hash D) (.of a key) msg) (fun _ _ => length_take64 _) T d hd
  simp only [Option.elim_some, after_fresh, mean_bind']
  refine mean_mono _ fun sd _ => ?_
  let others := Front.found i sd fun l x p => d.2.high g l x = some ((u.list l).2, some p)
  let old (j : Fin ρ.K) : Core.Attempt ρ := ⟨u.first + j % ρ.ns, base j, keys j, u.y j, st j⟩
  let I (m : ℕ) (s : Core.State ρ) : Prop := ∀ j : Fin ρ.K, m ≤ j.val → s.attempts (start + j) = some (old j)
  have keep (j : Fin ρ.K) s v (hi : I j s) : I (j + 1) (aimedAt (start + j) (old j) d.1 v s) := fun j' l =>
    (update_of_ne (by omega) _ _).trans (hi j' (by omega))
  refine le_of_le_of_eq ?_ (after_each _ (fun j => withDraw (residue ρ.k) (aim (D := D) i a u sent d.1 live others j).run)
    (fun j v => some (idx a.2 (u.y j), (kept j).map (· - u.fine j), v.1))
    (fun j v => aimedAt (start + j) (old j) d.1 v) I f
    (fun j s hi T Φ => reveal_one i a x u sent hmu live others j (kept j) (hi j le_rfl) (hm j) f T Φ) keep (fun j _ => m j) _ _).symm
  rw [mean_each_withDraw]
  refine mean_mono _ fun r hr => mean_mono _ fun ns _ => ?_
  simp only [every_some, Option.elim_some, after_write, after_odiscard, after_lift, after_opure, mean_pure', Option.map_some]
  refine mean_mono _ fun spare _ => le_of_le_of_eq (hF _ _ _
    (.inr ⟨sd, _, _, folds ρ.K (fun j => aimedAt (start + j) (old j) d.1 (ns j, r.1 j)) c, rfl, rfl, ?_, ?_⟩)) (after_ranks a x _ _ _ _ others ns _).symm
  · congr 6
    funext j
    refine Prod.ext rfl ?_
    rcases hm j with ⟨h1, h2, -⟩ | ⟨e, I, r, h1, h2, -⟩ <;> simp only at h2 <;> simp [highPads, fines, h1, h2]
  obtain ⟨a1, a2⟩ := folds_attempts (b := start) (g := fun j => aimedAt (start + j) (old j) d.1 (ns j, r.1 j))
    (new := fun j => some { old j with stage := ((r.1 j).bind (· (ns j))).elim .done .aimed }) I (fun j s => keep j s _) (fun _ _ _ => rfl) (s := c) fun j _ => m j
  obtain ⟨b1, b2, b3, b4⟩ := folds_inv (g := fun j => aimedAt (start + j) (old j) d.1 (ns j, r.1 j)) (fun _ s => s.key = c.key ∧ s.books = c.books ∧
    s.flagged = c.flagged ∧ ∀ y ∈ s.aimed, y ∈ d.1 :: t.aimed) (fun j s hs => ⟨hs.1, hs.2.1, hs.2.2.1, fun y hy => by
      rcases e : r.1 j with _ | v <;> rw [e] at hy
      · exact hs.2.2.2 y hy
      · exact (List.mem_cons.1 hy).elim (· ▸ List.mem_cons_self) (hs.2.2.2 y)⟩)
    (s := c) ⟨rfl, rfl, rfl, fun y hy => List.mem_cons_of_mem _ (L.aimed y hy)⟩
  exact L.set hn hk far ⟨rfl, rfl, rfl, rfl, rfl⟩ b1 (b2.trans L.books) ⟨le_rfl, le_rfl, fun _ _ m => m⟩ L.next b4 (b3 ▸ L.flagged) a2
    ⟨rfl, rfl, rfl, rfl, fun j => ⟨fun z => leaves_each (fun j => aim_live i a u sent d.1 live others j) _ r hr j (Option.isSome_of_isSome_bind z), _, _, _, a1 j⟩⟩
    (by rintro _ ⟨⟩; exact ⟨fun _ => room, fun _ => rfl⟩)
end RimeCapped.Levers.Mid
