import Glaze.Finer.Game.Proof.Generated.PlantHidesCells
import Glaze.Finer.Game.Proof.Generated.PlantWritesEarly
-- A copy of `Glaze.Game.Proof.Generated.PlantHidesCommit` for cells of 11 bits and more signers.
/-! # Hidden seeds and keys: the call that commits -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {α β : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {i : Party Γ.ρ} {v : Entries Γ.ρ}
  {run : ℕ} {s : SeedList Γ.ρ} {salt : Dig} {ω : Names Γ.ρ} {A : Set (Entries Γ.ρ × Slot Γ.ρ)} {K : Set (Slot Γ.ρ × B32)} {m u : Mach Γ R}
  {c : Core Γ.ρ} {p : Side Γ.ρ} {G : Finset (Party Γ.ρ)}

/-! ## Noises -/
theorem named_key (f : Fit C) (g : Good C R₀ c) (x : Ctx i v run s salt c) (hi : i ∈ G) (e : Γ.ρ.noise G ≠ none) (a : Disjoint C G) :
    Named C ω (act C c) v (.noiseKey G (among (reseed C (front ω) v s) G)) := g.key_among x.got hi (f.noise G e (ne_empty_of_mem hi) a)
theorem front_fresh (x) : front (fresh ω v {.inr G} x) = front ω := funext fun _ => if_neg (by simp)
section
variable {d : DecidableEq (Entries Γ.ρ × Finset (Party Γ.ρ))}
theorem act_noise (y : Pair) : act C { c with noises := update c.noises (v, G) (some y) } =
    act C c ∪ {z | z.1 = v ∧ z.2 ∈ ({.inr G} : Finset (Slot Γ.ρ))} := by
  ext ⟨w, U | G'⟩
  · simp [act]
  · by_cases e : (w, G') = (v, G)
    · cases e; simp [act]
    · have : ¬ (w = v ∧ G' = G) := fun ⟨a, b⟩ => e (by rw [a, b])
      simp [act, update_of_ne e, this]
theorem good_noise (g : Good C R₀ c) (x : Ctx i v run s salt c) (hi : i ∈ G) (a : Disjoint C G) (y : Pair) :
    Good C R₀ { c with noises := update c.noises (v, G) (some y) } :=
  ⟨g.tosses, g.owner, g.got, g.mail, g.opened, g.numbered, g.hidden, g.pieces, fun w G' h => (update_cases' h).elim
    (fun e => by cases e; exact ⟨x.ripe, a, ne_empty_of_mem hi⟩) (g.noises w G'), g.pairs⟩
/-- A new noise key, and the noise under it. -/
theorem tie_noise (f : Fit C) (t : Tabs C ω (act C c) c p.table) (h : Holds C (front ω) c p) (g : Good C R₀ c) (x : Ctx i v run s salt c)
    (hi : i ∈ G) (e : Γ.ρ.noise G ≠ none) (a : Disjoint C G) (w : c.noises (v, G) = none) {k : B32}
    (ok : ¬ Meets (act C c) (asked C c) ω {.inr G} fun _ => k) : p.table (.noise k salt G) = none ∧ ∀ y : Pair,
    Tie C R₀ (fresh ω v {.inr G} fun _ => k) (act C c ∪ {z | z.1 = v ∧ z.2 ∈ ({.inr G} : Finset (Slot Γ.ρ))}) (asked C c)
      { c with noises := update c.noises (v, G) (some y) }
      { p with table := update (update p.table (.noiseKey G (among (reseed C (front ω) v s) G)) (some k)) (.noise k salt G) (some y) } := by
  have t' := t.fresh (v := v) g (fun s hs => by rw [mem_singleton.1 hs]; exact not_not.2 w) ok
  set ω' := fresh ω v {.inr G} fun _ => k
  have val : ω' (v, .inr G) = k := fresh_new (mem_singleton_self _)
  have fr : front ω' = front ω := front_fresh _
  have h' : Holds C (front ω') c p := fr ▸ h
  obtain ⟨z, n₀, n₁⟩ := named_key (ω := ω') f g x hi e a
  replace n₁ : Named C ω' _ v _ := ⟨z, Set.mem_union_left {z | z.1 = v ∧ z.2 ∈ ({.inr G} : Finset (Slot Γ.ρ))} n₀, n₁⟩
  rw [fr] at n₁
  have n₂ : Named C ω' (act C c ∪ {z | z.1 = v ∧ z.2 ∈ ({.inr G} : Finset (Slot Γ.ρ))}) v (.noise k salt G) :=
    ⟨.inr G, .inr ⟨rfl, mem_singleton_self _⟩, by rw [val]; exact if_pos a⟩
  refine ⟨t'.blank v _ n₂ w, fun y => ⟨t'.write v rfl (fun z => ?_) (fun w z h => ?_) fun z y' h => ?_, ⟨h'.1, h'.2, h'.3, h'.4⟩,
    good_noise g x hi a y, act_noise y, le_rfl⟩⟩
  · by_cases b : z = .noise k salt G
    · exact .inr (b ▸ ⟨t'.blank v _ n₂ w, n₂, by simp [Blank]⟩)
    · simp only [update_of_ne b]
      exact one_write (P := fun z => Named C ω' _ v z ∧ ¬ Blank _ v z) (t'.blank v _ n₁ w) ⟨n₁, by simp [Blank]⟩ z
  · cases z <;> first | exact h | exact of_update h
  · cases z <;> try exact .inl h
    · obtain ⟨v', h, rfl, l, hl, s', o, rfl⟩ := h
      rcases update_cases' h with o' | h
      · cases o'
        rw [g.among_eq x.numbered a hi hl x.got o, fr, val]
        exact .inr (by simp [update_of_ne])
      · exact .inl ⟨v', h, rfl, l, hl, s', o, rfl⟩
    · obtain ⟨v', h, b, h'⟩ := h
      rcases update_cases h with ⟨o', rfl⟩ | h
      · cases o'; cases x.salted.unique h'; cases b.trans val; exact .inr (by simp only [update_self])
      · exact .inl ⟨v', h, b, h'⟩
end
/-- The estimate of one group. -/
def group (i : Party Γ.ρ) (salt : Dig) (y : PieceSet Γ.ρ → Pair) (s : SeedList Γ.ρ) (G : Finset (Party Γ.ρ)) : Calls₅ Γ Pair :=
  if i ∉ G ∨ Γ.ρ.noise G = none then pure 0 else do
    (∑ U with Disjoint U.1 G, y U + ·) <$> ora₅ (.noise (← ora₅ (.noiseKey G (among s G))) salt G)
/-- The two reads at level 2. -/
def keyed (salt : Dig) (y : Pair) (s : SeedList Γ.ρ) (G : Finset (Party Γ.ρ)) (m : Mach Γ R) : OnHash Γ (Pair × Mach Γ R) :=
  m.read (.noiseKey G s) >>= fun r => (fun r' => (y + r'.1, r'.2)) <$> r.2.read (.noise r.1 salt G)
theorem serve_keyed (y : Pair) (m : Mach Γ R) :
    (ora₅ (.noiseKey G s) >>= fun k => (y + ·) <$> ora₅ (.noise k salt G)).serve (low C 2 i v) m = keyed salt y s G m := by
  simp only [ora₅, serve_seq, serve_map, serve_call, low, show ¬ 3 ≤ 2 by norm_num, false_and, if_false]; rfl
theorem serve_apart (a : Disjoint C G) (y : Pair) (m : Mach Γ R) :
    (ora₅ (.noiseKey G s) >>= fun k => (y + ·) <$> ora₅ (.noise k salt G)).serve (low C 3 i v) m =
      (fun r => (y + r.1, { m with noises := r.2 })) <$> cell m.noises (v, G) (sample (Ora₅.noise 0 salt G).law) := by
  simp only [ora₅, serve_seq, serve_map, serve_call, low, le_refl, a, and_self, if_true, pure_bind, Functor.map_map]
theorem sim_group (f : Fit C) (y G) :
    Sim R C R₀ i v (Ctx i v run s salt) 1 (fun s₀ => group i salt y (reseed C s₀ v s) G) (group i salt y s G) := by
  unfold group
  by_cases e : i ∉ G ∨ Γ.ρ.noise G = none
  · simp only [if_pos e]; exact (Sim.pure _).mono (Nat.zero_le _)
  simp only [if_neg e]
  obtain ⟨hi, e⟩ := not_or.1 e
  replace hi := not_not.1 hi
  by_cases a : Disjoint C G; swap
  · refine (Sim.of_alike fun ω A K => ?_).mono (Nat.zero_le _)
    rw [among_reseed a]
    refine Runs.bind (.call fun m u h => ?_) fun k => .map (.call fun m u h => ?_) _ <;> simp only [low, a, and_false, if_false]
    · exact h.read (z := .noiseKey G (among s G)) (by simp [key, pick_none a])
    · exact h.read (z := .noise k salt G) (if_neg a)
  intro σ H q F F' ahead u h ν x g fl
  simp only [serve_keyed, serve_apart a]
  unfold cell
  rcases w : u.noises (v, G) with _ | b
  · have st := step_le (Common.unif B32) (fun ω k => fresh ω v {.inr G} fun _ => k)
      (fun ω k => Meets (act C (core u)) (asked C (core u)) ω {.inr G} fun _ => k)
      (act C (core u) ∪ {z | z.1 = v ∧ z.2 ∈ ({.inr G} : Finset (Slot Γ.ρ))}) (asked C (core u)) ahead (H := H) (h := h) (u := u) (ν := ν)
      (e := left C R₀ (q + 1) u) (P := fun s₀ => keyed salt (∑ U with Disjoint U.1 G, y U) (among (reseed C s₀ v s) G) G)
      (P' := (fun r => (∑ U with Disjoint U.1 G, y U + r.1, { u with noises := r.2 })) <$>
        (fun a => (a, @update _ _ (fun _ _ => propDecidable _) u.noises (v, G) (some a))) <$> sample (Ora₅.noise 0 salt G).law)
      (fun ω k m => (fun r' => (∑ U with Disjoint U.1 G, y U + r'.1, r'.2)) <$>
        Mach.read { m with table := update m.table (.noiseKey G (among (reseed C (front ω) v s) G)) (some k) } (.noise k salt G))
    refine st (fun ω m ⟨p, o, t, _⟩ => ?_) (fun ω k => by rw [front_fresh]) (fun ω m k ⟨p, o, t, hs⟩ ok => ?_)
      (flat_fresh (val := fun k _ => k) fl fun _ _ b => (Seeding.guess b).le) ?_
    · subst o
      rw [keyed, Mach.read, show (lower u p).table _ = none from t.blank v _ (named_key f g x hi e a) w]
      simp only [Option.elim_none, _root_.bind_map_left, mean_lawWith_sample_seq]
      exact le_rfl
    · subst o
      obtain ⟨free, tie⟩ := tie_noise (d := fun _ _ => propDecidable _) f t hs g x hi e a w ok
      rw [Mach.read, show Lab.table _ (.noise k salt G) = none from (update_of_ne (by simp) ..).trans free]
      simp only [Option.elim_none, Functor.map_map]
      exact .both _ fun b => ⟨⟨rfl, _, rfl, tie b⟩, x.got, x.owner, x.numbered, x.salted⟩
    · refine pay_fresh (val := fun k _ => k) (fun _ _ b => (Seeding.guess b).le)
        (fun s hs => by rw [mem_singleton.1 hs]; exact not_not.2 w) (fun s _ => ?_) ν
      rw [← act_noise (d := fun _ _ => propDecidable _) 0]
      exact (good_noise g x hi a 0).views_le s
  · have st := step_le' (fun _ => False) (asked C (core u)) ahead (H := H) (h := h) (u := u) (ν := ν) (e := left C R₀ (q + 1) u)
      (P := fun s₀ => keyed salt (∑ U with Disjoint U.1 G, y U) (among (reseed C s₀ v s) G) G) (P' := pure (∑ U with Disjoint U.1 G, y U + b, u))
    refine le_trans (st (fun ω m near _ => ?_) fl (by simpa [left] using pot_mono (Nat.le_add_right ..) le_rfl)) (le_of_eq ?_); swap
    · rfl
    obtain ⟨p, rfl, t, -⟩ := id near
    have a₁ : (lower u p).table (.noiseKey G (among (reseed C (front ω) v s) G)) = some (ω (v, .inr G)) :=
      t.full _ _ ⟨v, by simp [core, w], rfl, i, hi, s, x.got, rfl⟩
    have a₂ : (lower u p).table (.noise (ω (v, .inr G)) salt G) = some b := t.full _ _ ⟨v, w, rfl, x.salted⟩
    simp only [keyed, Mach.read, a₁, Option.elim_some, pure_bind, a₂]
    exact .pure ⟨⟨rfl, near.close g le_rfl⟩, x⟩

/-! ## The code of the call -/
def tail (i : Party Γ.ρ) (t : Trail Γ.ρ) (M : Mat) (y : PieceSet Γ.ρ → Pair) (e : Finset (Party Γ.ρ) → Pair) (pair : Party Γ.ρ → B32) :
    Calls₅ Γ (Dig × Deal Γ.ρ × (Party Γ.ρ → B32) × Part × B32) := do
  let ψ ← sample (ownNoise Γ.ρ); let σ := ∑ U with Deals i U, y U
  let r ← forMembers (univ.erase i) 0 fun l => ask₅ (.mask (t.step 1) l)
  let part := trim Γ.ρ ((modPair (σ + ψ), image M σ) + signed univ i r)
  let fresh ← sample (Common.unif B32)
  (·, ⟨y, e⟩, pair, part, fresh) <$> ora₅ (.commit i t part fresh)
/-- What the code draws and reads, from the seeds alone. -/
def body (i : Party Γ.ρ) (t : Trail Γ.ρ) (salt : Dig) (M : Mat) (s : SeedList Γ.ρ) :
    Calls₅ Γ (Dig × Deal Γ.ρ × (Party Γ.ρ → B32) × Part × B32) := do
  let y ← across fun U => (s U).elim (pure 0) fun x => ora₅ (.piece x salt U)
  let e ← across (group i salt y s)
  let pair ← each _ fun l => ora₅ (.pairKey (min i l) (max i l) (among s {i, l}) salt)
  tail i t M y e pair
def stored (x : Secrets Γ.ρ) (r : Deal Γ.ρ × (Party Γ.ρ → B32) × Part × B32) : Secrets Γ.ρ :=
  { x with key := r.1, pair := r.2.1, part := r.2.2.1, fresh := r.2.2.2 }
theorem operate_commit (t M) (x : Secrets Γ.ρ) (L) : operate₅ test i run (.commit t salt M) (x, L) =
    (fun r => (r.1, stored x r.2, L)) <$> body i t salt M x.seeds := by
  simp only [operate₅, body, tail, _root_.map_bind, Functor.map_map]; rfl
theorem alike_tail (t M y e pair) : Alike R C R₀ i v (Ctx i v run s salt) ω A K (tail i t M y e pair) (tail i t M y e pair) := by
  have mask (l) : Alike R C R₀ i v (Ctx i v run s salt) ω A K (ask₅ (.mask (t.step 1) l)) (ask₅ (.mask (t.step 1) l)) :=
    Runs.call fun m u ⟨⟨p, o, a⟩, x⟩ => o ▸ (ask_lower u p (some i) (x := .mask _ l) trivial).mono
      fun r r' ⟨e₁, e₂, e₃⟩ => ⟨e₁, ⟨p, e₂, e₃ ▸ a⟩, e₃ ▸ x⟩
  have commit (x y) : Alike R C R₀ i v (Ctx i v run s salt) ω A K (ora₅ (.commit i t x y)) (ora₅ (.commit i t x y)) :=
    Runs.call fun m u h => by
      simp only [low, le_refl, if_true, show 2 ≤ 3 by norm_num]
      exact .both _ fun _ => ⟨rfl, h⟩
  exact (Runs.sample _).bind fun ψ => (Runs.each fun l => .ite (fun _ => mask l) fun _ => .pure _).bind fun r =>
    (Runs.sample _).bind fun fresh => (commit _ fresh).map _
theorem sim_body (f : Fit C) (t M) :
    Sim R C R₀ i v (Ctx i v run s salt) (3 * 2 ^ Γ.ρ.N) (fun s₀ => body i t salt M (reseed C s₀ v s)) (body i t salt M s) := by
  have one : Sim R C R₀ i v (Ctx i v run s salt) 0 (fun s₀ => across fun U => (reseed C s₀ v s U).elim (pure 0) fun x => ora₅ (.piece x salt U))
      (across fun U => (s U).elim (pure 0) fun x => ora₅ (.piece x salt U)) := .of_alike fun ω A K => Runs.across alike_piece
  have two (y) : Sim R C R₀ i v (Ctx i v run s salt) _ (fun s₀ => across (group i salt y (reseed C s₀ v s))) (across (group i salt y s)) :=
    .across (sim_group f y)
  have three : Sim R C R₀ i v (Ctx i v run s salt) 0
      (fun s₀ => each _ fun l => ora₅ (.pairKey (min i l) (max i l) (among (reseed C s₀ v s) {i, l}) salt))
      (each _ fun l => ora₅ (.pairKey (min i l) (max i l) (among s {i, l}) salt)) := .of_alike fun ω A K => Runs.each (alike_pair f)
  have four (y e pair) : Sim R C R₀ i v (Ctx i v run s salt) 0 (fun _ => tail i t M y e pair) (tail i t M y e pair) :=
    .of_alike fun _ _ _ => alike_tail t M y e pair
  exact (one.bind fun y => (two y).bind fun e => three.bind fun pair => four y e pair).mono
    (by simp only [Fintype.card_finset, Fintype.card_fin]; omega)

/-! ## The call -/
/-- The salt and the matrix of the view. -/
def opening (v : Entries Γ.ρ) (m : Mach Γ R) : OnHash Γ (((Dig × Rho) × Mat) × Mach Γ R) :=
  m.read (.salt v (m.coins v)) >>= fun r => (fun r' => ((r.1, r'.1), r'.2)) <$> r.2.read (.matrix r.1.2)
def seeded (v : Entries Γ.ρ) (y : (Dig × Rho) × Mat) (m : Mach Γ R) : Mach Γ R := { m with seed := update m.seed v (y.1.1, y.1.2, y.2) }
variable (test C i run salt) in
def rest (k : ℕ) (t : Trail Γ.ρ) (M : Mat) (y : (Dig × Rho) × Mat) (m : Mach Γ R) : OnHash Γ (Dig × Mach Γ R) :=
  (fun r => (r.1, r.2.after (.act i run (.commit t salt M)) r.1)) <$>
    byCode test C k i run (t.step 1) (.commit t salt M) ((seeded (t.step 1) y m).halt (salt ≠ y.1.1 ∨ M ≠ y.2))
theorem go_commit {k} (hk : ¬ 4 ≤ k) (X t M) (m : Mach Γ R) : go test C k X (.act i run (.commit t salt M)) m =
    opening (t.step 1) m >>= fun r => rest test C i run salt k t M r.1 r.2 := by
  simp only [go, answer, if_neg hk, opening, _root_.map_bind, LawfulMonad.bind_assoc, _root_.bind_map_left]; rfl
/-- The state after the call. -/
def done (i : Party Γ.ρ) (run : ℕ) (t : Trail Γ.ρ) (x : Secrets Γ.ρ) (L : Loaded Γ)
    (r : (Dig × Deal Γ.ρ × (Party Γ.ρ → B32) × Part × B32) × Mach Γ R) : Dig × Mach Γ R :=
  (r.1.1, { r.2 with
    secrets := update r.2.secrets (i, run) (stored x r.1.2), keys := update r.2.keys i L
    made := update r.2.made (t.step 1, i) (some (t, r.1.1)) })
theorem rest_eq (k t) (y : (Dig × Rho) × Mat) (m : Mach Γ R) : rest test C i run y.1.1 k t y.2 y m =
    done i run t (m.secrets (i, run)) (m.keys i) <$>
      (body i t y.1.1 y.2 (m.secrets (i, run)).seeds).serve (low C k i (t.step 1)) (seeded (t.step 1) y m) := by
  rw [rest, Writing.halt_of _ (by simp), byCode, operate_commit, serve_map]
  simp only [Functor.map_map]; rfl
theorem step_commit (f : Fit C) (i run t salt M) : Step test C n Qr R₀ (.act i run (.commit t salt M)) := by
  intro R σ H X q F F' ahead stop u h ν ⟨hi, own, num, _⟩ g fl
  obtain ⟨s, got, -⟩ := g.agreed (v := t.step 1) num hi
  simp only [go_commit (show ¬ 4 ≤ 2 by norm_num), go_commit (show ¬ 4 ≤ 3 by norm_num), mean_lawWith_seq]
  refine step_le' (fun _ => False) (asked C (core u)) (J := fun y => Ctx i (t.step 1) run s y.1.1) (q := q + 3 * 2 ^ Γ.ρ.N)
    (F := fun _ r => mean (lawWith H (rest test C i run salt 2 t M r.1.1 r.1.2) r.2) F) (P := fun _ => opening (t.step 1))
    ⟨fun s₀ _ => mean_le_one _ (ahead.one s₀), fun y u h ν x g fl => ?_⟩ (fun ω m near _ => ?_) fl (le_of_eq (by rw [mean_const, ind_false, zero_add]; rfl))
  · by_cases ne : salt ≠ y.1.1 ∨ M ≠ y.2
    · refine (mean_le _ fun ω _ => best_le fun m _ => mean_le _ fun r hr => (stop r ?_).le).trans zero_le
      exact lawWith_leaves (Writing.leaves_map (P' := fun r => r.2.stop) (Writing.Stays.byCode (Or.inr ne) ..) fun _ => id) _ r hr
    obtain ⟨rfl, rfl⟩ : salt = y.1.1 ∧ M = y.2 := by simpa only [not_or, not_not] using ne
    have seeds : (u.secrets (i, run)).seeds = s := (g.got _ i s x.got).1 run x.owner
    simp only [rest_eq, mean_lawWith_map, seeds]
    refine le_trans (mean_mono _ fun ω _ => best_le fun m ⟨p, o, a, b⟩ => ?_) (sim_body f t y.2 σ H q
      (fun s₀ r => F (done i run t { u.secrets (i, run) with seeds := reseed C s₀ (t.step 1) s } (u.keys i) r.1, r.2)) _
      ⟨fun s₀ _ => ahead.one s₀ _, fun r u' h' ν' x' g' fl' => ?_⟩ (seeded (t.step 1) y u) h ν x g fl)
    · subst o
      have e : (lower u p).secrets (i, run) = { u.secrets (i, run) with seeds := reseed C (front ω) (t.step 1) s } := by
        rw [← b.seeds _ i run s x.owner x.got]; rfl
      have near : Near C ω (seeded (t.step 1) y (lower u p)) (seeded (t.step 1) y u) := ⟨p, rfl, a, b⟩
      rw [e, show (lower u p).keys i = u.keys i from rfl]
      exact le_of_eq_of_le (by rfl) (le_best near _)
    · have e : core (done i run t (u.secrets (i, run)) (u.keys i) (r, u')).2 = core u' :=
        (core_secrets u' _ _ (update u'.keys i (u.keys i))).trans (by
          rw [show (stored (u.secrets (i, run)) r.2).seeds = (core u').seeds (i, run) from seeds.trans ((g'.got _ i s x'.got).1 run x'.owner).symm,
            update_eq_self])
      have := ahead.le r.1 (done i run t (u.secrets (i, run)) (u.keys i) (r, u')).2 h' ν' trivial (e ▸ g') (e ▸ fl')
      rw [left, e] at this
      refine le_trans (mean_mono _ fun ω _ => best_le fun m ⟨p, o, a, b⟩ => ?_) this
      subst o
      refine le_best (f := fun m => F ((r.1, m), h')) ⟨p, ?_, e ▸ a, e ▸ b⟩
      have := lower_secrets u' p (i, run) (stored (u.secrets (i, run)) r.2) (reseed C (front ω) (t.step 1) s) (update u'.keys i (u.keys i))
      rw [show update p.seeds (i, run) (reseed C (front ω) (t.step 1) s) = p.seeds by rw [← b.seeds _ i run s x'.owner x'.got, update_eq_self]] at this
      exact congrArg (fun m : Mach Γ R => ({ m with made := update u'.made (t.step 1, i) (some (t, r.1)) } : Mach Γ R)) this
  · obtain ⟨p, rfl, -⟩ := id near
    refine (((near.close g le_rfl).read' (z := .salt (t.step 1) (u.coins (t.step 1))) rfl).leaves (read_leaves u _)).bind ?_
    rintro ⟨y, m'⟩ ⟨_, u'⟩ ⟨⟨rfl, a⟩, T, e, b, -⟩
    have x : Ctx i (t.step 1) run s y.1 (core u') := by
      obtain rfl : u' = _ := e
      exact ⟨got, own, num, y.2, b⟩
    exact (With.read ⟨a, x⟩ (z := .matrix y.2) rfl).map fun r r' ⟨e₁, e₂⟩ => ⟨⟨congrArg (y, ·) e₁, e₂.1⟩, e₂.2⟩

end Glaze.Game.Generated.Plant.Hiding
