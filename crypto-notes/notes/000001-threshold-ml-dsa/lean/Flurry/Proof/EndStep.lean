import Flurry.Proof.EndInv
import Common.MLDSA
import Common.Basic
import Common.Prog
import Common.Oracle
import Common.Dist
import Common.Hardness
/-! # The last step: Finish and Reveal keep the invariant, and the distribution of Open -/
noncomputable section
open Common
namespace Flurry.Ending
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {σ α β : Type} {g : Fn G} {rho : Rho} {A : Mat} {n₀ : ℕ} {t : Vec 6 Fq} {make : Maker}
  {K K' : Kept G} {m : Mem G}

theorem held_finish (h : Held g rho A n₀ t m K) (hI : m.Inv) (κ sp sum) :
    Ho g (step (code A make) rho A (.finish κ sp sum)) (m, K) fun _ s => Held g rho A n₀ t s.1 s.2 := by
  refine .known rfl (.need (fun k hk => ?_) h)
  cases hd : k.done with
  | some d => exact .pure _ h
  | none =>
    obtain ⟨e, he, -, ee⟩ := (hI.keys κ k hk).2.2.2.2.2.2.1
    obtain rfl := ee hd
    refine .hook ho_pads (fun pad K1 h1 => ?_) fun _ c => h.mild c.1.mild
    refine .known (a := turnAt g k.kid k.D) (s' := (m, K1)) rfl (.hook mild_keep (fun v K2 h2 => .known rfl (.pure _ ?_))
      fun _ c => h.mild (h1.1.mild.trans c))
    have c := h1.1.mild.trans h2
    refine h.calm c.1 rfl rfl (fun i grp r ds hf => ?_) (fun _ x => x) (fun _ _ _ _ x => .inl x) (.inl c.2)
    rcases List.mem_cons.1 hf with hf | hf
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : i = k.i ∧ grp = k.grp ∧ r = k.vouch _ ∧ ds = k.ds := by simpa using hf
      refine .inr ⟨k.toOpening, pad, k.sum, he, ((hI.made κ k hk).2 ((hI.made κ k hk).1 hd)).1,
        Pads.calm (fun j hj => ?_) h2.1, rfl⟩
      obtain ⟨e1, e2⟩ := h1.2 pad rfl j hj
      refine ⟨fun hc => ?_, sp j, e2, fun _ v hv => ?_⟩
      · rw [cellAt, (h1.1.mild.1.cells ..).trans (h.bare _ _ j hc)] at e1
        obtain ⟨e3, e4⟩ := Prod.mk.inj e1
        rw [← e4, e3]
      · rw [cellAt, hv] at e1; exact congrArg Prod.snd e1
    · exact .inl hf

theorem Ho.act {p : σ → Prog _ (Plain G) (β × σ)} {f : β → Act σ (Plain G) α} {s : σ} {P : Option α → σ → Prop}
    (h : ∀ r ∈ (Common.fixed g (p s)).support, Ho g (f r.1) r.2 P) : Ho g (act p >>= f) s P := by
  refine .seq (M := fun o x => ∃ a, o = some a ∧ (a, x) ∈ (Common.fixed g (p s)).support) (fun r hr => ?_)
    (fun a x e => ?_) fun _ e => ?_
  · rw [act_act_run, fx_map] at hr
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨a.1, rfl, ha⟩
  · obtain ⟨b, e, hb⟩ := e; obtain rfl := Option.some.inj e; exact h _ hb
  · obtain ⟨_, e, -⟩ := e; nomatch e
/-- A write in the context of a nonce is calm. -/
theorem calm_token {k : Key G} {j sd v} (cells : K'.cells = update K.cells (k.token j, sd) (some v))
    (opens : K'.opens = K.opens) (plant : K'.plant = K.plant) (count : K'.count = K.count)
    (log : K'.log = (.inl (.commit (k.token j) sd), v.1) :: K.log) (fresh : K'.fresh = K.fresh) (dead : K.dead → K'.dead) :
    Calm K K' := by
  have l : ∀ e ∈ K.log, e ∈ K'.log := fun e he => log ▸ List.mem_cons_of_mem _ he
  exact ⟨fun grp i sd' => by rw [cells, update_of_ne (by simp)], opens, plant, count, l,
    good_of l (fresh ▸ .refl _) dead⟩
theorem ho_reveal {τ k a ct} : Ho g ((code A make).reveal m τ k a ct) K fun o K' => Calm K K' ∧ (K'.set = K.set ∨
    o ≠ none ∧ Final ct.S k.i (m.Bound ct) ∧ ¬ m.Bound ct k.i ∧
      ∃ w1 out, K'.set = update K.set (ct.mu ++ w1Encode w1) (some out)) := by
  have r : ∀ o : Option Seed, Calm K K ∧ (K.set = K.set ∨ o ≠ none ∧ Final ct.S k.i (m.Bound ct) ∧ ¬ m.Bound ct k.i ∧
      ∃ w1 out, K.set = update K.set (ct.mu ++ w1Encode w1) (some out)) := fun _ => ⟨.refl K, .inl rfl⟩
  refine .test (fun hb => .up fun sd _ => .still (still_spinsOf _) (fun w => ?_) (r _)) (r _)
  dsimp only
  split
  · rename_i hF
    refine .test (fun _ => .known rfl (.need (fun p _ => .still (still_padsOf _ _) (fun pads => .up fun out _ =>
      .known rfl (.up fun o _ => .act fun x hx => ?_)) (r _)) (r _))) (r _)
    simp only [solo, ownHint, fx_map, fx_sample] at hx
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    exact .known rfl (.known rfl (.known rfl (.pure _ ⟨calm_token rfl rfl rfl rfl rfl rfl fun d => .inl (.inl d),
      .inr ⟨nofun, hF, hb, _, _, rfl⟩⟩)))
  · refine .act fun x hx => ?_
    simp only [solo, putOff, fx_map, fx_sample] at hx
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    exact .known rfl (.pure _ ⟨calm_token rfl rfl rfl rfl rfl rfl fun d => .inl d, .inl rfl⟩)
theorem held_reveal (h : Held g rho A n₀ t m K) (hI : m.Inv) (κ τ salt S L sum msg) :
    Ho g (step (code A make) rho A (.reveal κ τ salt S L sum msg)) (m, K) fun _ s =>
      Held g rho A n₀ t s.1 s.2 := by
  refine .known rfl (.need (fun k hk => .need (fun d _ => .need (fun a _ => .test (fun ht => ?_) h) h) h) h)
  refine .hook ho_mu (fun mu K1 h1 => ?_) fun _ c => h.mild c.1.mild
  have c1 := h1.1.mild
  refine .hook ho_reveal (fun sd K2 h2 => .known rfl (.pure _ ?_)) fun K2 h2 => ?_
  · refine h.calm (c1.1.trans h2.1) rfl rfl (fun _ _ _ _ x => .inl x) (fun _ x => List.mem_cons_of_mem _ x)
      (fun i r msg' ct hr => ?_) ?_
    · rcases List.mem_cons.1 hr with hr | hr
      · obtain ⟨rfl, rfl, rfl, rfl⟩ : i = k.i ∧ r = k.vouch d.1 ∧ msg' = msg ∧ ct = ⟨k.kid, mu, salt, S, L, sum⟩ := by
          simpa using hr
        exact .inr ((h1.2 mu rfl).mono h2.1.log)
      · exact .inl hr
    · rcases h2.2 with x | ⟨-, hF, hb, w1, out, e⟩
      · exact .inl (x.trans c1.2)
      · refine .inr ⟨_, w1, out, c1.2 ▸ e, ⟨ht.2.1, fun i hi => ?_⟩,
          fun x => hb (x.2 _ (mem_sdiff.2 ⟨ht.2.2.2.1, (hI.keys κ k hk).2.1⟩))⟩
        by_cases ei : i = k.i
        · subst ei; exact ⟨_, _, List.mem_cons_self ..⟩
        · obtain ⟨r, msg', hb⟩ := hF i hi ei
          exact ⟨r, msg', List.mem_cons_of_mem _ hb⟩
  · refine h.calm (c1.1.trans h2.1) rfl rfl (fun _ _ _ _ x => .inl x) (fun _ x => x) (fun _ _ _ _ x => .inl x) ?_
    rcases h2.2 with x | ⟨x, -⟩
    · exact .inl (x.trans c1.2)
    · exact absurd rfl x

/-! ## The distribution of Open -/
/-- The state after the piece with the vector u and the secret s is shown. -/
def shown (K : Kept G) (o : ℕ) (k : Key G) (sp : Seed) (u : Vec 6 Fq) (s : Pair) : Kept G :=
  { K.write (.piece k.grp k.i) sp (k.ds k.i, k.body - ofPlain u) with
    pieces := update K.pieces k.kid (update (K.pieces k.kid) k.i (K.points o, s))
    opens := update K.opens k.kid (update (K.opens k.kid) k.i (k.body - ofPlain u)) }
/-- The rest of the key's vector, as the last opener reads it. -/
def restOf (g : Fn G) (K : Kept G) (k : Key G) : Vec 6 Fq :=
  plain (k.sum - rot (turnAt g k.kid k.D k.i) k.body - ∑ j ∈ k.D.erase k.i, rot (turnAt g k.kid k.D j)
    (if j ∈ k.D ∩ G.C then padAt g (.piece k.grp j) (k.ds j) else K.opens k.kid j))
def planted (g : Fn G) (K : Kept G) (o : ℕ) (k : Key G) (sp : Seed) (s : Pair) (u : Vec 6 Fq) : Kept G :=
  { shown { K with secret := update K.secret K.count s } o k sp (rot (-turnAt g k.kid k.D k.i) u) 0 with
    plant := update K.plant k.kid (K.count, u), count := K.count + 1 }
def openLaw (g : Fn G) (A : Mat) (make : Maker) (m : Mem G) (o : ℕ) (k : Key G) (K : Kept G) (sp : Seed) : PMF (Kept G) :=
  (gauss₂ G.π1 G.π2).bind fun s => if Final k.D k.i (m.Opened k.kid) then
    (make K.count (restOf g K k) s).map (planted g K o k sp s) else .pure (shown K o k sp (image A s) s)
theorem fx_open (o k) : Common.fixed g (((sim A (solo make)).open m o k).run K) =
    (unif Seed).bind fun sp => (openLaw g A make m o k K sp).map (some sp, ·) := by
  have e := each_known (g := g) (s := K) (n := G.N)
    (f := fun j => if j ∈ k.D ∩ G.C then up (own (.pad (.piece k.grp j) (k.ds j))) else pure (K.opens k.kid j))
    (v := fun j => if j ∈ k.D ∩ G.C then padAt g (.piece k.grp j) (k.ds j) else K.opens k.kid j) fun j => by split <;> rfl
  simp only [sim, openLaw]
  rw [act_run_bind, fx_bind, up_run, fx_map, fx_sample, PMF.bind_map]
  refine congrArg _ (funext fun sp => ?_)
  dsimp only [Function.comp]
  split
  · rw [act_run_bind, fx_bind, fx_turnsOf, PMF.pure_bind]
    dsimp only
    rw [act_run_bind, fx_bind, get_run, fx_pure, PMF.pure_bind]
    dsimp only
    rw [act_run_bind, fx_bind, e, PMF.pure_bind]
    simp only [act_run_bind, fx_bind, act_act_run, fx_map, solo, ownKey, fx_sample, fx_pure, PMF.map_bind, PMF.bind_bind,
      PMF.pure_map, PMF.pure_bind, modify_run, act_run_pure, PMF.map_comp]
    rfl
  · simp only [act_run_bind, fx_bind, up_run, fx_map, fx_sample, PMF.bind_map, PMF.map_bind, PMF.pure_map, modify_run,
      act_run_pure]
    rfl
end Flurry.Ending
