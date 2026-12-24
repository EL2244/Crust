import Glaze.Finer.Game.Proof.Generated.RunsFirst
import Glaze.Finer.Game.Proof.Generated.RunsDeal
import Glaze.Finer.Game.Proof.Honest.Shares
-- A copy of `Glaze.Game.Proof.Generated.RunsLate` for cells of 11 bits and more signers.
/-! # Honest key generation: steps 5 to 7 -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {test : Pair → Prop} {binds : Prop} {u α : Type} {i : Party Γ.ρ} {H : (x : Below Γ) → u → PMF (Hashes₃ Γ x × u)}
  {bad : Party Γ.ρ → Prop} {w : Around Γ u} {R₀ Qa Qs Qr : ℕ} {z : Outer Γ test binds u} {r : Turn Γ test binds}
  {e₁ e₂ e₃ e₄ : Entries Γ.ρ} {sec : Party Γ.ρ → Secrets Γ.ρ} {x : PieceSet Γ.ρ → B32}
variable {e₅ e₆ e₇ : Entries Γ.ρ} {m : Made Γ.ρ} {s : Secrets Γ.ρ × Loaded Γ}

/-- What party `i` reads from its seeds. -/
def own (d : Deal Γ.ρ) (i : Party Γ.ρ) : Deal Γ.ρ := ⟨(d.heldBy i).piece, fun G => if i ∈ G then d.estimate G else 0⟩
theorem among_held {G : Finset (Party Γ.ρ)} (h : i ∈ G) : among (held x i) G = common x G := funext fun U => by
  unfold among common held; split
  exacts [if_neg fun c => disjoint_left.1 ‹_› c h, rfl]
theorem does_expand {t : Trail Γ.ρ} {P salt} {a : Rho × Mat} (h : w.2.2 (.salt (t.step 1) fun l => (t.step 4 l).bytes) = some (salt, a.1))
    (h' : w.2.2 (.matrix a.1) = some a.2) (b : P ((salt, a), s) w) : Does H test bad i (expand t) s w P :=
  does_bind (does_op (sat_map.2 ((gives_ora h).sat (does_bind (does_op (sat_map.2 ((gives_ora h').sat (sat_pure.2 b))))))))
theorem gives_group {v c} (h : Holds v c x m w.2.2) (G : Finset (Party Γ.ρ)) :
    Gives (lo H bad i) (if i ∉ G ∨ Γ.ρ.noise G = none then pure 0 else do
      (∑ U with Disjoint U.1 G, (m.d.heldBy i).piece U + ·) <$> ora₅ (.noise (← ora₅ (.noiseKey G (among (held x i) G))) m.salt G)) w ((own m.d i).estimate G) := by
  have g := h.group G
  unfold Group at g
  by_cases a : i ∈ G
  · by_cases b : Γ.ρ.noise G = none
    · rw [if_pos b] at g
      rw [if_pos (.inr b)]; exact sat_pure.2 ⟨by simp [own, g], rfl⟩
    rw [if_neg b] at g
    obtain ⟨key, ζ, g₁, g₂, g₃⟩ := g
    rw [if_neg (by simp [a, b]), among_held a]
    refine sat_bind.2 ((gives_ora g₁).sat (sat_map.2 ((gives_ora g₂).sat ⟨?_, rfl⟩)))
    simp only [own, if_pos a, g₃, Deal.heldBy]
    rw [sum_congr rfl fun U o => if_neg fun c => disjoint_left.1 (mem_filter.1 o).2 c a]
  · rw [if_pos (.inl a)]; exact sat_pure.2 ⟨by simp [own, a], rfl⟩
/-- The secrets after step 5, for the view `t`, the noise `ψ` and the commitment `c`. -/
def Committed (m : Made Γ.ρ) (i : Party Γ.ρ) (t : Trail Γ.ρ) (ψ : Pair) (c : Dig) (s : Secrets Γ.ρ) (w : Around Γ u) : Prop :=
  s.key = own m.d i ∧ (s.pair = fun l => m.K (min i l) (max i l)) ∧ w.2.2 (.commit i t s.part s.fresh) = some c ∧
  ∃ r : Party Γ.ρ → Part, (∀ l ≠ i, w.1.masks (t.step 1, min i l, max i l) = some (r l)) ∧ s.part = trim Γ.ρ
    ((modPair (∑ U with Deals i U, m.d.piece U + ψ), image m.a.2 (∑ U with Deals i U, m.d.piece U)) + signed univ i r)
theorem Committed.mono {t ψ c s} {w' : Around Γ u} (h : Committed m i t ψ c s w) (e : Ext w w') : Committed m i t ψ c s w' :=
  let ⟨a, b, c, r, d, f⟩ := h; ⟨a, b, e.table _ _ c, r, fun l n => e.masks _ _ (d l n), f⟩
theorem Gives.via {Q β γ σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {f : α → Prog Q R β} {s a} {L : PMF γ} {P}
    (g : Gives h p s a) (b : Via h (f a) s L P) : Via h (p >>= f) s L P := g.bind_via fun _ _ e => e.1 ▸ e.2 ▸ b
theorem via_commit {t v c} (h : Holds v c x m w.2.2) (seeds : s.1.seeds = held x i) :
    Via (lo H bad i) (operate₅ test i 0 (.commit t m.salt m.a.2) s) w (ownNoise Γ.ρ) fun ψ r w' => Committed m i t ψ r.1 r.2.1 w' := by
  rw [operate₅, seeds]
  refine (gives_across (v := (m.d.heldBy i).piece) fun U => ?_).via ?_
  · unfold held Deal.heldBy; dsimp only; split
    exacts [sat_pure.2 ⟨rfl, rfl⟩, gives_ora (h.piece U)]
  have groups := gives_across (gives_group (H := H) (bad := bad) (i := i) h)
  refine groups.via ((gives_each (v := fun l => m.K (min i l) (max i l)) fun l => gives_ora ?_).via ?_)
  · rw [among_held (mem_insert_self ..), show ({i, l} : Finset _) = {min i l, max i l} by rcases le_total i l with c | c <;> simp [c, pair_comm]]
    exact h.pair ..
  refine via_draw fun ψ => sat_bind.2 ((sat_each (fun _ => True)
    (fun l y w => l ≠ i → w.1.masks (t.step 1, min i l, max i l) = some y) (fun l w _ => ?_) trivial).mono fun r w' c =>
      sat_bind.2 (sat_sample fun fresh => sat_map.2 ((sat_holds.and (sat_ext _)).mono fun d w'' e =>
        ⟨rfl, rfl, e.1, r, fun l n => e.2.masks _ _ (c.2 l n), ?_⟩)))
  · split
    · exact sat_mask fun y _ a b => ⟨trivial, fun _ => a, fun _ _ _ c n => b _ _ (c n)⟩
    · next n => exact sat_pure.2 ⟨trivial, fun c => (n (by simp [c])).elim, fun _ _ _ => id⟩
  · simp only [Deal.heldBy]
    rw [sum_congr rfl fun U o => if_neg (deals_not_mem (mem_filter.1 o).2)]

/-- The draws with the noises `ψ` of all parties in `u₀`. -/
def widen (y : Drawn Γ.ρ) (ψ : Party Γ.ρ → Pair) : Drawn Γ.ρ :=
  (y.1, ⟨y.2.1.piece, update y.2.1.estimate ∅ (if Γ.ρ.α₀ = none then 0 else ∑ U, y.2.1.piece U + ∑ l, ψ l)⟩, y.2.2)
/-- What holds from step 5 on. -/
structure Bound (e₁ e₂ e₃ e₄ e₅ : Entries Γ.ρ) (sec : Party Γ.ρ → Secrets Γ.ρ) (salt : Dig) (y : Drawn Γ.ρ) (T : Table Γ) : Prop where
  salt : T (.salt e₁ fun l => (e₄ l).bytes) = some (salt, y.1.1)
  matrix : T (.matrix y.1.1) = some y.1.2
  key : ∀ i, (sec i).key = own y.2.1 i
  pair : ∀ i, (sec i).pair = fun l => y.2.2 (min i l) (max i l)
  commit : ∀ i, T (.commit i [e₁, e₂, e₃, e₄] (sec i).part (sec i).fresh) = some (e₅ i).digest
  sum : ∑ l, trim Γ.ρ (sec l).part = (modPair (y.2.1.estimate ∅), image y.1.2 (∑ U, y.2.1.piece U))
theorem Bound.mono {T T' : Table Γ} {salt y} (h : Bound e₁ e₂ e₃ e₄ e₅ sec salt y T) (k : Keeps T T') : Bound e₁ e₂ e₃ e₄ e₅ sec salt y T' :=
  ⟨k _ _ h.salt, k _ _ h.matrix, h.key, h.pair, fun i => k _ _ (h.commit i), h.sum⟩
theorem sum_dealt (lt : Γ.ρ.T < Γ.ρ.N) (p : PieceSet Γ.ρ → Pair) : ∑ i, ∑ U with Deals i U, p U = ∑ U, p U := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  obtain ⟨j, hj⟩ := exists_deals lt U
  rw [sum_eq_single j (fun i _ n => if_neg fun c => n (deals_unique c hj)) (by simp), if_pos hj]
theorem sum_trim (f : Party Γ.ρ → Part) : ∑ l, trim Γ.ρ (trim Γ.ρ (f l)) = trim Γ.ρ (∑ l, f l) := by
  unfold trim; split
  · exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  · rfl
theorem modPair_sum (f : Party Γ.ρ → Pair) : ∑ l, modPair (f l) = modPair (∑ l, f l) :=
  Prod.ext (by simp [modPair, Prod.fst_sum, modq_sum]) (by simp [modPair, Prod.snd_sum, modq_sum])
theorem fifth_step (lt : Γ.ρ.T < Γ.ρ.N) (h : Opened bad e₁ e₂ e₃ e₄ sec x r z) (holds : Holds e₁ (fun l => (e₄ l).bytes) x m z.2.2) :
    Via (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (everyone (.inr (.next (bodies r.1))) r.2) z (each Γ.ρ.N fun _ => ownNoise Γ.ρ)
      fun ψ r y => ∃ e₅ sec, At bad [e₁, e₂, e₃, e₄] e₅ sec r y ∧ Bound e₁ e₂ e₃ e₄ e₅ sec m.salt (widen m.drawn ψ) y.2.2 := by
  rw [h.stage.bodies]
  refine (h.stage.round e₄ (fun i ψ => Posted i [e₁, e₂, e₃, e₄] fun b s w => Committed m i [e₁, e₂, e₃, e₄] ψ b.digest s w)
    (fun _ _ _ _ _ _ _ _ b p => p.keep b.toExt fun _ _ c => c.mono b.toExt) fun i bad ld w g _ => ?_).mono fun ψ r y c => ?_
  · rw [advance_eq, serve_seq]
    refine Sat.bind_via (does_checks (P := fun a w' => a = (fun l => .inl ([e₁, e₂, e₃], e₄ l) ∈ w.1.signed l, sec i, ld) ∧ w = w') ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    dsimp only
    rw [if_neg (not_not.2 ⟨fun l => g.signed l (h.stage.signed l), rfl, nofun⟩)]
    change Via _ (Prog.serve _ (each _ _ >>= _) _) _ _ _
    rw [serve_seq]
    refine Sat.bind_via (does_oras (P := fun a w' => a = (fun l => (e₁ l).digest, sec i, ld) ∧ Keeps w.2.2 w'.2.2) (z := fun l => .coin l (e₄ l).bytes)
      (fun _ => rfl) (fun d T k c => ⟨?_, k⟩) fun _ => HEq.rfl) ?_
    · exact congrArg (·, sec i, ld) (funext fun l => Option.some.inj ((c l).symm.trans (k _ _ (g.table _ _ (h.coins l)))))
    rintro _ w' ⟨rfl, k⟩
    have hold := holds.mono fun _ _ e => k _ _ (g.table _ _ e)
    dsimp only
    rw [if_pos (by exact fun l => rfl), serve_seq]
    refine Sat.bind_via (does_expand (P := fun a w'' => a = ((m.salt, m.a), sec i, ld) ∧ w' = w'') hold.salt hold.matrix ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    dsimp only
    rw [serve_seq, op₅, serve_call]
    exact (via_commit hold (h.seeds i)).bind fun _ _ _ c => does_post fun _ e _ => c.mono e
  obtain ⟨es, sec', a, g, p⟩ := c.1.at (F := fun i b s w => Committed m i [e₁, e₂, e₃, e₄] (ψ i) b.digest s w) (by simp) h.stage.unsigned
    h.stage.logs nofun c.2
  choose key pair commit ρ mask part using p
  refine ⟨es, sec', h.stage.corrupt ▸ a, g.table _ _ holds.salt, g.table _ _ holds.matrix, fun i => (key i).trans ?_, pair, commit, ?_⟩
  · refine congrArg (Deal.mk _) (funext fun G => ?_)
    split
    exacts [(update_of_ne (ne_empty_of_mem ‹_›) ..).symm, rfl]
  have zero : ∑ i, signed univ i (ρ i) = 0 := by
    rw [← sum_signed univ (fun i l => (y.1.shared.masks (e₁, min i l, max i l)).getD 0) fun i l => by rw [min_comm, max_comm]]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l o => ?_
    rw [show y.1.shared.masks (e₁, min i l, max i l) = _ from mask i l (ne_of_mem_erase o), Option.getD_some]
  simp only [part, sum_trim]
  rw [sum_add_distrib, zero, add_zero, ← prod_mk_sum, modPair_sum, ← image_sum, sum_add_distrib, sum_dealt lt]
  simp only [widen, update_self, trim]
  split
  · simp [modPair, modq_zero, Prod.ext_iff]
  · rfl
theorem sixth_step (h : At bad [e₁, e₂, e₃, e₄] e₅ sec r z) :
    Sat (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (everyone (.inr (.next (bodies r.1))) r.2) z fun r y => ∃ e₆,
      At bad [e₁, e₂, e₃, e₄, e₅] e₆ sec r y ∧ Keeps z.2.2 y.2.2 := by
  refine (h.next (by simp) (fun i _ s _ => s = sec i) (fun _ _ _ _ _ _ _ _ => id) fun i bad ld w g =>
    does_post fun _ _ _ => rfl).mono fun r y ⟨es, sec', a, g, p⟩ => ?_
  obtain rfl : sec' = _ := funext p
  exact ⟨es, a, g.table⟩
theorem seventh_step (h : At bad [e₁, e₂, e₃, e₄, e₅] e₆ sec r z) :
    Sat (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (everyone (.inr (.next (bodies r.1))) r.2) z fun r y => ∃ e₇,
      At bad [e₁, e₂, e₃, e₄, e₅, e₆] e₇ sec r y ∧ Keeps z.2.2 y.2.2 ∧ ∀ i, (e₇ i).part = (sec i).part ∧ (e₇ i).bytes = (sec i).fresh := by
  refine (h.next (by simp) (fun i b s _ => s = sec i ∧ b.part = s.part ∧ b.bytes = s.fresh) (fun _ _ _ _ _ _ _ _ => id) fun i bad ld w g =>
    does_bind (does_op (sat_pure.2 (does_post fun _ _ _ => ⟨rfl, rfl, rfl⟩)))).mono fun r y ⟨es, sec', a, g, p⟩ => ?_
  obtain rfl : sec' = _ := funext fun i => (p i).1
  exact ⟨es, a, g.table, fun i => (p i).2⟩
/-- All openings are out. -/
def Shown (bad : Party Γ.ρ → Prop) (y : Drawn Γ.ρ) (r : Turn Γ test binds) (z : Outer Γ test binds u) : Prop :=
  ∃ e₁ e₂ e₃ e₄ e₅ e₆ e₇ sec salt, At bad [e₁, e₂, e₃, e₄, e₅, e₆] e₇ sec r z ∧ Bound e₁ e₂ e₃ e₄ e₅ sec salt y z.2.2 ∧
    ∀ i, (e₇ i).part = (sec i).part ∧ (e₇ i).bytes = (sec i).fresh
/-- Steps 5 to 7. -/
def later (r : Turn Γ test binds) : Net Γ test binds (Turn Γ test binds) := do
  let r ← everyone (.inr (.next (bodies r.1))) r.2; let r ← everyone (.inr (.next (bodies r.1))) r.2; everyone (.inr (.next (bodies r.1))) r.2
theorem relayed_six (st : Held₅ Γ test binds) : relayed st 6 = relayed st 3 >>= later := by
  simp only [relayed, if_true, Nat.succ_ne_zero, if_false, bind_pure, bind_assoc]; rfl
theorem three_steps (lt : Γ.ρ.T < Γ.ρ.N) (h : Opened bad e₁ e₂ e₃ e₄ sec x r z) (holds : Holds e₁ (fun l => (e₄ l).bytes) x m z.2.2) :
    Via (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (later r) z (each Γ.ρ.N fun _ => ownNoise Γ.ρ) fun ψ => Shown bad (widen m.drawn ψ) :=
  (fifth_step lt h holds).bind fun _ _ _ ⟨e₅, sec, a, b⟩ => (sixth_step a).bind fun _ _ ⟨e₆, a, k⟩ => (seventh_step a).mono
    fun _ _ ⟨e₇, a, k', c⟩ => ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, sec, _, a, (b.mono k).mono k', c⟩

end Glaze.Game.Generated.Runs
