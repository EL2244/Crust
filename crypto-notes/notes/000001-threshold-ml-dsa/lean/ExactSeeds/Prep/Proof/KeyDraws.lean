import ExactSeeds.Prep.Proof.KeyDrawsCalls
import ExactSeeds.Prep.Proof.KeyDrawsPassed
import ExactSeeds.Prep.Proof.KeyTop
/-! # Draws of keys over a whole run -/
noncomputable section
namespace ExactSeeds.Prep
namespace Key.Draws
open Classical Finset Function Common KeyBatch
open SeedEngine (Setting)
open SeedEngine.Setting (Both Call Few frontBy)

variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {L : Reading G} {A : Rho → Mat} {c g : ℕ}
  {K : Link G c g} {when : G.Place → ℕ} {seed : ℕ} {D : G.Draw}
variable (X M L A K D) in
/-- The host of the world with both notes. -/
def top : (x : G.Call) → Seen G × G.Sim × Book G c g × Low G → PMF (Call.Ans G x × Seen G × G.Sim × Book G c g × Low G) :=
  under (under (mid X M L A K) (frontBy X M D)) (noting Seen.next)
variable (G c g) in
/-- Its first state. -/
def first : Seen G × G.Sim × Book G c g × Low G := (⟨0, fun _ _ => none, 0⟩,
  ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩, fun _ => none, [],
  (⟨fun _ => Classical.arbitrary _, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
    fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩, fun _ => none), fun _ => none)
theorem inv_first {Good Side} (h : Side (first G c g).2.2.2.2.1.1 (first G c g).2.2.2.2.2) :
    Inv when Good Side (first G c g).2.2.1 (first G c g).2.2.2 :=
  ⟨List.nodup_nil, nofun, nofun, fun _ e => (e rfl).elim, nofun, nofun, h⟩
theorem top_mem (hK : ∀ P, K.seed P = seed) (hX : ∀ x y, X.parse x = some y → y.prog.round = when ∧ seed ≤ y.prog.last + 1)
    {α : Type} (E : Prog G.Call (Call.Ans G) α) : ∀ r ∈ (lawWith (top X M L A K D) E (first G c g)).support,
      ∃ S, Fit when seed r.2.1 S r.2.2.2 ∧ ∀ m, Few Call.taken m E ∅ → #S ≤ m := fun r m => by
  obtain ⟨S, a, b⟩ := few_run (h := top X M L A K D) (f := Call.taken)
    (J := fun S u => Mirrors when seed u.1 u.2.1.runs ∧ Fit when seed u.1 S u.2.2) (fun x ⟨w, s, u⟩ S i r m => by
      rw [top, under_noting, PMF.mem_support_map_iff] at m
      obtain ⟨a, m, rfl⟩ := m
      exact front_mem hK hX i.1 i.2 x (mem_under m)) E (S := ∅) ⟨(by rintro _ _ _ (e | e) <;> cases e),
        inv_first ⟨rfl, fun _ e => (e rfl).elim, fun _ _ e => (e rfl).elim, (by rintro _ _ _ (e | ⟨_, e⟩) <;> cases e), nofun⟩⟩ r m
  exact ⟨S, a.2, b⟩
theorem top_sound {α : Type} (E : Prog G.Call (Call.Ans G) α) : ∀ r ∈ (lawWith (top X M L A K D) E (first G c g)).support,
    Sound r.2.2.2.2.2.1.1.records r.2.2.2.2.2.1.2 :=
  lawWith_inv (h := top X M L A K D) (Inv := fun u => Sound u.2.2.2.2.1.1.records u.2.2.2.2.1.2)
    (under_keeps (I := fun u : G.Sim × Book G c g × Low G => Sound u.2.2.2.1.1.records u.2.2.2.1.2)
      (under_keeps (I := fun u : Book G c g × Low G => Sound u.2.2.1.1.records u.2.2.1.2) (under_keeps low_sound _) _) _) E
    fun _ _ e => by cases e
theorem Fit.keys {w S} {u : Book G c g × Low G} (h : Fit when seed w S u) : #{rid | u.2.2.1.2 rid ≠ none} ≤ #S := by
  refine card_le_card_of_surjOn (fun x => (u.2.2.2 (.name x)).getD (Classical.arbitrary G.Dg)) fun rid m => ?_
  obtain ⟨R, e, -⟩ := h.keyed rid (mem_filter.1 m).2
  exact ⟨R.x, (h.side.record rid R e).1, congrArg (Option.getD · (Classical.arbitrary G.Dg)) (h.side.record rid R e).2⟩
theorem top_weight (hK : ∀ P, K.seed P = seed) (hX : ∀ x y, X.parse x = some y → y.prog.round = when) {α : Type}
    (E : Prog G.Call (Call.Ans G) α) (S n) : mean (lawWith (top X M L A K D) E (first G c g)) (fun r => weight S n r.2.2.2.2) ≤
      n * mean one fun k => ind (S k) := by
  have a := mean_lawWith_serve (under (mid X M L A K) (frontBy X M D)) (noting Seen.next) E (first G c g).1 (first G c g).2
    fun r => weight S n r.2.2.2
  have b := mean_lawWith_serve (mid X M L A K) (frontBy X M D) (E.serve (noting Seen.next) (first G c g).1) (first G c g).2.1
    (first G c g).2.2 fun r => weight S n r.2.2
  refine (a.symm.trans b.symm).trans_le ((weight_mid hK hX _ (inv_first trivial)).trans ?_)
  simp [weight, first, ind]

theorem simulated_eq : simulated K L A M X = (step X M L A).served (layer K M) fun _ => none :=
  congrArg (Env.served _ · _) (funext₂ fun x _ => by cases x <;> rfl)

variable {D : Design} {π : D.Picker} {X : D.setting.Profile}
theorem ends_eq {α : Type} (E : Prog D.setting.Call (Call.Ans _) α) : π.ends X E =
    (lawWith (top X π.matching D.reading D.expandA π.link (Setting.sampler D.tools)) E (first D.setting D.c D.g)).map
      fun r => (r.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1) := by
  have a : (π.watched X).start = .pure (first D.setting D.c D.g) := by
    simp only [Design.Picker.watched, Env.served, step, Setting.oracle, Env.random, PMF.pure_map]
    rfl
  rw [Design.Picker.ends, a]
  exact PMF.pure_bind ..
theorem rounds (hD : D.Ok) (h : π.Serves X) (x y) (e : X.parse x = some y) :
    y.prog.round = D.when ∧ D.times.seed ≤ y.prog.last + 1 := by
  obtain ⟨o, -, p⟩ := Top.order h e
  rw [← p]
  exact ⟨rfl, hD.times.2.2.2.2.1.le.trans (((Setting.Program.depth_le_span (Design.program o)).trans (le_max_right ..)).trans
    (Nat.le_succ _))⟩
end Key.Draws

open Common Key Key.Draws
theorem Proof.keyDrawn : Key.Design.Drawn := fun D π X hD h α E => by
  refine ⟨?_, fun w l s v m => ?_⟩
  · rw [Design.Picker.world, simulated_eq]
    exact (law_noting ..).trans ((Env.law_serve ..).symm.trans ((Env.law_serve ..).symm.trans ((law_noting ..).trans
      ((Env.law_serve ..).trans (Env.law_serve ..)))))
  rw [ends_eq, PMF.mem_support_map_iff] at m
  obtain ⟨r, m, e⟩ := m
  obtain ⟨S, a, b⟩ := top_mem (fun _ => rfl) (rounds hD h) E r m
  have sound := top_sound E r m
  obtain ⟨_, _, _, _, _, ⟨_, _⟩, _⟩ := r
  cases e
  refine ⟨a.nodup, fun rid m => ⟨(a.seen rid m).1, a.good rid m⟩, fun rid e => ?_, fun rid R e f => ?_,
    fun c hc => a.keys.trans (b _ hc.2.2.2.2)⟩
  · obtain ⟨R, e, o⟩ := a.keyed rid e
    exact o.imp_right fun o => ⟨R, e, o.1⟩
  · obtain ⟨R', e', o⟩ := a.keyed rid (sound rid R e f).2
    cases e'.symm.trans e
    exact o.resolve_right fun o => (sound rid R e f).1 o.1
theorem Proof.keyChoice : Key.Design.Choice := fun D π X hD h α E S n => by
  rw [ends_eq, mean_map]
  refine le_trans (mean_mono _ fun r _ => ?_) (top_weight (fun _ => rfl) (fun x y e => (rounds hD h x y e).1) E S n)
  unfold Draws.weight
  split_ifs with len
  · exact (ind_mono And.right).trans le_self_add
  · exact (ind_mono fun a => (len a.1).elim).trans_eq ind_false
end ExactSeeds.Prep
