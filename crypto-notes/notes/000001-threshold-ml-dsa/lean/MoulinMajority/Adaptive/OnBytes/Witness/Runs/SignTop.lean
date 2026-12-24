import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignEnds
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignPlan
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignSpec
import MoulinMajority.Adaptive.OnBytes.Witness.Run.Top
/-! # The signing session, carried to the wire with falls -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Adaptive.Witness (three)
open MoulinMajority.ByteMove.Run (Tri Sit)
open MoulinMajority.ByteMove.Run.Sign.Falls (Rigged)
open MoulinMajority.Adaptive.OnBytes.Witness.Run (kit kit_ok path_snoc WS ws_bind ws_get ws_failure ws_need ws_down ws_hash ws_set ws_put still_answer walk_of)

theorem still_wave {G : Setup} (k : Kit G) (c d) (s : Wires G) : MoulinMajority.ByteMove.Run.OnBytes.Still (s.answer k (.sign c d)) := by
  refine (?_ : WS (act k (.sign c d))) s
  refine ws_bind ws_get fun s => ?_
  rcases s.links[c]? with _ | l
  · exact ws_failure
  dsimp only
  split
  swap; · exact ws_failure
  refine ws_bind (ws_need _) fun _ => ws_bind (ws_down _) fun _ => ws_bind (ws_down _) fun y => ?_
  cases y <;> try exact ws_failure
  exact ws_bind (ws_hash _ _) fun _ => ws_bind (ws_set _) fun _ => ws_put _ _ _
/-- The game with falls reaches a state beside the static wire w and the static steps z. -/
def There (g : MoulinMajority.Oracles) (w : MoulinMajority.Wires Tri) (z : MoulinMajority.GameState Tri) : Prop := ∃ (tab : Tab kit) (pk : _) (s : St kit),
  Fair kit tab ∧ oraTab kit tab = g ∧ Reached kit tab pk s ∧ Rel (G := three) (fun _ _ _ _ _ => True) w s.wire ∧ Beside z s.steps
theorem rigged (W : WiresTied) (M : Machine) : Rigged There := fun g T₁ T₂ rid₁ rid₂ wd h p₁ p₂ hw ne => by
  obtain ⟨σ, tab, L, act, mover, low, M⟩ := M g T₁ T₂ rid₁ rid₂ wd h p₁ p₂ hw ne
  obtain ⟨pk, m₀, f, ky, c, rm⟩ := M.first
  let Got (z : MoulinMajority.Wires Tri × σ) : Prop := ∃ w', Rel (G := three) (fun _ _ _ _ _ => True) z.1 w' ∧ Reached kit tab pk ((w', (low z.2).1), (low z.2).2)
  have step {x y x' y' z z'} (r : MoveRel (G := three) (fun _ _ _ _ _ => True) (fun _ => True) z.1 x y x' y') (p : ∀ s : Wires three, MoulinMajority.ByteMove.Run.OnBytes.Still (s.answer kit x'))
      (a : Got z) (t : L.Makes x z y z') : Got z' := by
    obtain ⟨w', rel, s₀, l, b, e⟩ := a
    obtain ⟨w₁', t', rel', -⟩ := W three σ L.act act mover _ _ M.tied _ 768 univ 128 _ x y x' y' z.1 z.2 z'.1 z'.2 w' r rel t
    exact ⟨w₁', rel', s₀, _, b, path_snoc e (answers_of_walk kit tab ((w', (low z.2).1), (low z.2).2) x' y' w₁' (low z'.2) (walk_of low M.sound (p w') t'))⟩
  refine ⟨σ, Got, L, ⟨⟨fun d y z z' => step (.committee 0 d y) (still_answer kit _ trivial),
    fun j d y z z' u => step (x' := .start j d) (y' := some y)
      (MoveRel.start (G := three) j d y fun parts e => ⟨u parts e, fun _ _ _ _ _ => trivial⟩) (still_answer kit _ trivial),
    fun c a b y z z' u => step (.reply c a b y fun l x e _ n => (n (u l e)).elim) (still_answer kit _ trivial),
    fun c d y z z' => step (.sign c d y) (still_wave kit c d)⟩,
    ⟨pk, m₀, ⟨{ pk := pk }, ⟨rfl, .nil, rfl, rfl, rfl, rfl⟩, _, [], f, .nil _⟩, ky, c, rm⟩, M.make, M.batch, M.next⟩, fun w m ⟨w', r, a⟩ => ?_⟩
  exact ⟨tab, pk, _, M.fair, M.ora, a, r, M.core m⟩
theorem forall₂_mem {A B : Type} {R : A → B → Prop} {l l'} (h : List.Forall₂ R l l') : ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => nofun
  | cons x _ ih => exact List.forall_mem_cons.2 ⟨⟨_, List.mem_cons_self, x⟩, fun a m => let ⟨b, n, r⟩ := ih a m; ⟨b, List.mem_cons_of_mem _ n, r⟩⟩
theorem signs_of (W : WiresTied) (M : Machine) : Signs := by
  obtain ⟨g, w, z, v, ⟨tab, pk, s, fair, ora, got, rel, b₁, b₂, b₃⟩, all, -, ⟨d, sg⟩, ⟨σ, acc⟩, each, fin⟩ := MoulinMajority.ByteMove.Run.Sign.Falls.ends (rigged W M)
  refine ⟨three, kit, tab, pk, s, z, v, kit_ok, MoulinMajority.Adaptive.OnBytes.Witness.Run.sized, fair, got, rel.fallen, b₁, b₂, b₃, ⟨⟨0, by decide⟩, (all.symm ▸ mem_univ _ : _ ∈ v.d.task.parties)⟩,
    fun j _ => ?_, ora ▸ fin, ?_⟩
  swap
  · obtain ⟨x, mx⟩ := (each ⟨0, by decide⟩).1
    have m' : ((⟨0, by decide⟩ : Party three), v.key.up, x) ∈ s.steps.s.stored := by rw [b₃]; exact List.mem_map.2 ⟨_, mx, rfl⟩
    obtain ⟨no, hno⟩ := List.mem_iff_getElem?.1 m'
    have e : PMF.pure (MoulinMajority.Approvals.Verifies g (v.key.pk (g (.a v.key.rho))) v.msg σ ∧ KeyOnly.weight σ.h ≤ 55) = PMF.pure True := acc
    have ok := (PMF.mem_support_pure_iff (α := Prop) _ _).2 (rfl (a := MoulinMajority.Approvals.Verifies g (v.key.pk (g (.a v.key.rho))) v.msg σ ∧ KeyOnly.weight σ.h ≤ 55))
    rw [e] at ok
    replace ok := of_eq_true ((PMF.mem_support_pure_iff _ _).1 ok)
    have wins [Bad] (y : State three) (hy : y.stored = s.steps.s.stored) : fixed g (adversaryWins false (.forged no v.msg σ) y) = PMF.pure (decide
        (MoulinMajority.Approvals.Verifies g (v.key.pk (g (.a v.key.rho))) v.msg σ ∧ ∀ u ∈ y.sessions, u.1 = v.key.keyNo → y.Signed u.2.1 → u.2.2.1 ≠ v.msg)) := by
      simp only [adversaryWins, hy, hno, Option.elim_some]
      rfl
    rw [ora]
    refine ⟨no, σ, ok.2, ⟨_, _, hno⟩, ?_, ?_⟩
    · let _ := Bad.of s.steps.fallen
      have u := wins s.steps.s rfl
      obtain ⟨mu, hm⟩ := (sg ⟨0, by decide⟩).1
      have no' : ¬ ∀ u ∈ s.steps.s.sessions, u.1 = v.key.keyNo → s.steps.s.Signed u.2.1 → u.2.2.1 ≠ v.msg := fun c =>
        c (v.key.keyNo, MoulinMajority.Transcript.up (G := three) (C := ∅) d, v.msg, mu) (by rw [b₃]; exact List.mem_map.2 ⟨_, hm, rfl⟩) rfl (fun j _ => by
          obtain ⟨τ, mτ, t1, t2⟩ := (sg j).2
          exact ⟨upTag τ, by rw [b₃]; exact List.mem_map.2 ⟨_, mτ, rfl⟩, t1,
            congrArg (MoulinMajority.Transcript.up (G := three) (C := ∅)) t2⟩) rfl
      rw [decide_eq_false fun c => no' c.2] at u
      exact u
    · let _ := Bad.of s.steps.fallen
      have u := wins { s.steps.s with sessions := [] } rfl
      rw [decide_eq_true ⟨ok.1, nofun⟩] at u
      exact u
  obtain ⟨⟨x, mx⟩, l, ml, u⟩ := each j
  obtain ⟨l', ml', e, -⟩ := forall₂_mem rel.links l ml
  refine ⟨⟨x, ?_⟩, l', ml', by rw [e]; exact u⟩
  rw [b₃]
  exact List.mem_map.2 ⟨_, mx, rfl⟩
end MoulinMajority.Adaptive.OnBytes.Witness.Runs.Sign
