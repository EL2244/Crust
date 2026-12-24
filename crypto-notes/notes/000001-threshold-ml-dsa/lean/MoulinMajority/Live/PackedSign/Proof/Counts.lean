import MoulinMajority.Live.PackedSign.Proof.Link
import MoulinMajority.Live.Proof.NetworkSigns
import MoulinMajority.Live.Proof.PlainReplies
/-! # The counts of the network's moves, and the link to the middle game -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Live.PackedSign
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
open scoped ENNReal
variable {G : Setup} {g : Oracles}

theorem calls_prefix {Q α β : Type} {R : Q → Type} {o : Q → Bool} {f : α → Prog Q R β} (p : Prog Q R α) : ∀ {n}, Law.Calls o (p >>= f) n → Law.Calls o p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw p k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_like {o : Move G → Bool} (ho : ∀ z, o (.online (.ora z)) = false) {D : Driver G} {n k} (h : Law.Calls o (Live.network D n ()) k) : Law.Calls o (network D n ()) k := by
  have outs (ws : List (SessionRecord G)) : Law.Calls o (ws.mapM fun w => w.outcomes.via fun z => call (R := Move.Reply) (Move.online (G := G) (.ora z))) 0 := by
    induction ws with
    | nil => trivial
    | cons w ws ih =>
      rw [List.mapM_cons]
      exact calls_plus (n := 0) (m := 0) (calls_via_zero (R' := Move.Reply) (h := fun x => call (Move.online (G := G) (.ora x)))
        (fun z => And.intro (by show (o (.online (.ora z))).toNat ≤ 0; rw [ho]; rfl) fun _ => trivial) _) fun _ => calls_plus (n := 0) (m := 0) ih fun _ => trivial
  exact calls_plus (m := 0) (calls_prefix _ h) fun ⟨_, ws⟩ => calls_plus (n := 0) (m := 0) (outs _) fun _ => trivial
theorem few_moves (D : Driver G) (N : ℕ) : Law.Calls (fun _ => true) (network D N ()) (moves G D N) := by
  have top : Cost (Cheaters.withFirstBatches (faithful D (N + 1)).lift N ()) (D.runs * ((150 * G.n + 4150) * (1024 * (G.n + 1))) +
      N * N * (170 * G.n + 10300) * (1024 * (G.n + 1))) fun y => Tidy (N * N) y.2 := by
    refine Cost.map ?_
    change Cost (Prog.serve _ (.ask (.inr ({}, {}, none)) fun a => ((fun l => (a.key, l)) <$> firstBatches a.key
      (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) N (startFrom (G := G) a)) {}) _) _ _
    rw [Prog.serve]
    have life (a : CorruptReply G) : FewS ((fun l => (a.key, l)) <$> firstBatches a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) N (startFrom (G := G) a))
        (N * N * (170 * G.n + 10300)) fun y => Tidy (N * N) y.2.2 := FewS.map (few_life a.key _ N _)
    refine Cost.bind (P := fun y => FaithfulState.Calm y.2) ?_ fun y hy => (Cost.serve (I := FaithfulState.Calm) (b := 1024 * (G.n + 1))
      (fun x s hs => ?_) (life y.1 {}) y.2 hy).mono le_rfl fun _ h => h.1
    · dsimp only [Cheaters.lift, faithful]
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      refine Cost.map ?_
      cases ((G.members D.committee).sort (· ≤ ·)).head?
      · exact ⟨nofun, trivial, fun _ => trivial⟩
      · exact (cost_keyed D _ _ { left := N + 1 } ⟨trivial, fun _ => trivial⟩).mono le_rfl fun _ h => ⟨nofun, h⟩
    · rcases x with x | x
      · exact ⟨by omega, fun _ => hs⟩
      · dsimp only [Cheaters.lift, faithful]
        rw [if_neg fun e => hs.1 (by rcases e' : s.phase <;> simp [e'] at e ⊢)]
        exact cost_answer D hs _
  have outs (ws : List (SessionRecord G)) (h : Tidy (N * N) ws) : Cost (ws.mapM fun w => w.outcomes.via fun z =>
      call (R := Move.Reply) (Move.online (G := G) (.ora z))) (N * N * 1155) fun _ => True :=
    (Cost.mapM fun w hw => Cost.via (R' := Move.Reply) (fun z => Move.online (.ora z)) (fun _ => id) (cost_outcomes w (h.2 w hw))).le
      (Nat.mul_le_mul_right _ h.1)
  unfold network
  refine Cost.calls (P := fun _ => True) (Cost.le (Cost.bind (m := N * N * 1155 + 0) top fun y h => ?_) ?_)
  · obtain ⟨tale, ws⟩ := y
    exact Cost.bind (outs (ws.map unpack) ⟨by simpa using h.1, fun w hw => by obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw; exact h.2 w' hw'⟩) fun _ _ => trivial
  rw [Nat.add_zero]
  have a : (150 * G.n + 4150) * (1024 * (G.n + 1)) ≤ 2 ^ 24 * (G.n + 1) ^ 2 := by nlinarith
  have b : (170 * G.n + 10300) * (1024 * (G.n + 1)) + 1155 ≤ 2 ^ 24 * (G.n + 1) ^ 2 := by nlinarith
  calc _ = D.runs * ((150 * G.n + 4150) * (1024 * (G.n + 1))) + N * N * ((170 * G.n + 10300) * (1024 * (G.n + 1)) + 1155) := by ring
    _ ≤ D.runs * (2 ^ 24 * (G.n + 1) ^ 2) + N * N * (2 ^ 24 * (G.n + 1) ^ 2) := by gcongr
    _ = _ := by rw [moves]; ring
theorem avg_tail (P : Prog (Move G) Move.Reply (RunSummary G × List (SessionRecord G))) (f : List (SessionRecord G) → List (SessionRecord G))
    (F : RunSummary G → List (SessionRecord G) → St (later G g) → ℝ≥0∞) (z) :
    avg (lawWith (step Task.plan (strict G g)) (do
      let (tale, ws) ← P
      let outs ← (f ws).mapM fun w => w.outcomes.via fun z => call (Move.online (.ora z))
      pure ((tale, f ws, outs.flatten) : Output G)) z) (fun r => F r.1.1 r.1.2.1 r.2) = avg (lawWith (step Task.plan (strict G g)) P z) fun y => F y.1.1 (f y.1.2) y.2 := by
  erw [lawWith_bind]
  refine (avg_bind ..).trans (congrArg (avg _) (funext fun y => ?_))
  refine Eq.trans (le_antisymm (avg_le_avg fun r hr => ?_) (avg_le_avg fun r hr => ?_)) (Hyb.avg_const _ _)
  all_goals
    erw [lawWith_bind] at hr
    obtain ⟨y', hy', hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    rw [tail_same _ _ _ hy']
theorem reported_first (hG : G.Ok) (D : Driver G) (n : ℕ) : ∀ y ∈ (lawWith (step Task.plan (midMode g)) ((faithful D (n + 1)).lift.withFirstBatches n ())
    (World.empty, GameState.init.2, false)).support, y.2.2.2 = false → y.1.1.1.committee = D.committee → ∃ j, (j, y.1.1.1) ∈ y.2.2.1.reports := by
  intro ⟨⟨tale, ws⟩, z⟩ hy un home
  obtain ⟨u, hu⟩ := (lawWith (step Task.plan (midMode g)) (ws.mapM fun w => w.outcomes.via fun x => call (Move.online (.ora x))) z).support_nonempty
  have e := (outs_support ws u hu).1
  refine reported hG D n g ((tale, ws, u.1.flatten), z) ?_ un home
  rw [fixed_mid, Live.network, Cheaters.withRecords]
  erw [lawWith_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, hy, ?_⟩
  erw [lawWith_bind]
  exact (PMF.mem_support_bind_iff ..).2 ⟨u, hu, (PMF.mem_support_pure_iff ..).2 (by rw [e]; rfl)⟩
def Enough (ρ : ℕ) (m : Bytes) (n k : ℕ) (o : Output G) : Prop := Done ρ m (n - Hints.empties o) o ∧ Hints.empties o ≤ k
theorem linked (hG : G.Ok) (D : Driver G) (msg n k) : Link (network D n) (Enough D.committee msg n k) msg (n - k) := by
  intro g r hr o z un ⟨⟨home, many, each⟩, small⟩
  rw [fixed_mid, network] at hr
  erw [lawWith_bind] at hr
  obtain ⟨⟨⟨tale, ws⟩, z₁⟩, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨hz, m, kept⟩ := beside_kept hG _ _ _ hy
  obtain ⟨N, cn, hN⟩ := Hints.beside_dead hG _ _ _ hy
  have few := cnt_network hG D n _ _ hy
  erw [lawWith_bind] at hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e, outs⟩ := outs_support (ws.map unpack) u hu
  obtain rfl : r = ((tale, ws.map unpack, u.1.flatten), u.2) := (PMF.mem_support_pure_iff ..).1 hr
  dsimp only [o, z, Hints.empties] at *
  rw [e] at un ⊢
  have rep := reported_first hG D n _ hy un home
  rw [sids_unpack] at many
  replace each (w) (hw : w ∈ ws) : Fine tale.1 msg w := each (unpack w) (List.mem_map_of_mem hw)
  have sane := (midCore hG hz).1
  have kp (w) (hw : w ∈ ws) := kept w hw (each w hw).2.2.1 (each w hw).2.2.2.2.1
  set T := ((z₁.1.committed.map (·.1)).filter fun I => I.1 matches .batch ..).toFinset
  have dead : #T + #N ≤ _ := Hints.batches_dead hG sane hN
  have sub : (ws.map (·.batch.transcript.sid)).toFinset ⊆ T.image some := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    obtain ⟨_, _, _, I, pa, -, -, -, ⟨no, hn⟩, -⟩ := kp w hw
    refine mem_image.2 ⟨I, List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_of_getElem? hn, ?_⟩), pa.rid.symm⟩
    obtain ⟨S, K, ht⟩ := pa.task
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 pa.rid
    simp [dOn, ht]
  have card : #(T.image some) = #T := card_image_of_injective _ (Option.some_injective _)
  have eq := eq_of_subset_of_card_le sub (by omega)
  refine ⟨(((Nat.sub_le_sub_left small n).trans many).trans ((card_le_card sub).trans card.le)).trans ((List.toFinset_card_le _).trans ?_), fun w hw =>
    let ⟨l, h1, h2⟩ := outs w hw; ⟨l, h1, fun _ h => List.mem_flatten.2 ⟨l, h2, h⟩⟩, fun no I x hp hb => ?_⟩
  · rw [← List.countP_eq_length_filter, List.countP_map]; rfl
  have hn : Numbered I no z₁.1 := by rw [Numbered, List.getElem?_map, hp]; rfl
  have : some I ∈ (ws.map (·.batch.transcript.sid)).toFinset :=
    eq ▸ mem_image_of_mem _ (List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_of_getElem? hn, hb⟩))
  obtain ⟨w, hw, hI⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
  obtain ⟨e1, e2, -, -, e4, τ, t1, t2, t3⟩ := each w hw
  obtain ⟨_, -, eI⟩ := Option.map_eq_some_iff.1 hI
  exact ⟨eI ▸ e4, unpack w, List.mem_map_of_mem hw, τ, t1, e1, e2, t2, t3, stands_of hG hz un (kp w hw) e4 (e2 ▸ rep) hI hn t2⟩
end MoulinMajority.Live.PackedSign
