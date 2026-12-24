import Refine.MoulinMajorityFull.Solvers.Statement
import Refine.MoulinMajorityFull.Proof.ClaimCombinedTop
import MoulinMajority.Algorithms.Main
/-! # The relay has the shape of a layer in front -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.Reduction MoulinMajority.ManyKeys
noncomputable section
namespace Refine.MoulinMajorityFull.Solvers
open Classical Shared.Games Moulin.Proof Common Common.Hop MoulinMajority.UniformRelay MoulinMajority.UniformRelay.Approved
open MoulinMajority.OnBytes.SolverCalls MoulinMajority.OnBytes.KemSolverCalls
open Common.Hop.Made (reads_comp)
variable {G : Setup} {α β I' Q' T : Type} {R' : Q' → Type} {k : Kit G} {N : ℕ}

def forward (k : Kit G) (N : ℕ) (_ : Unit) (x : Move G) : Dn G x.Reply := Prod.fst <$> St.host k N x { pk := fun _ => [] }
theorem reads (fin : α → St G → Dn G β) : (relay k N fin).Reads Move.isOra Approvals.isOra (fun _ => ()) (forward k N) id :=
  ⟨fun s x hx => by (cases x <;> first | rfl | cases hx), fun _ x n hx => by
    cases x <;> first | exact ⟨rfl, le_rfl, fun _ => trivial⟩ | cases hx⟩
theorem steps {fin : α → St G → Dn G β} (hf : Silent fin) (c) : (relay k N fin).Steps Move.isOra c (fun _ => True) (2 ^ 39 + 8) :=
  ⟨fun _ => trivial, fun x s _ _ => Law.calls_iff.1 (calls_all c (host_calls k N x s)),
    fun a s _ => Law.calls_mono (calls_all c (hf a s)) (Nat.zero_le _)⟩
theorem sends {fin : α → St G → Dn G β} (hf : Silent fin) :
    (relay k N fin).Steps Move.isOra (onBelow (!Approvals.isOra ·)) (fun _ => True) 8 :=
  ⟨fun _ => trivial, fun x s _ _ => Law.calls_iff.1 (host_msgs k N x s), fun a s _ => Law.calls_mono (calls_all _ (hf a s)) (Nat.zero_le _)⟩
theorem shaped {fin : α → St G → Dn G β} (hf : Silent fin) (j : ℕ) :
    ShapedAbove (relay k N fin) Move.isOra Approvals.isOra (fun _ => ()) (fun _ => True) id (2 ^ 39 + 8) 8 j False :=
  ⟨_, _, reads fin, steps hf _, sends hf, fun _ _ => trivial, False.elim⟩
theorem small (G : Setup) : Hop.Small Move.isOra (Move.Reply (G := G)) :=
  Hop.small_of_kinds _ (Approved.claims.1 G).1 fun x hx => by
    cases x
    case ora z => exact real_kind (G := G) (.ora z) rfl
    case fn f => exact real_kind (G := G) (.fn f) rfl
    all_goals cases hx
theorem forwards (fin : α → St G → Dn G β) : Forwards (relay k N fin) Move.isOra Approvals.isOra := fun x s hx => by
  cases x
  case ora z => exact .inr ⟨.inl (.inr (.ora z)), rfl, rfl, rfl⟩
  case fn f => exact .inr ⟨.inl (.inr (.fn f)), rfl, rfl, rfl⟩
  all_goals cases hx
theorem silent_map {γ : Type} {fin : α → St G → Dn G β} (hf : Silent fin) (f : β → γ) : Silent fun o s => f <$> fin o s :=
  fun a s => Law.calls_map.2 (hf a s)

theorem noAct_reads : (noAct (G := G) α).Reads Approvals.isOra Play.isOra (fun _ => ()) (fun _ x => .ask (.inl (.inl x)) .ret) id :=
  ⟨fun _ _ _ => rfl, fun _ x n hx => ⟨by simpa [Play.isOra] using hx, le_rfl, fun _ => trivial⟩⟩
theorem noAct_steps : (noAct (G := G) α).Steps Approvals.isOra (Sum.elim Play.isOra fun _ => true) (fun _ => True) 0 :=
  ⟨fun _ => trivial, fun x s hx _ => ⟨by show (Approvals.isOra x).toNat ≤ 0; simp [Bool.eq_false_iff.2 hx], fun _ => trivial⟩,
    fun _ _ _ => trivial⟩
theorem relay_is_algorithm : RelayIsAlgorithm := fun G k N α fin hf => by
  have sm := Approved.claims.1 G
  have own' (M : ℕ) : 2 ^ 39 + 8 + (2 ^ 39 + 8) * M + (2 ^ 39 + 8) ≤ own M := by unfold own; omega
  have g := Grows.of_steps (steps (k := k) (N := N) hf (Sum.elim Approvals.isOra fun _ => true))
  have s : Sending (relay k N fin) Move.isOra Approvals.isOra sent := fun A M h => ((relay_costs k N fin hf).2 A M h).2
  refine ⟨⟨_, Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] id own 1 (reads fin) (counted_of g (fun _ _ _ => trivial) own')
      ⟨fun e => e.elim, fun e => e.elim⟩ (small G) (Hop.small_of_kinds _ sm.1 sm.2.1) (.inr (.inr ⟨forwards fin, le_rfl⟩))⟩, ?_, s,
    fun A M h => by rw [tools.composes]; exact noAct_sends _ _ (s A M h)⟩
  have r := reads_comp (reads (k := k) (N := N) fin) (noAct_reads (G := G) (α := Aim))
  have g' := Grows.comp (noAct_profile Aim) g (.of_steps (sends hf)) (.of_steps noAct_steps)
  rw [show adversaryBy k N fin = ((relay k N fin).comp (noAct Aim)).run from funext fun A => (tools.composes ..).symm]
  refine ⟨fun _ x => _, Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => ()) _ _ [] id own 1 ⟨r.host, fun _ => r.weigh ((), ())⟩
    (counted_of (fits := fun _ _ => True) g' (fun _ _ _ => trivial) fun M => ?_)
    ⟨fun | .inl e | .inr e => e.elim, fun | .inl e | .inr e => e.elim⟩ (small G) (Hop.small_of_kinds _ sm.1 sm.2.2) (.inr (.inr ⟨fun x s hx => ?_, le_rfl⟩))⟩
  · have := own' M; simp only [id, max_self]; omega
  · cases x
    case ora z => exact .inr ⟨.inl (.inl (.inr (.ora z))), rfl, rfl, rfl⟩
    case fn f => exact .inr ⟨.inl (.inl (.inr (.fn f))), rfl, rfl, rfl⟩
    all_goals cases hx

variable {fin : α → St G → Dn G Aim}
theorem met_alone (A : Attacker G α) : met k 0 (adversaryBy k N fin A) = (alone k N fin).run A := funext fun pk => by
  show meet k (adversaryBy k N fin A pk) (coordinator 0) {} = _
  rw [adversaryBy, noAct_run, meet_lift]
  exact (run_last_bind (relay k N fin) (fun a => (a, none, false)) A pk).symm
theorem front_alone (A : Attacker G α) : front k 0 (adversaryBy k N fin A) = (layer k fun o : End G => o.1).run ((alone k N fin).run A) := by
  rw [front, met_alone]
theorem paced (hk : k.Ok) (hf : Silent fin) {L : Layer Unit (MoulinMajority.Move.Reply (G := G)) Win I' R' β} {o' F} {data : L.σ → T} {fits}
    (h : KeyOnly.Shape L o' F data fits) : Cap.Paced (overIdeal k N fin L) Move.isOra o'
      (fun s => ((ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), data s.2.2.2.2))
      (fun M d => Approved.entries d.1 ≤ 2 ^ 22 * (M + 2) ∧ fits d.2) (7 * 2 ^ 45) := by
  obtain ⟨-, ⟨a', I, r', t', f', -⟩, -⟩ := h
  obtain ⟨a, r⟩ := reads_reducer k
  have b : Cap.Paced ((reducer k Win).comp L) ByteMove.isOra o' (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), data s.2))
      (fun N d => Approved.entries d.1 ≤ 2 ^ 19 * N ∧ fits d.2) (2 ^ 40 + (2 ^ 30 + 1) * 4522) := by
    refine ⟨_, _, _, rfl, reads_comp r r', Cap.grows_mono (Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r').1
      (Cap.reducer_grows k hk (reducer_marks k hk)) (Cap.reducer_grows k hk (reducer_moves k hk)) (.of_steps t')) (by norm_num) (by norm_num)
      fun _ => by norm_num, fun j s u => ⟨?_, f' _ u.2⟩⟩
    have := u.1.2.1.length; have := u.1.2.2
    simp only [Approved.entries, ByteMove.storeData, Cap.size] at *; omega
  obtain ⟨ans, c, J, c1, rd, g, u⟩ := ((b.under (leads_map (fun o : Approvals.LayerOutput G (End G) => o.2.1.2) 1)).under
    (leads_approvals k (fun o : End G => o.1) 1)).under (shaped (N := N) (silent_map hf fun a => ((a, none, false) : End G)) 1)
  exact ⟨fun t => ans ((), (), (), t), c, J, c1, ⟨rd.host, fun t => rd.weigh _⟩,
    Cap.grows_mono g (by norm_num) (by norm_num) fun _ => by norm_num, fun j s i => ⟨(u j s i).1.trans (by omega), (u j s i).2⟩⟩
theorem own_of {Q : Type} {R : Q → Type} {L : Layer (Party G → Bytes) R α I' R' β} {o o'} {data : L.σ → T} {fits own}
    (c : Approved.Counted L o o' data fits own) (A M) (h : Sends o A M) : L.Own o (Sum.elim o' fun _ => true) A (own M) :=
  let ⟨_, _, _, _, t⟩ := c; fun i => Law.Spends.imp (t A M i h) fun _ _ => mine_of_own
theorem ideal_solver (hk : k.Ok) (hf : Silent fin) {L : Layer Unit (MoulinMajority.Move.Reply (G := G)) Win I' R' β} {o' F} {data : L.σ → T} {fits}
    (h : LightSimulator.Serves L o' F data fits) (s' : Hop.Small o' R') : IdealSolver k N fin L o' F data fits := by
  obtain ⟨e, -, u⟩ := shape_gated UniformRelay.claims.1 hk h.2 fun o : End G => o.1
  have c := (paced (N := N) hk hf h.2).counted (w' := 2 ^ 48) (by norm_num) fun _ _ u => u
  refine ⟨fun A i σ g s => ?_, Algorithms.of_counted (small G) s' (kinds_comp none_kind u) c, own_of c⟩
  rw [tools.composes, front_alone]; exact (h.1 _ i σ g s).symm.trans (e _ i σ g s)
theorem serves {L : Layer Unit (MoulinMajority.Move.Reply (G := G)) Win I' R' β} {o' F} {data : L.σ → T} {fits}
    (h : KeyOnly.Shape L o' F data fits) : LightSimulator.Serves L o' F data fits :=
  ⟨fun A i => by rw [h.1]; exact fun _ _ _ => rfl, fun _ => rfl, h.2⟩
theorem kem_solver (hk : k.Ok) (hf : Silent fin) {L : Layer (Party G → Bytes) (KemCall.Reply (G := G)) Bool I' R' Bool} {a Inv}
    (r3 : (noRepeat ((probed k 0).comp ((safe k false).comp L))).Reads ByteMove.isOra (fun _ => false) (fun _ => ()) a fun _ => 2)
    (g3 : Grows (noRepeat ((probed k 0).comp ((safe k false).comp L))) ByteMove.isOra (Sum.elim (fun _ => false) fun _ => true) Inv
      8 (2 ^ 39 + 2 ^ 33) fun j => 2049 + (2 ^ 19 + 2 ^ 30) * j) (u : Flat L.ν ∧ ∀ z, L.V z ∈ kinds)
    (asks : ∀ B M n, Sends direct B M → 4 + M ≤ n → Sends (fun _ => false) (L.run ((safe k false).run B)) n) : KemSolver k N fin L := by
  have e (A) : L.run ((safe k false).run ((probed k 0).run (front k 0 (adversaryBy k N fin A)))) = (overKem k N fin L).run A := by
    simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _, front_alone, sparing_run]
  obtain ⟨a1, I1, r1, s1, m1, -, -⟩ := shaped (k := k) (N := N) (silent_map hf fun a => ((a, none, false) : End G)) 2
  obtain ⟨a2, I2, r2, s2, m2, -, -⟩ := leads_gate k 2
  have r23 := reads_comp r2 r3
  have r := reads_comp r1 r23
  have g23 := Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r3).1 (.of_steps s2) (.of_steps m2) g3
  have g := Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r23).1 (.of_steps s1) (.of_steps m1) g23
  have c : Approved.Counted (overKem k N fin L) Move.isOra (fun _ => false) (fun _ => ()) (fun _ _ => True) ownKem :=
    ⟨fun _ x => _, fun _ => 2, rfl, ⟨r.host, fun _ => r.weigh ((), (), ())⟩,
      counted_of (fits := fun _ _ => True) g (fun _ _ _ => trivial) fun M => by
        simp only [ownKem, id, show max 1 2 = 2 from rfl]; omega⟩
  refine ⟨e, Algorithms.of_counted (small G) Algorithms.unmarked (kinds_comp none_kind (kinds_comp none_kind
    (show _ ∧ ∀ z, ((probed k 0).comp ((safe k false).comp L)).V z ∈ kinds from
      kinds_comp (kinds_comp none_kind (kinds_comp none_kind ora_kind)) (kinds_comp flat_fun u)))) c, own_of c, fun A M h => ?_⟩
  rw [← e, front_alone]
  exact asks _ _ _ (probed_sends k hk 0 (approvals_sent k (fun o : End G => o.1)
    ((relay_costs k N _ (silent_map hf fun a => ((a, none, false) : End G))).2 A M h).2)) (by unfold sent asksKem; omega)
theorem solvers_named : SolversNamed := by
  refine ⟨fun _ _ _ => ⟨finCombined_calls, rfl⟩, fun G k N α fin hk hf => ?_⟩
  intro C
  have no {Q : Type} {R : Q → Type} : Hop.Small (fun _ => false) R := Algorithms.unmarked
  have out : Hop.Small (fun _ : Bytes => true) fun _ => Common.Out := Hop.small_const _
  refine ⟨fun κ => ?_, fun κ all => ?_, ?_, fun m h => ?_, fun M l =>
    ⟨by unfold own; omega, by unfold ownIdeal; omega, by unfold ownKem; omega, by unfold asksKem; omega⟩⟩
  · obtain ⟨-, -, b, c⟩ := KeyOnly.shapes G κ; obtain ⟨-, d, e⟩ := (LightSimulator.claims G hk.1).2.2 κ
    exact ⟨ideal_solver hk hf (serves b) no, ideal_solver hk hf (serves c) out, ideal_solver hk hf d no, ideal_solver hk hf e out⟩
  · obtain ⟨-, a, -⟩ := KeyOnly.shapes G κ; obtain ⟨d, -⟩ := (LightSimulator.claims G hk.1).2.2 κ
    exact ⟨ideal_solver hk hf (serves (a all).1) out, ideal_solver hk hf (serves (a all).2) out, ideal_solver hk hf (d all).1 out,
      ideal_solver hk hf (d all).2 out⟩
  · obtain ⟨_, g⟩ := once_grows k 0 hk
    exact kem_solver hk hf ⟨(below_reads k 0).host, (below_reads k 0).weigh⟩ (by simpa using g) none_kind fun _ _ _ => many_sends k
  · obtain ⟨_, g⟩ := once_grows_key k 0 m h hk
    have r₀ := ByteMove.reads_kem k (α := Told' G) (fun _ _ => pure false) m h
    have e : (Algorithms.keyBelow k 0 m h).host = (ByteMove.kemLayer k (α := Told' G) (fun _ _ => pure false) m h).host := by
      rw [comp_host_eq, comp_host_eq, OnBytes.SolverCalls.probed_host]; rfl
    exact kem_solver hk hf ⟨fun s x hx => (congrFun (congrFun e x) s).trans (r₀.host s x hx), r₀.weigh⟩ (by simpa using g) none_kind
      fun _ _ _ => kem_sends k m h
end Refine.MoulinMajorityFull.Solvers
