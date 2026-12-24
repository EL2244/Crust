import MoulinMajority.WithoutKeyFile.Algorithms.Model.UniformApprovals
import MoulinMajority.WithoutKeyFile.Algorithms.Proof.KemRowAll
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.WithoutKeyFile.Proof.Misc.MajorityAlgShape
open Common.Hop Moulin.Proof.Box MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.WithoutKeyFile.OnBytes
open MoulinMajority.UniformRelay
open MoulinMajority.OnBytes.KemSolverCalls
noncomputable section
namespace MoulinMajority.WithoutKeyFile.UniformRelay.Approved
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Reduction MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
open MoulinMajority.WithoutKeyFile.OnBytes (End Play meeting front probed)
open Common (Layer onBelow)
open Common.Hop (tools lasts)
open Common.Hop (Flat)
open Common.Hop.Made (reads_comp spends_up)
open Quantum (Same)
variable {G : Setup} {α β Q I' Q' T : Type} {R : Q → Type} {R' : Q' → Type} {k : Kit G}

section
variable {I : Type} {L : Layer I R α I' R' β} {o : Q → Bool} {o' : Q' → Bool} {data : L.σ → T} {fits : ℕ → T → Prop}
  {ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)} {f : ℕ → ℕ} {Inv : ℕ → L.σ → Prop} {v w : ℕ}
  (st : Grows L o (Sum.elim o' fun _ => true) Inv v w f) (hf : ∀ j s, Inv j s → fits j (data s))
include st hf
theorem own_of (i : I') {p : Prog Q R α} {n j B : ℕ} {s : L.σ} (h : Law.Calls (!o ·) p n) (hs : Inv j s)
    (l : w * n + f (j + n) ≤ B) : (L.wrap (fits (j + n)) ans data i).Own o (Sum.elim o' fun _ => true) p s B := by
  induction p generalizing n j B s with
  | ret a =>
    have u := st.later hs (Nat.le_add_right j n)
    exact ⟨hf _ _ u, Law.calls_mono (st.last a s _ u) (by omega)⟩
  | draw q g ih => exact fun b hb => ih b (h b hb) hs l
  | ask x g ih =>
    obtain ⟨h1, h2⟩ := h
    show if o x then fits (j + n) (data s) ∧ ∀ r, (L.wrap (fits (j + n)) ans data i).Own o _ (g r) s B
      else Law.Spends _ (L.host x s) B fun r m => (L.wrap (fits (j + n)) ans data i).Own o _ (g r.1) r.2 m
    split_ifs with hx
    · exact ⟨hf _ _ (st.later hs (Nat.le_add_right j n)), fun r => ih r (by simpa [hx] using h2 r) hs l⟩
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [show j + (n + 1) = j + 1 + n by omega]
      rw [Nat.mul_succ, show j + (n + 1) = j + 1 + n by omega] at l
      exact spends_up (st.host x s j hx hs) (by omega) fun r m hr lm => ih r.1 (h2 r.1) hr (by omega)
theorem counted_of {own : ℕ → ℕ} (l : ∀ N, v + w * N + f N ≤ own N) (A : I → Prog Q R α) (N : ℕ) (i : I') (hN : Sends o A N) :
    (L.wrap (fits N) ans data i).Counted o o' A (own N) := by
  have := l N
  refine spends_up (st.first i) (by omega) fun y m hy lm => ?_
  have u := own_of (ans := ans) st hf i (B := m) (hN y.1) hy (by rw [Nat.zero_add]; omega)
  rwa [Nat.zero_add] at u
end

theorem leads_approvals (k : Kit G) (aim : α → OnBytes.Aim) (j : ℕ) :
    ShapedAbove (layer k aim) isOra ByteMove.isOra (fun _ => ()) (fun _ => True) id 32 1 j False := by
  obtain ⟨ans, -, r, -⟩ := leads_gate k j
  have one (x : ByteMove G) : x.isOra.toNat ≤ true.toNat := Bool.toNat_le _
  have small (a : α) (s) := small_tested (G := G) (aim a, none, false) s
  have s1 := Join.gate_steps k (fun o => tested (aim o)) ByteMove.isOra 32 (fun x s => Law.calls_mono
    (Join.calls_less (Join.answer_cnt k x s).1 one) (by norm_num)) fun a s => Join.calls_less (small a s).1 one
  have s2 := Join.gate_steps k (fun o => tested (aim o)) (!ByteMove.isOra ·) 1 (fun x s => (Join.answer_cnt k x s).2.1)
    fun a s => Law.calls_mono (small a s).2.1 (Nat.zero_le _)
  exact ⟨ans, _, ⟨r.host, r.weigh⟩, (all_below ByteMove.isOra).symm ▸ s1, s2, fun _ _ => trivial, False.elim⟩
section
variable {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) (LayerOutput G α) I' R' β} {o' : Q' → Bool} {F} {data : L.σ → T} {fits w}
theorem Shape.approved (aim : α → OnBytes.Aim) (h : Shape L ByteMove.isOra o' F data fits w) :
    Shape ((layer k aim).comp L) isOra o' (fun A => F ((layer k aim).run A)) (fun s => ((), data s.2)) (fits ·.2)
      (64 + 2 * w) := by
  obtain ⟨e, ⟨c, h2, m⟩, u⟩ := h
  refine ⟨fun A i => ?_, ⟨c, h2, (Shaped.comp'' tools lasts le_rfl (leads_approvals k aim 1) m).mono (by rw [h2]; norm_num)
    fun _ d => d.2⟩, kinds_comp none_kind u⟩
  rw [tools.composes]; exact e _ i
end
theorem Shape.mapped {γ : Type} {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) γ I' R' β} {o' F} {data : L.σ → T} {fits w}
    (f : α → γ) (h : Shape L ByteMove.isOra o' F data fits w) : Shape ((Join.mapping (G := G) f).comp L) ByteMove.isOra o'
      (fun A => F fun i => f <$> A i) (fun s => ((), data s.2)) (fits ·.2) (2 * w) := by
  obtain ⟨e, ⟨c, h2, m⟩, u⟩ := h
  refine ⟨fun A i => ?_, ⟨c, h2, (Shaped.comp'' tools lasts le_rfl (leads_map f 1) m).mono (by norm_num) fun _ d => d.2⟩,
    kinds_comp none_kind u⟩
  rw [tools.composes, Join.mapping_run]; exact e _ i
theorem Shape.met (hk : k.Ok) (n : ℕ) {L : Layer (Party G → Bytes) (Reply (G := G)) (End G) I' R' β} {o' F} {data : L.σ → T}
    {fits w} (h : Shape L isOra o' F data fits w) : Shape ((meeting k (coordinator (G := G) n) OnBytes.Aim).comp L) Play.isOra o'
      (fun A => F (OnBytes.met k n A)) (fun s => ((), data s.2)) (fits ·.2) (2 ^ 23 + 129 * w) := by
  obtain ⟨e, ⟨c, h2, m⟩, u⟩ := h
  refine ⟨fun A i => ?_, ⟨c, h2, (Shaped.comp'' tools lasts le_rfl (leads_meeting k hk n 1) m).mono (by rw [h2]; norm_num)
    fun _ d => d.2⟩, kinds_comp none_kind u⟩
  rw [tools.composes, meeting_run]; exact e _ i
theorem Shape.mono {L : Layer (Party G → Bytes) R α I' R' β} {o o' F} {data : L.σ → T} {fits w w'}
    (h : Shape L o o' F data fits w) (l : w ≤ w') : Shape L o o' F data fits w' :=
  let ⟨e, ⟨c, h2, m⟩, u⟩ := h
  ⟨e, ⟨c, h2, m.mono l fun _ d => d⟩, u⟩
section
variable (tw : SameLaw) (hk : k.Ok) {L : Layer Unit (Move.Reply (G := G)) Win I' R' β} {o' : Q' → Bool} {F} {data : L.σ → T} {fits}
  (h : KeyOnly.Shape L o' F data fits)
include tw hk h
theorem shape_gated (aim : α → OnBytes.Aim) : Shape (gated k aim L) isOra o'
    (fun A => F (reduced (k := k) fun i => (·.2.1.2) <$> (layer k aim).run A i))
    (fun s => ((), (), (ByteMove.storeData s.2.2.1.2.2.1, s.2.2.1.2.2.2), data s.2.2.2)) (fits ·.2.2.2)
    (64 + 2 * (2 * (2 ^ 40 + (2 ^ 30 + 1) * 4522))) :=
  Shape.approved aim (Shape.mapped (fun o : LayerOutput G α => o.2.1.2) (behind tw hk h))
theorem shape_ahead (n : ℕ) : Shape (coordinated k n L) Play.isOra o'
    (fun A => F (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i))
    (fun s => ((), (), (), (ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), data s.2.2.2.2)) (fits ·.2.2.2.2) (2 ^ 52) :=
  (Shape.met hk n (shape_gated tw hk h fun o : End G => o.1)).mono (by norm_num)
end

theorem real_kind (x : ByteMove G) (h : x.isOra) : x.Reply ∈ kinds := by
  cases x <;> first | exact wider (KeyOnly.ans_kind _) | exact fun_kind _ | cases h
theorem small (G : Setup) : Small G := by
  have call (x : Approvals.Call G) (h : isOra x) : Reply x ∈ kinds := by
    rcases x with w | x
    · cases h
    · exact real_kind x h
  refine ⟨fun β h => ?_, call, fun x h => ?_⟩
  · simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> infer_instance
  · rcases x with x | a
    · exact call x h
    · cases h
theorem ora_kind : Flat Ora.law ∧ ∀ z : Ora, z.Ans ∈ kinds := ⟨KeyOnly.flat_ora.1, fun z => wider (KeyOnly.ans_kind z)⟩
theorem approvals_of (tw : SameLaw) : UnderApprovals := fun G k α aim hk => by
  intro C
  refine ⟨fun κ => ⟨?_, ?_⟩, fun last hl => ⟨fun n h => ?_, ?_⟩, fun _ _ _ => trivial, fun o s => ?_⟩
  · exact (shape_gated tw hk (KeyOnly.shapes G κ).2.2.1 aim).mono (by norm_num)
  · exact (shape_gated tw hk (KeyOnly.shapes G κ).2.2.2 aim).mono (by norm_num)
  · obtain ⟨Inv, s⟩ := ByteMove.safe_steps_of ByteMove.above_steps G k _ last n h hk hl
    have u : Shape (ByteMove.kemLayer k last n h) ByteMove.isOra (fun _ => false)
        (fun A => (toKem k n h).run ((safe k false).run ((above k last).run A))) (fun _ => ()) (fun _ => True) (2 ^ 40) :=
      ⟨fun A i => by simp only [ByteMove.kemLayer, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]; exact fun _ _ _ => rfl,
        ⟨fun _ => 2, rfl, _, Inv, ByteMove.reads_kem k last n h, s, fun _ _ => trivial, False.elim⟩,
        kinds_comp (kinds_comp none_kind (kinds_comp none_kind ora_kind)) (kinds_comp flat_fun none_kind)⟩
    obtain ⟨e, ⟨c, h2, ans, J, r, t, -⟩, v⟩ := (Shape.approved (k := k) aim u).mono (w' := 2 ^ 42) (by norm_num)
    exact ⟨e, ⟨c, h2, fun _ => ans ((), ()), J, ⟨r.host, fun _ => r.weigh _⟩, t, fun _ _ => trivial, False.elim⟩, v⟩
  · obtain ⟨e, ⟨c, h2, ans, J, r, t, -⟩, v⟩ := (Shape.approved (k := k) aim
      ((UniformRelay.shapes_of tw G k hk).2.2.2 _ last hl)).mono (w' := 2 ^ 42) (by norm_num)
    exact ⟨e, ⟨c, h2, fun _ => ans ((), ()), J, ⟨r.host, fun _ => r.weigh _⟩, t, fun _ _ => trivial, False.elim⟩, v⟩
  · unfold unapproved; cases s.stored[o.1.1]?
    · trivial
    · exact calls_le (n := 1) (m := 4 + 0) (calls_one _) (fun _ => OnBytes.calls_add (OnBytes.calls_add (a := 3) (b := 1)
        (Shared.Gauss.Core.calls_recompute calls_hash ..) fun ⟨_, _, _⟩ => OnBytes.calls_add (b := 0) (calls_hash _) fun _ => trivial)
        fun _ => trivial) (by omega)
theorem kem_counted (hk : k.Ok) (level n : ℕ) :
    Counted (kemLayer k level n) Play.isOra (fun _ => false) (fun _ => ()) (fun _ _ => True) KemSolverCalls.own := by
  obtain ⟨a1, I1, r1, s1, m1, -, -⟩ := leads_meeting k hk n 2 (α := OnBytes.Aim)
  obtain ⟨a2, I2, r2, s2, m2, -, -⟩ := leads_gate k 2
  obtain ⟨I3, g3⟩ := below_grows k level hk
  have r3 := below_reads k level
  have r23 := reads_comp r2 r3
  have r := reads_comp r1 r23
  have g23 := Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r3).1 (.of_steps s2) (.of_steps m2) g3
  have g := Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r23).1 (.of_steps s1) (.of_steps m1) g23
  refine ⟨fun _ x => _, fun _ => 2, rfl, ⟨r.host, fun _ => r.weigh ((), (), ())⟩,
    counted_of (fits := fun _ _ => True) g (fun _ _ _ => trivial) fun N => ?_⟩
  have e : (1 + 1 * (128 + 128 * N + 128) + 1) ^ 2 = 16384 * N ^ 2 + 66048 * N + 66564 := by ring
  have e' : (N + 2) ^ 2 = N ^ 2 + 4 * N + 4 := by ring
  simp only [KemSolverCalls.own, id, e, e', max_self, show max 1 2 = 2 from rfl]
  omega
theorem combined_of (tw : SameLaw) : InCombined := fun G k n hk => by
  intro C
  refine ⟨fun κ => ⟨?_, ?_⟩, fun level => ⟨(kem_routine G k level n hk).1, kem_counted hk level n, ?_⟩⟩
  · exact shape_ahead tw hk (KeyOnly.shapes G κ).2.2.1 n
  · exact shape_ahead tw hk (KeyOnly.shapes G κ).2.2.2 n
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp (kinds_comp none_kind (kinds_comp none_kind ora_kind))
      (kinds_comp flat_fun none_kind)))
theorem shapes_of (tw : SameLaw) : Shapes := ⟨small, approvals_of tw, combined_of tw⟩
end MoulinMajority.WithoutKeyFile.UniformRelay.Approved
