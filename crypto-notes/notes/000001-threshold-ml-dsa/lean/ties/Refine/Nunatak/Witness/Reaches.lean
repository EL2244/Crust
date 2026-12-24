import Refine.Nunatak.Witness.Courier
import Refine.Nunatak.Witness.Reach
import Refine.Nunatak.Witness.Whole
/-!
# An honest run reaches a signature

An adversary that corrupts no party and only carries messages gets, with a positive chance over the key and the batch, a
signature from E₁ that the crate mldsa's verifier accepts. The run against the model's parties gives the same signature with no
forgery noted. One point shows the chance: ρ = 0, the key s = 0, the empty message, and a draw of Protocol.CanComplete.
-/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Code Classical Function
open nunatak (Abort)

/-- The courier as an adversary, on the empty context and message. -/
def courier (sid : Std.Array U8 64#usize) (v : Code.Named) : Code.Adversary (Said (Bool × Bytes)) where
  σ := Unit
  first _ := pure (0, ())
  rest _ := opening sid v (slice []) (slice []) (slice []) (slice []) >>= fun r => closing (sent id r.2.2.2)
/-- The reply is a signature on the empty context and message that the crate mldsa's verifier accepts under the key. -/
def Signed (K : Keys) (reply : Said (Bool × Bytes)) : Prop := ∃ pk sig : Slice U8, bytes pk.val = (PK.of K.a (image K.a.2 K.s)).encode ∧
  reply = some (.ok (true, bytes sig.val)) ∧ mldsa.verify.verify .MlDsa65 pk (slice []) (slice []) sig = ok true
/-- **An honest run reaches a signature**, for all outside calls, MACs, pair keys, names of the batch and values that the
adversary names. -/
def Reaches : Prop := Words64 → ∀ (C : Outside) (mac : Mac) (q : Party) (pair : Party → Bytes) sid v, PairKeys pair →
  0 < world.Pr ((fun r => Signed r.1 r.2.1) <$> run C mac ⟨q, false⟩ pair (courier sid v)) ∧
  0 < world.Pr ((fun r => (∃ σ, r.1 = some (.ok (true, σ))) ∧ r.2.forged = false) <$> modelRun mac ⟨q, false⟩ (courier sid v))

theorem sigBytes_short {K r k msg σ} (D : Dealt K r k) (H : Shared K) (P : Passing K r k msg σ) : (sigBytes σ).length < 2 ^ 30 := by
  obtain ⟨-, -, -, -, -, -, d⟩ := passing_facts _ D H P
  have ct : σ.ct.length = 48 := by rw [← d]; exact take_length _
  have b : Fips204.bitlen (Fips204.ml65.gamma1 - 1 + Fips204.ml65.gamma1) = 20 := by decide +kernel
  rw [sigBytes, Fips204.sigEncode, List.length_append, List.length_append, ct, Fips204.hintBitPack_length,
    Fips204.length_flatMap_const _ _ _ fun w => Fips204.bitPack_length w _ _, Vector.length_toList, b]
  decide
theorem shared_zero (c pair a) : Shared (keysOf c pair a 0 0) := by
  refine ⟨by simp [keysOf, size], by simp [keysOf, size], ?_⟩
  simp only [keysOf]
  rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
  simp

/-- The batch can draw any hidden pieces. -/
theorem reach_batch {mac q K} (S : Bytes) (hS : S.length = 64) (v : Code.Named) (x p) :
    let J := lackedBy ((⟨q, false⟩ : Corruption).role (Equiv.refl _))
    Reach (fun r => First (update (v.P 0) J p) (update (v.X 0) J x) (Equiv.refl _) r.2)
      (below mac ⟨q, false⟩ K (.batch (Equiv.refl _) S plan₁ v) noNotes ⟨[], [], [], []⟩) := by
  have run : Runnable noNotes.names (Equiv.refl _) S plan₁ :=
    ⟨hS, by simp [noNotes], by simp [noNotes], valid_plan, ⟨rfl, rfl, rfl⟩, by simp [plan₁]⟩
  have e : ∃ names, prepare noNotes.names (Equiv.refl _) S plan₁ v = (do
      let tags ← askModel (.batch (Equiv.refl _) v.keys v.tags)
      let g ← askModel (.nonce 0 (v.X 0))
      let s ← askModel (.prepare 0 0 (v.P 0) (v.eta 0) (v.once 0) (v.dealt 0))
      pure ((tags, [g], [s]), names)) := by
    have f : plan₁.fresh.val = 1 ∧ plan₁.old.val = [] ∧ plan₁.attempts.val = [0#usize] := by simp [plan₁]
    unfold prepare
    rw [f.1, f.2.1, f.2.2]
    simp only [noNotes, List.range_one, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.length_nil,
      List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, pure_bind, List.length_cons,
      zero_add]
    erw [List.idxOf_cons_self]
    exact ⟨_, rfl⟩
  obtain ⟨names, e⟩ := e
  simp only [below, relay, if_pos run, e]
  refine ⟨0, mem_unif _, Classical.arbitrary _, mem_unif _, x, mem_unif _, ?_⟩
  show Reach _ (model _ K (.inr (.prepare 0 0 _ _ _ _)) ⟨[_], [_], [], []⟩ >>= _)
  simp only [model, Protocol.parties, List.getElem?_cons_zero, if_true]
  exact ⟨p, mem_unif _, 0, mem_unif _, Classical.arbitrary _, mem_unif _, _, _, rfl, rfl, rfl, rfl⟩
theorem reach_low (mac q sid v) {K : Keys} (h : Alive K) (H : Shared K)
    (whole : Whole (cOf Refine.Nunatak.H (muOf K.a K.t [0, 0]) 0)) :
    Reach (fun y => ¬ y.1.2.forged = true ∧ ∃ r k σ, Dealt K r k ∧ Passing K r k [0, 0] σ ∧ y.1.1 = some (.ok (true, sigBytes σ)))
      (low mac q K ((courier sid v).rest ()) noNotes ⟨[], [], [], []⟩) := by
  have n := slice_val (x := []) (by simp)
  have m : formatted (bytes (slice []).val) (bytes (slice []).val) = [0, 0] := by rw [n.1]; rfl
  obtain ⟨x, p, σ, w, -, pass⟩ := canComplete Refine.Nunatak.H K.a K.s K.piece (Equiv.refl _)
    (lackedBy ((⟨q, false⟩ : Corruption).role (Equiv.refl _))) (v.X 0) (v.P 0) [0, 0] H.1 H.2.1 H.2.2
  have first : let J := lackedBy ((⟨q, false⟩ : Corruption).role (Equiv.refl _))
      Reach (fun r => First (update (v.P 0) J p) (update (v.X 0) J x) (Equiv.refl _) r.2)
        (low mac q K (opening sid v (slice []) (slice []) (slice []) (slice [])) noNotes ⟨[], [], [], []⟩) := by
    unfold opening
    rw [low_ask]
    exact (reach_batch _ (by simp) v x p).bind fun r h => reach_of_leaves (leaves_serve_inv (First.model _ _) _ h)
  show Reach _ (((_ >>= _ : Prog _ _ _).serve _ _).serve _ _)
  rw [serve_seq, serve_seq]
  refine (Reach.and first (low_signs (mac := mac) (q := q) h H sid v (by simp [n.2]) (by simp [n.2]))).bind ?_
  rintro ⟨⟨_, N⟩, st⟩ ⟨⟨r₁, k₁, f₁, e₁, e₂, e₃⟩, -, a, b, rfl, -, -, r, k, f, D, rest⟩
  obtain ⟨rfl, rfl⟩ : r₁ = r ∧ k₁ = k := by simpa [f₁] using f
  have P : Passing K r₁ k₁ [0, 0] σ := by
    refine ⟨⟨_, by rw [e₁, e₂, e₃]; exact pass⟩, ?_⟩
    rw [e₁, e₂, w]; exact whole
  exact reach_of_leaves (Code.leaves_mono (rest σ (m ▸ P)) fun _ y => ⟨y.1, r₁, k₁, σ, D, P, y.2⟩)
theorem alive_zero (c pair A s named) : Alive (keysOf c pair (0, A) s named) := by
  simp only [Alive, keysOf]
  exact seed_zero
theorem accepted_of {K reply} (F : Fair K) (h : Alive K ∧ Shared K ∧ ∃ r k σ, Dealt K r k ∧ Passing K r k [0, 0] σ ∧
    reply = some (.ok (true, sigBytes σ))) : Signed K reply := by
  obtain ⟨h, H, r, k, σ, D, P, e⟩ := h
  have n := slice_val (x := []) (by simp)
  have pk := slice_val (x := (PK.of K.a K.t).encode) (by rw [PK.length_encode]; norm_num)
  have sg := slice_val (x := sigBytes σ) (sigBytes_short D H P)
  refine ⟨_, _, pk.1, by rw [sg.1, e], verified F h (by simp [n.2]) D H ?_ pk.1 sg.1⟩
  rw [n.1]; exact P
theorem reaches : Reaches := by
  intro W C mac q pair sid v hp
  have full : Reach (fun y => ¬ y.2.1.2.forged = true ∧ Alive y.1 ∧ Shared y.1 ∧ ∃ r k σ, Dealt y.1 r k ∧ Passing y.1 r k [0, 0] σ ∧
      y.2.1.1 = some (.ok (true, sigBytes σ))) (fullRun mac ⟨q, false⟩ pair (courier sid v)) := by
    refine ⟨0, mem_unif _, 0, zero_key, ?_⟩
    have at0 (A : Mat) : Reach (fun y => ¬ y.2.1.2.forged = true ∧ Alive y.1 ∧ Shared y.1 ∧ ∃ r k σ, Dealt y.1 r k ∧
        Passing y.1 r k [0, 0] σ ∧ y.2.1.1 = some (.ok (true, sigBytes σ))) (low mac q (keysOf ⟨q, false⟩ pair (0, A) 0 0)
          ((courier sid v).rest ()) noNotes ⟨[], [], [], []⟩ >>= fun y => pure (keysOf ⟨q, false⟩ pair (0, A) 0 0, y)) :=
      (reach_low mac q sid v (alive_zero ..) (shared_zero ..) (by
        rw [show (keysOf ⟨q, false⟩ pair (0, A) 0 0).t = 0 from image_zero _]; exact whole_zero A)).bind
        fun _ y => ⟨y.1, alive_zero .., shared_zero .., y.2⟩
    exact at0 _
  refine ⟨Reach.pos ((Reach.transfer (sim_run parties W C mac _ hp _) full).mono ?_), Reach.pos ?_⟩
  · exact fun y ⟨_, ⟨e₁, F, e₂, _⟩, h⟩ => accepted_of F (e₁ ▸ e₂ ▸ h)
  · rw [modelRun_eq mac _ pair]
    exact (full.mono fun y ⟨u, _, _, _, _, σ, _, _, e⟩ => ⟨⟨_, e⟩, by simpa using u⟩).map

end Refine.Nunatak.Witness
