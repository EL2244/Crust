import Refine.GlazeEngine.Statement.Joined
import Refine.GlazeEngine.Proof.Whole
/-! # Keys and pool together -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.MoulinUnaided.Wire.Run (ok_bind' pure_ok)
open Refine.Glaze (cshake keyOf setting)

theorem words (w : Wide) : Glaze.Words64 := System.Platform.numBits_eq.resolve_left fun e => by
  rw [Wide, Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq, e] at w; omega
theorem answered {α β} {x : Result (core.result.Result α Abort)} {R : α → β → Prop} {y : Except Abort β} (h : x ⦃ r => Ends R r y ⦄) {z}
    (e : y = .ok z) : ∃ a, x = ok (.Ok a) ∧ R a z := by
  obtain ⟨a | _, ea, h⟩ := spec_imp_exists h <;> rw [e] at h
  exacts [⟨a, ea, h⟩, h.elim]
/-- Some outside functions with the crate's hashes. -/
def hashing : Glaze.Outside := ⟨cshake, fun _ _ => 0, fun _ _ => none, fun _ _ _ => none, fun _ => none, fun _ _ _ _ _ => none, fun _ _ _ => none,
  fun _ _ => 0, fun _ _ _ => none, fun _ _ _ => none, fun _ _ _ => none, fun _ _ _ => none, fun _ _ _ _ => [], fun _ _ _ _ _ => none, fun _ _ => none⟩
variable [glaze_engine.Ext]
theorem Asked.ask (w : Wide) {g K blocks q} (h : Asked g K blocks q) :
    askOf q = .of cshake (setting g) (K.map (·.id.val)) blocks.val ∧ q.far.val < Moulin.P := by
  obtain ⟨set, es, eq⟩ := h.request
  have := (requests w).1 g set blocks h.group
  rw [eq, spec_ok, es, nats, List.map_map] at this
  exact this

theorem starts : Opens := fun w g K blocks q p c seeds h ep string fit len => by
  let a := askOf q
  obtain ⟨ask, far⟩ := h.ask w
  obtain ⟨A, keys⟩ := h.ready
  have pl : a.Placed := (placed w ep).1
  have set : a.set = K.map (·.id.val) := congrArg Ask.set ask
  have up := List.isChain_iff_pairwise.1 pl.2.2.1
  have count : a.indices.length = K.length := by rw [Ask.indices, List.length_map, set, List.length_map]
  have two : 2 ≤ K.length := by have := pl.1; rwa [set, List.length_map] at this
  obtain ⟨G, D, j₀, sits⟩ := seats a.model ⟨a.indices, 0, some (a.seed cshake)⟩
    (List.isChain_iff_pairwise.2 (List.pairwise_map.2 (up.imp fun e => Nat.add_lt_add_right e 1)))
    (fun i hi => by obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi; have := (pl.2.2.2.1 k hk).1; omega) (by rw [count]; dsimp only; omega)
  have many : (Engine.signers D).length = K.length := by simpa [count] using (congrArg List.length sits.signers.1).symm
  have both : (K.zip seeds).length = K.length := by rw [List.length_zip, len, min_self]
  have ready : Ready c q (K.zip seeds) D fun j => (Engine.signers D).getD j j₀ := by
    refine ⟨far, ?_, fun x hx y hy => h.paired _ (List.of_mem_zip hx).1 _ (List.of_mem_zip hy).1, string,
      fun j hj => ⟨sits.layout, sits.signers, ?_⟩⟩
    · rw [show (askOf q).set = _ from set, ← List.map_fst_zip (l₁ := K) (l₂ := seeds) len.ge, List.map_map, List.map_fst_zip len.ge]; rfl
    have hj : j < (Engine.signers D).length := by omega
    show _[j]? = _
    rw [List.getD_eq_getElem _ _ hj, List.getElem?_eq_getElem hj]
  have seat j (hj : j < (K.zip seeds).length) := let B := boxed w q p ep far G D _ _ (ready.seats j hj)
    pools w _ _ _ lattice _ _ q p B.choose _ ep B.choose_spec.2 rfl rfl
  obtain ⟨_, -, -, lead⟩ := seat 0 (by omega)
  obtain ⟨x, ex, -, task⟩ := answered (lead rfl) (by rw [Pooling.coordinator, check, if_pos pl]; rfl)
  refine ⟨⟨G, D, _, ready⟩, x, ex, fun y hy => ?_⟩
  have mem := (List.of_mem_zip hy).1
  obtain ⟨-, -, fits, sound⟩ := keys.keys _ mem
  obtain ⟨group, -, -, -, -, -, pairs, -, -, -, -, row, -⟩ := fits hashing rfl
  have inside : (keyOf y.1).id ∈ a.set := set ▸ List.mem_map_of_mem mem
  have lt : a.set.idxOf (keyOf y.1).id < K.length := (List.idxOf_lt_length_of_mem inside).trans_eq (by rw [set, List.length_map])
  obtain ⟨_, -, start, -⟩ := seat _ (lt.trans_eq both.symm)
  have text : ∃ z : Party (Pooling (Engine.Held G) (Stream → Moulin.Engine.Form × Fp)) × Bytes, Pooling.party cshake calls
      (Stocks c p.layout (some (a.seed cshake)) a.indices) (keyOf y.1) a (bytes x.2.deref.val) (bytes y.2.val) = .ok z := by
    rw [Pooling.party, check, if_pos ⟨pl, by rw [deref_val]; exact task, inside, fun j hj => pairs ▸ keys.set.2.2.1 j (set ▸ hj),
      group.trans (congrArg Ask.group ask).symm, (keys.set.2.2.2 _ mem).trans set.symm, row.trans (congrArg Ask.row ask).symm, sound.2, keys.own _ mem, fit⟩]
    simp only [Coins.nonce, due, Wire.begin, check, ok_bind', pure_ok]
    rw [if_pos]
    · exact ⟨_, rfl⟩
    · simpa [Ask.channel, count, senders, nonces, plain, Parties.places] using lt
  obtain ⟨z, ez⟩ := text
  obtain ⟨r, er, -⟩ := answered (start c y.1 x.2.deref y.2 fun _ => rfl) ez
  exact ⟨r, er⟩

theorem serves (feeds : Glaze.Dealer.Feeds) : Serves := fun w g K blocks q ε ω G N coins given S O ρ => by
  intro Γ h pl na ended len hash set count key coin ⟨id, msg, b, k, n⟩ held shaped wide complete
  obtain ⟨A, keys⟩ := h.ready
  obtain ⟨s₁, s₂, s₃⟩ := (feeds g A K (words w) keys).2.2 S O h.paired hash set key n
  have ask : N.a = .of O.H Γ S.set S.blocks := by rw [na, hash, set, count]; exact (h.ask w).1
  have many : S.set.length = K.length := by rw [set, List.length_map]
  have dealt τ := deals ε ω G N O Γ S _ given τ ask (na ▸ pl) ended
    (fun j hj => by have : j < coins.length := by omega
                    rw [List.getElem?_eq_getElem this, coin j this]; rfl) fun i hi => (s₂ i hi).2.2.1
  have few : S.blocks < 2 ^ 16 := by
    have a := Prog.few (na ▸ pl : N.a.Placed).2.2.2.2.2
    have : S.blocks * 1 ≤ S.blocks * Γ.perBlock := Nat.mul_le_mul_left _ (by omega)
    rw [ask] at a
    simp only [Ask.of, Ask.model] at a; omega
  have made : S.Prepared O Γ ρ := ⟨⟨id, msg, b, few, k, h.group.perBlock.trans (by norm_num), h.group.lengths.2⟩, s₁, s₂, s₃, (dealt 0).1, held,
    shaped, wide, complete⟩
  exact ⟨made, fun τ e => ⟨made, (dealt τ).2 (many ▸ e)⟩⟩
omit [glaze_engine.Ext] in
theorem roomy : Roomy := fun r h0 hA h3 hn => by
  have : (r.n - 1) * r.A ≤ 22 * 32768 := Nat.mul_le_mul (by omega) hA
  have : (2 * r.A + 16383) / 16384 ≤ 4 ∧ ((r.n - 1) * r.A + 16383) / 16384 ≤ 44 ∧ (1 * r.A + 16383) / 16384 ≤ 2 ∧ (3 * r.A + 16383) / 16384 ≤ 6 := by omega
  refine ⟨h0, h3, ?_, ?_⟩
  · rw [cts, Glaze.Game.OnEngine.Request.span_all]
    simp only [Glaze.Game.OnEngine.Request.groups, Glaze.Game.OnEngine.Kind.units]; omega
  · rw [Glaze.Game.OnEngine.Request.length_pairs]
    simp only [Glaze.Game.OnEngine.Request.groups, Glaze.Game.OnEngine.Kind.units]; omega
end Refine.GlazeEngine
