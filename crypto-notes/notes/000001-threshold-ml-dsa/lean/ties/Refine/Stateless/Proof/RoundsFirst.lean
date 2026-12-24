import Refine.Stateless.Proof.RoundsTops
import Refine.Stateless.Proof.Total.RunLate
/-! # Reply 0, and what the dealer holds at its start -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Total

variable [nunatak_stateless.Ext] {O : Oracles} {T : Streams} {K : Keys} {e : Party} {k : keys.Keys}
theorem first (W : Words64) (R : Runs O) (D : Draws T) (hm : K.Z.mac = O.mac) (hk : HoldsKeys K e k) (s : link.Session)
    (l : Slice link.Given) (l') (hl : List.Forall₂ IsOffered l.val l') : party.Run.start k s l ⦃ y => ∀ r reply,
    y = .Ok (r, reply) → let z := listing s
    reply.report.val = [] ∧ reply.signature = none ∧ reply.done = false ∧
    (r.role ≠ .Dealer → reply.out.val = [none, none, none]) ∧ (r.role = .Dealer →
      (∃ a a' u, adder.Adder.deal_round a r.view = ok a' ∧ adder.Adder.dealt a' = ok (u, r.adder) ∧
        reply.out.val.map (·.map (bytes ·.val)) = [none, none, some (sealedAs T O.mac (bytes (k.pair.val[z.E₂]!).val)
          (bytes (k.names.val[z.E₂]!).val) (bytes r.view.val) e z.E₂ (wordBytes u.val))]) ∧
      ∀ W : Party, W ≠ e → z.attempts → let L := setting O K z W 0 0 0
        List.Forall₂ (fun (h : party.NonceHeld) ν => h.nu.val = ν.val ∧
          Below q (h.xi.val[W.val]!).val fun i => ((L.X ν W i).val : Fq)) r.nonces.val L.nonces ∧
        List.Forall₂ (fun (v : Std.Array (alloc.vec.Vec U32) 4#usize) i =>
          Below q (v.val[W.val]!).val (itemPart K.a.2 (L.X i.1 W) (L.P i W)).low) r.xi2.val L.items) ⦄ := by
  refine start_cases R hm hk s l l' 0 0 hl _ (fun _ => by simp) (fun _ _ => by simp) (fun _ _ _ => by simp) fun g w view a r F _ B => ?_
  obtain ⟨hold, rfl, rfl⟩ := B.holding
  obtain ⟨⟨-, role, words, -, ⟨which, sa, sb, rfl, new⟩, pa, pb, pr⟩, ⟨-, p, hp, ex⟩, wd⟩ := B.adder
  have ex' := exchanges_exact p hp
  rw [ex, spec_ok] at ex'
  have f : Firm O K e which.val g r := ⟨hold, B.xi2, B.plan, wd, ex', F⟩
  unfold startTail
  rw [role_eq, bind_tc_ok]
  split <;> rename_i c
  swap
  · rw [bind_tc_ok]
    refine spec_bind (silent_spec _ k _) ?_
    rintro ⟨y, r'⟩ ⟨er, -, h1, h2, h3, h4⟩
    refine (spec_ok _).2 ?_
    rintro _ _ ⟨⟩
    exact ⟨h2, h3, h4, fun _ => h1, fun d => absurd (by rw [er] at d; exact d) (by simpa using c)⟩
  have A := new_total (Runs.keyed R) which r.role r.words sa sb a.index_a a.index_b a.r f.items.2.2
    (fun h => pa fun c => by simp [c, Has] at h) (fun h => pb fun c => by simp [c, Has] at h) pr
  rw [new, spec_ok] at A
  obtain ⟨a1, e1, h1, -⟩ := spec_imp_exists (deal_round_total W (Runs.keyed R) A.1 (v := r.view))
  obtain ⟨⟨u, a2⟩, e2, lu, -⟩ := spec_imp_exists (dealt_total h1)
  have lu : u.val.length ≤ 2 ^ 26 := by omega
  obtain ⟨x, e3, hx⟩ := spec_imp_exists (plane_bytes_spec u 0#usize (by omega) (by simp))
  have lx : x.val.length = 8 * u.val.length := by
    rw [← bytes_length, hx]; simp [wordBytes, List.length_flatMap, Nat.mul_comm]
  simp only [e1, e2, bind_tc_ok, Std.uncurry_apply_pair, mut_eq _ 2#usize (by simp), update_eq _ 2#usize _ (by simp)]
  erw [e3]
  simp only [bind_tc_ok, Std.uncurry_apply_pair, asserted 2#usize (by simp)]
  refine spec_bind (encrypt_reply_spec R D _ _ _ f.party (by simp [Std.Array.make]; omega)) ?_
  rintro ⟨y, r'⟩ ⟨er, ho, h2, h3, h4⟩
  refine (spec_ok _).2 ?_
  rintro _ _ ⟨⟩
  rw [er]
  refine ⟨h2, h3, h4, fun d => absurd (of_decide_eq_true c) d, fun _ => ⟨⟨a, a1, u, e1, e2, ?_⟩, fun V hV ha =>
    ⟨hold.nonces.imp fun _ _ h => ⟨h.1, (h.2.2 V hV).2⟩, (B.xi2 ha).imp fun _ _ h => h V hV⟩⟩⟩
  rw [ho]
  simp [outAt, List.range_succ, Std.Array.make, hx, hold.session.2.2.1, hold.session.2.2.2.1, listing, setting]
theorem leads (W : Words64) (R : Runs O) (D : Draws T) (hm : K.Z.mac = O.mac) (hk : HoldsKeys K e k) (s : link.Session)
    (l : Slice link.Given) (l') (hl : List.Forall₂ IsOffered l.val l') (v : (listing s).Valid) (d : e.val = (listing s).D)
    (F₀ : K.Fits (listing s) e) : party.Run.start k s l ⦃ y => ∃ x, y = .Ok x ⦄ := by
  refine start_cases R hm hk s l l' 0 0 hl _ (fun h => (h.elim (· v) (·.1 d)).elim) (fun _ h => (h F₀).elim)
    (fun _ h _ => by obtain ⟨-, -, -, n₁, n₂, -⟩ := v; omega) fun g w view a r F _ B => ?_
  obtain ⟨hold, rfl, rfl⟩ := B.holding
  obtain ⟨⟨-, role, words, -, ⟨which, sa, sb, rfl, new⟩, pa, pb, pr⟩, ⟨-, p, hp, ex⟩, wd⟩ := B.adder
  have ex' := exchanges_exact p hp
  rw [ex, spec_ok] at ex'
  have f : Firm O K e which.val g r := ⟨hold, B.xi2, B.plan, wd, ex', F⟩
  unfold startTail
  rw [role_eq, bind_tc_ok]
  split <;> rename_i c
  swap
  · rw [bind_tc_ok]
    refine spec_bind (silent_spec _ k _) ?_
    rintro ⟨y, r'⟩ -
    exact (spec_ok _).2 ⟨_, rfl⟩
  have A := new_total (Runs.keyed R) which r.role r.words sa sb a.index_a a.index_b a.r f.items.2.2
    (fun h => pa fun c => by simp [c, Has] at h) (fun h => pb fun c => by simp [c, Has] at h) pr
  rw [new, spec_ok] at A
  obtain ⟨a1, e1, h1, -⟩ := spec_imp_exists (deal_round_total W (Runs.keyed R) A.1 (v := r.view))
  obtain ⟨⟨u, a2⟩, e2, lu, -⟩ := spec_imp_exists (dealt_total h1)
  have lu : u.val.length ≤ 2 ^ 26 := by omega
  obtain ⟨x, e3, hx⟩ := spec_imp_exists (plane_bytes_spec u 0#usize (by omega) (by simp))
  have lx : x.val.length = 8 * u.val.length := by
    rw [← bytes_length, hx]; simp [wordBytes, List.length_flatMap, Nat.mul_comm]
  simp only [e1, e2, bind_tc_ok, Std.uncurry_apply_pair, mut_eq _ 2#usize (by simp), update_eq _ 2#usize _ (by simp)]
  erw [e3]
  simp only [bind_tc_ok, Std.uncurry_apply_pair, asserted 2#usize (by simp)]
  refine spec_bind (encrypt_reply_spec R D _ _ _ f.party (by simp [Std.Array.make]; omega)) ?_
  rintro ⟨y, r'⟩ -
  exact (spec_ok _).2 ⟨_, rfl⟩

end Refine.Stateless.Round
