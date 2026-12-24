import Refine.Chain.Proof.ClientAux
import Refine.Chain.Proof.Header
import Refine.Chain.Proof.List
/-! # The light client -/
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical chain_core
open _root_.Consensus (Suite Header Term Member Cert Subject Proposal Setting Log Call Reason Allowed Accepted Link ascii
  be faults quorum digest message Passes Evidence Conflict Follows IsLast epochOf)
open Reading

variable {S : Suite} [Ext]

@[step] theorem named_spec (hA : Agrees S) (turn : header.Header) (input : Slice Std.U8) : client.named turn input ⦃ r =>
    (r.isSome ↔ ∃ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val ∧ Term.Fits S ⟨toHeader turn, K⟩) ∧
    ∀ K ∈ r, Formed K.members.val ∧ (toCommittee K).input = Rust.bytes input.val ∧
      Term.Fits S ⟨toHeader turn, toCommittee K⟩ ⦄ := by
  unfold client.named
  step with committee_decode_spec as ⟨o, ho, hK⟩
  cases o with
  | none =>
    have hno := fun h => Bool.false_ne_true (ho.2 h)
    simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, WP.spec_ok, Option.isSome_none, Bool.false_eq_true,
      false_iff, Option.mem_def, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true]
    rintro ⟨K, e, _, _, h1, h2, h3, h4⟩
    exact hno ⟨K, e, h1, h2, h3, by rw [← hA.keyLen]; exact h4⟩
  | some K₀ =>
    obtain ⟨hF, hin⟩ := hK K₀ rfl
    have hsz := size_eq K₀
    have sole : ∀ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val → Term.Fits S ⟨toHeader turn, K⟩ →
        K = toCommittee K₀ := fun K e hf =>
      _root_.Consensus.Committee.input_inj (k := 1952) (by rw [← hA.keyLen]; exact hf.2.2.2.2.2) (keys_len K₀) hf.2.2.2.1
        (by rw [hsz]; exact hF.2.1) (e.trans hin.symm)
    simp only [Rust.branch_some, bind_tc_ok]
    step with is_turn_spec as ⟨b, hb⟩
    split
    case isFalse hbf =>
      simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, Option.mem_def, reduceCtorEq,
        IsEmpty.forall_iff, implies_true, and_true]
      rintro ⟨K, _, hf⟩
      exact hbf (hb.2 hf.1)
    case isTrue hbt =>
    step with committee_digest_spec hA K₀ hF as ⟨a, ha⟩
    step as ⟨s, hs⟩
    step as ⟨s1, hs1⟩
    step with same_spec as ⟨b1, hb1⟩
    have hb1' : b1 = true ↔ (toHeader turn).next = _root_.Consensus.Committee.digest S (toCommittee K₀) := by
      rw [hb1, hs, hs1, Rust.to_slice_val, Rust.to_slice_val, ← ha, ← dig_eq]
      exact eq_comm
    split
    case isFalse hbf =>
      simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, Option.mem_def, reduceCtorEq,
        IsEmpty.forall_iff, implies_true, and_true]
      rintro ⟨K, e, hf⟩
      have hn := hf.2.1
      rw [sole K e hf] at hn
      exact hbf (hb1'.2 hn)
    case isTrue hbt1 =>
    have hfit : Term.Fits S ⟨toHeader turn, toCommittee K₀⟩ :=
      ⟨hb.1 hbt, hb1'.1 hbt1, by rw [Term.size, hsz]; exact hF.1, by rw [Term.size, hsz]; exact hF.2.1,
        by rw [ids_eq]; exact hF.2.2, by rw [hA.keyLen]; exact keys_len K₀⟩
    simp only [WP.spec_ok, Option.isSome_some, true_iff, Option.mem_def, Option.some.injEq]
    exact ⟨⟨_, hin, hfit⟩, fun K e => e ▸ ⟨hF, hin, hfit⟩⟩

@[step] theorem client_start_spec (hA : Agrees S) (L : Std.U64) (h : header.Header) (input : Slice Std.U8) :
    client.Client.start L h input ⦃ r =>
      (r.isSome ↔ 2 ≤ L.val ∧ ∃ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val ∧ Term.Fits S ⟨toHeader h, K⟩) ∧
      ∀ c ∈ r, ∃ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val ∧ InTerm S c L.val ⟨toHeader h, K⟩ h.height.val ⦄ := by
  unfold client.Client.start
  split
  case isTrue hL =>
    simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, Option.mem_def, reduceCtorEq,
      IsEmpty.forall_iff, implies_true, and_true]
    rintro ⟨h2, _⟩
    scalar_tac
  case isFalse hL =>
  have hL2 : 2 ≤ L.val := by scalar_tac
  step with named_spec hA as ⟨o, ho, hK⟩
  cases o with
  | none =>
    have hno := fun h => Bool.false_ne_true (ho.2 h)
    simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, WP.spec_ok, Option.isSome_none, Bool.false_eq_true,
      false_iff, Option.mem_def, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true]
    exact fun h => hno h.2
  | some K₀ =>
    obtain ⟨hF, hin, hfit⟩ := hK K₀ rfl
    simp only [Rust.branch_some, bind_tc_ok]
    step with header_digest_spec hA h as ⟨a, ha⟩
    refine ⟨by simpa using ⟨hL2, _, hin, hfit⟩, ?_⟩
    intro c hc
    simp only [Option.mem_def, Option.some.injEq] at hc
    subst hc
    exact ⟨_, hin, rfl, hL2, rfl, ha, rfl, hF, hfit⟩

omit [chain_core.Ext] in
theorem getters_spec (c : client.Client) (L : ℕ) (T : Term) (top : ℕ) (hc : InTerm S c L T top) :
    client.Client.impl.height c ⦃ x => x.val = top ⦄ ∧ client.Client.impl.domain c ⦃ d => dig d = T.domain S ⦄ ∧
    client.Client.impl.committee c ⦃ K => toCommittee K = T.seats ⦄ := by
  simp only [client.Client.impl.height, client.Client.impl.domain, client.Client.impl.committee, WP.spec_ok]
  exact ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩

@[step] theorem finalized_spec (hA : Agrees S) (c : client.Client) (L : ℕ) (T : Term) (top : ℕ) (h : header.Header)
    (v u : Std.U64) (l : Slice Std.U8) (hc : InTerm S c L T top) :
    client.Client.finalized c h v u l ⦃ b => b = true ↔ Finalizes S L T (toHeader h) (num v) (num u) (Rust.bytes l.val) ⦄ := by
  obtain ⟨hlen, hL, _, hdom, hseats, hF, _⟩ := hc
  have := Rust.usize_big
  unfold client.Client.finalized
  step with epoch_spec c.length h.height (by omega) as ⟨i, hi⟩
  step with header_digest_spec hA h as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step with Rust.to_vec_spec as ⟨p, hp⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step with same_spec as ⟨b, hb⟩
  have hb' : b = true ↔ (toHeader h).domain = T.domain S := by
    rw [hb, hs1, hs2, Rust.to_slice_val, Rust.to_slice_val, ← hdom, ← dig_eq]; rfl
  split
  case isFalse hbf =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun hf => hbf (hb'.2 hf.1)
  case isTrue hbt =>
  have hpa : p.val = a.val := by rw [hp, hs, Rust.to_slice_val]
  have hpl : payloadLength (.Finalize ⟨i, v, u, p⟩) = 48 := by simp [payloadLength, hpa]
  step with body_spec (.Finalize ⟨i, v, u, p⟩) (by omega) as ⟨y, hy⟩
  step with committee_size_spec as ⟨n, hn⟩
  have hnT : n.val = T.size := by rw [hn, hseats]
  have hn1 : 1 ≤ n.val := by rw [hn, size_eq]; exact hF.1
  step with quorum_spec n hn1 as ⟨q, hq⟩
  have hyl : (alloc.vec.Vec.deref y).val.length + 65 ≤ Usize.max := by
    have h1 := body_length (.Finalize ⟨i, v, u, p⟩)
    rw [← hy, Rust.bytes_length, hpl] at h1
    rw [Rust.deref_val]; omega
  have hsub : toSubject (.Finalize ⟨i, v, u, p⟩) =
      .finalize ⟨.ofNat _ (epochOf L (toHeader h).height), num v, num u, (digest S (toHeader h)).1⟩ := by
    have e : epochOf L (toHeader h).height = i.val := by rw [hi, hlen]; rfl
    simp only [toSubject, toProposal, e, num_ofNat, hpa, ← ha, dig_val]
  apply spec_mono (list_check_spec hA c.committee c.domain _ q l hF hyl)
  rintro r ⟨_, hr⟩
  rw [hr T _ hseats hdom (by rw [Rust.deref_val, hy, hsub]), hq, hnT]
  exact ⟨fun hx => ⟨hb'.1 hbt, hx⟩, fun hx => hx.2⟩

@[step] theorem attested_spec (hA : Agrees S) (c : client.Client) (L : ℕ) (T : Term) (top : ℕ) (h : header.Header)
    (count : Std.Usize) (l : Slice Std.U8) (hc : InTerm S c L T top) :
    client.Client.attested c h count l ⦃ b => b = true ↔ Attests S T (toHeader h) count.val (Rust.bytes l.val) ⦄ := by
  obtain ⟨hlen, hL, _, hdom, hseats, hF, _⟩ := hc
  have := Rust.usize_big
  unfold client.Client.attested
  step with committee_size_spec as ⟨n, hn⟩
  have hnT : n.val = T.size := by rw [hn, hseats]
  have hn1 : 1 ≤ n.val := by rw [hn, size_eq]; exact hF.1
  step with faults_spec n hn1 as ⟨f, hf⟩
  rw [hnT] at hf
  split
  case isFalse h1 =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro hx
    have := hx.1
    scalar_tac
  case isTrue h1 =>
  have h1' : faults T.size < count.val := by scalar_tac
  step with quorum_spec n hn1 as ⟨q, hq⟩
  rw [hnT] at hq
  split
  case isFalse h2 =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro hx
    have := hx.2.1
    scalar_tac
  case isTrue h2 =>
  have h2' : count.val ≤ quorum T.size := by scalar_tac
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  step with same_spec as ⟨b, hb⟩
  have hb' : b = true ↔ (toHeader h).domain = T.domain S := by
    rw [hb, hs, hs1, Rust.to_slice_val, Rust.to_slice_val, ← hdom, ← dig_eq]; rfl
  split
  case isFalse hbf =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun hx => hbf (hb'.2 hx.2.2.1)
  case isTrue hbt =>
  step with header_digest_spec hA h as ⟨a, ha⟩
  step as ⟨s2, hs2⟩
  have hsa : s2.val = a.val := by rw [hs2, Rust.to_slice_val]
  have hsl : s2.val.length = 48 := by simp [hsa]
  step with attestation_spec h.height s2 (by omega) as ⟨y, hy⟩
  have hyl : (alloc.vec.Vec.deref y).val.length + 65 ≤ Usize.max := by
    have h1 := congrArg List.length hy
    simp only [Subject.body, Rust.bytes_length, List.length_append, List.length_cons, _root_.Consensus.length_be, hsl] at h1
    rw [Rust.deref_val]; omega
  apply spec_mono (list_check_spec hA c.committee c.domain _ count l hF hyl)
  rintro r ⟨_, hr⟩
  rw [hr T (.attest (toHeader h).height (digest S (toHeader h)).1) hseats hdom
    (by rw [Rust.deref_val, hy, hsa, ← ha, dig_val]; rfl)]
  exact ⟨fun hx => ⟨h1', h2', hb'.1 hbt, hx⟩, fun hx => hx.2.2.2⟩

@[step] theorem climb_spec (c : client.Client) (h : header.Header) : client.Client.climb c h ⦃ r =>
    (r.1 = true ↔ c.height.val < h.height.val ∧ ¬ (toHeader h).IsTurn) ∧
    r.2 = if r.1 then { c with height := h.height } else c ⦄ := by
  unfold client.Client.climb
  split
  case isTrue h1 =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, if_false, and_true]
    rintro ⟨h2, _⟩
    scalar_tac
  case isFalse h1 =>
  have h1' : c.height.val < h.height.val := by scalar_tac
  step with is_turn_spec as ⟨b, hb⟩
  split
  case isTrue hbt =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, if_false, and_true]
    exact fun hx => hx.2 (hb.1 hbt)
  case isFalse hbf =>
    simp only [WP.spec_ok, true_iff, if_true, and_true]
    exact ⟨h1', fun hx => hbf (hb.2 hx)⟩

omit [chain_core.Ext] in
/-- After a check P has passed, climb gives the reply and the client of a step. -/
private theorem climbed {c : client.Client} {L : ℕ} {T : Term} {top : ℕ} {h : header.Header} {P : Prop}
    (hc : InTerm S c L T top) (hP : P) {r : Bool × client.Client}
    (hr : (r.1 = true ↔ c.height.val < h.height.val ∧ ¬ (toHeader h).IsTurn) ∧
      r.2 = if r.1 then { c with height := h.height } else c) :
    (r.1 = true ↔ P ∧ top < h.height.val ∧ ¬ (toHeader h).IsTurn) ∧
      InTerm S r.2 L T (if r.1 then h.height.val else top) := by
  obtain ⟨h1, h2⟩ := hr
  refine ⟨by rw [h1, hc.2.2.1]; exact ⟨fun x => ⟨hP, x⟩, fun x => x.2⟩, ?_⟩
  rw [h2]
  split
  · exact ⟨hc.1, hc.2.1, rfl, hc.2.2.2⟩
  · exact hc

@[step] theorem step_spec (hA : Agrees S) (c : client.Client) (L : ℕ) (T : Term) (top : ℕ) (h : header.Header)
    (v u : Std.U64) (l : Slice Std.U8) (hc : InTerm S c L T top) : client.Client.step c h v u l ⦃ r =>
    (r.1 = true ↔ Finalizes S L T (toHeader h) (num v) (num u) (Rust.bytes l.val) ∧ top < h.height.val ∧
      ¬ (toHeader h).IsTurn) ∧ InTerm S r.2 L T (if r.1 then h.height.val else top) ⦄ := by
  unfold client.Client.step
  step with finalized_spec hA c L T top h v u l hc as ⟨b, hb⟩
  split
  case isTrue hbt => exact spec_mono (climb_spec c h) fun r hr => climbed hc (hb.1 hbt) hr
  case isFalse hbf =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, if_false]
    exact ⟨fun hx => hbf (hb.2 hx.1), hc⟩

@[step] theorem step_attested_spec (hA : Agrees S) (c : client.Client) (L : ℕ) (T : Term) (top : ℕ) (h : header.Header)
    (count : Std.Usize) (l : Slice Std.U8) (hc : InTerm S c L T top) : client.Client.step_attested c h count l ⦃ r =>
    (r.1 = true ↔ Attests S T (toHeader h) count.val (Rust.bytes l.val) ∧ top < h.height.val ∧ ¬ (toHeader h).IsTurn) ∧
    InTerm S r.2 L T (if r.1 then h.height.val else top) ⦄ := by
  unfold client.Client.step_attested
  step with attested_spec hA c L T top h count l hc as ⟨b, hb⟩
  split
  case isTrue hbt => exact spec_mono (climb_spec c h) fun r hr => climbed hc (hb.1 hbt) hr
  case isFalse hbf =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, if_false]
    exact ⟨fun hx => hbf (hb.2 hx.1), hc⟩

@[step] theorem turn_spec (hA : Agrees S) (c : client.Client) (L : ℕ) (T : Term) (top : ℕ) (h : header.Header)
    (l input : Slice Std.U8) (hc : InTerm S c L T top) : client.Client.turn c h l input ⦃ r =>
    (r.1 = true ↔ Attests S T (toHeader h) (quorum T.size) (Rust.bytes l.val) ∧
      ∃ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val ∧ Term.Fits S ⟨toHeader h, K⟩) ∧
    (r.1 = true → ∃ K : _root_.Consensus.Committee, K.input = Rust.bytes input.val ∧
      InTerm S r.2 L ⟨toHeader h, K⟩ h.height.val) ∧ (r.1 = false → r.2 = c) ⦄ := by
  unfold client.Client.turn
  step with committee_size_spec as ⟨n, hn⟩
  have hnT : n.val = T.size := by rw [hn, hc.2.2.2.2.1]
  have hn1 : 1 ≤ n.val := by rw [hn, size_eq]; exact hc.2.2.2.2.2.1.1
  step with quorum_spec n hn1 as ⟨q, hq⟩
  step with attested_spec hA c L T top h q l hc as ⟨b, hb⟩
  rw [hq, hnT] at hb
  split
  case isFalse hbf =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, IsEmpty.forall_iff, implies_true, and_true]
    exact fun hx => hbf (hb.2 hx.1)
  case isTrue hbt =>
  step with named_spec hA h input as ⟨o, ho, hK⟩
  cases o with
  | none =>
    have hno := fun h => Bool.false_ne_true (ho.2 h)
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, IsEmpty.forall_iff, implies_true, and_true]
    exact fun hx => hno hx.2
  | some K₀ =>
    obtain ⟨hF, hin, hfit⟩ := hK K₀ rfl
    simp only []
    step with header_digest_spec hA h as ⟨a, ha⟩
    exact ⟨⟨fun _ => ⟨hb.1 hbt, _, hin, hfit⟩, fun _ => trivial⟩,
      fun _ => ⟨_, hin, hc.1, hc.2.1, rfl, ha, rfl, hF, hfit⟩, fun hx => absurd hx (by simp)⟩

theorem clients (hA : Agrees S) : Clients S :=
  ⟨client_start_spec hA, getters_spec, finalized_spec hA, attested_spec hA, step_spec hA, step_attested_spec hA,
    turn_spec hA⟩

end Refine.Chain
