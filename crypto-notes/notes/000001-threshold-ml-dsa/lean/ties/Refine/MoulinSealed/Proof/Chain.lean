import Refine.MoulinSealed.Proof.ChainOpen
import Refine.MoulinSealed.Proof.ChainWrap
import Refine.MoulinSealed.Proof.ChainTurns
import Refine.MoulinSealed.Proof.ChainSpares
/-! # The coordinator's side meets its claims -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {R : Reading G} {g : group.Group} {olds news : List (Party G)} {ms : Heard} {w : Party G → Option Bytes}

theorem Lists.all (h : Lists R g olds news) : (do let n ← g.size; group.span 0#usize n) ⦃ r => At (olds ++ news) r.val (olds ++ news) ∧ nats r.val = List.range (olds ++ news).length ⦄ :=
  spec_bind h.grouped.size_spec fun n hn => spec_mono (span_spec _ _ (by simp)) fun r e =>
    ⟨by simpa [At] using places_from (L := olds ++ news) (a := 0) (by rw [e, hn]; rfl), by rw [e, hn, List.range_eq_range']; rfl⟩
theorem senders_spec (h : Lists R g olds news) (n : Usize) : sealed.taggers g n ⦃ r => At (olds ++ news) r.val (senders g n.val olds news) ⦄ := by
  obtain ⟨a, b, c⟩ := h.grouped.lengths
  unfold sealed.taggers senders
  simp only [kind_eq, bind_tc_ok, decide_eq_true_eq]
  split
  · next k =>
    split
    · rw [if_pos ⟨k, by scalar_tac⟩]
      unfold group.Group.news
      refine spec_bind h.grouped.size_spec fun n hn => spec_mono (span_spec _ _ (by simp at hn; scalar_tac)) fun r e => ?_
      rw [At, places_from (a := olds.length) (by rw [e, hn]; simp [a]), List.drop_left]
    · rw [if_neg fun u => by scalar_tac]; exact spec_mono h.all fun _ x => x.1
  · next k => rw [if_neg fun u => k u.1]; exact spec_mono h.all fun _ x => x.1
theorem opens_claim (wide : Usize.max = 2 ^ 64 - 1) (c : sealed.chain.Chain) (set last : Slice _) {e} (h : Lists R g olds news) (hw : Hears (olds ++ news) ms w) (hl : Marks (olds ++ news) last e)
    (ne : senders g c.round.val olds news ≠ []) :
    c.open (X := R.X.ext) g set last ms ⦃ r => Gives (olds ++ news) r (opening R .view (digest c.view) (nats set.val) (senders g c.round.val olds news) e w) ⦄ := by
  have nL : (olds ++ news).Nodup := h.rising.imp ne_of_lt
  have few := h.few
  unfold sealed.chain.Chain.open
  refine spec_bind (senders_spec h c.round) fun v hv => open_spec wide h hw (by simpa using hv) ?_ ?_ ne set hl label_view_stream _ <;> unfold senders <;> split
  exacts [nL.of_append_right, nL, by simp at few; omega, few]
theorem failed_claim (wide : Usize.max = 2 ^ 64 - 1) (c : sealed.chain.Chain) (session) (h : Lists R g olds news) (hw : Hears (olds ++ news) ms w) (ne : olds ++ news ≠ []) (on : c.on = true) :
    c.open_failed (X := R.X.ext) g session ms ⦃ r => match opening R .failed (digest session) (olds.map G.point) (olds ++ news) (olds ++ news).toFinset w with
      | .found x => ∃ f, r = .Err f ∧ FoundIs f x | .hand _ => False | .opened m _ => ∃ v, r = .Ok v ∧ Shows (olds ++ news) v m ⦄ := by
  unfold sealed.chain.Chain.open_failed
  rw [if_pos on]
  refine spec_bind h.grouped.size_spec fun n hn => spec_bind (span_spec _ _ (by simp)) fun v ev => ?_
  have a : At (olds ++ news) v.val (olds ++ news) := by simpa [At] using places_from (L := olds ++ news) (a := 0) (by rw [ev, hn]; rfl)
  have b : nats v.val = List.range (olds ++ news).length := by rw [ev, hn, List.range_eq_range']; rfl
  refine spec_bind (open_spec (e := (olds ++ news).toFinset) (last := v.deref) wide h hw (by simpa using a) (h.rising.imp ne_of_lt) h.few ne _
    (fun p j e => by simpa [b, -List.length_append, (List.getElem?_eq_some_iff.1 e).1] using List.mem_of_getElem? e) label_failed_stream session) fun r hr => ?_
  rw [deref_val, h.old] at hr
  have never (x) : opening R .failed (digest session) (olds.map G.point) (olds ++ news) (olds ++ news).toFinset w ≠ .hand x := by
    unfold opening
    dsimp only
    split_ifs with c1 c2 c3 <;> [nofun; nofun; skip; nofun]
    obtain ⟨j, a, s⟩ := c3
    exact absurd (List.mem_toFinset.2 a) (shut_stays (not_not.1 c2) j a s)
  generalize opening R .failed (digest session) (olds.map G.point) (olds ++ news) (olds ++ news).toFinset w = o at hr never
  cases o with
  | found x => obtain ⟨f, rfl, hf⟩ := hr; exact (spec_ok _).2 ⟨f, rfl, hf⟩
  | hand x => exact absurd rfl (never x)
  | opened m s => obtain ⟨o, rfl, ho, -⟩ := hr; exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem keying_claim' (wide : Usize.max = 2 ^ 64 - 1) (c : sealed.chain.Chain) (h : Lists R g olds news) (hw : Hears (olds ++ news) ms w) (ne : senders g c.round.val olds news ≠ []) :
    c.open_keying (X := R.X.ext) g ms ⦃ r => match opening R .view (digest c.view) [] (senders g c.round.val olds news) (if news ≠ [] ∧ c.round.val = 6 then olds.toFinset else ∅) w with
      | .opened m sums => ∃ o, r = .Ok o ∧ Shows (olds ++ news) o.messages m ∧ owned o.sums.val = (olds ++ news).map sums | _ => r = .Err .Missing ⦄ := by
  obtain ⟨a, b, d⟩ := h.grouped.lengths
  have nL : (olds ++ news).Nodup := h.rising.imp ne_of_lt
  have pos : g.new > 0#usize ↔ news ≠ [] := by rw [← List.length_pos_iff, ← h.new.1]; rfl
  unfold sealed.chain.Chain.open_keying
  refine spec_bind (Pₘ := fun x : sealed.chain.Chain × alloc.vec.Vec Usize => x.1 = c ∧ Marks (olds ++ news) x.2.deref (if news ≠ [] ∧ c.round.val = 6 then olds.toFinset else ∅)) ?_ ?_
  · split
    · next k =>
      split
      · next u =>
        unfold group.Group.olds
        refine spec_bind (span_spec _ _ (by simp)) fun v e => (spec_ok _).2 ⟨rfl, fun p j ej => ?_⟩
        rw [if_pos ⟨pos.1 k, by simp [u]⟩, deref_val, e, List.mem_toFinset]
        simp only [List.mem_range'_1, alloc.vec.Vec.len_val, alloc.vec.Vec.length, a]
        by_cases c : p < olds.length
        · rw [List.getElem?_append_left c] at ej; simpa [c] using List.mem_of_getElem? ej
        · rw [List.getElem?_append_right (not_lt.1 c)] at ej
          simpa [c] using fun x => List.disjoint_of_nodup_append nL x (List.mem_of_getElem? ej)
      · next u => rw [bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, fun p j _ => by rw [if_neg fun x => u (UScalar.eq_of_val_eq (by simpa using x.2))]; simp [nats]⟩
    · next k => exact (spec_ok _).2 ⟨rfl, fun p j _ => by rw [if_neg fun x => k (pos.2 x.1)]; simp [nats]⟩
  · rintro ⟨c', v⟩ ⟨rfl, hv⟩
    simp only [uncurry_apply_pair, Std.lift, bind_tc_ok]
    refine spec_bind (opens_claim wide c' _ _ h hw hv ne) fun r hr => ?_
    rw [show nats (Std.Array.empty U8).to_slice.val = [] by simp [nats, Std.Array.empty]] at hr
    generalize opening R .view _ _ _ _ w = o at hr ⊢
    cases o <;> obtain ⟨f, rfl, hf⟩ := hr <;> [exact (spec_ok _).2 rfl; exact (spec_ok _).2 rfl; exact (spec_ok _).2 ⟨_, rfl, hf⟩]
variable (R) in
theorem chain_claim (hw : System.Platform.numBits = 64) : ChainClaim R :=
  have wide : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, hw]
  ⟨veil_eq, fun c _ _ _ set last _ _ _ => opens_claim wide c set last, fun c _ _ _ session _ _ => failed_claim wide c session, fun c _ _ _ _ _ => keying_claim' wide c,
    wrap_claim R hw, off_claim R, fun _ _ _ set hand _ _ _ h a => answers_spec wide h a set hand, leaving_claim R, batch_claim' R, identify_claim R, keys_claim R,
    last_claim R, starts_claim R, honest_claim R, passes_claim R, spares_claim R, meets_claim R hw⟩
end Refine.MoulinSealed
