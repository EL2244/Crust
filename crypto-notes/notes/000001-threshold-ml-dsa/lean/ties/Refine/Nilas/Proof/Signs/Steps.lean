import Refine.Nilas.Proof.Signs.Outputs
/-! # The steps of honest parties with their draws, and the replies of a signer set of any size -/
noncomputable section
namespace Refine.Nilas.Signs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Refine.Nilas.Witness

/-! ## Values for each party -/
theorem pick_all {ι α : Type} {l : List ι} {Q : ι → α → Prop} (hne : l ≠ []) (h : ∀ i ∈ l, ∃ v, Q i v) :
    ∃ f : ι → α, ∀ i ∈ l, Q i (f i) := by
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
  have : Nonempty α := ⟨(h j hj).choose⟩
  choose! f hf using h
  exact ⟨f, hf⟩
/-- A place as a byte. -/
abbrev up (n : ℕ) : U8 := unbyte (.ofNat 256 n)
@[simp] theorem up_val (i : U8) : up i.val = i := by
  rw [up, show Fin.ofNat 256 i.val = byte i from Fin.ext (Nat.mod_eq_of_lt (byte i).isLt), unbyte_byte]
theorem all_nats {l : List U8} {Q : ℕ → Prop} (h : ∀ i ∈ l, Q i.val) : ∀ n ∈ nats l, Q n := fun n hn => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn; exact h i hi
theorem mem_nats {l : List U8} {i : U8} (h : i ∈ l) : i.val ∈ nats l := List.mem_map_of_mem h

variable {S : Slice U8} {v : U8 → alloc.vec.Vec U8}
theorem replies_sent : replies (sent S v) = S.val.map fun i => bytes (v i).val := by simp [replies, sent]
theorem sent_at {j p : ℕ} {x : Bytes} (h1 : (nats S.val)[j]? = some p) (h2 : (replies (sent S v))[j]? = some x) :
    ∃ i ∈ S.val, p = i.val ∧ x = bytes (v i).val := by
  rw [replies_sent, List.getElem?_map] at h2
  rw [nats, List.getElem?_map] at h1
  obtain ⟨i, e, rfl⟩ := Option.map_eq_some_iff.1 h1
  rw [e] at h2
  exact ⟨i, List.mem_of_getElem? e, rfl, (Option.some.inj h2).symm⟩
theorem firstBad_sent {Q : Bytes → Prop} (h : ∀ i ∈ S.val, Q (bytes (v i).val)) :
    Nilas.firstBad (nats S.val) (replies (sent S v)) (fun _ x => Q x) = none :=
  Nilas.firstBad_none.2 fun _ _ _ h1 h2 => by obtain ⟨i, hi, -, rfl⟩ := sent_at h1 h2; exact h i hi
theorem lengths_sent {n : ℕ} (h : ∀ i ∈ S.val, (bytes (v i).val).length = n) :
    lengthsOf (nats S.val) (replies (sent S v)) n = .ok () := by
  rw [lengthsOf, if_neg (by simp [replies_sent]), firstBad_sent (Q := fun x => x.length = n) h]
theorem map_sent {β : Type} {dec : Bytes → β} {F : ℕ → β} (h : ∀ i ∈ S.val, dec (bytes (v i).val) = F i.val) :
    (replies (sent S v)).map dec = (nats S.val).map F := by
  rw [replies_sent, nats, List.map_map, List.map_map]; exact List.map_congr_left h

/-! ## Steps that keep the hedge -/
variable {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes} {X : nilas.Ext} {grp : list.Group}
variable (hX : Runs X O) (hg : GroupIs O grp P L set)
include hX hg
theorem offer_step (H : Offers O set P L) (i : U8) (seed lasting : Std.Array U8 64#usize) (h1 : 1 ≤ i.val) (h2 : i.val ≤ L.n) {d}
    (hd : d = shareDraw O grp.row (bytes seed.val) (bytes lasting.val) (Rust.fixed 64 grp.list.hash.val) i.val) :
    ∃ x : (party.Offer × alloc.vec.Vec U8) × Nilas.Run Bytes P.b × Dig × Vec 6 Fq,
      @party.Offer.new X grp i seed lasting = ok (.Ok x.1) ∧
      Nilas.Gives (ans O set P.b) (Nilas.offer P (aOf O) 0 L i.val d.1 d.2.1) x.2 ∧ HoldsOffer O set P L x.1.1 x.2.1 ∧
      bytes x.1.2.val = List.ofFn x.2.2.1 ++ bodyBytes x.2.2.2 ∧ Rust.fixed 64 x.1.1.secret.hedge.val = d.2.2 := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp i seed lasting 0 hX hg)
  rw [hg.2.2.2.2.2.2.2.2.1] at hd
  rcases res with ⟨x, reply⟩ | k
  · dsimp only at h
    rw [← hd] at h
    obtain ⟨hh, h⟩ := h
    split at h
    · next ev => exact ⟨((x, reply), _), e, fixed_of_eval _ _ _ ev, h.1, h.2, hh⟩
    · exact h.elim
  · exact absurd ⟨h1, h2⟩ h.2
theorem open_step (H : Opens O set P L) {x r request τ n S ds salt sum op r'} (hx : HoldsOffer O set P L x r)
    (hl : request.val.length + 256 ≤ Usize.max) (h1 : termsOf (bytes request.val) = some (terms τ, n))
    (h2 : openOf P.T ((bytes request.val).drop n) = some (S, ds, salt, sum))
    (hm : Nilas.Gives (ans O set P.b) (Nilas.open P S ds salt sum (terms τ) r) (.ok op, r')) :
    ∃ y : party.Opened × alloc.vec.Vec U8, @party.Offer.open X x grp request τ = ok (.Ok y) ∧ HoldsOpened O set P L y.1 r' ∧
      bytes y.2.val = List.ofFn op ∧ y.1.share.secret.hedge = x.secret.hedge := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp x r request τ hX hg hx hl)
  rw [h1] at h
  dsimp only at h
  rw [if_neg (not_not.2 rfl), h2] at h
  dsimp only at h
  revert h
  rcases ev : eval (ans O set P.b) (Nilas.open P S ds salt sum (terms τ) r) with _ | v
  · exact False.elim
  obtain rfl := eval_eq hm ev
  rcases res with y | k
  · exact fun h => ⟨y, e, h.1, h.2.2, h.2.1⟩
  · exact False.elim
theorem finish_step (H : Finishes O set P L) {x r request ops m r'} (hx : HoldsOpened O set P L x r)
    (h1 : openingsOf P.T (bytes request.val) = some ops)
    (hm : Nilas.Gives (ans O set P.b) (Nilas.finish P (aOf O) ops r) (.ok m, r')) :
    ∃ y : party.Signer × party.Statement, @party.Opened.finish X x grp request = ok (.Ok y) ∧ HoldsSigner O set P L y.1 r' ∧
      Nilas.formatted Nilas.vouchContext (bytes y.2.bytes.val) = m ∧ y.2.party.val = r'.i ∧
      y.1.share.secret.hedge = x.share.secret.hedge := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp x r request hX hg hx)
  rw [h1] at h
  dsimp only at h
  revert h
  rcases ev : eval (ans O set P.b) (Nilas.finish P (aOf O) ops r) with _ | v
  · exact False.elim
  obtain rfl := eval_eq hm ev
  have keep : r'.i = r.i := by
    unfold Nilas.finish at ev
    split at ev
    · simp only [eval_ite, eval_pure, eval_bind] at ev
      split_ifs at ev
      · cases ev
      obtain ⟨got, -, ev⟩ := Option.bind_eq_some_iff.1 ev
      split_ifs at ev <;> cases ev
      rfl
    · cases ev
  rcases res with y | k
  · exact fun h => ⟨y, e, h.1, h.2.2.2, h.2.2.1.trans keep.symm, h.2.1⟩
  · exact False.elim
theorem vouch_step (H : Vouches O set P L) {st : party.Statement} {id rnd} {k : Nilas.KeyState} (hs : Sound O id)
    (hi : setNo id.set = set) (hm : Nilas.formatted Nilas.vouchContext (bytes st.bytes.val) = k.vouchString (ans O set P.b) (aOf O) L)
    (h1 : 1 ≤ st.party.val) (h2 : st.party.val ≤ L.n) (hk : L.key st.party.val = some (bytes id.public.val))
    (signs : (O.sign (setNo id.set) (bytes id.secret.val) (Nilas.formatted Nilas.vouchContext (bytes st.bytes.val))
      (Rust.fixed 32 rnd.val)).isSome) :
    ∃ σ, @party.Statement.vouch X st grp id rnd = ok (.Ok σ) ∧ (bytes σ.val).length = sigLen set ∧
      O.verify set (bytes id.public.val) (k.vouchString (ans O set P.b) (aOf O) L) (bytes σ.val) = true := by
  have eb : bytes st.bytes.val = _ := List.append_cancel_left (List.cons.inj (List.cons.inj hm).2).2
  simp only [Nilas.Vouch.bytes, List.append_assoc] at eb
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp st id rnd hX hg h1 h2 (by
    rw [← bytes_length, eb, List.length_append, List.length_ofFn]; omega))
  obtain ⟨σ, e1⟩ := Option.isSome_iff_exists.1 signs
  have := hs _ _ σ e1
  rw [if_neg (not_not.2 (by rw [eb]; exact fix_append _ _)), if_pos hk, e1] at h
  rw [hi, hm] at this
  rcases res with s | f
  · cases (show bytes s.val = σ from h); exact ⟨s, e, this⟩
  · exact h.elim
theorem answer_step (H : Answers O set P L) {x r o b n u ops z r'} {c : Prop} [Decidable c] {request : Slice U8}
    (hx : HoldsSigner O set P L x r) (ho : r.opened = some o) (hu : r.nonces n = some u)
    (hb : HoldsBound O set P b o.kid x.share.place.val u) (h1 : openingsOf P.T (bytes request.val) = some ops)
    (hm : Nilas.Gives (ans O set P.b) (Nilas.answer P (aOf O) n ops r) (if c then .ok z else .error .budget, r')) :
    ∃ y : core.result.Result (alloc.vec.Vec U8) Abort × party.Signer, @party.Signer.answer X x grp b request = ok (y.1, y.2) ∧
      HoldsSigner O set P L y.2 r' ∧ (c → ∃ v, y.1 = .Ok v) ∧ (¬ c → y.1 = .Err .Budget) ∧
      ∀ v, y.1 = .Ok v → bytes v.val = responseBytes grp.row.z_bits.val z := by
  obtain ⟨⟨res, y⟩, e, -, h⟩ := spec_imp_exists (H X grp x r b n u o request hX hg hx ho hu hb)
  rw [h1] at h
  dsimp only at h
  revert h
  rcases ev : eval (ans O set P.b) (Nilas.answer P (aOf O) n ops r) with _ | v
  · exact False.elim
  obtain rfl := eval_eq hm ev
  by_cases hc : c
  · rw [if_pos hc]
    rcases res with reply | k
    · exact fun h => ⟨(_, y), e, h.1, fun _ => ⟨_, rfl⟩, fun n => absurd hc n, fun _ d => by cases d; exact h.2⟩
    · exact False.elim
  · rw [if_neg hc]
    rcases res with reply | k
    · exact False.elim
    · exact fun h => ⟨(_, y), e, h.2, fun n => absurd n hc, fun _ => (by cases k <;> first | rfl | cases h.1), nofun⟩
theorem certificate_step (H : CoordinatorCertifies O set P L) {x k} (hx : HoldsKey O set P L x k) (hS : k.S = nats S.val)
    (h : ∀ i ∈ S.val, (bytes (v i).val).length = sigLen set ∧ ∃ key, L.key i.val = some key ∧
      O.verify set key (k.vouchString (ans O set P.b) (aOf O) L) (bytes (v i).val) = true) :
    ∃ c, @coordinator.Key.certificate X x grp (sent S v) = ok (.Ok c) := by
  obtain ⟨res, e, p⟩ := spec_imp_exists (H X grp x k (sent S v) hX hg hx)
  have good : Nilas.firstBad k.S (replies (sent S v)) (fun j σ => ∃ key, (k.S[j]? >>= L.key) = some key ∧
      O.verify set key (k.vouchString (ans O set P.b) (aOf O) L) σ = true) = none := by
    refine Nilas.firstBad_none.2 fun j p x h1 h2 => ?_
    rw [h1]
    obtain ⟨i, hi, rfl, rfl⟩ := sent_at (hS ▸ h1) h2
    exact (h i hi).2
  rw [Nilas.KeyState.vouchString] at good
  rw [← sigLen, show lengthsOf k.S _ _ = _ from hS ▸ lengths_sent fun i hi => (h i hi).1] at p
  dsimp only at p
  rw [Nilas.KeyState.certificate, if_neg (by simp [hS, replies_sent])] at p
  dsimp only at p
  rw [good] at p
  obtain ⟨c, rfl, -⟩ := p
  exact ⟨c, e⟩
end Refine.Nilas.Signs
