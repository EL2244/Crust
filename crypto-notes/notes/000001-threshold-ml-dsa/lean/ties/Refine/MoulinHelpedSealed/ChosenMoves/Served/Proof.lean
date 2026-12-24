import Refine.MoulinHelpedSealed.ChosenMoves.Served.Statement
import Refine.MoulinHelpedSealed.ChosenMoves.Served.Calls
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Roles
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.UsingFiles
import Refine.MoulinHelped.Proof.Prepare.Claim
/-! # The calls on key files serve at each seat, and follow the model in six rounds -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Refine.Helped Refine.Helped.Sign Aeneas.Std.WP
variable {G : Setup} {X : Helped.Tables} {b : moulin_helped.deposit.Ready} {share : committee.Share} {request numbers old : Slice U8}

/-- The request in the form of the proofs. -/
theorem Asks.form (hG : Laid G) (hw : System.Platform.numBits = 64) {view key y k} (hs : SharedIs (G := G) X share.public view key y)
    (ho : old.val.length < 2 ^ 60) (a : Asks X b share request numbers old k) :
    bytes request.val = encode [bytes b.batch.ch.session.val, counted (nats numbers.val), 255 :: List.ofFn (X.hashOf "holds" [reportOf X y view key (bytes old.val)]), [k]] := by
  obtain ⟨v, m, ev, em, e⟩ := a
  obtain ⟨_, ev', hv⟩ := spec_imp_exists (report_spec (X := X) hG hw hs old ho)
  cases Result.ok_injective (ev'.symm.trans ev)
  obtain ⟨_, em', hm⟩ := spec_imp_exists (message_spec (X := X) v.deref)
  cases Result.ok_injective (em'.symm.trans em)
  rw [deref_val, hv] at hm
  rw [e, hm, fileRequest, counted_nats, bytes_length]
theorem by_file_role (signer : Bool) (e : b.batch.ch.among b.signers.deref = .ok signer) :
    longFile X signer b request share old = moulin_helped.long_file.Ready.own_long (X := X.ext) b request share old := by
  cases signer <;> simp only [longFile, Bool.false_eq_true, if_false, if_true, moulin_helped.long_file.Ready.sign_own_file_long,
    moulin_helped.long_file.Ready.help_own_file_long, e, bind_tc_ok, not_false_eq_true, decide_true, req_true, Sign.try_ok]
theorem follows_long : Follows := fun hw G X hG hK => by
  refine ⟨Short.Ready, _, _, _, Short.online X, fun share j key y x hs => ?_, fun b H keep p share y x request numbers old l h hs fit short a => ?_⟩
  · obtain ⟨⟨At, u, v, -⟩, -⟩ := batch_body X hG hK hw share j key y x hs
    exact ⟨At, u, v⟩
  obtain ⟨c, ec, hc⟩ := Short.wraps.among h
  rw [show decide (H.l.party ∈ H.l.task.signers) = c from Bool.eq_iff_iff.2 (by rw [hc]; simp), by_file_role c ec]
  obtain ⟨pub, Gd, h, -, back⟩ := Short.wraps _ _ _ _ h
  obtain ⟨lr, ln, ho⟩ : request.val.length < 2 ^ 60 ∧ numbers.val.length < 2 ^ 60 ∧ old.val.length < 2 ^ 60 := by simpa using short
  have ask := a.form hG hw hs.shared ho
  have hr : (bytes request.val).length < 2 ^ 60 := by rwa [bytes_length]
  refine spec_mono (file_long hG h hs fit.1 (by have m : b.batch.ch.me.val = Helped.placeOf H.l.task H.l.party := h.batch.ch.me.trans (if_neg nofun); rw [← m]; exact fit.2.1) fit.2.2.1 fit.2.2.2 request numbers old ho ln lr ask) ?_
  rintro ⟨r, b'⟩ ⟨yes, no⟩
  rw [h.batch.toLoaded.rid] at ask
  generalize (255 :: List.ofFn (X.hashOf "holds" [reportOf X y x.view p.key (bytes old.val)]) : Bytes) = m at *
  by_cases f : Free p (nats numbers.val)
  · have a : Admits H p (bytes request.val) m 2 (nats numbers.val) := ⟨ask, f⟩
    obtain ⟨s, v, e1, e2, e3, e4, e5⟩ := yes f
    dsimp only at e1 e3 e4 ⊢
    rw [online_next a (a.asked h.batch) hr h.batch.toLoaded.old, e1]
    refine ⟨⟨s, v, rfl, by rw [Here.message_getD, e2]; rfl, _, _, _, _, _, _, _, h.batch.past, e5, rfl⟩, ?_⟩
    rw [if_pos rfl, show spent p (bytes request.val) = less p (nats numbers.val) by
      simp only [spent, a.decode hr, less]
      rw [show ((some [H.l.sid, counted (nats numbers.val), m, [2]]).getD []).getD 1 [] = counted (nats numbers.val) from rfl, counted_back _ (a.asked h.batch).low]]
    exact back _ _ e3 e4
  · have dc : decodeParts (bytes request.val) = some [H.l.sid, counted (nats numbers.val), m, [2]] := by rw [ask]; exact Code.decodeParts_encode (ask ▸ by omega)
    rw [online_refused (m := m) (k := 2) (by rw [dc]; rfl) (by rw [dc]; rfl) fun ts a => f ?_, no f]
    · exact ⟨⟨_, rfl, rfl⟩, rfl⟩
    have e := (a.decode hr).symm.trans dc
    simp only [Option.some.injEq, List.cons.injEq, true_and, and_true] at e
    have := congrArg (fun z : Bytes => z.tail.map (·.val)) e
    rw [counted_back ts (a.asked h.batch).low, counted_nats] at this
    obtain rfl : ts = nats numbers.val := this.trans (by simp [nats, bytes])
    exact a.2
/-- At each seat that the mirror of the proof relates to the game on bytes, the calls on key files begin on a request that fits. -/
theorem seated_serves (M : Machine G) (w : Wallet G) (At Mv) (e : MoulinHelpedSealed.Seat G) (a) (h : M.Seated w At Mv (.using e (some share)) a) (phases)
    (hs : e.stands = .ready b phases) (live : b.dropped = false) (short : ∀ u ∈ [request, numbers, old], u.val.length < 2 ^ 60) (left : Left b numbers) : letI := M.X.ext
    (M.i ∈ e.t.signers → Asks M.X b share request numbers old 1 → Begins (moulin_helped.deposit.Ready.sign_own_file b request share old)) ∧
    (Asks M.X b share request numbers old 2 → Begins (longFile M.X (M.i ∈ e.t.signers) b request share old)) := by
  obtain ⟨lr, ln, ho⟩ : request.val.length < 2 ^ 60 ∧ numbers.val.length < 2 ^ 60 ∧ old.val.length < 2 ^ 60 := by simpa using short
  obtain ⟨d, -⟩ | ⟨S, key, K, nm, z, ht, -, -, -, g, v, ⟨_, ⟨⟩, hx⟩, -, -, -, -, pn⟩ := h
  · rw [hs] at d; cases d
  have hr := v.2.2.2
  rw [hs] at hr pn
  obtain ⟨H, c, pl, h, -⟩ | ⟨-, gone⟩ := hr
  swap; · rw [gone.1] at live; cases live
  obtain ⟨cc, ecc, hcc⟩ := Short.wraps.among h.code
  have role : M.i ∈ e.t.signers ↔ H.l.party ∈ H.l.task.signers := by rw [h.party.2, h.task.2, Online.after_signers, v.1]; simp [Machine.under]
  obtain ⟨pub, rd, sn⟩ := h.code
  obtain ⟨S₁, K₁, ea⟩ : ∃ S₁ K₁, a.proc.t.afterCommit = .batch S₁ key K₁ := by rw [ht]; rcases K with ⟨_, _ | _, _, _⟩ <;> exact ⟨_, _, rfl⟩
  obtain ⟨S₂, K₂, Z, eH⟩ := rd.batch.task
  obtain rfl : key = pl.key := by have := ea.symm.trans (h.task.2.symm.trans eH); cases this; rfl
  have free : Free pl (nats numbers.val) := ⟨by simpa [nats] using left.1, left.2.1, fun τ u c => by
    obtain ⟨x, ex⟩ := left.2.2 τ u
    obtain ⟨lt, ex⟩ := List.getElem?_eq_some_iff.1 ex
    have := rd.batch.attempts τ lt
    rw [ex, c] at this; cases this⟩
  have member : H.l.party ∈ H.l.task.parties := rd.batch.toLoaded.old
  have holder {j} (m : j ∈ H.l.task.parties) : j ∈ a.proc.t.holders := by rw [← Online.after_parties, ← h.task.2]; exact m
  have hi := Online.home_of g h (h.party.2 ▸ member)
  have pe : H.l.party = M.i := h.party.2
  let F := M.under w z a.ring nm [(M.i, pl.key, a.share)]
  have hx' : ShareIs M.X share H.l.party pl.key F.N.committee (record F.N M.i F.store pl.key a.share) := by rw [pe]; exact hx
  have keys (j) (m : j ∈ H.l.task.parties) (n : j ≠ H.l.party) : H.keys j = (record F.N M.i F.store pl.key a.share).keys (G.point j) := by
    rw [h.party.2] at n
    rw [h.keys j (holder m) n, show M.i = F.i from rfl, Fixed.record_key g hi (Online.home_of g h m), Fixed.listedKey, if_neg n]; rfl
  refine ⟨fun mi ask => ?_, fun ask => ?_⟩
  · rw [if_pos (role.1 mi)] at sn
    obtain ⟨⟨res, b'⟩, e₃, r₃⟩ := spec_imp_exists (file_sign (X := M.X) g.suits.laid rd sn.1 sn.2 (share := share) hx' keys (h.party.2 ▸ h.mine)
      (by rw [pe]; exact if_pos rfl) ⟨congrArg Prod.fst pn, congrArg Prod.snd pn⟩ request numbers old ho ln lr (ask.form g.suits.laid g.suits.wide hx'.shared ho))
    obtain ⟨s, u, rfl, -⟩ := r₃.1 free
    exact ⟨_, _, e₃⟩
  · rw [show decide (M.i ∈ e.t.signers) = cc from Bool.eq_iff_iff.2 (by rw [hcc, ← role]; simp), by_file_role cc ecc]
    obtain ⟨⟨res, b'⟩, e₃, r₃⟩ := spec_imp_exists (file_long (X := M.X) g.suits.laid rd (share := share) hx' keys (rd.batch.ch.own rfl (h.party.2 ▸ h.mine))
      (by rw [pe]; exact if_pos rfl) ⟨congrArg Prod.fst pn, congrArg Prod.snd pn⟩ request numbers old ho ln lr (ask.form g.suits.laid g.suits.wide hx'.shared ho))
    obtain ⟨s, u, rfl, -⟩ := r₃.1 free
    exact ⟨_, _, e₃⟩
theorem serves_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : Serves := fun G α X e e' seed hedge spare A hT => by
  intro pk state
  let u : (z : Spare G) → Spare.Ans G z := fun | .inl x => e x | .inr x => e' x
  obtain ⟨At, Mv, l₁, l₂, all⟩ := parts_at us mk mv hT u seed hedge spare
  rw [Keys.outer_avg, Keys.outer_avg, lift_eq, show spared X e e' = tab X u from funext fun z => by rcases z with _ | _ | _ | _ <;> rfl]
  refine le_of_eq_of_le (congrArg (fun u => avg (lawWith _ (A u) _) _) (funext fun i => ?_))
    (simulates (At := At) (Mv := Mv) wp l₁ l₂ (fun i n k m => (all i n k m).1) (fun i n k m => (all i n k m).2) _ (fun y => ?_) (fun a c t => ?_)
      (fun a w c h => ?_) _ _ ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun i m => ?_⟩, ?_, rfl, rfl, rfl, fun i => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩)
  · dsimp only; split_ifs <;> rfl
  · split_ifs <;> simp
  · exact (if_pos t).ge
  · refine (if_neg fun ⟨i, p, s, share, b, phases, y, nb, old, hp, hs, live, short, left, bad⟩ => ?_).trans_le zero_le
    have at0 := (h.desks i).procs p
    rw [show (w.bench i).procs p = _ from hp] at at0
    generalize (c.state i).1.1.2.procs p = q at at0
    cases at0 with
    | some v =>
      have k := seated_serves _ _ _ _ s _ v phases hs live short left
      exact bad.elim (fun u => u.2.2 (k.1 u.1 u.2.1)) fun u => u.2 (k.2 u.1)
  · simpa [Log.Corrupt] using m
  · simp [seen, asRead, RealKem.plain, List.map_map, Function.comp_def]
end Refine.MoulinHelpedSealed.ChosenMoves
