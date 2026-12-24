import Refine.MoulinHelpedSealed.Proof.ShortRows
/-! # Four rounds: the relation, and a reply -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner gvOf toldOf
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here hashed)
open Refine.Helped.Short (ShortAt sentAs sizeAt placeAs picked Signer)
open Refine.Helped.Sign (chosen gvOf Asked pickAt muAt less Erased)
open Refine.MoulinHelpedSealed.Ev (tookLate)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
namespace Online
open Aeneas.Std.WP
/-- The run c of four rounds stands beside the phase s of the code, on the context v, where m is its last message before the pad. -/
def Quick (F : Fixed G V) : Brief G := fun H0 keep p0 c v m s => H0.l.party ∈ H0.l.task.signers ∧ ∃ pub ts mu r w H kf f Y,
  ShortAt F.X .live pub H0 keep (additiveShares H0.l.task H0.l.party keep) p0 ts mu r w s H kf ∧ c.own = keep ∧ c.transcript.task = H0.l.task ∧
  c.wait = some (fun r l => mute (kf r l)) ∧ c.log.head? = some (f, {}) ∧ SinceFast c ts Y ∧ Y.length = r ∧ H.context = List.ofFn v ∧
  H.full = m + H.padsAt F.X ∧ H.echo = ∅ ∧ liveAt f.step = H.l.live ∧ Sealed.OnBytes.sizeOf H0.l.task ts f.step = sizeAt H0 ts H.l.live r ∧
  ¬ (f.step matches .release _) = true
variable {F : Fixed G V} {b : moulin_helped.deposit.Ready} {a : Proc G} {H0 H : Here G} {c0 : Sessions.Phase G} {p : ReadyBatch} {k : ℕ}
theorem signers_eq (h : Held F b a H0 c0 p) : a.t.signers = H0.l.task.signers := by rw [h.task.2, after_signers]
theorem size_eq (h : Held F b a H0 c0 p) : Sealed.OnBytes.sizeOf a.t = Sealed.OnBytes.sizeOf H0.l.task := by rw [h.task.2, size_after]
theorem told_eq (h : Held F b a H0 c0 p) : toldOf F.D a.t = toldOf F.D H0.l.task := by
  funext ts n f m y
  show (⟨_, factsAt _ _ _ _ _, _⟩ : Told) = ⟨_, factsAt _ _ _ _ _, _⟩
  rw [h.task.2, facts_after]
theorem pad_eq (g : F.Good) (h : Held F b a H0 c0 p) (mem : H0.l.party ∈ H0.l.task.signers) (t : H.l.task = H0.l.task) (i : H.l.party = H0.l.party)
    (ks : H.keys = H0.keys) (v : Dig) : F.padOn v a.t.signers = H.padsOnAt F.X H.l.task.signers (List.ofFn v) := by
  obtain ⟨_, rd, -⟩ := h.code
  rw [signers_eq h, t]
  refine Fixed.padOn_eq (t ▸ rd.batch.toLoaded.plain.2.1) (i.trans h.party.2) (h.party.2 ▸ mem) (fun j u => home_of g h (H0.l.task.keepers_old u)) (fun j u ne => ?_) v
  rw [ks]; exact h.keys j (by rw [← after_parties, ← h.task.2]; exact H0.l.task.keepers_old u) ne
theorem runs_padded (a : Proc G) (c : Sessions.Phase G) (v f nx) : F.runs (a.padded F.i k c v f nx) =
    let m := (f.body (additiveShares c.transcript.task F.i c.own)).sum
    some (.summed (leaves a.t.signers (Sealed.OnBytes.sizeOf a.t (attemptsOf c) f.step) (f.step matches .accept _) F.i (m + F.padOn v a.t.signers)), { a with
      memory := { a.memory with phases := update a.memory.phases (k + 1) (some { c with wait := some nx, log := (f, {}) :: c.log }) }
      phase := update a.phase k ((a.phase k).1, v), quick := update a.quick k (some m) }) := by
  unfold Proc.padded
  rw [runs_bind, runs_want, Fixed.asks_padded]; rfl
/-- The state after a message whose test has passed. -/
theorem sent_parts (g : F.Good) (h : Held F b a H0 c0 p) (mem : H0.l.party ∈ H0.l.task.signers) (t : H.l.task = H0.l.task) (i : H.l.party = H0.l.party)
    (ks : H.keys = H0.keys) (o) {f : Outgoing G OutputShares} (hf : f.holds H.full) {v : Dig} (hv : List.ofFn v = H.contextAt F.X f.step) :
    let H' := sentAs F.X .live o H f
    H'.l.last.sum = f.shown ((f.body o).sum + F.padOn v a.t.signers) ∧ H'.full = (f.body o).sum + H'.padsAt F.X ∧ H'.context = List.ofFn v := by
  intro H'
  have e : (H.turned F.X f.step).padsAt F.X = F.padOn v a.t.signers := by
    rw [pad_eq (H := H.turned F.X f.step) g h mem (by cases f.step <;> exact t) (by cases f.step <;> exact i) (by cases f.step <;> exact ks), hv]; rfl
  exact ⟨(if_pos hf).trans (congrArg _ (congrArg _ ((if_neg nofun).trans e))), (if_pos hf).trans (congrArg _ (if_neg nofun)), hv.symm⟩
variable {BatchAt} {d : Bench G V} {q : ℕ} {s : Seat G} {phases : ℕ → Option (Option Going)} {y : Bytes}
theorem short_turns (g : F.Good) (h : Held F b a H0 c0 p) (hs : ∀ k, Slot F (Quick F) H0 c0.own p a k (phases k)) (hy : y.length < 2 ^ 60)
    (st : Sits s a) (e : s.stands = .ready b phases) {sg} (u : phases k = some (some (.short sg))) :
    F.Agrees BatchAt (ReadyAt F (Quick F)) d q a (.online k y) (feeds F.N F.X F.i F.store d q s (.online k y)) (F.takes d.armed a (.online k y)) := by
  have hk := hs k; rw [u] at hk
  obtain ⟨p0, c, m, kin, ec, eq, mem, pub, ts, mu, r, w, H, kf, f, Y, sa, eo, ct, ew, eh, since, hY, cx, fl, he, lv, sz, nr⟩ := hk
  obtain ⟨pub', rd, sn⟩ := h.code
  rw [if_pos mem] at sn
  have hb : Signer .live b H0 c0.own (additiveShares H0.l.task H0.l.party c0.own) p0 :=
    sn.1.same ⟨rfl, rfl, rfl, .rfl, rfl, rfl, rfl⟩ (rd.batch.toLoaded.of_eq kin.1 kin.2.1 kin.2.2) rd.live
  have ne := sa.phase.ne hb.past
  have pi : H.l.party = F.i := sa.phase.party.trans h.party.2
  have inS : F.i ∈ H0.l.task.signers.sort (· ≤ ·) := (Finset.mem_sort _).2 (h.party.2 ▸ mem)
  have r3 : r < 3 ∧ (r ≠ 0 → H.l.live ≠ 0) := by
    have hh := sa.stands
    cases hh with
    | one => exact ⟨by decide, fun u => absurd rfl u⟩
    | two a1 => exact ⟨by decide, fun _ => a1.count ▸ by simpa using a1.ne⟩
    | three a1 => exact ⟨by decide, fun _ => a1.count ▸ by simpa using a1.ne⟩
  obtain ⟨⟨z, ch⟩, et, tk, cl, -, a1, a2, -⟩ := spec_imp_exists (sa.ch.take_spec sa.flies sa.waits ne (slice y))
  rw [slice_eq' g hy] at tk
  simp only [Refine.Helped.Takes] at tk
  have lf : (linkOf (faceAt c) F.i).fields = H.l.fields := by
    rw [since.link eh, ct, hY, lv, fast_fields since.ne hb.some (by omega) r3.2, sa.fields]
  have cs (y q) : (linkOf (faceAt c) F.i).cut y q = H.l.cut y q := by
    unfold Link.cut
    rw [lf]
    simp only [(link_parts _ _).1, (link_parts _ _).2, (face_step eh).2, ct, pi, sa.phase.t]
  have rd' : F.runs (a.reads F.i F.D F.store.1 (.online k y)) = ((H.l.cut (Refine.Helped.unframe y).1 (Refine.Helped.unframe y).2).map fun x =>
      (x.find fun | .sum _ y => some y | _ => none).elim 0 fun y => unpack y.1 y.2).elim (.spoil k) (.sum k) := by
    simp only [Proc.reads, ec, ew, eh, eq, Option.isSome_some, if_true, (face_step eh).1]
    rw [← cs]; exact if_neg nr
  generalize Refine.Helped.unframe y = yy at tk rd'
  obtain ⟨y1, y2⟩ := yy
  dsimp only at tk rd'
  have bl := sa.phase.belongs hb.past sa.ch
  have l0 : Refine.Helped.Line := ⟨⟨0, 0, 0⟩, none, none⟩
  have code {Q} (hq : spec (moulin_helped.short.Short.step (X := F.X.ext) sg b (slice y)) Q) := spec_imp_exists (Helped.Short.short_round rd (slice y)
    (Q' := fun r => (∃ s', Q (r.1, s') ∧ r.2.1 = Helped.Sign.stepped r.1 s' (Helped.Sign.emptied s')) ∧ if Refine.Helped.Keeps r.1 then r.2.2 = b else Erased G r.2.2) hq
      fun _ _ u v => ⟨⟨_, u, rfl⟩, v⟩)
  unfold feeds
  simp only [e, u, Option.join_some]
  rcases hc : H.l.cut y1 y2 with _ | x
  · simp only [Here.testAt, hc] at tk
    obtain ⟨ab, rfl, na⟩ := tk
    obtain rfl : ab = .Malformed := na l0
    obtain ⟨⟨res, _, b'⟩, er, ⟨s', e1, -⟩, e2⟩ := code (Q := fun r => r.1 = .Err .Malformed) (by rw [Helped.Short.step_refused hb bl et]; exact (spec_ok _).2 rfl)
    obtain rfl : res = _ := e1
    rw [if_neg (by simp [Refine.Helped.Keeps])] at e2
    rw [after_ok' er, Fixed.takes, rd', hc, Option.map_none, Option.elim_none, Proc.take, if_neg (not_not.2 h.live)]
    simp only [Proc.spoil, ec]
    exact agrees (w' := .nothing) (a' := { a with live := false }) h st ⟨rfl, rfl, rfl⟩ rfl (.inr ⟨rfl, e2⟩)
  obtain ⟨c1, c2, c3⟩ := cut_sum sa.fields (List.ne_nil_of_mem inS) hc
  have tx : H.testAt F.X y1 y2 = .ok x := by simp [Here.testAt, hc, c3, he]
  rw [tx] at tk
  obtain ⟨ld, rfl, hd, hc'⟩ := tk
  have hu : (H.landingAt F.X x y1).r.sum = unpack (Helped.Short.formOf (sizeAt H0 ts H.l.live r)) y1 := congrArg (·.elim 0 fun y => unpack y.1 y.2) c2
  have rs : F.runs (a.reads F.i F.D F.store.1 (.online k y)) = .sum k (H.landingAt F.X x y1).r.sum := by rw [rd', hc]; rfl
  have cw : cut (sizeAt H0 ts H.l.live r) (H.landingAt F.X x y1).r.sum = (H.landingAt F.X x y1).r.sum := by rw [hu]; exact cut_unpacked c1
  obtain ⟨⟨res, _, b'⟩, er, ⟨s', go, es⟩, e2⟩ := code (Helped.Short.step_took sa hb ⟨et, hd, hc'.afterAt ne l0.host, cl⟩)
  dsimp only at go es e2
  subst es
  obtain ⟨ph, lv', fu⟩ := sa.phase.after (X := F.X) hb.past l0.host x y1
  have row := fun f k' => next_row (F := F) (f := f) (k' := k') (l := (H.landingAt F.X x y1).lst) sa hb cx l0.host (hu ▸ c1) hu
  have am := asked_mute sa.stands (r₁ := { sum := (H.landingAt F.X x y1).r.sum }) (r₂ := (H.landingAt F.X x y1).r) rfl 0 (H.landingAt F.X x y1).lst
  generalize H.afterAt F.X l0.host x y1 = H1 at *
  generalize (H.landingAt F.X x y1).lst = L at *
  generalize (H.landingAt F.X x y1).r = R at *
  set c' := tookLate c { sum := R.sum } with ec'
  have sn' : ∀ {c'' : Sessions.Phase G}, c''.transcript.past = { sum := R.sum } :: c.transcript.past → SinceFast c'' ts ({ sum := R.sum } :: Y) := since.took R.sum
  have fin {w w' c'' v' qk x} (ew : w = printed F.i F.D (faceAt c'') w') (hq : ∀ j ≠ k, v' j = a.phase j ∧ qk j = a.quick j)
      (hx : ∀ n lv, Slot F (Quick F) H0 c0.own p { a with
        memory := { a.memory with phases := update a.memory.phases (k + 1) (some c'') }, phase := v', quick := qk, age := n, live := lv } k x) :=
    agrees (BatchAt := BatchAt) (d := d) (q := q) (fd := .online k y) (w := w) (w' := w')
      (a' := { a with memory := { a.memory with phases := update a.memory.phases (k + 1) (some c'') }, phase := v', quick := qk }) h st ⟨rfl, rfl, rfl⟩
      (ew.trans (by rw [Feed.slot, face_up])) (ready_put (k := k) (x := x) (h.put c'' v' qk _ (by rw [rs]; simp [h.live, Proc.falls])) hs rfl ⟨rfl, rfl, rfl⟩
        (fun j z => ⟨update_of_ne (by omega) .., hq j z⟩) (hx _ _))
  have tks : F.takes d.armed a (.online k y) = match mute (Helped.Short.answered F.X (kf R L)) with
      | .send f' nx => if ¬ F.runs (if f'.step matches .release _ then want (.verdict (a.phase k).2 a.t.signers (sizeAt H0 ts H.l.live r) m R.sum) else pure true) then
          some (.summed 0, { a with memory := { a.memory with phases := update a.memory.phases (k + 1) (some c') } })
        else F.runs (a.padded F.i k c' (F.point (.hash (.context (a.phase k).2 (toldOf F.D H0.l.task ts (sizeAt H0 ts H.l.live r) f'.step p0.maskedKey R.sum)))) f' nx)
      | _ => some (.nothing, { a with memory := { a.memory with phases := update a.memory.phases (k + 1) (some c') } }) := by
    have at' : attemptsOf c' = ts := (sn' rfl).attempts
    rw [Fixed.takes, rs, Proc.take, if_neg (not_not.2 h.live)]
    simp only [Proc.sum, ec, eq, pool_eq h, ew, eh, since.attempts, size_eq h, sz, cw]
    rw [runs_bind, Fixed.runs_asked, am]
    cases mute (Helped.Short.answered F.X (kf R L))
    case send f' nx =>
      dsimp only
      rw [since.attempts, size_eq h, sz, cw, told_eq h, ← kin.2.2]
      by_cases z : (f'.step matches .release _) = true
      · refine (congrArg F.runs (if_pos z)).trans ?_
        rw [if_pos z, runs_bind, Fixed.runs_ite]; refine if_congr .rfl rfl ?_; rw [runs_bind, ← at']; rfl
      · refine (congrArg F.runs (if_neg z)).trans ?_
        rw [if_neg z, runs_bind, Fixed.runs_ite]; refine if_congr .rfl rfl ?_; rw [runs_bind, ← at']; rfl
    all_goals rfl
  rw [after_ok' er, tks]
  rcases ef : Helped.Short.answered F.X (kf R L) with _ | _ | ⟨f', k'⟩ | _ <;> rw [ef] at go
  · exact go.elim
  · obtain ⟨⟨v, rfl, ev⟩, -⟩ := go
    obtain rfl : b' = b := by simpa [Refine.Helped.Keeps] using e2
    simp only [lastly, ev, if_true]
    exact fin (c'' := c') rfl (fun _ _ => ⟨rfl, rfl⟩) fun _ _ => ⟨_, update_self .., .inl rfl⟩
  swap
  · exact go.elim
  have rw' := row f' k' ef
  obtain ⟨v, ev, go⟩ := go
  have ph' := ph.sent (X := F.X) (role := .live) (o := additiveShares H0.l.task H0.l.party c0.own) f'
  have fs := ph'.fields hb sa.asked (by have := rw'.low; omega) fun _ => rw'.live.trans_ne rw'.some
  have ms : bytes v.val = pack (Helped.Short.formOf (sizeAt H0 ts (liveAt f'.step) (r + 1))) (sentAs F.X .live (additiveShares H0.l.task H0.l.party c0.own) H1 f').l.last.sum := by
    rw [ev, ← rw'.live]; exact message_sum fs (by rw [ph'.party, h.party.2]; exact inS) (ph'.t ▸ hb.plain.2.1) _
  have face {c'' : Sessions.Phase G} {f'' bb} (e1 : c''.transcript = c'.transcript) (e2 : c''.log.head? = some (f'', bb)) (e3 : liveAt f''.step = liveAt f'.step) (z) :
      printed F.i F.D (faceAt c'') (.summed z) = .octets (pack (Helped.Short.formOf (sizeAt H0 ts (liveAt f'.step) (r + 1))) z) := by
    refine congrArg Word.octets (clear_sum F ?_ inS z (by
      rw [show (faceAt c'').task = c''.transcript.task by unfold faceAt; split <;> rfl, e1]; exact ct ▸ hb.plain.2.1))
    rw [(sn' (congrArg (·.past) e1)).link e2, e1, e3, List.length_cons, hY]
    exact ct ▸ fast_fields since.ne hb.some (by have := rw'.low; omega) fun _ => rw'.some
  have vd : F.runs (if f'.step matches .release _ then want (.verdict (a.phase k).2 a.t.signers (sizeAt H0 ts H.l.live r) m R.sum) else pure true) = true ↔ f'.holds H1.full := by
    rw [rw'.holds, fu, fl, Fixed.runs_ite]
    by_cases z : (f'.step matches .release _) = true
    · rw [if_pos z, runs_want, Fixed.asks_verdict, decide_eq_true_eq, pad_eq g h mem sa.phase.t sa.phase.party sa.phase.keys, ← cx, signers_eq h, h.party.2]
      exact ⟨fun u _ => u, fun u => u (rw'.last.1 z)⟩
    · rw [if_neg z]; exact iff_of_true rfl fun u => absurd (rw'.last.2 u) z
  have kept : Refine.Helped.Keeps res := by split at go <;> (obtain ⟨rfl, -⟩ := go; simp [Refine.Helped.Keeps])
  obtain rfl : b' = b := by rwa [if_pos kept] at e2
  have vn (u : r = 2) : v.val ≠ [] := fun z => by
    have := congrArg List.length ms
    have := rw'.some
    rw [z, ← pack_both, both_length, u] at *
    simp only [sizeAt, List.getD_cons_succ, List.getD_cons_zero, bytes, List.map_nil, List.length_nil] at *
    omega
  rw [show mute (.send f' k') = .send f' fun r l => mute (k' r l) from rfl]
  dsimp only
  by_cases hh : f'.holds H1.full
  swap
  · have r2 : r = 2 := by_contra fun z => hh ((rw'.holds _).2 fun u => absurd u z)
    rw [if_pos ((ph'.last fs).2 (by omega))] at go
    obtain ⟨rfl, -⟩ := go
    rw [if_pos (mt vd.1 hh)]
    simp only [lastly, if_neg (vn r2)]
    refine fin (c'' := c') ?_ (fun _ _ => ⟨rfl, rfl⟩) fun _ _ => ⟨_, update_self .., .inl rfl⟩
    rw [face (c'' := c') rfl eh (lv.trans (rw'.same (by omega)).symm), ms, show (sentAs F.X .live _ H1 f').l.last.sum = 0 from if_neg hh]
  rw [if_neg (not_not.2 (vd.2 hh)), runs_padded]
  obtain ⟨s1, s2, s3⟩ := sent_parts g h mem ph.t ph.party ph.keys (additiveShares H0.l.task H0.l.party c0.own) hh rw'.context
  have own : additiveShares c'.transcript.task F.i c'.own = additiveShares H0.l.task H0.l.party c0.own := by rw [h.party.2, ← ct, ← eo]; rfl
  dsimp only
  rw [own, (sn' (c'' := c') rfl).attempts, size_eq h]
  have sh2 (y) : leaves a.t.signers (Sealed.OnBytes.sizeOf H0.l.task ts f'.step) (f'.step matches .accept _) F.i y = f'.shown y := by
    rw [signers_eq h, ← h.party.2]; exact rw'.shown y
  have wd := (congrArg Word.octets (ms.trans (congrArg _ (s1.trans (sh2 _).symm)))).trans
    (face (c'' := { c' with wait := some fun r l => mute (k' r l), log := (f', {}) :: c'.log }) rfl rfl rfl _).symm
  have others (x y) (j) (z : j ≠ k) : update a.phase k x j = a.phase j ∧ update a.quick k y j = a.quick j := ⟨update_of_ne z .., update_of_ne z ..⟩
  split at go <;> rename_i last
  · obtain ⟨rfl, -⟩ := go
    have r2 : r = 2 := by have := (ph'.last fs).1 last; omega
    simp only [lastly, if_neg (vn r2)]
    refine fin wd (others _ _) fun _ _ => ⟨_, update_self .., .inr ?_⟩
    rw [if_pos (by simp)]; exact rw'.last.2 r2
  · obtain ⟨rfl, sa'⟩ := go
    refine fin wd (others _ _) fun _ _ => ⟨p0, _, _, kin, update_self .., update_self .., mem, pub, ts, mu, _, _, _, k', f', _, sa', eo, ct, rfl, rfl,
      sn' rfl, by rw [List.length_cons, hY], by simp only [update_self]; exact s3, s2, rw'.echo, rw'.live.symm, rw'.live ▸ rw'.size,
      fun z => last ((ph'.last fs).2 (by have := rw'.last.1 z; omega))⟩
end Online
end Refine.MoulinHelpedSealed
