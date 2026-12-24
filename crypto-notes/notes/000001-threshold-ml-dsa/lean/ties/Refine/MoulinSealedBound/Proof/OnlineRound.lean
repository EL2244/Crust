import Refine.MoulinSealedBound.Proof.OnlineNext
import Refine.MoulinSealedBound.Proof.Loads
/-! # A ready batch and its phases -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Refine.Moulin.Sign
open Refine.Moulin (mem_olds hashed)
open MoulinMajority.Sealed.Core (answers sendP tookLate eval_reply eval_after eval_sign)
open Aeneas.Std.WP
namespace Online
variable (F : Fixed G V)
/-- Phase k of the process runs beside the phase s of the code, on the batch that ended in H0. -/
def Running (H0 : Here G) (keep : OutputShares) (p : ReadyBatch) (a : Proc G) (k : ℕ) (s : sign.Signing) : Prop :=
  ∃ pub p0 ts mu r wt H kf c m X, SignAt F.X .live pub H0 keep p0 ts mu r wt s H kf ∧ (p.key = p0.key ∧ p.A = p0.A ∧ p.maskedKey = p0.maskedKey) ∧
    a.memory.phases (k + 1) = some c ∧ c.own = keep ∧ c.wait = some (fun r l => shut (kf r l)) ∧ Since c ts X ∧ X.length = r ∧
    Beside F c H (a.phase k).2 m ∧ Shape H r ∧ H.echo = H.l.task.parties
def Slot (H0 : Here G) (keep : OutputShares) (p : ReadyBatch) (a : Proc G) (k : ℕ) : Option (Option sign.Signing) → Prop
  | none => a.memory.phases (k + 1) = none
  | some none => ∃ c, a.memory.phases (k + 1) = some c ∧ (c.wait = none ∨ (faceAt c).echo = ∅)
  | some (some s) => Running F H0 keep p a k s
def ReadyAt (b : sign.Batch) (phases : ℕ → Option (Option sign.Signing)) (a : Proc G) : Prop :=
  ∃ H c p, F.Loaded b a H c p ∧ ∀ k, Slot F H c.own p a k (phases k)
variable {F} {b : sign.Batch} {a : Proc G} {H0 : Here G} {c0 : Sessions.Phase G} {p : ReadyBatch} {k : ℕ}
theorem after_ok' {β γ : Type} {r : Result β} {x : β} (h : r = .ok x) (f : β → Option γ) : after r f = f x := by
  have e : ∃ x, r = .ok x := ⟨x, h⟩
  rw [after, dif_pos e, Result.ok_injective (e.choose_spec.symm.trans h)]
theorem slice_eq' (g : F.Good) {y : Bytes} (h : y.length < 2 ^ 60) : bytes (slice y).val = y :=
  bytes_slice' (by rw [Usize.max, Usize.numBits, UScalarTy.numBits, g.suits.wide]; omega)
theorem after_parties (t : MoulinMajority.Task G) : t.afterCommit.parties = t.signers := by
  rcases t with _ | ⟨S, key, K, _ | k', w⟩ | _ <;> rfl
theorem is_ready (h : F.Loaded b a H0 c0 p) : ready a.memory = true := by simp [ready, h.load, h.ended.2]
theorem depth_ne (h : F.Loaded b a H0 c0 p) : a.depth ≠ 0 := by simp [Proc.depth, h.begun]
theorem takes_pass (armed) {y} (e : F.runs (a.reads F.i F.D F.store.1 y) = .pass) : F.takes armed a y = none := by
  rw [Fixed.takes, e, Proc.take]; split <;> rfl
/-- The other slots stay as they are. -/
theorem Slot.keep {keep p'} {a' : Proc G} {j x} (h : Slot F H0 keep p a j x) (e : a'.memory.phases (j + 1) = a.memory.phases (j + 1)) (e' : a'.phase j = a.phase j)
    (u : p'.key = p.key ∧ p'.A = p.A ∧ p'.maskedKey = p.maskedKey) : Slot F H0 keep p' a' j x := by
  rcases x with _ | _ | s
  · exact e.trans h
  · obtain ⟨c, u, v⟩ := h; exact ⟨c, e.trans u, v⟩
  · obtain ⟨pub, p0, ts, mu, r, wt, H, kf, c, m, X, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
    exact ⟨pub, p0, ts, mu, r, wt, H, kf, c, m, X, a1, ⟨u.1.trans a2.1, u.2.1.trans a2.2.1, u.2.2.trans a2.2.2⟩, e.trans a3, a4, a5, a6, a7, e' ▸ a8, a9⟩
/-- A step of phase k, after which the slot holds x. -/
theorem ready_step {phases} (h : F.Loaded b a H0 c0 p) (hs : ∀ k, Slot F H0 c0.own p a k (phases k)) (c : Sessions.Phase G) (v : Dig × Dig) (n : ℕ) {x}
    (hx : Slot F H0 c0.own p { a with memory := { a.memory with phases := update a.memory.phases (k + 1) (some c) }, phase := update a.phase k v, age := n } k x) :
    ReadyAt F b (update phases k x) { a with memory := { a.memory with phases := update a.memory.phases (k + 1) (some c) }, phase := update a.phase k v, age := n } := by
  refine ⟨H0, c0, p, ⟨h.code, h.live, h.begun, (update_of_ne (Nat.succ_ne_zero k).symm (some c) a.memory.phases).trans h.load, h.batch, h.ok, h.party, h.task, h.ended, h.quiet, h.rid, h.th, h.keys, h.mine⟩, fun j => ?_⟩
  by_cases e : j = k
  · subst e; rw [update_self]; exact hx
  · rw [update_of_ne e]; exact (hs j).keep (update_of_ne (by omega) ..) (update_of_ne e ..) ⟨rfl, rfl, rfl⟩
theorem heard_names {e : Abort} {l : Refine.Moulin.Line} (g : F.Good) {j} (hj : F.In j) (h : Refine.Moulin.Names e .blame { l with left := some (some (le 1 (G.point j))) }) :
    heard F.N e = .complaint j := by
  obtain ⟨i, rfl, u⟩ := h
  have p := (g.suits.laid.ok.1 j).2
  have : i.val = G.point j := by
    have := congrArg Fin.val (List.cons.inj (Option.some.inj (Option.some.inj u))).1
    change G.point j / 256 ^ 0 % 256 = i.val at this
    omega
  have e : (G.members F.N.home).filter (G.point · = i.val) = {j} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, this]
    exact ⟨fun u => (g.suits.laid.ok.2 _).1.injOn u.1 hj u.2, fun u => by rw [u]; exact ⟨hj, rfl⟩⟩
  rw [heard, e, Finset.min_singleton]; rfl
variable {BatchAt} {d : Bench G V} {q : ℕ} {s : Seat G} {phases : ℕ → Option (Option sign.Signing)} {y : Bytes}
/-- The answer of the code to a step of phase k. -/
theorem agrees (h : F.Loaded b a H0 c0 p) (st : s.t = a.t ∧ s.rid = (if a.depth = 0 then none else some a.rid) ∧ s.age = a.age) {fd : Feed} {w w' b' phases' m v}
    (ew : w = printed F.i F.D (faceOf ⟨a.memory.batch, m⟩ fd.slot) w')
    (hr : ReadyAt F b' phases' { a with memory := ⟨a.memory.batch, m⟩, phase := v, age := a.age + 1 }) :
    F.Agrees BatchAt (ReadyAt F) d q a fd (some ((w, s.rid.map (s.t, ·, s.age)),
      { d with procs := update d.procs q (some ⟨s.t, s.rid, if s.rid.isSome then s.age + 1 else 0, .ready b' phases'⟩) })) (some (w', { a with memory := ⟨a.memory.batch, m⟩, phase := v })) := by
  have n := depth_ne h
  have e : ({ a with memory := ⟨a.memory.batch, m⟩, phase := v } : Proc G).depth = a.depth := rfl
  have e' : ({ a with memory := ⟨a.memory.batch, m⟩, phase := v, age := a.age + 1 } : Proc G).depth = a.depth := rfl
  refine ⟨⟨s.t, s.rid, if s.rid.isSome then s.age + 1 else 0, .ready b' phases'⟩, ?_, ?_⟩
  · rw [ew, e, if_neg n, st.2.1, if_neg n, st.1, st.2.2]; rfl
  · rw [e, if_neg n]
    refine ⟨st.1, ?_, ?_, hr⟩
    · rw [e']; exact st.2.1
    · rw [st.2.1, if_neg n, st.2.2]; rfl
theorem face_at {m : Memory G} {c} (e : m.phases k = some c) : faceOf m k = faceAt c := by rw [faceOf, e]
theorem face_up (bt) (ph : ℕ → Option (Sessions.Phase G)) (k c) : faceOf ⟨bt, update ph k (some c)⟩ k = faceAt c := face_at (update_self ..)
theorem online_runs (g : F.Good) (h : F.Loaded b a H0 c0 p) (hs : ∀ k, Slot F H0 c0.own p a k (phases k)) (hy : y.length < 2 ^ 60)
    (st : s.t = a.t ∧ s.rid = (if a.depth = 0 then none else some a.rid) ∧ s.age = a.age) (e : s.stands = .ready b phases) :
    F.Agrees BatchAt (ReadyAt F) d q a (.online k y) (feeds F.N F.X F.store d q s (.online k y)) (F.takes d.armed a (.online k y)) := by
  unfold feeds
  simp only [e]
  have hk := hs k
  rcases u : phases k with _ | _ | sg <;> rw [u] at hk
  · rw [takes_pass _ (by simp only [Proc.reads, show _ = _ from hk]; rfl)]; rfl
  · obtain ⟨c, e1, e2⟩ := hk
    rw [takes_pass _ ?_]
    · rfl
    simp only [Proc.reads, e1]
    show (match c.wait, c.log.head? with | some _, some (_, m) => _ | _, _ => _) = _
    split
    · exact if_pos (e2.resolve_left (by simp [*]))
    · rfl
  obtain ⟨pub, p0, ts, mu, r, wt, H, kf, c, m, X, sa, pp, ec, eo, ew, since, hX, bs, sh, he⟩ := hk
  obtain ⟨_, rd⟩ := h.code
  have hb := rd.toLoaded.of_eq pp.1 pp.2.1 pp.2.2
  have sg' : a.t.signers = H.l.task.parties := by rw [sa.phase.t, h.task.2, after_parties]
  have ne : (faceAt c).echo ≠ ∅ := by rw [bs.face.2.1, he]; exact Finset.ne_empty_of_mem bs.mem
  obtain ⟨⟨z, ch⟩, et, tk, cl, -, a1, a2, -⟩ := spec_imp_exists (sa.ch.take_spec sa.flies sa.waits (sa.ne hb) (slice y))
  rw [slice_eq' g hy] at tk
  simp only [Refine.Moulin.Takes] at tk
  have rd' : F.runs (a.reads F.i F.D F.store.1 (.online k y)) = match F.D.wire.entries (faceAt c) F.i (H.l.last.entry F.i) (Refine.Moulin.unframe y).1 (Refine.Moulin.unframe y).2 with
      | some x => if (faceAt c).lists ∧ ¬ (faceAt c).spread ∧ F.D.wire.unlisted (faceAt c).task (faceAt c).depth (F.D.wire.listed (faceAt c) (Sealed.OnBytes.only a.t.signers x.1)) ≠
          Sealed.OnBytes.only a.t.signers x.1 then .spoil k else .online k x.1 x.2
      | none => .spoil k := by
    simp only [Proc.reads, ec, ew, bs.head, if_neg ne]; rfl
  have l1 : (Refine.Moulin.unframe y).1.length < 2 ^ 60 := by simp only [Refine.Moulin.unframe, List.length_take, List.length_drop]; omega
  generalize Refine.Moulin.unframe y = yy at tk rd' l1
  obtain ⟨y1, y2⟩ := yy
  dsimp only at tk rd' l1
  have bl := sa.phase.belongs hb.past sa.ch
  have l0 : Refine.Moulin.Line := ⟨⟨0, 0, 0⟩, none, none⟩
  simp only [Option.join_some, Option.elim_some]
  rcases hc : H.l.cut y1 y2 with _ | x
  · simp only [Here.testAt, hc] at tk
    obtain ⟨ab, rfl, na⟩ := tk
    rw [after_ok' (round_refused bl hb et), Fixed.takes, rd', entries_none bs hc, Proc.take, if_neg (not_not.2 h.live)]
    simp only [Proc.spoil, ec, show ab = .Malformed from na l0]
    have := agrees (BatchAt := BatchAt) (d := d) (q := q) (fd := .online k y) (w := .nothing) (w' := .nothing) h st rfl
      (ready_step (k := k) (x := some none) h hs { c with wait := none } (a.phase k) _ ⟨_, update_self .., .inl rfl⟩)
    rwa [update_eq_self] at this
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := reply_some bs sa.flies.ok hc sh he ((since.link bs.head).1.trans hX) ew
  obtain ⟨bt, eb⟩ := Option.isSome_iff_exists.1 h.begun
  set u' := (H.landingAt F.X x y1).lst
  set rr := formed F.D (faceAt c) u'
  set th := F.point (.hash (.next (a.phase k).2 rr.1.aux)) with eth
  have hv : List.ofFn th = hashed F.X "view" [H.l.digest, y1] := by rw [eth, r4, Fixed.point_next (by omega), bs.digest]; rfl
  have tks : F.takes d.armed a (.online k y) = (match Sessions.took c rr.1 rr.2 fun j e => okAt F (a.phase k).2 (faceAt c) j e (tagIn x j) with
      | none => none
      | some (.inl w) => some (spoken (w, tagsAt F th (faceAt (tookLate c rr.1)) w), { a with
          memory := { a.memory with phases := update a.memory.phases (k + 1) (some (tookLate c rr.1)) }, phase := update a.phase k ((a.phase k).1, th) })
      | some (.inr f) => let z := sendP (fun _ _ => 0) (tookLate c rr.1) (Hop.eval F.X.ora (Sessions.asked f))
        some (spoken (z.1.1, tagsAt F th (faceAt z.2) z.1.1), { a with
          memory := { a.memory with phases := update a.memory.phases (k + 1) (some z.2) }, phase := update a.phase k ((a.phase k).1, th) })) := by
    rw [Fixed.takes, rd', r1]
    simp only [sg', r2, if_neg r3]
    rw [Proc.take, if_neg (not_not.2 h.live)]
    simp only [Proc.online, ec, ew, bs.head]
    rw [sg', r2]
    obtain ⟨κ, ei⟩ := inner_eq F a 0 (a.phase k).2 th (k + 1) (.inr (.reply rr.1 rr.2 (tagIn x)))
    show F.runs (want (.hash (.next (a.phase k).2 rr.1)) >>= _) = _
    rw [runs_bind, runs_bind]
    erw [ei]
    simp only [eval_reply, eb, r5, ec, eval_after, face_at ec, ne_eq, not_true_eq_false, if_false]
    have : Sessions.took c rr.1 rr.2 (fun j e => okAt F (a.phase k).2 (faceAt c) j e (tagIn x j)) ≠ none := by simp [Sessions.took, ew, bs.head]
    rcases v : Sessions.took c rr.1 rr.2 (fun j e => okAt F (a.phase k).2 (faceAt c) j e (tagIn x j)) with _ | w | f
    · exact absurd v this
    · simp only [face_up, ← eb]; rfl
    · simp only [face_up, ← eb]; rfl
  rw [tks]
  have ended {w w' c'} (cw : c'.wait = none ∨ (faceAt c').echo = ∅) (ew : w = printed F.i F.D (faceAt c') w') :=
    agrees (BatchAt := BatchAt) (d := d) (q := q) (fd := .online k y) (w := w) (w' := w') (m := update a.memory.phases (k + 1) (some c')) h st (ew.trans (by rw [Feed.slot, face_up]))
      (ready_step (k := k) (x := some none) h hs c' ((a.phase k).1, th) _ ⟨_, update_self .., cw⟩)
  dsimp only at r7
  generalize H.testAt F.X y1 y2 = T at tk r7
  obtain ⟨hl, _ | bb⟩ | x' := T
  · obtain ⟨ab, rfl, na⟩ := tk
    obtain ⟨rfl, e7⟩ := r7
    rw [after_ok' (round_refused bl hb et), e7]
    simp only [show ab = .OwnEntryChanged from na l0]
    exact ended (.inl rfl) rfl
  · obtain ⟨ab, rfl, na⟩ := tk
    obtain ⟨j, hj, rfl, rfl, e7⟩ := r7
    rw [after_ok' (round_refused bl hb et), e7]
    simp only [heard_names g (bs.home j hj) (na l0)]
    exact ended (.inl rfl) rfl
  obtain ⟨rfl, e7⟩ := r7
  obtain ⟨ld, rfl, hd, hc'⟩ := tk
  obtain ⟨res, er, go⟩ := spec_imp_exists (round_took sa hb ⟨et, hd, hc'.afterAt (sa.ne hb) l0.host, cl⟩ (l := u') (by simp; rfl))
  rw [after_ok' er, e7]
  simp only [asked_shut sa.holds rr.1 (H.landingAt F.X x' y1).r u']
  rcases ef : answered F.X (kf (H.landingAt F.X x' y1).r u') with bv | _ | ⟨m', k'⟩ | _ <;> rw [ef] at go
  · obtain ⟨res, s'⟩ := res
    obtain ⟨-, ⟨v, rfl, ev⟩, -⟩ := go
    simp only [lastly, ev, if_true]
    exact ended (.inl rfl) rfl
  · obtain ⟨res, s'⟩ := res
    obtain ⟨rfl, -⟩ := go
    exact ended (.inl rfl) rfl
  · obtain ⟨n1, n2, n3⟩ := next_shape sa hb bs sh since hX hc (r₁ := rr.1) (by rw [r5]) r6 hv l0.host ef (some fun r l => shut (k' r l))
    obtain ⟨res, s'⟩ := res
    obtain ⟨v, ev, -, go⟩ := go
    rw [← eo] at n1 n2 n3 ev go
    split at go <;> rename_i last
    · obtain ⟨rfl, -⟩ := go
      rw [if_pos last] at n3
      obtain ⟨ee, n, n0, fs⟩ := n3
      have cl := fun tags => clear_last n1 fs tags
      have vn : v.val ≠ [] := fun z => (cl 0).2 n0 (ev.symm.trans (by rw [z]; rfl))
      simp only [lastly, if_neg vn]
      exact ended (.inr (n1.face.2.1.trans ee)) (congrArg Word.octets (ev.trans (cl _).1.symm))
    · obtain ⟨rfl, sa'⟩ := go
      rw [if_neg last] at n3
      exact agrees h st (congrArg Word.octets (ev.trans (by rw [Feed.slot, face_up]; exact (clear_eq n1 n3.1 n3.2).symm)))
        (ready_step (k := k) (x := some (some s')) h hs _ ((a.phase k).1, th) _ ⟨pub, p0, ts, mu, _, digitsAfter H0 p0 ts r wt u', _, k', _, m', _, by rw [← eo]; exact sa', pp, update_self .., eo, rfl, n2, by rw [List.length_cons, hX],
          by simp only [update_self]; exact n1, n3⟩)
  · exact go.elim
end Online
end Refine.MoulinSealedBound
