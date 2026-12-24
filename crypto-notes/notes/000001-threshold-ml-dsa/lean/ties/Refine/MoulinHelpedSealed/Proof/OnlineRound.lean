import Refine.MoulinHelpedSealed.Proof.OnlineBase
/-! # A reply in six rounds -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Refine.Helped.Sign
open Refine.Helped (mem_olds hashed)
open Refine.MoulinHelpedSealed.Ev (answers sendP tookLate eval_reply eval_after eval_sign)
open Aeneas.Std.WP
namespace Online
variable {F : Fixed G V} {B : Brief G} {b : moulin_helped.deposit.Ready} {a : Proc G} {H0 : Here G} {c0 : Sessions.Phase G} {p : ReadyBatch} {k : ℕ}
  {BatchAt} {d : Bench G V} {q : ℕ} {s : Seat G} {phases : ℕ → Option (Option Going)} {y : Bytes}
/-- The round of the wrapper is that of the phase, and then the erasure after a failed step. -/
theorem long_eq {X : Tables} {pub Gd keep sg yy r s'} (h : ReadyIn .live pub Gd b H0 keep p) (e : sign.Signing.round (X := X.ext) sg b.batch yy = .ok (r, s')) :
    ∃ b', moulin_helped.deposit.Long.round (X := X.ext) sg b yy = .ok (r, stepped r s' (erased s'), b') ∧ if Refine.Helped.Keeps r then b' = b else Erased G b' := by
  obtain ⟨⟨r₁, s₁, b'⟩, e', ⟨u₁, u₂⟩, v⟩ := spec_imp_exists (long_round (X := X) h sg yy (Q := fun z => z = (r, s'))
    (Q' := fun z => (z.1 = r ∧ z.2.1 = stepped r s' (erased s')) ∧ if Refine.Helped.Keeps r then z.2.2 = b else Erased G z.2.2) (e ▸ (spec_ok _).2 rfl)
    fun z w u v => by subst u; exact ⟨⟨rfl, rfl⟩, v⟩)
  dsimp only at u₁ u₂ v; subst u₁ u₂
  exact ⟨b', e', v⟩
theorem quiet_of {c : Sessions.Phase G} {kf m z r h ok} (ew : c.wait = some kf) (hd : c.log.head? = some (m, z)) (e : Sessions.took c r h ok = some (.inl .quiet)) :
    m.lists ∧ (if m.spread then h false else r.list) c.party ≠ z.entry c.party := by
  simp only [Sessions.took, ew, hd, Option.some.injEq] at e
  by_contra n
  rw [if_neg n] at e
  unfold Option.elim at e
  split at e <;> cases e
theorem loud_of {c : Sessions.Phase G} {kf m z r h ok f} (ew : c.wait = some kf) (hd : c.log.head? = some (m, z)) (e : Sessions.took c r h ok = some (.inr f)) :
    ¬ (m.lists ∧ (if m.spread then h false else r.list) c.party ≠ z.entry c.party) := fun n => by
  simp only [Sessions.took, ew, hd, Option.some.injEq] at e
  rw [if_pos n] at e; cases e
/-- The steps end with no fault just after the lists of w and of the accept bits, if these fit. -/
theorem calm_iff {X : Tables} {pub keep ts mu wt sg H r kf} (h : Holds (G := G) X .live pub H0 keep p ts mu wt sg H r kf) (r₁ l) :
    let P := (r = 2 ∨ r = 4) ∧ (fit G.point H0.l.task.parties H0.l.task.f l).isSome
    (answered X (kf r₁ l) matches .done _ → P) ∧ (answered X (kf r₁ l) matches .fail → ¬ P) := by
  cases h with
  | one => exact ⟨nofun, nofun⟩
  | two => unfold after2; cases fit G.point H0.l.task.parties H0.l.task.f l <;> simp [answered]
  | three =>
    unfold after3
    cases fit G.point H0.l.task.parties H0.l.task.f l
    · simp [answered]
    · simp only [Option.elim, answered, fourth]; split_ifs <;> simp
  | four => unfold after4; cases fit G.point H0.l.task.parties H0.l.task.f l <;> simp [answered]
  | five =>
    unfold after5
    cases fit G.point H0.l.task.parties H0.l.task.f l
    · simp [answered]
    · simp only [Option.elim]; split_ifs <;> simp [answered, sixth]
theorem long_runs {sg} (g : F.Good) (h : Held F b a H0 c0 p) (hs : ∀ k, Slot F B H0 c0.own p a k (phases k)) (hy : y.length < 2 ^ 60)
    (st : Sits s a) (e : s.stands = .ready b phases) (u : phases k = some (some (.long sg))) :
    F.Agrees BatchAt (ReadyAt F B) d q a (.online k y) (feeds F.N F.X F.i F.store d q s (.online k y)) (F.takes d.armed a (.online k y)) := by
  unfold feeds
  simp only [e, u]
  have hk := hs k
  rw [u] at hk
  obtain ⟨p0, c, pp, ec, eq, pub, ts, mu, r, wt, H, kf, m, X, sa, eo, ew, since, hX, bs, sh, he⟩ := hk
  obtain ⟨_, rd, -⟩ := h.code
  have hb := rd.batch.toLoaded.of_eq pp.1 pp.2.1 pp.2.2
  have sg' : a.t.holders = H.l.task.parties := by rw [sa.phase.t, h.task.2, after_parties]
  have ne : (faceAt c).echo ≠ ∅ := by rw [bs.face.2.1, he]; exact Finset.ne_empty_of_mem bs.mem
  obtain ⟨⟨z, ch⟩, et, tk, cl, -, a1, a2, -⟩ := spec_imp_exists (sa.ch.take_spec sa.flies sa.waits (sa.ne hb) (slice y))
  rw [slice_eq' g hy] at tk
  simp only [Refine.Helped.Takes] at tk
  have rd' : F.runs (a.reads F.i F.D F.store.1 (.online k y)) = match F.D.wire.entries (faceAt c) F.i (H.l.last.entry F.i) (Refine.Helped.unframe y).1 (Refine.Helped.unframe y).2 with
      | some x => if (faceAt c).lists ∧ ¬ (faceAt c).spread ∧ F.D.wire.unlisted (faceAt c).task (faceAt c).depth (F.D.wire.listed (faceAt c) (Sealed.OnBytes.only a.t.holders x.1)) ≠
          Sealed.OnBytes.only a.t.holders x.1 then .spoil k else .online k x.1 x.2
      | none => .spoil k := by
    simp only [Proc.reads, ec, ew, bs.head, if_neg ne, eq, Option.isSome_none, Bool.false_eq_true, if_false]; rfl
  have l1 : (Refine.Helped.unframe y).1.length < 2 ^ 60 := by simp only [Refine.Helped.unframe, List.length_take, List.length_drop]; omega
  generalize Refine.Helped.unframe y = yy at tk rd' l1
  obtain ⟨y1, y2⟩ := yy
  dsimp only at tk rd' l1
  have bl := sa.phase.belongs hb.past sa.ch
  have l0 : Refine.Helped.Line := ⟨⟨0, 0, 0⟩, none, none⟩
  simp only [Option.join_some]
  rcases hc : H.l.cut y1 y2 with _ | x
  · simp only [Here.testAt, hc] at tk
    obtain ⟨ab, rfl, na⟩ := tk
    obtain rfl : ab = .Malformed := na l0
    obtain ⟨b', eb', gone⟩ := long_eq rd (round_refused bl hb et)
    rw [if_neg (by simp [Refine.Helped.Keeps])] at gone
    rw [after_ok' eb', Fixed.takes, rd', entries_none bs hc, Proc.take, if_neg (not_not.2 h.live)]
    simp only [Proc.spoil, ec]
    exact agrees (fd := .online k y) (w := .nothing) (w' := .nothing) (a' := { a with live := false }) h st ⟨rfl, rfl, rfl⟩ rfl (.inr ⟨rfl, gone⟩)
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
    simp only [eq, Option.isNone_none, if_true, Proc.online, ec, ew, bs.head]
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
  have rx : F.runs (a.reads F.i F.D F.store.1 (.online k y)) = .online k u' (tagIn x) := by rw [rd', r1]; simp only [sg', r2, if_neg r3]
  have fl (w) : a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 (.online k y))) w = (w matches .complaint _ || w matches .nothing &&
      decide ((faceAt c).lists ∧ u' F.i ≠ H.l.last.entry F.i ∨ ¬ F.D.wire.calm (faceAt c) u')) := by
    rw [rx]; simp only [Proc.falls, ec, Option.any_some, bs.head, Option.elim_some, sg', r2]
    cases w <;> rfl
  have own : (if m.spread then rr.2 false else rr.1.list) F.i = u' F.i ∨ ¬ m.lists := by
    have e1 : (faceAt c).spread = m.spread := bs.face.2.2.2.trans bs.spread
    have e2 : (faceAt c).lists = m.lists := bs.face.2.2.1.trans bs.lists
    by_cases l : m.lists
    · left; simp only [rr, formed, e1, e2, l, if_true]; split <;> simp
    · exact .inr l
  have li : (faceAt c).lists = m.lists := bs.face.2.2.1.trans bs.lists
  have oth (c' v') : ∀ j ≠ k, (update a.memory.phases (k + 1) (some c')) (j + 1) = a.memory.phases (j + 1) ∧ update a.phase k v' j = a.phase j ∧ a.quick j = a.quick j :=
    fun j w => ⟨update_of_ne (by omega) .., update_of_ne w .., rfl⟩
  have ended {w w' c'} (cw : c'.wait = none ∨ (faceAt c').echo = ∅) (ew : w = printed F.i F.D (faceAt c') w')
      (nf : a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 (.online k y))) w' = false) :=
    agrees (B := B) (BatchAt := BatchAt) (d := d) (q := q) (fd := .online k y) (w := w) (w' := w') (a' := { a with
        memory := { a.memory with phases := update a.memory.phases (k + 1) (some c') }, phase := update a.phase k ((a.phase k).1, th) }) h st ⟨rfl, rfl, rfl⟩
      (ew.trans (by rw [Feed.slot, face_up]))
      (ready_put (k := k) (x := some none) (h.put c' _ _ _ (by rw [nf, h.live]; rfl)) hs rfl ⟨rfl, rfl, rfl⟩ (oth _ _)
        ⟨_, update_self .., cw.imp_right fun z => by rw [if_neg (by simp [eq])]; exact decide_eq_true z⟩)
  have failed {w w' c' b'} (gone : Erased G b') (ew : w = printed F.i F.D (faceAt c') w')
      (nf : a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 (.online k y))) w' = true) :=
    agrees (B := B) (BatchAt := BatchAt) (d := d) (q := q) (fd := .online k y) (w := w) (w' := w') (b' := b') (phases' := update phases k (some none)) (a' := { a with
        memory := { a.memory with phases := update a.memory.phases (k + 1) (some c') }, phase := update a.phase k ((a.phase k).1, th) }) h st ⟨rfl, rfl, rfl⟩
      (ew.trans (by rw [Feed.slot, face_up])) (.inr ⟨by rw [nf]; simp, gone⟩)
  dsimp only at r7
  generalize H.testAt F.X y1 y2 = T at tk r7
  obtain ⟨hl, _ | bb⟩ | x' := T
  · obtain ⟨ab, rfl, na⟩ := tk
    obtain ⟨rfl, e7⟩ := r7
    obtain rfl : ab = .OwnEntryChanged := na l0
    obtain ⟨b', eb', gone⟩ := long_eq rd (round_refused bl hb et)
    rw [if_neg (by simp [Refine.Helped.Keeps])] at gone
    have ch : m.lists ∧ u' F.i ≠ H.l.last.entry F.i := by
      have z := quiet_of ew bs.head e7
      rw [bs.party.1] at z
      exact ⟨z.1, own.resolve_right (not_not.2 z.1) ▸ z.2⟩
    rw [after_ok' eb', e7]
    exact failed gone rfl (by rw [fl, li]; simp [spoken, ch])
  · obtain ⟨ab, rfl, na⟩ := tk
    obtain ⟨j, hj, rfl, rfl, e7⟩ := r7
    have hn := heard_names g (bs.home j hj) (na l0)
    obtain ⟨i', rfl, -⟩ := na l0
    obtain ⟨b', eb', gone⟩ := long_eq rd (round_refused bl hb et)
    rw [if_neg (by simp [Refine.Helped.Keeps])] at gone
    rw [after_ok' eb', e7]
    simp only [hn]
    exact failed gone rfl (by rw [fl]; rfl)
  obtain ⟨rfl, e7⟩ := r7
  obtain ⟨ld, rfl, hd, hc'⟩ := tk
  have same : ¬ (m.lists ∧ u' F.i ≠ H.l.last.entry F.i) := fun z => by
    have v := loud_of ew bs.head e7
    rw [bs.party.1, own.resolve_right (not_not.2 z.1)] at v
    exact v z
  have cm := calm_iff sa.holds (H.landingAt F.X x' y1).r u'
  have cf : F.D.wire.calm (faceAt c) u' = decide ((r = 2 ∨ r = 4) ∧ (fit G.point H0.l.task.parties H0.l.task.f u').isSome) := by
    show decide _ = _
    rw [(since.link bs.head).1, hX, bs.face.1, sa.phase.t]
  obtain ⟨⟨res, s'⟩, er, go⟩ := spec_imp_exists (round_took sa hb ⟨et, hd, hc'.afterAt (sa.ne hb) l0.host, cl⟩ (l := u') (by simp; rfl))
  obtain ⟨b', eb', gone⟩ := long_eq rd er
  rw [after_ok' eb', e7]
  simp only [asked_shut sa.holds rr.1 (H.landingAt F.X x' y1).r u']
  rcases ef : answered F.X (kf (H.landingAt F.X x' y1).r u') with bv | _ | ⟨m', k'⟩ | _ <;> rw [ef] at go cm
  · obtain ⟨-, ⟨v, rfl, ev⟩, -⟩ := go
    obtain rfl : b' = b := (if_pos (by simp [Refine.Helped.Keeps])).mp gone
    simp only [lastly, ev, if_true]
    exact ended (.inl rfl) rfl (by rw [fl, li, cf, decide_eq_true (cm.1 rfl)]; simpa [spoken, sendP, shut, PartySteps.bind, Sessions.word] using not_and.1 same)
  · obtain ⟨rfl, -⟩ := go
    rw [if_neg (by simp [Refine.Helped.Keeps])] at gone
    exact failed gone rfl (by rw [fl, li, cf, decide_eq_false (cm.2 rfl)]; simp [spoken, sendP, shut, PartySteps.bind, Sessions.word])
  · obtain ⟨n1, n2, n3⟩ := next_shape sa hb bs sh since hX hc (r₁ := rr.1) (by rw [r5]) r6 hv l0.host ef (some fun r l => shut (k' r l))
    obtain ⟨v, ev, -, go⟩ := go
    rw [← eo] at n1 n2 n3 ev go
    split at go <;> rename_i last
    · obtain ⟨rfl, -⟩ := go
      obtain rfl : b' = b := (if_pos (by simp [Refine.Helped.Keeps])).mp gone
      rw [if_pos last] at n3
      obtain ⟨ee, n, n0, fs⟩ := n3
      have cl := fun tags => clear_last n1 fs tags
      have vn : v.val ≠ [] := fun z => (cl 0).2 n0 (ev.symm.trans (by rw [z]; rfl))
      simp only [lastly, if_neg vn]
      exact ended (.inr (n1.face.2.1.trans ee)) (congrArg Word.octets (ev.trans (cl _).1.symm)) (by rw [fl]; rfl)
    · obtain ⟨rfl, sa'⟩ := go
      obtain rfl : b' = b := (if_pos (by simp [Refine.Helped.Keeps])).mp gone
      rw [if_neg last] at n3
      refine agrees h st ⟨rfl, rfl, rfl⟩ (congrArg Word.octets (ev.trans (by rw [Feed.slot, face_up]; exact (clear_eq n1 n3.1 n3.2).symm)))
        (ready_put (k := k) (x := some (some (.long s'))) (h.put _ _ _ _ (by rw [fl, h.live]; rfl)) hs rfl ⟨rfl, rfl, rfl⟩ (oth _ _) ⟨p0, _, pp, update_self .., eq, pub, ts, mu, _,
          digitsAfter H0 p0 ts r wt u', _, k', m', _, by rw [← eo]; exact sa', eo, rfl, n2, by rw [List.length_cons, hX], ?_, n3⟩)
      show Beside F _ _ (update a.phase k ((a.phase k).1, th) k).2 _
      rw [update_self]; exact n1
  · exact go.elim
end Online
end Refine.MoulinHelpedSealed
