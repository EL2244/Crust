import MoulinHelped.Adaptive.Proof.WrapGo
import MoulinHelped.Adaptive.Proof.WrapLazy
/-! # Replies that pass no commit point -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {z : Stand G × τ} {b : Mind G} {y : World G × Held G × τ} {c : ℕ} {r : Broadcast G} {p : Private G}

/-- A move that adds no commit raises no flag, and its result is sane. -/
theorem fits_of (S : Set K g C) (good : Good K C z b y) {x : Act G} {q : PMF (Option (x.Reply × Mind G) × World G × Held G × τ)}
    (h : Pair (fun l r => l.2.1.w.committed = z.1.w.committed ∧ (l.2.1.Sane → ∃ b, r.1 = some (l.1, b) ∧ Good K C l.2 b r.2)) (K.lazy g C x z) q) :
    Pair (Fits K C) (flagged (K.lazy g C) x (z, false)) q :=
  (h.left (lazy_sane S.fit x good.sane.1)).map_left fun l r e => by
    obtain ⟨b', u, v⟩ := e.1.2 e.2
    exact .inr ⟨b', u, by simpa using not_spoils e.1.1, v⟩
/-- A run that ends with no move of the static game. -/
theorem Good.quiet (good : Good K C z b y) {a : PrepRun G} (ha : z.1.w.runs[c]? = some a)
    (sane : Stand.Sane { z.1 with w := { z.1.w with runs := z.1.w.runs.set c { a with wait := none } } }) :
    Good K C ({ z.1 with w := { z.1.w with runs := z.1.w.runs.set c { a with wait := none } } }, z.2)
      { b with z := { b.z with w := { b.z.w with runs := b.z.w.runs.set c { veilP C a with wait := none } } } } y := by
  obtain ⟨a', ha'⟩ := good.near.get ha
  have R : Reset C z.1.w y.1 { z.1.w with runs := z.1.w.runs.set c { a with wait := none } } y.1 c a a' { a with wait := none } a' :=
    ⟨⟨ha, ha'⟩, ⟨rfl, (set_same ha').symm⟩, rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  have rd {I} (h : Read C { z.1.w with runs := z.1.w.runs.set c { a with wait := none } } I) : Read C z.1.w I :=
    (R.read_inv h).elim id fun e => ⟨a, List.mem_of_getElem? ha, e⟩
  refine good.world ?_ sane (R.near good.near good.near.tags good.near.committed (fun I u v => (u (rd v)).elim)
    (fun I u => good.near.unread I fun v => u (R.read v)) (fun _ _ => Iff.rfl) ?_)
    (R.buffer good.near good.buffer ⟨rfl, rfl⟩ (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩) rfl
  · rw [veilW_put, good.mind]
    congr 3
    unfold veilP; split_ifs <;> rfl
  · have := good.near.runs c a ha a' ha'
    show if a.party ∈ C then _ else _
    split_ifs at this ⊢
    · exact this
    · exact ⟨this.party, this.named, fun e => (by cases e)⟩
    · exact ⟨this.same, fun e => (by cases e), this.stays⟩
variable (g C) in
/-- What the static adversary does on a reply that run c, which is a in the blank state w₀, takes. -/
def goB (F : Finset (Party G)) (w₀ : World G) (b : Mind G) (a : PrepRun G) (c : ℕ) (r : Broadcast G) (p : Private G) (q : PreCommit G (PrepResult G)) :
    Calls G (Option (Response G × Mind G)) := do
  let w ← draws C w₀ (took a r).transcript
  let v ← if a.party ∈ C ∧ Draws a then nth <$> sample (each 64 fun _ => dither a.transcript.task.roundingRow) else pure a.own.2
  let a' := @heard (Bad.of F) G a r p v
  let ρ ← if a.party ∉ C ∧ c ∉ b.slots then call (Move.reply c r (told C (ownAt F w a') p)) else pure Response.quiet
  match q with
  | .send s k =>
    let m := if a.party ∈ C then s.body (ownAt F w a') else body ρ
    let y := a'.send s m k w.tags
    pure (some (.sent m, { b with z := { b.z with w := { w with runs := w.runs.set c y.1, tags := y.2 } } }))
  | .done κ => passB g C b w c a' κ r
  | _ => pure (some (.quiet, { b with z := { b.z with w := { w with runs := w.runs.set c a' } } }))
theorem replyB_eq : replyB g C b c r p =
    b.z.w.runs[c]?.elim (pure (some (.quiet, b))) fun a => (hearsAt b.z c r (b.z.names c p)).elim (pure (some (.quiet, b))) fun y => y.elim
      (fun v => pure (some (v, { b with z := { b.z with w := { b.z.w with runs := b.z.w.runs.set c { a with wait := none } } } })))
      (goB g C b.z.fallen b.z.w b a c r (b.z.names c p)) := rfl
theorem play_reply (mind : b.z = veil C z.1) : play g C (.move (.reply c r p)) b =
    z.1.w.runs[c]?.elim (pure (some (.quiet, b))) fun a => (hearsAt z.1 c r (z.1.names c p)).elim (pure (some (.quiet, b))) fun y => y.elim
      (fun v => pure (some (v, { b with z := { b.z with w := { b.z.w with runs := b.z.w.runs.set c { veilP C a with wait := none } } } })))
      (goB g C z.1.fallen (veilW C z.1.w) b (veilP C a) c r (z.1.names c p)) := by
  have e1 : b.z.names c p = z.1.names c p := by rw [mind, names_veil]
  have e2 : hearsAt b.z c r (z.1.names c p) = hearsAt z.1 c r (z.1.names c p) := by rw [mind, hears_veil]
  have e3 : b.z.w.runs[c]? = (z.1.w.runs[c]?).map (veilP C) := by rw [mind, veil_runs]
  have e5 : b.z.fallen = z.1.fallen := by rw [mind, veil_fallen]
  have e6 : b.z.w = veilW C z.1.w := congrArg (·.w) mind
  have e4 : goB g C b.z.fallen b.z.w b = goB g C z.1.fallen (veilW C z.1.w) b := by rw [e5, e6]
  rw [play.eq_2, replyB_eq, e1, e2, e3, e4]
  rcases z.1.w.runs[c]? with _ | a
  · rw [Option.map_none, Option.elim_none, Option.elim_none]
  · rw [Option.map_some, Option.elim_some, Option.elim_some]
theorem play_go (mind : b.z = veil C z.1) {a q} (ha : z.1.w.runs[c]? = some a) (h : hearsAt z.1 c r (z.1.names c p) = some (.inr q)) :
    play g C (.move (.reply c r p)) b = goB g C z.1.fallen (veilW C z.1.w) b (veilP C a) c r (z.1.names c p) q := by
  rw [play_reply mind, ha, h, Option.elim_some, Option.elim_some, Sum.elim_inr]
theorem reply_stop (S : Set K g C) (good : Good K C z b y) (h : ∀ q, hearsAt z.1 c r (z.1.names c p) ≠ some (.inr q)) :
    Pair (Fits K C) (flagged (K.lazy g C) (.move (.reply c r p)) (z, false)) (lawWith (K.static g C) (play g C (.move (.reply c r p)) b) y) := by
  refine fits_of S good ?_
  rw [lazy_plain fun I ⟨_, _, _, ⟨q, e⟩, _⟩ => h q e, play_reply good.mind]
  rcases e : hearsAt z.1 c r (z.1.names c p) with _ | x | q
  · rw [through_none e]
    rcases z.1.w.runs[c]? with _ | a <;> refine Pair.pure (b := (some (Response.quiet, b), y)) ?_ <;> exact ⟨rfl, fun _ => ⟨b, rfl, good⟩⟩
  · obtain ⟨a, ha⟩ := @hears_inl (Bad.of z.1.fallen) G _ _ _ _ _ e
    rw [through_word ha e, ha]
    refine Pair.pure (b := (some (x, _), y)) ?_
    exact ⟨rfl, fun s => ⟨_, rfl, good.quiet ha s⟩⟩
  · exact (h q e).elim

variable {a a' : PrepRun G} {q : PreCommit G (PrepResult G)} {m : Message G} {v : ℕ → Common.Pair} {w₁ w₁' : World G}
theorem send_after (w : World G) (s k) : { w with runs := w.runs.set c (a.send s m k w.tags).1, tags := (a.send s m k w.tags).2 } =
    after w c a (.send s k) m := by
  simp only [after, ran, tagged, Run.send]
  split_ifs <;> rfl
theorem goB_eq {w₀ : World G} (hq : ∀ κ, q ≠ .done κ) : goB g C F w₀ b a c r p q = draws C w₀ (took a r).transcript >>= fun w =>
    (if a.party ∈ C ∧ Draws a then nth <$> sample (each 64 fun _ => dither a.transcript.task.roundingRow) else pure a.own.2) >>= fun v =>
    (if a.party ∉ C ∧ c ∉ b.slots then call (Move.reply c r (told C (ownAt F w (@heard (Bad.of F) G a r p v)) p)) else pure Response.quiet) >>= fun ρ =>
    let m := if a.party ∈ C then word (ownAt F w (@heard (Bad.of F) G a r p v)) q else body ρ
    pure (some (said q m, { b with z := { b.z with w := after w c (@heard (Bad.of F) G a r p v) q m } })) := by
  unfold goB
  congr 1; funext w
  cases q with
  | done κ => exact (hq κ rfl).elim
  | ask x k => exact x.elim
  | fail => dsimp only; split_ifs <;> rfl
  | send s k =>
    simp only [send_after]
    split_ifs <;> rfl
theorem Good.takes (good : Good K C z b y) (ha : z.1.w.runs[c]? = some a) (h : hearsAt z.1 c r p = some (.inr q)) :
    @Takes (Bad.of z.1.fallen) G Task.plan z.1.w c a r p q ∧ a.result = none := by
  letI := Bad.of z.1.fallen
  obtain ⟨a₀, T⟩ := Fallen.takes_of_hears good.sane.1.tidy h
  obtain rfl : a₀ = a := Option.some.inj (T.get.symm.trans ha)
  refine ⟨T, ?_⟩
  rcases e : a₀.result with _ | κ
  · rfl
  · obtain ⟨s, k, -, -, u, -⟩ := T.step
    rw [((good.sane.1.tidy.runs c a₀ ha).kept κ).1 e] at u; cases u
theorem Near.isSome {w w' : World G} {slots} (N : Near C F w w' slots) {I} (h : Read C w I) :
    (w.tables.lookup I).isSome ∧ (w'.tables.lookup I).isSome := by
  obtain ⟨T, hT, T', hT', -⟩ := N.read I h
  exact ⟨by rw [hT]; rfl, by rw [hT']; rfl⟩
/-- A party of C takes the reply, and the static game does not move. -/
theorem good_in (good : Good K C z b y) (ha : z.1.w.runs[c]? = some a) (hC : a.party ∈ C) (res : a.result = none)
    (hw : w₁ ∈ (drawP z.1.w (took a r).transcript).support)
    (sane : Stand.Sane { z.1 with w := after w₁ c (@heard (Bad.of z.1.fallen) G a r p v) q m }) :
    Good K C ({ z.1 with w := after w₁ c (@heard (Bad.of z.1.fallen) G a r p v) q m }, z.2)
      { b with z := { b.z with w := after (veilW C w₁) c (@heard (Bad.of z.1.fallen) G a r p v) q m } } y := by
  obtain ⟨e1, e2, e3, e4⟩ := drawP_support hw
  obtain ⟨a', ha'⟩ := good.near.get ha
  have R : Reset C z.1.w y.1 (after w₁ c (@heard (Bad.of z.1.fallen) G a r p v) q m) y.1 c a a' (ran (@heard (Bad.of z.1.fallen) G a r p v) q m) a' :=
    ⟨⟨ha, ha'⟩, ⟨by rw [← e1]; rfl, (set_same ha').symm⟩, ran_party, fun u => by rw [ran_transcript]; exact sid_took u,
      fun I u => ⟨e4 I (good.near.isSome u).1, rfl⟩⟩
  refine good.world ?_ sane (R.near good.near ?_ (good.near.committed.trans e3.symm) (fun I u u' => ((R.read_inv u').elim u fun e => e.1 hC).elim)
    (fun I u => good.near.unread I fun u' => u (R.read u')) (fun _ _ => Iff.rfl) ?_)
    (R.buffer good.near good.buffer ⟨e3, rfl⟩ (fun u => ?_) fun u => (u res).elim) e3
  · rw [veil_after, veilP_in (a := @heard (Bad.of z.1.fallen) G a r p v) hC]
  · rw [good.near.tags, ← e2]
    show _ = List.filter _ (_ ++ _)
    rw [List.filter_append, (List.filter_eq_nil_iff (l := tagged _ q m)).2 fun x hx => by rw [tagged_party x hx]; exact fun u => of_decide_eq_true u hC, List.nil_append]
  · rw [if_pos (R.party ▸ hC)]; exact good.near.dummy ha ha' hC
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 u
    obtain ⟨x, x', κ, I, s⟩ := good.buffer.slot i c hi
    obtain rfl : x = a := Option.some.inj (s.run.1.symm.trans ha)
    exact (s.run.2.2 hC).elim
/-- A run whose static twin has passed takes the reply to its commit echo. -/
theorem Good.ends (S : Set K g C) (good : Good K C z b y) (ha : z.1.w.runs[c]? = some a) (hs : c ∈ b.slots) (h : hearsAt z.1 c r p = some (.inr q)) :
    a.party ∉ C ∧ 2 ≤ a.transcript.past.length ∧ ((∃ κ, q = .done κ) ∨ q = .fail) := by
  letI := Bad.of z.1.fallen
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hs
  obtain ⟨x, x', κ, I, s⟩ := good.buffer.slot i c hi
  obtain rfl : x = a := Option.some.inj (s.run.1.symm.trans ha)
  obtain ⟨e, he, e1, e2, -⟩ := s.mate
  have sid : x.transcript.sid = some I := (good.near.like s.run.1 s.run.2.1 s.run.2.2).2.2.1.symm.trans s.kept.2
  have tidy := good.sane.1.tidy
  have f := tidy.runs c x ha
  have task : x.transcript.task = e.transcript.task := Transcript.t_of_rid (by rw [sid]; rfl) (sid.trans e2.symm)
  obtain ⟨u, M⟩ := World.TidyF.locked (good.sane.1.toTidy.ok S.fit) tidy he e1 (j := x.party)
    (mem_sdiff.2 ⟨task ▸ f.task.2, by rw [corrupt_of]; exact fun n => s.run.2.2 (good.sane.2 n)⟩)
  have m := (f.mate (past_of_sid sid)).1
  obtain rfl : u = x := by
    have := M.mate
    rw [World.peerRun, e2, ← sid] at this
    exact Option.some.inj (this.symm.trans m)
  obtain ⟨s', k, bd, -, v, -, rfl, -⟩ := (good.takes ha h).1.step
  have len := Fallen.log_length tidy ha v
  have n : e.transcript.past.length - 1 = u.transcript.past.length := by rw [← M.log, len]; rfl
  have := M.ends r r.list k s' (by rw [n, Transcript.upto_length]; exact v)
  refine ⟨s.run.2.2, by have := M.long.1; omega, ?_⟩
  rw [this]; split_ifs
  exacts [.inl ⟨κ, rfl⟩, .inr rfl]
theorem good_early (good : Good K C z b y) (ha : z.1.w.runs[c]? = some a) (hC : a.party ∉ C) (hs : c ∈ b.slots) (res : a.result = none)
    (past : a.transcript.past ≠ []) (sane : Stand.Sane { z.1 with w := after z.1.w c (@heard (Bad.of z.1.fallen) G a r p v) .fail m }) {m'} :
    Good K C ({ z.1 with w := after z.1.w c (@heard (Bad.of z.1.fallen) G a r p v) .fail m }, z.2)
      { b with z := { b.z with w := after (veilW C z.1.w) c (@heard (Bad.of z.1.fallen) G (veilP C a) r p 0) .fail m' } } y := by
  obtain ⟨a', ha'⟩ := good.near.get ha
  have R : Reset C z.1.w y.1 (after z.1.w c (@heard (Bad.of z.1.fallen) G a r p v) .fail m) y.1 c a a' (@heard (Bad.of z.1.fallen) G a r p v) a' :=
    ⟨⟨ha, ha'⟩, ⟨rfl, (set_same ha').symm⟩, rfl, sid_took, fun I u => ⟨rfl, rfl⟩⟩
  have rd {I} (h : Read C (after z.1.w c (@heard (Bad.of z.1.fallen) G a r p v) .fail m) I) : Read C z.1.w I :=
    (R.read_inv h).elim id fun e => ⟨a, List.mem_of_getElem? ha, hC, (sid_took past).symm.trans e.2⟩
  refine good.world ?_ sane (R.near good.near good.near.tags good.near.committed (fun I u u' => (u (rd u')).elim)
    (fun I u => good.near.unread I fun u' => u (R.read u')) (fun _ _ => Iff.rfl) ?_)
    (R.buffer good.near good.buffer ⟨rfl, rfl⟩ (fun _ => ⟨rfl, rfl⟩) fun u => (u res).elim) rfl
  · rw [veil_after, veil_heard hC]; rfl
  · have E := good.near.early ha ha' hC hs
    rw [if_neg (show (@heard (Bad.of z.1.fallen) G a r p v).party ∉ C from hC), if_pos hs]
    exact ⟨⟨E.party.1, E.party.2.1, E.party.2.2.trans (sid_took (r := r) past).symm⟩, E.named.trans (freeze_heard past fun _ _ => rfl).symm,
      fun e => (by cases e)⟩
/-- Both games have the streams of session I. -/
structure Drawn (C : Finset (Party G)) (w w' w₁ w₁' : World G) (I : SessionId G) : Prop where
  left : w₁.runs = w.runs ∧ w₁.tags = w.tags ∧ w₁.committed = w.committed
  right : w₁'.runs = w'.runs ∧ w₁'.tags = w'.tags ∧ w₁'.committed = w'.committed
  other : ∀ J, J ≠ I ∨ Read C w I → w₁.tables.lookup J = w.tables.lookup J ∧ w₁'.tables.lookup J = w'.tables.lookup J
  here : ∃ T ∈ w₁.tables.lookup I, ∃ T' ∈ w₁'.tables.lookup I, T = merge C T T'
theorem Drawn.read {w w' : World G} {I J} (D : Drawn C w w' w₁ w₁' I) (h : Read C w J) :
    w₁.tables.lookup J = w.tables.lookup J ∧ w₁'.tables.lookup J = w'.tables.lookup J :=
  D.other J (by by_cases e : J = I; exacts [.inr (e ▸ h), .inl e])
theorem good_out (good : Good K C z b y) (ha : z.1.w.runs[c]? = some a) (ha' : y.1.runs[c]? = some a') (hC : a.party ∉ C) (hs : c ∉ b.slots)
    (h : hearsAt z.1 c r p = some (.inr q)) {I} (hI : (took a r).transcript.sid = some I) (D : Drawn C z.1.w y.1 w₁ w₁' I)
    (sane : Stand.Sane { z.1 with w := after w₁ c (@heard (Bad.of z.1.fallen) G a r p v) q m }) :
    Good K C ({ z.1 with w := after w₁ c (@heard (Bad.of z.1.fallen) G a r p v) q m }, z.2)
      { b with z := { b.z with w := after (veilW C w₁) c (@heard (Bad.of z.1.fallen) G (veilP C a) r p 0) q m } }
      (after w₁' c (w₁.freeze z.1.fallen C (@heard (Bad.of z.1.fallen) G a r p v)) q m, y.2) := by
  obtain ⟨T, res⟩ := good.takes ha h
  have R : Reset C z.1.w y.1 (after w₁ c (@heard (Bad.of z.1.fallen) G a r p v) q m)
      (after w₁' c (w₁.freeze z.1.fallen C (@heard (Bad.of z.1.fallen) G a r p v)) q m) c a a' (ran (@heard (Bad.of z.1.fallen) G a r p v) q m)
      (ran (w₁.freeze z.1.fallen C (@heard (Bad.of z.1.fallen) G a r p v)) q m) :=
    ⟨⟨ha, ha'⟩, ⟨by rw [← D.left.1]; rfl, by rw [← D.right.1]; rfl⟩, ran_party, fun u => by rw [ran_transcript]; exact sid_took u,
      fun J u => D.read u⟩
  have sid : (ran (@heard (Bad.of z.1.fallen) G a r p v) q m).transcript.sid = some I := by rw [ran_transcript]; exact hI
  have rd : Read C (after w₁ c (@heard (Bad.of z.1.fallen) G a r p v) q m) I := ⟨_, List.mem_of_getElem? R.new.1, R.party ▸ hC, sid⟩
  refine good.world ?_ sane (R.near good.near ?_ (D.right.2.2.trans (good.near.committed.trans D.left.2.2.symm)) (fun J u u' => ?_)
    (fun J u => ?_) (fun _ _ => Iff.rfl) ?_) (R.buffer good.near good.buffer ⟨D.left.2.2, D.right.2.2⟩ (fun u => (hs u).elim) fun u => (u res).elim) D.left.2.2
  · rw [veil_after, veil_heard hC]
  · show _ ++ _ = List.filter _ (_ ++ _)
    rw [List.filter_append, (List.filter_eq_self (l := tagged _ q m)).2 fun x hx => by rw [tagged_party x hx]; exact decide_eq_true hC,
      tagged_freeze, D.right.2.1, D.left.2.1, good.near.tags]
  · obtain rfl : J = I := Option.some.inj (((R.read_inv u').resolve_left u).2.symm.trans sid)
    exact D.here
  · exact (D.other J (.inl fun e => u (e ▸ rd))).2.trans (good.near.unread J fun u' => u (R.read u'))
  · rw [if_neg (R.party ▸ hC), if_neg hs, freeze_tables (w₂ := after w₁ c _ q m) (w := w₁) fun _ _ => rfl, ran_freeze]
    refine ⟨rfl, fun _ => rfl, fun s k e _ => ?_⟩
    have e' : steps Task.plan (ran (w₁.freeze z.1.fallen C (@heard (Bad.of z.1.fallen) G a r p v)) q m) = steps Task.plan a := by
      simp only [steps, ran_transcript, ran_party]; rfl
    rw [e', ran_transcript, show (w₁.freeze z.1.fallen C (@heard (Bad.of z.1.fallen) G a r p v)).transcript.gots = _ from
      @Transcript.gots_cons (Bad.of z.1.fallen) G _ _ _, @Takes.after (Bad.of z.1.fallen) G _ _ _ _ _ _ _ T] at e
    rw [e]; rfl
theorem go_lookup (w : World G) (I J : SessionId G) (T : Table G) :
    (retable w I T).tables.lookup J = if J = I then some T else w.tables.lookup J := by
  have key : ∀ l : List (SessionId G × Table G), (l.map fun y => if y.1 = I then (I, T) else y).lookup J =
      if J = I then (l.lookup J).map fun _ => T else l.lookup J := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨I', T'⟩ := x
      by_cases e : I' = I <;> by_cases e' : J = I' <;> by_cases e'' : J = I <;> simp_all [List.lookup_cons, beq_eq_decide]
  simp only [retable]
  split_ifs with h e e
  · subst e; rw [key, if_pos rfl]; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h; rw [hx]; rfl
  · rw [key, if_neg e]
  · subst e; simp
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e]
theorem go_same {w : World G} {I T} (n : (w.tables.map (·.1)).Nodup) (h : w.tables.lookup I = some T) : retable w I T = w := by
  have key : ∀ l : List (SessionId G × Table G), (l.map (·.1)).Nodup → l.lookup I = some T → (l.map fun y => if y.1 = I then (I, T) else y) = l := by
    intro l n h
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨I', T'⟩ := x
      rw [List.map_cons, List.nodup_cons] at n
      by_cases e : I' = I
      · subst e
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
        rw [List.map_cons, if_pos rfl, h]
        congr 1
        conv_rhs => rw [← List.map_id l]
        exact List.map_congr_left fun y hy => if_neg fun u => n.1 (List.mem_map.2 ⟨y, hy, u⟩)
      · rw [List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm e)] at h
        rw [List.map_cons, if_neg e, ih n.2 h]
  simp only [retable, h, Option.isSome_some, if_true, key _ n h]
theorem go_veil (w : World G) (I) (T T' : Table G) : veilW C (retable w I (merge C T T')) = veilW C (retable w I T) := by
  have e : veilT C (merge C T T') = veilT C T := by
    funext x x'; simp only [veilT, merge]; split_ifs <;> rfl
  simp only [veilW, retable]
  split_ifs
  · simp only [List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => by simp only [Function.comp]; split_ifs <;> simp only [e]
  · simp only [List.map_cons, e]
theorem go_draw {w : World G} {d : Transcript G} {I} (n : (w.tables.map (·.1)).Nodup) (hI : d.sid = some I) :
    drawP w d = ((w.tables.lookup I).elim (unif (Table G)) pure).map (retable w I) := by
  rcases e : w.tables.lookup I with _ | T
  · rw [drawP_new hI e]; congr 1; funext T; simp only [retable, e]; rfl
  · rw [drawP_old hI (by rw [e]; rfl)]
    exact ((PMF.pure_map _ _).trans (congrArg _ (go_same n e))).symm
theorem go_seq {σ α β : Type} {h : (x : Move G) → σ → PMF (x.Reply × σ)} (u : Calls G α) (f : α → Calls G β) (s : σ) :
    lawWith h (u >>= f) s = (lawWith h u s).bind fun y => lawWith h (f y.1) y.2 := lawWith_bind ..
theorem go_call {σ β : Type} {h : (x : Move G) → σ → PMF (x.Reply × σ)} (c r p) (f : Response G → Calls G β) (s : σ) :
    lawWith h ((call (Move.reply c r p) : Calls G (Response G)) >>= f) s = (h (.reply c r p) s).bind fun y => lawWith h (f y.1) y.2 := rfl
theorem settle_map {U : Above G} {μ : Mode G (Laws U)} {s : U.σ} {β : Type} {f : (Response G × World G) × U.σ → β} {w : World G} (hq : ∀ κ, q ≠ .done κ) :
    (@World.settle (Bad.of F) G _ _ w μ c a q s).map f = PMF.pure (f ((said q (word (ownAt F w a) q), after w c a q (word (ownAt F w a) q)), s)) :=
  (congrArg (PMF.map f) (settle_after μ s hq)).trans (PMF.pure_map ..)
/-- The two games after their draws of streams, where a party outside C takes the reply. -/
theorem pair_out (good : Good K C z b y) (ha : z.1.w.runs[c]? = some a) (ha' : y.1.runs[c]? = some a') (hC : a.party ∉ C) (hs : c ∉ b.slots)
    (h : hearsAt z.1 c r p = some (.inr q)) (hq : ∀ κ, q ≠ .done κ) {I} (hI : (took a r).transcript.sid = some I) (D : Drawn C z.1.w y.1 w₁ w₁' I) :
    Pair (fun (l : Response G × Stand G × τ) (r : Option (Response G × Mind G) × World G × Held G × τ) =>
        l.2.1.w.committed = z.1.w.committed ∧ (l.2.1.Sane → ∃ b, r.1 = some (l.1, b) ∧ Good K C l.2 b r.2))
      ((dithP a).bind fun v => (@World.settle (Bad.of z.1.fallen) G _ _ w₁ (K.liveMode g C z.1.fallen) c (@heard (Bad.of z.1.fallen) G a r p v) q
        (z.1.s, z.2)).map fun y => (y.1.1, { z.1 with w := y.1.2, s := y.2.1 }, y.2.2))
      (((dithP a').bind fun v => (@World.settle (Bad.of C) G _ _ w₁' (K.heldMode g C) c (@heard (Bad.of C) G a' r
        (told C (ownAt z.1.fallen (veilW C w₁) (@heard (Bad.of z.1.fallen) G (veilP C a) r p 0)) p) v) q y.2).map fun y => (y.1.1, y.1.2, y.2)).bind
        fun ρ => PMF.pure (some (said q (body ρ.1),
          { b with z := { b.z with w := after (veilW C w₁) c (@heard (Bad.of z.1.fallen) G (veilP C a) r p 0) q (body ρ.1) } }), ρ.2)) := by
  have tw := good.near.twin ha ha' hC hs
  have e : dithP a' = dithP a := by simp only [dithP, Draws, tw.transcript, tw.party, tw.own]; rfl
  rw [e, PMF.bind_bind]
  refine Pair.draw _ fun v _ => ?_
  obtain ⟨T, hT, T', hT', m⟩ := D.here
  rw [heard_twin good.sane.2 hC tw fun J hJ => (D.read ⟨a, List.mem_of_getElem? ha, hC, hJ⟩).1]
  refine (congrArg₂ (Pair _) (settle_map hq) ((congrArg (PMF.bind · _) (settle_map hq)).trans (PMF.pure_bind ..))).mpr (Pair.pure ?_)
  rw [own_frozen (a := @heard (Bad.of z.1.fallen) G a r p v) good.sane.2 hC hI hT hT' m]
  refine ⟨D.left.2.2, fun s => ⟨_, ?_, good_out good ha ha' hC hs h hI D s⟩⟩
  simp only [after_body.1, (after_body (w := w₁) (c := c) (a := a)).2]
theorem go_out (good : Good K C z b y) (ha : z.1.w.runs[c]? = some a) (hC : a.party ∉ C) (hs : c ∉ b.slots)
    (h : hearsAt z.1 c r (z.1.names c p) = some (.inr q)) (hq : ∀ κ, q ≠ .done κ) :
    Pair (fun (l : Response G × Stand G × τ) (r : Option (Response G × Mind G) × World G × Held G × τ) =>
        l.2.1.w.committed = z.1.w.committed ∧ (l.2.1.Sane → ∃ b, r.1 = some (l.1, b) ∧ Good K C l.2 b r.2))
      (K.lazy g C (.move (.reply c r p)) z)
      (lawWith (K.static g C) (goB g C z.1.fallen (veilW C z.1.w) b (veilP C a) c r (z.1.names c p) q) y) := by
  obtain ⟨a', ha'⟩ := good.near.get ha
  have tw := good.near.twin ha ha' hC hs
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 ((@Transcript.rid_isSome (Bad.of C) G (took a r).transcript).2 (List.cons_ne_nil _ _))
  have hI' : (took a' r).transcript.sid = some I := by simp only [took, tw.transcript]; exact hI
  have e0 : (took (veilP C a) r).transcript = (took a r).transcript := by simp only [took, veilP_transcript]
  have e1 : (veilP C a).own.2 = 0 := by rw [veilP_out hC]
  have law : lawWith (K.static g C) (goB g C z.1.fallen (veilW C z.1.w) b (veilP C a) c r (z.1.names c p) q) y =
      (drawP z.1.w (took a r).transcript).bind fun w₁ => (drawP y.1 (took a' r).transcript).bind fun w₁' =>
      ((dithP a').bind fun v => (@World.settle (Bad.of C) G _ _ w₁' (K.heldMode g C) c (@heard (Bad.of C) G a' r
        (told C (ownAt z.1.fallen (veilW C w₁) (@heard (Bad.of z.1.fallen) G (veilP C a) r (z.1.names c p) 0)) (z.1.names c p)) v) q y.2).map
          fun y => (y.1.1, y.1.2, y.2)).bind fun ρ => PMF.pure (some (said q (body ρ.1), { b with z := { b.z with
            w := after (veilW C w₁) c (@heard (Bad.of z.1.fallen) G (veilP C a) r (z.1.names c p) 0) q (body ρ.1) } }), ρ.2) := by
    rw [goB_eq hq, go_seq, e0, law_draws_veil, PMF.bind_map]
    congr 1; funext w₁
    simp only [Function.comp, veilP_party, hC, false_and, if_false, pure_bind, e1, not_false_eq_true, hs, and_self, if_true]
    have sg := static_go (K := K) (g := g) (s := y.2) ha' (good.near.hears good.sane.2 ha hC hs h (p' := told C (ownAt z.1.fallen (veilW C w₁)
      (@heard (Bad.of z.1.fallen) G (veilP C a) r (z.1.names c p) 0)) (z.1.names c p)) rfl rfl)
    refine (go_call ..).trans ((congrArg (PMF.bind · _) sg).trans ?_)
    exact PMF.bind_bind ..
  rw [law]
  by_cases rd : Read C z.1.w I
  · rw [lazy_plain fun J ⟨x, hx, _, _, u, v⟩ => by
        obtain rfl : x = a := Option.some.inj (hx.symm.trans ha)
        exact v (Option.some.inj (hI.symm.trans u) ▸ rd),
      through_go ha h, drawP_old hI (good.near.isSome rd).1, drawP_old hI' (good.near.isSome rd).2, PMF.pure_bind, PMF.pure_bind, PMF.pure_bind]
    exact pair_out good ha ha' hC hs h hq hI ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, good.near.read I rd⟩
  · have op : ∃ I, Opens C z.1 c r p I := ⟨I, a, ha, hC, ⟨q, h⟩, hI, rd⟩
    have ch : op.choose = I := by
      obtain ⟨x, hx, _, _, u, _⟩ := op.choose_spec
      obtain rfl : x = a := Option.some.inj (hx.symm.trans ha)
      exact Option.some.inj (u.symm.trans hI)
    have un := good.near.unread I rd
    rw [Kit.lazy, fresh, dif_pos op, ch, go_draw (@World.TidyF.tables G (Bad.of z.1.fallen) _ _ good.sane.1.tidy) hI, drawP_new hI' un, PMF.bind_map]
    refine (congrArg (Pair _ · _) (PMF.bind_bind ..)).mpr (Pair.draw _ fun T _ => ?_)
    simp only [Function.comp]
    rw [PMF.bind_map]
    refine (congrArg (Pair _ · _) (PMF.bind_bind ..)).mpr (Pair.draw _ fun T' _ => ?_)
    refine (congrArg (Pair _ · _) (PMF.pure_bind ..)).mpr ?_
    have l : (retable z.1.w I (merge C T T')).tables.lookup I = some (merge C T T') := by rw [go_lookup, if_pos rfl]
    refine (congrArg (Pair _ · _) (through_go (K := K) (g := g) (C := C) (z := ({ z.1 with w := retable z.1.w I (merge C T T') }, z.2)) ha h)).mpr ?_
    rw [drawP_old hI (by rw [l]; rfl), PMF.pure_bind, ← go_veil _ _ T T']
    refine pair_out good ha ha' hC hs h hq hI ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun J u => ?_, _, l, T', by simp, ?_⟩
    · have n := u.resolve_right rd
      exact ⟨by rw [go_lookup, if_neg n], by simp only [List.lookup_cons, beq_eq_false_iff_ne.2 n]⟩
    · funext x x'; simp only [merge]; split_ifs <;> rfl
theorem reply_go (S : Set K g C) (good : Good K C z b y) {q} (h : hearsAt z.1 c r (z.1.names c p) = some (.inr q)) (hq : ∀ κ, q ≠ .done κ) :
    Pair (Fits K C) (flagged (K.lazy g C) (.move (.reply c r p)) (z, false)) (lawWith (K.static g C) (play g C (.move (.reply c r p)) b) y) := by
  obtain ⟨a, ha, -⟩ := (@hears_inr (Bad.of z.1.fallen) G _ _ _ _ _).1 h
  refine fits_of S good ?_
  rw [play_go good.mind ha h]
  have res := (good.takes ha h).2
  by_cases hC : a.party ∈ C
  · rw [lazy_plain fun J ⟨x, hx, u, _⟩ => u (Option.some.inj (hx.symm.trans ha) ▸ hC), through_go ha h, veilP_in hC, goB_eq hq,
      go_seq, law_draws_veil, PMF.bind_map]
    refine Pair.draw _ fun w₁ hw => ?_
    simp only [Function.comp]
    rw [go_seq, law_dith hC, PMF.bind_map]
    refine Pair.draw _ fun v _ => ?_
    simp only [Function.comp, hC, not_true, false_and, if_false, pure_bind, if_true]
    rw [own_veil (a := @heard (Bad.of z.1.fallen) G a r (z.1.names c p) v) hC]
    refine (congrArg (Pair _ · _) (settle_map hq)).mpr (Pair.pure (b := (some (_, _), y)) ?_)
    exact ⟨(drawP_support hw).2.2.1, fun s => ⟨_, rfl, good_in good ha hC res hw s⟩⟩
  by_cases hs : c ∈ b.slots
  · obtain ⟨-, n, e⟩ := good.ends S ha hs h
    obtain rfl := e.resolve_left fun ⟨κ, u⟩ => hq κ u
    have past : a.transcript.past ≠ [] := fun u => by rw [u] at n; cases n
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 ((@Transcript.rid_isSome (Bad.of C) G a.transcript).2 past)
    have rd : Read C z.1.w I := ⟨a, List.mem_of_getElem? ha, hC, hI⟩
    have hI' := (sid_took (r := r) past).trans hI
    have e0 : (took (veilP C a) r).transcript = (took a r).transcript := by simp only [took, veilP_transcript]
    have e1 : (veilP C a).own.2 = 0 := by rw [veilP_out hC]
    rw [lazy_plain fun J ⟨x, hx, _, _, u, v⟩ => by
        obtain rfl : x = a := Option.some.inj (hx.symm.trans ha)
        exact v (Option.some.inj (hI'.symm.trans u) ▸ rd),
      through_go ha h, goB_eq hq, go_seq, e0, law_draws_veil, drawP_old hI' (good.near.isSome rd).1, dithP_not fun u => by have := u.1; omega,
      PMF.pure_bind, PMF.pure_bind, PMF.pure_map, PMF.pure_bind]
    simp only [veilP_party, hC, false_and, if_false, pure_bind, e1, hs, not_true, and_false]
    refine (congrArg (Pair _ · _) (settle_map hq)).mpr (Pair.pure (b := (some (_, _), y)) ?_)
    exact ⟨rfl, fun s => ⟨_, rfl, good_early good ha hC hs res past s⟩⟩
  · exact go_out good ha hC hs h hq
end MoulinHelped.Adaptive.Wrap
