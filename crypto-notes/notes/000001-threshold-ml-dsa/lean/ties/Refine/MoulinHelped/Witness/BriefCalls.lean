import Refine.MoulinHelped.Witness.BriefBytes
import Refine.MoulinHelped.Witness.BriefClaim
import Refine.MoulinHelped.Witness.Gates
import Refine.MoulinHelped.Proof.Short.Online
open MoulinMajority MoulinHelped
/-! # What the code's states hold at the first and at the last call of a four-round phase -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common moulin_majority Aeneas.Std
section
variable {G : MoulinHelped.Setup} {k : MoulinHelped.Kit G} {X : Tables} {w : World G} {u : Fin 2 → Fin 64 → Fin 256}

theorem Made.step {log x y P} (h : Made k X log w x y P) (x' u) : Made k X (⟨x', (World.move k X u x' w).1⟩ :: log) (World.move k X u x' w).2 x y P :=
  let ⟨l, v, u', a, b, c, d⟩ := h; ⟨l, v, u', a, b, c, d.tail ⟨x', u, rfl⟩⟩
theorem move_up (x : Call G) : (⟨(entryUp ⟨x, (World.move k X u x w).1⟩).1, (World.move (kitUp k) X u (entryUp ⟨x, (World.move k X u x w).1⟩).1 w.up).1⟩ :
      Σ x : Call (roomy G), x.Reply) = entryUp ⟨x, (World.move k X u x w).1⟩ ∧
    (World.move (kitUp k) X u (entryUp ⟨x, (World.move k X u x w).1⟩).1 w.up).2 = (World.move k X u x w).2.up := by
  have go (x' : Call (roomy G)) {y w'} (e : World.move (kitUp k) X u x' w.up = (y, w')) :
      (⟨x', (World.move (kitUp k) X u x' w.up).1⟩ : Σ x : Call (roomy G), x.Reply) = ⟨x', y⟩ ∧ (World.move (kitUp k) X u x' w.up).2 = w' := by
    rw [e]; exact ⟨rfl, rfl⟩
  cases x with
  | ora z => exact go (.ora z) rfl
  | fn f => exact go (.fn f) rfl
  | committee ρ y => exact go (.committee ρ y) (enrol_up ρ y)
  | start j t => exact go (.start j t) (ite_up Iff.rfl (start_up (w := { w with count := w.count.after j t }) ..) rfl)
  | reply c y => exact go (.reply c y) (ite_up Iff.rfl (reply_up ..) rfl)
  | stop c => exact go (.stop c) (stop_up c)
  | sign c r => exact go (.sign c r) (ite_up Iff.rfl (sign_up ..) rfl)
theorem Onward.up {a b : Log G × World G} (h : Onward k X a b) : Onward (kitUp k) X (a.1.map entryUp, a.2.up) (b.1.map entryUp, b.2.up) := by
  induction h with
  | refl => exact .refl
  | tail _ s ih =>
    obtain ⟨x, u, rfl⟩ := s
    exact ih.tail ⟨_, u, Prod.ext (congrArg (· :: _) (move_up x).1.symm) (move_up x).2.symm⟩
theorem Made.up_sign {log c r y} {P : World G → Prop} {Q : World (roomy G) → Prop} (h : Made k X log w (.sign c r) y P) (e : ∀ v, P v → Q v.up) :
    Made (kitUp k) X (log.map entryUp) w.up (.sign c r) y Q := by
  obtain ⟨l, v, u', a, b, rfl, d⟩ := h
  have m : World.move (kitUp k) X u' (.sign c r) v.up = pairUp (World.move k X u' (.sign c r) v) := ite_up Iff.rfl (sign_up ..) rfl
  exact ⟨_, v.up, u', a.up, e v b, by rw [m], by rw [m]; exact d.up⟩
theorem Made.up_reply {log c r y} {P : World G → Prop} {Q : World (roomy G) → Prop} (h : Made k X log w (.reply c r) y P) (e : ∀ v, P v → Q v.up) :
    Made (kitUp k) X (log.map entryUp) w.up (.reply c r) y Q := by
  obtain ⟨l, v, u', a, b, rfl, d⟩ := h
  have m : World.move (kitUp k) X u' (.reply c r) v.up = pairUp (World.move k X u' (.reply c r) v) := ite_up Iff.rfl (reply_up ..) rfl
  exact ⟨_, v.up, u', a.up, e v b, by rw [m], by rw [m]; exact d.up⟩
theorem Carries.up {b j key s n c i} (h : Carries X b j key s n c i w) : Carries (G := roomy G) X b j key s n c i w.up := by
  obtain ⟨e, he, e1, ⟨z, z1, z2, z3, z4⟩, r⟩ := h
  exact ⟨e.up, by rw [Option.mem_def, at_up, he]; rfl, e1, ⟨z.up, congrArg (Option.map Owned.up) z1, List.mem_map_of_mem z2, z3, reads_up.2 z4⟩, r⟩
theorem Accepts.up {c b y m} (h : Accepts X c b y m w) : Accepts X c b y m w.up := by
  obtain ⟨e, he, e', he', r⟩ := h
  exact ⟨e.up, by rw [Option.mem_def, at_up, he]; rfl, e'.up, by rw [Option.mem_def, at_up, he']; rfl, r⟩

/-- Session i is a four-round phase on the batch b, or has ended. -/
def Briefing (w : World G) (i b : ℕ) : Prop := ∃ e ∈ w.sessions[i]?, (∃ s, e.stands = .briefs b s) ∨ e.stands = .ended
theorem Briefing.set {i b c : ℕ} {w' : World G} {e₁} (h : Briefing w i b) (a : w'.sessions = w.sessions.set c e₁)
    (ok : c = i → (∃ s, e₁.stands = .briefs b s) ∨ e₁.stands = .ended) : Briefing w' i b := by
  obtain ⟨e, he, st⟩ := h
  by_cases v : c = i
  · subst v; exact ⟨e₁, a ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 he).1, ok rfl⟩
  · exact ⟨e, a ▸ (List.getElem?_set_ne v).trans he, st⟩
theorem Briefing.at {i b : ℕ} {e} (h : Briefing w i b) (he : w.sessions[i]? = some e) : (∃ s, e.stands = .briefs b s) ∨ e.stands = .ended := by
  obtain ⟨e', he', st⟩ := h; cases he.symm.trans he'; exact st
theorem round_briefing {c e id y u i b} (he : w.sessions[c]? = some e) (h : Briefing w i b) : Briefing (w.round X c e id y u).2 i b := by
  have one {w' : World G} {e₁} (a : w'.sessions = w.sessions.set c e₁) (no : (∀ s, e.stands ≠ .briefs b s) ∧ e.stands ≠ .ended) : Briefing w' i b :=
    h.set a fun v => by subst v; exact ((h.at he).elim (fun ⟨s, q⟩ => no.1 s q) no.2).elim
  have two {b' : ℕ} {e' : Session G} {x x' s} (hb : w.sessions[b']? = some e') (rd : e'.stands = .ready x) (ok : c = i → (∃ z, s = .briefs b z) ∨ s = .ended) :
      Briefing (World.put { w with sessions := w.sessions.set b' { e' with stands := .ready x' } } c e s) i b :=
    (h.set (w' := { w with sessions := w.sessions.set b' { e' with stands := .ready x' } }) rfl fun v => by
      subst v; rcases h.at hb with ⟨_, q⟩ | q <;> cases rd.symm.trans q).set rfl ok
  rcases e with ⟨j, t, base, st, i'⟩
  cases st <;> simp only [World.round]
  case key | move | batch =>
    refine after_cases (P := fun r => Briefing r.2 i b) h ?_
    rintro ⟨(_ | ⟨_ | _, _⟩) | _, _⟩ <;> exact one rfl ⟨nofun, nofun⟩
  case confirmKey | confirmMove =>
    refine after_cases (P := fun r => Briefing r.2 i b) h ?_
    rintro (_ | _) <;> exact one rfl ⟨nofun, nofun⟩
  case signs =>
    split
    · rename_i hb
      refine after_cases (P := fun r => Briefing r.2 i b) h ?_
      rintro ⟨(_ | _) | _, _, _⟩ <;> exact two hb rfl fun v => by subst v; rcases h.at he with ⟨_, q⟩ | q <;> cases q
    · exact h
  case briefs b₀ s₀ =>
    have same (v : c = i) : b₀ = b := by subst v; rcases h.at he with ⟨_, q⟩ | q <;> cases q; rfl
    split
    · rename_i hb
      refine after_cases (P := fun r => Briefing r.2 i b) h ?_
      rintro ⟨(_ | _) | _, _, _⟩
      exacts [two hb rfl fun v => .inl ⟨_, by rw [same v]⟩, two hb rfl fun _ => .inr rfl, two hb rfl fun v => .inl ⟨_, by rw [same v]⟩]
    · exact h
  all_goals exact h
theorem reply_briefing {c y i b} (h : Briefing w i b) : Briefing (World.move k X u (.reply c y) w).2 i b := by
  simp only [World.move]
  split
  swap; · exact h
  unfold World.reply
  split
  · exact h
  rename_i e he
  dsimp only
  split
  · exact h.set rfl fun _ => .inr rfl
  have r := round_briefing (X := X) (id := e.id.getD (List.ofFn (X.call (.hash (sessionInput e.task y))))) (y := y) (u := Rust.arr _ (u 0)) he h
  dsimp only
  split
  swap; · exact r
  obtain ⟨x, hx, st⟩ := r
  by_cases v : c = i
  · subst v; exact ⟨{ x with id := some _ }, by rw [Option.mem_def, List.getElem?_modify_eq, hx]; rfl, st⟩
  · exact ⟨x, by rw [Option.mem_def, List.getElem?_modify_ne _ _ v]; exact hx, st⟩
theorem sign_briefing {c r} (kind : part r 3 = [1]) : let z := World.move k X u (.sign c r) w
    (∀ i b, Briefing w i b → Briefing z.2 i b) ∧ (z.2.sessions.length = w.sessions.length ∨ Briefing z.2 w.sessions.length c) ∧
      (z.1 ≠ none → ∃ e ∈ w.sessions[c]?, ∃ x, e.stands = .ready x) := by
  simp only [World.move]
  split
  swap; · exact ⟨fun _ _ h => h, .inl rfl, fun h => (h rfl).elim⟩
  unfold World.sign
  split
  swap; · exact ⟨fun _ _ h => h, .inl rfl, fun h => (h rfl).elim⟩
  rename_i j t base b₀ i₀ he
  have put (s) (i b) (h : Briefing w i b) : Briefing (w.put c ⟨j, t, base, .ready b₀, i₀⟩ s) i b :=
    h.set rfl fun v => by subst v; rcases h.at he with ⟨_, q⟩ | q <;> cases q
  have last (x y : Session G) : (w.sessions.set c x ++ [y])[w.sessions.length]? = some y := by simp
  dsimp only
  rw [if_pos kind]
  refine after_cases (P := fun z => (∀ i b, Briefing w i b → Briefing z.2 i b) ∧ (z.2.sessions.length = w.sessions.length ∨ Briefing z.2 w.sessions.length c) ∧
    (z.1 ≠ none → ∃ e ∈ w.sessions[c]?, ∃ x, e.stands = .ready x)) ⟨fun _ _ h => h, .inl rfl, fun h => (h rfl).elim⟩ ?_
  rintro ⟨⟨s, m⟩ | _, b'⟩
  · exact ⟨fun i b h => let ⟨e, u, st⟩ := put (.ready b') i b h; ⟨e, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1).trans u, st⟩,
      .inr ⟨_, last .., .inl ⟨_, rfl⟩⟩, fun _ => ⟨_, he, _, rfl⟩⟩
  · exact ⟨put _, .inl (by simp [World.put]), fun _ => ⟨_, he, _, rfl⟩⟩
/-- The call of a four-round phase that returns gives what the move shows. -/
theorem brief_shows {c b y e e' s x res after} (he : w.sessions[c]? = some e) (st : e.stands = .briefs b s) (id : e.id ≠ none) (hb : w.sessions[b]? = some e')
    (rd : e'.stands = .ready x) (ly : y.length < 2 ^ 60) (call : moulin_helped.short.Short.round (X := X.ext) s x (slice y) = .ok (res, after)) :
    (World.move k X u (.reply c y) w).1 = match res with
      | .Ok (.Send m) | .Ok (.Done _ m) => some (Rust.bytes m.val) | .Err a => heard a := by
  obtain ⟨j, t, base, _, i⟩ := e
  obtain ⟨j', t', base', _, i'⟩ := e'
  cases st; cases rd
  simp only [World.move, if_pos ly, World.reply, he, if_neg fun v : _ ∧ _ => id v.1, World.round, hb, call, after_ok]
  rcases res with (_ | _) | _ <;> rfl
/-- A ready batch holds the points of the run that its link names. -/
theorem Tied.batch {Signs n t s} (T : Tied k X Short.Ready Signs n w t s) {c i : ℕ} {e : Session G} {r : Seen G} {x : moulin_helped.deposit.Ready}
    {l : Link G} {a : OnlineRun G} {p : ReadyBatch} {img} (he : w.sessions[c]? = some e) (rd : e.stands = .ready x)
    (hr : t.2[c]? = some r) (nd : r.dropped = false) (hl : s.1.1.links[c]? = some l) (hi : l.runBelow = .inr i) (ha : s.1.2.2.2.runs[i]? = some a)
    (hp : a.result = some (some p)) (im : p.image 0 = some img) :
    (∃ z ∈ e.base, ∃ y v, (z, y, v) ∈ w.shares.zip (s.1.1.stored.zip s.1.2.2.2.stored)) ∧ HoldsQ x.batch.s1.val 1280 (a.own.2 .key) ∧
      ¬ Keying e.task ∧ ∃ b, x.batch.attempts.val[0]? = some (some b) ∧ AttemptHolds b (a.own.2 (.nonce 0)) img ∧ HoldsP b.coin.val 121 (a.own.2 (.noise 0)) := by
  have S := (T.sessions c e r he hr).2.2.2.2
  unfold StandTie at S
  rw [rd] at S
  obtain ⟨nk, -, ⟨dr, -⟩ | ⟨-, H, keep, p', l', ⟨pub, R, -⟩, ⟨l₁, i₁, a₁, h1, -, -, h2, h3, -, ow, -, h4, -⟩, -, h5, LT, -⟩⟩ := S
  · exact absurd (nd.symm.trans dr) nofun
  cases hl.symm.trans h1; cases hl.symm.trans h5; cases hi.symm.trans h2; cases ha.symm.trans h3; cases hp.symm.trans h4
  obtain ⟨-, o, e1, e2⟩ := ow
  have same (z : Output) (u₁ : z ≠ .part) (u₂ : z ≠ .pad) : keep z = a.own.2 z := by
    rw [e1, e2, repaid, DepositPad.ready, DepositPad.ready, Function.update_of_ne u₁, Function.update_of_ne u₁, Function.update_of_ne u₂]
  have lt : 0 < x.batch.attempts.val.length := R.batch.count ▸ Nat.pos_of_ne_zero fun v => by rw [R.batch.beyond 0 v.le] at im; cases im
  have at0 := R.batch.attempts 0 lt
  rw [im] at at0
  refine ⟨?_, same .key nofun nofun ▸ R.batch.s1 nofun, nk, ?_⟩
  · have tt := LT.task.2
    revert tt; rcases e.base with _ | z
    · exact fun tt => (nk (.inl tt.2)).elim
    · exact fun ⟨_, ⟨y, v, m, _⟩, _⟩ => ⟨z, rfl, y, v, m⟩
  · rw [List.getElem?_eq_getElem lt, ← same (.nonce 0) nofun nofun, ← same (.noise 0) nofun nofun]
    generalize x.batch.attempts.val[0] = o at at0
    cases at0 with | some h => ?_
    refine ⟨_, rfl, ⟨h.mask nofun, ?_, h.image⟩, h.coin nofun⟩
    have e := h.statistic nofun
    rw [HoldsP, Rust.nats] at e ⊢
    rw [List.map_take, e, ← List.map_take, List.take_range, show min 2816 3072 = 2816 from rfl]
    exact List.map_congr_left fun i u => by simp only [ofP, Gate.gateOf, if_pos (List.mem_range.1 u)]
end

namespace Honest
open MoulinHelped.ByteMove MoulinHelped.ByteMove.Run MoulinHelped.ByteMove.Run.Sign
variable {X : Tables} {o} {rid : Common.Dig} {t : MoulinHelped.Task Tri} {own : Sit → OutputShares} {V : Bv o t own} {M ρ no past}
/-- On the sum of the third messages the session of a signer halts, or ends with its own test passed. -/
theorem last_step (k : Script.Kind t) (ks : t.signers = univ) (sd : Sound t) {s : OnState Tri} {c j i l} {p : Paused Tri (Last Bool)}
    (J : Joined X.K (fun _ => none) s c p) (hl : s.1.1.links[c]? = some l) (W : BLink rid t M V.c₀ ρ j i 2 l) (R : BRun V no past s.1.2.2 j i 2)
    (hk : ∀ r y, r.sum = sumOf (bf t 2) (V.B 2) → ∃ f, V.k 2 j r y = .send (V.f 3 j) f) (L : Line) :
    let e := next X (p.prog (some (commonOf t (bf t 2) (V.B 2) fun _ => zeros 64, privateOf t (bf t 2) (V.B 2) (fun _ _ => []) j))) L
    (∃ h L', e = .done (.error h) L') ∨ ∃ m H L', e = .done (.ok (.last m, H)) L' ∧ H.passed = true := by
  have fast {H : Here Tri} {l'} (h : s.1.1.links[c]? = some l') (S : Same l' H.l) (n : H.l.fast = false) : False := by
    cases hl.symm.trans h; exact nomatch (W.short.symm.trans S.short).trans n
  rcases J with ⟨_, _, ⟨_, _, _, _, _, h1, S, -, -, -, E, -⟩, -⟩ | ⟨_, _, _, _, ⟨_, _, _, _, _, h1, S, -, -, -, E, -⟩, -⟩ |
    ⟨_, _, -, ⟨_, _, _, _, _, h1, S, -, -, -, E, -⟩, -⟩ | ⟨_, keep, -, MS⟩
  iterate 3 exact (fast h1 S E.long).elim
  obtain ⟨l', i', a, kf, h1, S, -, h2, h3, h4, paid, hP, -, -, ⟨-, g2, -⟩, -⟩ : MirrorS X.K s c p keep := MS
  cases hl.symm.trans h1; cases W.at'.symm.trans h2
  obtain ⟨⟨a', ha, a1, -, a3, -⟩, wt, mk⟩ := R
  cases h3.symm.trans ha; cases h4.symm.trans wt
  have n : p.H.l.n = 21 := S.n.symm.trans W.n'
  have e : p.prog = shortK X p.H keep (V.k 2 j) closing := by
    funext g; unfold Paused.prog shortK
    rw [show p.go = _ from hP]; dsimp only; rw [map_eq_pure_bind]; rfl
  intro z
  simp only [z]
  rw [e, shortK_reply X p.H L keep _ _ (back_of_quiet X g2) _ _ (by omega)]
  rcases ht : p.H.testAt X _ _ with ⟨h, v⟩ | x
  · exact .inl ⟨_, _, rfl⟩
  have plain : ∀ f ∈ bf t 2, f ≠ .nonces ∧ ∀ a a', f ≠ .ciphertexts a a' := by simp [bf, fastRounds]
  have pj : p.H.l.party = j := S.party.symm.trans W.seat
  have ct := Walk.cut_eq (l := p.H.l) (b := V.B 2) (ν := fun _ => zeros 64) (ct := fun _ _ => []) (S.t.symm.trans W.task) (S.fields_eq.symm.trans (W.fields (by omega)))
    (fun _ => by simp [zeros]) fun a a' i m _ => ((plain _ m).2 _ _ rfl).elim
  rw [pj] at ct
  cases ct.symm.trans (p.H.cut_of_test X ht)
  have h : OnShort t j [0] 2 p.H := ⟨S.t.symm.trans W.task, pj, by rw [n, ← S.start]; exact (congrArg (· + 2) W.start).symm, by rw [← S.start]; exact W.start ▸ by decide,
    S.attempts.symm.trans W.tries, S.short.symm.trans W.short⟩
  dsimp only
  rw [if_neg fun u => by have := u.1; omega]
  set x := Walk.cutOf t (bf t 2) (V.B 2) (fun _ => zeros 64) (fun _ _ => []) j
  set common := commonOf t (bf t 2) (V.B 2) fun _ => zeros 64
  have sm : (p.H.landingAt X x common).r.sum = sumOf (bf t 2) (V.B 2) := (show _ = (l.common x s.1.1 0 common).sum from rfl).trans
    (congrArg (·.sum) (Walk.heard_eq (first := none) W.task rfl ⟨by rw [W.n']; omega, fun m => (plain _ m).1 rfl⟩ k.k))
  obtain ⟨f, ef⟩ := hk _ (p.H.landingAt X x common).lst sm
  obtain ⟨f', ef'⟩ := hk _ 0 sm
  have pd := paid (p.H.landingAt X x common).r
  rw [ef', W.n', W.start, a1, a3, mk] at pd
  obtain ⟨d1, d2, -⟩ := pd
  obtain ⟨h', lv⟩ := h.afterAt (X := X) L.host x common
  have b : Base t j [0] := ⟨sd, k.new, k.k, k.old ▸ mem_univ j, nofun, by simp, by simp, by simp⟩
  have live : ((p.H.afterAt X L.host x common).briefing X (V.f 3 j) keep).l.live = 1 := by
    refine Eq.trans ?_ (lv.trans (S.live.symm.trans (W.live (by omega))))
    show ((p.H.afterAt X L.host x common).staged (V.f 3 j).step).l.live = _
    revert d1; cases (V.f 3 j).step <;> first | exact fun _ => rfl | exact False.elim
  rw [ef, short_send]
  dsimp only
  rw [if_pos (((h'.briefing (X := X) (keep := keep) (V.f 3 j)).long (X := X) b (ks ▸ mem_univ j) (by omega) (fun _ => by omega) {}).1.2 rfl)]
  have fl : (p.H.afterAt X L.host x common).full = p.H.full := by
    simp only [Here.afterAt, Here.tailAt, show (p.H.landingAt X x common).n = p.H.l.n from rfl, if_neg (show p.H.l.n ≠ 0 by omega)]
  exact .inr ⟨_, _, _, rfl, decide_eq_true (show (V.f 3 j).holds (p.H.afterAt X L.host x common).full from fl ▸ d2.1 (V.holds 2 (by omega) j))⟩
variable {Ready Signs} {L : Low2 Run.Below o (Ideal.table rid)}
/-- The last call of a signer returns the verdict true. -/
theorem accepts_at (F : Fit' L X Ready Signs) (k : Script.Kind t) (ks : t.signers = univ) {d w m c b j i l e x u} (r : Rch X Ready Signs d (w, m)) (br : Briefing d.w c b)
    (he : d.t.2[c]? = some e) (nd : e.dropped = false) (on : e.online = true) (hl : w.links[c]? = some l) (W : BLink rid t M V.c₀ ρ j i 2 l)
    (R : BRun V no past (L.core m) j i 2) (hk : ∀ r y, r.sum = sumOf (bf t 2) (V.B 2) → ∃ f, V.k 2 j r y = .send (V.f 3 j) f)
    {a a'} (ea : a = commonOf t (bf t 2) (V.B 2) fun _ => zeros 64) (ea' : a' = privateOf t (bf t 2) (V.B 2) (fun _ _ => []) j)
    (len : a.length < 2 ^ 32 ∧ a'.length ≤ 2 ^ 56) (mv : (World.move kit X u (.reply c (framed a a')) d.w).1 = some x) (lx : 1 < x.length) :
    Accepts X c b (framed a a') x d.w := by
  obtain ⟨n, -, T⟩ := r
  obtain ⟨es, hs, ⟨s, st⟩ | st⟩ := br
  swap
  · have P := T.extra.placed c es e hs he
    unfold Placed at P; rw [st] at P
    exact nomatch nd.symm.trans (P on)
  have S := (T.sessions c es e hs he).2.2.2.2
  unfold StandTie at S; rw [st] at S
  obtain ⟨-, id, e', he', bt, rd, ⟨dr, -⟩ | ⟨H, keep, p, p', f, A, hb, e1, e2, e3, ⟨-, pp, l', rfl, J, -⟩, -⟩⟩ := S
  · exact nomatch nd.symm.trans dr
  have ly : (framed a a').length < 2 ^ 60 := by simp [framed, Rust.le_length]; omega
  obtain ⟨R₁, R₂⟩ := F.env.online.shortRounds bt H keep p p' hb e1 e2 e3
  obtain ⟨⟨res, after⟩, call, -⟩ := WP.spec_imp_exists (R₂ s _ (slice (framed a a')) A)
  have sp := R₁.waits s _ (slice (framed a a')) (Rust.arr 64#usize 0) { host := ⟨0, 3, fun _ => Rust.fixed 64 (Rust.arr 64#usize 0).val⟩ } A
    ⟨rfl, rfl, nofun, rfl, fun n u => by obtain rfl : n = 0 := by simpa using u
                                         rfl⟩
  have sh := mv.symm.trans (brief_shows hs st id he' rd ly call)
  rw [call, bytes_of_slice F.env.bits ly, show unframe (framed a a') = (a, a') from Coordinator.unframe_le len.1, ea, ea', ← bind_pure_comp, bind_tc_ok] at sp
  replace sp := (WP.spec_ok _).1 sp
  rw [F.core] at R
  rcases last_step k ks ⟨F.env.laid.ok, k.ok, F.env.bits⟩ J hl W R hk _ with ⟨h, L', q⟩ | ⟨z, H', L', q, ok⟩ <;> rw [q] at sp
  · obtain ⟨y, rfl, -⟩ := sp
    cases y <;> cases sh <;> exact absurd lx (by simp)
  · obtain ⟨y, v, rfl, ⟨-, rfl⟩ | ⟨u, -⟩, -⟩ := sp
    · rw [ok] at call
      exact ⟨es, hs, e', he', s, bt, v, after, st, rd, call, (Option.some.inj sh).symm⟩
    · cases u
end Honest
end Refine.Helped
