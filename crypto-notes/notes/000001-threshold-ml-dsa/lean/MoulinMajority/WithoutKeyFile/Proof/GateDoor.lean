import MoulinMajority.Proof.CallLateDoor
import MoulinMajority.Proof.CallLateNext
import MoulinMajority.Proof.LinkKeepStep
import MoulinMajority.WithoutKeyFile.Proof.GateGather
open Common.Hop MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.Linking MoulinMajority.Linking.Keep
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate
open Classical Finset Shared.Games Moulin.Proof Common
open Common.Hop (fixed_eval)
variable {G : Setup} {k : Kit G} {g : Fix'} {z z' : Road.St G} {m : ByteBlame.CoordRuns G} {l : Link G} {K : Party G → Party G → ℕ} {j : Party G}
  {key : KeyInfo × List Bytes} {c : Party G → ℕ}

def Idle (l : Link G) (K : Party G → Party G → ℕ) (j : Party G) (o : OutputShares) (c : ℕ) (b : Option ReadyBatch) (z : Road.St G) : Prop :=
  ∃ l' e, z.1.links[c]? = some l' ∧ l'.party = j ∧ l'.task = l.task ∧ l'.sid = l.sid ∧ l'.attempts = l.attempts ∧ l'.runBelow = .inr e ∧
    (Lies j l.task o e none (lt z.2) ∨ Beside l K j l' e ∧ Lies j l.task o e b (lt z.2))
theorem idle_of {o c b} (h : Road.Idle l K j o c b z) : Idle l K j o c b z :=
  let ⟨l', e, h1, h2, h3⟩ := h; ⟨l', e, h1, h2.seat, h2.like.t, h2.like.rid, h2.like.tries, h2.at', .inr ⟨h2, h3⟩⟩
theorem Idle.any {o c b} (h : Idle l K j o c none z) : Idle l K j o c b z :=
  let ⟨l', e, h1, h2, h3, h4, h5, h6, h7⟩ := h; ⟨l', e, h1, h2, h3, h4, h5, h6, .inl (h7.elim id (·.2))⟩
theorem idle_keeps {o c b} : Road.Keeps k g [c] (Idle l K j o c b) := fun _ _ _ _ sp ⟨l', e, h1, h2, h3, h4, h5, h6, h7⟩ => by
  obtain ⟨u1, u2⟩ := sp c (List.mem_singleton_self _) l' h1
  rw [h6] at u2
  exact ⟨l', e, u1, h2, h3, h4, h5, h6, h7.imp (·.imp fun _ u => ⟨u2.trans u.1, u.2⟩) (And.imp_right (·.imp fun _ u => ⟨u2.trans u.1, u.2⟩))⟩
theorem wave_refused {z z' : GameState G} {t o e ts msg b} (ha : Lies j t o e none z.2)
    (h : Keep.Moves g (.move (.online (.sign e ts msg))) z (.sent b) z') : False := by
  obtain ⟨w, s⟩ := z
  obtain ⟨a, ha, -, -, -, kept⟩ := ha
  have e1 : (StepCall.move (.online (.sign e ts msg))).answer (w, s) = (fun r => (r.1, w, r.2)) <$> State.answer realHooks (.sign e ts msg) s := by
    simp only [StepCall.answer, host, answer, mode, StateT.run, StateT.map, Functor.map]
    exact Law.bind_assoc ..
  unfold Keep.Moves at h
  rw [e1, fixed_eval _ (noDraw_map _ (noDraw_answer ..)), eval_map, answer_wave, show s.runs[e]? = some a from ha] at h
  obtain ⟨h1, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 h)
  dsimp only at h1
  rw [show a.result = none from kept.elim id id] at h1
  cases h1
variable (k g) in
def Door (S : Finset (Party G)) (key : KeyInfo × List Bytes) (l : Link G) (K : Party G → Party G → ℕ) (v : ByteBlame.View G) (x : Party G → ByteMove G) (new opens : Bool) (c : Party G → ℕ) (n : ℕ)
    (R : (Party G → OutputShares) → Prop) (sure : Prop) (Fr : Road.St G → Prop) (q : Party G → PostCommit G (Option ReadyBatch)) (m : ByteBlame.CoordRuns G) (z : Road.St G) : Prop :=
  Gives k g (ByteBlame.gather l v opens x) m z fun y m' z' => Le m m' ∧ Good k g z' ∧ Grown g z z' ∧ ∃ o said, R o ∧ Road.Heard l.task opens y.1 said m' ∧
    let c' := if new then y.2 else c
    (∀ j ∈ l.task.parties \ G.corrupt, ((said j).isSome → c' j ∈ m'.1) ∧ ((said j = none ∧ j ∈ m'.2 ∧ (sure → c' j ∈ m'.1 ∧ Idle l K j (o j) (c' j) none z')) ∨
      (Road.Blames l.task j (said j) S ∧ (sure → Idle l K j (o j) (c' j) none z')) ∨ Went g l K n j (o j) (c' j) (q j) (said j) z')) ∧
    ((sure ∨ ∀ j ∈ l.task.parties \ G.corrupt, Went g l K n j (o j) (c' j) (q j) (said j) z') → Road.Bad g key z' ∨ Lined l.task o ∧ Fr z')
variable (F : Road.Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z)
include F ok law hz
theorem door_wave {S o pool ts msg} (b : Batch l.task) (live : l.live = 0) (ho : Lined l.task o) (few : ∀ τ ∈ ts, τ < 32) (up : ts.Pairwise (· < ·))
    (rest : ∀ j ∈ l.task.parties \ G.corrupt, c j ∈ m.1 ∧ Idle l K j (o j) (c j) (some pool) z) :
    Door k g S key { l with digest := hashOf g "sign" [l.digest, counted ts, msg], start := l.n, attempts := ts.length } K {}
      (fun j => .sign (c j) (encode [l.sid, counted ts, msg])) true true c 0 (· = o) False
      (fun z => ∀ j ∈ l.task.parties \ G.corrupt, Idle l K j (o j) (c j) (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) z)
      (fun j => (fun _ => none) <$> signing l.task j pool ts msg) m z := by
  have : Nonempty (Link G) := ⟨l⟩
  choose! L E hL using fun j hj => (rest j hj).2
  refine (gather_rule (l := { l with digest := hashOf g "sign" [l.digest, counted ts, msg], start := l.n, attempts := ts.length })
    (x := fun j => .sign (c j) (encode [l.sid, counted ts, msg])) F ok law hz true (fun j => [c j]) (fun _ => True) (fun j => Idle l K j (o j) (c j) (some pool))
    (fun j w e z => w = none ∨ w.isSome ∧ Went g { l with digest := hashOf g "sign" [l.digest, counted ts, msg], start := l.n, attempts := ts.length } K 0 j
      (o j) e ((fun _ => none) <$> signing l.task j pool ts msg) w z ∧
      Idle l K j (o j) (c j) (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) z)
    (fun j hj => ⟨fun e he => ?_, fun e he => by simpa [Holds, eq_comm] using he,
      seats_apart (fun j hj => ⟨(hL j hj).1, (hL j hj).2.1⟩) j hj⟩) (fun j _ => idle_keeps) (fun j _ w e z₁ z₂ a a' sp h => ?_)
    (fun j hj z₁ w z₂ g₁ _ _ _ _ ⟨l', e, h1, _, s2, s3, _, s5, h3⟩ mk => ⟨trivial, ?_⟩) (fun _ _ _ _ => .inl rfl) trivial fun j hj => (rest j hj).2).mono
    fun y m' z' ⟨le, g', gr, _, said, hd, hp⟩ => ⟨le, g', gr, o, said, rfl, hd, fun j hj => ⟨(hp j hj).2 rfl,
      (hp j hj).1.elim (fun u => .inl ⟨u.1, u.2.1, nofun⟩) (Or.imp (fun u => ⟨u, (hd j (mem_sdiff.1 hj).1).2 rfl u, nofun⟩) fun u => .inr u.2.1)⟩,
      fun u => .inr ⟨ho, fun j hj => ?_⟩⟩
  · rw [List.mem_singleton.1 he]; exact ⟨(rest j hj).1, (List.getElem?_eq_some_iff.1 (hL j hj).1).1⟩
  · refine h.imp_right fun h => ⟨h.1, went_keeps _ _ a a' (fun e' he' => sp e' ?_) h.2.1, idle_keeps _ _ a a' (fun e' he' => sp e' ?_) h.2.2⟩
    all_goals simp_all
  · have mk' : Makes k g (.sign (c j) (encode [l'.sid, counted ts, msg])) z₁ w z₂ := s3 ▸ mk
    rcases F.waved G k g ok law _ _ _ _ l' e ts msg g₁ h1 (s2 ▸ b) s5 few up mk' with u | ⟨x, u1, u2, u3, u4⟩
    · exact ⟨.inl u.1, fun _ s => by simp [u.1] at s⟩
    obtain ⟨h2, h3⟩ := h3.resolve_left (wave_refused · u1)
    obtain ⟨v1, v2⟩ := wave_moves h3 u1
    obtain ⟨-, p, -, rfl⟩ := id u4
    refine ⟨.inr ⟨rfl, ⟨_, _, _, ?_, v2, u4, fun f p' e' => ⟨?_, nofun⟩⟩, idle_of ⟨l', e, u3, h2, v1⟩⟩, fun _ _ => by omega⟩
    · exact ⟨⟨h2.like.t, h2.like.parts, h2.like.rid, by rw [h2.like.dg], h2.like.nu, h2.like.audited, h2.like.n, h2.like.n, rfl⟩,
        h2.seat, h2.keys, rfl⟩
    · cases e'; exact ⟨live.symm, rfl⟩
  · suffices n : said j ≠ none from (((hp j hj).1.resolve_left fun v => n v.1).resolve_left n).2.2
    intro n
    obtain ⟨_, _, x, -, h2, h3, -⟩ := (u.resolve_left id) j hj
    obtain ⟨_, -, -, -, -, rfl, -⟩ := h2
    obtain ⟨-, p, -, e⟩ := h3
    rw [n] at e; cases e
theorem door_load {key : KeyInfo} {S size M L κ word word' given} (b : Batch l.task) (ht : l.task = .batch S key size) (hi : l.party ∈ l.task.parties)
    (n : l.n = lockAt l.task) (tr : l.attempts = 0) (live : l.live = 0) (fit' : Road.Fitted l M) (W : Written g l M L z)
    (at' : ∀ j ∈ l.task.signers \ G.corrupt, c j ∈ m.1 ∧ z.1.links[c j]? = some (L j) ∧ (L j).isOpen ∧ Locked κ word (L j) z) :
    let v := ByteBlame.formReply l M word' given; let l₁ := turned (next g l (cutOf l v) v.common)
    Door k g l.task.parties (key, [(next g l (cutOf l v) v.common).sid]) l₁ (fun j => (L j).keys) v (fun j => .reply (c j) v.common (v.own j)) false false c 17
      (fun _ => True) False (fun _ => True) (fun j => some <$> openMaskedKey l.task.afterCommit j key word κ.revealed) m z := by
  intro v l₁
  have fields : ∃ W, l.fields = [.echo "locked" l.task.partyList W [] []] := by
    obtain ⟨K, _ | k, w⟩ := size <;> exact ⟨_, by rw [Link.fields, if_pos tr, n, ht]; rfl⟩
  obtain ⟨W', fields⟩ := fields
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := turned_spec (next g l (cutOf l v) v.common)
  replace s1 : l₁.task = l.task.afterCommit := s1
  have old : l₁.task.parties = l.task.signers := by rw [s1, Task.after_old]
  have up {j} (hj : j ∈ l₁.task.parties \ G.corrupt) : j ∈ l.task.signers \ G.corrupt ∧ j ∈ l.task.parties \ G.corrupt :=
    ⟨old ▸ hj, sdiff_subset_sdiff l.task.keepers_subset (Subset.refl _) (old ▸ hj)⟩
  have num : l₁.task.number = l.task.number := by funext j; simp [Task.number, s1, Task.after_new, b.old.new]
  refine (gather_rule (l := l₁) F ok law hz false (fun j => [c j]) (fun _ => True)
    (fun j z => z.1.links[c j]? = some (L j) ∧ Locked κ word (L j) z)
    (fun j w _ z => Road.Blames l₁.task j w l.task.parties ∨ ∃ o, Went g l₁ (fun j => (L j).keys) 17 j o (c j) (some <$> openMaskedKey l.task.afterCommit j key word κ.revealed) w z)
    (fun j hj => ⟨fun e he => ?_, fun e he => by simpa [Holds, eq_comm] using he,
      seats_apart (fun j hj => ⟨(at' j (up hj).1).2.1, (W.wrote j (up hj).2).1⟩) j hj⟩) (fun j _ z₁ z₂ _ _ sp h => ?_)
    (fun j _ w e z₁ z₂ a a' sp h => h.imp_right fun h => h.imp fun _ h => went_keeps _ _ a a' (by simpa using sp) h)
    (fun j hj z₁ w z₂ g₁ _ gr _ _ ⟨h1, h2, a, ha, a1, a2, a3, a4, s, f, a5, a6, a7, a8, a9⟩ mk => ⟨trivial, ?_, nofun⟩)
    (fun j hj _ u => .inr ((mutes u.1 (W.wrote j (up hj).2).1 ((W.wrote j (up hj).2).2.1.t ▸ b)).1 _ _)) trivial
    fun j hj => ⟨(at' j (up hj).1).2.1, (at' j (up hj).1).2.2.2⟩).mono fun y m' z' ⟨le, g', gr, _, said, hd, hp⟩ => ?_
  · rw [List.mem_singleton.1 he]; exact ⟨(at' j (up hj).1).1, (List.getElem?_eq_some_iff.1 (at' j (up hj).1).2.1).1⟩
  · obtain ⟨u1, u2⟩ := sp _ (List.mem_singleton_self _) _ h.1
    rw [h.2.1] at u2
    exact ⟨u1, h.2.1, h.2.2.imp fun _ u => ⟨u2.trans u.1, u.2⟩⟩
  · obtain ⟨w1, w2, -⟩ := W.wrote j (up hj).2
    obtain ⟨ps, bad, l', x, -, t1, t2, t3, -, -, -, t4, t5, t6, -, t7⟩ := takes F ok law g₁ b hi (fun _ => tr) fit'
      ⟨by simp [fields], by simp [fields], by simp [fields]⟩ (W.grown gr) (by simp [fields]) (up hj).2 h1 (at' j (up hj).1).2.2.1 mk
    rw [h2] at t4
    obtain ⟨named, d, v', mv, -⟩ := t4
    obtain ⟨p1, p2⟩ := pass_moves ha (a2.trans (w2.t.trans ht)) (by rw [a3, lockAt]; split_ifs <;> omega) mv
    rcases heard_cases a5 a6 (by simp [a7]) with u | ⟨i, hi', u⟩
    swap
    · obtain rfl := p2 _ u
      exact .inl ⟨i, t1 hi', t7.2.trans (by rw [num, moved_number b t2])⟩
    obtain ⟨q1, o, q2⟩ := p1 κ (by rw [u, a8, if_neg Bool.false_ne_true, a9])
    rw [a1, a2, a4, w1, w2.t] at q2
    have e : (Keep.moved (L j) z₁.2.1.1 z₂.2.1.1).runBelow = .inr z₁.2.1.1.2.runs.length := if_pos (by omega)
    refine .inr ⟨o, l', _, x, ⟨(s7 _ _ (by omega)).trans t2, t3.seat.trans w1, t3.keys, t5.trans e⟩, s1 ▸ q2, t7, fun f p e' => ⟨?_, nofun⟩⟩
    obtain ⟨a', b1, -, -, -, b2⟩ := q2
    rw [e'] at b2
    have r := (g₁.1.2 _ (List.mem_of_getElem? h1)).2
    rw [h2] at r
    refine ⟨?_, t6.2.trans (pickedAt_right (t5.trans e) b1 b2.2.1)⟩
    rw [t6.1, Core.moved_live e b1 b2.2.1, r.2.1.1]
    exact congrArg _ (s5.trans live).symm
  · let P (j : Party G) (o : OutputShares) := Went g l₁ (fun j => (L j).keys) 17 j o (c j) (some <$> openMaskedKey l.task.afterCommit j key word κ.revealed) (said j) z'
    let o (j : Party G) : OutputShares := if h : ∃ o, P j o then h.choose else 0
    refine ⟨le, g', gr, o, said, trivial, hd, fun j hj => ⟨fun _ => le.1 (at' j (up hj).1).1, (hp j hj).1.imp (fun u => ⟨u.1, u.2.1, nofun⟩) (Or.imp (⟨·, nofun⟩) fun u => ?_)⟩,
      fun u => (_root_.em (Lined l₁.task o)).symm.imp (fun n' => .inr ?_) (⟨·, trivial⟩)⟩
    · simp only [o, dif_pos (show ∃ o, P j o from u)]
      exact Exists.choose_spec (show ∃ o, P j o from u)
    have all (j) (hj : j ∈ l₁.task.parties \ G.corrupt) : ∃ a ∈ (lt z'.2).runs, a.party = j ∧ a.transcript.task = l₁.task ∧ a.own.2 = o j ∧ ∃ l' : Link G,
        Like l₁ l' ∧ Digests g z'.1 (Mch.view z'.2) l' a.transcript := by
      obtain ⟨l', e, x, h1, ⟨a, h2, h3, h4, h5, rfl, -⟩, h6, -⟩ := u.resolve_left id j hj
      have r := (g'.1.2 _ (List.mem_of_getElem? h6.1)).2
      rw [show (putLink l' _).runBelow = .inr e from h1.at'] at r
      obtain ⟨a', ha', -, -, r2, -⟩ := r
      cases h2.symm.trans ha'
      exact ⟨a, List.mem_of_getElem? h2, h3, h4, h5, _, ⟨h1.like.t, h1.like.parts, h1.like.rid, h1.like.dg, h1.like.nu, h1.like.audited,
        h1.like.n, h1.like.start, h1.like.tries⟩, r2⟩
    have ok₁ : l₁.task.Ok := s1 ▸ b.1.after ok.1
    obtain ⟨j₀, hj₀⟩ := honest_nonempty ok.1 ok₁
    obtain ⟨a₀, b1, -, b2, -, l₀, c1, c3⟩ := all j₀ hj₀
    obtain ⟨r1, r2⟩ := digest_rid g'.1.1 c3
    obtain ⟨K', hK⟩ : ∃ K' : ℕ, l₁.task = .batch l.task.signers key K' := by
      have w0 := b.1.2.2.2
      rw [s1, ht] at *
      obtain ⟨K, _ | k, w⟩ := size
      · obtain rfl : w = 0 := by simpa using w0.2.2.2
        exact ⟨K, rfl⟩
      · exact ⟨K, rfl⟩
    refine ⟨key, ⟨l.task.signers, K', a₀.transcript.past, o, ?_, fun j hj => ?_, hK ▸ n'⟩, a₀, b1, r1,
      List.mem_singleton.2 (r2.trans (c1.rid.trans s3)), _, _, b2.trans hK⟩
    · rw [(digest_len c3).1, c1.tries, c1.n, if_pos (s4.trans tr)]; exact s6 (congrArg (· + 1) n)
    · obtain ⟨a, d1, d2, d3, d4, l', e1, e3⟩ := all j (old ▸ hj)
      have k0 {x : Link G} (u : Like l₁ x) : x.task.slots = 0 := by rw [u.t, s1, Task.after_k]
      exact ⟨a, d1, d2, d3.trans hK, by rw [digests_same g' (k0 c1) (k0 e1) c3 e3 (c1.dg.trans e1.dg.symm)], d4⟩
theorem door_next {o : Party G → OutputShares} {M L} {E : Party G → ℕ} {e τ : ℕ} {s : Outgoing G OutputShares} {s' : Party G → Outgoing G OutputShares}
    {k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} {bb : Party G → Message G} {Fr : Road.St G → Prop} {fr : List ℕ} {S}
    (b : Batch l.task) (k0 : l.task.slots = 0) (ov : l.task.parties ⊆ S) (hi : l.party ∈ l.task.parties) (big : 17 ≤ l.n) (fit' : Road.Fitted l M) (W : Written g l M L z)
    (kind : (s.spread ∧ (∃ name y, l.fields = [.batched name y]) ∧ ∀ j, (bb j).toCoordinator = (M j).toCoordinator) ∨
      (¬ s.spread ∧ (∃ name f, l.fields = [.echo name l.task.partyList l.task.partyList f []]) ∧ ∀ j, (bb j).entry j = pointsOf l M False j))
    (on : ∀ j ∈ l.task.parties \ G.corrupt, c j ∈ m.1 ∧ z.1.links[c j]? = some (L j) ∧ (L j).isOpen ∧ Beside l K j (L j) (E j) ∧ (L j).live = l.live ∧
      (L j).last = bb j ∧ bb j = (s' j).body (o j) ∧ Sat j l.task (o j) (E j) (.send (s' j) (k' j)) (.sent (bb j)) (lt z.2) ∧
      Shaped l.task s (s' j) j (bb j))
    (ho : Lined l.task o) (keeps : Road.Keeps k g fr Fr) (far : ∀ x ∈ fr, x ∈ m.1 ∧ ∀ j ∈ l.task.parties \ G.corrupt, x ≠ c j) (hF : Fr z)
    (hτ : e = 4 → ¬ s.spread ∧ (fit G.point l.task.parties l.task.f (gotBy l.task s bb l.party)).elim 0
      (fun y => (List.range l.live).countP fun n => (y 0 n).1 = 1) = τ) :
    let v := ByteBlame.formReply l M []
    Door k g S key { next g l (cutOf l v) v.common with taken := τ } K v (fun j => .reply (c j) v.common (v.own j)) false false c (e + 1)
      (· = o) True Fr (fun j => k' j (heardAs g l (cutOf l v) v.common noWires) (gotBy l.task s bb j)) m z := by
  intro v
  let l₁ : Link G := { next g l (cutOf l v) v.common with taken := τ }
  have wf : WordFits l [] := by rcases kind with ⟨-, ⟨_, _, h⟩, -⟩ | ⟨-, ⟨_, _, h⟩, -⟩ <;> exact ⟨by simp [h], by simp [h], by simp [h]⟩
  refine (gather_rule (l := l₁) F ok law hz false (fun j => [c j]) (fun _ => True)
    (fun j z => z.1.links[c j]? = some (L j) ∧ Sat j l.task (o j) (E j) (.send (s' j) (k' j)) (.sent (bb j)) (lt z.2))
    (fun j w _ z => (Road.Blames l.task j w S ∧ Idle l₁ K j (o j) (c j) none z) ∨
      Went g l₁ K (e + 1) j (o j) (c j) (k' j (heardAs g l (cutOf l v) v.common noWires) (gotBy l.task s bb j)) w z)
    (fun j hj => ⟨fun e he => ?_, fun e he => by simpa [Holds, eq_comm] using he,
      seats_apart (fun j hj => ⟨(on j hj).2.1, (W.wrote j hj).1⟩) j hj⟩) (fun j hj z₁ z₂ _ _ sp h => ?_)
    (fun j _ w e z₁ z₂ a a' sp h => h.imp (fun h => ⟨h.1, idle_keeps _ _ a a' (by simpa using sp) h.2⟩) fun h =>
      went_keeps _ _ a a' (by simpa using sp) h)
    (fun j hj z₁ w z₂ g₁ _ gr _ _ ⟨h1, a, ha, a1, a2, a3, _, a5, a6, a7⟩ mk => ⟨trivial, ?_, nofun⟩)
    (fun j hj _ u => .inr ((mutes u.1 (W.wrote j hj).1 ((W.wrote j hj).2.1.t ▸ b)).1 _ _)) trivial
    fun j hj => ⟨(on j hj).2.1, (on j hj).2.2.2.2.2.2.2.1⟩).mono fun y m' z' ⟨le, g', gr, sp, said, hd, hp⟩ =>
      ⟨le, g', gr, o, said, rfl, hd, fun j hj => ⟨fun _ => le.1 (on j hj).1, (hp j hj).1.imp (fun ⟨u1, u2, u3, a, a1, a2, a3, a4, a5⟩ => ⟨u1, u2, fun _ => have bs := (on j hj).2.2.2.1
        ⟨le.1 (on j hj).1, _, _, u3, bs.seat, bs.like.t, bs.like.rid.trans (if_neg (by omega)).symm, bs.like.tries, bs.at',
          .inl ⟨a, a1, a2, a3, a4, .inl a5.2.2.2⟩⟩⟩) (Or.imp_left fun u => ⟨u.1, fun _ => u.2⟩)⟩,
        fun _ => .inr ⟨ho, keeps _ _ hz gr (fun x hx => sp x (far x hx).1 fun j hj u => (far x hx).2 j hj ?_) hF⟩⟩
  · rw [List.mem_singleton.1 he]; exact ⟨(on j hj).1, (List.getElem?_eq_some_iff.1 (on j hj).2.1).1⟩
  · obtain ⟨u1, u2⟩ := sp _ (List.mem_singleton_self _) _ h.1
    rw [(on j hj).2.2.2.1.at'] at u2
    exact ⟨u1, h.2.imp fun _ u => ⟨u2.trans u.1, u.2⟩⟩
  swap
  · simpa [Holds, eq_comm] using u
  obtain ⟨-, -, op, bs, lv, last, body, -, sh1, sh2, sh3⟩ := on j hj
  have hjo : j ∈ l.task.parties := (mem_sdiff.1 hj).1
  obtain ⟨ps, bad, l', x, -, t1, t2, t3, -, t8, t9, t4, t5, t6, t10, t7⟩ := takes F ok law g₁ b hi (by omega) fit' wf (W.grown gr)
    (fun name y h i hi j hj => by
      obtain ⟨-, -, -, -, -, last, -, -, -, -, sh⟩ := on i hi
      rcases kind with ⟨u, -, u'⟩ | ⟨-, ⟨_, _, h'⟩, -⟩
      · rw [last, sh j hj, if_pos u, u']
      · cases h.symm.trans h') hj h1 op mk
  have er := (heardAs_like (g := g) (cs := (cutOf l v).cs) (ps := (cutOf l v).ps) (ps' := ps) (common := v.common) bs.like noWires z₁.1).2
    (by omega)
  change heardAs g (L j) ⟨(cutOf l (ByteBlame.formReply l M [])).cs, ps⟩ (ByteBlame.formReply l M []).common z₁.1 = heardAs g l (cutOf l v) v.common noWires at er
  rw [bs.at'] at t4
  rw [er] at t4 t8 t10
  have got : (if (s' j).spread then (L j).received ⟨(cutOf l v).cs, ps⟩ false else (heardAs g l (cutOf l v) v.common noWires).list) =
      gotBy l.task s bb j := by
    rw [sh2]; funext i; unfold gotBy
    rcases kind with ⟨u, ⟨_, _, h⟩, u'⟩ | ⟨u, ⟨_, _, h⟩, u'⟩
    · rw [if_pos u, if_pos u]
      by_cases ij : i = j
      · rw [ij, Link.received, if_neg (not_not.2 (bs.like.t ▸ k0)), if_pos bs.seat.symm, last, sh3 j hjo, if_pos u]
      · rw [u']; exact t9 _ _ k0 h i ij
    · rw [if_neg u, if_neg u, t8 _ _ h, u']
  obtain ⟨q0, q1, q2⟩ := next_moves ha a7 t4
  replace t2 := (moved_still q0).trans t2
  have at₁ : (Keep.moved (L j) z₁.2.1.1 z₂.2.1.1).runBelow = .inr (E j) := (if_neg (by omega)).trans bs.at'
  have side : Beside l₁ K j l' (E j) := ⟨⟨t2.t, t2.parts, t2.rid, t2.dg, t2.nu, t2.audited, t2.n, t2.start, t2.tries⟩,
    t3.seat.trans bs.seat, t3.keys.trans bs.keys, t5.trans at₁⟩
  rw [a1, a2, a3] at q1 q2
  rcases heard_cases (p := ⟨fun _ => none, (L j).received ⟨(cutOf l v).cs, ps⟩, bad⟩) (r := heardAs g l (cutOf l v) v.common noWires) a6 a5
    (fun _ => by
      dsimp only; rw [got, a1, ← body, gotBy, if_pos hjo]
      split_ifs with u
      exacts [((sh3 j hjo).trans (if_pos u)).symm, rfl]) with u | ⟨i, hi', u⟩
  · dsimp only at u; rw [got] at u
    refine .inr ⟨l', _, x, side, q1 _ u, t7, fun f p e' => ?_⟩
    obtain ⟨a', b1, -, -, -, b2⟩ := q1 _ u
    rw [e'] at b2
    have live : l'.live = liveAt f l.live := by rw [t6.1, Core.moved_live at₁ b1 b2.2.1, lv]
    refine ⟨⟨live, t6.2.trans (pickedAt_right side.at' b1 b2.2.1)⟩, fun h5 n => ?_⟩
    obtain ⟨u1, u2⟩ := hτ (by omega)
    have : liveAt f l.live = l.live := by unfold liveAt; split; exacts [(n _ ‹_›).elim, rfl]
    rw [sh2, if_neg u1] at got
    rw [t10, live, this, got]
    refine Eq.trans ?_ u2
    unfold gotBy; simp only [if_neg u1]
  · obtain ⟨rfl, q3⟩ := q2 _ u
    exact .inl ⟨Blames.mono ⟨i, t1 hi', t7.2.trans (by rw [t2.t]; rfl)⟩ ov, idle_of ⟨_, _, t7.1, ⟨⟨side.like.t, side.like.parts, side.like.rid, side.like.dg,
      side.like.nu, side.like.audited, side.like.n, side.like.start, side.like.tries⟩, side.seat, side.keys, side.at'⟩, q3⟩⟩
end MoulinMajority.WithoutKeyFile.Gate
