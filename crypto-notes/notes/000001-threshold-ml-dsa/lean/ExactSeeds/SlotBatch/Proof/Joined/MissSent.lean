import ExactSeeds.SlotBatch.Proof.Joined.MissSend
/-! # The invariant after a message -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

theorem Alike.key {T T' : J.E.Track} (a : Alike T T') (P) : key P T' = key P T := by rw [Miss.key, a.main]; rfl

theorem TopOk.send {s s' : J.E.Sim} {l : Low J h} {j n L T T'} (ok : TopOk s l) (p : Pending s l j n L T) (lo : LowOk l)
    (nice : Nice L.req.prog) (sd : Sends s s' l j n L T T')
    (H : T.record (.coin false) = none → L.view.len = L.req.prog.tied → ∀ e y m,
      l.T (.chain (L.req.prog.tied + 1) L.view.now e) = some y → J.X.read L.req.prog (L.req.prog.tied + 1) e = some m →
      T'.record (.coin false) ≠ some (m (.coin false))) : TopOk s' l := by
  obtain ⟨L', o1, o2, o3⟩ := sd.own
  obtain ⟨B, b1, b2, b3, -⟩ := p.record
  have mono : ∀ {r d i}, (s.sent r d i).isSome → (s'.sent r d i).isSome := fun a => (sd.sent ..).2 (.inl a)
  have hold : ∀ {i m M}, Holds s' i m M → ((i, m) = (j, n) ∧ M = L') ∨ ((i, m) ≠ (j, n) ∧ Holds s i m M) := fun {i m M} a => by
    by_cases e : (i, m) = (j, n)
    · cases e; unfold Holds at a; rw [o1] at a
      exact .inl ⟨rfl, a.elim (fun a => by cases a) fun a => by cases a; rfl⟩
    · exact .inr ⟨e, by unfold Holds at a ⊢; rwa [sd.runs _ _ e] at a⟩
  have old : ∀ {rid U}, s'.tracks rid = some U → ∃ U₀, s.tracks rid = some U₀ ∧ Alike U₀ U := fun {rid U} e => by
    by_cases k : rid = L.view.rid
    · subst k; rw [sd.track] at e; cases e; exact ⟨T, p.track, sd.alike⟩
    · exact ⟨U, sd.tracks _ k ▸ e, rfl, rfl, rfl, rfl⟩
  have page : l.pages L.view.rid ≠ none := p.page.elim sd.page id
  have now : ¬ T.doomed → L.view.len = L.req.prog.tied → key L.req.prog T = L.view.now := fun nd e => by
    rw [key, ← e, ← (p.main nd).1]
  have own : ¬ T.doomed → L.req.prog.tied ≤ L.view.len → (s'.sent (L.req.prog.tied + 1) (key L.req.prog T) j).isSome :=
    fun nd ht => ht.eq_or_lt.elim (fun e => (sd.sent ..).2 (.inr ⟨by have := nice.tied; omega, by rw [e], now nd e.symm, rfl⟩))
      fun lt => mono ((p.main nd).2 lt)
  refine ⟨fun i m M a => ?_, fun i m M a => ?_, fun i m m' M M' a a' e => ?_, fun i m M a => ?_, fun rid a => ?_,
    fun rid U e => ?_, fun r d i a => ?_, fun d i a => ?_⟩
  · rcases hold a with ⟨e, rfl⟩ | ⟨-, a⟩
    · cases e; rw [o2, o3]; exact ⟨p.honest, ⟨B, b1, b2, b3⟩, p.target, p.stands⟩
    · exact ok.run _ _ _ a
  · rcases hold (.inl a) with ⟨e, -⟩ | ⟨e, -⟩
    · cases e; rw [o1] at a; cases a
    · exact ok.joining i m M (sd.runs _ _ e ▸ a)
  · rcases hold a with ⟨c, rfl⟩ | ⟨-, a⟩ <;> rcases hold a' with ⟨c', rfl⟩ | ⟨-, a'⟩
    · cases c; cases c'; rfl
    · cases c; exact (p.alone _ _ a' (by rw [← e, o3])).elim
    · cases c'; exact (p.alone _ _ a (by rw [e, o3])).elim
    · exact ok.once _ _ _ _ _ a a' e
  · rcases hold (.inr a) with ⟨e, rfl⟩ | ⟨e, -⟩
    · cases e; rw [o2, o3]
      refine ⟨page, p.path, fun U eU nd => ?_⟩
      rw [sd.track] at eU; cases eU
      rw [sd.alike.doomed] at nd
      rw [sd.alike.main, sd.alike.key]
      exact ⟨(p.main nd).1, own nd⟩
    · obtain ⟨k1, k2, k3⟩ := ok.live i m M (sd.runs _ _ e ▸ a)
      refine ⟨k1, k2, fun U eU nd => ?_⟩
      obtain ⟨U₀, e0, al⟩ := old eU
      rw [al.main, al.key]
      exact ⟨(k3 U₀ e0 (al.doomed ▸ nd)).1, fun t => mono ((k3 U₀ e0 (al.doomed ▸ nd)).2 t)⟩
  · by_cases k : rid = L.view.rid
    · rw [k, sd.track]; simp
    · rw [sd.tracks _ k]; exact ok.tracked rid a
  · by_cases k : rid = L.view.rid
    · subst k; rw [sd.track] at e; cases e
      obtain ⟨B', c1, c2, c3, c4, c5, -, c7⟩ := ok.track _ T p.track
      obtain rfl : B = B' := Option.some.inj (b1.symm.trans c1)
      have al := sd.alike
      refine ⟨B, b1, al.main ▸ c2, al.main ▸ c3, al.macs ▸ c4, al.stage ▸ c5, fun a => (page a).elim, fun nd => ?_⟩
      rw [al.doomed] at nd
      have calm := c7 nd
      rw [b2] at calm ⊢
      have len : Completes s L.req.prog L.view j → L.view.len = L.req.prog.tied := fun c => by
        have := c.1; rw [nice.coin] at this; omega
      have sc := sd.coin
      refine ⟨by rw [al.stage, al.main]; exact calm.stage, by rw [al.stage, al.main]; exact calm.named, ?_, fun ms g u τ eτ t => ?_⟩
      · unfold AllSent
        rw [al.key, al.main]
        split_ifs at sc with c
        · refine ⟨fun _ => ⟨len c.2 ▸ len_le (p.main nd).1, fun i hi => ?_⟩, fun _ => sc⟩
          by_cases e : i = j
          · exact e ▸ own nd (len c.2).ge
          · rw [now nd (len c.2), ← len c.2]; exact mono (c.2.2.2 i (mem_erase.2 ⟨e, hi⟩))
        · rw [sc, calm.coin]
          refine ⟨fun a => ⟨a.1, fun i hi => mono (a.2 i hi)⟩, fun a => ⟨a.1, fun i hi => ?_⟩⟩
          refine ((sd.sent ..).1 (a.2 i hi)).elim id fun ⟨n1, n2, n3, n4⟩ => (c ⟨n1, nice.coin.trans n2, (mem_sdiff.1 (n4 ▸ hi)).1,
            fun i' hi' => ?_⟩).elim
          have := a.2 i' (mem_erase.1 hi').2
          rw [n2, n3] at this
          exact ((sd.sent ..).1 this).resolve_right fun x => (mem_erase.1 hi').1 x.2.2.2
      · rw [al.key] at t
        split_ifs at sc with c
        · have e := len c.2
          cases hT : T.record (.coin false) with
          | none =>
            obtain ⟨e', y, m, t1, t2, t3, -⟩ := t
            exact H hT e e' y m (now nd e ▸ t1) t2 (by rw [eτ, t3])
          | some τ₀ =>
            have := (calm.coin.1 (by simp [hT])).2 j (mem_sdiff.2 ⟨c.2.2.1, p.honest⟩)
            have := p.fresh _ _ _ (now nd e ▸ this) p.path.leads
            rw [msgs_len] at this; omega
        · exact calm.dead ms g u τ (sc ▸ eτ) t
    · rw [sd.tracks _ k] at e
      obtain ⟨B', c1, c2, c3, c4, c5, c6, c7⟩ := ok.track _ U e
      refine ⟨B', c1, c2, c3, c4, c5, c6, fun nd => ⟨(c7 nd).stage, (c7 nd).named, (c7 nd).coin.trans
        ⟨fun a => ⟨a.1, fun i hi => mono (a.2 i hi)⟩, fun a => ⟨a.1, fun i hi => ?_⟩⟩, (c7 nd).dead⟩⟩
      refine ((sd.sent ..).1 (a.2 i hi)).elim id fun ⟨_, _, n3, _⟩ => (k ?_).elim
      have w : J.Leads l.T B'.req.prog U.main.rid _ (key B'.req.prog U) := (c3.upto B'.req.prog.tied).leads
      rw [c2, n3] at w
      exact (oneWalk l lo _ _ _ _ _ _ _ c1 b1 w (b2 ▸ p.path.leads)).1
  · rcases (sd.sent ..).1 a with a | ⟨-, -, rfl, rfl⟩
    · obtain ⟨rid, B', ms, k1, k2, k3, k4, k5⟩ := ok.sent r d i a
      refine ⟨rid, B', ms, k1, k2, k3, fun U eU => ?_, fun m M x e => ?_⟩
      · obtain ⟨U₀, e0, al⟩ := old eU
        rw [al.doomed, al.main]; exact k4 U₀ e0
      · rcases hold x with ⟨c, rfl⟩ | ⟨c, x⟩
        · cases c
          rw [o3] at e ⊢
          subst e
          obtain rfl : B = B' := Option.some.inj (b1.symm.trans k1)
          exact ⟨o1, (p.fresh r d ms a (b2 ▸ k2)).le⟩
        · rw [sd.runs _ _ c]; exact k5 m M x e
    · refine ⟨_, B, _, b1, b2 ▸ p.path.leads, b3, fun U eU => ?_, fun m M x e => ?_⟩
      · rw [sd.track] at eU; cases eU
        rw [sd.alike.doomed, sd.alike.main, msgs_len]
        exact (Classical.em _).imp_right fun nd => len_le (p.main nd).1
      · rcases hold x with ⟨c, rfl⟩ | ⟨-, x⟩
        · cases c; exact ⟨o1, by rw [o3, msgs_len]⟩
        · exact (p.alone _ _ x e).elim
  · rcases sd.told d i a with a | ⟨n1, rfl, rfl⟩
    · obtain ⟨rid, B', ms, k1, k2, k3⟩ := ok.told d i a
      refine ⟨rid, B', ms, k1, k2, fun U eU nd => ?_⟩
      obtain ⟨U₀, e0, al⟩ := old eU
      rw [al.main, al.key]
      exact (k3 U₀ e0 (al.doomed ▸ nd)).imp_right mono
    · refine ⟨_, B, _, b1, b2 ▸ p.path.leads, fun U eU nd => ?_⟩
      rw [sd.track] at eU; cases eU
      rw [sd.alike.doomed] at nd
      have : L.req.prog.tied ≤ L.view.len := by have := nice.tied; omega
      rw [sd.alike.main, sd.alike.key, b2]
      exact ⟨this.trans (len_le (p.main nd).1), own nd this⟩
end ExactSeeds.SlotBatch.Joined.Proof.Miss
