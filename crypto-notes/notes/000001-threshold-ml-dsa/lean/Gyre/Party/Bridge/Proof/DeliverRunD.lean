import Gyre.Party.Bridge.Proof.DeliverRunB
import Gyre.Party.Bridge.Proof.DeliverRunC
/-! # Sums, the disclosure and the messages out of turn, to a member that runs its program -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book Proofs)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Calm place opens tagsOn valid)
variable {p : Setup} {κ : Fixed} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ} {n : ℕ} {t : TProc p κ} {B : TBatch p κ}
variable {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {x : Member} {wl : Drawn.Wallet p}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)} {id : Identity}
theorem front_sum {c : Plan Fq} : c.front.1 = 0 ↔ ∃ v k, c = .sum v k := by cases c <;> simp [Plan.front]
theorem Runner.summed (A : Runner gt gp z H E sign w n t B v c c₀ x wl D r y u l₀) (hE : Enters) (hp : p.Ok) (hc : CodedFor wd p) (hs : Sizes κ)
    (own : Owns z id t) (b : Bytes) :
    Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t (x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 3 b)
      (runT κ wd H E Ends y x.last u 3 b) := by
  have lk := A.pub.2.2.2.2.1
  have off (h : r.locked = true ∨ r.plan.front.1 ≠ 0 ∧ (skeleton H E y u).1.front.1 ≠ 0) : Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t
      (x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 3 b) (runT κ wd H E Ends y x.last u 3 b) := by
    have e1 : x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 3 b = .error .outOfTurn := by
      unfold Member.run; revert h; cases r.locked <;> cases r.plan <;> simp [Plan.front] <;> intros <;> rfl
    have e2 : runT κ wd H E Ends y x.last u 3 b = pure (.error .outOfTurn) := by
      unfold runT; rw [lk]; revert h; rcases skeleton H E y u with ⟨S, _⟩; cases r.locked <;> cases S <;> simp [Plan.front] <;> intros <;> rfl
    rw [e1, e2]; exact .refuse A.toHere (.pure _) (.inl rfl)
  rcases A.node with ⟨h1, -, h2⟩ | ⟨rest, V, at', keys, ev, pl, plan, lock, shown, fr, len, -, -⟩
  · exact off (.inr ⟨by rw [h1]; decide, by rw [h2]; decide⟩)
  cases hl : r.locked with
  | true => exact off (.inl hl)
  | false =>
  by_cases e : r.plan.front.1 = 0
  swap; · exact off (.inr ⟨e, fun k => e (plan ▸ (kept_at (by decide) (by decide)).2 (fr ▸ k))⟩)
  have e' := (kept_at (by decide) (by decide)).1 (plan ▸ e)
  obtain ⟨a, k, hk⟩ := front_sum.1 e'
  obtain ⟨a', k', hk'⟩ := front_sum.1 (fr.trans e')
  have pk : r.plan = .sum a k := by rw [plan, hk]; rfl
  have la : a'.length = a.length := by rw [hk, hk'] at len; exact len
  have short : a.length ≤ 2 ^ 24 := by have := (neat_at (H := H) (E := E) (B := B) neat A.base ⟨D, rest, V⟩ rest).1; rwa [hk] at this
  have e1 : x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 3 b = match unpack b 0 a.length, request b (packedLen a.length) r.members p.f with
      | some o, some req => pure (x.enter (ora κ gt gp c v x wl sign) E Ends (some id) req
          { r with view := (ora κ gt gp c v x wl sign).view r.view 3 (pack o) } (k o))
      | _, _ => .error .malformed := by
    unfold Member.run; simp only [pk, hl, A.dealt.size.1, reduceCtorEq, and_false, if_false]; rw [← hl, ← pk]
    cases unpack b 0 a.length <;> cases request b (packedLen a.length) r.members p.f <;> rfl
  have e2 : runT κ wd H E Ends y x.last u 3 b = match unpack b 0 a.length, request b (packedLen a.length) r.members p.f with
      | some o, some req => moveT κ (.sums n o) >>= fun _ => pure <$> enterT κ wd H E Ends y x.last req 64 u
      | _, _ => pure (.error .malformed) := by
    unfold runT; revert hk'; rcases skeleton H E y u with ⟨S, _⟩; rintro rfl
    rw [lk, hl, ← la, ← A.pub.2.2.2.1, ← A.dealt.size.1, ← A.pub.2.1, ← A.shaded.who.1]; rfl
  rw [e1, e2]
  cases ho : unpack b 0 a.length with
  | none => exact .refuse A.toHere (.pure _) (.inl rfl)
  | some o =>
  cases hq : request b (packedLen a.length) r.members p.f with
  | none => exact .refuse A.toHere (.pure _) (.inl rfl)
  | some req =>
    have lo : o.length = a.length := (unpack_some ho).1
    have g := gives_sums (gt := gt) (gp := gp) (z := z) (sign := sign) (A.going at') (hk ▸ pl) lo
    refine A.took neat hE hp hc hs own at' keys ⟨pk.trans hk.symm, lock, shown⟩ (by rw [pk]; simp) (e := .sums o) rfl
      (by rw [pack_length, packedLen]; omega) (by rw [pk]; rfl) (a := x.approved) A.base.approved (y₁ := y) (by rw [← A.shaded.same.2.1])
      (.inr hq) fun o' w' h => ?_
    have tk : Runner.taking (gt := gt) w n { t with approved := t.approved } B ⟨D, rest, V⟩ (.sums o) (k o) =
        w.put n (after gt t ⟨D, rest, V⟩ (.sums o)) := by
      have : storing gt t.party B.sid (gt (.hash (.next V (.sums o)))) (k o) = [] := by
        unfold storing; split
        · next e =>
          have := (neat_at (H := H) (E := E) (B := B) neat A.base ⟨D, rest, V⟩ rest).2.2.1 (.sums o) (by simp only [advance, hk, Plan.pre, e]; rfl)
          obtain ⟨_, e⟩ := this.1; cases e
        · rfl
      simp only [Runner.taking, this, List.append_nil]; rfl
    rw [← tk] at g
    exact g.bind (h.map _)
theorem Runner.other (A : Runner gt gp z H E sign w n t B v c c₀ x wl D r y u l₀) {kind : ℕ} (hk : kind ∉ [3, 4, 5, 6, 7, 8, 10, 11, 12]) (b : Bytes) :
    Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t (x.run (ora κ gt gp c v x wl sign) E Ends (some id) r kind b)
      (runT κ wd H E Ends y x.last u kind b) := by
  have e1 : x.run (ora κ gt gp c v x wl sign) E Ends (some id) r kind b = .error .outOfTurn := by
    unfold Member.run; rw [if_neg (by simp)]; split <;> first | rfl | exact absurd (by simp) hk
  have e2 : runT κ wd H E Ends y x.last u kind b = pure (.error .outOfTurn) := by
    unfold runT; dsimp only; split <;> first | rfl | exact absurd (by simp) hk
  rw [e1, e2]; exact .refuse A.toHere (.pure _) (.inl rfl)
theorem voted (hp : p.Ok) (A : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) (ph : x.phase = .running r) (hv : r.vote ≠ .none) (kind b) :
    Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t (x.handle (ora κ gt gp c v x wl sign) H E Ends (some id) kind b)
      (handleT κ wd H E Ends y x.last kind b) := by
  have hN : p.N < 256 := by have := hp.1; omega
  have a := A.phased; have s := A.shaded.phase
  simp only [Phased, ph] at a s
  obtain ⟨B, D, dl, lv⟩ := a; obtain ⟨hb, hsd, u, hu, hD, hlk, hsh, hvo, rest⟩ := s
  have e1 : x.handle (ora κ gt gp c v x wl sign) H E Ends (some id) kind b = if r.vote = .cast ∧ kind = 9 then
      if x.Quorum (ora κ gt gp c v x wl sign) r 7 b then pure (6 :: x.seed, x.at' { r with vote := .disclosed }) else .error .tooFew
      else .error .outOfTurn := by
    by_cases k : kind = 9
    · subst k; unfold Member.handle; rw [ph]; split <;> try contradiction
      swap; · exact (‹∀ r', Phase.running r = .running r' → False› _ rfl).elim
      rename_i h; injection h with h; subst h; revert hv; cases r.vote <;> simp <;> rfl
    rw [if_neg fun a => k a.2]
    unfold Member.handle; rw [ph]; split
    all_goals first
      | contradiction | exact (‹∀ r', Phase.running r = .running r' → False› _ rfl).elim
      | (rename_i h; injection h with h; subst h; revert hv; cases r.vote <;> simp [k] <;> rfl)
  have e2 (a w') (g : Gives gt gp z H E sign (if r.vote = .cast ∧ kind = 9 then match proofsOf r.members b 0 with
        | some l => moveT κ (.disclose n (proofsIn κ l)) >>= fun o => if o.keys = [] then pure soft else
          modify (fun s => { s with opened := (y.seed, y.batch.sid, y.me, (o.keys.take p.N).map bytesOf, (o.keys.drop p.N).map bytesOf) :: s.opened })
            >>= fun _ => setShade κ { y with phase := .running { u with vote := .disclosed } } >>= fun _ => pure (pure (6 :: y.seed))
        | none => pure soft else pure (.error .outOfTurn)) w a w') : Gives gt gp z H E sign (handleT κ wd H E Ends y x.last kind b) w a w' := by
    refine Gives.get.bind ?_
    rw [A.record.1, hu]
    dsimp only
    by_cases k : kind = 9
    · subst k; split <;> try contradiction
      swap; · exact (‹∀ r', Stage.running u = .running r' → False› _ rfl).elim
      rename_i h; injection h with h; subst h
      rw [hvo]; revert hv g; cases r.vote
      · exact fun h _ => (h rfl).elim
      · rewrite [if_pos ⟨rfl, rfl⟩, ← hD, ← A.shaded.who.1]; exact fun _ g => g
      · rewrite [if_neg (by simp)]; exact fun _ g => g
    rw [if_neg fun a => k a.2] at g
    split
    all_goals first
      | contradiction | exact (‹∀ r', Stage.running u = .running r' → False› _ rfl).elim
      | (rename_i h; injection h with h; subst h; rw [hvo]; revert hv; cases r.vote <;> simp only [ne_eq, k, not_false_eq_true, if_true] <;>
          first | exact fun h => (h trivial).elim | exact fun _ => g)
  rw [e1]
  refine Follows.of ?_ e2
  split
  swap; · exact .refuse A (.pure _) (.inl rfl)
  rename_i cast
  have st := dl.statement (gp := gp) (c := c) (v := v) (sign := sign) (r := r) hN (kind := 7) (by decide) (V := 0) (fun h => (h rfl).elim) 0
  rw [digestBytes_zero, if_pos rfl] at st
  rw [quorum_iff (bk := w.b) hN A.ground A.base dl lv.members.1 lv.members.2.1 st b]
  cases hl : proofsOf r.members b 0 with
  | none => rw [if_neg (by simp)]; exact .refuse A (.pure _) (.inl rfl)
  | some l =>
  have g := gives_disclose (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (sign := sign) ⟨⟨_, A.record.2⟩, A.proc, dl.batch⟩ (τ := proofsIn κ l) rfl
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  split
  swap
  · next few => rw [if_neg fun a => few a.2] at g; exact .refuse A (g.bind (.pure _)) (.inl rfl)
  next enough =>
  rw [if_pos ⟨(lv.voted hv).2.2, enough⟩] at g
  have ne : List.ofFn t.out ++ List.ofFn t.coins ≠ [] := fun h => by
    have := congrArg List.length h; have := t.party.pos; simp at *; omega
  refine ⟨pure (6 :: y.seed), { w with d := { w.d with
      opened := (y.seed, y.batch.sid, y.me, ((List.ofFn t.out ++ List.ofFn t.coins).take p.N).map bytesOf,
        ((List.ofFn t.out ++ List.ofFn t.coins).drop p.N).map bytesOf) :: w.d.opened
      shades := w.d.shades.set y.n { y with phase := .running { u with vote := .disclosed } } } },
    g.bind (by rw [if_neg ne]; exact (Gives.modify _).bind ((Gives.setShade _).bind (.pure _))), fun _ => ?_, rfl,
    ⟨⟨rfl, rfl, rfl, rfl, fun h => h, _, by rw [A.shaded.who.1]⟩, ⟨rfl, rfl, rfl, rfl, t, (Gyre.Keyed.Typed.set_same A.proc).symm⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩, .inl rfl, .inl ⟨rfl, rfl, rfl⟩, .inr ⟨r, _, y, ph, cast.1, rfl, rfl, A.shade, ?_⟩⟩,
    { y with phase := .running { u with vote := .disclosed } }, t, A.ground, A.record, ?_, A.proc,
    A.base.congr (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) A.base.approved,
    ⟨B, D, dl.congr, ⟨lv.members, lv.got⟩, lv.said, fun _ => lv.voted hv, lv.view, .inl ?_⟩,
    ⟨A.shaded.who, A.shaded.same, hb, hsd, _, rfl, hD, hlk, hsh, rfl, rest⟩, ⟨fun e he => ?_, A.noted.apart, A.noted.log⟩⟩
  · show _ = if _ then _ else _
    rw [if_pos (by rw [dl.keys.1]), hsd]
  · simp [hb, A.shaded.who.2.1, List.map_ofFn, Function.comp_def]
  · show (w.d.shades.set y.n _)[n]? = _
    rw [A.shaded.who.1]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 A.shade).1
  · rcases lv.place with ⟨a, b, -, d⟩ | ⟨_, _, -, k, -⟩
    · exact ⟨a, b, .inr (by simp), d⟩
    · exact (hv k).elim
  · have := A.noted.past e he; rwa [ph] at this
theorem runs_of (F : Facts) (hE : Enters) (h : ∀ k ∈ [4, 8, 11, 12], Handles k Unvoted) : Runs := by
  intro kind p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b hp hc hs A own ph len
  obtain ⟨r, hr⟩ : ∃ r, x.phase = .running r := by revert ph; cases x.phase <;> simp
  by_cases hv : r.vote = .none
  swap; · exact voted hp A hr hv kind b
  have use {k} (h : Handles k Unvoted) := h p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b hp hc hs A own ⟨r, hr, hv⟩ len
  obtain ⟨B, D, u, R⟩ := A.runner hr hv
  by_cases hk : kind ∈ [3, 4, 5, 6, 7, 8, 10, 11, 12]
  swap; · exact R.handle (R.other hk b)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R.handle (R.summed hE hp hc hs own b), use (h 4 (by simp)), use (runs_five F hE), use (runs_six hE), use (runs_seven F hE),
    use (h 8 (by simp)), use (runs_ten hE), use (h 11 (by simp)), use (h 12 (by simp))]
end Gyre.Party.Bridge
