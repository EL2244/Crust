import Gyre.Party.Bridge.Proof.DeliverFin
import Gyre.Party.Bridge.Proof.DeliverMember
import Gyre.Party.Bridge.Proof.Outer
import Gyre.Party.Bridge.Proof.Win
import Gyre.Party.Bridge.Proof.Tables
/-! # One step inside a delivery keeps the relation -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Record)
variable {p : Setup} {κ : Fixed} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32}

theorem of_bytes (e : Digest) : digestOf (digestBytes e) = e := by
  funext i; rw [digestOf, List.getD_eq_getElem _ _ (by simp)]; exact List.getElem_ofFn _
theorem filter_const {α : Type} (o : Option α) (P : Prop) [Decidable P] : (o.filter fun _ => decide P) = if P then o else none := by
  cases o <;> split_ifs <;> simp [*]
theorem findSome_only {α β : Type} {f : α → Option β} {l : List α} {n : ℕ} {a v} (h : l[n]? = some a) (e : f a = some v)
    (other : ∀ m ≠ n, ∀ b ∈ l[m]?, f b = none) : l.findSome? f = some v := by
  rcases u : l.findSome? f with _ | u
  · exact absurd (List.findSome?_eq_none_iff.1 u a (List.mem_of_getElem? h)) (by simp [e])
  · obtain ⟨b, hb, eb⟩ := List.exists_of_findSome?_eq_some ‹_›
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hb
    by_cases c : m = n
    · subst c; cases h.symm.trans hm; exact eb.symm.trans e
    · simp [other m c b hm] at eb
/-- What a disclosed process shows at one input of the hash. -/
def peek (l : Label) (b : Bytes) (x : Drawn.Proc p) : Option Seed32 := match x.member.phase with
  | .running r => if r.vote = .disclosed ∧ b.take (32 + 64 + 4) = List.ofFn x.wallet.seed ++ x.member.batch.sid ++ word x.party then
      (Drawn.party p (number (b.drop (32 + 64 + 4)))).map fun j => if l = .dealtKey then x.wallet.keys j else x.wallet.coins j
    else none
  | _ => none
theorem opened_eq (s : Drawn.State p) (l b) : Drawn.opened s l b =
    (s.procs.findSome? (peek l b)).filter fun _ => (l = .dealtKey ∨ l = .spareCoins) ∧ b.length = 32 + 64 + 8 := rfl
theorem peek_some {l b} {x : Drawn.Proc p} {v} (h : peek l b x = some v) : (∃ r, x.member.phase = .running r ∧ r.vote = .disclosed) ∧
    b.take (32 + 64 + 4) = List.ofFn x.wallet.seed ++ x.member.batch.sid ++ word x.party := by
  unfold peek at h
  split at h
  · split_ifs at h with c <;> exact ⟨⟨_, ‹_›, c.1⟩, c.2⟩
  · cases h
theorem kept_keys {O : Oracles} {kept : List (Bytes × Bytes)} (apart : ∀ e ∈ kept, ∀ e' ∈ kept, e.2 = e'.2 → e.1 = e'.1)
    {disk : List (Gyre.Keyed.Typed.Share p)} (h : ∀ a ∈ disk, (4 :: (List.ofFn a.rho ++ pack (List.ofFn a.t)), keyName O a.rho a.t) ∈ kept ∧
      ∃ text : Bytes, text.length = 128 ∧ (5 :: text ++ keyName O a.rho a.t, digestBytes a.name) ∈ kept) :
    ∀ k ∈ disk, ∀ k' ∈ disk, k.name = k'.name → k.rho = k'.rho ∧ k.t = k'.t := fun k hk k' hk' e => by
  obtain ⟨a, u, lu, b⟩ := h k hk
  obtain ⟨a', u', lu', b'⟩ := h k' hk'
  have e₁ := (List.append_inj (apart _ b _ b' (congrArg digestBytes e)) (by simp [lu, lu'])).2
  obtain ⟨e₂, e₃⟩ := List.append_inj (List.cons.inj (apart _ a _ a' e₁)).2 (by simp)
  exact ⟨List.ofFn_injective e₂, List.ofFn_injective (pack_inj.1 e₃)⟩
theorem Phased.unstored {O : Oracles} {x : Member} {wl : Drawn.Wallet p} {t} (h : Phased gt H E O x wl t) :
    Phased gt H E O { x with stored := none } wl t := by
  unfold Phased at h ⊢; dsimp only
  split <;> rename_i e <;> simp only [e] at h
  · exact h
  · obtain ⟨B, u, v⟩ := h; exact ⟨B, { u with }, v⟩
  · obtain ⟨B, h, u, v⟩ := h; exact ⟨B, h, { u with }, v⟩
  · obtain ⟨B, D, u, v⟩ := h; exact ⟨B, D, { u with }, { v with }⟩
theorem Phased.dealt {O : Oracles} {x : Member} {wl : Drawn.Wallet p} {t} (h : Phased gt H E O x wl t) (n : ∀ s, x.phase ≠ .hello s) :
    ∃ B, Dealt gt x wl t B := by
  unfold Phased at h
  split at h
  · exact (n _ ‹_›).elim
  · exact h.imp fun _ h => h.1
  · exact h.imp fun _ h => h.elim fun _ h => h.1
  · exact h.imp fun _ h => h.elim fun _ h => h.1
theorem job_eq {c v lp sh tp} (m : ProcMirror (p := p) κ H E gt gp c v lp sh tp) : tp.job = jobOf lp.job := by
  obtain ⟨held, e, h⟩ := m.task
  rw [m.job.2.2, e]
  rcases hj : lp.job with _ | ⟨name, B, w⟩
  · rfl
  · obtain ⟨s, rfl, rfl⟩ := h _ _ _ hj; rfl

theorem steps : Steps := by
  intro p κ gt gp z H E Ends sign c X n i job q x x' wl wl' w w' y t y' t' ok hc hq hi hd M T F T' O hw tw nt
  have hn : n < X.procs.length := (List.getElem?_eq_some_iff.1 hq).1
  have hN : p.N < 256 := by have := ok.1; omega
  obtain ⟨⟨d1, d2, d3, d4, d5, y₂, d6⟩, ⟨s1, s2, s3, s4, t₂, s5⟩, ⟨b1, b2⟩, ⟨f1, f2, f3, -, -, f6⟩, first, disk, opened⟩ := F
  dsimp only at f1 f2 f3 f6 disk opened
  have tw₀ : w.d.twin = false := by by_contra c; simp [d5 (by simpa using c)] at tw
  have yn : y.n = n := T.shaded.who.1
  have yn' : y'.n = n := T'.shaded.who.1
  have hi' : x'.me = i := f2.trans hi
  have ns : n < w.d.shades.length := (List.getElem?_eq_some_iff.1 T.shade).1
  have nt' : n < w.s.procs.length := (List.getElem?_eq_some_iff.1 T.proc).1
  obtain rfl : t₂ = t' := by have := T'.proc; rw [s5, List.getElem?_set_self nt'] at this; exact Option.some.inj this
  have old : (finL X n i job x wl).procs[n]? = some ⟨i, job, { x with stored := none }, wl⟩ := List.getElem?_set_self hn
  have new : (finL X n i job x' wl').procs = (finL X n i job x wl).procs.set n ⟨i, job, { x' with stored := none }, wl'⟩ :=
    (List.set_set ..).symm
  obtain ⟨sh, -, tp, e3, -, P⟩ := M.each n c hc _ old
  cases T.proc.symm.trans e3
  have party : t₂.party = t.party := Party.num_injective (T'.base.me.1.symm.trans (f2.trans T.base.me.1))
  have each : ∀ (k : ℕ), ∀ c' ∈ X.record, ∀ lp ∈ (finL X n i job x' wl').procs[k]?, ∃ sh ∈ (finD w'.d job y').shades[k]?, ∃ tp ∈ w'.s.procs[k]?,
      sh.n = k ∧ ProcMirror κ H E gt gp c' X.vault lp sh tp := fun k c' hc' lp hlp => by
    cases hc.symm.trans hc'
    by_cases e : n = k
    · subst e
      cases hlp.symm.trans (List.getElem?_set_self hn)
      obtain ⟨⟨-, w2, w3, w4, w5, w6⟩, ⟨m1, m2, -⟩, ph⟩ := T'.shaded
      refine ⟨{ y' with stored := none, job }, ?_, _, T'.proc, yn', { T'.base with }, fun R => (hi' ▸ T'.phased.coins R).unstored,
        ⟨⟨rfl, w2, w3, w4, w5, w6⟩, ⟨m1, m2, rfl, False.elim⟩, ph⟩, f1 ▸ P.task, ⟨w2.trans hi', w3 ▸ T'.base.me.1.symm.trans hi', w3.symm, hi'⟩,
        ⟨rfl, w4, T'.base.task.2.2.2.2.1⟩, ⟨w5.trans T'.base.name.symm, (w5 ▸ of_bytes _ :).symm⟩, fun h => ?_, rfl, fun s h => ?_⟩
      · show (w'.d.shades.set y'.n _)[n]? = _
        rw [yn', List.getElem?_set_self (by rw [d6]; simpa using ns)]
      · obtain ⟨B, u⟩ := T'.phased.dealt h
        exact ⟨B, u.batch, ((congrArg digestOf u.sid).trans (of_bytes _)).symm⟩
      · obtain ⟨e, s, h⟩ := O.hello s h
        exact e.trans (P.fresh.2 s h)
    · have := M.each k c hc lp (by rw [new, Option.mem_def, List.getElem?_set_ne e] at hlp; exact hlp)
      simp only [finD, d6, s5, yn, yn', Option.mem_def, List.getElem?_set_ne e] at this ⊢; exact this
  have grows : ∃ ll, (finL X n i job x' wl').disk = (finL X n i job x wl).disk ++ ll ∧ ∃ la, w'.s.disk = w.s.disk ++ la ∧
      (∀ e ∈ w.d.kept, e ∈ w'.d.kept) ∧ (∀ e ∈ w'.d.kept, ∀ e' ∈ w'.d.kept, e.2 = e'.2 → e.1 = e'.1) ∧
      (∀ a ∈ la, ((4 :: (List.ofFn a.rho ++ pack (List.ofFn a.t)), keyName (seen κ gt gp) a.rho a.t) ∈ w'.d.kept ∧
        ∃ text : Bytes, text.length = 128 ∧ (5 :: text ++ keyName (seen κ gt gp) a.rho a.t, digestBytes a.name) ∈ w'.d.kept) ∧
        (Ends a.rho → ∃ k ∈ (finL X n i job x' wl').disk, k.1 = num a.party)) ∧
      ∀ k ∈ ll, (∀ k' ∈ (finL X n i job x wl).disk, k'.1 ≠ k.1) ∧ ∃ a, la = [a] ∧ Ends a.rho ∧ ShareMirror (seen κ gt gp) (some c) k a := by
    have keep (e : x'.stored = x.stored) : (finL X n i job x' wl').disk = (finL X n i job x wl).disk ++ [] := by
      simp only [finL, Member.takeShare, e, List.append_nil]
    rcases disk with ⟨e1, e2, e3⟩ | ⟨a, text, e1, e2, e3, e4, e5, e6⟩
    · exact ⟨[], keep e3, [], by simpa using e1, fun _ h => e2 ▸ h, e2 ▸ M.kept.2 tw₀, nofun, nofun⟩
    have ai : num a.party = i := e2 ▸ T.base.me.1.symm.trans hi
    have fin (ll) (h1 : (finL X n i job x' wl').disk = (finL X n i job x wl).disk ++ ll)
        (h2 : Ends a.rho → ∃ k ∈ (finL X n i job x' wl').disk, k.1 = num a.party)
        (h3 : ∀ k ∈ ll, (∀ k' ∈ (finL X n i job x wl).disk, k'.1 ≠ k.1) ∧ ∃ a', [a] = [a'] ∧ Ends a'.rho ∧ ShareMirror (seen κ gt gp) (some c) k a') :=
      (⟨ll, h1, [a], e1, fun e h => e3 ▸ .tail _ (.tail _ h), fun e he e' he' u => (e5 tw e he e' he' u).elim id fun h => M.kept.2 tw₀ e h.1 e' h.2 u,
        fun a' h => by cases List.mem_singleton.1 h; exact ⟨⟨e3 ▸ .tail _ (.head _), text, e4, e3 ▸ .head _⟩, h2⟩, h3⟩ :
      ∃ ll, (finL X n i job x' wl').disk = (finL X n i job x wl).disk ++ ll ∧ ∃ la, w'.s.disk = w.s.disk ++ la ∧
      (∀ e ∈ w.d.kept, e ∈ w'.d.kept) ∧ (∀ e ∈ w'.d.kept, ∀ e' ∈ w'.d.kept, e.2 = e'.2 → e.1 = e'.1) ∧
      (∀ a ∈ la, ((4 :: (List.ofFn a.rho ++ pack (List.ofFn a.t)), keyName (seen κ gt gp) a.rho a.t) ∈ w'.d.kept ∧
        ∃ text : Bytes, text.length = 128 ∧ (5 :: text ++ keyName (seen κ gt gp) a.rho a.t, digestBytes a.name) ∈ w'.d.kept) ∧
        (Ends a.rho → ∃ k ∈ (finL X n i job x' wl').disk, k.1 = num a.party)) ∧
      ∀ k ∈ ll, (∀ k' ∈ (finL X n i job x wl).disk, k'.1 ≠ k.1) ∧ ∃ a, la = [a] ∧ Ends a.rho ∧ ShareMirror (seen κ gt gp) (some c) k a)
    split_ifs at e6 with en
    swap
    · exact fin [] (keep e6) (fun h => (en h).elim) nofun
    obtain ⟨cert, e6⟩ := e6
    rcases hf : X.disk.find? (·.1 = i) with _ | k
    · rcases hs : x.stored with _ | k
      · refine fin [(i, ⟨⟨a.rho, a.t, digestBytes a.name⟩, x.task.who.name (seen κ gt gp), x.me, wd, a.s1, x.link⟩)]
          (by simp [finL, Member.takeShare, hf, hs, e6]) (fun _ => by simp [finL, Member.takeShare, hf, e6, ai]) fun k hk => ?_
        cases List.mem_singleton.1 hk
        refine ⟨fun k' hk' => ?_, a, rfl, en, ai, e2 ▸ T.base.me.2, rfl, rfl, rfl, rfl, hi, rfl, c, rfl, by rw [T.base.task.1]⟩
        simpa using List.find?_eq_none.1 hf k' (by simpa [finL, Member.takeShare, hf, hs] using hk')
      · exact fin [] (keep (O.stored (by simp [hs]))) (fun _ => by simp [finL, Member.takeShare, hf, e6, ai]) nofun
    · exact fin [] (by simp [finL, Member.takeShare, hf]) (fun _ => ⟨k, List.mem_append_left _ (List.mem_of_find?_eq_some hf),
        by simpa [ai] using List.find?_some hf⟩) nofun
  obtain ⟨ll, g1, la, g2, g3, g4, g5, g6⟩ := grows
  have kept : ∀ a ∈ w'.s.disk, (4 :: (List.ofFn a.rho ++ pack (List.ofFn a.t)), keyName (seen κ gt gp) a.rho a.t) ∈ w'.d.kept ∧
      ∃ text : Bytes, text.length = 128 ∧ (5 :: text ++ keyName (seen κ gt gp) a.rho a.t, digestBytes a.name) ∈ w'.d.kept := fun a ha =>
    (List.mem_append.1 (g2 ▸ ha)).elim (fun h => (M.kept.1 a h).imp (g3 _) fun u => u.imp fun _ u => u.imp_right (g3 _)) fun h => (g5 a h).1
  have held : ∀ k ∈ (finL X n i job x' wl').disk, ∃ k' ∈ w'.s.stored' κ k, ShareMirror (seen κ gt gp) X.record k k' := fun k hk => by
    rcases List.mem_append.1 (g1 ▸ hk) with h | h
    · obtain ⟨k', u, v⟩ := M.held k h
      refine ⟨k', ?_, v⟩
      obtain ⟨j, hj, u⟩ := Option.bind_eq_some_iff.1 u
      refine Option.bind_eq_some_iff.2 ⟨j, hj, ?_⟩
      unfold Gyre.Keyed.Typed.State.stored at u ⊢; rw [g2, List.find?_append, u]; rfl
    · obtain ⟨fresh, a, rfl, en, v⟩ := g6 k h
      refine ⟨a, Option.bind_eq_some_iff.2 ⟨a.party, party_some.2 v.1, ?_⟩, hc ▸ v⟩
      unfold Gyre.Keyed.Typed.State.stored
      rw [g2, List.find?_append, v.2.2.1, of_bytes, List.find?_eq_none.2 fun a' ha' u => ?_]
      · simp
      · obtain ⟨u1, u2⟩ : a'.party = a.party ∧ a'.name = a.name := by simpa using u
        have := (kept_keys g4 kept a' (by simp [g2, ha']) a (by simp [g2]) u2).1
        obtain ⟨k', hk', e⟩ := M.taken a' ha' (this ▸ en)
        exact fresh k' hk' (by rw [e, u1, v.1])
  have opens : ∀ e ∈ (finL X n i job x wl).opens, e ∈ (finL X n i job x' wl').opens := fun e he => by
    simp only [Drawn.State.opens, List.mem_dedup, List.mem_flatMap, List.map_map, List.mem_map] at he ⊢
    obtain ⟨u, hu, a, ha, rfl⟩ := he
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hu
    by_cases e : n = k
    · subst e; cases old.symm.trans hk
      have past (s) (h : x.phase = .hello s) : False := by simp [show x.log = [] from P.fresh.2 s h] at ha
      exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self hn), a, f6 a ha, by simp [Member.takeShare, O.batch past]⟩
    · exact ⟨u, List.mem_of_getElem? (by rw [new, List.getElem?_set_ne e]; exact hk), a, ha, rfl⟩
  refine ⟨⟨d1.trans M.linked.1, s1 ▸ M.linked.2⟩, ⟨d2.trans M.record.1, s2 ▸ M.record.2⟩, ?_, each, ?_, s3 ▸ M.approved, s4.trans M.forged,
    fun h => by simp [finL, hc] at h, fun k hk => ?_, fun _ => kept_keys g4 kept, ?_, M.seeds, s2 ▸ M.typed, b1 ▸ b2 ▸ M.book,
    fun _ c' hc' => ?_, held, fun l u => ?_, fun e he name B k hj => ?_, ⟨kept, fun _ => g4⟩, fun a ha en => ?_⟩
  · simpa [finL, finD, d4, d6, s5] using M.procs
  · have := T'.shaded.same.2.2.1
    simp only [finL, finD, Member.takeShare, d3, hd, List.map_append, List.find?_map, T'.shaded.who.2.1, hi', Option.isSome_map, Function.comp_def]
    congr 1
    split_ifs
    · rfl
    · rcases h1 : y'.stored with _ | a <;> rcases h2 : x'.stored with _ | a' <;> rw [h1, h2] at this <;> simp at this ⊢
      exact this
  · obtain ⟨k', u, v⟩ := held k hk
    obtain ⟨j, -, u⟩ := Option.bind_eq_some_iff.1 u
    exact ⟨k', List.mem_of_find?_eq_some u, by rw [v.2.2.1, of_bytes], v.2.2.2.1, v.2.2.2.2.1⟩
  · obtain ⟨l, l1, l2, l3⟩ := M.first
    rcases first with e | ⟨sid, V, k, e, e1, e2, e3⟩
    · exact ⟨l, l1, fun e he => opens e (l2 e he), e ▸ l3⟩
    have ej : t.job = jobOf job := job_eq P
    refine ⟨(job, digestBytes sid, digestBytes V, k) :: l, List.nodup_cons.2 ⟨fun h => ?_, l1⟩, fun a ha => ?_,
      e ▸ .cons ⟨by rw [ej]; cases job <;> simp [jobOf], (of_bytes _).symm, (of_bytes _).symm, rfl, ej⟩ l3⟩
    · obtain ⟨⟨a1, a2, a3, a4⟩, ha, -, u2, u3, -, u5⟩ := forall₂_left l3.flip _ h
      simp only [of_bytes] at u2 u3 u5
      exact e3 ⟨a4, by rw [ej, ← u2, ← u3, ← u5]; exact ha⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · simp only [Drawn.State.opens, List.mem_dedup, List.mem_flatMap, List.map_map, List.mem_map]
        exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self hn), _, e2, by simp [Member.takeShare, e1]⟩
      · exact opens a (l2 a ha)
  · cases hc.symm.trans hc'; exact T'.ground
  · have same (h : x'.phase = x.phase) {r} (hr : x.phase = .running r) : peek l u (⟨i, job, { x' with stored := none }, wl'⟩ : Drawn.Proc p) =
        peek l u ⟨i, job, { x with stored := none }, wl⟩ := by
      simp only [peek, h, O.batch (by simp [hr]), hw.resolve_right (by simp [hr])]
    have was := M.opened l u
    rw [opened_eq] at was ⊢
    by_cases c₂ : (l = .dealtKey ∨ l = .spareCoins) ∧ u.length = 32 + 64 + 8
    swap
    · simp only [disclosed, filter_const, if_neg c₂, Option.map_none]
    rcases opened with ⟨e, h⟩ | ⟨r, r', y₀, h1, h2, h3, h4, h5, e⟩
    · rw [new, set_findSome old, ← was]
      · simp only [disclosed, finD, e]
      refine Option.ext fun v => ⟨fun a => ?_, fun a => ?_⟩
      · obtain ⟨r', h1, h2⟩ := (peek_some a).1
        exact (same (h r' h1 h2) ((h r' h1 h2).symm.trans h1)).symm.trans a
      · obtain ⟨r, h1, h2⟩ := (peek_some a).1
        exact (same (O.shown r h1 h2) h1).trans a
    cases T.shade.symm.trans h5
    obtain rfl := hw.resolve_right (by simp [h1])
    obtain ⟨B, u₀⟩ := T.phased.dealt (by simp [h1])
    have seed : y.seed = List.ofFn wl'.seed := by have := T.shaded.phase; simp only [h1] at this; exact this.2.1
    have head : disclosed (finD w'.d job y') l u =
        ((peek l u (⟨i, job, { x' with stored := none }, wl'⟩ : Drawn.Proc p)).map List.ofFn).or (disclosed (finD w.d job y) l u) := by
      simp only [disclosed, finD, e, List.findSome?_cons, peek, h3, h4, true_and, seed, O.batch (by simp [h1]), hi, u₀.keys.2.1, u₀.keys.2.2,
        bytesOf_bitsOf, filter_const, if_pos c₂]
      split_ifs <;> cases Drawn.party p (number (u.drop (32 + 64 + 4))) <;> simp [*]
    rw [head, was, new]
    rcases pk : peek l u (⟨i, job, { x' with stored := none }, wl'⟩ : Drawn.Proc p) with _ | v
    · rw [set_findSome old (by rw [pk]; simp [peek, h1, h2])]; rfl
    · rw [← new, findSome_only (l := (finL X n i job x' wl').procs) (List.getElem?_set_self hn) pk fun m hm b hb => ?_]
      · simp only [filter_const, if_pos c₂]; rfl
      rcases pb : peek l u b with _ | v'
      · rfl
      obtain ⟨⟨r₂, k1, -⟩, k2⟩ := peek_some pb
      obtain ⟨_, -, tb, e4, -, Pb⟩ := each m c hc b hb
      obtain ⟨_, -, ta, e5, -, Pa⟩ := each n c hc _ (List.getElem?_set_self hn)
      obtain ⟨k3, k4⟩ := List.append_inj' (k2.symm.trans (peek_some pk).2) (by simp [word])
      obtain ⟨Bb, q1, q2⟩ := Pb.past (by simp [k1])
      obtain ⟨Ba, q3, q4⟩ := Pa.past (by simp [Member.takeShare, h3])
      rw [← Pb.party.2.1, ← Pa.party.2.1, word_num hN] at k4
      exact (nt ⟨m, n, hm, tb, e4, ta, e5, by rw [Pb.party.2.2.1, Pa.party.2.2.1, k4], Bb, q1, Ba, q3,
        q2.trans ((congrArg digestOf (List.append_inj k3 (by simp)).2).trans q4.symm)⟩).elim
  · have grow {j} {h : Share} (u : (finL X n i job x wl).stored j name = some h) : (finL X n i job x' wl').stored j name = some h := by
      obtain ⟨a, u', rfl⟩ := Option.map_eq_some_iff.1 u
      unfold Drawn.State.stored; rw [g1, List.find?_append, u']; rfl
    rcases List.mem_or_eq_of_mem_set (new ▸ he) with h | rfl
    · exact (M.signs e h name B k hj).imp fun _ u => ⟨grow u.1, u.2⟩
    · exact (M.signs _ (List.mem_of_getElem? old) name B k hj).imp fun _ u => ⟨grow u.1, f1 ▸ u.2⟩
  · rcases List.mem_append.1 (g2 ▸ ha) with h | h
    · exact (M.taken a h en).imp fun k u => ⟨g1 ▸ List.mem_append_left _ u.1, u.2⟩
    · exact (g5 a h).2 en
end Gyre.Party.Bridge
