import Gyre.Party.Many.Proof.DeliverFin
import Gyre.Party.Many.Proof.DeliverMember
import Gyre.Party.Many.Proof.Couple
import Gyre.Party.Bridge.Proof.DeliverStep
/-! # One step inside a delivery keeps the relation -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records.Typed (In Mark everyone num_same)
open Gyre.Party.Drawn (Wallet)
open Gyre.Party.Bridge (of_bytes findSome_only set_findSome forall₂_left bytesOf_bitsOf)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32}

variable (κ) in
/-- What a disclosed process shows at one input of the hash. -/
def peek (ids : Fin p.N → Seed) (l : Label) (b : Bytes) (x : LProc p) : Option Seed32 := match x.member.1.phase with
  | .running r => if r.vote = .disclosed ∧ b.take (32 + 64 + 4) = List.ofFn x.member.2.seed ++ x.member.1.batch.sid ++ word x.member.1.me then
      (party κ (publics κ ids) x.record (number (b.drop (32 + 64 + 4)))).map fun j => if l = .dealtKey then x.member.2.keys j else x.member.2.coins j
    else none
  | _ => none
omit [Width] in
theorem opened_eq (ids) (s : Drawn.State p) (l b) : Drawn.opened κ ids s l b =
    (s.procs.findSome? (peek κ ids l b)).filter fun _ => (l = .dealtKey ∨ l = .spareCoins) ∧ b.length = 32 + 64 + 8 := rfl
omit [Width] in
theorem peek_some {ids l b} {x : LProc p} {v} (h : peek κ ids l b x = some v) : (∃ r, x.member.1.phase = .running r ∧ r.vote = .disclosed) ∧
    b.take (32 + 64 + 4) = List.ofFn x.member.2.seed ++ x.member.1.batch.sid ++ word x.member.1.me := by
  unfold peek at h
  split at h
  · split_ifs at h with c <;> exact ⟨⟨_, ‹_›, c.1⟩, c.2⟩
  · cases h
theorem Phased.unstored {O : Oracles} {x : Member} {wl : Wallet p} {t} (h : Phased gt H E O x wl t) :
    Phased gt H E O { x with stored := none } wl t := by
  unfold Phased at h ⊢; dsimp only
  split <;> rename_i e <;> simp only [e] at h
  · exact h
  · obtain ⟨B, u, v⟩ := h; exact ⟨B, { u with }, v⟩
  · obtain ⟨B, h, u, v⟩ := h; exact ⟨B, h, { u with }, v⟩
  · obtain ⟨B, D, u, v⟩ := h; exact ⟨B, D, { u with }, { v with }⟩
theorem job_eq {v pub σ q y t} (m : ProcMirror (p := p) H E gt gp v pub σ q y t) : t.duty.job = jobOf q.job := by
  obtain ⟨held, e, h⟩ := m.task
  rw [m.base.task.2.2.1, e]
  rcases hj : q.job with _ | ⟨name, B, w⟩ | ⟨name, c⟩ <;> rw [hj] at h
  · rfl
  all_goals obtain ⟨s, rfl, k⟩ := Option.map_eq_some_iff.1 h.symm; cases k; rfl
/-- The values of the members in the order of their numbers, read at a number. -/
theorem Seated.read {pub c r} (S : Seated gt gp pub c r) {γ : Type} (f : Party p → γ) (i : ℕ) :
    (if i = 0 then none else ((everyone r.com).map f)[i - 1]?) = (party κ pub c i).map f := by
  have len : (everyone r.com).length = c.keys.length := by rw [Records.Typed.everyone_length, S.card]
  rw [← S.member]
  by_cases hi : i ∈ c.all
  · have := mem_all.1 hi
    have lt : i - 1 < (everyone r.com).length := by omega
    have e : num r.com (everyone r.com)[i - 1] = i := by
      have := congrArg (·[i - 1]?) S.all
      simp only [List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Committee.all, upTo] at this
      rw [List.getElem?_range' (by omega)] at this
      exact (Option.some.inj this).trans (by omega)
    rw [if_neg (by omega), List.getElem?_map, List.getElem?_eq_getElem lt]
    exact congrArg _ ((Records.Typed.member_of S.ok (Records.Typed.mem_everyone.1 (List.getElem_mem lt))).symm.trans (congrArg _ e))
  · have : Records.Typed.member r.com i = none := Option.eq_none_iff_forall_ne_some.2 fun j e =>
      hi ((Records.Typed.member_some e).2 ▸ S.mem.1 (Records.Typed.member_some e).1)
    rw [this]
    split_ifs with z
    · rfl
    · exact List.getElem?_eq_none (by rw [mem_all] at hi; rw [List.length_map]; omega)

/-- The translator knows whether the caller keeps a new share. -/
theorem There.keeps {z v n x wl w y t} {X : Drawn.State p} {q : LProc p} (h : There gt gp z H E sign v q.record q.slot n x wl w y t)
    (b : Beside X w) (qp : t.party = q.party) : (w.d.state.held y.slot).isNone = ((X.held q.slot).map (·.held)).isNone ∧
      ∀ name, w.d.state.had id y.party name ↔ X.had (·.sharing) q.party name := by
  obtain ⟨-, -, w3, -, -, -, -, -, w9⟩ := h.shaded.who
  refine ⟨?_, fun name => ?_⟩
  · simp only [State.held, Desk.state, b.1, b.2, w9, h.base.me.2.2.2, Option.isNone_map, List.zipIdx_map, List.find?_map]; rfl
  · simp only [State.had, Desk.state, b.1, w3, qp, List.mem_map, exists_exists_and_eq_and]; rfl
theorem steps : Steps := by
  intro p κ K gt gp z H E Ends sign v X n q job x x' wl wl' w w' y t y' t' hq hj ⟨hd, hg⟩ hx M T F T' O hw tw nt
  subst hj
  have hn : n < X.procs.length := (List.getElem?_eq_some_iff.1 hq).1
  obtain ⟨⟨d1, d2, d3, d5, y₂, d6⟩, ⟨s1, s3, t₂, s5, s6⟩, b1, ⟨f1, f2, f3, -, -, f6⟩, first, disk, opened⟩ := F
  dsimp only at f1 f2 f3 f6 disk opened first
  have tw₀ : w.d.twin = false := by by_contra c; simp [d5 (by simpa using c)] at tw
  have yn : y.n = n := T.shaded.who.1
  have yn' : y'.n = n := T'.shaded.who.1
  have ns : n < w.d.shades.length := (List.getElem?_eq_some_iff.1 T.shade).1
  have nt' : n < w.s.procs.length := (List.getElem?_eq_some_iff.1 T.proc).1
  obtain rfl : t₂ = t' := by have := T'.proc; rw [s5, List.getElem?_set_self nt'] at this; exact Option.some.inj this
  have old : (finL κ v X n q x wl).procs[n]? = some { q with member := ({ x with stored := none }, wl) } := List.getElem?_set_self hn
  have new : (finL κ v X n q x' wl').procs = (finL κ v X n q x wl).procs.set n { q with member := ({ x' with stored := none }, wl') } :=
    (List.set_set ..).symm
  obtain ⟨sh, -, tp, e3, -, P⟩ := M.each n _ old
  cases T.proc.symm.trans e3
  have com : t₂.com = t.com := congrArg (·.who.com) s6
  have party : t₂.party = t.party := num_same T.base.ok (com ▸ T'.base.me.2.2.1) T.base.me.2.2.1
    ((com ▸ T'.base.me.1.symm).trans (f2.trans T.base.me.1))
  have qp : t.party = q.party := P.party.1
  have each : ∀ (k : ℕ), ∀ lp ∈ (finL κ v X n q x' wl').procs[k]?, ∃ sh ∈ (finD w'.d q.job y').shades[k]?, ∃ tp ∈ w'.s.procs[k]?,
      sh.n = k ∧ ProcMirror H E gt gp v z.public w'.s.seeds lp sh tp := fun k lp hlp => by
    by_cases e : n = k
    · subst e
      cases hlp.symm.trans (List.getElem?_set_self hn)
      obtain ⟨⟨-, w2⟩, ⟨m1, m2, -⟩, ph⟩ := T'.shaded
      refine ⟨{ y' with stored := none, job := q.job }, ?_, _, T'.proc, yn', { T'.base with }, fun R => (T'.phased.coins R).unstored,
        ⟨⟨rfl, w2⟩, ⟨m1, m2, rfl, False.elim⟩, ph⟩, T'.slot.1, f1 ▸ P.task, ⟨party.trans qp, rfl⟩, rfl, fun s h => ?_⟩
      · show (w'.d.shades.set y'.n _)[n]? = _
        rw [yn', List.getElem?_set_self (by rw [d6]; simpa using ns)]
      · obtain ⟨e, s, h⟩ := O.hello s h
        exact e.trans (P.fresh.2 s h)
    · have := M.each k lp (by rw [new, Option.mem_def, List.getElem?_set_ne e] at hlp; exact hlp)
      simp only [finD, d6, s5, s1, yn, yn', Option.mem_def, List.getElem?_set_ne e] at this ⊢; exact this
  have filed := M.filed.2 _ (List.mem_of_getElem? old)
  have grows : (∀ e ∈ w.d.kept, e ∈ w'.d.kept) ∧ Distinct w'.d.kept ∧ (∀ a ∈ w'.s.disk, Titled gt gp w'.d.kept a.1 ∧ a.1.record.com.Ok ∧ (a.1.fit → a.1.record.com.Fit)) ∧
      List.Forall₂ (ShareMirror gt gp z.public w'.s.seeds) (finL κ v X n q x' wl').disk (w'.s.disk.filter fun k => Ends k.1.rho) ∧
      (x'.stored = x.stored ∨ x.stored = none) := by
    have keep (e : x'.stored = x.stored) : (finL κ v X n q x' wl').disk = (finL κ v X n q x wl).disk := by simp only [finL, e]
    rcases disk with ⟨e1, e2, e3⟩ | ⟨name, rho, u, s₁, text, e1, e2, e3, e4, e5, e6⟩
    · exact ⟨fun _ h => e2 ▸ h, e2 ▸ M.kept.2 tw₀, fun a ha => ⟨e2 ▸ M.kept.1 a (e1 ▸ ha), M.sound a (e1 ▸ ha)⟩, keep e3 ▸ e1 ▸ s1 ▸ M.shares, .inl e3⟩
    have sub (e) (h : e ∈ w.d.kept) : e ∈ w'.d.kept := e3 ▸ .tail _ (.tail _ h)
    have none' : x.stored = none := Option.not_isSome_iff_eq_none.1 fun s => e2 (hx s)
    refine ⟨sub, fun e he e' he' k => (e5 tw e he e' he' k).elim id fun h => M.kept.2 tw₀ e h.1 e' h.2 k, fun a ha => ?_, ?_, .inr none'⟩
    · rcases List.mem_append.1 (e1 ▸ ha) with h | h
      · exact ⟨(M.kept.1 a h).imp (sub _) fun k => k.imp fun _ k => k.imp_right (sub _), M.sound a h⟩
      · cases List.mem_singleton.1 h
        exact ⟨⟨e3 ▸ .tail _ (.head _), text, e4, e3 ▸ .head _⟩, T.base.ok, id⟩
    have was := M.shares
    rw [e1, List.filter_append, s1]
    split_ifs at e6 with en
    · obtain ⟨cert, e6⟩ := e6
      simp only [finL, none', e6, Option.toList_none, Option.toList_some, List.map_nil, List.map_cons, List.append_nil] at was ⊢
      rw [List.filter_cons_of_pos (by exact decide_eq_true en)]
      refine List.rel_append was (.cons ⟨⟨qp, qp ▸ T.base.me.2.1, qp ▸ T.base.me.2.2.1, qp ▸ T.base.me.1⟩, ⟨rfl, rfl, rfl⟩, T.base.who,
        ⟨T.base.name.2.1, T.base.name.2.2, by rw [T.base.task.1]⟩, qp ▸ T.slot.1, rfl, (T.base.who.fit T.ground.root).symm⟩ .nil)
    · rw [List.filter_cons_of_neg (by exact fun k => en (of_decide_eq_true k)), List.filter_nil, List.append_nil, keep e6]; exact was
  obtain ⟨g3, g4, g5, g6, g7⟩ := grows
  have more : ∀ h ∈ (finL κ v X n q x wl).disk, h ∈ (finL κ v X n q x' wl').disk := fun h hh => by
    rcases g7 with e | e <;> simp only [finL, e] at hh ⊢
    · exact hh
    · exact List.mem_append_left _ (by simpa using hh)
  have logs (k : ℕ) : ∀ u ∈ (finL κ v X n q x wl).procs[k]?, ∃ u' ∈ (finL κ v X n q x' wl').procs[k]?, u'.job = u.job ∧
      ∀ e ∈ Drawn.log u.member, e ∈ Drawn.log u'.member := fun u hk => by
    by_cases e : n = k
    · subst e; cases old.symm.trans hk
      refine ⟨_, List.getElem?_set_self hn, rfl, fun e he => ?_⟩
      obtain ⟨a, ha, rfl⟩ := mem_logOf.1 he
      have past (s) (h : x.phase = .hello s) : False := ha.elim (fun ha => by obtain ⟨_, c, -⟩ := mem_gifted.1 ha; cases h.symm.trans c)
        fun ha => by simp [show x.log = [] from P.fresh.2 s h] at ha
      exact mem_logOf.2 ⟨a, ha.imp (O.gave a) (f6 a), by simp [O.batch past]⟩
    · exact ⟨u, by rw [new, Option.mem_def, List.getElem?_set_ne e]; exact hk, rfl, fun _ h => h⟩
  have opens : ∀ e ∈ (finL κ v X n q x wl).opened Drawn.log, e ∈ (finL κ v X n q x' wl').opened Drawn.log := fun e he => by
    simp only [State.opened, List.mem_dedup, List.mem_flatMap, List.mem_map] at he ⊢
    obtain ⟨u, hu, a, ha, rfl⟩ := he
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hu
    obtain ⟨u', hu', j, l⟩ := logs k u hk
    exact ⟨u', List.mem_of_getElem? hu', a, l a ha, by rw [j]⟩
  have counts : ∀ e ∈ w.s.first, ((e.job matches .reshare ..) → e.count = 0) ∧ (e.breaks → (finL κ v X n q x' wl').Broken Drawn.log (digestBytes e.root)) :=
    fun e he => (M.counts e he).imp_right fun c b => (c b).mono (fun _ h => h) fun k u hu ne =>
      let ⟨u', hu', _, l⟩ := logs k u hu; let ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ne; ⟨u', hu', List.ne_nil_of_mem (l a ha)⟩
  have named {lp} (h : lp ∈ (finL κ v X n q x' wl').procs) : ∃ lp' ∈ (finL κ v X n q x wl).procs, lp'.record = lp.record ∧
      lp'.member.1.task = lp.member.1.task :=
    (List.mem_or_eq_of_mem_set (new ▸ h)).elim (fun h => ⟨lp, h, rfl, rfl⟩) fun e => ⟨_, List.mem_of_getElem? old, by rw [e], by rw [e]; exact f1.symm⟩
  have st := T'.shaded.same.2.2.1
  refine ⟨⟨d1.trans (s1 ▸ M.seeds.1), d1 ▸ M.seeds.2⟩, s1 ▸ M.slots, fun a ha => b1 ▸ M.shown a (s1 ▸ ha), ?_, each, ⟨?_, ?_⟩, g6, ?_,
    fun a ha => (g5 a ha).2, s3 ▸ M.approved, fun lp h a ha => ?_, ?_, ?_, fun k u hu => ?_, fun l u => ?_, ⟨fun a ha => (g5 a ha).1, fun _ => g4⟩,
    ⟨fun k hk => ?_, fun lp h => ?_⟩, fun lp h c hc => ?_⟩
  · simpa [finL, finD, d6, s5] using M.procs
  · obtain ⟨-, -, w3, w4, -, -, -, -, w9⟩ := T'.shaded.who
    simp only [finL, finD, d2, hd, List.map_append, w3, w4, w9, T'.base.task.1, T'.base.me.2.2.2, party, qp]
    congr 1
    rcases h1 : y'.stored with _ | a <;> rcases h2 : x'.stored with _ | a' <;> rw [h1, h2] at st <;> simp at st ⊢
    simp only [Entry.shade, st]
  · obtain ⟨held, had⟩ := T'.keeps ⟨d2.trans hd, d3.trans hg⟩ (party.trans qp)
    rcases h1 : y'.stored with _ | a <;> rcases h2 : x'.stored with _ | a' <;> rw [h1, h2] at st <;> try cases st
    · simp [finL, finD, keptL, Member.takeShare, h1, h2, d3, hg]
    have e : a.1 = a'.1.sharing.name := (Prod.mk.inj (Option.some.inj st)).1
    simp only [finL, finD, keptL, Member.takeShare, h1, h2, Option.elim_some, held, had, d2, d3, hd, hg, List.length_map, e]
    by_cases k : X.had (·.sharing) q.party a'.1.sharing.name <;> rcases X.held q.slot with _ | _ <;> simp [k]
  · rcases g7 with e | e
    · rw [show (finL κ v X n q x' wl').disk = (finL κ v X n q x wl).disk by simp only [finL, e],
        show (finL κ v X n q x' wl').gone = (finL κ v X n q x wl).gone by
          have : keptL X q x' = keptL X q x := by simp only [keptL, Member.takeShare, e]
          simp only [finL, this, e]]
      exact M.once
    have was := M.once
    simp only [finL, keptL, Member.takeShare, e, ite_self, Option.filter_none, Option.isSome_none, Bool.false_eq_true, if_false, Option.toList_none,
      List.map_nil, List.append_nil, List.nil_append] at was
    intro i h hh ng k lt h' hh' pt
    have ng' : i ∉ X.gone := fun g => ng (by simp only [finL]; split_ifs; exacts [g, List.mem_append_right _ g])
    rcases lt_or_ge i X.disk.length with a | a
    · simp only [finL, Option.mem_def, List.getElem?_append_left a, List.getElem?_append_left (lt.trans a)] at hh hh'
      exact was i h hh ng' k lt h' hh' pt
    rcases h2 : x'.stored with _ | a'
    · simp [finL, h2, List.getElem?_eq_none a] at hh
    simp only [finL, h2, Option.mem_def, List.getElem?_append_right a, Option.toList_some, List.map_cons, List.map_nil, List.getElem?_singleton] at hh ng hh'
    split_ifs at hh with z
    cases hh
    obtain rfl : i = X.disk.length := by omega
    rw [List.getElem?_append_left lt] at hh'
    split_ifs at ng with kept
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 kept
      simp only [keptL, Member.takeShare, h2, Option.filter_eq_some_iff, decide_eq_true_eq] at hb
      split_ifs at hb <;> cases hb.1
      exact fun e => hb.2 ⟨h', List.mem_of_getElem? hh', pt, e⟩
    · exact absurd (List.mem_append_left _ (List.mem_singleton_self _)) ng
  · obtain ⟨lp', h', -, e⟩ := named h
    exact (M.signs lp' h' a (e ▸ ha)).imp fun _ k => ⟨more _ k.1, k.2⟩
  · obtain ⟨l, l1, l2, l3⟩ := M.first
    rcases first with e | ⟨sid, V, k, e, e1, e2, e3⟩
    · exact ⟨l, l1, fun e he => opens e (l2 e he), e ▸ l3⟩
    have ej : t.duty.job = jobOf q.job := (job_eq P :)
    rw [e]
    split_ifs at e2 with re
    · obtain ⟨a, _, ha⟩ : ∃ a n, t.duty.job = .reshare a n := by
        rcases T.base.job with k | k | ⟨-, _, -, k⟩
        exacts [absurd (re.symm.trans k.1) nofun, absurd (re.symm.trans k.1) nofun, ⟨_, _, k⟩]
      exact ⟨l, l1, fun e he => opens e (l2 e he), by rw [List.filter_cons_of_neg (by simp [ha])]; exact l3⟩
    rw [List.filter_cons_of_pos (by
      rcases T.base.job with k | ⟨-, _, -, k⟩ | k
      exacts [by simp [k.2], by simp [k], absurd k.1 re])]
    refine ⟨(q.job, digestBytes sid, digestBytes V, k) :: l, List.nodup_cons.2 ⟨fun h => ?_, l1⟩, fun a ha => ?_,
      .cons ⟨ej, (of_bytes _).symm, (of_bytes _).symm, rfl⟩ l3⟩
    · obtain ⟨a, ha, u1, u2, u3, -⟩ := forall₂_left l3.flip _ h
      simp only [of_bytes] at u2 u3
      exact e3 ⟨a, (List.mem_filter.1 ha).1, u1.trans ej.symm, u2, u3⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · simp only [State.opened, List.mem_dedup, List.mem_flatMap, List.mem_map]
        exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self hn), _, mem_logOf.2 ⟨_, .inr e2, rfl⟩, by simp [e1]⟩
      · exact opens a (l2 a ha)
  · rcases first with e | ⟨sid, V, k, e, -, e2, -⟩ <;> rw [e]
    · exact counts
    have gave (re : t.duty.job matches .reshare ..) : k = 0 ∧ gifted x' ≠ [] := by
      rwa [if_pos (by
        rcases T.base.job with k | ⟨-, _, -, k⟩ | k
        exacts [by simp [k.2] at re, by simp [k] at re, k.1])] at e2
    refine List.forall_mem_cons.2 ⟨⟨fun re => (gave re).1, fun b => ⟨n, M.breaks n t T.proc b, _, List.getElem?_set_self hn, ?_⟩⟩, counts⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (gave b.1).2
    exact List.ne_nil_of_mem (mem_logOf.2 ⟨a, .inl ha, rfl⟩)
  · rw [s5] at hu
    by_cases e : n = k
    · subst e; cases hu.symm.trans (List.getElem?_set_self nt'); exact s6 ▸ M.breaks n t T.proc
    · exact M.breaks k u (by rwa [Option.mem_def, List.getElem?_set_ne e] at hu)
  · have same (h : x'.phase = x.phase) {r} (hr : x.phase = .running r) :
        peek κ v.ids l u { q with member := ({ x' with stored := none }, wl') } = peek κ v.ids l u { q with member := ({ x with stored := none }, wl) } := by
      simp only [peek, h, O.batch (by simp [hr]), hw.resolve_right (by simp [hr]), f2]
    have was := M.opened l u
    rw [opened_eq] at was ⊢
    by_cases c₂ : (l = .dealtKey ∨ l = .spareCoins) ∧ u.length = 32 + 64 + 8
    swap
    · simp only [disclosed, Bridge.filter_const, if_neg c₂, Option.map_none]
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
    have head : disclosed (finD w'.d q.job y') l u = ((peek κ v.ids l u { q with member := ({ x' with stored := none }, wl') }).map List.ofFn).or
        (disclosed (finD w.d q.job y) l u) := by
      have rd (f : Party p → Bytes) := T.base.who.read f (number (u.drop (32 + 64 + 4)))
      simp only [disclosed, finD, e, List.findSome?_cons, peek, h3, h4, true_and, seed, O.batch (by simp [h1]), f2, u₀.keys.2.1, u₀.keys.2.2,
        bytesOf_bitsOf, Bridge.filter_const, if_pos c₂, T.ground.root.publics]
      by_cases a : u.take (32 + 64 + 4) = List.ofFn wl'.seed ++ x.batch.sid ++ word x.me
      · by_cases k : l = .dealtKey <;> simp only [if_pos a, k, if_true, if_false, rd] <;>
          cases Many.party κ z.public q.record (number (u.drop (32 + 64 + 4))) <;> simp
      · simp only [if_neg a, Option.map_none, Option.none_or]
    rw [head, was, new]
    rcases pk : peek κ v.ids l u { q with member := ({ x' with stored := none }, wl') } with _ | u'
    · rw [set_findSome old (by rw [pk]; simp [peek, h1, h2])]; rfl
    · rw [← new, findSome_only (l := (finL κ v X n q x' wl').procs) (List.getElem?_set_self hn) pk fun m hm b hb => ?_]
      · simp only [Bridge.filter_const, if_pos c₂]; rfl
      rcases pb : peek κ v.ids l u b with _ | v'
      · rfl
      obtain ⟨⟨r₂, k1, -⟩, k2⟩ := peek_some pb
      obtain ⟨_, -, tb, -, -, Pb⟩ := each m b hb
      obtain ⟨k3, k4⟩ := List.append_inj' (k2.symm.trans (peek_some pk).2) (by simp [word])
      have small {c a y t} (B : Base gt gp z.public c a y t) : y.me < 2 ^ 32 := B.me.1 ▸ (B.who.small _).trans_lt (by norm_num)
      exact (nt (twin_of_clash (fun k lp h => let ⟨y, _, t, ht, _, P⟩ := each k lp h; ⟨y, t, ht, P⟩) ⟨m, n, hm, b, hb, _, List.getElem?_set_self hn,
        (word_inj (small Pb.base) (small T'.base)).1 k4, by simp [k1], by simp [h3], (List.append_inj k3 (by simp)).2⟩)).elim
  · rcases List.mem_append.1 hk with h | h
    · exact (M.filed.1 k (List.mem_append_left _ h)).imp (g3 _) (g3 _)
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact filed.1.imp (g3 _) (g3 _)
  · obtain ⟨lp', h', e, e'⟩ := named h
    have := M.filed.2 lp' h'
    rw [Proc.named, e, e'] at this
    exact this.imp (.imp (g3 _) (g3 _)) fun k c hc i hi => g3 _ (k c hc i hi)
  · obtain ⟨lp', h', e, e'⟩ := named h
    exact s1 ▸ M.known lp' h' c (by rwa [Proc.named, e, e'])
end Gyre.Party.Many
