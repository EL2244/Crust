import Gyre.Party.Many.Proof.OuterJoinTools
/-! # The moves hash, link, erase, endorse and approve -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped ENNReal
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book Public)
open Gyre.Records.Typed (In Node Code calm_hash)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {dec : Decoder}
  {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {v : Locks p K} {zs : Seeds p.N (primitives p κ K)} {d : Desk p} {s : TState p κ K}
  {b : TBook p κ K} {x : Drawn.State p}

theorem moves_hash (y) : MoveMirrors κ K H E Ends dec (.hash y : Move p) := moves_of fun gt gp v z x d s b _ m _ _ _ _ => by
  show Coupled _ _ _ (.pure _) (rt H E gt gp z _ (hashB κ K wd (y.1, y.2.1)) d s b)
  rw [val_hashB]
  refine Coupled.pure (.inr ⟨?_, m⟩)
  obtain ⟨l, u, hu⟩ := y
  have at' (g : Table) : g.at l u = g (l, ⟨u, hu⟩) := dif_pos hu
  have key (hl : l = .dealtKey ∨ l = .spareCoins) : glued κ wd gt gp (l, ⟨u, hu⟩) = gp (l, ⟨u, hu⟩) := by
    cases e : decode (p := p) κ K wd (l, u) with
    | none => simp only [glued, e]
    | some y => simp only [glued, e]; rcases hl with rfl | rfl <;> cases y <;> rfl
  have ov (v : Seed) (k : Seed32) : Party.Drawn.inset v k = fun i => if i.val < (List.ofFn k).length then (List.ofFn k).getD i.val 0 else v i := by
    funext i; simp only [Party.Drawn.inset, List.length_ofFn]; split
    · rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_ofFn]
    · rfl
  dsimp only; rw [m.opened, at', at']
  cases l
  case dealtKey => simp only [Drawn.reply, key (.inl rfl)]; cases Drawn.opened κ v.ids x _ u; rfl; exact ov _ _
  case spareCoins => simp only [Drawn.reply, key (.inr rfl)]; cases Drawn.opened κ v.ids x _ u; rfl; exact ov _ _
  all_goals simp [Drawn.opened, Drawn.reply]

theorem moves_erase (j name) : MoveMirrors κ K H E Ends dec (.erase j name : Move p) := moves_of fun gt gp v z x d s b _ m _ _ _ _ => by
  simp only [answerB, Drawn.answer, rt_get, m.stored_eq]
  cases x.stored (·.sharing) j name with
  | none => exact Coupled.pure (.inr ⟨rfl, m⟩)
  | some y => exact Coupled.pure (.inr ⟨rfl, { m with
      disk := ⟨m.disk.1, congrArg (y.2 :: ·) m.disk.2⟩
      once := fun i h hi live => m.once i h hi fun e => live (.tail _ e) }⟩)

omit [Width] in
theorem mem_append_left {l : List α} {n : ℕ} {a} (h : a ∈ l[n]?) (l') : a ∈ (l ++ l')[n]? := by
  rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
/-- A new link key on the three sides. -/
theorem Mirror.linked (m : Mirror H E Ends gt gp v zs x d s b) {j u o} (hj : j ∉ p.C) (lt : s.seeds.length < K)
    (new : ∀ e ∈ s.seeds, ¬ (e.1 = j ∧ e.2.1 = u)) :
    Mirror H E Ends gt gp v zs { x with seeds := x.seeds ++ [(j, digestBytes u)] }
      { d with seeds := d.seeds ++ [(j, digestBytes u, (show Bytes from (zs.kem ⟨_, lt⟩).1))] } { s with seeds := s.seeds ++ [(j, u, o, (zs.kem ⟨_, lt⟩).1)] }
      { b with shown := ⟨_, lt⟩ :: b.shown } := by
  have at' {a : ℕ} {e} (he : e ∈ (s.seeds ++ [(j, u, o, (zs.kem ⟨_, lt⟩).1)])[a]?) :
      e ∈ s.seeds[a]? ∨ a = s.seeds.length ∧ e = (j, u, o, (zs.kem ⟨_, lt⟩).1) := by
    rcases lt_or_ge a s.seeds.length with q | q
    · exact .inl (by rwa [Option.mem_def, List.getElem?_append_left q] at he)
    · rw [Option.mem_def, List.getElem?_append_right q, List.getElem?_singleton] at he
      split_ifs at he
      exact .inr ⟨by omega, (Option.some.inj he).symm⟩
  exact { m with
    seeds := ⟨by rw [List.map_append, ← m.seeds.1]; rfl, by rw [List.map_append, ← m.seeds.2]; rfl⟩
    slots := ⟨by simpa using lt, fun a e he => (at' he).elim (m.slots.keys a e) fun q => by
        rw [q.2, show a = ⟨_, lt⟩ from Fin.ext q.1]; exact ⟨hj, rfl⟩, fun a a' e he e' he' q q' => by
      rcases at' he with k | ⟨k, rfl⟩ <;> rcases at' he' with k' | ⟨k', rfl⟩
      exacts [m.slots.once a a' e k e' k' q q', absurd ⟨q, q'⟩ (new e (List.mem_of_getElem? k)),
        absurd ⟨q.symm, q'.symm⟩ (new e' (List.mem_of_getElem? k')), k.trans k'.symm]⟩
    shown := fun a ha => by
      rw [List.length_append, List.length_singleton] at ha
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with q | q
      exacts [.tail _ (m.shown a q), (show a = ⟨_, lt⟩ from Fin.ext q) ▸ .head _]
    each := fun n q hq => let ⟨y, hy, t, ht, e, P⟩ := m.each n q hq
      ⟨y, hy, t, ht, e, { P with slot := let ⟨e, he, r⟩ := P.slot; ⟨e, mem_append_left he _, r⟩ }⟩
    shares := m.shares.imp fun _ _ S => { S with slot := let ⟨e, he, r⟩ := S.slot; ⟨e, mem_append_left he _, r⟩ }
    known := fun q hq c hc a ha => m.known q hq c hc a (by rw [List.length_append] at ha; omega) }
/-- The typed party takes the next slot and signs its key. -/
theorem draw_law {z : Ring p (primitives p κ K)} {j label origin old f T ids u}
    (hu : evC gt z b (Records.Typed.purposeOf label origin old f T ids) = u) (hj : j ∉ p.C) (mem : j ∈ (Records.Typed.seats z.public f T ids).members)
    (new : ∀ e ∈ s.seeds, ¬ (e.1 = j ∧ e.2.1 = u)) (lt : s.seeds.length < K) :
    rc gt (tabSvc z) (Records.Typed.drive enc (mat E) su H E z.public (.draw j label origin old f T ids) s) b =
      (tabSvc z (.sign j (enc (.link, gt (.hash (.link u (z.kem ⟨_, lt⟩).1))))) { b with shown := ⟨_, lt⟩ :: b.shown }).map fun r =>
        (({ ek := some (z.kem ⟨_, lt⟩).1, sigs := fun _ => r.1 }, { s with seeds := s.seeds ++ [(j, u, old.map (·.1), (z.kem ⟨_, lt⟩).1)] }), r.2) := by
  have calm : Records.Typed.Calm false (Records.Typed.purposeOf (p := p) (π := primitives p κ K) label origin old f T ids) :=
    (Records.Typed.Calm.elim (.pure _) fun _ => calm_hash _).bind fun _ => calm_hash _
  simp only [Records.Typed.drive]
  rw [rc_step calm, hu, dif_pos ⟨⟨hj, mem⟩, new, lt⟩, rc_bind, rc_use, real_key, PMF.pure_bind, rc_bind, Records.Typed.signOn, rc_bind, rc_hash,
    PMF.pure_bind, rc_use]
  rfl
theorem moves_link (sz : Sizes κ) (j c old) : MoveMirrors κ K H E Ends dec (.link j c old : Move p) :=
    moves_of fun gt gp v z x d s b G m _ _ _ _ => by
  have r := G.root
  simp only [answerB, Drawn.answer, rt_get, (r.sk j []).2, m.slot_eq, m.seeds_length.1, m.seeds_length.2]
  by_cases q₁ : j ∉ p.C ∧ Formed p c ∧ (show Bytes from z.public j) ∈ c.keys ∧ (∀ o ∈ old, Formed p o) ∧ s.seeds.length < K
  swap
  · rw [if_pos q₁, if_neg fun q => q₁ ⟨q.1, q.2.1, q.2.2.1, fun o ho => (q.2.2.2.2.1 o ho).1, q.2.2.2.2.2.2⟩]
    exact Coupled.pure (.inr ⟨rfl, m⟩)
  obtain ⟨hj, F, mem, Fo, lt⟩ := id q₁
  rw [if_neg (not_not.2 q₁)]
  refine (notes_purpose c).next fun d₁ g₁ _ => (Notes.elim notes_valid).next fun d₂ g₂ _ => (Notes.elim notes_record).next fun d₃ g₃ _ => ?_
  have ok : old.elim True (·.Valid (seen κ gt gp)) ↔ ∀ o ∈ old, o.Valid (seen κ gt gp) := by cases old <;> simp
  have m₃ := m.grown (g₁.trans (g₂.trans g₃))
  by_cases q₂ : old.elim True (·.Valid (seen κ gt gp)) ∧ c.parent = old.elim (zeros 64) (·.name (seen κ gt gp)) ∧ x.slot j (c.purpose (seen κ gt gp)) = none
  swap
  · rw [if_pos q₂, if_neg fun q => q₂ ⟨ok.2 fun o ho => (q.2.2.2.2.1 o ho).2, q.2.2.2.1, q.2.2.2.2.2.1⟩]
    exact Coupled.pure (.inr ⟨rfl, m₃⟩)
  rw [if_neg (not_not.2 q₂), if_pos ⟨hj, F, mem, q₂.2.1, fun o ho => ⟨Fo o ho, ok.1 q₂.1 o ho⟩, q₂.2.2, lt⟩]
  refine (Notes.elim fun o => (notes_purpose o).map _).next fun d₄ g₄ _ => ?_
  have pu : evC gt z b (Records.Typed.purposeOf c.label (digestOf c.origin)
      (old.elim none fun o => some (digestOf (o.purpose (seen κ gt gp)), (sheet κ K o).links)) c.f c.T c.keys) = digestOf (c.purpose (seen κ gt gp)) := by
    rw [seen_purpose F, digest_back, q₂.2.1]
    rcases old with _ | o
    · rw [Option.elim_none, Option.elim_none, digestOf_zeros]; rfl
    · rw [Option.elim_some, Option.elim_some, seen_record (ok.1 q₂.1 o rfl), digest_back]; rfl
  obtain ⟨u, hu⟩ : ∃ u, c.purpose (seen κ gt gp) = digestBytes u := ⟨_, seen_purpose F⟩
  rw [hu, digest_back] at pu
  rw [rt_move, draw_law pu hj (mem_seats_honest r.apart hj mem) (m.slot_none (hu ▸ q₂.2.2)) lt, fixed_map_sample, hu]
  have ek : (z.kem ⟨_, lt⟩).1 = κ.kemKey (List.ofFn (v.kem ⟨_, lt⟩)) := congrArg Prod.fst (r.kem _)
  have dg := seen_link (gt := gt) (gp := gp) u (ek ▸ (sz.kem _).1 : List.length (show Bytes from (z.kem ⟨_, lt⟩).1) = kemBytes)
  refine couple_signed hj _ (fun k => (digestBytes (gt (.hash (.link u (z.kem ⟨_, lt⟩).1)))).getD k.val 0)  fun R => ?_
  dsimp only
  rw [rt_note]
  refine ⟨_, rfl, .inr ⟨?_, ?_⟩⟩
  · simp only [linkRecord, Identity.sign, Drawn.oracles, (r.sk j _).1, nth, dif_pos lt]
    rw [ek] at dg ⊢
    exact congrArg (fun y => pure (_ ++ y)) ((congrArg (fun y => (seen κ gt gp).sign _ _ y (List.ofFn (R fun k => y.getD k.val 0))) dg).trans
      (sign_seen _ _ .link _ _))
  · have := ((m₃.grown g₄).noted (byte 3 :: (digestBytes u ++ (show Bytes from (z.kem ⟨_, lt⟩).1)))
      ((seen κ gt gp).digest 3 (digestBytes u ++ (show Bytes from (z.kem ⟨_, lt⟩).1)))).linked
      (o := (old.elim none fun o => some (digestOf (o.purpose (seen κ gt gp)), (sheet (p := p) κ K o).links)).map (·.1)) hj lt (m.slot_none (hu ▸ q₂.2.2))
    exact this.signed _
theorem moves_endorse (j a k u) : MoveMirrors κ K H E Ends dec (.endorse j a k u : Move p) := moves_of fun gt gp v z x d s b G m _ _ _ _ => by
  have r := G.root
  simp only [answerB, Drawn.answer]
  split <;> rename_i c
  · exact Coupled.pure (.inr ⟨rfl, m⟩)
  simp only [not_or, not_not] at c
  obtain ⟨hj, len, en, c⟩ := c
  obtain ⟨a, rfl⟩ : ∃ e, a = digestBytes e := ⟨_, (bytes_back len).symm⟩
  have d21 := seen_digest (gt := gt) (gp := gp) (x := .approval (a, gt (.hash (.key k.1 k.2))) u) (k := 21)
    (b := digestBytes a ++ digestBytes (gt (.hash (.key k.1 k.2))) ++ u) rfl trivial (by
    rw [List.length_append, List.length_append, length_digestBytes, length_digestBytes]; omega)
  rw [(val_keyName _ _).step, rt_note, rt_move, digest_back]
  simp only [Records.Typed.drive, if_neg hj]
  rw [rc_bind, rc_hash, PMF.pure_bind, rc_bind, Records.Typed.signOn, rc_bind, rc_hash, PMF.pure_bind, rc_use, PMF.bind_bind, fixed_map_sample]
  refine couple_sign hj _ (fun e => (digestBytes (gt (.hash (.approval (a, gt (.hash (.key k.1 k.2))) u)))).getD e.val 0)
    fun R => ⟨_, PMF.pure_bind _ _, .inr ⟨?_, ?_⟩⟩
  · simp only [Identity.sign, Drawn.oracles, (r.sk _ _).1, seen_keyName, d21]
    exact congrArg pure (sign_seen _ _ .approval _ _)
  · have := (m.noted (byte 21 :: (digestBytes a ++ keyName (seen κ gt gp) k.1 k.2 ++ u))
      ((seen κ gt gp).digest 21 (digestBytes a ++ keyName (seen κ gt gp) k.1 k.2 ++ u))).signed
      ((j, enc (.approval, gt (.hash (.approval (a, gt (.hash (.key k.1 k.2))) u)))) :: b.signed)
    exact { this with
      approved := fun j a c w h => (List.mem_cons.1 h).elim (fun e => by cases e; exact ⟨hj, en, .head _⟩)
        fun h => (m.approved j a c w h).imp_right (.imp_right (.tail _)) }
/-- The approval of a process changes on the three sides. -/
theorem Mirror.approve (m : Mirror H E Ends gt gp v zs x d s b) {n : ℕ} {lp sh tp} (h1 : x.procs[n]? = some lp) (h2 : d.shades[n]? = some sh)
    (h3 : s.procs[n]? = some tp) (a : Option Bytes) (a' : Option Digest) (ha : ∀ y ∈ a, ∃ e ∈ a', y = digestBytes e) {l l'}
    (hl : ∀ j r k u, (j, r, k, u) ∈ l' → j ∉ p.C ∧ Ends k.1 ∧ (j, digestBytes r, k, u) ∈ l) :
    Mirror H E Ends gt gp v zs { x with procs := x.procs.set n { lp with member := ({ lp.member.1 with approved := a }, lp.member.2) }, approved := l }
      { d with shades := d.shades.set n { sh with approved := a } } { s with procs := s.procs.set n { tp with approved := a' }, approved := l' } b :=
  have old {P : LProc p → Prop} (h : ∀ q ∈ x.procs, P q) (k : P lp → P { lp with member := ({ lp.member.1 with approved := a }, lp.member.2) }) :
      ∀ q ∈ x.procs.set n { lp with member := ({ lp.member.1 with approved := a }, lp.member.2) }, P q := fun y hy =>
    (List.mem_or_eq_of_mem_set hy).elim (h y) fun e => e ▸ k (h lp (List.mem_of_getElem? h1))
  { m with
    procs := by simpa using m.procs
    each := fun k y hy => by
      by_cases e : n = k
      · subst e
        obtain ⟨sh', e2, tp', e3, q, w⟩ := m.each n lp h1
        cases h2.symm.trans e2; cases h3.symm.trans e3
        cases hy.symm.trans (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1)
        refine ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h2).1, _, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h3).1, q,
          { w with base := { w.base with approved := ha }, phased := fun R => ?_, shaded := ⟨w.shaded.who, ⟨w.shaded.same.1, rfl, w.shaded.same.2.2⟩, w.shaded.phase⟩ }⟩
        have := w.phased R
        unfold Phased at this ⊢; dsimp only
        split <;> rename_i e <;> simp only [e] at this
        · exact this
        · obtain ⟨B, u, v⟩ := this; exact ⟨B, { u with }, v⟩
        · obtain ⟨B, h, u, v⟩ := this; exact ⟨B, h, { u with }, v⟩
        · obtain ⟨B, D, u, v⟩ := this
          exact ⟨B, D, { u with }, { v with place := v.place.imp id (.imp (fun ⟨r, V, q, v⟩ => ⟨r, V, { q with }, v⟩) id) }⟩
      · simp only [Option.mem_def, List.getElem?_set_ne e] at hy ⊢; exact m.each k y hy
    approved := hl
    signs := old m.signs id
    first := by
      obtain ⟨q, q1, q2, q3⟩ := m.first
      refine ⟨q, q1, fun e he => ?_, q3⟩
      have := q2 e he
      simp only [State.opened, List.flatMap_def] at this ⊢; rwa [set_map h1 (by rfl)]
    counts := fun e he => (m.counts e he).imp_right fun c b => (c b).mono (fun _ h => h) fun k y hy ne => by
      by_cases e : n = k
      · subst e; cases hy.symm.trans h1; exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1, ne⟩
      · exact ⟨y, by rwa [Option.mem_def, List.getElem?_set_ne e], ne⟩
    breaks := fun k t ht => by
      by_cases e : n = k
      · subst e; cases ht.symm.trans (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h3).1); exact m.breaks n tp h3
      · exact m.breaks k t (by rwa [Option.mem_def, List.getElem?_set_ne e] at ht)
    opened := fun u w => by rw [Drawn.opened, set_findSome h1 (by rfl)]; exact m.opened u w
    filed := ⟨m.filed.1, old m.filed.2 id⟩
    known := old m.known id }
theorem moves_approve (n ctx u) : MoveMirrors κ K H E Ends dec (.approve n ctx u : Move p) := moves_of fun gt gp v z x d s b G m _ tw _ _ => by
  simp only [answerB, Drawn.answer, rt_get, m.stored_eq]
  split <;> rename_i c
  · exact Coupled.pure (.inr ⟨rfl, m⟩)
  cases h1 : x.procs[n]? with
  | none =>
    rw [List.getElem?_eq_none (m.procs.1 ▸ List.getElem?_eq_none_iff.1 h1)]; exact Coupled.pure (.inr ⟨rfl, m⟩)
  | some lp =>
    obtain ⟨sh, h2, tp, h3, q, w⟩ := m.each n lp h1
    have sg := m.signs lp (List.mem_of_getElem? h1)
    obtain ⟨i, sl, c₀, job, mem, wal⟩ := lp
    obtain ⟨n', me, pt, sl', cm, nx, jb, tk, nm, hl, sn, bt, ph, ap, sd, st⟩ := sh
    obtain rfl : n' = n := q
    obtain rfl : jb = job := w.party.2
    obtain rfl : pt = i := w.shaded.who.2.2.1.trans w.party.1
    rw [h2]; dsimp only [Option.elim]
    cases jb with
    | keygen => exact Coupled.pure (.inr ⟨rfl, m⟩)
    | reshare => exact Coupled.pure (.inr ⟨rfl, m⟩)
    | sign name B w' =>
      dsimp only
      cases e : x.stored (·.sharing) pt name with
      | none => exact Coupled.pure (.inr ⟨rfl, m⟩)
      | some y =>
      obtain ⟨hi, -, -, en⟩ := stored_some e
      obtain ⟨held, tk', hn⟩ := w.task
      obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.1 hn.symm
      have ea : mem.task.sharing = some a := congrArg Task.sharing tk'
      obtain ⟨h₀, hh₀, e₀⟩ := sg a ea
      have same : y.1.held.sharing = a := (m.same_sharing tw (List.mem_of_getElem? hi) hh₀ (e₀ ▸ en)).trans e₀
      obtain ⟨k, -, ends, S⟩ := m.twin_of hh₀
      rw [Option.map_some, Option.isNone_some, if_neg Bool.false_ne_true]
      unfold setShade Member.approve
      dsimp only
      split <;> rename_i cl
      · have d20 := seen_digest (gt := gt) (gp := gp) (x := .message (formatted ctx u)) (k := 20) (b := formatted ctx u) rfl trivial (by
          simp only [formatted, List.length_cons, List.length_append]; omega)
        have tj : tp.duty.job = .sign (digestOf a.name) (w' - 1) B := by rw [w.base.task.2.2.1, tk']; rfl
        rw [rt_move]
        simp only [Records.Typed.drive, Records.Typed.Move.proc, Option.mem_def.1 h3, tj]
        rw [rc_map, rc_hash, PMF.pure_map, PMF.pure_bind, (val_dig _ _).step]
        refine Coupled.pure (.inr ⟨rfl, m.approve h1 h2 h3 (some ((seen κ gt gp).digest 20 (formatted ctx u))) (some _)
          (fun y hy => ⟨_, rfl, by cases hy; exact d20⟩) fun j a' e f h => ?_⟩)
        obtain ⟨k1, k2, -⟩ := w.base.key _ ea
        refine (List.mem_cons.1 h).elim (fun e => ?_) fun h => (m.approved j a' e f h).imp_right (.imp_right (.tail _))
        cases e
        rw [← k1, ← k2, ← w.base.name.2.2, w.party.1, same]
        exact ⟨w.party.1 ▸ w.base.me.2.1, by rw [← e₀, S.key.1]; exact ends, .head _⟩
      · have := m.approve h1 h2 h3 none tp.approved (by simp) m.approved
        rw [show s.procs.set n' { tp with approved := tp.approved } = s.procs by
          obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h3; exact List.set_getElem_self hn] at this
        exact Coupled.pure (.inr ⟨rfl, this⟩)
end Gyre.Party.Many
