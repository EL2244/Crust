import Gyre.Party.Bridge.Proof.Eval
import Gyre.Party.Proof.SeedTools
/-! # The moves hash, link, endorse and approve -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped ENNReal
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code)
variable {p : Setup} {κ : Fixed} {α β : Type} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {gt : (x : In p (prims κ)) → x.Out}
  {gp : Table} {z : Seeds p.N (prims κ)} {d : Desk p} {s : TState p κ} {b : TBook p κ} {x : Drawn.State p} {ids : Fin p.N → Seed}

/-- A move couples if its body does. -/
theorem moves_of {mv : Party.Move} (h : ∀ gt gp ids z x d s b, Rooted κ ids z → Mirror (p := p) κ H E Ends gt gp z x d s b →
    Coupled (fun l r => (r.1.1.2.twin ∨ r.1.2.forged) ∨ (l.1 = r.1.1.1 ∧ Mirror κ H E Ends gt gp z l.2 r.1.1.2 r.1.2 r.2)) 1 0
      (fixed (fun _ => ()) (Drawn.answer κ (glued κ wd gt gp) H E Ends wd ids mv x))
      (rt H E gt gp z (realSvc z) (answerB κ wd H E Ends z.public mv) d s b)) : MoveMirrors (p := p) κ H E Ends mv := by
  intro gt gp ids z x d s b r m
  rw [rightMove_eq, rt_answerM, Env.closed, Env.law_fixed, ← PMF.map_id (fixed _ _)]
  refine Coupled.map ((h gt gp ids z x _ s b r (m.marks [] id)).mono ?_ le_rfl le_rfl)
  rintro l r ((h | h) | h)
  · exact .inl (.inl (.inl (by simp [h])))
  · exact .inl (.inl (.inr h))
  · exact .inr ⟨h.1, h.2.marks _ fun e => by simp [e]⟩
theorem couple_eval {P V : Type} [Fintype P] [Fintype V] [Nonempty V] (i : P) {Rel : α → β → Prop} {f : (P → V) → α} {g : V → β}
    (h : ∀ R, Rel (f R) (g (R i))) : Coupled Rel 1 0 ((unif (P → V)).map f) ((unif V).map g) := fun F F' _ hF => by
  rw [one_mul, add_zero, mean_map, mean_map, ← Seeds.mean_unif_eval i fun a => F' (g a)]; exact mean_mono _ fun R _ => hF _ _ (h R)
/-- One signature: the coins at one digest on the left, a draw of the service on the right. -/
theorem couple_sign {j} (hj : j ∉ p.C) (m : Bytes) (i : Seed) {Rel : α → β → Prop} {f : (Seed → Seed32) → α} {k : _ → PMF β}
    (h : ∀ R, ∃ y, k (some (κ.sign (z.id j).2 m (List.ofFn (R i))), { b with signed := (j, m) :: b.signed }) = .pure y ∧ Rel (f R) y) :
    Coupled Rel 1 0 ((unif (Seed → Seed32)).map f) ((realSvc z (.sign j m) b).bind k) := fun F F' _ hF => by
  have e := congrArg (fun l => mean (PMF.bind l k) F') (real_sign (z := z) (b := b) hj m)
  rw [one_mul, add_zero]
  refine le_trans ?_ e.ge
  rw [mean_map, mean_bind, mean_map, ← Seeds.mean_unif_eval i fun a => mean (k _) F']
  exact mean_mono _ fun R _ => by obtain ⟨y, e, r⟩ := h R; rw [e, mean_pure]; exact hF _ _ r
theorem sign_seen (g : Table) (sk : Bytes) (u) (e : Digest) (r) :
    (Party.oracles κ g).sign sk (text (useText u)) (digestBytes e) r = κ.sign sk (enc (u, e)) r := if_pos (by cases u <;> simp [useText, text])
theorem fixed_map_sample {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (f : α → β) (l : PMF α) : fixed g (f <$> sample l : Prog Q R β) = l.map f := rfl
theorem party_some {i j} : Drawn.party p i = some j ↔ num j = i := by
  unfold Drawn.party num; split
  · simp only [Option.some.injEq, Fin.ext_iff]; omega
  · have := j.isLt; simp only [reduceCtorEq, false_iff]; omega
theorem honest_iff {i} : Honest p i ↔ ∃ j ∉ p.C, Drawn.party p i = some j := by
  simp only [party_some, num]; exact exists_congr fun _ => and_congr_right fun _ => eq_comm
theorem Mirror.noted (m : Mirror κ H E Ends gt gp z x d s b) (t y) : Mirror κ H E Ends gt gp z x (noted d t y) s b := by
  unfold Bridge.noted; split
  · exact m.marks _ fun e => by simp [e]
  · exact m
theorem Mirror.signed (m : Mirror κ H E Ends gt gp z x d s b) (l) : Mirror κ H E Ends gt gp z x d s { b with signed := l } :=
  { m with ground := fun h c hc => { m.ground h c hc with } }
theorem sk_eq (r : Rooted κ ids z) (j : Party p) (f) : (identity p κ ids (num j) f).sk = (z.id j).2 ∧ (identity p κ ids (num j) f).vk = (z.id j).1 := by
  simp only [identity, num, Nat.add_sub_cancel, Circuit.nth, j.isLt, dif_pos, r j, and_self]

theorem moves_hash (y) : MoveMirrors (p := p) κ H E Ends (.hash y) := moves_of fun gt gp ids z x d s b _ m => by
  show Coupled _ _ _ (.pure _) (rt H E gt gp z _ (hashB κ wd (y.1, y.2.1)) d s b)
  rw [val_hashB]
  refine Coupled.pure (.inr ⟨?_, m⟩)
  obtain ⟨l, u, hu⟩ := y
  have at' (g : Table) : g.at l u = g (l, ⟨u, hu⟩) := dif_pos hu
  have key (hl : l = .dealtKey ∨ l = .spareCoins) : glued κ wd gt gp (l, ⟨u, hu⟩) = gp (l, ⟨u, hu⟩) := by
    cases e : decode (p := p) κ wd (l, u) with
    | none => simp only [glued, e]
    | some y => simp only [glued, e]; rcases hl with rfl | rfl <;> cases y <;> rfl
  have ov (v : Seed) (k : Seed32) : Drawn.inset v k = fun i => if i.val < (List.ofFn k).length then (List.ofFn k).getD i.val 0 else v i := by
    funext i; simp only [Drawn.inset, List.length_ofFn]; split
    · rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_ofFn]
    · rfl
  dsimp only; rw [m.opened, at', at']
  cases l
  case dealtKey => simp only [Drawn.reply, key (.inl rfl)]; cases Drawn.opened x _ u; rfl; exact ov _ _
  case spareCoins => simp only [Drawn.reply, key (.inr rfl)]; cases Drawn.opened x _ u; rfl; exact ov _ _
  all_goals simp [Drawn.opened, Drawn.reply]

variable (ok : p.Ok) (sz : Sizes κ)
include ok sz in
theorem moves_link (i u) : MoveMirrors (p := p) κ H E Ends (.link i u) := moves_of fun gt gp ids z x d s b r m => by
  have hN : p.N < 256 := ok.1.trans_lt (by norm_num)
  simp only [answerB, Drawn.answer, rt_get]
  split <;> rename_i c
  swap
  · cases e : Drawn.party p i with
    | none => exact Coupled.pure (.inr ⟨rfl, m⟩)
    | some j =>
      dsimp only; rw [if_pos (by
        by_contra h; simp only [not_or, not_le] at h; exact c ⟨honest_iff.2 ⟨j, h.1, e⟩, m.linked.1 ▸ h.2.1, h.2.2⟩)]
      exact Coupled.pure (.inr ⟨rfl, m⟩)
  obtain ⟨j, hj, e⟩ := honest_iff.1 c.1
  obtain rfl := party_some.1 e
  have ek : (z.public j).2 = κ.kemKey (List.ofFn (x.vault.kem j)) := congrArg Prod.fst (m.seeds j).1
  have dg := seen_digest (gt := gt) (gp := gp) hN (x := .link u (κ.kemKey (List.ofFn (x.vault.kem j)))) (k := 3)
    (b := u ++ κ.kemKey (List.ofFn (x.vault.kem j))) rfl (sz.kem _).1 (by
    have := c.2.2; rw [List.length_append, (sz.kem _).1]; simp only [kemBytes]; omega)
  rw [e]; dsimp only
  rw [if_neg (by rw [m.linked.1]; exact not_or.2 ⟨hj, not_or.2 ⟨c.2.1, not_le.2 c.2.2⟩⟩), rt_note, rt_move]
  simp only [Gyre.Keyed.Typed.drive]
  rw [if_pos ⟨hj, fun h => c.2.1 ((m.linked.2 j).1 h)⟩, rc_map, Gyre.Keyed.Typed.signOn, rc_bind, rc_hash, PMF.pure_bind, rc_use,
    PMF.bind_map, fixed_map_sample, ek]
  refine couple_sign hj _ (fun k => (digestBytes (gt (.hash (.link u (κ.kemKey (List.ofFn (x.vault.kem j))))))).getD k.val 0)
    fun R => ⟨_, rfl, .inr ⟨?_, ?_⟩⟩
  · simp only [linkRecord, Identity.sign, Drawn.oracles, e, Option.elim, (sk_eq r j _).1]
    exact congrArg (fun y => pure (_ ++ y)) ((congrArg (fun y => (seen κ gt gp).sign _ _ y (List.ofFn (R fun k => y.getD k.val 0))) dg).trans (sign_seen _ _ .link _ _))
  · have := (m.noted (byte 3 :: (u ++ κ.kemKey (List.ofFn (x.vault.kem j)))) ((seen κ gt gp).digest 3 (u ++ κ.kemKey (List.ofFn (x.vault.kem j))))).signed
      ((j, enc (.link, gt (.hash (.link u (κ.kemKey (List.ofFn (x.vault.kem j))))))) :: b.signed)
    exact { this with linked := ⟨congrArg (num j :: ·) this.linked.1, fun k => by
      simp only [mem_insert, List.mem_cons, m.linked.2, num, Nat.add_right_cancel_iff, Fin.val_inj]⟩ }
theorem whole {u : Bytes} (h : u.length = 64) : digestBytes (digestOf u) = u :=
  List.ext_getElem (by simp [h]) fun i _ h' => (List.getElem_ofFn _).trans (List.getD_eq_getElem _ _ h')
include ok in
theorem moves_endorse (i name u) : MoveMirrors (p := p) κ H E Ends (.endorse i name u) := moves_of fun gt gp ids z x d s b r m => by
  have hN : p.N < 256 := ok.1.trans_lt (by norm_num)
  have fd : d.disk.find? (fun k => k.1 = i ∧ k.2.1 = name) = (x.disk.find? fun k => k.1 = i ∧ k.2.sharing.name = name).map
      fun k => (k.1, k.2.sharing.name, k.2.sharing.rho, k.2.sharing.t) := by rw [m.disk, List.find?_map]; rfl
  simp only [answerB, Drawn.answer, rt_get, fd, Drawn.State.stored]
  cases e : x.disk.find? fun k => k.1 = i ∧ k.2.sharing.name = name with
  | none => cases Drawn.party p i <;> dsimp only <;> split <;> exact Coupled.pure (.inr ⟨rfl, m⟩)
  | some k =>
    obtain ⟨k', hk', q1, q2, q3, q4, q5, -, -, -, c', hc', -⟩ := m.held k (List.mem_of_find?_eq_some e)
    have := List.find?_some e; simp only [decide_eq_true_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    have pj : Drawn.party p k.1 = some k'.party := party_some.2 q1
    simp only [Gyre.Keyed.Typed.State.stored', pj, Option.bind_some, Option.mem_def] at hk'
    rw [pj]; dsimp only [Option.map, Option.elim]
    split <;> rename_i c
    · exact Coupled.pure (.inr ⟨rfl, m⟩)
    have d4 := seen_digest (gt := gt) (gp := gp) hN (x := .key k'.rho k'.t) (k := 4)
      (b := List.ofFn k'.rho ++ pack (List.ofFn k'.t)) rfl trivial (by rw [List.length_append, pack_length, List.length_ofFn, List.length_ofFn]; norm_num [packedLen])
    have hx : x.record = some c' := hc'
    obtain ⟨nm, hnm⟩ : ∃ nm, nm = digestOf (c'.name (seen κ gt gp)) := ⟨_, rfl⟩
    have en : c'.name (seen κ gt gp) = digestBytes nm := hnm ▸ (whole List.length_ofFn).symm
    have d21 := seen_digest (gt := gt) (gp := gp) hN (x := .approval (nm, gt (.hash (.key k'.rho k'.t))) u) (k := 21)
      (b := digestBytes nm ++ digestBytes (gt (.hash (.key k'.rho k'.t))) ++ u) rfl trivial (by
      rw [List.length_append, List.length_append, length_digestBytes, length_digestBytes]; omega)
    obtain ⟨xl, xr, xp, xd, xa, xv⟩ := x
    obtain rfl : xr = some c' := hx
    rw [show d.record = some c' from m.record.1]
    dsimp only
    rw [(val_record _).step, (val_keyName _ _).step, rt_note, rt_move]
    simp only [Gyre.Keyed.Typed.drive, hk', Option.elim, Option.getD_some,
      show (s.record.map (·.name)).getD 0 = nm by rw [(m.typed c' rfl).1, hnm]; rfl]
    rw [rc_bind, rc_hash, PMF.pure_bind, rc_bind, Gyre.Keyed.Typed.signOn, rc_bind, rc_hash, PMF.pure_bind, rc_use, PMF.bind_bind, fixed_map_sample]
    refine couple_sign q2 _ (fun e => (digestBytes (gt (.hash (.approval (nm, gt (.hash (.key k'.rho k'.t))) u)))).getD e.val 0)
      fun R => ⟨_, PMF.pure_bind _ _, .inr ⟨?_, ?_⟩⟩
    · have e : (seen κ gt gp).digest 21 (c'.name (seen κ gt gp) ++ keyName (seen κ gt gp) k.2.sharing.rho k.2.sharing.t ++ u) =
          digestBytes (gt (.hash (.approval (nm, gt (.hash (.key k'.rho k'.t))) u))) := by rw [← q4, ← q5, keyName, d4, en, d21]
      simp only [Identity.sign, Drawn.oracles, ← q1, (sk_eq r _ _).1]
      exact congrArg pure ((congrArg (fun y => (seen κ gt gp).sign _ _ y (List.ofFn (R fun k => y.getD k.val 0))) e).trans (sign_seen _ _ .approval _ _))
    · have := (m.noted (byte 21 :: (c'.name (seen κ gt gp) ++ keyName (seen κ gt gp) k.2.sharing.rho k.2.sharing.t ++ u))
        ((seen κ gt gp).digest 21 (c'.name (seen κ gt gp) ++ keyName (seen κ gt gp) k.2.sharing.rho k.2.sharing.t ++ u))).signed
        ((k'.party, enc (.approval, gt (.hash (.approval (nm, gt (.hash (.key k'.rho k'.t))) u)))) :: b.signed)
      exact { this with
        approved := fun j a c h => (List.mem_cons.1 h).elim (fun e => by cases e; rw [q1, q4, q5]; exact .head _) fun h => .tail _ (m.approved j a c h) }
theorem set_map {f : α → β} {l : List α} {n : ℕ} {a a' : α} (h : l[n]? = some a) (e : f a' = f a) : (l.set n a').map f = l.map f := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.map_set, e, ← List.getElem_map f (h := by simpa), List.set_getElem_self]
theorem set_findSome {f : α → Option β} {l : List α} {n : ℕ} {a a' : α} (h : l[n]? = some a) (e : f a' = f a) :
    (l.set n a').findSome? f = l.findSome? f := by
  have k (l : List α) : l.findSome? f = (l.map f).findSome? id := by rw [List.findSome?_map]; rfl
  rw [k, k l, set_map h e]
/-- The approval of a process changes on the three sides. -/
theorem Mirror.approve (m : Mirror κ H E Ends gt gp z x d s b) {n : ℕ} {lp sh tp} (h1 : x.procs[n]? = some lp) (h2 : d.shades[n]? = some sh)
    (h3 : s.procs[n]? = some tp) (a : Option Bytes) (a' : Option Digest) (ha : ∀ y ∈ a, ∃ e ∈ a', y = digestBytes e) {l l'}
    (hl : ∀ j r u, (j, r, u) ∈ l' → (num j, r, u) ∈ l) :
    Mirror κ H E Ends gt gp z { x with procs := x.procs.set n { lp with member := { lp.member with approved := a } }, approved := l }
      { d with shades := d.shades.set n { sh with approved := a } } { s with procs := s.procs.set n { tp with approved := a' }, approved := l' } b :=
  { m with
    procs := by simpa using m.procs
    each := fun k c hc y hy => by
      by_cases e : n = k
      · subst e
        obtain ⟨sh', e2, tp', e3, q, w⟩ := m.each n c hc lp h1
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
          exact ⟨B, D, { u with }, { v with place := v.place.imp id fun ⟨r, V, q, v⟩ => ⟨r, V, { q with }, v⟩ }⟩
      · simp only [Option.mem_def, List.getElem?_set_ne e] at hy ⊢; exact m.each k c hc y hy
    approved := hl
    empty := fun e => by simp [m.empty e]
    first := by
      obtain ⟨q, q1, q2, q3⟩ := m.first
      refine ⟨q, q1, fun e he => ?_, q3⟩
      have := q2 e he
      simp only [Drawn.State.opens, List.flatMap_def] at this ⊢; rwa [set_map h1 (by rfl)]
    ground := fun e => m.ground fun e' => e (by simp [e'])
    opened := fun u v => by rw [Drawn.opened, set_findSome h1 (by rfl)]; exact m.opened u v
    signs := fun y hy => (List.mem_or_eq_of_mem_set hy).elim (m.signs y) fun e => by
      subst e; exact m.signs lp (List.mem_of_getElem? h1) }
include ok in
theorem moves_approve (n ctx u) : MoveMirrors (p := p) κ H E Ends (.approve n ctx u) := moves_of fun gt gp ids z x d s b r m => by
  have hN : p.N < 256 := ok.1.trans_lt (by norm_num)
  simp only [answerB, Drawn.answer, rt_get]
  split <;> rename_i c
  · exact Coupled.pure (.inr ⟨rfl, m⟩)
  cases h1 : x.procs[n]? with
  | none =>
    rw [List.getElem?_eq_none (m.procs.2.1 ▸ List.getElem?_eq_none_iff.1 h1)]; exact Coupled.pure (.inr ⟨rfl, m⟩)
  | some lp =>
    obtain ⟨c₀, hc⟩ := Option.ne_none_iff_exists'.1 fun e => by simp [m.empty e] at h1
    obtain ⟨sh, h2, tp, h3, q, w⟩ := m.each n c₀ hc lp h1
    have sg := m.signs lp (List.mem_of_getElem? h1)
    obtain ⟨i, job, mem, wal⟩ := lp
    obtain ⟨n', me, pt, jb, tk, nm, hl, sn, bt, ph, ap, sd, st⟩ := sh
    obtain rfl : n' = n := q
    obtain rfl : jb = job := w.job.1
    rw [h2]; dsimp only
    cases jb with
    | keygen => exact Coupled.pure (.inr ⟨rfl, m⟩)
    | sign name B v =>
      obtain ⟨k, hk, ek⟩ := sg name B v rfl
      have fd : (d.disk.find? fun k => k.1 = me ∧ k.2.1 = name).isNone = false := by
        obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hk
        rw [m.disk, List.find?_map, show me = i from w.party.1]; simp only [Option.isNone_map]; exact (congrArg Option.isNone hy :)
      dsimp only at hk ⊢; rw [Option.mem_def.1 hk, fd, if_neg Bool.false_ne_true, Option.elim]
      unfold setShade Member.approve
      split <;> rename_i cl
      · have d20 := seen_digest (gt := gt) (gp := gp) hN (x := .message (formatted ctx u)) (k := 20) (b := formatted ctx u) rfl trivial (by
          simp only [formatted, List.length_cons, List.length_append]; omega)
        have tj : ∃ a b e, tp.job = .sign a b e := by
          obtain ⟨held, e, -⟩ := w.task
          rw [w.job.2.2]; unfold typedJob; rw [ek, e]; exact ⟨_, _, _, rfl⟩
        obtain ⟨a1, a2, a3, tj⟩ := tj
        rw [rt_move]
        simp only [Gyre.Keyed.Typed.drive, Gyre.Keyed.Typed.Move.proc, Option.mem_def.1 h3]
        split <;> rename_i tj'
        swap; · cases tj.symm.trans tj'
        rw [rc_map, rc_hash, PMF.pure_map, PMF.pure_bind, (val_dig _ _).step]
        refine Coupled.pure (.inr ⟨rfl, m.approve h1 h2 h3 (some ((seen κ gt gp).digest 20 (formatted ctx u))) (some _)
          (fun y hy => ⟨_, rfl, by cases hy; exact d20⟩) fun j a e h => ?_⟩)
        obtain ⟨k1, k2, -⟩ := w.base.key.2 _ ek
        exact (List.mem_cons.1 h).elim (fun e => by cases e; rw [w.party.2.2.1, w.party.2.1, ← k1, ← k2]; exact .head _) fun h => .tail _ (m.approved j a e h)
      · have := m.approve h1 h2 h3 none tp.approved (by simp) m.approved
        rw [show s.procs.set n' { tp with approved := tp.approved } = s.procs by
          obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h3; exact List.set_getElem_self hn] at this
        exact Coupled.pure (.inr ⟨rfl, this⟩)
end Gyre.Party.Bridge
