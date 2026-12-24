import Gyre.Party.Bridge.Proof.OuterJoinTools
import Gyre.Party.Bridge.Proof.Outer
/-! # The move join -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped ENNReal
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Calm)
variable {p : Setup} {κ : Fixed} {α β : Type} {H : Bytes → Out} {E : Rho → Mat} {gt : (x : In p (prims κ)) → x.Out} {gp : Table}
  {z : Seeds p.N (prims κ)} {h : (x : Service p.N (prims κ)) → TBook p κ → PMF (x.Reply × TBook p κ)} {d : Desk p} {s : TState p κ}
  {b : TBook p κ}
variable {x : Drawn.State p} {c : Committee} {Ends : Rho → Prop}

/-- A valid record with true link keys gives the ground of all later moves. -/
theorem ground_of (m : Mirror κ H E Ends gt gp z x d s b) (hc : x.record = some c) (V : c.Valid (seen κ gt gp))
    (true : ∀ l ∉ p.C, c.linkKey (num l) = (z.kem l).1)
    (apart : ∀ a ∈ c.all, ∀ a' ∈ c.all, (seen κ gt gp).digest 9 (c.linkKey a) = (seen κ gt gp).digest 9 (c.linkKey a') →
      c.linkKey a = c.linkKey a') (u) : Ground gt gp z x.vault c (recOf κ (seen κ gt gp) c) { b with signed := u } := by
  obtain ⟨-, len, hT, hf, ids⟩ := m.typed c hc
  obtain ⟨v₁, -, -, -, -, v₂, v₃, v₄⟩ := V
  have mem (j : Party p) : num j ∈ c.all := mem_all.2 ⟨Nat.le_add_left _ _, len ▸ j.isLt⟩
  have inj {l l' : Party p} (e : c.linkKey (num l) = c.linkKey (num l')) : l = l' :=
    num_inj.1 (List.inj_on_of_nodup_map v₃ (mem l) (mem l') e)
  have book (l) (hl : l ∈ p.C) := m.book.2 c hc l hl fun j hj e => hj (inj ((true j hj).trans e) ▸ hl)
  refine ⟨⟨len, hT, hf, hf ▸ v₁⟩, fun j => ⟨rfl, rfl, (v₄ _ (mem j)).1, ?_, (v₄ _ (mem j)).2.2.1⟩, fun j u σ => ?_, fun i hi l => ?_,
    fun l l' e => inj (apart _ (mem l) _ (mem l') e), fun i _ => congrArg Prod.snd (m.seeds i).1, v₂,
    (bytes_back List.length_ofFn).symm⟩
  · rw [Committee.linkKey, List.length_take, (v₄ _ (mem j)).2.1]; rfl
  · simp only [look]; split_ifs with hj
    · rw [(book j hj).1]; exact ⟨fun ⟨_, e, k⟩ => by cases e; exact k, fun k => ⟨_, rfl, k⟩⟩
    · rw [ids j hj]
  · simp only [look, hi, if_false]; split_ifs with hl
    · rw [(book l hl).2]; rfl
    · rw [(m.seeds i).2 l hl, true l hl]
/-- The link keys of a valid record pass for each party whose identity key the service holds. -/
theorem links_pass (hN : p.N < 256) (V : c.Valid (seen κ gt gp)) (len : c.keys.length = p.N) {l : Party p}
    (hl : ∀ u σ, κ.verify (c.keys.getD l.val []) u σ → look z b (.verify l u σ)) :
    evC gt z b (Gyre.Keyed.Typed.linksSigned enc (recOf κ (seen κ gt gp) c)) l := by
  obtain ⟨-, v, -, -, e⟩ := V.2.2.2.2.2.2.2 (num l) (mem_all.2 ⟨Nat.le_add_left _ _, len ▸ l.isLt⟩)
  rw [seen_link hN (u := c.purpose (seen κ gt gp)) (length_digest _ _) (by rw [Committee.linkKey, List.length_take, v]; rfl)] at e
  rw [Gyre.Keyed.Typed.linksSigned, evC_each]
  exact hl _ _ e
theorem calm_links {o} (r : Gyre.Keyed.Typed.Record p (prims κ)) : Calm o (Gyre.Keyed.Typed.linksSigned enc r) :=
  .each fun _ => Gyre.Keyed.Typed.calm_signedBy ..
theorem calm_naming' {o} (r : Gyre.Keyed.Typed.Record p (prims κ)) (job k) : Calm o (Gyre.Keyed.Typed.naming r job k) := by
  cases job
  exacts [.map _ (Gyre.Keyed.Typed.calm_hash _), (Gyre.Keyed.Typed.calm_hash _).bind fun _ => .map _ (Gyre.Keyed.Typed.calm_hash _)]
/-- A false link key of an honest party in a valid record sets the mark of a forgery. -/
theorem start_forged (hN : p.N < 256) (m : Mirror κ H E Ends gt gp z x d s b) (hc : x.record = some c) (V : c.Valid (seen κ gt gp))
    (false : ¬ ∀ l ∉ p.C, c.linkKey (num l) = (z.kem l).1) (j job) :
    ∀ r ∈ (rc gt (realSvc z) (Gyre.Keyed.Typed.drive enc (mat E) su H E z.public (.start j job) s) b).support, r.1.2.forged = true := by
  obtain ⟨hs, len, -, -, ids⟩ := m.typed c hc
  simp only [Gyre.Keyed.Typed.drive, hs]
  rw [rc_step (calm_links (o := Bool.false) _), decide_eq_true (by
    obtain ⟨l, hl⟩ := not_forall.1 false
    obtain ⟨hl, ne⟩ := Classical.not_imp.1 hl
    exact .inr ⟨l, hl, links_pass hN V len fun u σ e => by simpa only [look, hl, if_false, ← ids l hl] using e, ne⟩)]
  intro r hr
  split at hr
  · split at hr
    · cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
    · simp only [rc_bind, rc_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hr; rfl
  · cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
/-- On good ground the typed process starts: it draws a spare key and a nonce, and signs its hello. -/
theorem start_law (hN : p.N < 256) (m : Mirror κ H E Ends gt gp z x d s b) (hc : x.record = some c) (V : c.Valid (seen κ gt gp))
    (true : ∀ l ∉ p.C, c.linkKey (num l) = (z.kem l).1) (G : Ground gt gp z x.vault c (recOf κ (seen κ gt gp) c) b) {j} (hj : j ∉ p.C)
    (hn : x.procs.length < p.procs) {job k T e}
    (hk : (match job with | .keygen => some ⟨j, 0, 0, 0, 0⟩ | .sign name .. => s.stored j name : Option (Gyre.Keyed.Typed.Share p)) = some k)
    (hT : evC gt z b (Gyre.Keyed.Typed.naming (recOf κ (seen κ gt gp) c) job (k.rho, k.t)) = (T, e)) :
    rc gt (realSvc z) (Gyre.Keyed.Typed.drive enc (mat E) su H E z.public (.start j job) s) b =
      (unif Seed).bind fun u => (unif Digest).bind fun v => (unif Seed32).map fun r =>
        let ek := κ.kemKey (List.ofFn u); let y := enc (.hello, gt (.hash (.hello T j v ek)))
        (({ hello := some (v, ek), sigs := fun _ => some (κ.sign (z.id j).2 y (List.ofFn r)) }, { s with procs := s.procs ++
          [⟨j, job, T, (k.rho, k.t, e), k.s1, v, (ek, List.ofFn u), none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, [], none⟩] }),
          { b with signed := (j, y) :: b.signed }) := by
  obtain ⟨hs, len, -, -, -⟩ := m.typed c hc
  have lt (l : Party p) : l.val < c.keys.length := by rw [len]; exact l.isLt
  simp only [Gyre.Keyed.Typed.drive, hs]
  rw [rc_step (calm_links (o := false) _), (decide_eq_false (not_or.2 ⟨by simp [m.forged], fun ⟨l, hl, _, ne⟩ => ne (true l hl)⟩)).trans
    m.forged.symm, ← hs]
  rcases job with _ | ⟨name, w, B⟩ <;> [cases hk; (dsimp only; rw [show Gyre.Keyed.Typed.State.stored _ j name = some k from hk])]
  all_goals
    dsimp only
    rw [if_neg (not_not.2 ⟨hj, m.procs.2.2 ▸ hn, fun l => links_pass hN V len fun u σ => (G.verify l u σ).2, fun l l' q => Fin.ext
      ((List.Nodup.getElem_inj_iff G.distinct (hi := lt l) (hj := lt l')).1 
        ((List.getD_eq_getElem _ _ (lt l)).symm.trans (Eq.trans q (List.getD_eq_getElem _ _ (lt l')))))⟩),
      rc_step (o := false) (calm_naming' ..), hT]
    refine congrArg (unif Seed).bind (funext fun u => ?_)
    show rc gt _ (Gyre.Keyed.Typed.ask _ >>= _) b = _
    rw [rc_bind, rc_nonce, PMF.bind_map]
    refine congrArg (unif Digest).bind (funext fun v => ?_)
    show rc gt _ (Gyre.Keyed.Typed.signOn _ _ _ _ >>= _) b = _
    rw [Gyre.Keyed.Typed.signOn, LawfulMonad.bind_assoc, rc_bind, rc_hash, PMF.pure_bind, rc_bind, rc_use, real_sign hj]
    exact PMF.bind_map _ _ _
/-- A new process on the three sides. -/
theorem Mirror.born (m : Mirror κ H E Ends gt gp z x d s b) (hc : x.record = some c) {lp sh tp} (G : Ground gt gp z x.vault c (recOf κ (seen κ gt gp) c) b)
    (n : sh.n = x.procs.length) (P : ProcMirror κ H E gt gp c x.vault lp sh tp) (log : lp.member.log = []) {u} (ph : lp.member.phase = .hello u)
    (sg : ∀ name B w, lp.job = .sign name B w → ∃ h ∈ x.stored lp.party name, lp.member.task.sharing = some h.sharing) :
    Mirror κ H E Ends gt gp z { x with procs := x.procs ++ [lp] } { d with procs := d.procs + 1, shades := d.shades ++ [sh] }
      { s with procs := s.procs ++ [tp] } b :=
  { m with
    procs := by simpa using m.procs
    each := fun k c' hc' y hy => by
      cases hc.symm.trans hc'
      rcases lt_or_ge k x.procs.length with e | e
      · simp only [Option.mem_def, List.getElem?_append_left e, List.getElem?_append_left (m.procs.2.1 ▸ e),
          List.getElem?_append_left (m.procs.2.2 ▸ e)] at hy ⊢
        exact m.each k c hc y hy
      · rw [Option.mem_def, List.getElem?_append_right e, List.getElem?_singleton] at hy
        split_ifs at hy with e'
        cases hy
        obtain rfl : k = x.procs.length := by omega
        exact ⟨sh, by rw [← m.procs.2.1]; exact List.getElem?_concat_length, tp, by rw [← m.procs.2.2]; exact List.getElem?_concat_length, n, P⟩
    empty := fun e => by rw [hc] at e; cases e
    first := by
      obtain ⟨q, q1, q2, q3⟩ := m.first
      refine ⟨q, q1, fun e he => ?_, q3⟩
      have := q2 e he
      simp only [Drawn.State.opens, List.mem_dedup, List.flatMap_append, List.mem_append] at this ⊢
      exact .inl this
    ground := fun _ c' hc' => by cases hc.symm.trans hc'; exact G
    opened := fun l v => by
      rw [Drawn.opened, List.findSome?_append, List.findSome?_singleton, ph, Option.or_none]; exact m.opened l v
    signs := fun y hy => (List.mem_append.1 hy).elim (m.signs y) fun e => by cases List.mem_singleton.1 e; exact sg }
theorem couple_at (i : Seed) {Rel : α → β → Prop} {f : (Seed → Seed32) → α} {k : Seed32 → PMF β}
    (h : ∀ R, ∃ y, k (R i) = .pure y ∧ Rel (f R) y) : Coupled Rel 1 0 ((unif (Seed → Seed32)).map f) ((unif Seed32).bind k) := fun F F' _ hF => by
  rw [one_mul, add_zero]
  refine (mean_map _ _ _).trans_le (le_trans (mean_mono _ fun R _ => ?_) ((Seeds.mean_unif_eval i fun a => mean (k a) F').trans
    (mean_bind _ _ _).symm).le)
  obtain ⟨y, e, r⟩ := h R
  rw [e, mean_pure]; exact hF _ _ r
variable {ids : Fin p.N → Seed}
theorem record_congr {O O' : Oracles} (h : O.digest = O'.digest) (c : Committee) : c.name O = c.name O' := by
  simp only [Committee.name, Committee.purpose, h]
theorem task_congr {O O' : Oracles} (h : O.digest = O'.digest) (t : Task) : t.name O = t.name O' := by
  simp only [Task.name, record_congr h, keyName, h]
/-- A join that both sides accept. -/
theorem join_goes (ok : p.Ok) (sz : Sizes κ) (r : Rooted κ ids z) (m : Mirror κ H E Ends gt gp z x d s b) (hc : x.record = some c)
    (V : c.Valid (seen κ gt gp)) {j} (hj : j ∉ p.C) (hn : x.procs.length < p.procs) {job held k T e} {s1 : Vec 5 Fq}
    (hk : (match typedJob (job.task c wd held) with | .keygen => some ⟨j, 0, 0, 0, 0⟩ | .sign name .. => s.stored j name :
      Option (Gyre.Keyed.Typed.Share p)) = some k)
    (hT : evC gt z b (Gyre.Keyed.Typed.naming (recOf κ (seen κ gt gp) c) (typedJob (job.task c wd held)) (k.rho, k.t)) = (T, e))
    (name : (job.task c wd held).name (seen κ gt gp) = digestBytes T) (share : s1 = k.s1)
    (means : (job.task c wd held).Means ((typedJob (job.task c wd held)).task (p := p) k.rho k.t))
    (sign : (job.task c wd held).kind = .sign → 1 ≤ (job.task c wd held).attempts ∧ (job.task c wd held).attempts ≤ 64 ∧
      1 ≤ (job.task c wd held).atOnce ∧ (job.task c wd held).atOnce ≤ 8)
    (key : ((job.task c wd held).sharing.isSome ↔ (job.task c wd held).kind = .sign) ∧ ∀ a ∈ (job.task c wd held).sharing,
      a.rho = k.rho ∧ a.t = k.t ∧ keyName (seen κ gt gp) a.rho a.t = digestBytes e ∧ a.name.length = 64)
    (named : ∀ name B w, job = .sign name B w → (∃ a ∈ held, a.name = name) ∧
      ∃ h ∈ x.stored (num j) name, (job.task c wd held).sharing = some h.sharing) :
    let task := job.task c wd held
    Coupled (fun l r => (r.1.1.2.twin ∨ r.1.2.forged) ∨ (l.1 = r.1.1.1 ∧ Mirror κ H E Ends gt gp z l.2 r.1.1.2 r.1.2 r.2)) 1 0
      ((unif Seed).bind fun spare => (unif Seed).bind fun nonce => (unif (Seed → Seed32)).map fun R =>
        let O := Drawn.oracles κ (glued κ wd gt gp) c x.vault (num j) ⟨spare, nonce, 0, 0, 0⟩ R
        let head := List.ofFn nonce ++ κ.kemKey (List.ofFn spare)
        let hello := head ++ ({ identity p κ ids (num j) [] with coins := [], fresh := [] } : Identity).sign O "gyre/hello"
          (helloText O (task.name O) (num j) head)
        ((pure hello : Except Abort Bytes), { x with procs := x.procs ++ [⟨num j, job, ⟨task, num j, [], List.ofFn spare, [], hello, s1, 0, 0,
          zeros 32, ⟨zeros 64, [], [], [], task.who.f, 0⟩, .hello [], none, none, none, none, true, []⟩, ⟨spare, nonce, 0, 0, 0⟩⟩] }))
      (rt H E gt gp z (realSvc z) (do
        let _ ← c.all.mapM fun l => noteSig κ wd 9 (c.linkKey l)
        let name ← taskNameT κ wd task
        let o ← moveT κ (.start j (typedJob task))
        let some (v, e) := o.hello | pure (throw .outOfTurn)
        let hello := digestBytes v ++ (show Bytes from e)
        let _ ← noteSig κ wd 12 (name ++ byte (num j) :: hello)
        let sg := sigBytes' κ (o.sigs j)
        modify fun s => { s with procs := s.procs + 1, shades := s.shades ++ [⟨s.procs, num j, j, job, task, name, hello, 0,
          ⟨zeros 64, [], [], [], c.f, 0⟩, .hello, none, zeros 32, none⟩] }
        pure (pure (hello ++ sg))) d s b) := by
  intro task
  have hN : p.N < 256 := ok.1.trans_lt (by norm_num)
  have who : task.who = c ∧ task.kind ≠ .reshare ∧ task.target = none ∧ task.wide = wd := by cases job <;> exact ⟨rfl, nofun, rfl, rfl⟩
  rw [rt_notes, (val_taskName who.2.2.1).step, rt_move]
  obtain ⟨u₁, w₁, e₁, k₁⟩ := notes_shape (gt := gt) (gp := gp) (d := d) 9 c.linkKey c.all
  by_cases true : ∀ l ∉ p.C, c.linkKey (num l) = (z.kem l).1
  swap
  · refine Coupled.of_forall _ fun y hy _ => .inl (.inr ?_)
    obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    have := start_forged hN m hc V true _ _ a ha
    split at hy
    · rw [rt_note] at hy; cases (PMF.mem_support_pure_iff _ _).1 hy; exact this
    · cases (PMF.mem_support_pure_iff _ _).1 hy; exact this
  by_cases tw : w₁ = Bool.true
  · refine Coupled.of_forall _ fun y hy _ => .inl (.inl ?_)
    obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    rw [e₁] at hy
    split at hy
    · rw [rt_note] at hy
      obtain ⟨_, _, e₂, k₂⟩ := noted_shape (d := { d with signed := u₁, twin := w₁ }) _ _
      rw [e₂] at hy
      cases (PMF.mem_support_pure_iff _ _).1 hy; exact k₂ tw
    · cases (PMF.mem_support_pure_iff _ _).1 hy; exact tw
  have G := ground_of m hc V true (notes_apart (d := d) 9 c.linkKey c.all (fun a _ => by
    rw [Committee.linkKey, List.length_take]; simp only [kemBytes]; omega) (by rw [e₁]; exact Bool.eq_false_iff.2 tw)).2
  rw [start_law hN m hc V true (G b.signed) hj hn hk hT, PMF.bind_bind, e₁]
  refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ q => q) (by simp) (by simp)
  rintro spare _ rfl
  rw [PMF.bind_bind]
  refine ((Coupled.of_eq (p := unif Seed) (p' := unif Digest) (by congr)).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ q => q) (by simp) (by simp)
  rintro nonce _ rfl
  have ek := (sz.kem spare).1
  have dg := seen_hello (gt := gt) (gp := gp) hN T nonce j ek
  rw [PMF.bind_map]
  refine couple_at (k := _ ∘ _) (fun i => (digestBytes (gt (.hash (.hello T j nonce (κ.kemKey (List.ofFn spare)))))).getD i.val 0) fun R => ?_
  dsimp only [Function.comp_apply]
  rw [rt_note]
  refine ⟨_, rfl, .inr ⟨?_, ?_⟩⟩
  · have e₁ : helloText (Drawn.oracles κ (glued κ wd gt gp) c x.vault (num j) ⟨spare, nonce, 0, 0, 0⟩ R)
        (task.name (Drawn.oracles κ (glued κ wd gt gp) c x.vault (num j) ⟨spare, nonce, 0, 0, 0⟩ R)) (num j)
        (List.ofFn nonce ++ κ.kemKey (List.ofFn spare)) = digestBytes (gt (.hash (.hello T j nonce (κ.kemKey (List.ofFn spare))))) := by
      rw [helloText, task_congr (O := Drawn.oracles κ (glued κ wd gt gp) c x.vault (num j) ⟨spare, nonce, 0, 0, 0⟩ R) (O' := seen κ gt gp) rfl,
        name]
      exact dg
    simp only [Identity.sign, (sk_eq r j _).1, e₁]
    exact congrArg (fun y => pure (_ ++ y)) (sign_seen (glued κ wd gt gp) _ .hello _ _)
  · have take (σ : Bytes) : (List.ofFn nonce ++ κ.kemKey (List.ofFn spare) ++ σ).take helloHead = digestBytes nonce ++ κ.kemKey (List.ofFn spare) :=
      List.take_left' (by rw [List.length_append, List.length_ofFn, ek]; rfl)
    have m' (t y l) := (((m.marks u₁ k₁).noted t y).signed l)
    refine (m' _ _ _).born hc (G _) (m' _ _ []).procs.1 ⟨⟨⟨rfl, hj⟩, ⟨who.1, who.2.1, who.2.2.1, who.2.2.2, rfl, means⟩,
      sign, name, key, share, ⟨take _, rfl, ek, List.length_ofFn⟩, nofun⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
      ⟨⟨rfl, rfl, rfl, rfl, name, (take _).symm⟩, ⟨rfl, rfl, rfl, nofun⟩, rfl⟩, ⟨held, rfl, fun a B w q => (named a B w q).1⟩, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩, ⟨rfl, by rw [name, digest_back]⟩, fun q => absurd rfl (q []), rfl, fun _ _ => rfl⟩ rfl rfl fun a B w q => (named a B w q).2
theorem moves_join (ok : p.Ok) (sz : Sizes κ) (i job) : MoveMirrors (p := p) κ H E Ends (.join i job) := moves_of fun gt gp ids z x d s b r m => by
  have hN : p.N < 256 := ok.1.trans_lt (by norm_num)
  have stay : Coupled (fun (l : Except Abort Bytes × Drawn.State p) (r : ((Except Abort Bytes × Desk p) × TState p κ) × TBook p κ) =>
      (r.1.1.2.twin ∨ r.1.2.forged) ∨ (l.1 = r.1.1.1 ∧ Mirror κ H E Ends gt gp z l.2 r.1.1.2 r.1.2 r.2)) 1 0 (.pure (throw .outOfTurn, x))
      (.pure (((throw .outOfTurn, d), s), b)) := Coupled.pure (.inr ⟨rfl, m⟩)
  simp only [answerB, Drawn.answer, rt_get, m.record.1]
  rcases hc : x.record with _ | c
  · exact stay
  dsimp only
  split <;> rename_i q
  swap
  · cases e : Drawn.party p i with
    | none => exact stay
    | some j =>
      dsimp only; rw [if_pos (by by_contra h; simp only [not_or, not_le] at h; exact q ⟨honest_iff.2 ⟨j, h.1, e⟩, m.procs.1 ▸ h.2⟩)]
      exact stay
  obtain ⟨j, hj, e⟩ := honest_iff.1 q.1
  obtain rfl := party_some.1 e
  rw [e]; dsimp only
  rw [if_neg (by rw [m.procs.1]; exact not_or.2 ⟨hj, not_le.2 q.2⟩), (val_valid c).step]
  have own (w R) : (Drawn.oracles κ (glued κ wd gt gp) c x.vault (num j) w R).kemKey
      ((Drawn.oracles κ (glued κ wd gt gp) c x.vault (num j) w R).linkKemSeed []) = (z.public j).2 := by
    simp only [Drawn.oracles, e, Option.elim_some]; exact (congrArg Prod.fst (m.seeds j).1).symm
  have none' {F : Seed → Seed → (Seed → Seed32) → Except Abort Bytes × Drawn.State p} (h : ∀ a u R, F a u R = (throw .outOfTurn, x)) :
      ((unif Seed).bind fun a => (unif Seed).bind fun u => (unif (Seed → Seed32)).map (F a u)) = .pure (throw .outOfTurn, x) := by
    rw [show F = fun _ _ _ => (throw .outOfTurn, x) from funext fun a => funext fun u => funext (h a u)]
    simp only [PMF.map, Function.comp_def, PMF.bind_const]
  show Coupled _ _ _ ((unif Seed).bind fun spare => (unif Seed).bind fun nonce => (unif (Seed → Seed32)).map fun R => _) _
  rw [← hc]
  cases job with
  | keygen =>
    have fd : (d.disk.find? (·.1 = num j)).map (fun k => (⟨k.2.2.1, k.2.2.2, k.2.1⟩ : Sharing)) =
        ((x.disk.find? (·.1 = num j)).map (·.2)).map (·.sharing) := by rw [m.disk, List.find?_map, Option.map_map, Option.map_map]; rfl
    dsimp only
    rw [fd]
    generalize (x.disk.find? (·.1 = num j)).map (·.2) = held
    split_ifs with q'
    · obtain ⟨V, ⟨-, org, -⟩, mem, ⟨k₁, k₂⟩, fit⟩ := q'
      obtain rfl := Option.map_eq_none_iff.1 fit
      refine Eq.mp (congrArg (Coupled _ 1 0 · _) (congrArg _ (funext fun a => congrArg _ (funext fun u => congrArg (PMF.map · _)
        (funext fun R => ?_))))) (join_goes ok sz r m hc V hj q.2 (job := .keygen) (held := none) (s1 := 0) rfl rfl (seen_keygen hN c none) rfl rfl
          nofun ⟨by simp [Job.task], nofun⟩ nofun)
      unfold Party.join
      rw [if_pos ⟨⟨V, by simp [Job.task], nofun, by simp [Job.task], nofun, org, nofun⟩, mem, k₁.trans (sk_eq r j []).2.symm,
        (own _ R).trans k₂.symm, rfl⟩]
      rfl
    · refine Eq.mp (congrArg (Coupled _ 1 0 · _) (none' fun a u R => ?_).symm) stay
      unfold Party.join
      rw [if_neg fun ⟨⟨V, _, _, sh, _, org, sg⟩, mem, k₁, k₂, fit⟩ =>
        q' ⟨V, ⟨sh, org, sg⟩, mem, ⟨k₁.trans (sk_eq r j []).2, k₂.symm.trans (own _ R)⟩, by rw [show held = none from fit]; rfl⟩]
      rfl
  | sign name B w =>
    have fd : (d.disk.find? fun k => k.1 = num j ∧ k.2.1 = name).map (fun k => (⟨k.2.2.1, k.2.2.2, k.2.1⟩ : Sharing)) =
        (x.stored (num j) name).map (·.sharing) := by
      rw [m.disk, List.find?_map, Drawn.State.stored, Option.map_map, Option.map_map]; rfl
    simp only [fd]
    split_ifs with q'
    · obtain ⟨V, ⟨sh, -, sg⟩, mem, ⟨k₁, k₂⟩, fit⟩ := q'
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ fit)
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨k, hk, q₁, -, q₃, q₄, q₅, q₆, q₇, q₈, c', hc', q₉⟩ := m.held y (List.mem_of_find?_eq_some hy)
      have hy' := List.find?_some hy
      obtain ⟨y₁, y₂⟩ := of_decide_eq_true hy'
      cases hc.symm.trans hc'
      rw [Gyre.Keyed.Typed.State.stored', y₁, e] at hk
      have len : y.2.sharing.name.length = 64 := q₃ ▸ length_digestBytes _
      rw [ha] at sh sg ⊢
      refine Eq.mp (congrArg (Coupled _ 1 0 · _) (congrArg _ (funext fun a => congrArg _ (funext fun u => congrArg (PMF.map · _)
        (funext fun R => ?_))))) (join_goes ok sz r m hc V hj q.2 (job := .sign name B w) (held := some y.2.sharing) (s1 := y.2.s1) hk rfl
          (by rw [q₄, q₅]; exact seen_sign hN c name B w len (sg rfl).2.1 (sg rfl).2.2) q₆.symm ⟨rfl, ⟨_, rfl, q₄.symm, q₅.symm⟩, rfl, rfl⟩ sg
          ⟨by simp [Job.task], fun a e => by cases e; exact ⟨q₄.symm, q₅.symm, by rw [q₄, q₅]; exact seen_key hN _ _, len⟩⟩
          fun _ _ _ e => by cases e; exact ⟨⟨_, rfl, y₂⟩, _, ha, rfl⟩)
      unfold Party.join
      rw [if_pos ⟨⟨V, by simp [Job.task], nofun, sh, nofun, nofun, sg⟩, mem, k₁.trans (sk_eq r j []).2.symm, (own _ R).trans k₂.symm,
        y.2, rfl, rfl, q₉.trans (record_congr rfl c), q₇.trans y₁, q₈⟩]
      rfl
    · refine Eq.mp (congrArg (Coupled _ 1 0 · _) (none' fun a u R => ?_).symm) stay
      unfold Party.join
      rw [if_neg fun ⟨⟨V, _, _, sh, _, org, sg⟩, mem, k₁, k₂, _⟩ =>
        q' ⟨V, ⟨sh, org, sg⟩, mem, ⟨k₁.trans (sk_eq r j []).2, k₂.symm.trans (own _ R)⟩, sh.2 nofun⟩]
      rfl
end Gyre.Party.Bridge
