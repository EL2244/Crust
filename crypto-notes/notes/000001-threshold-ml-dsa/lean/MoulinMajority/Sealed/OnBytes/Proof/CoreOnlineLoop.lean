import MoulinMajority.Sealed.OnBytes.Proof.CoreGame
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {g : Fix G} {K : Keys G} {recs : Shares G} {t : Task G} {z z' : GameState G} {u : Shelf G} {root : Root G} {rid v : Dig}
  {r : Broadcast G} {ts : List ℕ} {msg : Bytes}

/-- One pass of the loop that begins a phase. -/
def beginOne (D : Form G V) (rid v : Dig) (r : Broadcast G) (q : List ℕ × Bytes) (j : Party G) (_ : PUnit) : Act D (ForInStep PUnit) := do
  match (← get).base.lookup (rid, j) with
  | some p => match p.load with
    | some c =>
      let go (_ : Unit) : Act D (ForInStep PUnit) := do
        let n ← (do let n ← lateRuns; let _ ← move (.online (.sign c q.1 q.2)); pure n : Calls G _)
        modify fun b => { b with phases := ((v, j), n) :: b.phases }
        pure (.yield ⟨⟩)
      if ¬ p.ready then do
        let _ ← (move (.online (.next c r ⟨fun _ => none, 0, ∅⟩)) : Calls G _)
        go (← setBase rid j { p with ready := true })
      else go ()
    | _ => pure (.yield ⟨⟩)
  | _ => pure (.yield ⟨⟩)
theorem beginning_eq (a : Proc G) (v q) : (beginning a v q : Act D Unit) =
    forIn (honest a.t.signers) PUnit.unit (beginOne D a.rid v (a.past.headD {}) q) >>= fun _ => pure () := rfl

/-- Party j can begin the phase on ts: its load has ended in the game, or takes its last reply now. -/
structure Set' (D : Form G V) (g : Fix G) (K : Keys G) (recs : Shares G) (t : Task G) (root : Root G) (rid : Dig) (r : Broadcast G) (ts : List ℕ)
    (z : GameState G) (j : Party G) (p : Base G) (c : ℕ) (a : Phase G) (spent : ℕ → Prop) : Prop where
  (load : p.load = some c) (lt : c < z.2.runs.length) (loaded : Loaded t j a) (rooted : Sessions.Rooted a.transcript.past) (wait : a.wait = none)
  free : ∀ n ∈ ts, ¬ spent n ∧ ∀ pool ∈ a.result.join, pool.image n ≠ none
  state : (p.ready ∧ ∃ a' ∈ z.2.runs[c]?, Late (firstReply root rid) (spend spent a) a') ∨ ¬ p.ready ∧ spent = (fun _ => False) ∧ ∃ x H,
    x.i = j ∧ x.rid = rid ∧ j ∉ G.corrupt ∧ Admits j (mine recs j) t ∧ Mirror z (firstReply root rid) (fun _ => False) p (batchAt D g K recs t x H).2 ∧
    ((batchAt D g K recs t x H).2.phases 0).isSome ∧ Sent D g K recs t x H ∧ ready (batchAt D g K recs t x ((r, 0) :: H)).2 ∧
    (batchAt D g K recs t x ((r, 0) :: H)).2.phases 0 = some a ∧ Heard' z (firstReply root rid) (batchAt D g K recs t x H).2 j r 0
theorem Mirror.late {r₁ spent p c} {m : Memory G} (h : Mirror z r₁ spent p m) (s : (m.phases 0).isSome) (ld : p.load = some c)
    (e : z'.2.runs[c]? = z.2.runs[c]?) : Mirror z' r₁ spent p m := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 s
  simp only [Mirror, ha] at h ⊢
  obtain ⟨c', hc, a', h₁, h₂⟩ := h
  cases ld.symm.trans hc
  exact ⟨c, ld, a', by rw [Option.mem_def, e]; exact h₁, h₂⟩
theorem tagAt.mono {r₁ j y} {m : Memory G} (h : tagAt z r₁ m j y) (a : z.1.tags ⊆ z'.1.tags) (b : z.2.tags ⊆ z'.2.tags) : tagAt z' r₁ m j y := by
  unfold tagAt at h ⊢
  split at h
  exacts [b h, a h, h]
theorem Set'.move {j p c a spent} (h : Set' D g K recs t root rid r ts z j p c a spent) (e : z'.2.runs[c]? = z.2.runs[c]?)
    (len : z.2.runs.length ≤ z'.2.runs.length) (a₁ : z.1.tags ⊆ z'.1.tags) (a₂ : z.2.tags ⊆ z'.2.tags) : Set' D g K recs t root rid r ts z' j p c a spent :=
  { h with
    lt := h.lt.trans_le len
    state := h.state.imp (fun ⟨u, a', v, w⟩ => ⟨u, a', by rw [Option.mem_def, e]; exact v, w⟩) fun ⟨u, s, x, H, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hd⟩ =>
      ⟨u, s, x, H, h₁, h₂, h₃, h₄, h₅.late h₆ h.load e, h₆, h₇, h₈, h₉, fun y my => ⟨(hd y my).1, fun k mk hk =>
        let ⟨b, tb, eb⟩ := (hd y my).2 k mk hk; ⟨b, tb.mono a₁ a₂, eb⟩⟩⟩ }
/-- The first tag of party j in the phase. -/
def opener (D : Form G V) (g : Fix G) (t : Task G) (r₁ : Broadcast G) (ts : List ℕ) (msg : Bytes) (j : Party G) (a : Phase G) : Tag G :=
  (j, rooted r₁ (phaseAt D (ora g) t a ts msg []).2.transcript, 0)
variable (hG : G.Ok) (sd : Sound g) (q : r.request.1 = []) (ne : ts ≠ []) (up : ts.Pairwise (· < ·))
include hG sd q ne up
theorem begin_one {j p c a spent} (gd : Sessions.Good z) (keep : ∃ keep : KeyInfo → Bool, recs = z.2.stored.filter (keep ·.2.1))
    (h : Set' D g K recs t root rid r ts z j p c a spent)
    (room : z.2.attemptsSpent + (if t.afterCommit.IsLeader j then ts.length else 0) ≤ G.maxAttempts) : ∃ z' : GameState G,
    (∀ b : Books D, b.base.lookup (rid, j) = some p → acts g (beginOne D rid v r (ts, msg) j ⟨⟩) b (z, u) = .pure ((.yield ⟨⟩, { b with
      base := (if p.ready then [] else [((rid, j), { p with ready := true })]) ++ b.base, phases := ((v, j), z.2.runs.length) :: b.phases }), z', u)) ∧
    Moved none (some c) z z' ∧ z'.1 = z.1 ∧ z'.2.runs.length = z.2.runs.length + 1 ∧
    (∃ b ∈ z'.2.runs[c]?, Late (firstReply root rid) (spend (fun n => spent n ∨ n ∈ ts) a) b) ∧
    (∃ b ∈ z'.2.runs[z.2.runs.length]?, Late (firstReply root rid) (phaseAt D (ora g) t a ts msg []).2 b) ∧
    opener D g t (firstReply root rid) ts msg j a ∈ z'.2.tags ∧
    (∀ τ ∈ z'.2.tags, τ ∈ z.2.tags ∨ Sessions.Shut τ.2.1 ∨ τ = opener D g t (firstReply root rid) ts msg j a) ∧
    z'.2.attemptsSpent = z.2.attemptsSpent + if t.afterCommit.IsLeader j then ts.length else 0 := by
  have task := h.loaded.2.1
  have sign {z₁ : GameState G} (gd : Sessions.Good z₁) {a'} (at' : z₁.2.runs[c]? = some a') (lt : Late (firstReply root rid) (spend spent a) a')
      (met : z₁.2.attemptsSpent = z.2.attemptsSpent) := game_sign (D := D) (g := g) (u := u) (msg := msg) hG gd h.loaded h.rooted at' lt h.wait ne up h.free (by rw [met, task]; exact room)
  have go {z₁ z₂ : GameState G} {y} (e : rights g (move (.online (.sign c ts msg))) (z₁, u) = .pure (y, z₂, u)) (b : Books D) :
      acts g (do
        let n ← (do let n ← lateRuns; let _ ← move (.online (.sign c ts msg)); pure n : Calls G _)
        modify fun b => { b with phases := ((v, j), n) :: b.phases }
        pure (ForInStep.yield PUnit.unit) : Act D _) b (z₁, u) = .pure ((.yield ⟨⟩, { b with phases := ((v, j), z₁.2.runs.length) :: b.phases }), z₂, u) :=
    (acts_then _ (acts_lift b ((rights_then _ rights_lateRuns).trans ((rights_then (fun _ => pure z₁.2.runs.length) e).trans (rights_pure ..))))).trans
      ((acts_then _ (acts_modify ..)).trans (acts_pure ..))
  rcases h.state with ⟨rd, a', at', lt⟩ | ⟨rd, sp, x, H, rfl, rfl, hi, ad, mi, -, s, rdy, ph, hd⟩
  · obtain ⟨y, z', b₁, b₂, e, mv, e₁, len, r₁, l₁, r₂, l₂, tg, met⟩ := sign gd at' lt rfl
    refine ⟨z', fun b hb => ?_, mv, e₁, len, ⟨b₁, r₁, l₁⟩, ⟨b₂, r₂, l₂⟩, by rw [tg]; exact .head _, fun τ m => ?_, by rw [met, task]⟩
    · refine (acts_then _ (acts_get ..)).trans ?_
      simp only [hb, h.load, rd, not_true, if_false, if_true, List.nil_append]
      exact go e b
    · rw [tg] at m; exact (List.mem_cons.1 m).elim (fun e => .inr (.inr e)) .inl
  · obtain ⟨y₀, z₁, e₀, mv₀, e₁, pl, len₀, mi'⟩ := game_ready (u := u) hG sd gd keep ad hi h.load mi s rdy q hd
    simp only [Mirror, ph] at mi'
    obtain ⟨c', hc, a', at', lt⟩ := mi'
    cases h.load.symm.trans hc
    obtain ⟨y, z', b₁, b₂, e, mv, e₂, len, r₁, l₁, r₂, l₂, tg, met⟩ := sign mv₀.good at' (sp ▸ lt) pl.1
    refine ⟨z', fun b hb => ?_, ⟨mv.good, mv.stored.trans mv₀.stored, mv.len.trans mv₀.len, mv.leads.trans mv₀.leads,
      fun e u => (mv.early e u).trans (mv₀.early e u), fun e l u => (mv.late e (len₀ ▸ l) u).trans (mv₀.late e l u), mv₀.grow.trans mv.grow,
      fun _ m => mv.tags (mv₀.tags m), fun _ m => mv.tags' (mv₀.tags' m), fun I T u => mv.tables I T (mv₀.tables I T u)⟩, e₂.trans e₁, by rw [len, len₀],
      ⟨b₁, r₁, l₁⟩, ⟨b₂, len₀ ▸ r₂, l₂⟩, by rw [tg]; exact .head _, fun τ m => ?_, by rw [met, pl.1, task]⟩
    · refine (acts_then _ (acts_get ..)).trans ?_
      simp only [hb, h.load, rd, Bool.false_eq_true, not_false_eq_true, if_true, if_false, List.singleton_append]
      refine (acts_then _ (acts_lift b e₀)).trans ((acts_then _ (acts_modify ..)).trans ((go e _).trans ?_))
      rw [len₀]
    · rw [tg] at m
      exact (List.mem_cons.1 m).elim (fun e => .inr (.inr e)) fun m => (pl.2 τ m).imp_right .inl
omit hG sd q ne up in
theorem acts_forIn {L : List (Party G)} {j f} {b b' : Books D} {σ σ'} (h : acts g (f j ⟨⟩) b σ = .pure ((.yield ⟨⟩, b'), σ')) :
    acts g (forIn (j :: L) PUnit.unit f) b σ = acts g (forIn L PUnit.unit f) b' σ' := by
  rw [List.forIn_cons]; exact acts_then _ h
/-- What the loop leaves. -/
structure Looped (D : Form G V) (g : Fix G) (t : Task G) (r₁ : Broadcast G) (rid v : Dig) (ts : List ℕ) (msg : Bytes) (L : List (Party G)) (p : Party G → Base G)
    (c : Party G → ℕ) (a : Party G → Phase G) (spent : Party G → ℕ → Prop) (bs bs' : List ((Dig × Party G) × Base G)) (ps ps' : List ((Dig × Party G) × ℕ))
    (z z' : GameState G) : Prop where
  (good : Sessions.Good z') (stored : z'.2.stored = z.2.stored) (early : z'.1 = z.1) (grow : z.2.runs.length ≤ z'.2.runs.length) (tags : z.2.tags ⊆ z'.2.tags)
  late : ∀ e < z.2.runs.length, (∀ j ∈ L, e ≠ c j) → z'.2.runs[e]? = z.2.runs[e]?
  base : ∀ j ∈ L, bs'.lookup (rid, j) = some { p j with ready := true } ∧ ∃ b ∈ z'.2.runs[c j]?, Late r₁ (spend (fun n => spent j n ∨ n ∈ ts) (a j)) b
  phase : ∀ j ∈ L, ∃ n, ps'.lookup (v, j) = some n ∧ z.2.runs.length ≤ n ∧ (∃ b ∈ z'.2.runs[n]?, Late r₁ (phaseAt D (ora g) t (a j) ts msg []).2 b) ∧
    opener D g t r₁ ts msg j (a j) ∈ z'.2.tags
  base' : ∀ k, (∀ j ∈ L, k ≠ (rid, j)) → bs'.lookup k = bs.lookup k
  phase' : ∀ k, (∀ j ∈ L, k ≠ (v, j)) → ps'.lookup k = ps.lookup k
  apart : ∀ j ∈ L, ∀ j' ∈ L, ps'.lookup (v, j) = ps'.lookup (v, j') → j = j'
  new : ∀ τ ∈ z'.2.tags, τ ∈ z.2.tags ∨ Sessions.Shut τ.2.1 ∨ ∃ j ∈ L, τ = opener D g t r₁ ts msg j (a j)
  met : z'.2.attemptsSpent ≤ z.2.attemptsSpent + if ∃ j ∈ L, t.afterCommit.IsLeader j then ts.length else 0
theorem begin_all {p c a spent} (L : List (Party G)) (nd : L.Nodup) (inj : ∀ j ∈ L, ∀ j' ∈ L, c j = c j' → j = j') {bs ps}
    (gd : Sessions.Good z) (keep : ∃ keep : KeyInfo → Bool, recs = z.2.stored.filter (keep ·.2.1))
    (h : ∀ j ∈ L, bs.lookup (rid, j) = some (p j) ∧ Set' D g K recs t root rid r ts z j (p j) (c j) (a j) (spent j))
    (room : z.2.attemptsSpent + (if ∃ j ∈ L, t.afterCommit.IsLeader j then ts.length else 0) ≤ G.maxAttempts) : ∃ bs' ps' z',
    (∀ b : Books D, b.base = bs → b.phases = ps → acts g (forIn L PUnit.unit (beginOne D rid v r (ts, msg))) b (z, u) =
      .pure ((⟨⟩, { b with base := bs', phases := ps' }), z', u)) ∧ Looped D g t (firstReply root rid) rid v ts msg L p c a spent bs bs' ps ps' z z' := by
  induction L generalizing z bs ps with
  | nil => exact ⟨bs, ps, z, fun b e e' => by subst e e'; exact acts_pure .., gd, rfl, rfl, le_rfl, List.Subset.refl _, fun _ _ _ => rfl, nofun, nofun,
      fun _ _ => rfl, fun _ _ => rfl, nofun, fun _ m => .inl m, Nat.le_add_right ..⟩
  | cons j L ih =>
    obtain ⟨nj, nd'⟩ := List.nodup_cons.1 nd
    obtain ⟨hb, hs⟩ := h j (.head _)
    have one (u : t.afterCommit.IsLeader j) : ¬ ∃ k ∈ L, t.afterCommit.IsLeader k := fun ⟨k, hk, w⟩ => nj (by cases u.symm.trans w; exact hk)
    obtain ⟨z₁, e₁, mv, w₁, len, l₁, l₂, tg, new, met⟩ := begin_one (u := u) (v := v) (msg := msg) hG sd q ne up gd keep hs (le_trans (by
      split_ifs with x y
      exacts [le_rfl, (y ⟨j, .head _, x⟩).elim, Nat.add_le_add_left (Nat.zero_le _) _, le_rfl]) room)
    have off (k) (mk : k ∈ L) : c k ≠ c j := fun e => nj (inj k (.tail _ mk) j (.head _) e ▸ mk)
    have skip {β : Type} {d : Dig} {k : Dig × Party G} (n : k ≠ (d, j)) (y : β) (l) : List.lookup k (((d, j), y) :: l) = l.lookup k := by
      rw [List.lookup_cons, beq_false_of_ne n]
    have skip' {k} (n : k ≠ (rid, j)) : List.lookup k ((if (p j).ready then [] else [((rid, j), { p j with ready := true })]) ++ bs) = bs.lookup k := by
      split_ifs
      exacts [rfl, skip n ..]
    obtain ⟨bs', ps', z', e₂, lp⟩ := ih (z := z₁) (bs := (if (p j).ready then [] else [((rid, j), { p j with ready := true })]) ++ bs)
      (ps := ((v, j), z.2.runs.length) :: ps) nd' (fun a ma b mb => inj a (.tail _ ma) b (.tail _ mb)) mv.good (mv.stored ▸ keep)
      (fun k mk => ⟨(skip' fun e => nj (by cases e; exact mk)).trans (h k (.tail _ mk)).1, (h k (.tail _ mk)).2.move
        (mv.late _ (h k (.tail _ mk)).2.lt fun e => off k mk (Option.some.inj e)) mv.grow mv.tags mv.tags'⟩) (by
        rw [met]
        by_cases x : t.afterCommit.IsLeader j
        · rw [if_pos x, if_neg (one x)]; rwa [if_pos ⟨j, .head _, x⟩] at room
        · rw [if_neg x]; refine le_trans ?_ room
          split_ifs with y y'
          exacts [le_rfl, (y' (y.imp fun _ u => ⟨.tail _ u.1, u.2⟩)).elim, Nat.le_add_right .., le_rfl])
    have nk {d : Dig} (k) (mk : k ∈ L) : (d, j) ≠ (d, k) := fun e => nj (by cases e; exact mk)
    have cj : z'.2.runs[c j]? = z₁.2.runs[c j]? := lp.late _ (hs.lt.trans_le mv.grow) fun k mk => (off k mk).symm
    have here : ps'.lookup (v, j) = some z.2.runs.length := (lp.phase' _ nk).trans (by simp)
    refine ⟨bs', ps', z', fun b e e' => (acts_forIn (e₁ b (e ▸ hb))).trans (e₂ _ (by rw [← e]) (by rw [← e'])), lp.good, lp.stored.trans mv.stored,
      lp.early.trans w₁, mv.grow.trans lp.grow, fun _ m => lp.tags (mv.tags' m), fun e l n => (lp.late e (l.trans_le mv.grow) fun k mk => n k (.tail _ mk)).trans
        (mv.late e l fun x => n j (.head _) (Option.some.inj x)), fun k mk => ?_, fun k mk => ?_,
      fun k n => (lp.base' k fun a ma => n a (.tail _ ma)).trans (skip' (n j (.head _))),
      fun k n => (lp.phase' k fun a ma => n a (.tail _ ma)).trans (skip (n j (.head _)) ..), fun k mk k' mk' e => ?_, fun τ m => ?_, ?_⟩
    · rcases List.mem_cons.1 mk with rfl | mk
      · refine ⟨(lp.base' _ nk).trans ?_, by rw [cj]; exact l₁⟩
        split_ifs with x
        · rw [List.nil_append, hb, ← x]
        · simp
      · exact lp.base k mk
    · rcases List.mem_cons.1 mk with rfl | mk
      · refine ⟨_, here, le_rfl, ?_, lp.tags tg⟩
        rw [lp.late _ (by omega) fun k mk e => (h k (.tail _ mk)).2.lt.ne e.symm]; exact l₂
      · obtain ⟨n, x₁, x₂, x₃⟩ := lp.phase k mk
        exact ⟨n, x₁, mv.grow.trans x₂, x₃⟩
    · have far (k) (mk : k ∈ L) : ps'.lookup (v, k) ≠ ps'.lookup (v, j) := fun e => by
        obtain ⟨n, x₁, x₂, -⟩ := lp.phase k mk
        rw [x₁, here] at e; cases e; omega
      rcases List.mem_cons.1 mk with x | x <;> rcases List.mem_cons.1 mk' with y | y
      exacts [x.trans y.symm, (far _ y (x ▸ e.symm)).elim, (far _ x (y ▸ e)).elim, lp.apart k x k' y e]
    · rcases lp.new τ m with m | m | ⟨k, mk, m⟩
      · exact (new τ m).imp_right (·.imp_right fun e => ⟨j, .head _, e⟩)
      exacts [.inr (.inl m), .inr (.inr ⟨k, .tail _ mk, m⟩)]
    · refine lp.met.trans ?_
      rw [met]
      by_cases x : t.afterCommit.IsLeader j
      · rw [if_pos x, if_neg (one x), if_pos ⟨j, .head _, x⟩]; rfl
      · rw [if_neg x]
        split_ifs with y y'
        exacts [le_rfl, (y' (y.imp fun _ u => ⟨.tail _ u.1, u.2⟩)).elim, Nat.le_add_right .., le_rfl]
end MoulinMajority.Sealed.OnBytes.Core
