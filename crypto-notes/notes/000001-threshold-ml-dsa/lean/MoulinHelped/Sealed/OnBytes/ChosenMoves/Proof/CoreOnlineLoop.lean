import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreOnlineUse
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf Loaded Heard' Plain lockAt scriptOf
  phase_stage phase_nil phase_fixed phase_echo phase_end commons_length commons_cons suffix_cons_of online_honest echoIn Passes' Kin formed_quiet shape formed_eq face_echo back_said)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {g : Fix G} {K : Keys G} {t : Task G} {d : Dict G} {z z' : GameState G} {u : Shelf G} {us : Used G} {root : Root G} {rid v : Dig}
  {r : Broadcast G} {ts : List ℕ} {msg : Bytes}

/-- One pass of the loop that begins a phase. -/
def beginOne (W : Wire G) (a : Proc G) (v : Dig) (q : List ℕ × Bytes) (j : Party G) (_ : PUnit) : Act W (ForInStep PUnit) := do
  match ← readying j a with
  | some (c, _) => do
    let n ← (deed (.sign c q.1 q.2) : Deeds G _)
    modify fun b => { b with phases := ((v, j), n) :: b.phases }
    pure (.yield ⟨⟩)
  | _ => pure (.yield ⟨⟩)
theorem beginning_eq (a : Proc G) (v q) : (beginning a v q : Act W Unit) =
    forIn (honest a.t.holders) PUnit.unit (beginOne W a v q) >>= fun _ => pure () := rfl
theorem late_armed {r₁ spent} {o : Origin G} {a : Phase G} {a'} : OnBytes.Core.Late r₁ (spend spent (armed g K o a)) a' ↔ OnBytes.Core.Late r₁ (spend spent a) a' :=
  OnBytes.Core.late_armed
/-- Run c of the game holds the ended load a, less the spent attempts, with its pad and its term. -/
abbrev Holds := @OnBytes.Core.Holds

/-- Party j can begin the phase on ts: its load has ended in the game, or takes its last reply now. -/
structure Set' (W : Wire G) (g : Fix G) (K : Keys G) (t : Task G) (root : Root G) (rid : Dig) (r : Broadcast G) (ts : List ℕ)
    (z : GameState G) (j : Party G) (o : Origin G) (p : Base G) (c : ℕ) (a : Phase G) (spent : ℕ → Prop) : Prop where
  (oi : o.x.i = j) (ot : o.t = t) (orid : o.x.rid = rid)
  (load : p.load = some c) (lt : c < z.2.runs.length) (loaded : Loaded t j (armed g K o a)) (rooted : Sessions.Rooted a.transcript.past) (wait : a.wait = none)
  free : ∀ n ∈ ts, ¬ spent n ∧ ∀ pool ∈ a.result.join, pool.image n ≠ none
  state : (p.ready ∧ Holds z (firstOf root rid) t (lined g K o) spent p a c) ∨ ¬ p.ready ∧ spent = (fun _ => False) ∧ ∃ H th,
    j ∉ G.corrupt ∧ Batch' o ∧ Mirror z (firstOf root rid) t (lined g K o) (fun _ => False) p (runAt W g K o H).2 ∧
    ((runAt W g K o H).2.phases 0).isSome ∧ Sent W g K o H ∧ ready (runAt W g K o ((r, 0, th) :: H)).2 ∧
    (runAt W g K o ((r, 0, th) :: H)).2.phases 0 = some a ∧ Heard' z (firstOf root rid) (runAt W g K o H).2 j r 0
theorem Set'.move {j o p c a spent} (h : Set' W g K t root rid r ts z j o p c a spent) (e : z'.2.runs[c]? = z.2.runs[c]?)
    (len : z.2.runs.length ≤ z'.2.runs.length) (a₁ : z.1.tags ⊆ z'.1.tags) (a₂ : z.2.tags ⊆ z'.2.tags) : Set' W g K t root rid r ts z' j o p c a spent :=
  { h with
    lt := h.lt.trans_le len
    state := h.state.imp (fun ⟨u, v⟩ => ⟨u, OnBytes.Core.Holds.same v e⟩) fun ⟨u, s, H, th, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hd⟩ =>
      ⟨u, s, H, th, h₃, h₄, OnBytes.Core.Mirror.late h₅ h₆ h.load e, h₆, h₇, h₈, h₉, fun y my => ⟨(hd y my).1, fun k mk hk =>
        let ⟨b, tb, eb⟩ := (hd y my).2 k mk hk; ⟨b, tb.mono a₁ a₂, eb⟩⟩⟩ }
/-- The first tag of party j in the phase. -/
def opener (W : Wire G) (g : Fix G) (t : Task G) (r₁ : Broadcast G) (ts : List ℕ) (msg : Bytes) (j : Party G) (a : Phase G) : Tag G :=
  (j, rooted r₁ (phaseAt (formOf W) (ora g) t a ts msg []).2.transcript, 0)
variable (hG : G.Ok) (q : r.request.1 = []) (ne : ts ≠ []) (up : ts.Pairwise (· < ·))
include hG q ne up
theorem begin_one {j o p c a spent} {pr : Proc G} (e₁ : pr.rid = rid) (e₂ : pr.past.headD {} = r) (gd : Tidy d z)
    (h : Set' W g K t root rid r ts z j o p c a spent)
    (room : z.2.attemptsSpent + (if t.afterCommit.IsSpender j then ts.length else 0) ≤ G.maxAttempts) : ∃ (z' : GameState G) (T : Vals),
    (∀ b : Books W, b.base.lookup (rid, j) = some p → acts g (beginOne W pr v (ts, msg) j ⟨⟩) b (d, z, u, us) = .pure ((.yield ⟨⟩, { b with
      base := (if p.ready then [] else [((rid, j), { p with ready := true, term := T })]) ++ b.base, phases := ((v, j), z.2.runs.length) :: b.phases }), d, z', u, us)) ∧
    (p.ready → T = p.term) ∧ Went d c z z' ∧ z'.1 = z.1 ∧ z'.2.runs.length = z.2.runs.length + 1 ∧
    Holds z' (firstOf root rid) t (lined g K o) (fun n => spent n ∨ n ∈ ts) { p with ready := true, term := T } a c ∧
    (∃ b ∈ z'.2.runs[z.2.runs.length]?, OnBytes.Core.Late (firstOf root rid) (phaseAt (formOf W) (ora g) t (armed g K o a) ts msg []).2 b) ∧
    opener W g t (firstOf root rid) ts msg j (armed g K o a) ∈ z'.2.tags ∧
    (∀ τ, Sessions.Spoke z' τ → Sessions.Spoke z τ ∨ Sessions.Shut τ.2 ∨ τ = (j, (opener W g t (firstOf root rid) ts msg j (armed g K o a)).2.1)) ∧
    z'.2.attemptsSpent = z.2.attemptsSpent + if t.afterCommit.IsSpender j then ts.length else 0 := by
  subst e₁ e₂
  have task := h.loaded.2.1
  have sign {z₁ : GameState G} (gd : Tidy d z₁) {a'} (at' : z₁.2.runs[c]? = some a') (lt : OnBytes.Core.Late (firstOf root pr.rid) (spend spent a) a')
      (met : z₁.2.attemptsSpent = z.2.attemptsSpent) := on_sign (W := W) (g := g) (u := u) (us := us) (msg := msg) hG gd h.loaded h.rooted at' (late_armed.2 lt) h.wait ne up h.free (by rw [met, task]; exact room)
  have go {z₁ z₂ : GameState G} (e : rights g (deed (.sign c ts msg)) (d, z₁, u, us) = .pure (z₁.2.runs.length, d, z₂, u, us)) (b : Books W) :
      acts g (do
        let n ← (deed (.sign c ts msg) : Deeds G _)
        modify fun b => { b with phases := ((v, j), n) :: b.phases }
        pure (ForInStep.yield PUnit.unit) : Act W _) b (d, z₁, u, us) = .pure ((.yield ⟨⟩, { b with phases := ((v, j), z₁.2.runs.length) :: b.phases }), d, z₂, u, us) :=
    (acts_then _ (acts_lift b e)).trans ((acts_then _ (acts_modify ..)).trans (acts_pure ..))
  have spoke {z₁ z₂ : GameState G} {c'} {y : Tag G} (mv : Went d c' z₁ z₂) (tg : z₂.2.tags = y :: z₁.2.tags) (τ) (m : Sessions.Spoke z₂ τ) :
      Sessions.Spoke z₁ τ ∨ τ = (y.1, y.2.1) := by
    rcases m with ⟨σ, m, rfl⟩ | ⟨σ, m, rfl⟩
    · rw [tg] at m; exact (List.mem_cons.1 m).elim (fun e => .inr (by rw [e])) fun m => .inl (.inl ⟨σ, m, rfl⟩)
    · exact .inl (.inr ⟨σ, mv.fast ▸ m, rfl⟩)
  rcases h.state with ⟨rd, a', at', lt, pad, part⟩ | ⟨rd, sp, H, th, hi, ad, mi, -, s, rdy, ph, hd⟩
  · obtain ⟨z', b₁, b₂, e, mv, len, r₁, l₁, ow, r₂, l₂, tg, met⟩ := sign gd at' lt rfl
    refine ⟨z', p.term, fun b hb => ?_, fun _ => rfl, mv, mv.early, len, ⟨b₁, r₁, late_armed.1 l₁, ow ▸ pad, ow ▸ part⟩, ⟨b₂, r₂, l₂⟩, by rw [tg]; exact .head _,
      fun τ m => (spoke mv tg τ m).imp_right .inr, by rw [met, task]⟩
    refine (acts_then (a := some (c, p.term)) (b' := b) (σ' := (d, z, u, us)) _ ((acts_then _ (acts_get ..)).trans ?_)).trans ?_
    · simp only [hb, h.load, rd, if_true]; exact acts_pure ..
    · simp only [rd, if_true, List.nil_append]; exact go e b
  · obtain rfl := h.oi
    obtain rfl := h.ot
    have e₀' := h.orid
    rw [← e₀'] at mi hd
    obtain ⟨y₀, z₁, e₀, mv₀, pl, len₀, mi'⟩ := on_ready (u := u) (us := us) hG gd ad hi h.load mi s rdy q hd
    simp only [OnBytes.Core.Mirror, ph, e₀'] at mi'
    obtain ⟨c', hc, a', at', lt, pad, part⟩ := mi'
    cases h.load.symm.trans hc
    obtain ⟨z', b₁, b₂, e, mv, len, r₁, l₁, ow, r₂, l₂, tg, met⟩ := sign mv₀.tidy at' (sp ▸ lt) pl.1
    refine ⟨z', (bodyOf y₀).sum, fun b hb => ?_, fun u => (rd u).elim, ⟨mv.tidy, mv.early.trans mv₀.early, mv.stored.trans mv₀.stored, mv₀.grow.trans mv.grow,
      fun _ m => mv.tags (mv₀.tags m), fun e l u => (mv.late e (len₀ ▸ l) u).trans (mv₀.late e l u), mv.fast.trans mv₀.fast⟩, mv.early.trans mv₀.early, by rw [len, len₀],
      ⟨b₁, r₁, late_armed.1 l₁, ow ▸ pad, ow ▸ part⟩, ⟨b₂, len₀ ▸ r₂, l₂⟩, by rw [tg]; exact .head _,
      fun τ m => (spoke mv tg τ m).elim (fun m => (pl.2 τ m).imp_right .inl) fun e => .inr (.inr e), by rw [met, pl.1, task]⟩
    refine (acts_then (a := some (c, (bodyOf y₀).sum)) (b' := { b with base := ((pr.rid, o.x.i), { p with ready := true, term := (bodyOf y₀).sum }) :: b.base })
      (σ' := (d, z₁, u, us)) _ ((acts_then _ (acts_get ..)).trans ?_)).trans ?_
    · simp only [hb, h.load, rd, Bool.false_eq_true, if_false]
      exact (acts_then _ (acts_lift b e₀)).trans ((acts_then _ (acts_modify ..)).trans (acts_pure ..))
    · simp only [rd, Bool.false_eq_true, if_false, List.singleton_append]
      rw [← len₀]; exact go e _
omit hG q ne up in
theorem acts_forIn {L : List (Party G)} {j f} {b b' : Books W} {σ σ'} (h : acts g (f j ⟨⟩) b σ = .pure ((.yield ⟨⟩, b'), σ')) :
    acts g (forIn (j :: L) PUnit.unit f) b σ = acts g (forIn L PUnit.unit f) b' σ' := by
  rw [List.forIn_cons]; exact acts_then _ h
/-- What the loop leaves. -/
structure Looped (W : Wire G) (g : Fix G) (K : Keys G) (d : Dict G) (t : Task G) (r₁ : Broadcast G) (rid v : Dig) (ts : List ℕ) (msg : Bytes) (L : List (Party G)) (o : Party G → Origin G) (p : Party G → Base G)
    (c : Party G → ℕ) (a : Party G → Phase G) (spent : Party G → ℕ → Prop) (bs bs' : List ((Dig × Party G) × Base G)) (ps ps' : List ((Dig × Party G) × ℕ))
    (z z' : GameState G) : Prop where
  (good : Tidy d z') (stored : z'.2.stored = z.2.stored) (early : z'.1 = z.1) (grow : z.2.runs.length ≤ z'.2.runs.length) (tags : z.2.tags ⊆ z'.2.tags)
  fast : z'.2.fast = z.2.fast
  late : ∀ e < z.2.runs.length, (∀ j ∈ L, e ≠ c j) → z'.2.runs[e]? = z.2.runs[e]?
  base : ∀ j ∈ L, ∃ T, bs'.lookup (rid, j) = some { p j with ready := true, term := T } ∧
    Holds z' r₁ t (lined g K (o j)) (fun n => spent j n ∨ n ∈ ts) { p j with ready := true, term := T } (a j) (c j)
  phase : ∀ j ∈ L, ∃ n, ps'.lookup (v, j) = some n ∧ z.2.runs.length ≤ n ∧
    (∃ b ∈ z'.2.runs[n]?, OnBytes.Core.Late r₁ (phaseAt (formOf W) (ora g) t (armed g K (o j) (a j)) ts msg []).2 b) ∧
    opener W g t r₁ ts msg j (armed g K (o j) (a j)) ∈ z'.2.tags ∧ n < z'.2.runs.length
  base' : ∀ k, (∀ j ∈ L, k ≠ (rid, j)) → bs'.lookup k = bs.lookup k
  phase' : ∀ k, (∀ j ∈ L, k ≠ (v, j)) → ps'.lookup k = ps.lookup k
  apart : ∀ j ∈ L, ∀ j' ∈ L, ps'.lookup (v, j) = ps'.lookup (v, j') → j = j'
  new : ∀ τ, Sessions.Spoke z' τ → Sessions.Spoke z τ ∨ Sessions.Shut τ.2 ∨ ∃ j ∈ L, τ = (j, (opener W g t r₁ ts msg j (armed g K (o j) (a j))).2.1)
  met : z'.2.attemptsSpent ≤ z.2.attemptsSpent + if ∃ j ∈ L, t.afterCommit.IsSpender j then ts.length else 0
theorem begin_all {o p c a spent} {pr : Proc G} (e₁ : pr.rid = rid) (e₂ : pr.past.headD {} = r) (L : List (Party G)) (nd : L.Nodup) (inj : ∀ j ∈ L, ∀ j' ∈ L, c j = c j' → j = j') {bs ps}
    (gd : Tidy d z)
    (h : ∀ j ∈ L, bs.lookup (rid, j) = some (p j) ∧ Set' W g K t root rid r ts z j (o j) (p j) (c j) (a j) (spent j))
    (room : z.2.attemptsSpent + (if ∃ j ∈ L, t.afterCommit.IsSpender j then ts.length else 0) ≤ G.maxAttempts) : ∃ bs' ps' z',
    (∀ b : Books W, b.base = bs → b.phases = ps → acts g (forIn L PUnit.unit (beginOne W pr v (ts, msg))) b (d, z, u, us) =
      .pure ((⟨⟩, { b with base := bs', phases := ps' }), d, z', u, us)) ∧ Looped W g K d t (firstOf root rid) rid v ts msg L o p c a spent bs bs' ps ps' z z' := by
  induction L generalizing z bs ps with
  | nil => exact ⟨bs, ps, z, fun b e e' => by subst e e'; exact acts_pure .., gd, rfl, rfl, le_rfl, List.Subset.refl _, rfl, fun _ _ _ => rfl, nofun, nofun,
      fun _ _ => rfl, fun _ _ => rfl, nofun, fun _ m => .inl m, Nat.le_add_right ..⟩
  | cons j L ih =>
    obtain ⟨nj, nd'⟩ := List.nodup_cons.1 nd
    obtain ⟨hb, hs⟩ := h j (.head _)
    have one (u : t.afterCommit.IsSpender j) : ¬ ∃ k ∈ L, t.afterCommit.IsSpender k := fun ⟨k, hk, w⟩ => nj (by cases u.symm.trans w; exact hk)
    obtain ⟨z₁, T, e₁, hT, mv, w₁, len, l₁, l₂, tg, new, met⟩ := begin_one (u := u) (us := us) (v := v) (msg := msg) hG q ne up e₁ e₂ gd hs (le_trans (by
      split_ifs with x y
      exacts [le_rfl, (y ⟨j, .head _, x⟩).elim, Nat.add_le_add_left (Nat.zero_le _) _, le_rfl]) room)
    have off (k) (mk : k ∈ L) : c k ≠ c j := fun e => nj (inj k (.tail _ mk) j (.head _) e ▸ mk)
    have skip {β : Type} {d : Dig} {k : Dig × Party G} (n : k ≠ (d, j)) (y : β) (l) : List.lookup k (((d, j), y) :: l) = l.lookup k := by
      rw [List.lookup_cons, beq_false_of_ne n]
    have skip' {k} (n : k ≠ (rid, j)) : List.lookup k ((if (p j).ready then [] else [((rid, j), { p j with ready := true, term := T })]) ++ bs) = bs.lookup k := by
      split_ifs
      exacts [rfl, skip n ..]
    obtain ⟨bs', ps', z', e₂, lp⟩ := ih (z := z₁) (bs := (if (p j).ready then [] else [((rid, j), { p j with ready := true, term := T })]) ++ bs)
      (ps := ((v, j), z.2.runs.length) :: ps) nd' (fun a ma b mb => inj a (.tail _ ma) b (.tail _ mb)) mv.tidy
      (fun k mk => ⟨(skip' fun e => nj (by cases e; exact mk)).trans (h k (.tail _ mk)).1, (h k (.tail _ mk)).2.move
        (mv.late _ (h k (.tail _ mk)).2.lt (off k mk)) mv.grow (w₁ ▸ List.Subset.refl _) mv.tags⟩) (by
        rw [met]
        by_cases x : t.afterCommit.IsSpender j
        · rw [if_pos x, if_neg (one x)]; rwa [if_pos ⟨j, .head _, x⟩] at room
        · rw [if_neg x]; refine le_trans ?_ room
          split_ifs with y y'
          exacts [le_rfl, (y' (y.imp fun _ u => ⟨.tail _ u.1, u.2⟩)).elim, Nat.le_add_right .., le_rfl])
    have nk {d : Dig} (k) (mk : k ∈ L) : (d, j) ≠ (d, k) := fun e => nj (by cases e; exact mk)
    have cj : z'.2.runs[c j]? = z₁.2.runs[c j]? := lp.late _ (hs.lt.trans_le mv.grow) fun k mk => (off k mk).symm
    have here : ps'.lookup (v, j) = some z.2.runs.length := (lp.phase' _ nk).trans (by simp)
    refine ⟨bs', ps', z', fun b e e' => (acts_forIn (e₁ b (e ▸ hb))).trans (e₂ _ (by rw [← e]) (by rw [← e'])), lp.good, lp.stored.trans mv.stored,
      lp.early.trans w₁, mv.grow.trans lp.grow, fun _ m => lp.tags (mv.tags m), lp.fast.trans mv.fast, fun e l n => (lp.late e (l.trans_le mv.grow) fun k mk => n k (.tail _ mk)).trans
        (mv.late e l (n j (.head _))), fun k mk => ?_, fun k mk => ?_,
      fun k n => (lp.base' k fun a ma => n a (.tail _ ma)).trans (skip' (n j (.head _))),
      fun k n => (lp.phase' k fun a ma => n a (.tail _ ma)).trans (skip (n j (.head _)) ..), fun k mk k' mk' e => ?_, fun τ m => ?_, ?_⟩
    · rcases List.mem_cons.1 mk with rfl | mk
      · refine ⟨T, (lp.base' _ nk).trans ?_, OnBytes.Core.Holds.same l₁ cj⟩
        split_ifs with x
        · rw [List.nil_append, hb, hT x, ← x]
        · simp
      · exact lp.base k mk
    · rcases List.mem_cons.1 mk with rfl | mk
      · refine ⟨_, here, le_rfl, ?_, lp.tags tg, lt_of_lt_of_le (by omega) lp.grow⟩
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
      by_cases x : t.afterCommit.IsSpender j
      · rw [if_pos x, if_neg (one x), if_pos ⟨j, .head _, x⟩]; rfl
      · rw [if_neg x]
        split_ifs with y y'
        exacts [le_rfl, (y' (y.imp fun _ u => ⟨.tail _ u.1, u.2⟩)).elim, Nat.le_add_right .., le_rfl]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
