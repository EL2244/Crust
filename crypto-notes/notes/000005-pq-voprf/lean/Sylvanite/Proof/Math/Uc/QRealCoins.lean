import Sylvanite.Proof.Math.Uc.QRealDefs
import Sylvanite.Proof.Math.Uc.RareReused
import Sylvanite.Proof.Math.Uc.RefuseBase
import Sylvanite.Proof.Math.Oracle.Hidden
/-! Where clients are simulated, prefixes rarely repeat and the sessions' own inputs are not met. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Privacy

/-- Values that are drawn at some steps and do not influence the run are rarely among those read. -/
theorem Comp.meet_le {X σ P β : Type} {RX : X → Type} [DecidableEq P] {h : ∀ q, σ → PMF (RX q × σ)}
    (hid rd : σ → List P) (Rel : σ → σ → Prop) (hrd : ∀ s s', Rel s s' → rd s = rd s') {w : X → ℕ}
    {κ : ℝ≥0∞} (step : ∀ q s s', Rel s s' → ∃ ν : PMF (List P),
      (∀ l : List P, Ex ν (fun a => a.countP (· ∈ l)) ≤ w q * κ * l.length) ∧
      Lift (fun o o' => o.1 = o'.1.1 ∧ Rel o.2 o'.1.2 ∧ hid o.2 = o'.2 ++ hid s) 0 (h q s)
        ((h q s').bind fun o => ν.map (o, ·)))
    {c : Comp X RX β} {a} (hc : c.Cost w a) {s s'} (hs : Rel s s') :
    Pr (c.run h s) (fun o => ∃ p ∈ hid o.2, p ∈ rd o.2) ≤
      Ex (c.run h s') fun o => (hid s).countP (· ∈ rd o.2) + a * κ * (rd o.2).length := by
  induction hc generalizing s s' with
  | pure b n =>
    rw [run_pure, run_pure, ex_pure, pr_eq_ex, ex_pure]
    split_ifs with e
    · refine le_add_right ?_
      obtain ⟨p, h1, h2⟩ := e
      exact_mod_cast List.countP_pos_iff.2 ⟨p, h1, by simpa [← hrd _ _ hs] using h2⟩
    · exact zero_le
  | sample p k n _ ih =>
    rw [run_sample, run_sample, pr_bind_ex, ex_bind]
    exact ex_mono _ fun b _ => ih b hs
  | query q k n _ ih =>
    obtain ⟨ν, hν, hl⟩ := step q s s' hs
    rw [run_query, run_query, pr_bind_ex, ex_bind]
    refine (hl _ (fun o' => Ex ((k o'.1.1).run h o'.1.2) fun o =>
      (o'.2 ++ hid s).countP (· ∈ rd o.2) + n * κ * (rd o.2).length) (fun _ => Pr_le_one ..) ?_).trans ?_
    · rintro ⟨r, t⟩ ⟨⟨_, t'⟩, new⟩ ⟨rfl, h1, h2⟩
      exact h2 ▸ ih r h1
    rw [add_zero, ex_bind]
    refine ex_mono _ fun o _ => ?_
    rw [ex_map]
    dsimp only
    rw [Hidden.ex_comm]
    refine ex_mono _ fun u _ => ?_
    simp only [List.countP_append, Nat.cast_add, add_assoc, ex_add, ex_const, add_mul]
    rw [add_left_comm]
    gcongr
    exact hν _

theorem ex_redraw {A B Γ Γ' : Type} (ν : PMF A) (p : PMF B) {u : A → B → PMF Γ} {v : A → B → PMF Γ'}
    {f : Γ → ℝ≥0∞} {g : Γ' → A → ℝ≥0∞}
    (h : ∀ a a' b, ∀ x ∈ (u a b).support, ∀ y ∈ (v a' b).support, f x ≤ g y a) :
    (Ex ν fun a => Ex p fun b => Ex (u a b) f) ≤
      Ex ν fun a' => Ex p fun b => Ex (v a' b) fun y => Ex ν (g y) := by
  rw [Hidden.ex_comm]
  refine (ex_const ν _).ge.trans (ex_mono _ fun a' _ => ex_mono _ fun b _ => ?_)
  refine (ex_const (v a' b) _).ge.trans (ex_mono _ fun y hy => ex_mono _ fun a _ => ?_)
  exact ex_le_of_le _ fun x hx => h a a' b x hx y hy

namespace Final.Uc.Wrap
open Model
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {C : S.ClientSim}
  {L : S.Last} {K : Kit S O} {reply : C.St → Comp Q R Bytes} {setLens : List ℕ → C.St → C.St}
  {M : Model Q R} {cKey cLoad cBlind cEval cFin cVal : ℕ} {lim : ℕ∞} {α τ : Type}
  {Z : Env M (fun _ => False) Leak α} {qH u qU qE qV qL qS qF : ℕ}

theorem nonces_count_le (hb : Function.Injective K.bytes) (g : Bytes → Triple) (hg : Function.Injective g)
    (l : List Triple) (n : ℕ) :
    Ex (nonces K n) (fun xs => xs.countP (g · ∈ l)) ≤ n * (Fintype.card O : ℝ≥0∞)⁻¹ * l.length := by
  classical
  have one : Ex (PMF.uniformOfFintype O) (fun y => if g (K.bytes y) ∈ l then 1 else 0) ≤
      (Fintype.card O : ℝ≥0∞)⁻¹ * l.length := by
    refine le_trans (le_of_eq (ex_congr _ fun _ _ => by congr)) ((pr_eq_ex _ fun y => g (K.bytes y) ∈ l).ge.trans ?_)
    induction l with
    | nil => exact (pr_eq_zero (by simp)).le.trans zero_le
    | cons p l ih =>
      simp only [List.mem_cons, List.length_cons, Nat.cast_add, mul_add, Nat.cast_one, mul_one]
      rw [add_comm]
      refine (Pr_or ..).trans (add_le_add ?_ ih)
      by_cases e : ∃ y, g (K.bytes y) = p
      · obtain ⟨y, rfl⟩ := e
        rw [Pr_eq_tsum, tsum_eq_single y] <;> simp +contextual [hg.eq_iff, hb.eq_iff]
      · exact (pr_eq_zero fun y _ x => e ⟨y, x⟩).le.trans zero_le
  induction n with
  | zero => simp [nonces, ex_pure]
  | succ n ih =>
    simp only [nonces, ex_bind, ex_map, List.countP_cons, Nat.cast_add, ex_add, ex_const, add_mul,
      Nat.cast_one, one_mul]
    exact add_le_add ih (le_trans (le_of_eq (ex_congr _ fun _ _ => by simp)) one)

variable (M) in
/-- The step of `M.at`. -/
noncomputable def stepAt (H : ∀ q, R q) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ) :
    ∀ q : M.E ⊕ Q, τ → PMF (SumR M.RE R q × τ) := (M.at H e t).step

variable (C) in
abbrev Below (τ : Type) := (S.Servers × (S.simulated C.marked false).Clients) × τ

variable (C) in
/-- The servers and the simulated clients over the handler st. -/
noncomputable def below (st : ∀ q : M.E ⊕ Q, τ → PMF (SumR M.RE R q × τ)) :=
  compose (driveH (M := M) fun q s => hon (both S.servers ((S.simulated C.marked false).clients ⊤) q s)) st

variable (K C lim) in
noncomputable def whole (st : ∀ q : M.E ⊕ Q, τ → PMF (SumR M.RE R q × τ)) :=
  compose (wrapH (mid (M := M) K false lim)) (below C st)

theorem dummy_const {ok} (hM : M.Pointwise ok) {E : Mid → Prop} {ε}
    (h : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Pr (Z.run (whole C K lim (stepAt M H e t)) ({}, ({}, {}), t)) (fun o => E o.2.1) ≤ ε) :
    Pr (dummyRun K C lim Z) (fun o => E o.1.2) ≤ ε := by
  refine hM.pr_le_const fun H o τ e t => ?_
  rw [at_run, serve_eq_drive, drive, run_sim, midAdv, wrap_eq, run_sim, Pr_map, Pr_map, Pr_map]
  exact h H o τ e t

variable {H : ∀ q, R q} {e : ∀ x : M.E, τ → PMF (M.RE x × τ)} {t₀ : τ}

theorem below_call (q : Both) (l : Below C τ) : below C (stepAt M H e t₀) (.inr q) l =
    ((both S.servers ((S.simulated C.marked false).clients ⊤) q l.1).eval H).map
      fun o => (o.1, o.2, l.2) := by
  simp only [below, compose, driveH, stepAt]
  rw [at_hon H e t₀, PMF.map_comp]; rfl

abbrev EQ (M : Model Q R) := (M.E ⊕ Q) ⊕ Call fun _ : Q => False

def wS : EQ M → ℕ | .inr (.cli (.start ..)) => 1 | _ => 0
def wE : EQ M → ℕ | .inr (.eval ..) => 1 | _ => 0
def wR (n : ℕ) : EQ M → ℕ
  | .inr (.value ..) => 1 | .inr (.check ..) => 1 | .inr (.cli (.finish ..)) => n | _ => 0

theorem foldl_midTouch (i t) (xs : List Bytes) (s : Mid) :
    let s' := xs.foldl (fun s x => s.touch (i, t, x)) s
    s'.f = s.f ∧ s'.keys = s.keys ∧ s'.sessions = s.sessions ∧ s'.hidden = s.hidden ∧
      s'.reads = (xs.map (i, t, ·)).reverse ++ s.reads ∧ s'.m.reused = s.m.reused ∧
      ((s.m.touched → ∃ p ∈ s.hidden, p ∈ s.reads) → s'.m.touched → ∃ p ∈ s'.hidden, p ∈ s'.reads) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a, b, c, d, e, f, g⟩ := ih (s.touch (i, t, x))
    refine ⟨a, b, c, d, by simpa [Mid.touch] using e, f, fun k => g ?_⟩
    simp only [Mid.touch, Bool.or_eq_true, decide_eq_true_eq]
    rintro (y | y)
    · obtain ⟨p, a, b⟩ := k y; exact ⟨p, a, .tail _ b⟩
    · exact ⟨_, y, .head _⟩

/-- What one call does to the lists and marks. -/
structure Frame (n : ℕ) (q : EQ M) (s s' : Mid) : Prop where
  size : s'.f.sessions.length + s'.f.answers.length ≤ s.f.sessions.length + s.f.answers.length + (wS q + wE q)
  reused : wS q = 0 → s'.m.reused = s.m.reused
  reads : s'.reads.length ≤ s.reads.length + wR n q
  touched : (s.m.touched → ∃ p ∈ s.hidden, p ∈ s.reads) → s'.m.touched → ∃ p ∈ s'.hidden, p ∈ s'.reads

theorem frame (q : EQ M) (s : Mid) :
    Leaves (fun o => Frame S.nOut q s o.2) (wrapH (mid (M := M) K false lim) q s) := by
  have same : ∀ q : EQ M, Frame S.nOut q s s := fun q => ⟨le_self_add, fun _ => rfl, le_self_add, id⟩
  have tch : ∀ (q : EQ M) p, wR S.nOut q = 1 → Frame S.nOut q s (s.touch p) := fun q p h =>
    ⟨le_self_add, fun _ => rfl, by simp [h, Mid.touch], (foldl_midTouch p.1 p.2.1 [p.2.2] s).2.2.2.2.2.2⟩
  rcases q with q | q
  · exact .map _ fun _ => same _
  rcases q with ⟨_, h⟩ | _ | _ | _ | ⟨i, t, req⟩ | _ | _ | _ | ⟨k, t, xs⟩ | ⟨j, resp⟩ <;> simp only [wrapH, mid]
  · exact h.elim
  · exact .map _ fun _ => ⟨le_self_add, fun _ => rfl, le_self_add, id⟩
  · split; exacts [.pure (same _), .map _ fun _ => ⟨le_self_add, fun _ => rfl, le_self_add, id⟩]
  · split; exacts [.pure (same _), .map _ fun _ => same _]
  · split
    · exact .pure (same _)
    have : ∀ r : List Leak × Option Bytes, Leaves (Q := (M.E ⊕ Q) ⊕ Both) (R := SumR (SumR M.RE R) (BothR Leak))
        (fun o : _ × Mid => Frame S.nOut (.inr (.eval i t req) : EQ M) s o.2)
        (match r.2 with
        | some a => pure (r, { (match s.find S i t req with
            | some (j, e) => if e.reply.isSome then s else s.put j { e with reply := some a }
            | none => s : Mid) with f.answers := ((i, t, req), a) :: (match s.find S i t req with
            | some (j, e) => if e.reply.isSome then s else s.put j { e with reply := some a }
            | none => s : Mid).f.answers })
        | _ => pure (r, s)) := fun r => by
      split
      · split <;> (try split) <;>
          exact .pure ⟨by simp [Mid.put, wS, wE, add_assoc], fun _ => rfl, le_self_add, id⟩
      · exact .pure (same _)
    split <;> exact .bind _ this
  · split; exacts [.pure (same _), .map _ fun _ => tch _ _ rfl]
  · split; exacts [.pure (same _), .map _ fun _ => tch _ _ rfl]
  · refine .bind _ fun _ => ?_
    split <;> exact .bind _ fun _ => .pure ⟨le_self_add, fun _ => rfl, le_self_add, id⟩
  · split
    · exact .map _ fun _ => ⟨by simp [wS, wE]; omega, nofun, le_self_add, id⟩
    split
    · exact .map _ fun _ => ⟨by simp [wS, wE]; omega, nofun, le_self_add, id⟩
    refine .bind _ fun _ => .bind _ fun _ => ?_
    have g : ∀ l : List Triple, (s.m.touched → ∃ p ∈ s.hidden, p ∈ s.reads) → s.m.touched →
        ∃ p ∈ l ++ s.hidden, p ∈ s.reads := fun l k y =>
      (k y).imp fun _ x => ⟨List.mem_append_right _ x.1, x.2⟩
    split
    · exact .bind _ fun _ => .pure ⟨by simp [wS, wE, Mid.put]; omega, nofun, le_self_add, g _⟩
    · exact .pure ⟨by simp [wS, wE]; omega, nofun, le_self_add, g _⟩
  · split
    · exact .pure (same _)
    split
    · exact .pure (same _)
    refine .bind _ fun r => ?_
    split
    · split <;> exact .pure ⟨by simp, fun _ => rfl, le_self_add, id⟩
    · exact .pure ⟨by simp [Mid.put], fun _ => rfl, le_self_add, id⟩
    · rename_i e _ _ _ _ o ys _ _
      have := foldl_midTouch o.i e.tag (e.inputs.take S.nOut) (Mid.put { s with
        f.sessions := s.f.sessions.set j (some { e with isOpen := false }) } j
        { o with reply := some (o.reply.getD resp) })
      obtain ⟨a, -, -, -, b, c, d⟩ := this
      split <;> refine .bind _ fun _ => .bind _ fun _ => .pure ⟨?_, fun _ => c, ?_, d⟩ <;>
        simp only [a, b] <;> simp [Mid.put, wR] <;> omega

theorem whole_frame {st : ∀ q : M.E ⊕ Q, τ → PMF (SumR M.RE R q × τ)} {q s o}
    (ho : o ∈ (whole C K lim st q s).support) : Frame S.nOut q s.1 o.2.1 := by
  obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact (frame q s.1).run _ _ o ho'

theorem cost_wS (hZ : Bound Z qH u qU qE qV qL qS qF) : Z.Cost wS qS := Cost.mono_weight (by
  rintro (q | q); · rfl
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl) hZ.start

theorem start_le {ε ε'} (he : EntropyCore S C ε ε') (k t xs) (l : Below C τ) (ps : Finset Bytes) :
    Pr ((toC (M := M) (.start k t xs)).run (below C (stepAt M H e t₀)) l)
      (fun o => ∃ r ∈ o.1.2, S.reqId r ∈ ps) ≤ ps.card * ε + ε' := by
  rw [toC, call, run_ask, below_call, Pr_map]
  simp only [both, Scheme.clients, eval_map, Pr_map]
  split
  · rename_i ck _
    simp only [Scheme.simulated, Scheme.ClientSim.marked, eval_bind, eval_map, pure_def, eval_pure]
    refine le_trans ?_ (he H ck t (xs.map List.length) ps)
    rw [PMF.map_comp, PMF.bind_map]
    refine (Pr_map _ _ _).le.trans (Pr_mono _ ?_)
    rintro ⟨_, _ | _⟩ - <;> simp
  · exact (pr_eq_zero (by simp)).le.trans zero_le

theorem pr_bind_pure {σ β γ G} {RG : G → Type} {g : ∀ q, σ → PMF (RG q × σ)} {c : Comp G RG β}
    {f : β → Comp G RG γ} {E : γ → Prop} {E' : β → Prop} (h : ∀ b, Leaves (fun a => E a → E' b) (f b)) (s : σ) :
    Pr ((c >>= f).run g s) (fun o => E o.1) ≤ Pr (c.run g s) fun o => E' o.1 := by
  rw [run_bind, pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun o _ => ?_
  split_ifs with x
  · exact Pr_le_one ..
  · exact (pr_eq_zero fun a ha y => x ((h _).run _ _ a ha y)).le

def strip (e : ℕ × Own Unit) : ℕ × Own Unit := (e.1, { e.2 with xs := [] })

/-- Equal but for the sessions' own inputs and the marks. -/
def Alike (s s' : Mid) : Prop :=
  s.f = s'.f ∧ s.keys = s'.keys ∧ s.sessions.map strip = s'.sessions.map strip ∧ s.reads = s'.reads

omit [Fintype O] [Nonempty O] in
theorem Alike.find {s s' : Mid} (h : Alike s s') (i t req) :
    (s.find S i t req).map strip = (s'.find S i t req).map strip := by
  have := congrArg (List.find? fun e : ℕ × Own Unit => decide ((e.2.i, e.2.tag, S.reqId e.2.req) = (i, t, S.reqId req))) h.2.2.1
  rwa [List.find?_map, List.find?_map] at this

theorem lookup_strip (l : List (ℕ × Own Unit)) (j : ℕ) :
    (l.map strip).lookup j = (l.lookup j).map fun e => { e with xs := [] } := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨x, y⟩ := x; simp only [List.map_cons, strip, List.lookup_cons]; split; exacts [rfl, ih]

theorem Alike.put {s s' : Mid} (h : Alike s s') {j e e'} (he : strip (j, e) = strip (j, e')) :
    Alike (s.put j e) (s'.put j e') := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  have := congrArg (List.filter fun e : ℕ × Own Unit => decide (e.1 ≠ j)) h.2.2.1
  rw [List.filter_map, List.filter_map] at this
  simp only [Mid.put, List.map_cons, he]; exact congrArg _ this

/-- The calls that draw no inputs. -/
theorem twin (q : EQ M) {s s' : Mid} (h : Alike s s')
    (hq : ∀ k t xs, q = .inr (.cli (.start k t xs)) → ∀ i, s.f.held[k]?.join.bind s.f.owner = some i →
      K.okLens (xs.map List.length) = false) :
    Twin (fun o o' => o.1 = o'.1 ∧ Alike o.2 o'.2 ∧ o.2.hidden = s.hidden)
      (wrapH (mid (M := M) K false lim) q s) (wrapH (mid (M := M) K false lim) q s') := by
  have fd := h.find (S := S)
  have pt := @h.put
  have lk := fun j => (lookup_strip s.sessions j).symm.trans (h.2.2.1 ▸ lookup_strip s'.sessions j)
  obtain ⟨f, ks, ss, hd, ow, rd, m⟩ := s
  obtain ⟨_, _, ss', hd', ow', _, m'⟩ := s'
  obtain ⟨rfl, rfl, hs, rfl⟩ := id h
  rcases q with q | q
  · exact .bind _ fun _ => .pure ⟨rfl, h, rfl⟩
  rcases q with ⟨_, h⟩ | _ | _ | _ | ⟨i, t, req⟩ | _ | _ | _ | ⟨k, t, xs⟩ | ⟨j, resp⟩ <;>
    simp only [wrapH, mid, Bool.false_eq_true, if_false]
  · exact h.elim
  · exact .bind _ fun _ => .pure ⟨rfl, ⟨rfl, rfl, hs, rfl⟩, rfl⟩
  · split; exacts [.pure ⟨rfl, h, rfl⟩, .bind _ fun _ => .pure ⟨rfl, ⟨rfl, rfl, hs, rfl⟩, rfl⟩]
  · split; exacts [.pure ⟨rfl, h, rfl⟩, .bind _ fun _ => .pure ⟨rfl, h, rfl⟩]
  · split
    · exact .pure ⟨rfl, h, rfl⟩
    refine .bind _ ?_
    rintro ⟨l, _ | a⟩
    · exact .pure ⟨rfl, h, rfl⟩
    have := fd i t req
    revert this
    rcases Mid.find S ⟨f, ks, ss, hd, ow, rd, m⟩ i t req with _ | ⟨j, e⟩ <;>
      rcases Mid.find S ⟨f, ks, ss', hd', ow', rd, m'⟩ i t req with _ | ⟨j', e'⟩ <;> intro x
    · exact .pure ⟨rfl, ⟨rfl, rfl, hs, rfl⟩, rfl⟩
    · cases x
    · cases x
    obtain ⟨_, _, _, _, _, _, _, rp⟩ := e
    obtain ⟨_, _, _, _, _, _, _, _⟩ := e'
    cases x
    cases rp
    exacts [.pure ⟨rfl, ⟨rfl, rfl, (pt rfl).2.2.1, rfl⟩, rfl⟩, .pure ⟨rfl, ⟨rfl, rfl, hs, rfl⟩, rfl⟩]
  · split; exacts [.pure ⟨rfl, h, rfl⟩, .bind _ fun _ => .pure ⟨rfl, ⟨rfl, rfl, hs, rfl⟩, rfl⟩]
  · split; exacts [.pure ⟨rfl, h, rfl⟩, .bind _ fun _ => .pure ⟨rfl, ⟨rfl, rfl, hs, rfl⟩, rfl⟩]
  · refine .bind _ fun _ => ?_
    split <;> exact .bind _ fun _ => .pure ⟨rfl, ⟨rfl, rfl, hs, rfl⟩, rfl⟩
  · split
    · exact .bind _ fun _ => .pure ⟨rfl, ⟨rfl, rfl, hs, rfl⟩, rfl⟩
    rw [hq _ _ _ rfl _ ‹_›]
    exact .bind _ fun _ => .pure ⟨rfl, ⟨rfl, rfl, hs, rfl⟩, rfl⟩
  · split
    · exact .pure ⟨rfl, h, rfl⟩
    split
    · exact .pure ⟨rfl, h, rfl⟩
    rename_i e _ _
    refine .bind _ ?_
    have := lk j
    revert this
    dsimp only
    rintro x ⟨l, ys⟩
    revert x
    rcases List.lookup j ss with _ | ⟨i, _, _, _, _, _, _, rp⟩ <;>
      rcases List.lookup j ss' with _ | ⟨_, _, _, _, _, _, _, _⟩ <;> intro x <;> cases x <;> cases ys
    · exact .pure ⟨rfl, ⟨rfl, rfl, hs, rfl⟩, rfl⟩
    · exact .pure ⟨rfl, ⟨rfl, rfl, hs, rfl⟩, rfl⟩
    · exact .pure ⟨rfl, ⟨rfl, rfl, (pt rfl).2.2.1, rfl⟩, rfl⟩
    have fin : ∀ {a b : Mid}, Alike a b → a.hidden = hd →
        Alike ((e.inputs.take S.nOut).foldl (fun s x => s.touch (i, e.tag, x)) a)
          ((e.inputs.take S.nOut).foldl (fun s x => s.touch (i, e.tag, x)) b) ∧
        ((e.inputs.take S.nOut).foldl (fun s x => s.touch (i, e.tag, x)) a).hidden = hd := fun {a b} x y => by
      obtain ⟨a1, a2, a3, a4, a5, -⟩ := foldl_midTouch i e.tag (e.inputs.take S.nOut) a
      obtain ⟨b1, b2, b3, -, b5, -⟩ := foldl_midTouch i e.tag (e.inputs.take S.nOut) b
      exact ⟨⟨by rw [a1, b1, x.1], by rw [a2, b2, x.2.1], by rw [a3, b3, x.2.2.1], by rw [a5, b5, x.2.2.2]⟩,
        a4.trans y⟩
    cases rp <;> refine Twin.bind (values i e.tag (e.inputs.take S.nOut)) fun _ => Twin.pure ?_ <;>
      refine ⟨rfl, ?_⟩ <;> refine fin (a := Mid.put _ _ _) (b := Mid.put _ _ _) ?_ rfl <;>
      exact ⟨rfl, rfl, (pt rfl).2.2.1, rfl⟩

omit [Fintype O] [Nonempty O] in
theorem values_state (i t) (xs : List Bytes) (l : Below C τ) :
    ∀ o ∈ ((values (M := M) i t xs).run (below C (stepAt M H e t₀)) l).support, o.2 = l := by
  have one : ∀ x (l : Below C τ), ∀ o ∈ ((toS (M := M) (.value i t x)).run (below C (stepAt M H e t₀)) l).support,
      o.2 = l := fun x l o ho => by
    rw [toS, call, run_ask, below_call] at ho
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    simp only [both, Scheme.servers, Scheme.onKey, eval_map] at ha
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    split at hb
    · rw [eval_map] at hb
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb; rfl
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; rfl
  unfold values
  induction xs generalizing l with
  | nil => intro o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; rfl
  | cons x xs ih =>
    intro o ho
    simp only [List.mapM_cons, run_bind, run_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      pure_def, run_pure, PMF.mem_support_pure_iff] at ho
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := ho
    exact (ih _ b hb).trans (one x l a ha)

variable (h : Setting C L K reply setLens M cKey cLoad cBlind cEval cFin cVal)
include h

theorem reused_le {ε ε'} (he : EntropyCore S C ε ε') (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (dummyRun K C lim Z) (fun o => o.1.2.m.reused) ≤ qS * ((qS + qE : ℕ) * ε + ε') := by
  have hE : Z.Cost wE qE := Cost.mono_weight (by
    rintro (q | q); · rfl
    cases q <;> rfl) hZ.eval
  refine dummy_const (E := fun s => s.m.reused) h.avg fun H _ τ e t => ?_
  refine run_hazard (σ := Mid × Below C τ)
    (fun m s => s.1.f.sessions.length + s.1.f.answers.length + m ≤ qS + qE)
    (fun s => s.1.m.reused) (fun q m s hs _ o ho => .inr ?_) (fun q m s hs hb => ?_) (cost_wS hZ)
    ((cost_wS hZ).add hE) _ (by simp) (by simp)
  · have := (whole_frame ho).size; omega
  by_cases z : wS q = 0
  · exact (pr_eq_zero fun o ho => (whole_frame ho).reused z ▸ hb).le.trans zero_le
  obtain ⟨k, t', xs, rfl⟩ : ∃ k t xs, q = .inr (.cli (.start k t xs)) := by
    unfold wS at z; split at z; exacts [⟨_, _, _, rfl⟩, absurd rfl z]
  have bd : ∀ ys l, Pr ((toC (M := M) (.start k t' ys)).run (below C (stepAt M H e t)) l)
      (fun o => ∃ r ∈ o.1.2, S.reqId r ∈ (s.1.f.prefixes S.reqId).toFinset) ≤ (qS + qE : ℕ) * ε + ε' :=
    fun ys l => (start_le he ..).trans (by
      gcongr
      refine (List.toFinset_card_le _).trans ?_
      simp only [Fn.prefixes, List.length_append, List.length_map]; omega)
  have key : ∀ (ref r : Option Bytes), (s.1.m.reused || ref.any fun ref => r.any fun req =>
      !s.1.f.fresh S.reqId ref t' req) = true → ∃ a ∈ r, S.reqId a ∈ (s.1.f.prefixes S.reqId).toFinset := by
    rintro (_ | ref) (_ | r) <;> simp only [hb, Option.any] <;> simp
    exact fun x => Fn.mem_prefixes (r := ref) (t := t') (by simp [x])
  simp only [whole, compose, wrapH, mid, wS, Nat.cast_one, one_mul, Pr_map, Bool.false_eq_true, if_false]
  split
  · exact (pr_bind_pure (E := fun o : _ × Mid => o.2.m.reused) (fun r => .pure (key _ _)) _).trans (bd _ _)
  split
  · exact (pr_bind_pure (E := fun o : _ × Mid => o.2.m.reused) (fun r => .pure (key _ _)) _).trans (bd _ _)
  rw [run_bind]
  refine Pr_bind_le _ _ _ fun o _ => (pr_bind_pure (E := fun o : _ × Mid => o.2.m.reused)
    (E' := fun r : List Leak × Option Bytes => ∃ a ∈ r.2, S.reqId a ∈ (s.1.f.prefixes S.reqId).toFinset)
    (fun r => ?_) _).trans (bd _ _)
  split
  · exact .bind _ fun _ => .pure (key _ _)
  · exact .pure (key _ _)

theorem touched_le (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (dummyRun K C lim Z) (fun o => o.1.2.m.touched) ≤
      (qS * S.nOut * (qV + qF * S.nOut) : ℕ) / (Fintype.card O : ℝ≥0∞) := by
  have hR : Z.Cost (wR S.nOut) (qV + S.nOut * qF) := Cost.mono_weight (by
    rintro (q | q); · rfl
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [wR, Cli.wFinish])
    (hZ.value.add (hZ.finish.smul S.nOut))
  refine dummy_const (E := fun s => s.m.touched) h.avg fun H _ τ e t => ?_
  refine (Pr_mono _ fun o ho => run_inv (whole C K lim (stepAt M H e t)) (fun s =>
    s.1.m.touched → ∃ p ∈ s.1.hidden, p ∈ s.1.reads) (fun _ _ x _ y => (whole_frame y).touched x) Z _
    (by simp) o ho).trans ?_
  refine (meet_le (κ := S.nOut * (Fintype.card O : ℝ≥0∞)⁻¹) (fun s : Mid × Below C τ => s.1.hidden)
    (·.1.reads) (fun s s' => Alike s.1 s'.1 ∧ s.2 = s'.2) (fun _ _ x => x.1.2.2.2) ?_ (cost_wS hZ)
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩).trans (ex_le_of_le _ fun o ho => ?_)
  swap
  · have : ∀ {c : Comp (EQ M) _ α} {n}, c.Cost (wR S.nOut) n → ∀ s, ∀ o ∈ (c.run
        (whole C K lim (stepAt M H e t)) s).support, o.2.1.reads.length ≤ s.1.reads.length + n := by
      intro c n hc
      induction hc with
      | pure a n => intro s o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact le_self_add
      | sample p k n _ ih =>
        intro s o ho; obtain ⟨b, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho; exact ih b s o ho
      | query q k n _ ih =>
        intro s o ho; obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
        have := ih _ _ o ho; have := (whole_frame hb).reads; omega
    have : (o.2.1.reads.length : ℝ≥0∞) ≤ (qV + qF * S.nOut : ℕ) := by
      exact_mod_cast (this hR _ o ho).trans (by simp [mul_comm])
    rw [List.countP_nil, Nat.cast_zero, zero_add, div_eq_mul_inv, Nat.cast_mul, Nat.cast_mul]
    grw [this]; exact le_of_eq (by ring)
  rintro q ⟨s, l⟩ ⟨s', _⟩ ⟨a, rfl⟩
  by_cases hq : ∀ k t xs, q = .inr (.cli (.start k t xs)) → ∀ i, s.f.held[k]?.join.bind s.f.owner = some i →
      K.okLens (xs.map List.length) = false
  · refine ⟨PMF.pure [], fun _ => by simp [ex_pure], ?_⟩
    simp only [PMF.pure_map]
    intro f g hf fg
    simp only [whole, compose, ex_bind, ex_map, ex_pure]
    exact (twin q a hq).lift _ l _ _ (fun _ => hf _) fun _ _ x => fg _ _ ⟨x.1.1, ⟨x.1.2.1, x.2⟩, x.1.2.2⟩
  push Not at hq
  obtain ⟨k, t', xs, rfl, i, hi, ok⟩ := hq
  refine ⟨(nonces K S.nOut).map fun ys => ((ys.take S.nOut).map (i, t', ·)).reverse, fun l => ?_, ?_⟩
  · rw [ex_map]
    refine le_trans (ex_mono _ fun ys _ => ?_) ((nonces_count_le h.inj (i, t', ·) (fun _ _ x => by simpa using x)
      l S.nOut).trans (by simp [wS]))
    rw [List.countP_reverse, List.countP_map]
    exact Nat.cast_le.2 ((List.take_sublist ..).countP_le.trans
      (List.countP_mono_left fun _ _ x => by simpa using x))
  intro f g _ fg
  have hi' := a.1 ▸ hi
  simp only [whole, compose, wrapH, mid, hi, hi', Bool.false_eq_true, if_false, ex_map, ex_bind, run_bind,
    run_map, run_coin, add_zero, (by simpa using ok : K.okLens (xs.map List.length) = true), Bool.not_true]
  refine ex_redraw _ ((toC (M := M) (.start k t' xs)).run (below C (stepAt M H e t)) l) ?_
  rintro ys zs ⟨⟨lk, _ | req⟩, l'⟩ x hx y hy <;> refine fg _ (_, _) ?_
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hx
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨rfl, ⟨⟨by simp only [show s.f = s'.f from a.1], a.2⟩, rfl⟩, rfl⟩
  · simp only [run_bind, PMF.mem_support_bind_iff, pure_def, run_pure, PMF.mem_support_pure_iff] at hx hy
    obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨b', hb', rfl⟩ := hy
    have e1 : s.f = s'.f := a.1
    refine ⟨rfl, ⟨⟨by simp only [Mid.put, e1], a.2.1, ?_, a.2.2.2⟩,
      (values_state _ _ _ _ b hb).trans (values_state _ _ _ _ b' hb').symm⟩, rfl⟩
    rw [← e1]; exact (a.put rfl).2.2.1

end Final.Uc.Wrap
end Sylvanite
