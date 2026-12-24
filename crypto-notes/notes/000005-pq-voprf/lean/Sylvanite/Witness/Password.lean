import Sylvanite.Witness.Poprf
import Sylvanite.Spec.Final.Password
/-!
The password game can be won. An attacker that runs the honest client tests `nOut` passwords per
answer, so the bound is met up to its last guess; and if Blind tosses no coins, one watched session
gives the password away with no guess at all.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Witness
open Sylvanite.Comp hiding pure
open Privacy Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem onKey_congr {f g : S.SK → Bytes → Comp Q R Bool}
    (h : ∀ sk pk L, out (unif R) (f sk pk) L = out (unif R) (g sk pk) L) :
    onKey S f = onKey S g := by
  unfold onKey
  rw [out_congr]
  rintro ⟨l, _ | k⟩ L
  exacts [rfl, h ..]

theorem onKey_coin {α : Type} (D : PMF α) (f : S.SK → Bytes → α → Comp Q R Bool) :
    (onKey S fun sk pk => coin D >>= f sk pk) = Ex D fun a => onKey S fun sk pk => f sk pk a := by
  unfold onKey
  rw [out_congr (g := fun k => coin D >>= fun a => k.2.elim (pure false) fun k => f k.1 k.2 a),
    out_comm, coin_bind, out_sample, PMF.bind_apply, Ex]
  rintro ⟨l, _ | k⟩ L
  exacts [(out_drop ..).symm, rfl]

/-! ### The honest client as an attacker -/

/-- One session of the attacker's own, on the inputs `xs`: the inputs with their outputs. -/
def own (pk ref t : Bytes) (xs : List Bytes) : M.Adv Pw (Pw.Ans Leak) (List (Bytes × Bytes)) := do
  let some ck := (← alone (hon (S.validate pk (some ref)))).2 | pure []
  let some (req, st) := (← alone (hon (S.blind ck t xs))).2 | pure []
  let some resp := (← call (RG := Pw.Ans Leak) (.srv (.eval 0 t req))).2 | pure []
  (fun o => xs.zip (o.1.2.getD [])) <$> alone (hon (S.finalize st resp))

def ownAll (pk ref t : Bytes) : List (List Bytes) → M.Adv Pw (Pw.Ans Leak) (List (Bytes × Bytes))
  | [] => pure []
  | xs :: l => do let a ← own S pk ref t xs; (a ++ ·) <$> ownAll pk ref t l

/-- Steals the output, evaluates the candidates `l`, and names the one that matches. -/
def guesser (D : PMF Bytes) (t : Bytes) (l : List (List Bytes)) : M.Adv Pw (Pw.Ans Leak) Bytes := do
  let k ← call (RG := Pw.Ans Leak) (.srv (.key none))
  let some k := k.2 | pure []
  call (RG := Pw.Ans Leak) (.enrol D)
  let y ← call (RG := Pw.Ans Leak) (.steal 0 t)
  (pick [] · (y.2.getD [])) <$> ownAll S k.1 k.2 t l

/-- Honest sessions on the vectors `l`: the inputs with their outputs. -/
def sessions (sk : S.SK) (pk t : Bytes) : List (List Bytes) → Comp Q R (List (Bytes × Bytes))
  | [] => pure []
  | xs :: l => do
    let r ← S.session sk pk t xs
    (xs.zip (r.2.2.2.getD []) ++ ·) <$> sessions sk pk t l

/-- At most `n` answers, and nothing else. -/
def Only (t : Bytes) (n : ℕ) (b : Book) : Prop :=
  b.corrupt = [] ∧ b.given = [] ∧ b.tested = [] ∧ b.cnt 0 t ≤ n

theorem Only.answer {t n b} (h : Only t n b) (r) : Only t (n + 1) (b.answer r) := by
  unfold Book.answer
  split_ifs
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans n.le_succ⟩
  · refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    have := h.2.2.2
    dsimp only; split_ifs <;> omega

/-- The attacker's sessions are honest sessions that add one answer each to the book. -/
theorem out_ownAll (sk pk t) (l : List (List Bytes)) (s : S.Victim) {n} (hs : Only t n s.book)
    {k : List (Bytes × Bytes) → Comp Q R Bool}
    {k' : (List (Bytes × Bytes) × S.Victim) × S.Servers → Comp Q R Bool}
    (h : ∀ a b L, Only t (n + l.length) b → out (unif R) (k a) L
      = out (unif R) (k' ((a, { s with book := b }), { keys := [some (sk, pk)] })) L) (L) :
    out (unif R) (sessions S sk pk t l >>= k) L = out (unif R) (down (serve S.servers
      (wrap S.victim (ownAll S pk (S.ref sk) t l) s) { keys := [some (sk, pk)] }) >>= k') L := by
  induction l generalizing s n k k' L with
  | nil => exact h [] s.book L hs
  | cons xs l ih =>
    have step : ∀ (a : List (Bytes × Bytes)) b L, Only t (n + 1) b →
        out (unif R) (sessions S sk pk t l >>= fun r => k (a ++ r)) L
        = out (unif R) (down (serve S.servers (wrap S.victim (ownAll S pk (S.ref sk) t l)
          { s with book := b }) { keys := [some (sk, pk)] }) >>= fun o =>
            k' ((a ++ o.1.1, o.1.2), o.2)) L := fun a b L hb => by
      refine ih { s with book := b } hb (fun a' b' L hb' => ?_) L
      exact h _ b' L (by simpa [add_assoc, add_comm 1] using hb')
    have hs' : Only t (n + 1) s.book := ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.trans n.le_succ⟩
    simp only [sessions, session, request, ownAll, own, bind_assoc, bind_map_left, wrap_bind, wrap_alone,
      serve_bind, serve_alone, serve_map, wrap_map, down_bind, down_map, down_hon]
    refine out_congr _ _ (fun ⟨_, ck⟩ L => ?_) L
    rcases ck with _ | ck
    · simpa using step [] _ L hs'
    simp only [bind_assoc, bind_map_left, wrap_bind, wrap_alone, serve_bind, serve_alone, serve_map,
      down_bind, down_map, down_hon]
    refine out_congr _ _ (fun ⟨_, o⟩ L => ?_) L
    rcases o with _ | ⟨req, st⟩
    · simpa using step [] _ L hs'
    simp only [bind_assoc, bind_map_left, wrap_bind, wrap_call, victim, noted, serve_bind,
      serve_call, serve_map, servers, Scheme.onKey, List.getElem?_cons_zero, down_bind, down_map,
      down_hon]
    refine out_congr _ _ (fun ⟨_, r⟩ L => ?_) L
    rcases r with _ | r
    · simpa [note] using step [] _ L hs'
    simp only [bind_assoc, bind_map_left, wrap_bind, wrap_map, wrap_alone, serve_bind, serve_alone,
      serve_map, down_bind, down_map, down_hon]
    refine out_congr _ _ (fun ⟨⟨_, o⟩, _⟩ L => ?_) L
    simpa [note] using step (xs.zip (o.getD [])) _ L (hs.answer _)

/-- The values of Evaluate. -/
def values (sk : S.SK) (t : Bytes) : List Bytes → Comp Q R (List (Option Bytes))
  | [] => pure []
  | x :: l => do let y ← S.evaluate sk t x; (y.2 :: ·) <$> values sk t l

theorem mem_values {H : ∀ q, R q} {sk t} (v : Bytes → Leak × Option Bytes)
    (h : ∀ x, (S.evaluate sk t x).eval H = PMF.pure (v x)) (l : List Bytes) :
    (values S sk t l).eval H = PMF.pure (l.map fun x => (v x).2) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [values, h, ih, PMF.pure_map]

open Classical in
/-- **The guessing bound is met.** With `l.length` answers the attacker finds the password whenever
it is among the candidates `l` and its sessions return the values of Evaluate, all different. -/
theorem guesser_wins {D : PMF Bytes} {t : Bytes} {l : List (List Bytes)} {p : ℝ≥0∞}
    (hD : Guessable D (l.length * S.nOut + 1) p)
    (hS : ∀ H sk x, ∃ y, (S.evaluate sk t x).eval H = PMF.pure y) :
    Pr D (· ∈ l.flatten) * onKey S (fun sk pk => (fun o => decide (o.1.map Prod.fst = l.flatten ∧
        o.1.map (some ·.2) = o.2 ∧ o.2.Nodup)) <$> do
          let ps ← sessions S sk pk t l
          (ps, ·) <$> values S sk t l.flatten)
      ≤ S.pwAdv (M := rom Q R) (l.length * S.nOut) p (guesser S D t l) := by
  let f : S.SK → Bytes → Bytes → Comp Q R Bool := fun sk pk x => S.evaluate sk t x >>= fun y =>
    sessions S sk pk t l >>= fun ps => pure (decide (x = pick [] ps (y.2.getD [])))
  refine le_trans (b := onKey S fun sk pk => coin D >>= f sk pk) ?_ ?_
  · rw [onKey_coin]
    refine pr_mul_le_ex D fun x hx => (onKey_le S _ _ (fun sk pk o => S.evaluate sk t x >>=
      fun y => pure (decide (x = pick [] o.1 (y.2.getD [])))) ?_).trans_eq
      (onKey_congr S fun sk pk L => ?_)
    swap
    · simp only [f, bind_assoc, bind_map_left]
      rw [out_comm _ (S.evaluate sk t x)]
      refine out_congr _ _ (fun ps L => ?_) L
      exact out_drop (unif R) _ (S.evaluate sk t x >>= fun y =>
        pure (decide (x = pick [] ps (y.2.getD [])))) L
    intro H sk pk hk ⟨ps, ys⟩ hps he b hb
    choose v hv using hS H sk
    simp only [eval_bind, eval_map, mem_values S v hv, PMF.pure_map, hv, PMF.pure_bind,
      PMF.mem_support_bind_iff, pure_def, eval_pure, PMF.mem_support_pure_iff, decide_eq_true_eq,
      Prod.mk.injEq] at hb he hps
    obtain ⟨_, -, -, rfl⟩ := hps
    obtain ⟨h1, h2, h3⟩ := he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (h1 ▸ hx)
    rw [← h2] at h3
    rw [← h1, List.map_map] at h2
    have e : some a.2 = (v a.1).2 := List.map_inj_left.1 h2 a ha
    have n : (ps.map Prod.snd).Nodup := .of_map some (by rw [List.map_map]; exact h3)
    rw [hb, ← e, Option.getD_some, pick_eq _ n ha]
    simp
  rw [pwAdv, pw, guesser, wrap_bind, wrap_call, victim, noted, Functor.map_map, bind_assoc,
    bind_map_left]
  refine onKey_le_real S fun _ sk pk L => le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
  simp only [f, bind_assoc, bind_map_left, wrap_bind, wrap_call, wrap_map, victim, Option.isSome,
    Bool.false_eq_true, if_false, serve_bind, serve_call, serve_map, serve_coin, servers, Scheme.onKey, Option.elim,
    List.getElem?_cons_zero, down_bind, down_map, down_hon, down_coin, map_bind]
  refine out_congr _ _ (fun x L => out_congr _ _ (fun y L => ?_) L) L
  refine out_ownAll S sk pk t l _ (n := 0) ⟨rfl, rfl, rfl, le_rfl⟩ (fun a b L hb => ?_) L
  have := Nat.mul_le_mul_right S.nOut hb.2.2.2
  rw [zero_add] at this
  simp [guesses, hb.1, hb.2.1, hb.2.2.1, this, hD, map_def]

/-! ### Blind without coins -/

/-- The request that a client makes for the password `x`. -/
def req (pk ref t x : Bytes) : Comp Q R (Option Bytes) := do
  let some ck := (← S.validate pk (some ref)).2 | pure none
  (·.2.map Prod.fst) <$> S.blind ck t (List.replicate S.nOut x)

def requests (pk ref t : Bytes) : List Bytes → Comp Q R (List (Bytes × Option Bytes))
  | [] => pure []
  | x :: l => do let r ← req S pk ref t x; ((x, r) :: ·) <$> requests pk ref t l

/-- Watches one session and names the candidate whose request it saw. -/
def watcher (D : PMF Bytes) (t : Bytes) (l : List Bytes) : M.Adv Pw (Pw.Ans Leak) Bytes := do
  let k ← call (RG := Pw.Ans Leak) (.srv (.key none))
  let some k := k.2 | pure []
  call (RG := Pw.Ans Leak) (.enrol D)
  let r ← call (RG := Pw.Ans Leak) (.watch 0 t)
  (pick [] · r.2.1) <$> alone (hon (requests S k.1 k.2 t l))

theorem mem_requests {H : ∀ q, R q} {pk ref t} (l) :
    ∀ ps ∈ ((requests S pk ref t l).eval H).support,
      ps.map Prod.fst = l ∧ ∀ a ∈ ps, a.2 ∈ ((req S pk ref t a.1).eval H).support := by
  induction l with
  | nil => intro ps hps; simp [requests] at hps; simp [hps]
  | cons x l ih =>
    intro ps hps
    simp only [requests, eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.support_map] at hps
    obtain ⟨r, hr, ps', h', rfl⟩ := hps
    exact ⟨by simp [(ih _ h').1], List.forall_mem_cons.2 ⟨hr, (ih _ h').2⟩⟩

theorem session_request {H : ∀ q, R q} {sk pk t x} :
    ∀ r ∈ ((S.session sk pk t (List.replicate S.nOut x)).eval H).support,
      r.2.1 ∈ ((req S pk (S.ref sk) t x).eval H).support := by
  intro r hr
  simp only [session, request, req, bind_assoc, eval_bind, PMF.mem_support_bind_iff] at hr ⊢
  obtain ⟨⟨_, _ | ck⟩, h1, hr⟩ := hr
  · exact ⟨_, h1, by simp at hr; simp [hr]⟩
  refine ⟨_, h1, ?_⟩
  simp only [eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.support_map] at hr ⊢
  obtain ⟨_, ⟨⟨_, _ | ⟨req, st⟩⟩, h2, rfl⟩, hr⟩ := hr
  · exact ⟨_, h2, by simp at hr; simp [hr]⟩
  refine ⟨_, h2, ?_⟩
  simp only [eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨_, _ | resp⟩, -, hr⟩ := hr
  · simp at hr; simp [hr]
  simp only [eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨⟨_, _⟩, _⟩, -, hr⟩ := hr
  simp at hr; simp [hr]

open Classical in
/-- **If Blind tosses no coins, a watched session reveals the password** to an attacker that makes
no guess, whenever the candidates' requests differ. -/
theorem watcher_wins {D : PMF Bytes} {t : Bytes} {l : List Bytes} {p : ℝ≥0∞} (hD : Guessable D 1 p)
    (hv : ∀ H pk ref, ∃ o, (S.validate pk ref).eval H = PMF.pure o)
    (hb : ∀ ck t xs, (S.blind ck t xs).Det) :
    Pr D (· ∈ l) * onKey S (fun sk pk => (fun ps => decide (ps.map Prod.snd).Nodup) <$>
        requests S pk (S.ref sk) t l)
      ≤ S.pwAdv (M := rom Q R) 0 p (watcher S D t l) := by
  let f : S.SK → Bytes → Bytes → Comp Q R Bool := fun sk pk x =>
    S.session sk pk t (List.replicate S.nOut x) >>= fun r =>
    requests S pk (S.ref sk) t l >>= fun ps => pure (decide (x = pick [] ps r.2.1))
  refine le_trans (b := onKey S fun sk pk => coin D >>= f sk pk) ?_ ?_
  · rw [onKey_coin]
    refine pr_mul_le_ex D fun x hx => (onKey_le S _ _ (fun sk pk ps =>
      S.session sk pk t (List.replicate S.nOut x) >>=
      fun r => pure (decide (x = pick [] ps r.2.1))) ?_).trans_eq
      (onKey_congr S fun sk pk L => out_comm ..)
    intro H sk pk _ ps hps he b hb'
    simp only [eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure, PMF.mem_support_pure_iff,
      decide_eq_true_eq] at hb' he
    obtain ⟨r, hr, rfl⟩ := hb'
    obtain ⟨e, h⟩ := mem_requests S l ps hps
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (e ▸ hx)
    obtain ⟨v, hv⟩ : ∃ v, (req S pk (S.ref sk) t a.1).eval H = PMF.pure v := by
      obtain ⟨o, ho⟩ := hv H pk (some (S.ref sk))
      rw [req, eval_bind, ho, PMF.pure_bind]
      split
      exacts [((hb ..).map _).eval_pure H, ⟨_, rfl⟩]
    have h1 := session_request S r hr
    have h2 := h a ha
    rw [hv, PMF.mem_support_pure_iff] at h1 h2
    rw [h1, ← h2, pick_eq _ he ha]
    simp
  rw [pwAdv, pw, watcher, wrap_bind, wrap_call, victim, noted, Functor.map_map, bind_assoc,
    bind_map_left]
  refine onKey_le_real S fun _ sk pk L => le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
  simp only [f, bind_assoc, bind_map_left, wrap_bind, wrap_call, wrap_map, wrap_alone, victim,
    noted, Option.isSome, Bool.false_eq_true, if_false, serve_bind, serve_call, serve_map, serve_coin,
    serve_alone, servers, Scheme.onKey, Option.elim, List.getElem?_cons_zero, down_bind, down_map,
    down_hon, down_coin, map_bind]
  refine out_congr _ _ (fun x L => out_congr _ _ (fun r L => out_congr _ _ (fun ps L => ?_) L) L) L
  simp [guesses, hD, map_def]

/-- The program with every coin fixed at one of its possible values. -/
noncomputable def stuck {α} : Comp Q R α → Comp Q R α
  | .pure a => .pure a
  | .query q k => .query q fun r => stuck (k r)
  | .sample p k => stuck (k p.support_nonempty.some)

theorem stuck_det {α} (c : Comp Q R α) : (stuck c).Det := by
  induction c with
  | pure a => exact .pure _
  | query q k ih => exact .query _ _ ih
  | sample p k ih => exact ih _

/-- The client's generator returns a constant. -/
noncomputable def stuckRnd : Scheme Q R Leak :=
  { S with blind := fun ck t xs => stuck (S.blind ck t xs) }

open Classical in
/-- **A client with a stuck generator loses its password** to one watched session. -/
theorem stuckRnd_broken {D : PMF Bytes} {t : Bytes} {l : List Bytes} {p : ℝ≥0∞}
    (hD : Guessable D 1 p) (hv : ∀ H pk ref, ∃ o, (S.validate pk ref).eval H = PMF.pure o) :
    Pr D (· ∈ l) * onKey S (fun sk pk => (fun ps => decide (ps.map Prod.snd).Nodup) <$>
        requests (stuckRnd S) pk (S.ref sk) t l)
      ≤ (stuckRnd S).pwAdv (M := rom Q R) 0 p (watcher (stuckRnd S) D t l) :=
  watcher_wins (stuckRnd S) hD hv fun _ _ _ => stuck_det _

end Sylvanite.Witness
