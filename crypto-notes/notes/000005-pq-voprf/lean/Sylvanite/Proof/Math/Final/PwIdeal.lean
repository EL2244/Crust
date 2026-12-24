import Sylvanite.Proof.Math.Final.PwGuess
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Spec.Final.RedPassword
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-! Password guessing in the ideal world of any simulator. -/
open ENNReal
namespace Sylvanite.Final.PwGuess
open Model
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} {M : Model Q R}
  {M' : Model Q' R'} {out : PMF Bytes} {α β α' β' σ σ' : Type}

/-- A run of `c` is matched by a run of `c'` on the guessing oracles from the state `st`. -/
def RL (out : PMF Bytes) (Ψ : α → β → St → Prop) (c : M'.Prog α) (c' : M'.Adv J JR β) (st : St) : Prop :=
  ∀ m, Lift (fun o o' => o.2 = o'.2.1 ∧ Ψ o.1 o'.1 o'.2.2) 0 (c.run M'.step m)
    (c'.run (sumH M'.step (real out)) (m, st))

namespace RL
variable {Ψ : α → β → St → Prop} {Ψ' : α' → β' → St → Prop} {c : M'.Prog α} {c' : M'.Adv J JR β}
  {st : St}

theorem pure {a b} (h : Ψ a b st) : RL (M' := M') out Ψ (.pure a) (.pure b) st :=
  fun _ => Lift.pure ⟨rfl, h⟩

theorem mono {Φ : α → β → St → Prop} (h : RL out Ψ c c' st) (h' : ∀ a b s, Ψ a b s → Φ a b s) :
    RL out Φ c c' st := fun m => (h m).mono (fun _ _ x => ⟨x.1, h' _ _ _ x.2⟩) le_rfl

theorem bind {f : α → M'.Prog α'} {f' : β → M'.Adv J JR β'} (h : RL out Ψ c c' st)
    (hf : ∀ a b s, Ψ a b s → RL out Ψ' (f a) (f' b) s) : RL out Ψ' (c >>= f) (c' >>= f') st := by
  intro m
  rw [run_bind, run_bind]
  simpa using (h m).bind (δ := 0) fun a _ b _ x => by
    have := hf _ _ _ x.2 a.2
    rwa [x.1] at this ⊢

theorem map {u : α → α'} {v : β → β'} (h : RL out (fun a b s => Ψ' (u a) (v b) s) c c' st) :
    RL out Ψ' (u <$> c) (v <$> c') st := h.bind fun _ _ _ x => pure x

theorem map_left {Ψ' : α' → β → St → Prop} {u : α → α'}
    (h : RL out (fun a b s => Ψ' (u a) b s) c c' st) : RL out Ψ' (u <$> c) c' st := by
  have := map (Ψ' := Ψ') (u := u) (v := id) h
  rwa [show id <$> c' = c' from bind_pure' c'] at this

theorem base (q : M'.E ⊕ Q') (st) : RL (M' := M') out (fun a b s => a = b ∧ s = st) (ask q)
    (alone (ask q)) st := by
  intro m
  rw [alone_ask, run_ask, run_ask]
  simpa [PMF.map_id, sumH] using Lift.of_map (Φ := fun (o : _ × M'.σ) (o' : _ × M'.σ × St) =>
    o.2 = o'.2.1 ∧ o.1 = o'.1 ∧ o'.2.2 = st) (M'.step q m) id (fun o => (o.1, o.2, st)) (by simp)

/-- A coin toss on the left that one oracle call on the right makes. -/
theorem oracle {p : PMF α} {q : J} {Ψ : α → JR q → St → Prop}
    (h : Lift (fun a o => Ψ a o.1 o.2) 0 p (real out q st)) :
    RL (M' := M') out Ψ (coin p) (call q) st := by
  intro m
  rw [run_coin, call, run_ask]
  exact Lift.map_iff (h.mono (fun _ _ x => ⟨rfl, x⟩) le_rfl)

theorem sim {G : Type} {RG : G → Type} {h : ∀ q, σ → M'.Prog (RG q × σ)}
    {h' : ∀ q, σ' → M'.Adv J JR (RG q × σ')} (Φ : σ → σ' → St → Prop)
    (step : ∀ q s s' st, Φ s s' st →
      RL out (fun a b st => a.1 = b.1 ∧ Φ a.2 b.2 st) (h q s) (h' q s') st)
    (A : Comp G RG α) {s s' st} (hs : Φ s s' st) :
    RL out (fun a b st => a.1 = b.1 ∧ Φ a.2 b.2 st) (A.sim h s) (A.sim h' s') st := by
  induction A generalizing s s' st with
  | pure a => exact pure ⟨rfl, hs⟩
  | query q k ih =>
    refine (step q s s' st hs).bind ?_
    rintro ⟨a, _⟩ ⟨_, _⟩ _ ⟨rfl, x⟩; exact ih a x
  | sample p k ih => exact fun m => Lift.bind_same p fun b _ => ih b hs m

theorem sim' {G : Type} {RG : G → Type} {h : ∀ q, σ → M'.Prog (RG q × σ)}
    {h' : ∀ q, σ' → M'.Adv J JR (RG q × σ')} (Φ : σ → σ' → St → Prop)
    (step : ∀ q s s' st, Φ s s' st →
      RL out (fun a b st => a.1 = b.1 ∧ Φ a.2 b.2 st) (h q s) (h' q s') st)
    (A : Comp G RG α) {s s' st} (hs : Φ s s' st) {Ψ : α × σ → α × σ' → St → Prop}
    (e : ∀ a b st, a.1 = b.1 ∧ Φ a.2 b.2 st → Ψ a b st) : RL out Ψ (A.sim h s) (A.sim h' s') st :=
  (sim Φ step A hs).mono e
end RL

variable (S : Scheme Q R Leak) (Y : Simulator M M' Leak)

/-- `limited` with the random function as an oracle. The state is the list of points paid for. -/
noncomputable def limitedJ (b : Book) (p : Triple) (u : List Triple) :
    M'.Adv J JR (Option Bytes × List Triple) :=
  if p.1 ∈ b.corrupt ∨ p ∈ u then (fun y => (some y, u)) <$> call (RG := JR) (.fn p)
  else if (u.countP fun u => (u.1, u.2.1) = (p.1, p.2.1)) < b.cnt p.1 p.2.1 * S.nOut then
    (fun y => (some y, p :: u)) <$> call (RG := JR) (.fn p)
  else .pure (none, u)

noncomputable def simJ (b : Book) (q : (M.E ⊕ Q) ⊕ SimQ) (s : Y.σ × List Triple) :
    M'.Adv J JR (SumR (SumR M.RE R) (SimQ.Ans Leak) q × (Y.σ × List Triple)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> wrap (limitedJ S b) (Y.step q s.1) s.2

/-- Every point asked is of a corrupt key, paid for, handed out or tested, and the points paid for stay within
the counted requests. -/
structure Inv (b : Book) (u asked : List Triple) : Prop where
  asked : ∀ p ∈ asked, p.1 ∈ b.corrupt ∨ p ∈ u ∨ p ∈ b.given ++ b.tested
  paid : ∀ i t, (u.countP fun u => (u.1, u.2.1) = (i, t)) ≤ b.cnt i t * S.nOut

structure Le (b b' : Book) : Prop where
  corrupt : b.corrupt ⊆ b'.corrupt
  given : b.given ⊆ b'.given
  tested : b.tested ⊆ b'.tested
  cnt : ∀ i t, b.cnt i t ≤ b'.cnt i t

theorem Inv.mono {S : Scheme Q R Leak} {b b' u a} (h : Inv S b u a) (l : Le b b') : Inv S b' u a where
  asked p hp := (h.asked p hp).imp (l.corrupt ·) (·.imp_right fun c =>
    List.mem_append.2 ((List.mem_append.1 c).imp (l.given ·) (l.tested ·)))
  paid i t := (h.paid i t).trans (Nat.mul_le_mul_right _ (l.cnt i t))

theorem le_answer (b : Book) (r) : Le b (b.answer r) := by
  unfold Book.answer; split_ifs <;> constructor <;> simp

theorem le_note (b : Book) (q r) : Le b (S.note b q r) := by
  cases q <;> simp only [Scheme.note] <;> (try split_ifs) <;>
    first | exact le_answer _ _ | (constructor <;> simp)

/-- The books agree on what the ideal world reads. -/
structure Same (b b' : Book) : Prop where
  keys : b.keys = b'.keys
  corrupt : b.corrupt = b'.corrupt
  seen : b.seen = b'.seen
  cnt : b.cnt = b'.cnt

theorem Same.answer {b b'} (h : Same b b') (r) : Same (b.answer r) (b'.answer r) := by
  unfold Book.answer; rw [h.seen]; split_ifs
  · exact h
  · exact ⟨h.keys, h.corrupt, by simp, by simp [h.cnt]⟩

theorem Same.note {b b'} (h : Same b b') (q : Srv) (r) : Same (S.note b q r) (S.note b' q r) := by
  cases q <;> simp only [Scheme.note, h.keys] <;> (try split_ifs) <;>
    first | exact h | exact h.answer _ | (constructor <;> simp [h.corrupt, h.seen, h.cnt])

/-- The random function on both sides. `k` is the part of the state that only the victim changes. -/
structure FR (b : Book) (k : Option (Bytes × PMF Bytes) × List (ℕ × Bytes)) (f : Fn)
    (u : List Triple) (st : St) : Prop where
  used : f.used = u
  table : f.table = st.table
  inv : Inv S b u st.asked
  keep : (st.pw, st.stolen) = k

abbrev SR (b : Book) (k : Option (Bytes × PMF Bytes) × List (ℕ × Bytes)) (s : Y.σ × Fn) (s' : Y.σ × List Triple) (st : St) : Prop :=
  s.1 = s'.1 ∧ FR S b k s.2 s'.2 st

variable {S Y} {b b' b'' : Book} {k : Option (Bytes × PMF Bytes) × List (ℕ × Bytes)}
  {f : Fn} {u : List Triple} {st : St}

theorem FR.mono (h : FR S b k f u st) (l : Le b b') : FR S b' k f u st :=
  ⟨h.used, h.table, h.inv.mono l, h.keep⟩

theorem rand_RL (h : FR S b k f u st) (p : Triple)
    (hp : p.1 ∈ b.corrupt ∨ p ∈ u ∨ p ∈ b.given ++ b.tested) :
    RL (M' := M') S.out (fun a y st => a.1 = y ∧ FR S b k a.2 u st) (coin (S.rand p f))
      (call (RG := JR) (.fn p)) st := by
  refine RL.oracle ?_
  rw [Scheme.rand, real, h.table]
  refine Lift.of_map _ _ _ fun o _ => ⟨rfl, h.used, rfl, ⟨fun q hq => ?_, h.inv.paid⟩, h.keep⟩
  rcases List.mem_cons.1 hq with rfl | hq
  exacts [hp, h.inv.asked q hq]

theorem limited_RL (e : Same b b') (l : Le b' b'') (p) (h : FR S b'' k f u st) :
    RL (M' := M') S.out (fun a c st => a.1 = c.1 ∧ FR S b'' k a.2 c.2 st) (hon (S.limited b p f))
      (limitedJ S b' p u) st := by
  unfold Scheme.limited limitedJ
  rw [e.corrupt, e.cnt, h.used]
  split_ifs with c c'
  · rw [hon_map, hon_coin]
    exact ((rand_RL h p (c.imp (l.corrupt ·) .inl)).mono fun a y s x => ⟨congrArg _ x.1, x.2⟩).map
  · rw [hon_map, hon_coin]
    refine ((rand_RL (u := p :: u) (f := { f with used := p :: u }) ⟨rfl, h.table,
      ⟨fun q hq => (h.inv.asked q hq).imp_right (·.imp_left (List.mem_cons_of_mem _)), fun i t => ?_⟩,
      h.keep⟩ p (by simp)).mono fun a y s x => ⟨congrArg _ x.1, x.2⟩).map
    rw [List.countP_cons]
    split_ifs with d
    · obtain ⟨rfl, rfl⟩ : p.1 = i ∧ p.2.1 = t := by simpa using d
      exact le_trans c' (Nat.mul_le_mul_right _ (l.cnt _ _))
    · exact h.inv.paid i t
  · exact RL.pure ⟨rfl, rfl, h.table, h.inv, h.keep⟩

theorem sim_RL (e : Same b b') (l : Le b' b'') (q) {s s'} (h : SR S Y b'' k s s' st) :
    RL S.out (fun a c st => a.1 = c.1 ∧ SR S Y b'' k a.2 c.2 st) (S.simStep Y b q s)
      (simJ S Y b' q s') st := by
  unfold Scheme.simStep simJ
  rw [serve_eq_drive, drive, wrap_eq, h.1]
  refine RL.map ((RL.sim (FR S b'' k) ?_ _ h.2).mono ?_)
  · rintro (q | q) f u st h
    · exact ((RL.base q st).mono fun a c s x => ⟨x.1, x.2 ▸ h⟩).map
    · exact limited_RL e l q h
  · rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ _ ⟨⟨⟩, x⟩; exact ⟨rfl, rfl, x⟩

def randsJ (i : ℕ) (t : Bytes) : List Bytes → M'.Adv J JR (List Bytes)
  | [] => .pure []
  | x :: xs => call (RG := JR) (.fn (i, t, x)) >>= fun y => (y :: ·) <$> randsJ i t xs

theorem rands_RL (i t) (xs : List Bytes) (hx : ∀ x ∈ xs, (i, t, x) ∈ b.given) (h : FR S b k f u st) :
    RL (M' := M') S.out (fun a y st => a.1 = y ∧ FR S b k a.2 u st) (coin (S.rands i t xs f))
      (randsJ i t xs) st := by
  induction xs generalizing f st with
  | nil => exact fun m => by simpa [Scheme.rands, randsJ, PMF.pure_map] using Lift.pure ⟨rfl, rfl, h⟩
  | cons x xs ih =>
    have := (rand_RL (M' := M') h (i, t, x) (.inr (.inr (by simp [hx x])))).bind
      (Ψ' := fun a y st => a.1 = y ∧ FR S b k a.2 u st)
      (f := fun o => Prod.map (o.1 :: ·) id <$> coin (S.rands i t xs o.2))
      (f' := fun y => (y :: ·) <$> randsJ i t xs) fun a y s x' =>
        ((ih (fun x hx' => hx x (by simp [hx'])) x'.2).mono fun _ _ _ z =>
          ⟨by simp [x'.1, z.1], z.2⟩).map
    intro m
    simpa [Scheme.rands, randsJ, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      using this m

variable (S Y) in
noncomputable def callJ (b : Book) : ∀ q : Srv, Y.σ × List Triple →
    M'.Adv J JR (q.Ans Leak × (Y.σ × List Triple))
  | .key src, s => simJ S Y b (.inr (.key src)) s
  | .corrupt i, s => simJ S Y (S.note b (.corrupt i) none) (.inr (.corrupt i)) s
  | .upkeep i, s => simJ S Y b (.inr (.upkeep i)) s
  | .start i t xs, s => simJ S Y b (.inr (.start i t (xs.map List.length))) s
  | .finish j resp, s => simJ S Y b (.inr (.finish j resp)) s
  | .eval i t req, s => do
    let ((l, ok), s) ← simJ S Y b (.inr (.accept i t req)) s
    if !ok then pure ((l, none), s) else
    (fun o => ((l, some o.1), o.2)) <$>
      simJ S Y (b.answer (i, t, S.reqId req)) (.inr (.respond i t req)) s
  | .value i t x, s => do
    let ((l, ok), s) ← simJ S Y b (.inr (.permit i t x.length)) s
    if !ok then pure ((l, none), s) else
    (fun y => ((l, some y), s)) <$> call (RG := JR) (.fn (i, t, x))
  | .check i t x y, s => do
    let ((_, ok), s) ← simJ S Y b (.inr (.permit i t x.length)) s
    let y' ← call (RG := JR) (.fn (i, t, x))
    let v := ok && decide (y' = y)
    (fun o => ((o.1, v), o.2)) <$> simJ S Y b (.inr (.verdict i t x.length y.length v)) s
  | .session i t xs shown, s => do
    let ((l, req, resp, ok), s) ← simJ S Y b (.inr (.session i t (xs.map List.length))) s
    if !(ok && shown) then pure ((l, req, resp, none), s) else
    (fun y => ((l, req, resp, some y), s)) <$> randsJ i t xs

theorem Le.refl (b : Book) : Le b b := by constructor <;> simp

theorem call_RL (e : Same b b') (q) {s s'} (h : SR S Y b' k s s' st) :
    RL S.out (fun a c st => a.1 = c.1 ∧ SR S Y (S.note b' q a.1) k a.2 c.2 st) (S.idealCall Y b q s)
      (callJ S Y b' q s') st := by
  have up : ∀ {q' : (M.E ⊕ Q) ⊕ SimQ} {q : Srv} {g : _ → q.Ans Leak}, RL S.out (fun a c st => a.1 = c.1 ∧
      SR S Y (S.note b' q (g a.1)) k a.2 c.2 st) (S.simStep Y b q' s) (simJ S Y b' q' s') st :=
    (sim_RL e (.refl _) _ h).mono fun _ _ _ x => ⟨x.1, x.2.1, x.2.2.mono (le_note ..)⟩
  cases q with
  | key src => exact up (q := .key src) (q' := .inr (.key src)) (g := id)
  | upkeep i => exact up (q := .upkeep i) (q' := .inr (.upkeep i)) (g := id)
  | start i t xs => exact up (q := .start i t xs) (q' := .inr (.start ..)) (g := id)
  | finish j r => exact up (q := .finish j r) (q' := .inr (.finish ..)) (g := id)
  | corrupt i => exact sim_RL (e.note S (.corrupt i) none) (.refl _) (.inr (.corrupt i)) ⟨h.1, h.2.mono (le_note ..)⟩
  | eval i t req =>
    refine (sim_RL e (.refl _) _ h).bind ?_
    rintro ⟨⟨l, ok⟩, s⟩ ⟨_, s'⟩ st ⟨⟨⟩, h⟩
    cases ok
    · exact RL.pure ⟨rfl, h⟩
    · exact ((sim_RL (e.answer _) (.refl _) _ ⟨h.1, h.2.mono (le_answer ..)⟩).mono
        fun a c _ x => ⟨by rw [x.1], x.2⟩).map
  | value i t x =>
    refine (sim_RL e (.refl _) _ h).bind ?_
    rintro ⟨⟨l, ok⟩, s⟩ ⟨_, s'⟩ st ⟨⟨⟩, h⟩
    have h' := h.2.mono (le_note S b' (.value i t x) (l, none))
    cases ok
    · exact RL.pure ⟨rfl, h.1, h'⟩
    · exact ((rand_RL h' (i, t, x) (by simp [Scheme.note])).mono
        fun a c _ x => ⟨by rw [x.1], h.1, x.2⟩).map
  | check i t x y =>
    refine (sim_RL e (.refl _) _ h).bind ?_
    rintro ⟨⟨l, ok⟩, s⟩ ⟨_, s'⟩ st ⟨⟨⟩, h⟩
    have l' := le_note S b' (.check i t x y) (l, ok)
    refine (rand_RL (h.2.mono l') (i, t, x) (by simp [Scheme.note])).bind ?_
    rintro ⟨y', f⟩ _ st ⟨⟨⟩, h'⟩
    exact ((sim_RL e l' _ (s := (s.1, f)) ⟨h.1, h'⟩).mono fun a c _ x => ⟨by rw [x.1], x.2⟩).map
  | session i t xs shown =>
    refine (sim_RL e (.refl _) _ h).bind ?_
    rintro ⟨⟨l, req, resp, ok⟩, s⟩ ⟨_, s'⟩ st ⟨⟨⟩, h⟩
    have h' := h.2.mono (le_note S b' (.session i t xs shown) (l, req, resp, none))
    dsimp only
    split_ifs with c
    · exact RL.pure ⟨rfl, h.1, h'⟩
    · obtain rfl : shown = true := by revert c; cases shown <;> simp
      exact ((rands_RL i t xs (by simp +contextual [Scheme.note]) h').mono
        fun a c _ x => ⟨by rw [x.1], h.1, x.2⟩).map

/-- The victim's state without the password: its length, the book and the simulated client. -/
abbrev PS (X : S.ClientSim) := Option ℕ × Book × X.mute.Clients

variable (Y) (X : S.ClientSim)

/-- The game as a program over the guessing oracles. -/
noncomputable def playJ : ∀ q : (M.E ⊕ Q) ⊕ Pw, PS X × Y.σ × List Triple →
    M'.Adv J JR (SumR (SumR M.RE R) (Pw.Ans Leak) q × (PS X × Y.σ × List Triple))
  | .inl q, s => (fun o => (o.1, s.1, o.2)) <$> simJ S Y s.1.2.1 (.inl q) s.2
  | .inr (.srv q), s => (fun o => (o.1, (s.1.1, S.note s.1.2.1 q o.1, s.1.2.2), o.2)) <$>
      callJ S Y s.1.2.1 q s.2
  | .inr (.enrol D), s => if s.1.1.isSome then .pure ((), s) else
      (fun n => ((), (some n, s.1.2), s.2)) <$> call (RG := JR) (.enrol D)
  | .inr (.steal i t), s => s.1.1.elim (.pure (([], none), s)) fun n => do
      let ((l, ok), s') ← simJ S Y s.1.2.1 (.inr (.permit i t n)) s.2
      if !ok then pure ((l, none), s.1, s') else
      (fun y => ((l, some y), s.1, s')) <$> call (RG := JR) (.steal (i, t))
  | .inr (.watch i t), s => s.1.1.elim (.pure (([], none, none, none), s)) fun n =>
      let q := Srv.session i t (List.replicate S.nOut (List.replicate n 0)) false
      (fun o => (o.1, (s.1.1, S.note s.1.2.1 q o.1, s.1.2.2), o.2)) <$> callJ S Y s.1.2.1 q s.2
  | .inr (.start i t), s => s.1.1.elim (.pure (([], none), s)) fun n =>
      let q := Srv.start i t (List.replicate S.nOut (List.replicate n 0))
      (fun o => (o.1, (s.1.1, S.note s.1.2.1 q o.1, s.1.2.2), o.2)) <$> callJ S Y s.1.2.1 q s.2
  | .inr (.cli q), s => (fun o => (o.1.1, (s.1.1, s.1.2.1, o.1.2), o.2)) <$>
      (X.mute.pwClient (List.replicate (s.1.1.getD 0) 0) q s.1.2.2).sim
        (fun q => simJ S Y s.1.2.1 (.inl (.inr q))) s.2

structure PR (s : X.mute.Victim × Book × Y.σ × Fn) (s' : PS X × Y.σ × List Triple) (st : St) :
    Prop where
  pw : s.1.pw = st.pw
  len : s'.1.1 = st.pw.map (·.1.length)
  book : s.1.book = s'.1.2.1
  same : Same s.2.1 s'.1.2.1
  clients : s.1.clients = s'.1.2.2
  stolen : st.stolen ⊆ s.1.stolen
  sr : SR S Y s'.1.2.1 (st.pw, st.stolen) s.2.2 s'.2 st

theorem mute_note (b q r) : X.mute.note b q r = S.note b q r := by cases q <;> rfl

theorem mapmap {A : Type} {B : A → Type} {α β γ : Type} (f : β → γ) (g : α → β) (c : Comp A B α) :
    f <$> g <$> c = (fun a => f (g a)) <$> c := bind_assoc' ..
theorem mapbind {A : Type} {B : A → Type} {α β γ : Type} (f : β → γ) (k : α → Comp A B β)
    (c : Comp A B α) : f <$> (c >>= k) = c >>= fun a => f <$> k a := bind_assoc' ..

theorem call_ideal (q : Srv) (s) : (call (M := M) (RG := Srv.Ans Leak) q).sim (S.idealStep Y) s =
    (fun o => (o.1, S.note s.1 q o.1, o.2)) <$> S.idealCall Y s.1 q s.2 := sim_ask ..

theorem noted_ideal (q : Srv) (bk : Book) (s) :
    (X.mute.noted (M := M) q bk).sim (S.idealStep Y) s =
      (fun o => ((o.1, S.note bk q o.1), S.note s.1 q o.1, o.2)) <$> S.idealCall Y s.1 q s.2 := by
  simp only [Scheme.noted, sim_map, call_ideal, mute_note, mapmap]

theorem watch_blank (i t n) (x : Bytes) (bk : Book) (s) :
    (X.mute.noted (M := M) (.session i t (List.replicate n x) false) bk).sim (S.idealStep Y) s =
    (X.mute.noted (M := M) (.session i t (List.replicate n (List.replicate x.length 0)) false) bk).sim
      (S.idealStep Y) s := by
  rw [noted_ideal, noted_ideal]
  simp only [Scheme.idealCall, Scheme.note, Bool.and_false, Bool.not_false, if_true,
    Bool.false_eq_true, if_false]
  rw [List.map_replicate, List.map_replicate, List.length_replicate]

theorem start_blank (i t n) (x : Bytes) (bk : Book) (s) :
    (X.mute.noted (M := M) (.start i t (List.replicate n x)) bk).sim (S.idealStep Y) s =
    (X.mute.noted (M := M) (.start i t (List.replicate n (List.replicate x.length 0))) bk).sim
      (S.idealStep Y) s := by
  rw [noted_ideal, noted_ideal]
  simp only [Scheme.idealCall, Scheme.note]
  rw [List.map_replicate, List.map_replicate, List.length_replicate]

variable {Y X}

theorem PR.next {v : X.mute.Victim} {b s p s' st} (h : PR Y X (v, b, s) (p, s') st) {b₁ b₂ cl s₁ s₂ st'}
    (e : Same b₁ b₂) (h' : SR S Y b₂ (st.pw, st.stolen) s₁ s₂ st') :
    PR Y X ({ v with book := b₂, clients := cl }, b₁, s₁) ((p.1, b₂, cl), s₂) st' := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj h'.2.keep
  exact ⟨h.pw.trans e1.symm, by rw [e1]; exact h.len, rfl, e, rfl, by rw [e2]; exact h.stolen,
    h'.1, h'.2.used, h'.2.table, h'.2.inv, rfl⟩

theorem srv_RL {v : X.mute.Victim} {b s p s' st} (h : PR Y X (v, b, s) (p, s') st) (q : Srv) :
    RL S.out (fun a c st => a.1 = c.1 ∧ PR Y X a.2 c.2 st)
      ((fun o => (o.1, { v with book := S.note v.book q o.1 }, S.note b q o.1, o.2)) <$>
        S.idealCall Y b q s)
      ((fun o => (o.1, (p.1, S.note p.2.1 q o.1, p.2.2), o.2)) <$> callJ S Y p.2.1 q s') st := by
  refine ((call_RL h.same q h.sr).mono ?_).map
  rintro ⟨r, _⟩ ⟨_, _⟩ _ ⟨⟨⟩, x⟩
  have := h.next (cl := p.2.2) (h.same.note S q r) x
  refine ⟨rfl, ?_⟩
  rw [show v.book = p.2.1 from h.book, ← show v.clients = p.2.2 from h.clients] at *
  exact this

theorem play_RL (q s s' st) (h : PR Y X s s' st) :
    RL S.out (fun a c st => a.1 = c.1 ∧ PR Y X a.2 c.2 st)
      ((fun o => (o.1.1, o.1.2, o.2)) <$>
        (wrapH (Scheme.blankVictim X) q s.1).sim (S.idealStep Y) s.2) (playJ Y X q s') st := by
  obtain ⟨⟨pw, bk, stl, cl⟩, b, s⟩ := s
  obtain ⟨⟨n, bk', cl'⟩, s'⟩ := s'
  obtain rfl : bk = bk' := h.book
  obtain rfl : cl = cl' := h.clients
  obtain rfl : n = pw.map (·.1.length) := h.len.trans (by rw [← h.pw])
  have keep := fun {s₁ s₂ st'} => h.next (cl := cl) (s₁ := s₁) (s₂ := s₂) (st' := st') h.same
  rcases q with q | q | D | ⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | q
  · simp only [wrapH, alone_ask, sim_map, sim_ask, Scheme.idealStep, playJ, mapmap]
    exact ((sim_RL h.same (.refl _) _ h.sr).mono fun a c _ x => ⟨x.1, keep x.2⟩).map
  · have := srv_RL h q
    simp only [wrapH, Scheme.blankVictim, Scheme.victim, sim_map, noted_ideal, playJ, mapmap]
    exact this
  · simp only [wrapH, Scheme.blankVictim, Scheme.victim, playJ, Option.isSome_map]
    split_ifs with c
    · exact RL.pure ⟨trivial, h⟩
    · have e : st.pw = none := by rw [← h.pw]; simpa using c
      simp only [sim_map, sim_coin, mapmap]
      refine RL.map ((RL.oracle (q := .enrol D) (Ψ := fun x n st' => n = x.length ∧
        st' = { st with pw := some (x, D) }) ?_).mono ?_)
      · simp only [real, e]
        exact (Lift.of_map_eq rfl).mono (by rintro a _ rfl; exact ⟨rfl, rfl⟩) le_rfl
      · rintro x _ _ ⟨rfl, rfl⟩
        exact ⟨trivial, rfl, rfl, rfl, h.same, rfl, h.stolen, h.sr.1, h.sr.2.used,
          h.sr.2.table, h.sr.2.inv, rfl⟩
  · simp only [wrapH, Scheme.blankVictim, Scheme.victim, playJ]
    cases pw with
    | none => exact RL.pure ⟨rfl, h⟩
    | some x =>
      simp only [Option.elim, Option.map, sim_map, mapmap]
      erw [call_ideal]
      simp only [Scheme.idealCall, mapmap, mapbind]
      refine (sim_RL h.same (.refl _) _ h.sr).bind ?_
      rintro ⟨⟨l, ok⟩, s⟩ ⟨_, s'⟩ st' ⟨⟨⟩, x'⟩
      have h' := keep x'
      have sb : Same (S.note b (.value i t x.1) (l, none)) bk :=
        ⟨h.same.keys, h.same.corrupt, h.same.seen, h.same.cnt⟩
      cases ok
      · exact RL.pure ⟨rfl, h'.pw, h'.len, rfl, sb, rfl,
          fun _ hk => List.mem_insert_iff.2 (.inr (h'.stolen hk)), h'.sr⟩
      · have e' : st'.pw = some x := h'.pw.symm
        simp only [Bool.not_true, Bool.false_eq_true, if_false, mapmap]
        refine RL.map ((RL.oracle (q := .steal (i, t)) (Ψ := fun a y st'' => a.1 = y ∧
          a.2.used = s.2.used ∧
          st'' = { st' with table := a.2.table, stolen := (i, t) :: st'.stolen }) ?_).mono ?_)
        · simp only [real, e', Scheme.rand, show s.2.table = _ from h'.sr.2.table]
          exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
        · rintro a _ _ ⟨rfl, u, rfl⟩
          refine ⟨rfl, e'.symm, h'.len, rfl, sb, rfl, ?_, h'.sr.1,
            u.trans h'.sr.2.used, rfl, h'.sr.2.inv, rfl⟩
          intro k hk
          rcases List.mem_cons.1 hk with rfl | hk
          exacts [List.mem_insert_self, List.mem_insert_iff.2 (.inr (h'.stolen hk))]
  · simp only [wrapH, Scheme.blankVictim, Scheme.victim, playJ]
    cases pw with
    | none => exact RL.pure ⟨rfl, h⟩
    | some x =>
      have := srv_RL h (.session i t (List.replicate S.nOut (List.replicate x.1.length 0)) false)
      simp only [Option.elim, Option.map, sim_map, mapmap]
      erw [watch_blank, noted_ideal, mapmap]
      exact this
  · simp only [wrapH, Scheme.blankVictim, Scheme.victim, playJ]
    cases pw with
    | none => exact RL.pure ⟨rfl, h⟩
    | some x =>
      have := srv_RL h (.start i t (List.replicate S.nOut (List.replicate x.1.length 0)))
      simp only [Option.elim, Option.map, sim_map, mapmap]
      erw [start_blank, noted_ideal, mapmap]
      exact this
  · have e : pw.elim 0 (·.1.length) = (pw.map (·.1.length)).getD 0 := by cases pw <;> rfl
    simp only [wrapH, Scheme.blankVictim, playJ, e, sim_map, alone, hon, sim_subst, sim_ask, mapmap]
    refine RL.map (RL.sim' (fun (s₁ : Book × Y.σ × Fn) s₂ st' => s₁.1 = b ∧
      SR S Y bk (st.pw, st.stolen) s₁.2 s₂ st') ?_ _ ⟨rfl, h.sr⟩ ?_)
    · rintro q ⟨_, s₁⟩ s₂ st' ⟨rfl, x⟩
      exact ((sim_RL h.same (.refl _) (.inl (.inr q)) x).mono fun _ _ _ y => ⟨y.1, rfl, y.2⟩).map_left
    · rintro ⟨⟨r, cl⟩, _, s₁⟩ ⟨_, s₂⟩ st' ⟨⟨⟩, ⟨⟩, x⟩
      exact ⟨rfl, h.next (cl := cl) h.same x⟩

theorem card_tried_le {b u asked} (h : Inv S b u asked) (l : List (ℕ × Bytes))
    (hc : ∀ k ∈ l, k.1 ∉ b.corrupt) : (tried asked l).card ≤ S.guesses b l := by
  induction l with
  | nil => simp [tried]
  | cons k l ih =>
    have sub : tried asked (k :: l) ⊆ (((u ++ (b.given ++ b.tested)).filter
        fun r => (r.1, r.2.1) = k).map (·.2.2)).toFinset ∪ tried asked l := by
      intro x hx
      obtain ⟨k', hk, ha⟩ := mem_tried.1 hx
      rcases List.mem_cons.1 hk with rfl | hk
      · refine Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_filter.2
          ⟨List.mem_append.2 ((h.asked _ ha).resolve_left (hc k' (by simp))), by simp⟩, rfl⟩))
      · exact Finset.mem_union_right _ (mem_tried.2 ⟨k', hk, ha⟩)
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
    have := ih fun k hk => hc k (by simp [hk])
    have h2 := h.paid k.1 k.2
    refine (Nat.add_le_add (List.toFinset_card_le _) this).trans ?_
    rw [List.length_map, ← List.countP_eq_length_filter, List.countP_append]
    simp only [Scheme.guesses, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_right (Nat.add_le_add_right h2 _) _

end Sylvanite.Final.PwGuess

namespace Sylvanite.Final.Scheme
open Model PwGuess
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} {M : Model Q R}
  {M' : Model Q' R'} {S : Scheme Q R Leak}

/-- **In the ideal world of any simulator the password can only be guessed.** -/
theorem ideal_pwPrf_le (Y : Simulator M M' Leak) (X : S.ClientSim) (g : ℕ) (p : ℝ≥0∞)
    (A : M.Adv Pw (Pw.Ans Leak) Bytes) : S.ideal Y (pwPrf X g p A) true ≤ p := by
  have h := RL.sim (out := S.out) (PR Y X) play_RL A (s := ({}, {}, Y.init, {}))
    (s' := ((none, {}, {}), Y.init, [])) (st := {})
    ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, by simp, rfl, rfl, rfl, ⟨by simp, by simp⟩, rfl⟩
  rw [← pr_true_eq, ideal, pwPrf, wrap_eq, sim_map, sim_sim, run_def, pr_bind_ex]
  refine ex_le_of_le _ fun m _ => ?_
  simp only [run_map, PMF.map_comp, Privacy.Pr_map, Function.comp_def]
  refine ((h m).pr_le ?_).trans ((add_zero _).trans_le (guess_le S.out g p M'.step _ m))
  rintro o o' ⟨-, e, x⟩ w
  simp only [named, decide_eq_true_eq] at w
  obtain ⟨⟨D, e', hD⟩, hg, hc⟩ := w
  refine ⟨D, by rw [← x.pw, ← e]; exact e', hD, ?_⟩
  rw [x.book] at hg hc
  exact (Finset.card_le_card (tried_mono (List.Subset.refl _) x.stolen)).trans
    ((card_tried_le x.sr.2.inv _ hc).trans hg)

end Sylvanite.Final.Scheme
