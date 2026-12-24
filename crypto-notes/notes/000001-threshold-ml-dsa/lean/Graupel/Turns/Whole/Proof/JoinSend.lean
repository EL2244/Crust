import Graupel.Turns.Whole.Proof.JoinCommit
/-! Graupel with tokens, from ideal pads to stored shares: padded messages and the opening of w. -/
open Common Common.Hop Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Up.Tokens
open Finset
variable {E : Sign.Engine} {S : Setup E}
def cells (S : Setup E) (x : Moment) (u : Use) : List Draws := (List.ofFn fun b => (x.who (S.hon x.set b), x.τ.2, u)).reverse
theorem mem_cells {M : Moment} {o : Use} {c : Draws} (m : c ∈ cells S M o) : ∃ k ∈ M.set \ S.bad, c = (M.who k, M.τ.2, o) := by
  obtain ⟨b, e⟩ := (List.mem_ofFn' ..).1 (List.mem_reverse.1 m)
  exact ⟨_, orderEmbOfFin_mem _ rfl b, e.symm⟩
end Graupel.Proof.Up.Tokens
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Ground
export Graupel.Proof.Up.Tokens (cells mem_cells)
end Graupel.Proof.Two.Whole.Wide.Tokens.Ground
namespace Graupel.Proof.Two.Whole.Wide.Tokens
open Classical Finset Function Common Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps Yields)
open Graupel (Streams)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters)
open Graupel.Turns (Token)
open Graupel.Turns.Whole (drop)
open scoped ENNReal
variable {E : Engine} {S : Up.Setup E} {C : Caps} {G : Ground C S} {w : World C S} {st : Stem} {c : Dig}
  {h : Handle (seals C E)} {δ β : Type} {a : At S} {x : Input S}

def World.send (w : World C S) (x : Input S) (a : At S) (u v : Pads) : World C S :=
  { w with sent := (w.note x a u).sent, asked := x :: w.asked
           memo := update w.memo x (update (w.memo x) a.party (some (u - v))) }
def World.Due (w : World C S) (R : Rosters S) (x : Input S) (j : Graupel.Party) : Prop :=
  j ∈ x.hon R ∧ w.memo x j = none ∧ ∀ k, (w.memo x k).isSome ↔ (w.sent x k).isSome
def World.last (w : World C S) (R : Rosters S) (x : Input S) (j : Graupel.Party) (v : Pads) : Pads :=
  v + -∑ k ∈ (x.hon R).erase j, (w.memo x k).getD 0
namespace Ground
theorem val_padded (d : w.Due G.R x a.party) (v : Pads) (F) : Hop.val G.PL F (a.padded G.N Middle.pad x v) (w.asked, w.memo) =
    avg (if w.Last G.R x a.party then .pure (w.last G.R x a.party v) else unif Pads) fun u =>
      F (u + a.toward (x.name G.N)) ((w.send x a u v).asked, (w.send x a u v).memo) := by
  rw [At.padded, val_map, val_pad _ _ _ d.1, Up.Pad.next, d.2.1]
  simp only [Option.elim, d.2.2]
  unfold Late.Last; split_ifs
  · simp only [avg_pure, World.send, World.last]; congr 5; abel
  · refine (avg_shift (-v) _).trans ?_
    refine congrArg _ (funext fun u => ?_)
    simp only [World.send]; congr 5 <;> abel
theorem yields_draw (c : Draws) (F : δ → _ → ℝ≥0∞) (s) : Yields (Hop.val G.PL F · s) (Middle.draw c) (G.draws c) := yields_side G.g _ _ F s
theorem yields_noise (m : ℕ) (k : SmudgeStep) {n} (v : Graupel.Party → Fin n → ZQ) (F : δ → _ → ℝ≥0∞) (s) :
    Yields (Hop.val G.PL F · s) (a.noise Middle.draw m k v) (G.noise a m k v) := (yields_draw _ F s).map _
theorem val_noise (m : ℕ) (k : SmudgeStep) {n} (v : Graupel.Party → Fin n → ZQ) (F s) :
    Hop.val G.PL F (a.noise Middle.draw m k v) s = F (G.noise a m k v) s := val_yields (yields_noise m k v F s)
theorem val_dither (sh U F s) : Hop.val G.PL F (a.dither sh Middle.draw U) s = F (G.y a U.set (sh U a.party)) s :=
  (val_map ..).trans (val_noise ..)
theorem val_each {n : ℕ} {f : Fin n → Boxing S β} {v : Fin n → β} {c : Fin n → Draws}
    (h : ∀ b F l, Hop.val G.PH F (f b) l = F (v b) (c b :: l)) (F l) :
    Hop.val G.PH F (each n f) l = F v ((List.ofFn c).reverse ++ l) := by
  induction n generalizing l with
  | zero => exact (val_pure ..).trans (congrArg (F · l) (Subsingleton.elim _ _))
  | succ n ih =>
    rw [each, val_bind, h, val_bind, ih fun b => h b.succ, val_pure, List.ofFn_succ, List.reverse_cons, List.append_assoc]
    exact congrArg (F · _) (Fin.cons_self_tail v)
def summed (G : Ground C S) (r : ℕ) (x : Moment) (m : ℕ) (k : SmudgeStep) {n : ℕ} (v : Graupel.Party → Fin n → ZQ) : Fin n → ℤ :=
  ∑ b, noisy S m k (v ((G.R.at r).hon x.set b)) (G.draws (x.who ((G.R.at r).hon x.set b), x.τ.2, .noise k n))
theorem val_total (r : ℕ) (x : Moment) (m : ℕ) (k : SmudgeStep) {n : ℕ} (v : Graupel.Party → Fin n → ZQ) (F l) :
    Hop.val G.PH F (total (G.R.at r) pull x m k v) l = F (G.summed r x m k v) (cells (G.R.at r) x (.noise k n) ++ l) :=
  (val_map ..).trans (val_each (c := fun b => (x.who ((G.R.at r).hon x.set b), x.τ.2, .noise k n))
    (v := fun b => G.draws (x.who ((G.R.at r).hon x.set b), x.τ.2, .noise k n))
    (fun b F l => G.val_draw_PH (x.who ((G.R.at r).hon x.set b), x.τ.2, .noise k n) F l) ..)
/-- The tokens tk and the draws l that the first step below reads: the table's tokens if a message is named. -/
def Tokened (G : Ground C S) {n : ℕ} (p : Fin n → Prop) (m : Prop) (who : Fin n → ℕ) (i : Fin 56) (T : ℕ) (tk : Fin n → Token T)
    (l : List Draws) : Prop :=
  l.Nodup ∧ (∀ c ∈ l, m ∧ ∃ k, p k ∧ c = (who k, i, .token T)) ∧ (m → ∀ k, p k → tk k = G.token (who k) i T)
theorem le_tokens {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (m : Prop) [Decidable m] (who : Fin n → ℕ) (i T)
    (inj : ∀ a b, p a → p b → who a = who b → a = b) (F l) (a : ℝ≥0∞) (e : ∀ tk l', G.Tokened p m who i T tk l' → a ≤ F tk (l' ++ l)) :
    a ≤ Hop.val G.PH F (each n fun j => if p j then (if m then pull (who j, i, .token T) else sample (unif (Token T)))
      else pure 0) l := by
  induction n generalizing l with
  | zero => exact (e _ [] ⟨.nil, nofun, fun _ k => k.elim0⟩).trans_eq (val_pure ..).symm
  | succ n ih =>
    have next (x : Token T) (l₀ : List Draws) (h : l₀ = [] ∧ ¬ (p 0 ∧ m) ∨
        l₀ = [(who 0, i, .token T)] ∧ p 0 ∧ m ∧ x = G.token (who 0) i T) :
        a ≤ Hop.val G.PH F ((each n fun j => if p j.succ then (if m then pull (who j.succ, i, .token T) else
          sample (unif (Token T))) else pure 0) >>= fun v => pure (Fin.cons x v)) (l₀ ++ l) := by
      rw [val_bind]
      refine ih (fun j => p j.succ) (fun j => who j.succ) (fun a b u v t => Fin.succ_injective _ (inj _ _ u v t)) _ _
        fun tk l' ⟨h1, h2, h3⟩ => ?_
      rw [val_pure, ← List.append_assoc]
      refine e _ _ ⟨List.nodup_append.2 ⟨h1, by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp, fun c u c' v t => ?_⟩,
        fun c u => (List.mem_append.1 u).elim (fun u => ⟨(h2 c u).1, let ⟨k, a, b⟩ := (h2 c u).2; ⟨k.succ, a, b⟩⟩) fun u => ?_,
        fun v k => Fin.cases (fun u => ?_) (h3 v) k⟩
      · rcases h with ⟨rfl, -⟩ | ⟨rfl, p0, -⟩
        · nomatch v
        · obtain ⟨-, k, a, rfl⟩ := h2 c u
          exact Fin.succ_ne_zero k (inj _ _ a p0 (congrArg (·.1) (t.trans (List.mem_singleton.1 v))))
      · rcases h with ⟨rfl, -⟩ | ⟨rfl, p0, v, -⟩
        exacts [(nomatch u), ⟨v, 0, p0, List.mem_singleton.1 u⟩]
      · exact h.elim (fun h => (h.2 ⟨u, v⟩).elim) fun h => h.2.2.2
    rw [each, val_bind]
    by_cases p0 : p 0
    swap; · rw [if_neg p0, val_pure]; exact next 0 [] (.inl ⟨rfl, fun u => p0 u.1⟩)
    by_cases v : m
    · refine (next _ _ (.inr ⟨rfl, p0, v, rfl⟩)).trans_eq (Eq.symm ?_)
      exact (congrArg (Hop.val _ _ · _) ((if_pos p0).trans (if_pos v))).trans (G.val_draw_PH (who 0, i, .token T) ..)
    · refine le_of_le_of_eq ?_ ((congrArg (Hop.val _ _ · _) ((if_pos p0).trans (if_neg v))).trans (val_sample ..)).symm
      exact (avg_const ..).symm.trans_le (avg_le_avg fun x _ => next x [] (.inl ⟨rfl, fun u => v u.2⟩))

def moment (G : Ground C S) (w : World C S) (a : At S) (W : Content S) (m : Bytes) (body : Rounded) : Moment :=
  let x := Input.w W.toFixed a.i; let P := W.task.set
  ⟨(W.rid G.N, a.i), w.base W.task W.seals + a.i / 7, position a.i, P,
    fun k => if k = a.party then a.run else ((w.sent x k).getD 0).1,
    if ∀ k ∈ (x.hon G.R).erase a.party, w.content W.toFixed a.i k = some W then some m else none,
    (w.rest G.R x a.party + a.toward (x.name G.N)).1,
    (W.reply a.i).1 - ∑ k ∈ P.erase a.party, (if k ∈ P.erase a.party then
      G.look w.lots (.w (W.rid G.N) a.i k) (((W.reply a.i).2 k).getD 0) else 0).2 - body, W.task.exact⟩
def shown (G : Ground C S) (r : ℕ) (f : Graupel.Party → S.Share) (x : Moment) (α : Streams) : Vec 6 Fq × Value S :=
  let y := halves (G.summed r x q .nonce (S.ofX x.set f (S.eval G.T α) x.k)); (Common.image G.T.A y, modq y.1, r, f)
def written (G : Ground C S) (w : World C S) (a : At S) (W : Content S) (h : Handle (seals C E)) (u : Pads) : Dig × Rounded :=
  w.body h - (0, roundCoarse (drop #W.task.set) (u + a.toward ((Input.w W.toFixed a.i).name G.N)).1)
def opened (G : Ground C S) (w : World C S) (a : At S) (W : Content S) (h : Handle (seals C E)) (st : Stem) (c : Dig) (u : Pads) (n : Seed)
    (t : Up.Tokens.Tries (Value S)) (l : List Draws) : World C S :=
  { w.send (.w W.toFixed a.i) a u (G.onW a W.task.set (w.share W.task a.party)) with
    lots := w.lots.openAt h st (c, G.written w a W h u) n, t := t, read := l
    content := update w.content W.toFixed (update (w.content W.toFixed) a.i (update (w.content W.toFixed a.i) a.party (some W))) }
variable {W : Content S} {m : Bytes} (u : a.handle = some h) (k : w.kept h = some (a, W.toFixed, w.body h))
  (e : w.lots.stage h = .sealed st c) (d : w.Due G.R (.w W.toFixed a.i) a.party)
include u k e d
theorem left_opens (F) : Hop.val G.HL F (op (.opens a W m)) (G.left w) =
    avg (if w.Last G.R (.w W.toFixed a.i) a.party then
      .pure (w.last G.R (.w W.toFixed a.i) a.party (G.onW a W.task.set (w.share W.task a.party)))
      else unif Pads) fun y => avg (unif Seed) fun n => F (some n) (G.left (G.opened w a W h st c y n w.t w.read)) := by
  rw [left_op, waiting, u]
  simp only [Option.elim, k, At.digits, val_bind, val_dither, val_pure, opens_sealed e, val_map, val_sample]
  exact val_padded d ..
theorem lost_opens (n : ¬ Up.Pad.Clear (pads G.R G.N) (.w W.toFixed a.i :: w.asked)) : G.Sim w (op (.opens a W m)) fun _ _ => False :=
  fun F F' _ z => by
    rw [left_opens u k e d, show (fun y => avg (unif Seed) fun n => F _ _) = fun _ => 0 from funext fun y =>
      (congrArg _ (funext fun _ => z _ _ (.inr n))).trans (avg_const ..), avg_const]
    exact zero_le
theorem sim_opens (α : Streams) (last : w.Last G.R (.w W.toFixed a.i) a.party → let M := G.moment w a W m (w.body h).2
      Ready C (G.R.at W.task.target) G.T M w.t α ∧ (∀ j ∈ W.hon G.R, ∃ z, w.Has W.task j z) ∧
      (∀ j ∈ W.hon G.R, ∀ k ∈ W.hon G.R, M.who j = M.who k → j = k) ∧
      ((G.shown W.task.target (w.share W.task) M α).1, 0) + w.rest G.R (.w W.toFixed a.i) a.party =
        w.last G.R (.w W.toFixed a.i) a.party (G.onW a W.task.set (w.share W.task a.party))) :
    G.Sim w (op (.opens a W m)) fun y w' => ∃ v n, y = some n ∧
      let M := G.moment w a W m (w.body h).2; let y := G.shown W.task.target (w.share W.task) M α
      if w.Last G.R (.w W.toFixed a.i) a.party then v = (y.1, 0) + w.rest G.R (.w W.toFixed a.i) a.party ∧
        ∃ tk l, G.Tokened (· ∈ W.hon G.R) M.m.isSome M.who a.i #W.task.set tk l ∧
          w' = G.opened w a W h st c v n (w.t.after G.top (G.R.at W.task.target) G.T M α y tk)
            (l ++ (cells (G.R.at W.task.target) M (.noise .nonce (5 * 256 + 6 * 256)) ++ w.read))
      else w' = G.opened w a W h st c v n w.t w.read := fun F F' le _ => by
  rw [left_opens u k e d, right_op, imitating, u]
  simp only [Option.elim, val_bind, Late.moment]
  by_cases l : w.Last G.R (.w W.toFixed a.i) a.party <;> simp only [l, if_true, if_false] at le ⊢
  · refine le_of_le_of_eq ?_ (yields_looks _ _ _ _ _ _).symm
    simp only [val_bind, val_pure]
    refine le_of_le_of_eq ?_ ((G.sum_op (.moment _) (by rintro _ ⟨⟩; exact (last l).2.1) ..).trans ((val_moment
      (c := G.code w W.task) G.reads_PH _ (last l).1 _).trans ((val_map ..).trans ((val_map ..).trans (val_total ..))))).symm
    rw [avg_pure, ← (last l).2.2.2]
    refine le_tokens _ _ _ _ _ (fun j k u v => (last l).2.2.1 j u k v) _ _ _ fun tk l' t => ?_
    refine le_of_le_of_eq ?_ ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (opens_sealed e _)).trans ((val_map ..).trans (val_sample ..)))).symm
    exact avg_le_avg fun n _ => le _ _ ⟨_, n, rfl, rfl, tk, l', t, rfl⟩
  · rw [val_sample]
    refine avg_le_avg fun y _ => ?_
    refine le_of_le_of_eq ?_ ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (opens_sealed e _)).trans ((val_map ..).trans (val_sample ..)))).symm
    exact avg_le_avg fun n _ => le _ _ ⟨y, n, rfl, rfl⟩
end Ground
end Graupel.Proof.Two.Whole.Wide.Tokens
