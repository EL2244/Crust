import Common.Hops.Proof.LawVia
import Quantum.Proof.BaseLaw
import Rime.Mldsa87.Proof.Stamped.BoxRel
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share.Over
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {α β : Type} {C' : PieceSet (Gs ρ W)} {g j : Table ρ W} {t : BS ρ W}

theorem run_bind (p : U ρ W α) (f : α → U ρ W β) :
    run C' g j (p >>= f) t = (run C' g j p t).bind fun r => run C' g j (f r.1) r.2 := lawWith_bind p f t
theorem run_pure (a : α) : run C' g j (pure a) t = .pure (a, t) := rfl
theorem run_map (f : α → β) (p : U ρ W α) : run C' g j (f <$> p) t = (run C' g j p t).map fun r => (f r.1, r.2) :=
  lawWith_map f p t
theorem run_sample (p : PMF α) : run C' g j (sample p) t = p.map (·, t) := rfl
theorem run_box (x : Box.Call ρ W) : run C' g j (box x) t = fixed (boxed g) (Box.answer C' x t) := PMF.bind_pure _
def Opened (t : BS ρ W) : Low ρ W → Prop
  | .ct n _ | .digits n .. | .offset n .. => (t.book.slots n).isSome | _ => True
theorem run_below {z : Low ρ W} (h : Opened t z) : run C' g j (below z) t = .pure (g z, t) := by
  cases z
  case f | gm => exact (run_box _).trans rfl
  case ct | digits | offset => refine (run_box _).trans ?_; simp only [Box.answer, show _ = true from h, if_true]; rfl
  all_goals exact PMF.pure_bind ..
theorem run_s (x : Pt ρ W) : run C' g j (below (.s x)) t = .pure (g (.s x), t) := run_below trivial
theorem run_f (y : Bytes) : run C' g j (below (.f y)) t = .pure (g (.f y), t) := run_below trivial
theorem run_pad (gid i d) : run C' g j (below (.pad gid i d)) t = .pure (g (.pad gid i d), t) := run_below trivial
theorem run_then {p : U ρ W α} {v : α} (h : run C' g j p t = .pure (v, t)) (f : α → U ρ W β) :
    run C' g j (p >>= f) t = run C' g j (f v) t := by rw [run_bind, h, PMF.pure_bind]
theorem run_eachs {n : ℕ} {f : Fin n → U ρ W α} {v : Fin n → α} (h : ∀ k, run C' g j (f k) t = .pure (v k, t)) :
    run C' g j (each n f) t = .pure (v, t) := Quantum.lawWith_each h
def Ready (t : BS ρ W) (b : Book ρ W) : Prop := ∀ P ∈ b.plans, (t.book.slots P.n).isSome
theorem under_mem {b : Book ρ W} {D P} (h : b.under D = some P) : P ∈ b.plans ∧ P.D = D :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem run_reads {b : Book ρ W} (h : Ready t b) (x : Pt ρ W) :
    run C' g j (reads below true true b x) t = .pure (readAt g true b x, t) := by
  cases x <;> simp only [reads, readAt, if_true] <;> try exact run_s _
  · cases b.cells _ with
    | some v => rfl
    | none => exact (run_then (run_s _) _).trans ((run_map ..).trans (by rw [run_pad, PMF.pure_map]; rfl))
  · cases b.stamps _; exacts [run_s _, rfl]
  · cases e : b.under _
    exacts [run_s _, run_below (z := .ct ..) (h _ (under_mem e).1)]
  · cases e : b.under _
    exacts [run_s _, run_below (z := .digits ..) (h _ (under_mem e).1)]
  · cases e : b.under _
    exacts [run_s _, run_below (z := .offset ..) (h _ (under_mem e).1)]
theorem run_hashes (b : Book ρ W) (y : Bytes) :
    run C' g j (hashes below true true b y) t = .pure (hashAt g true true b y, t) := by
  simp only [hashes, hashAt, if_true]
  cases b.over y with
  | none => exact run_f _
  | some P =>
    refine (run_then (run_below (z := .mu ..) trivial) _).trans ((run_map ..).trans ?_)
    rw [run_below (z := .gm _) trivial, PMF.pure_map]; rfl
theorem run_muOf (b : Book ρ W) (k : PK) (msg : Bytes) : run C' g j (muOf (hashes below true true b) k msg) t =
    .pure (B.take 64 (hashAt g true true b (muIn (hashAt g true true b) k msg)), t) :=
  (run_then (run_hashes ..) _).trans (run_then (run_hashes ..) _)
theorem run_picks (b : Book ρ W) (A) (total : Wh ρ) (mu d y) : run C' g j (picks (hashes below true true b) A total mu d y) t =
    .pure (picksAt (hashAt g true true b) A total mu d y, t) := run_eachs fun _ => by
  unfold picksAt pickAt pick
  generalize pointAt A ρ.hidden mu _ = x
  rw [run_bind, run_map, run_hashes, PMF.pure_map, PMF.pure_bind, run_then (run_hashes ..), run_pure]
def slotsAt (g : Table ρ W) (b : Book ρ W) (gid : Dig) (i : Fin ρ.n) (a : Tok ρ W) (cms : Fin ρ.n → Dig) : Fin ρ.n → Fin W.qC ⊕ Dig :=
  fun h => if h = i then .inl a.n else if h ∈ a.S.1 then (b.find h (cms h)).elim (.inr (g (.pad gid h (cms h)))) .inl else .inr 0
theorem run_slots (b : Book ρ W) (gid i a cms) : run C' g j (slots below b gid i a cms) t = .pure (slotsAt g b gid i a cms, t) :=
  run_eachs fun h => by
    unfold slotsAt; split_ifs
    · rfl
    · cases b.find h (cms h); exacts [(run_map ..).trans (by rw [run_pad, PMF.pure_map]; rfl), rfl]
    · rfl
theorem eval_slots (b : Book ρ W) (gid i a cms) : Hop.eval g (slots call b gid i a cms) = slotsAt g b gid i a cms := by
  rw [slots, eval_each]; funext h; unfold slotsAt; split_ifs
  · rfl
  · cases b.find h (cms h) <;> rfl
  · rfl
theorem run_each {n : ℕ} {f : Fin n → U ρ W α} {law : Fin n → PMF β} {φ : Fin n → β → α}
    (h : ∀ k, run C' g j (f k) t = (law k).map fun b => (φ k b, t)) :
    run C' g j (each n f) t = (each n law).map fun b => (fun k => φ k (b k), t) := by
  induction n with
  | zero =>
    show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]; exact congrArg (fun u => PMF.pure (u, t)) (funext fun i => i.elim0)
  | succ n ih =>
    simp only [each, run_bind, h 0, PMF.bind_map, comp_def, ih fun k => h k.succ, run_pure]
    show _ = PMF.map _ ((law 0).bind fun a => (each n fun i => law i.succ).bind fun v => PMF.pure _)
    simp only [PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg (fun u => PMF.pure (u, t)) (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl

abbrev KL (ρ : Row) (W : World ρ.n) := KS ρ W (Low.Ans (ρ := ρ) (W := W))
theorem ks_bind (p : KL ρ W α) (f : α → KL ρ W β) (K : Kept ρ W) :
    fixed g ((p >>= f) K) = (fixed g (p K)).bind fun r => fixed g (f r.1 r.2) := fixed_bind g (p K) _
theorem ks_up (p : L ρ W α) (K : Kept ρ W) : fixed g (up p K) = (fixed g p).map (·, K) := fixed_map g _ p
def Gives (g : Table ρ W) (p : KL ρ W α) (v : Book ρ W → α) : Prop :=
  ∀ K, ∃ l, fixed g (p K) = .pure (v K.book, { K with log := l })
theorem Gives.then {p : KL ρ W α} {v} (h : Gives g p v) (K : Kept ρ W) :
    ∃ l, ∀ {β : Type} (f : α → KL ρ W β), fixed g ((p >>= f) K) = fixed g (f (v K.book) { K with log := l }) :=
  (h K).imp fun _ e _ _ => by rw [ks_bind, e, PMF.pure_bind]
theorem gives_pure (a : α) : Gives g (pure a) fun _ => a := fun K => ⟨K.log, rfl⟩
theorem gives_look (x : Pt ρ W) : Gives g (look (active true) x) (readAt g true · x) := fun K => by
  have e : fixed g ((active true).h K.book x) = .pure (readAt g true K.book x) := fixed_eval g (noDraw_reads noDraw_call ..)
  simp only [look, fixed_map, e, PMF.pure_map]
  split_ifs
  exacts [⟨_, rfl⟩, ⟨K.log, rfl⟩]
theorem gives_each {n : ℕ} {f : Fin n → KL ρ W α} {v : Fin n → Book ρ W → α} (h : ∀ k, Gives g (f k) (v k)) :
    Gives g (each n f) fun b k => v k b := by
  induction n with
  | zero => exact fun K => ⟨K.log, congrArg (fun u => PMF.pure (u, K)) (funext fun i => i.elim0)⟩
  | succ n ih =>
    intro K
    obtain ⟨l, e⟩ := (h 0).then K
    obtain ⟨l', e'⟩ := (ih fun k => h k.succ).then { K with log := l }
    exact ⟨l', (e _).trans ((e' _).trans (congrArg (fun u => PMF.pure (u, _)) (funext fun i => by cases i using Fin.cases <;> rfl)))⟩
def heard (g : Table ρ W) (p : P α) (K : Kept ρ W) : Kept ρ W :=
  let f := hashAt g true true K.book; { K with log := (asked f p).map (fun y => (.f y, B.take 64 (f y))) ++ K.log }
theorem fixed_onF {p : P α} (h : NoDraw p) (K : Kept ρ W) :
    fixed g (onF (active true) p K) = .pure (Hop.eval (hashAt g true true K.book) p, heard g p K) := by
  induction p generalizing K with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask y k ih =>
    have e : fixed g ((active true).f K.book y) = .pure (hashAt g true true K.book y) := fixed_eval g (noDraw_hashes noDraw_call ..)
    have := ih _ (h (hashAt g true true K.book y)) (K.note (.f y) (B.take 64 (hashAt g true true K.book y)))
    refine (fixed_bind g _ _).trans ?_
    rw [fixed_map, e, PMF.pure_map, PMF.pure_bind]
    refine this.trans ?_
    simp [heard, asked, Kept.note]
theorem gives_onF {p : P α} (h : NoDraw p) : Gives g (onF (active true) p) fun b => Hop.eval (hashAt g true true b) p :=
  fun K => ⟨_, fixed_onF h K⟩

variable {s s' : State ρ W} {a a' : Above ρ W} {t' : BS ρ W}
theorem given_mono {l l' : List (Fin ρ.n × Note (Gs ρ W))} (h : ∀ x ∈ l, x ∈ l') {msg y} :
    Given l msg y → Given l' msg y :=
  fun ⟨S, ct, k, ⟨i, m⟩, all⟩ => ⟨S, ct, k, ⟨i, h _ m⟩, fun i hi o => (all i hi o).imp fun _ m => ⟨h _ m.1, m.2⟩⟩
theorem Said.more {i x e f} (y : Said g s a t i x e f) (log : ∀ x ∈ s.base.log, x ∈ s'.base.log) (A : s'.base.A = s.base.A)
    (under : s'.kept.book.under e.D = s.kept.book.under e.D) (sent : ∀ k, s'.kept.sent (e.ct, k) i = s.kept.sent (e.ct, k) i)
    (sent' : ∀ k, a'.sent (e.ct, k) i = a.sent (e.ct, k) i) (bares : t'.bares x.n = t.bares x.n) : Said g s' a' t' i x e f where
  bind := log _ y.bind
  sent k := by rw [sent]; exact y.sent k
  give P hP k fk := by rw [A]; exact (y.give P (under ▸ hP) k fk).imp fun _ m => ⟨log _ m.1, m.2⟩
  value h k := by rw [sent, sent', bares]; exact y.value (under ▸ h) k
theorem Books.ready (x : Books g s a t) : Ready t s.kept.book := fun P hP => by
  obtain ⟨sl, h, -⟩ := x.slots P hP; rw [h]; rfl
end Rime.Mldsa87.Share.Over
