import Refine.GyreHelpedBatch.Proof.Play.Hashed.ModelCells
/-! # Under one function for reads, fresh values are draws -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal
variable {c : Scene} {α β : Type} {u : (s : Spot c) → s.V}

/-- Reads are answered by `u`, and fresh values are drawn. -/
def loose (u : (s : Spot c) → s.V) (x : Use c) : Pg x.V := if x.2 then sample x.1.law else pure (u x.1)
/-- Whatever the trace, the result has the law `l`. -/
def Gives (u : (s : Spot c) → s.V) (m : Traced c α) (l : PMF α) : Prop := ∀ t, (lawOf ((m t).via (loose u))).map Prod.fst = l
def Plain (u : (s : Spot c) → s.V) (m : Traced c α) : Prop := ∃ a, Gives u m (.pure a)
namespace Gives
theorem pure (a : α) : Gives u (Pure.pure a) (.pure a) := fun _ => (congrArg _ (Env.law_pure _ _)).trans (PMF.pure_map _ _)
theorem bind {m : Traced c α} {f : α → Traced c β} {l g} (h : Gives u m l) (h' : ∀ a, Gives u (f a) (g a)) : Gives u (m >>= f) (l.bind g) := fun t => by
  have e : (m >>= f) t = m t >>= fun r => f r.1 r.2 := rfl
  rw [e, via_bind, lawOf, law_seq, PMF.map_bind, ← h t, PMF.bind_map]
  exact congrArg _ (funext fun r => h' r.1 r.2)
theorem eqv {m : Traced c α} {l l'} (h : Gives u m l) (e : l = l') : Gives u m l' := e ▸ h
theorem map {m : Traced c α} {l} (h : Gives u m l) (f : α → β) : Gives u (f <$> m) (l.map f) :=
  (h.bind (f := fun a => Pure.pure (f a)) fun a => pure (f a)).eqv (PMF.bind_pure_comp _ _)
theorem next {m : Traced c α} {f : α → Traced c β} {a l} (h : Gives u m (.pure a)) (h' : Gives u (f a) l) : Gives u (m >>= f) l := fun t => by
  have e : (m >>= f) t = m t >>= fun r => f r.1 r.2 := rfl
  rw [e, via_bind, lawOf, law_seq, PMF.map_bind]
  refine ext_mean fun φ => ?_
  rw [mean_bind, ← mean_const (lawOf ((m t).via (loose u))) (mean l φ)]
  refine mean_congr _ fun r hr => congrArg (mean · φ) ?_
  have : r.1 ∈ (PMF.pure a).support := h t ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  rw [(PMF.mem_support_pure_iff ..).1 this]; exact h' r.2
theorem any {m : Traced c α} {f : α → Traced c β} {l} (h : Plain u m) (h' : ∀ a, Gives u (f a) l) : Gives u (m >>= f) l :=
  let ⟨a, e⟩ := h; e.next (h' a)
theorem use (s : Spot c) : Gives u (use s) (.pure (u s)) := fun _ => (congrArg _ (Env.law_pure _ _)).trans (PMF.pure_map _ _)
theorem fresh (s : Spot c) : Gives u (fresh s) s.law := fun t => by
  have : lawOf ((Hashed.fresh s t).via (loose u)) = s.law.bind fun v => lawOf (Pure.pure (v, _)) := Env.law_sample_seq ..
  rw [this, PMF.map_bind]
  simp only [lawOf, Env.law_pure, PMF.pure_map, PMF.bind_pure]
theorem draw (l : PMF α) : Gives u (draw l) l := fun t => by
  have : lawOf ((Hashed.draw l t).via (loose u)) = l.bind fun v => lawOf (Pure.pure (v, t)) := Env.law_sample_seq ..
  rw [this, PMF.map_bind]
  simp only [lawOf, Env.law_pure, PMF.pure_map, PMF.bind_pure]
theorem flag (P) : Gives u (flag P) (.pure ()) := fun _ => (congrArg _ (Env.law_pure _ _)).trans (PMF.pure_map _ _)
theorem note (l) : Gives u (note l) (.pure ()) := fun _ => (congrArg _ (Env.law_pure _ _)).trans (PMF.pure_map _ _)
theorem each {n : ℕ} {f : Fin n → Traced c α} {l : Fin n → PMF α} (h : ∀ i, Gives u (f i) (l i)) : Gives u (Common.each n f) (Common.each n l) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _
theorem serveT {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Traced c (R x × σ)} {h' : (x : Q) → σ → Pg (R x × σ)}
    (hh : ∀ x s, Gives u (h x s) (lawOf (h' x s))) (p : Prog Q R α) (s : σ) : Gives u (serveT h p s) (lawOf (p.serve h' s)) := by
  induction p generalizing s with
  | ret a => exact (pure _).eqv (Env.law_pure _ _).symm
  | draw l k ih => exact ((draw l).bind fun b => ih b s).eqv (Env.law_sample_seq ..).symm
  | ask x k ih => exact ((hh x s).bind fun r => ih r.1 r.2).eqv (law_seq ..).symm
theorem hidden (r : Option (Run c.p)) (z) : Gives u (hidden r z) (unif Stream) := by
  cases r
  · exact draw _
  · exact fresh _
theorem pairsAt {Γ : Type} [Fintype Γ] [Nonempty Γ] (r P d) {f : Stream → Γ} (hf : (unif Stream).map f = unif Γ) :
    Gives u (pairsAt (c := c) r P d f) (unif (Pairs c.N Γ)) := by
  refine (each (l := fun _ => unif (Fin c.N → Γ)) fun a => (each (l := fun _ => unif Γ) fun b => ?_).eqv (Ladder.each_unif _)).eqv (Ladder.each_unif _)
  split_ifs
  · exact ((hidden r _).map f).eqv hf
  · exact draw _
theorem frontAt (n : ℕ) (z) : Gives u (frontAt (c := c) n z) (unif (Fin n → Fq)) := by
  unfold Hashed.frontAt
  split_ifs with h
  · subst h; exact ((fresh (.front z)).map _).eqv (PMF.map_id _)
  · exact draw _
theorem probe (r z v) : Gives u (probe (c := c) r z v) (.pure ()) := fun t => by
  unfold Hashed.probe
  split_ifs
  · exact (congrArg _ (Env.law_pure _ _)).trans (PMF.pure_map _ _)
  · exact (Gives.use (u := u) (.hid r (.mac z))).next (f := fun x : Fin 32 → Fin 256 => Hashed.flag fun _ => ofFn x = v) (.flag _) t
end Gives
attribute [irreducible] Gives
theorem Plain.pure (a : α) : Plain u (Pure.pure a) := ⟨a, .pure a⟩
theorem Gives.plain {m : Traced c α} {a} (h : Gives u m (.pure a)) : Plain u m := ⟨a, h⟩
theorem Plain.bind {m : Traced c α} {f : α → Traced c β} (h : Plain u m) (h' : ∀ a, Plain u (f a)) : Plain u (m >>= f) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h' a; ⟨b, e.next e'⟩
theorem Plain.map {m : Traced c α} (h : Plain u m) (f : α → β) : Plain u (f <$> m) :=
  let ⟨a, e⟩ := h; ⟨f a, (e.map f).eqv (PMF.pure_map ..)⟩
theorem Plain.use (s : Spot c) : Plain u (use s) := ⟨_, .use s⟩
theorem plain_probe (r z v) : Plain u (probe (c := c) r z v) := ⟨(), .probe ..⟩
theorem plain_dig (z) : Plain u (digAt (c := c) z) := (Plain.use _).map _
theorem plain_link (n msg l) : Plain u (linkAt (c := c) n msg l) := by
  induction l with
  | nil => exact plain_dig _
  | cons x l ih => exact ih.bind fun _ => plain_dig _
/-- The places of a request only read. -/
structure OnlyReads (u : (s : Spot c) → s.V) (w : Where c) : Prop where
  (coin : ∀ V t, Plain u (w.coinIn V t)) (lock : ∀ y, Plain u (w.lockIn y)) (label : Plain u w.labelIn) (link : Plain u w.link) (rid : Plain u w.rid)
theorem Gives.any' {m : Traced c α} {f : α → Traced c β} {l} (h : Plain u m) (h' : ∀ a, Gives u (f a) l) : Gives u (m >>= f) l := .any h h'
attribute [irreducible] Plain
theorem still_none : OnlyReads u .none := ⟨fun _ _ => .pure _, fun _ => .pure _, .pure _, .pure _, .pure _⟩
attribute [local irreducible] use digAt linkAt in
theorem still_where (key k) (q : Query c) : OnlyReads u (whereOf key k q) := by
  have n := still_none (u := u)
  unfold whereOf
  repeat' first
    | exact n
    | exact ⟨fun _ _ => .pure _, fun _ => .pure _, n.3, n.4, n.5⟩
    | exact ⟨n.1, n.2, (Plain.use _).map _, n.4, n.5⟩
    | exact ⟨n.1, n.2, n.3, plain_link .., n.5⟩
    | exact ⟨n.1, fun _ => (plain_link ..).map _, n.3, plain_link .., n.5⟩
    | exact ⟨fun _ _ => by dsimp only; split_ifs <;> first | exact (plain_dig _).bind fun _ => .pure _ | exact (Plain.pure _).bind fun _ => .pure _,
        n.2, n.3, n.4, plain_dig _⟩
    | split
theorem plain_mapM {f : β → Traced c α} (h : ∀ i, Plain u (f i)) (l : List β) : Plain u (l.mapM f) := by
  have loop (l : List β) (acc : List α) : Plain u (List.mapM.loop f l acc) := by
    induction l generalizing acc with
    | nil => exact .pure _
    | cons x l ih => exact (h x).bind fun _ => ih _
  exact loop l []
attribute [local irreducible] use macOf probe in
theorem plain_probes (key k) (q : Query c) : Plain u (probes key k q) := by
  have mac (r x) : Plain u (macOf (c := c) r x) := by
    unfold macOf
    split <;> first | exact (Plain.use _).map _ | exact .pure _
  unfold probes
  repeat' first
    | exact .pure _
    | exact plain_probe ..
    | exact (Plain.use _).bind fun _ => (plain_mapM (fun _ => mac ..) _).bind fun _ => plain_probe ..
    | split
    | dsimp only
variable {w : Where c} (h : OnlyReads u w)
include h
theorem raw_gives (x : Oracle c.p lock) : Gives u (w.raw x) (Raw.law x) := by
  rcases x with ⟨y | y, t⟩ | y | ⟨lab, g, a, j⟩ | d | d | d
  · exact .any (h.coin ..) fun _ => .frontAt ..
  · exact .draw _
  · exact .any (h.lock _) fun _ => .frontAt ..
  · refine .any h.label fun l => ?_
    cases l
    · exact .draw _
    · exact ((Gives.hidden ..).map _).eqv (shareIn_law _)
  · exact .any h.link fun _ => .pairsAt _ _ _ (first_law (by omega))
  · exact .any h.link fun _ => .pairsAt _ _ _ second_law
  · exact .any h.link fun _ => .pairsAt _ _ _ (thirdIn_law _)
theorem raws_gives (p : Host c α) (T : Tab c) : Gives u (serveT (cached w) p T) (lawOf (raws p T)) := by
  rw [raws, serve_via]
  refine .serveT (fun x T => ?_) p T
  rcases x with y | x
  · exact y.elim
  have e : (lift (.inr x)).serve keepRaw T = (fun r => (cook x r.1, r.2)) <$> keepRaw (.inr x) T := by
    rw [lift, serve_map, raw, serve_call]
  rw [e]
  simp only [cached, keepRaw, keeps]
  cases T x with
  | some v => exact (Gives.pure _).eqv (Env.law_pure _ _).symm
  | none =>
    refine ((raw_gives h x).map _).eqv ?_
    exact ((Env.law_sample_seq ..).trans ((congrArg _ (funext fun _ => Env.law_pure _ _)).trans (PMF.bind_pure_comp _ _))).symm
omit h
theorem cells_gives (run ρ j rid) (C : Cells c) : Gives u (takeCells run ρ j rid C) (lawOf (refill C (some (ρ, j)))) := by
  unfold takeCells refill places
  dsimp only
  generalize List.filter _ _ = l
  induction l generalizing C with
  | nil => exact (Gives.pure _).eqv (Env.law_pure _ _).symm
  | cons x l ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    refine (Gives.bind (l := lawOf (fill ρ C x)) ?_ ih).eqv (law_seq ..).symm
    unfold fill
    split_ifs
    · exact (Gives.pure _).eqv (Env.law_pure _ _).symm
    · exact ((Gives.hidden ..).map _).eqv (by rw [lawOf, Env.law_map, Env.law_sample]; rfl)
end Refine.GyreHelpedBatch.Play.Hashed
