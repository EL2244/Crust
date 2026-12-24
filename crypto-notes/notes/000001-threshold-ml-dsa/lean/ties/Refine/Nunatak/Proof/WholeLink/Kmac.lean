import Refine.Nunatak.Proof.WholeLink.Top
import Refine.Nunatak.Proof.Whole.All
import Refine.Nunatak.Proof.Link.Guessed
import Nunatak.Engine.Proof.Labels.WireTop
/-! # One PRF term for the whole run, at KMAC -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 PairKey hiddenKey RState RandState Seed RAsk Bad Hook engine)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Sim LinkAsk Holder holder away leaves_bind leaves_true leaves_map leaves_mono)
open nunatak (Abort)
open Refine.Nunatak.Code (Output keysOf macGame macWins)
open _root_.Nunatak.Engine.Wire (table val val_aside val_eager val_underKeys via_aside beside pr_val)
open _root_.Nunatak.Engine.Labels
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable (C : Outside) (c : Corruption) (h : Coded) (strong : Bool) (A : Adversary Output)
section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
theorem played_via (G : (x : Q) → Prog Q' R' (R x)) (lift hash seed pad) : (played C c h lift hash seed pad strong A).via G =
    played C c h (fun y => (lift y).via G) (fun y => (hash y).via G) (fun p s => (seed p s).via G)
      (fun p s i j => (pad p s i j).via G) strong A := by
  letI := EarlyRule.specified
  have e (K : Keys) (keys : Party → PairKey) (x u) : (Nunatak.Engine.Wire.host (crateCode h)
      (Nunatak.Engine.Wire.hook world c C.Fw lift seed K.a K.s K.piece keys) hash
      (fun p s i j => if hiddenKey c p then pad p s i j else pure ((C.Fw (keys p) s).2 i j)) K.a.2 c K.piece x u).via G =
      Nunatak.Engine.Wire.host (crateCode h) (Nunatak.Engine.Wire.hook world c C.Fw (fun y => (lift y).via G)
        (fun p s => (seed p s).via G) K.a K.s K.piece keys) (fun y => (hash y).via G)
        (fun p s i j => if hiddenKey c p then (pad p s i j).via G else pure ((C.Fw (keys p) s).2 i j)) K.a.2 c K.piece x u := by
    obtain ⟨⟨z, st⟩, f⟩ := u
    rw [Nunatak.Engine.Wire.via_eq_serve, Nunatak.Engine.Wire.host_serve (crateCode h) (abs := fun st => (st, ()))
      (hash := fun y => (hash y).via G) (fun _ _ => serve_still ..)
      (pad := fun p s i j => if hiddenKey c p then (pad p s i j).via G else pure ((C.Fw (keys p) s).2 i j))
      (fun _ _ _ _ _ => by rw [serve_still]; split <;> rfl)
      (Nunatak.Engine.Wire.hook_via c C.Fw G lift seed K.a K.s K.piece keys) K.a.2 c K.piece x z st f, Functor.map_map]
    exact id_map _
  unfold played
  rw [begun_via]
  simp only [via_bind, via_pure, via_serve, via_via, e]
variable {τ₁ τ₂ : Type} {G₁ : (x : Q) → τ₁ → PMF (R x × τ₁)} {G₂ : (x : Q) → τ₂ → PMF (R x × τ₂)} {lift hash seed pad}
  {Bs : Pairs gfField etaMac → τ₁ → τ₂ → Prop} {δ : ℝ≥0∞}
theorem played_cp (hl : ∀ T y, Nunatak.Engine.Labels.Calm G₁ G₂ (Bs T) (lift y)) (hs : ∀ p sd K rq T t₁ t₂, (K = 1 → rq.plan.Ok) → Bs T t₁ t₂ →
      Cp G₁ G₂ (fun r r' => ∃ T', Bs T' r.2 r'.2 ∧ Next T T' (p, sd) K rq r.1 r'.1) δ (seed p sd) t₁ (seed p sd) t₂)
    (hh : ∀ T y, Nunatak.Engine.Labels.Calm G₁ G₂ (Bs T) (hash y)) (hp : ∀ T p s i j, Nunatak.Engine.Labels.Calm G₁ G₂ (Bs T) (pad p s i j)) {N : ℕ}
    (hB : ∀ x, ((toWire c C.O.mac A).rest x).Calls (Nunatak.Engine.Wire.back Nunatak.Engine.FAsk.isRead) N)
    {t₁ t₂} (h0 : Bs (fun _ => none) t₁ t₂) : Cp G₁ G₂ (fun r r' => r'.1 ∨ (r.1 = r'.1 ∧ ∃ T, Bs T r.2 r'.2)) (N * (197 * δ))
      (played C c h lift hash seed pad strong A) t₁ (played C c h lift hash seed pad strong A) t₂ := by
  letI := EarlyRule.specified
  have up : ∀ {α : Type} {p : Prog Q R α} {T} (s₁ s₂ : RandState gfField etaMac), Nunatak.Engine.Labels.Calm G₁ G₂ (Bs T) p →
      Nunatak.Engine.Labels.Calm G₁ G₂ (fun t₁ t₂ => Nunatak.Engine.Labels.Noted s₁ s₂ ∧ Bs T t₁ t₂) p := fun _ _ k t₁ t₂ b =>
    (k t₁ t₂ b.2).mono (fun _ _ r => ⟨r.1, b.1, r.2⟩) le_rfl
  have unmap {α β : Type} {o} {f : α → β} {p : Above α} {n} (k : (f <$> p).Calls o n) : p.Calls o n := by
    induction p generalizing n with
    | ret => trivial
    | draw l k' ih => exact fun b => ih b (k b)
    | ask x k' ih => exact ⟨k.1, fun r => ih r (k.2 r)⟩
  unfold played begun
  refine Cp.seq0 (Cp.alike (B := Bs fun _ => none) (fun y => hl _ (.inl y)) _ h0) ?_
  rintro a t₁ a' t₂ ⟨e, b⟩
  obtain rfl : a = a' := e
  refine Cp.draw _ fun s => Cp.seq0 (Cp.alike (B := Bs fun _ => none) (fun y => hl _ (.inl y)) _ b) ?_
  rintro ⟨named, keys, x⟩ t₁ y t₂ ⟨e, b⟩
  obtain rfl : (named, keys, x) = y := e
  have f0 : Nunatak.Engine.Labels.Fine (RState.init gfField etaMac) fun _ => none :=
    ⟨⟨fun _ h => absurd h List.not_mem_nil, fun _ _ _ _ h => absurd h (by simp)⟩, fun _ h => absurd h List.not_mem_nil⟩
  refine Cp.seq1 (serve_cp (crateCode h) _ c _ (wire_twins c C.Fw hl hs _ _ _ _) (fun _ _ T y => up _ _ (hh T y))
    (fun _ _ T p s i j => up _ _ ?_) (unmap (hB (x, a, image a.2 s))) f0 ⟨⟨rfl, rfl, rfl⟩, b⟩ False) ?_
  · split_ifs
    · exact hp T p s i j
    · exact .ret _
  rintro ⟨o, ⟨z, st⟩, n⟩ t₁ ⟨o', ⟨z', st'⟩, n'⟩ t₂ (d | ⟨e, e', e'', T, ⟨nt, b⟩, -⟩)
  · exact Cp.of_leaves (P := fun r => r) (Code.leaves_bind (leaves_true _) fun _ _ => Or.inl (Or.inr (Or.inl d))) fun _ _ => .inl
  obtain rfl : o = o' := e
  obtain rfl : z = z' := e'
  obtain rfl : n = n' := e''
  dsimp only at nt ⊢
  rw [nt.1]
  refine Cp.seq0 (Cp.alike (B := Bs T) (fun y => hl _ (.inl y)) _ b) ?_
  rintro k t₁ k' t₂ ⟨e, b⟩
  obtain rfl : k = k' := e
  exact Cp.ret (.inr ⟨rfl, T, b⟩)
end
variable (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F)
theorem random_run {N : ℕ}
    (hB : ∀ x, ((toWire c C.O.mac A).rest x).Calls (Nunatak.Engine.Wire.back Nunatak.Engine.FAsk.isRead) N) :
    mean (lawWith (left (W := world) e e' shut padLen) (splitRun C c h strong A) (False, fun _ => none, ())) (fun r => ind (r.1 ∨ r.2.1)) ≤
      val (right (W := world) shut gfField etaMac padLen) (splitRun C c h strong A) (fun _ => none, fun _ => none, ()) ind +
        N * (197 * (260 * Rd.eps)) := by
  let ν := Nunatak.Engine.ν gfField etaMac
  let μ := Nunatak.Engine.Wire.Hash.ν
  let Bs (T : Pairs gfField etaMac) (t₁ : ((y : Hash) → Option y.Reply) × ((y : Call gfField etaMac) → Option y.Reply) × Prop ×
      (Party × Bytes × ℕ → Option (Fin 256)) × Unit) (t₂ : ((y : Hash) → Option y.Reply) ×
      ((y : Call gfField etaMac) → Option y.Reply) × (Party × Sid → Option Sd) × (PadAt → Option (Fin padLen → Fin 256)) × Unit) :
      Prop := t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ HoldsW e e' T t₁.2.2 t₂.2.2
  have low : ∀ T y, Nunatak.Engine.Labels.Calm (under (under (left (W := world) e e' shut padLen) (Common.keeps ν)) (Common.keeps μ))
      (under (under (right (W := world) shut gfField etaMac padLen) (Common.keeps ν)) (Common.keeps μ)) (Bs T) (call (.inl (.inl (.inl y)))) := by
    rintro T y ⟨a, b, t₁⟩ ⟨a', b', t₂⟩ ⟨e1, e2, h⟩
    refine Cp.call ?_
    simp only [under_keeps_inl, PMF.map_comp]
    exact Coupled.map ((low_cp e e' shut T y _ _ h).mono (fun _ _ r => ⟨r.1, e1, e2, r.2⟩) le_rfl le_rfl)
  let R := WithR (Two (Two world.R fun _ : PadAt => Fin padLen → Fin 256) fun _ : Party × Sid => Sd)
  have k := played_cp C c h strong A (G₁ := under (under (left (W := world) e e' shut padLen) (Common.keeps ν)) (Common.keeps μ))
    (G₂ := under (under (right (W := world) shut gfField etaMac padLen) (Common.keeps ν)) (Common.keeps μ)) (Bs := Bs) (δ := 260 * Rd.eps)
    (lift := oracle) (hash := fun y => call (R := R) (.inr y)) (seed := fun p s => call (R := R) (.inl (.inl (.inr (p, s)))))
    (pad := fun p s i j => call (R := R) (.inl (.inl (.inl (.inr (p, s, i, j)))))) ?_ ?_ ?_ (fun T p s i j => low T (.inr (p, s, i, j))) hB
    (t₁ := (fun _ => none, fun _ => none, False, fun _ => none, ())) (t₂ := (fun _ => none, fun _ => none, fun _ => none, fun _ => none, ()))
    ⟨rfl, rfl, ⟨rfl, id, fun _ => rfl, fun _ => ⟨fun _ _ => rfl, fun _ _ h => absurd h (by simp)⟩⟩, fun _ _ => rfl⟩
  · have := k (fun r => ind (r.1 ∨ r.2.2.2.1)) (fun r => ind r.1) (fun _ => ind_le_one _) fun r r' h =>
      h.elim (fun h => (ind_le_one _).trans (ind_pos h).ge) fun ⟨h, T, t⟩ => ind_mono fun a => h ▸ a.resolve_right t.2.2.1.2.1
    rw [one_mul] at this
    unfold Nunatak.Engine.Wire.val splitRun alone aside
    simp only [mean_lawWith_map, mean_lawWith_serve]
    exact this
  · rintro T (y | y)
    · exact y.elim
    rintro ⟨a, b, t₁⟩ ⟨a', b', t₂⟩ ⟨e1, e2, h⟩
    obtain rfl : b = b' := e2
    refine Cp.call (x := Sum.inl (Sum.inr y)) ?_
    rw [under_keeps_inl, under_keeps_inl]
    rcases hy : b y with _ | v
    · rw [under_keeps_none _ _ hy, under_keeps_none _ _ hy, PMF.map_comp, PMF.map_comp]
      exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => ⟨r, e1, by rw [r]; rfl, h⟩) le_rfl le_rfl)
    · rw [under_keeps_some _ _ hy, under_keeps_some _ _ hy, PMF.pure_map, PMF.pure_map]
      exact Coupled.pure ⟨rfl, e1, rfl, h⟩
  · rintro p sd K rq T ⟨a, b, t₁⟩ ⟨a', b', t₂⟩ ok ⟨e1, e2, h⟩
    refine Cp.call (x := Sum.inl (Sum.inl (Sum.inr (p, sd)))) ?_
    simp only [under_keeps_inl, PMF.map_comp]
    exact Coupled.map ((seed_cp e e' shut (p, sd) K rq T _ _ ok h).mono (fun _ _ ⟨T', h1, h2⟩ => ⟨T', ⟨e1, e2, h1⟩, h2⟩) le_rfl le_rfl)
  · rintro T y ⟨a, t₁⟩ ⟨a', t₂⟩ ⟨e1, h⟩
    obtain rfl : a = a' := e1
    refine Cp.call (x := Sum.inr y) ?_
    rcases hy : a y with _ | v
    · rw [under_keeps_none _ _ hy, under_keeps_none _ _ hy]
      exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => ⟨r, by rw [r], h⟩) le_rfl le_rfl)
    · rw [under_keeps_some _ _ hy, under_keeps_some _ _ hy]
      exact Coupled.pure ⟨rfl, rfl, h⟩
/-- The run on the records ρ, with its key and last states. -/
def outcome (ρ : Records) : Prog Calls Replies (Keys × (Output × Books) × Engines) := begun c lifts A fun K keys x =>
  (K, ·) <$> ((A.rest x).serve (relay c C.O.mac (K.a, image K.a.2 K.s)) noBooks).serve
    (opened C c h lifts hashes (fun p s => pure (ρ (p, s))) K keys) start
def wonAt (r : Keys × (Output × Books) × Engines) : Prop := won strong ((r.1, fun _ => 0, fun _ => 0), r.2)
abbrev twice {α : Type} (p : Prog Calls Replies α) : world.Prog α :=
  aside (Nunatak.Engine.ν gfField etaMac) (aside Nunatak.Engine.Wire.Hash.ν p)
theorem split_records (ρ : Records) : (splitRun C c h strong A).via
      (fromTables (W := world) (fun x => (ρ x).1) fun x => (ρ (x.1, x.2.1)).2 x.2.2.1 x.2.2.2) =
    (fun r => wonAt strong r ∨ r.2.1.2.notes.forged = true) <$> twice (outcome C c h A ρ) := by
  unfold splitRun alone
  rw [via_aside, via_aside, played_via, ← aside_map, ← aside_map]
  have e : (fun y => (oracle (R := Two (Two world.R fun _ : PadAt => Fin padLen → Fin 256) fun _ : Party × Sid => Sd) y).via
      (beside (beside (fromTables (W := world) (fun x => (ρ x).1) fun x => (ρ (x.1, x.2.1)).2 x.2.2.1 x.2.2.2)))) = lifts := by
    funext y; rcases y with y | z; exacts [y.elim, rfl]
  rw [e]
  simp only [played, outcome, begun, accepts_eq, via_pure, pure_bind, _root_.map_bind, Functor.map_map, bind_pure_comp]
  rfl
theorem open_records (ρ : Records) : (@Nunatak.Engine.Wire.openProg gfField etaMac _ EarlyRule.specified world c (crateCode h)
      C.Fw strong (toWire c C.O.mac A)).via (Nunatak.Engine.Wire.fill (fun _ => none) ρ) =
    wonAt strong <$> twice (outcome C c h A ρ) := by
  rw [@Nunatak.Engine.Wire.open_fill _ _ _ _ EarlyRule.specified, ← aside_map, ← aside_map]
  simp only [Nunatak.Engine.Wire.fixedBody, Nunatak.Engine.Wire.play, toWire, outcome, begun, _root_.map_bind,
    via_map, bind_map_left, serve_map, accepts_eq, via_pure, pure_bind, Functor.map_map, bind_pure_comp]
  rfl
theorem solver_records (ρ : Records) : (solver C c h A).via (Nunatak.Engine.Wire.fill (fun _ => none) ρ) =
    (fun r => event r.2) <$> twice (outcome C c h A ρ) := by
  rw [solver_fill, ← aside_map, ← aside_map]
  simp only [onRecords, outcome, begun, _root_.map_bind, Functor.map_map]
theorem union_le (W : Words64) (short : A.Short) : chance C c strong A ≤ (mean (table Party PairKey) fun k => Code.odds
    ((fun r => wonAt strong r ∨ r.2.1.2.notes.forged = true) <$> twice (outcome C c h A fun x => C.Fw (k x.1) x.2))).toReal := by
  have a := above_le (fun T => world.Pr ((fun r => Code.wins c r.1 strong r.2.1 r.2.2) <$> run C T c A))
    ((fun r => won strong r ∨ r.2.1.2.notes.forged = true) <$> full C c h lifts hashes A) (pure False) fun T => by
    rw [via_map]
    refine le_add_of_le_of_nonneg (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (((sim_run C T c h moves W short).odds_le
      (F := won strong) fun a b r e => ?_).trans_eq (congrArg (fun f => Code.odds (f <$> _)) (funext fun b => propext ?_))))
      (Env.pr_nonneg _ _)
    · obtain ⟨e₁, F, e₂, n, i⟩ := r
      have i := i.signing
      rcases e with e | e
      · rw [i.whole] at e; cases e
      obtain ⟨pk, epk, hpk⟩ := WP.spec_imp_exists (vec_spec (PK.of a.1.a a.1.t).encode (by rw [PK.length_encode]; scalar_tac))
      have hpk : bytes pk.deref.val = (PK.of a.1.a a.1.t).encode := by simpa [alloc.vec.Vec.deref] using hpk
      obtain ⟨v, g⟩ := e pk.deref hpk
      refine .inl ?_
      rw [e₁] at hpk g
      rw [← e₂]
      refine ⟨Code.accepted F.2 hpk v, ?_⟩
      cases strong
      · exact fun x => by obtain ⟨⟨m, o⟩, h, rfl⟩ := List.mem_map.1 x; exact g (Code.given_of_log c i h fun x => by cases x)
      · exact fun h => g (Code.given_of_log c i h fun _ => rfl)
    · exact ⟨fun x => x.elim .inl fun y => y.elim .inr fun w => .inl (.inr w), fun x => x.imp_right .inl⟩
  have z : world.Pr (twice (pure False)) = 0 := Code.pr_zero (p := pure ()) (E := fun _ => False) id
  have e : (fun r => won strong r ∨ r.2.1.2.notes.forged = true) <$> full C c h lifts hashes A = sample (unif (Party → PairKey)) >>=
      fun k => (fun r => wonAt strong r ∨ r.2.1.2.notes.forged = true) <$> outcome C c h A fun x => C.Fw (k x.1) x.2 := by
    have par (K k keys) : opened C c h lifts hashes (fun p s => pure (C.Fw (k p) s)) K keys = parties C c K h lifts hashes k keys := by
      have pads : (fun p s i j => if hiddenKey c p then (·.2 i j) <$> (pure (C.Fw (k p) s) : Prog Calls Replies _)
          else pure ((C.Fw (keys p) s).2 i j)) = fun p s i j => pure ((C.Fw (if hiddenKey c p then k p else keys p) s).2 i j) := by
        funext p s i j; split <;> rfl
      unfold opened; rw [pads]; rfl
    simp only [full, outcome, begun, par, ← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, keysOf, wonAt, won]
    rfl
  rw [z, add_zero, e] at a
  refine a.trans_eq (congrArg ENNReal.toReal ?_)
  simp only [← aside_map]
  show Code.odds _ = _
  simp only [odds_val, twice, aside, val_aside, Nunatak.Engine.Wire.val_draw]
  rw [show table Party PairKey = unif (Party → PairKey) from congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _)]
/-- The chance on the code, from the random side of the byte game. -/
theorem kmac_le (W : Words64) (fw : C.Fw = wireDesign e e' _ kmac) (short : A.Short) {m d o T} (makes : A.Makes m d o)
    (hT : ∀ x, Delivers (A.rest x) T) : letI := EarlyRule.specified
    chance C c strong A ≤ world.Pr (Nunatak.Engine.Wire.game world c (crateCode h) C.Fw strong (toWire c C.O.mac A)) -
      Common.Channels.prfMany world.env C.Fw (Nunatak.Engine.Wire.openProg world c (crateCode h) C.Fw strong (toWire c C.O.mac A)) +
      Common.Channels.prfMany world.env kmac ((toStreams e e' (splitRun C c h strong A)).via padReads) + 3 * d / 2 ^ 304 +
      Code.prfAdvantage C.O.mac (Code.teller T (forger C c h A)) + T / 2 ^ 256 := by
  letI := EarlyRule.specified
  have top (p : world.Prog Prop) : Code.odds p ≠ ⊤ := PMF.apply_ne_top _ _
  have keyed : chance C c strong A ≤ world.env.Pr (Prod.fst <$> ((toStreams e e' (splitRun C c h strong A)).via padReads).serve
      (Common.Channels.underKeys kmac) fun _ => none) := by
    refine (union_le C c h strong A W short).trans (ENNReal.toReal_mono (top _) ?_)
    refine le_trans ?_ (odds_val _).ge
    rw [val_underKeys]
    refine mean_mono _ fun k _ => ?_
    rw [← split_records, odds_val, fw]
    exact fixed_le (W := world) e e' shut kmac k _ ()
  have random : Code.odds (aside (fun _ => unif (Fin 256)) ((toStreams e e' (splitRun C c h strong A)).via padReads)) ≤
      Code.odds (aside (fun _ => unif Record) (Nunatak.Engine.Wire.openProg world c (crateCode h) C.Fw strong (toWire c C.O.mac A))) +
        Code.odds (aside (fun _ => unif Record) (solver C c h A)) + .ofReal (((3 * d : ℕ) : ℝ) / 2 ^ 304) := by
    have r : val (right (W := world) shut gfField etaMac padLen) (splitRun C c h strong A) (fun _ => none, fun _ => none, ()) ind =
        mean (table (Party × Sid) Record) fun ρ => Code.odds ((splitRun C c h strong A).via
          (fromTables (W := world) (fun x => (ρ x).1) fun x => (ρ (x.1, x.2.1)).2 x.2.2.1 x.2.2.2)) := by
      rw [val_eager]
      simp only [val_eager, via_via, odds_val]
      rw [Nunatak.Engine.Wire.mean_table_split fun A' P => val shut ((splitRun C c h strong A).via (fromTables (W := world) A' P)) () ind,
        mean_comm]
      rfl
    rw [odds_val, aside, val_aside]
    refine le_trans (le_of_eq ?_) ((random_run C c h strong A e e' fun x => ((counts c C.O.mac A m d o makes).2.2 x).2.2.2.2.1).trans
      (add_le_add ?_ (loss_le _ 197 le_rfl)))
    · unfold Nunatak.Engine.Wire.val
      rw [lawWith_via]
      simp only [toStreams, mean_lawWith_map, mean_lawWith_serve]
    · rw [r, odds_table, odds_table, ← mean_add]
      refine mean_mono _ fun ρ _ => ?_
      rw [split_records, open_records, solver_records]
      simp only [Code.odds, Env.law_map, ← mean_ind_true, mean_map]
      refine (mean_mono _ fun a _ => ind_mono fun x => ?_).trans (mean_ind_or_le _ _ _)
      exact (Classical.em (wonAt strong a)).imp_right fun n => ⟨x.resolve_left n, fun y => n (.inr y)⟩
  have a := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨top _, top _⟩, ENNReal.ofReal_ne_top⟩) random
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨top _, top _⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add (top _) (top _),
    ENNReal.toReal_ofReal (by positivity)] at a
  have b := ENNReal.toReal_mono (top _) (random_le C c h A)
  have g := Code.guessed C.O.mac (forger C c h A) T
  have n : world.Pr ((T < ·.tests) <$> macGame C.O.mac (forger C c h A)) ≤ 0 := by
    rw [← (forged h C c _ A).2.2 d T fun x => ⟨(makes x).2.1, hT x⟩]
    have := Env.pr_le_add_of_imp world.env (macGame C.O.mac (forger C c h A)) (A := (T < ·.tests))
      (B := fun S => d < S.keys.length ∨ T < S.tests) (C := fun _ => False) fun _ _ x => .inl (.inr x)
    have z : world.Pr ((fun _ => False) <$> macGame C.O.mac (forger C c h A)) = 0 :=
      Code.pr_zero (Code.leaves_mono (leaves_true _) fun _ _ => id)
    exact this.trans_eq ((congrArg _ z).trans (add_zero _))
  have f : world.env.Pr (Prod.fst <$> (Nunatak.Engine.Wire.openProg world c (crateCode h) C.Fw strong (toWire c C.O.mac A)).serve
      (Common.Channels.underKeys C.Fw) fun _ => none) =
      world.Pr (Nunatak.Engine.Wire.game world c (crateCode h) C.Fw strong (toWire c C.O.mac A)) :=
    congrArg ENNReal.toReal ((odds_val _).trans ((Nunatak.Engine.Wire.first_end c _ _ shut strong _ ()).trans (odds_val _).symm))
  unfold Common.Channels.prfMany
  unfold macWins at g
  rw [f]
  push_cast at a
  change world.env.Pr _ ≤ world.env.Pr _ + world.env.Pr _ + _ at a
  change world.env.Pr _ ≤ world.Pr _ at b
  linarith
theorem reducedPrf : ReducedPrf := fun W h C e e' c strong A m d o T fw short makes hT => by
  obtain ⟨-, n₂, n₃⟩ := counts c C.O.mac A m d o makes
  have x := kmac_le C c h strong A e e' W fw short makes hT
  have y := @Nunatak.Engine.wireBounded' EarlyRule.specified _ _ gfField etaMac _ (crateCode h) C.Fw strong c
    (toWire c C.O.mac A) _ _ _ n₂ n₃
  unfold costKmac toIdeal
  dsimp only at y ⊢
  linarith
theorem securePrf : SecurePrf := fun W h C e e' c A m d o T L fw short makes hT hL => by
  obtain ⟨n₁, n₂, n₃⟩ := counts c C.O.mac A m d o makes
  have f : etaMac.forgery = 1 / q ^ 9 + 24 / 2 ^ 256 := by
    show _ + ((24 : ℕ) : ℝ) / (Fintype.card GF : ℝ) = _
    rw [card_GF]; norm_num
  have p := fun o m a b d => Nunatak.Engine.Wire.passes world gfField etaMac _ (crateCode h) C.Fw c (toWire c C.O.mac A) o m a b d
  have w : (Nunatak.Engine.Wire.toLink c (crateCode h) C.Fw (toWire c C.O.mac A)).Within (budget m d o) := fun y =>
    ⟨p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).1) y, p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.1) y, p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.2.2.2.2.2.2) y⟩
  have u := @Nunatak.Engine.wireUnforgeable' EarlyRule.specified _ _ gfField etaMac _ (crateCode h) C.Fw c (64 * m) L _ _
    (toWire c C.O.mac A) n₂ n₁ hL
  have s := @Nunatak.Engine.wireStrongUnforgeable' EarlyRule.specified _ _ gfField etaMac _ (crateCode h) C.Fw c (64 * m) L _ _
    (toWire c C.O.mac A) n₂ n₁ hL
  have b := fun strong => @Nunatak.Engine.badBound' EarlyRule.specified _ _ gfField etaMac
    (Nunatak.Engine.Wire.seeds C.Fw) strong c _ _ w
  have b₁ := b false
  have b₂ := b true
  have x₁ := kmac_le C c h false A e e' W fw short makes hT
  have x₂ := kmac_le C c h true A e e' W fw short makes hT
  rw [f] at u s
  unfold Bounds costKmac toIdeal
  exact ⟨by dsimp only at u b₁ ⊢; linarith, by dsimp only at s b₂ ⊢; linarith⟩
theorem secureMac : SecureMac := secureMac_of secure

end Refine.Nunatak.Whole
