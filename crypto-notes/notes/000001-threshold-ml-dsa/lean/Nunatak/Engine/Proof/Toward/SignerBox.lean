import Nunatak.Engine.Proof.Toward.Levels
/-! # The honest signer's proof as a box below the engine

The dealer's final pair of an honest signer's proof and that signer's levels are the answers of a *box*. The box keeps a record
for each name: the request, the signer, the weights, the points, the pair, the tables of the second verifier, its pad, and the
levels so far. A call is *in order* (`Guard`) if it is the first call of a name and asks for the pair, or if it asks for the next
level with values that agree with the record and relations that hold. The box answers calls out of order with zeros. Then
answers from a uniform table of streams have the law of the simulated answers, for every program above the box. -/
noncomputable section
namespace Nunatak.Engine.Toward
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

section Box
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
/-- A call of the box: the pair of a name, or its next level. -/
inductive BoxCall (F : Field₂)
  | pair (rq : Request) (sd : Sid) (me : Signer) (w : ℕ → F.E) (pts : Fin 5 → F.E)
  | level (rq : Request) (sd : Sid) (me : Signer) (a : LevelArgs F)
variable {F : Field₂}
/-- The answers of the box. -/
abbrev BoxCall.Reply : BoxCall F → Type
  | .pair .. => FinalPair F
  | .level .. => LevelVals F
/-- The record of a name. -/
structure Rec (F : Field₂) where
  (rq : Request) (me : Signer) (w : ℕ → F.E) (pts : Fin 5 → F.E) (pair : FinalPair F) (v : Tabs) (pv : F.E)
  (sent : List (LevelVals F))
/-- The records, by name. -/
abbrev Ghost (F : Field₂) := Sid → Option (Rec F)
/-- A way to answer the calls of the box. -/
abbrev Ker (F : Field₂) := (b : BoxCall F) → PMF b.Reply

variable (own : Request → Sid → Signer → Tabs)
/-- A call for a level agrees with the record `ρ` of its name, and the relations hold. -/
structure LevelOk (ρ : Rec F) (rq : Request) (sd : Sid) (me : Signer) (a : LevelArgs F) : Prop where
  rq_eq : ρ.rq = rq
  me_eq : ρ.me = me
  w : a.w = ρ.w
  seedPts : a.seedPts = ρ.pts
  pair : a.pair = ρ.pair
  sent : a.sent = ρ.sent
  i : a.i.val = ρ.sent.length
  pts : ∀ k < a.i, a.pts k = ρ.pts k
  fixed : ρ.sent ≠ [] → a.v = ρ.v ∧ a.pv = ρ.pv
  holds : Facts.HoldsOn (own rq sd me) a.v
  shape : a.v.1 = (own rq sd me).1
/-- A call is in order. -/
def Guard (g : Ghost F) : BoxCall F → Prop
  | .pair rq sd me _ pts => g sd = none ∧ (own rq sd me).1.sum ≤ Facts.maxSlots ∧ ∀ k, ¬ Check.IsNode (Check.Field.nodes F) (pts k)
  | .level rq sd me a => ∃ ρ, g sd = some ρ ∧ LevelOk own ρ rq sd me a
/-- The records after a call in order. -/
def upd (g : Ghost F) : (b : BoxCall F) → b.Reply → Ghost F
  | .pair rq sd me w pts, y => update g sd (some ⟨rq, me, w, pts, y, ([], 0, 0), 0, []⟩)
  | .level rq sd me a, y => update g sd (some ⟨rq, me, a.w, a.seedPts, a.pair, a.v, a.pv, a.sent ++ [y]⟩)
/-- The records after a call: a call out of order leaves them as they are. -/
def note (g : Ghost F) (b : BoxCall F) (y : b.Reply) : Ghost F := if Guard own g b then upd g b y else g
/-- The answer to a call out of order. -/
def junk : (b : BoxCall F) → b.Reply
  | .pair .. => 0
  | .level .. => 0
/-- The answers from the streams `T`, by name and signer. -/
def realAns (T : Sid → Signer → Stream F) : (b : BoxCall F) → b.Reply
  | .pair rq sd me w pts => Check.Field.pair₁ F (own rq sd me).1 (own rq sd me).2.1 (own rq sd me).2.2 w (T sd me) pts
  | .level rq sd me a => Check.Field.level F (own rq sd me).1 (own rq sd me).2.1 a.v.2.1 (own rq sd me).2.2 a.v.2.2 a.w (T sd me)
      a.pv a.pts a.i
/-- The simulated answers. -/
def simAns : Ker F
  | .pair .. => unif (FinalPair F)
  | .level _ _ _ a => simLevel a
/-- The answers of `κ` to calls in order, and zeros to the others. -/
def guarded (κ : Ker F) (g : Ghost F) : Ker F := fun b => if Guard own g b then κ b else PMF.pure (junk b)
variable {Q τ : Type} {R : Q → Type} (g₀ : (y : Q) → τ → PMF (R y × τ))
/-- The host `g₀` with the box beside it, which answers by `κ` and keeps the records. -/
def low (κ : Ghost F → Ker F) : (y : Q ⊕ BoxCall F) → τ × Ghost F → PMF (Two R BoxCall.Reply y × τ × Ghost F)
  | .inl y, u => (g₀ y u.1).map fun r => (r.1, r.2, u.2)
  | .inr b, u => (κ u.2 b).map fun y => (y, u.1, note own u.2 b y)

/-- The streams of a name that give its record. -/
def Fits (sd : Sid) (o : Option (Rec F)) (t : Signer → Stream F) : Prop :=
  ∀ ρ, o = some ρ → Gives (own ρ.rq sd ρ.me).1 (own ρ.rq sd ρ.me).2.1 ρ.v.2.1 (own ρ.rq sd ρ.me).2.2 ρ.v.2.2 ρ.w ρ.pv ρ.pts ρ.pair
    ρ.sent (t ρ.me)
/-- Some streams give each record, and each record's proof has the engine's sizes and points that are no nodes. -/
def BoxInv (g : Ghost F) : Prop :=
  (∀ sd, ∃ t, Fits own sd (g sd) t) ∧
    ∀ sd ρ, g sd = some ρ → (own ρ.rq sd ρ.me).1.sum ≤ Facts.maxSlots ∧ ∀ k, ¬ Check.IsNode (Check.Field.nodes F) (ρ.pts k)
/-- The streams given the records. -/
def post (g : Ghost F) : PMF (Sid → Signer → Stream F) := given (unif (Sid → Signer → Stream F)) fun T => ∀ sd, Fits own sd (g sd) (T sd)

theorem fits_some (sd : Sid) (ρ : Rec F) (t : Signer → Stream F) : Fits own sd (some ρ) t ↔
    Gives (own ρ.rq sd ρ.me).1 (own ρ.rq sd ρ.me).2.1 ρ.v.2.1 (own ρ.rq sd ρ.me).2.2 ρ.v.2.2 ρ.w ρ.pv ρ.pts ρ.pair ρ.sent
      (t ρ.me) := ⟨fun h => h ρ rfl, fun h _ e => Option.some.inj e ▸ h⟩
theorem given_true {β : Type} (l : PMF β) : given l (fun _ => True) = l :=
  ext_mean fun φ => by
    have := mul_mean_given' l (fun _ => True) φ
    rw [← mean_ind] at this
    simpa only [ind_true, mean_const, one_mul] using this
theorem given_signer {Y : Type} (me : Signer) (C : Stream F → Prop) (f : Stream F → Y) :
    (given (unif (Signer → Stream F)) fun t => C (t me)).map (fun t => f (t me)) = (given (unif (Stream F)) C).map f := by
  rw [← unif_map_apply (V := Stream F) me, Tools.givenMap, PMF.map_comp]; rfl
/-- The name of a call. -/
def BoxCall.sd : BoxCall F → Sid
  | .pair _ sd .. => sd
  | .level _ sd .. => sd
/-- A call in order: its answer from streams given the records has the simulated law, and the records after it ask of the
streams of its name what they asked before and this answer. -/
theorem call_law (g : Ghost F) (hg : BoxInv own g) (b : BoxCall F) (hb : Guard own g b) :
    (given (unif (Signer → Stream F)) (Fits own b.sd (g b.sd))).map (fun t => realAns own (fun _ => t) b) = simAns b ∧
    (∀ y n, n ≠ b.sd → upd g b y n = g n) ∧
    (∀ y t, Fits own b.sd (upd g b y b.sd) t ↔ Fits own b.sd (g b.sd) t ∧ realAns own (fun _ => t) b = y) ∧
    ∀ y ρ, upd g b y b.sd = some ρ →
      (own ρ.rq b.sd ρ.me).1.sum ≤ Facts.maxSlots ∧ ∀ k, ¬ Check.IsNode (Check.Field.nodes F) (ρ.pts k) := by
  cases b with
  | pair rq sd me w pts =>
    obtain ⟨h0, hm, hp⟩ := hb
    simp only [BoxCall.sd, upd, update_self, h0]
    have e : Fits own sd (none : Option (Rec F)) = fun t => (fun _ => True) (t me) := by
      funext t; simp [Fits]
    refine ⟨?_, fun y n hn => update_of_ne hn _ _, fun y t => ?_, fun y ρ e => ?_⟩
    · rw [e]
      refine (given_signer me (fun _ => True) fun st =>
        Check.Field.pair₁ F (own rq sd me).1 (own rq sd me).2.1 (own rq sd me).2.2 w st pts).trans ?_
      rw [given_true]; exact pair_law _ _ _ w pts hm hp
    · rw [fits_some, e]; simp [Gives, realAns]
    · obtain rfl := Option.some.inj e; exact ⟨hm, hp⟩
  | level rq sd me a =>
    obtain ⟨ρ, h0, ok⟩ := hb
    obtain ⟨hm, hp⟩ := hg.2 sd ρ h0
    obtain ⟨t₀, ht₀⟩ := hg.1 sd
    obtain ⟨rq', me', w, pts, pair, v, pv, sent⟩ := ρ
    obtain ⟨⟨pr, v₁, v₂⟩, w', pv', pts', seedPts, pair', sent', i⟩ := a
    obtain ⟨h1, h2, h3, h4, h5, h6, hi, hpts, hfix, hh, hs⟩ := ok
    dsimp only at h1 h2 h3 h4 h5 h6 hi hpts hfix hh hs hm hp
    subst h1 h2 h3 h4 h5 h6 hs
    have old (t : Signer → Stream F) : Fits own sd (g sd) t ↔ Gives (own rq' sd me').1 (own rq' sd me').2.1 v₁ (own rq' sd me').2.2
        v₂ w' pv' seedPts pair' sent' (t me') := by
      rw [h0, fits_some]
      by_cases e : sent' = []
      · subst e; simp [Gives]
      · obtain ⟨rfl, rfl⟩ := hfix e; rfl
    have lv (st : Stream F) : Check.Field.level F (own rq' sd me').1 (own rq' sd me').2.1 v₁ (own rq' sd me').2.2 v₂ w' st pv' pts' i =
        Check.Field.level F (own rq' sd me').1 (own rq' sd me').2.1 v₁ (own rq' sd me').2.2 v₂ w' st pv' seedPts i :=
      funext fun p => congrFun (Check.levelReads _ _ _ _ _ _ _ _ _ _ _ _ i hpts) p
    simp only [BoxCall.sd, upd, update_self, realAns, simAns, lv]
    refine ⟨?_, fun y n hn => update_of_ne hn _ _, fun y t => ?_, fun y ρ e => ?_⟩
    · rw [show Fits own sd (g sd) = _ from funext fun t => propext (old t)]
      exact (given_signer me' _ _).trans (level_law _ _ _ _ _ _ _ _ hm hh hp _ _ i hi pts' ⟨_, (old t₀).1 ht₀⟩)
    · rw [fits_some, old]
      simp only [Gives, List.length_append, List.length_singleton, and_assoc]
      refine and_congr Iff.rfl ⟨fun h => ⟨fun k hk => ?_, ?_⟩, fun h k hk => ?_⟩
      · rw [h k (by omega), List.getD_append _ _ _ _ hk]
      · rw [h i (by omega), List.getD_append_right _ _ _ _ (by omega)]; simp [hi]
      · by_cases e : k.val < sent'.length
        · rw [h.1 k e, List.getD_append _ _ _ _ e]
        · obtain rfl : k = i := Fin.ext (by omega)
          rw [h.2, List.getD_append_right _ _ _ _ (by omega)]; simp [hi]
    · obtain rfl := Option.some.inj e; exact ⟨hm, hp⟩

theorem realAns_sd (T : Sid → Signer → Stream F) (b : BoxCall F) : realAns own T b = realAns own (fun _ => T b.sd) b := by
  cases b <;> rfl

/-- A law of an index that depends on the state may be drawn late, step by step. -/
theorem mean_lawWith_post {Q σ ι α : Type} {R : Q → Type} (ρ : σ → PMF ι) (h : ι → (x : Q) → σ → PMF (R x × σ))
    (h' : (x : Q) → σ → PMF (R x × σ)) (Inv : σ → Prop) (hi : ∀ x u, Inv u → ∀ r ∈ (h' x u).support, Inv r.2)
    (hs : ∀ x u, Inv u → ∀ Φ : R x × σ → ι → ℝ≥0∞,
      (mean (ρ u) fun T => mean (h T x u) fun r => Φ r T) = mean (h' x u) fun r => mean (ρ r.2) (Φ r))
    (p : Prog Q R α) (u : σ) (hu : Inv u) (f : α × σ → ℝ≥0∞) :
    (mean (ρ u) fun T => mean (lawWith (h T) p u) f) = mean (lawWith h' p u) f := by
  induction p generalizing u with
  | ret a => simp [lawWith]
  | draw d k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b u hu)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [hs x u hu fun r T => mean (lawWith (h T) (k r.1) r.2) f]
    exact mean_congr _ fun r hr => ih r.1 r.2 (hi x u hu r hr)

/-- **The box.** Answers in order from a uniform table of streams have the law of the simulated answers. -/
theorem box_law {α : Type} (p : Prog (Q ⊕ BoxCall F) (Two R BoxCall.Reply) α) (t : τ) (f : α × τ × Ghost F → ℝ≥0∞) :
    (mean (unif (Sid → Signer → Stream F)) fun T =>
      mean (lawWith (low own g₀ (guarded own fun b => PMF.pure (realAns own T b))) p (t, fun _ => none)) f) =
      mean (lawWith (low own g₀ (guarded own simAns)) p (t, fun _ => none)) f := by
  have e : post own (fun _ => (none : Option (Rec F))) = unif _ := by
    have : (fun T : Sid → Signer → Stream F => ∀ sd, Fits own sd (none : Option (Rec F)) (T sd)) = fun _ => True := by
      funext T; simp [Fits]
    rw [post, this, given_true]
  rw [← e]
  refine mean_lawWith_post (fun u : τ × Ghost F => post own u.2) _ _ (fun u => BoxInv own u.2) ?_ ?_ p (t, fun _ => none)
    ⟨fun _ => ⟨0, fun _ e => nomatch e⟩, fun _ _ e => nomatch e⟩ f
  · rintro (y | b) ⟨t, g⟩ hg r hr
    · obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact hg
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    by_cases hb : Guard own g b
    · obtain ⟨c₁, c₂, c₃, c₄⟩ := call_law own g hg b hb
      simp only [guarded, note, if_pos hb] at hy ⊢
      rw [← c₁, PMF.mem_support_map_iff] at hy
      obtain ⟨t', ht', rfl⟩ := hy
      refine ⟨fun sd => ?_, fun sd ρ e => ?_⟩
      · by_cases e : sd = b.sd
        · subst e; exact ⟨t', (c₃ _ _).2 ⟨given_passes (unif_event_ne_zero (hg.1 _)) ht', rfl⟩⟩
        · rw [c₂ _ _ e]; exact hg.1 sd
      · by_cases e' : sd = b.sd
        · subst e'; exact c₄ _ _ e
        · rw [c₂ _ _ e'] at e; exact hg.2 sd ρ e
    · simpa only [note, if_neg hb] using hg
  · rintro (y | b) ⟨t, g⟩ hg Φ
    · simp only [low, mean_map]; exact mean_comm _ _ _
    by_cases hb : Guard own g b
    · obtain ⟨c₁, c₂, c₃, -⟩ := call_law own g hg b hb
      simp only [low, guarded, note, if_pos hb, mean_map, mean_pure]
      have := given_table_step (fun n => Fits own n (g n)) hg.1 b.sd (fun t => realAns own (fun _ => t) b)
        fun y T => Φ (y, t, upd g b y) T
      rw [c₁] at this
      refine Eq.trans (congrArg _ (funext fun T => by rw [realAns_sd])) (this.trans (congrArg _ (funext fun y => ?_)))
      refine congrArg (fun A => mean (given (unif (Sid → Signer → Stream F)) A) fun T => Φ (y, t, upd g b y) T)
        (funext fun T => forall_congr fun n => ?_)
      by_cases e : n = b.sd
      · subst e; rw [update_self]; exact propext (c₃ y _).symm
      · rw [update_of_ne e, c₂ _ _ e]
    · simp only [low, guarded, note, if_neg hb, mean_map, mean_pure]
end Box
end Nunatak.Engine.Toward
