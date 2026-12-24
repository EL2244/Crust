import MoulinCores.Proof.Engine.KeyedFirst.PoolWays

/-! # First kind on keys: the hidden pieces of pools are a uniform table by name -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog Tabled Unseen
open MoulinCores.Wire.First (Label Lot Twin Table With look testing)
open Frame.Supply (Port Post moves quiet)
open First.Swap (hosting barePorts inCode calls_none)
open Run.Keyed (Below passed starPr)
open SeedEngine.Keyed (answering)
open SeedEngine.Keyed.Proof
open scoped ENNReal
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  {L : Later K} {B α β : Type} {RB : B → Type} {opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)} {Z : K.setup.Simulator B RB} {w : K.Lots Z}
  {ν : Vec 5 Short → PMF Pair} {N : Counts} (π : F.Dg → F.Pool)
theorem aside_via {Q Q' U : Type} {A : Q → Type} {A' : Q' → Type} {V : U → Type} (ν : (z : U) → PMF (V z)) (g : (c : Q) → Prog Q' A' (A c))
    (x : Prog (Q ⊕ U) (Two A V) α) : (aside ν x).via g = aside ν (x.via (raise g)) := by
  rw [aside, aside, via_map, via_serve, serve_via]
  congr; funext c T
  rcases c with c | z
  · simp only [Common.keeps, raise, via_map, via_call, serve_via, serve_call, serve_still]
    exact congrArg _ (via_self _).symm
  · simp only [raise, serve_call, Common.keeps]
    split <;> simp only [via_pure, via_map, via_sample]
/-- The pieces that a party reads at its pass of batch `n`. -/
def due (t : Notes F C C') (j : p.Party) (n : ℕ) (U : Sets p.Party p.f) : Option F.Pool :=
  if j ∈ U.1 then none else some (if U = C' then π ((t.name n).getD (Classical.arbitrary _)) else knownPool X t n U)
/-- Each party that has passed a batch holds these pieces. -/
def Read (u : St Z) (q : p.Party → ℕ → Sets p.Party p.f → Option F.Pool) : Prop := ∀ j n, got u.1 j n ≠ none → q j n = due X π u.2.2 j n
variable {X π} {u u' : St Z} {q q' : p.Party → ℕ → Sets p.Party p.f → Option F.Pool} {key : Key} {Inv} (I : Kept panel X L opens Z w ν N key Inv) {f : Below X}
theorem due_stays {n} (k : Known u.2.2 n) (s : Stays Z u u') (j) : due X π u'.2.2 j n = due X π u.2.2 j n := by
  obtain ⟨o, a⟩ := Option.ne_none_iff_exists'.1 k.1
  obtain ⟨rid, b⟩ := Option.ne_none_iff_exists'.1 k.2.1
  funext U
  simp only [due, knownPool, a, b, s.orders _ _ a, s.name _ _ b, s.known k.2.2]
include I in
theorem Read.stays (h : Read X π u q) (i : Inv u f) (s : Stays Z u u') (g : got u'.1 = got u.1) : Read X π u' q := fun j n e =>
  (h j n (g ▸ e)).trans (due_stays (I.known u f j n i (g ▸ e)) s j).symm
theorem Read.points (h : Read X π u q) {j} {κ : Name} (e : got u.1 j κ.1 ≠ none) :
    held (fun U => (q j κ.1 U).elim 0 (ofKit · κ.2)) j = held (piecesOf X u.2.2 j κ (π ((u.2.2.name κ.1).getD (Classical.arbitrary _)))) j := by
  rw [h j _ e]
  congr; funext U
  simp only [due, piecesOf]
  split <;> rfl
theorem send_read (h : Read X π u q) {r j l} (d : Due Z u r j l) (g) :
    (peeking panel L Z w).send key (u, q, g) r j l = (fixed panel X L Z w π).send key (u, q', g) r j l := by
  have e {n} (e : digests u.1 j n ≠ none) : got u.1 j n ≠ none := fun z => e (by rw [digests, (Option.or_eq_none_iff.1 z).1]; rfl)
  cases l
  · rfl
  · rfl
  all_goals simp only [peeking, fixed, sendOn, pointsAt, h.points (e (d.kit nofun).2.1)]
theorem give_read {j y} (h : Read X π (gave X Z u j y) q) {c} (d : Gives X Z u c j y) (g) :
    (peeking panel L Z w).give key (gave X Z u j y, q, g) c j y = (fixed panel X L Z w π).give key (gave X Z u j y, q', g) c j y := by
  have e : got (gave X Z u j y).1 j (lot (desk (gave X Z u j y).1.base.toFront (gave X Z u j y).1.more) y).2.1 ≠ none := fun z => d.pool (by
    have := (Option.or_eq_none_iff.1 z).2
    rw [helps]
    cases y <;> exact congrArg (Option.map _) this)
  simp only [peeking, fixed, giveOn, pointsAt, h.points e]

variable (X) in
/-- The three tables, and the state below. -/
abbrev Tabs := Tab (Table.Val (R := F.rings)) × Tab (fun _ : Bytes => Out) × Tab (Pad.Val (D := F.Dg) F.rings) × Below X
variable (X π Inv) in
/-- The two memories differ in the pieces alone, and the hidden streams in their pools. -/
def Beside (a b : Full Z × Tabs X) : Prop := a.1.1 = b.1.1 ∧ a.1.2.2 = b.1.2.2 ∧ a.2 = (b.2.1, b.2.2.1, b.2.2.2.1, setBelow π b.2.2.2.2) ∧
  Unseen.Good X b.2.2.2.2.1 ∧ Inv b.1.1 b.2.2.2.2 ∧ Read X π b.1.1 a.1.2.1
/-- A move that reads no pieces. -/
theorem beside_of {x y : First.Code F _ (Low F C C') (β × Full Z)} (e : x = (fun r => (r.1, r.2.1, q, r.2.2.2)) <$> y)
    (t : Trace X (fun r v => Inv r.2.1 v ∧ Read X π r.2.1 q) y f) (g : Unseen.Good X f.1) (T T₁ T₂) :
    Coupled (fun a b => a.1 = b.1 ∧ Beside X π Inv a.2 b.2) 1 0 ((lawWith (tabled X) x (T, T₁, T₂, setBelow π f)).map fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (tabled X) y (T, T₁, T₂, f)).map fun r => (r.1.1, r.1.2, r.2)) := by
  rw [e, lawWith_map, PMF.map_comp]
  refine ((t.couple π g T T₁ T₂).mono ?_ le_rfl le_rfl).map
  rintro ⟨a, s⟩ ⟨b, s'⟩ ⟨e₁, e₂, g, i, r⟩
  obtain rfl : a = b := e₁
  exact ⟨rfl, rfl, rfl, e₂, g, i, r⟩
theorem Trace.quiet {Φ : α → Below X → Prop} {x : First.Code F _ (Low F C C') α} (h : x.Calls (inCode isFunc) 0) (l : Leaves (Φ · f) x) : Trace X Φ x f :=
  bind_pure x ▸ (trace_quiet h l f).bind fun _ _ e => e.1 ▸ e.2
theorem Read.sent (h : Read X π u q) (j l m y) : Read X π (keep u.1 j l m, u.2.1, u.2.2.sent j l y) q := by cases l <;> exact h
theorem book_leaves {x : MoulinCores.Call p} {Φ : x.Reply × Book p → Prop} {Bk : Book p}
    (h : Leaves Φ ((Book.step C N x Bk).via (R' := fun _ : Bytes => Out) fun | .inl z => call z | .inr z => pure z.refuse)) :
    Leaves Φ ((Book.step C N x Bk).via fun | .inl z => outer (.inr z) | .inr z => pure z.refuse : First.Code F _ (Low F C C') _) := by
  have := Ends.via h fun z => (outer (.inr z) : First.Code F _ (Low F C C') _)
  rw [via_via] at this
  convert this using 2
  funext c; rcases c with _ | _ <;> rfl

include I
theorem late_beside {x y g} (i : Inv u f) (r : Read X π u q) :
    lateBy panel L Z w N key (peeking panel L Z w) x y (u, q, g) =
        (fun r => (r.1, r.2.1, q, r.2.2.2)) <$> lateBy panel L Z w N key (fixed panel X L Z w π) x y (u, q', g) ∧
      Trace X (fun r v => Inv r.2.1 v ∧ Read X π r.2.1 q) (lateBy panel L Z w N key (fixed panel X L Z w π) x y (u, q', g)) f := by
  simp only [lateBy]
  split
  swap
  · exact ⟨rfl, i, r⟩
  next ok =>
  have k := book_leaves (F := F) (C' := C') (I.late x u f ok.1 ok.2.1 ok.2.2 i)
  have r' {a} (s : Stays Z u ((booked x u.1 a).1, u.2)) : Read X π ((booked x u.1 a).1, u.2) q := r.stays I i s rfl
  refine ⟨(Ends.congr k fun a h => ?_).trans (_root_.map_bind ..).symm, .quiet (Calls.bind_le (a := 0) (b := 0)
    (calls_none (by rintro (z | z); exacts [Calls.call_zero rfl 0, trivial]) _ 0) (fun a => ?_) le_rfl) (Ends.bind k fun a h => ?_)⟩
  · split
    · next e => rw [send_read (q' := q') (r' h.1) (h.2.1 _ _ _ e).1, _root_.map_bind]; rfl
    · rfl
    · rfl
  · split
    exacts [Calls.bind_le (b := 0) (fixed_send ..) (fun _ => trivial) le_rfl, Calls.bind_le (a := 0) (b := 0) (Calls.call_zero rfl 0) (fun _ => trivial) le_rfl, trivial]
  · split
    · next e => exact Ends.seq _ fun m => ⟨(h.2.1 _ _ _ e).2 _ _, (r' h.1).sent _ _ _ _⟩
    · next e _ => exact Ends.seq _ fun m => ⟨h.2.2 e _, r' h.1⟩
    · next e _ => exact ⟨h.2.2 e _, r' h.1⟩
theorem answer_beside {a j e g} (i : Inv u f) (r : Read X π u q) :
    answerBy panel L Z w key (peeking panel L Z w) a j e (u, q, g) =
        (fun r => (r.1, r.2.1, q, r.2.2.2)) <$> answerBy panel L Z w key (fixed panel X L Z w π) a j e (u, q', g) ∧
      Trace X (fun r v => Inv r.2.1 v ∧ Read X π r.2.1 q) (answerBy panel L Z w key (fixed panel X L Z w π) a j e (u, q', g)) f := by
  simp only [answerBy]
  split
  swap
  · exact ⟨rfl, i, r⟩
  next h₁ h₂ =>
  obtain ⟨d, k⟩ := I.answer a j e _ _ u f i h₁ h₂
  split
  · exact ⟨rfl, i, r⟩
  · exact ⟨by rw [send_read (q' := q') r d, Functor.map_map], .quiet (fixed_send ..).map (Ends.map _ fun _ => ⟨k _, r⟩)⟩
theorem deposit_beside {j y g} (i : Inv u f) (r : Read X π u q) :
    depositBy panel X L Z w key (peeking panel L Z w) j y (u, q, g) =
        (fun r => (r.1, r.2.1, q, r.2.2.2)) <$> depositBy panel X L Z w key (fixed panel X L Z w π) j y (u, q', g) ∧
      Trace X (fun r v => Inv r.2.1 v ∧ Read X π r.2.1 q) (depositBy panel X L Z w key (fixed panel X L Z w π) j y (u, q', g)) f := by
  simp only [depositBy]
  split
  swap
  · exact ⟨rfl, i, r⟩
  next h =>
  obtain ⟨d, k, s⟩ := I.deposit j y _ u f i h.1 h.2.choose_spec
  have r' : Read X π (gave X Z u j y) q := r.stays I i s rfl
  exact ⟨by rw [give_read (q' := q') r' d, Functor.map_map], .quiet (fixed_give ..).map (Ends.map _ fun _ => ⟨k, r'⟩)⟩

theorem pool_sim : Sim (Beside X π Inv) (Common.under (tabled X) (hostBy panel X L opens Z w ν N key (peeking panel L Z w)))
    (Common.under (tabled X) (hostBy panel X L opens Z w ν N key (fixed panel X L Z w π))) := by
  rintro c ⟨⟨u₀, q, g₀⟩, s₀⟩ ⟨⟨u, q', g⟩, T, T₁, T₂, f⟩ ⟨e₁, e₂, e₃, good, i, r⟩
  dsimp only at e₁ e₂ e₃ good i r
  subst e₁ e₂ e₃
  by_cases plain : Plain c
  · have e {Q : Type} {A : Q → Type} (W : Way Z Q A) (v) : hostBy panel X L opens Z w ν N key W c v =
        (fun r => (r.1, r.2, v.2)) <$> lifted W.emb (common panel X L opens Z w ν N key c v.1) := by
      rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact plain.elim
    refine beside_of (q := q) (by rw [e, e, Functor.map_map]; rfl) ?_ good T T₁ T₂
    rw [e, map_eq_pure_bind]
    exact (trace_lifted (I.plain c u₀ f plain i) (common_unread ..)).bind fun a v h => ⟨h.1, r.stays I i h.2.1 h.2.2.1⟩
  rcases c with _ | (_ | _ | _ | _ | ⟨j, m, _⟩ | _ | ⟨x, y⟩ | ⟨j, y, _⟩ | ⟨a, j, e⟩ | _) | _ <;> try exact absurd trivial plain
  · simp only [Common.under, hostBy, collectBy, lawWith_seq, PMF.map_bind]
    refine coupled_seq ((trace_lifted (I.collect j m u₀ f i) (common_unread ..)).couple π good T T₁ T₂) ?_
    rintro ⟨a, s⟩ ⟨b, T, T₁, T₂, f'⟩ ⟨e₁, e₂, -, e₃, i', st, no, yes⟩
    dsimp only at e₁ e₂ e₃ i' st no yes ⊢
    subst e₁ e₂ e₃
    split
    · next ok =>
      obtain ⟨n, out, hn, g', o, rid, k, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := yes ok
      have read : lawWith (tabled X) (port ((peeking panel L Z w).peek j m)) (T, T₁, T₂, setBelow π f') =
          .pure (some (due X π a.2.2.2 j n), T, T₁, T₂, setBelow π f') := by
        refine (lawWith_call _ _ _).trans ?_
        simp only [tabled, under_inl, passed_peek π h₄ h₅ h₆ h₇, PMF.pure_map]
        congr 3
        funext U
        simp only [due, knownPool, h₁, h₂, h₃, Option.getD_some]
        split_ifs <;> rfl
      rw [lawWith_seq, read, PMF.pure_bind, lawWith_pure, PMF.pure_map]
      refine (PMF.pure_map _ _).symm ▸ Coupled.pure ⟨rfl, rfl, rfl, rfl, good, i', fun l n' e => ?_⟩
      show update q j (update (q j) ((batchOf u₀.1 j m).getD 0) (due X π a.2.2.2 j n)) l n' = _
      rw [hn, Option.getD_some]
      rw [g'] at e
      by_cases z : l = j ∧ n' = n
      · rw [z.1, z.2, update_self, update_self]
      have old {γ : Type} (s : p.Party → ℕ → γ) (v) : update s j (update (s j) n v) l n' = s l n' := by
        by_cases y : l = j
        · rw [y, update_self, update_of_ne fun c => z ⟨y, c⟩]
        · rw [update_of_ne y]
      rw [old] at e ⊢
      exact (r l n' e).trans (due_stays (I.known _ _ l n' i e) st l).symm
    · next ok =>
      obtain rfl := no ok
      simp only [lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, rfl, rfl, rfl, good, i, r⟩
  · exact beside_of (late_beside I i r).1 (late_beside I i r).2 good T T₁ T₂
  · exact beside_of (deposit_beside I i r).1 (deposit_beside I i r).2 good T T₁ T₂
  · exact beside_of (answer_beside I i r).1 (answer_beside I i r).2 good T T₁ T₂
omit I

/-- The whole run inside its tables. -/
theorem inner_couple (kept : StepKept) {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Caller K B RB (Bytes × Sig))
    (hf : f ∈ (func X.profile X.matching).start.support) : Coupled (fun a b => a.1 = b.1) 1 0
      (lawWith (tabled X) (inner panel X L opens Z w ν N (peeking panel L Z w) show' P) (fun _ => none, fun _ => none, fun _ => none, setBelow π f))
      (lawWith (tabled X) (inner panel X L opens Z w ν N (fixed panel X L Z w π) show' P) (fun _ => none, fun _ => none, fun _ => none, f)) := by
  simp only [inner, lawWith_sample_seq]
  refine coupled_binds _ fun key _ => coupled_binds _ fun o _ => ?_
  obtain ⟨Inv, I⟩ := kept p F panel C C' K X L N ν B RB opens Z w key
  have := (pool_sim (π := π) I).run (P o) (s := ((({}, K.first Z w, {}), fun _ _ _ => none, []), fun _ => none, fun _ => none, fun _ => none, setBelow π f))
    (t := ((({}, K.first Z w, {}), fun _ _ _ => none, []), fun _ => none, fun _ => none, fun _ => none, f))
    ⟨rfl, rfl, rfl, good_start hf, I.first f hf, fun _ _ e => absurd rfl e⟩
  rw [lawWith_seq, lawWith_seq, lawWith_serve, lawWith_serve, PMF.bind_map, PMF.bind_map]
  refine coupled_seq this ?_
  rintro ⟨a, ⟨u₀, q, g₀⟩, s⟩ ⟨b, ⟨u, q', g⟩, T, T₁, T₂, f'⟩ ⟨e₀, e₁, e₂, e₃, good, -⟩
  dsimp only at e₀ e₁ e₂ e₃ good
  subst e₀ e₁ e₂ e₃
  exact ((Trace.quiet (Φ := fun _ _ => True) (Calls.bind_le (b := 0) (Calls.accepts (k := 0) (fun _ => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl)
    (Ends.triv _)).couple π good T T₁ T₂).mono (fun _ _ h => h.1) le_rfl le_rfl
theorem closed_mean (W : Way Z _ (Low F C C')) {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Caller K B RB (Bytes × Sig)) (f : Below X) :
    mean (lawWith (passed X) (aside (fun z : Pad p F.Dg => unif (z.Val F.rings)) (Clean L <$> playBy panel X L opens Z w ν N W show' P)) f) (fun r => ind r.1) =
      mean (lawWith (tabled X) (inner panel X L opens Z w ν N W show' P) (fun _ => none, fun _ => none, fun _ => none, f)) fun r => ind (Clean L r.1) := by
  have := congrArg (mean · ind) ((law_aside (fun z : Pad p F.Dg => unif (z.Val F.rings)) (passed X) (Clean L <$> playBy panel X L opens Z w ν N W show' P) f).trans
    ((law_map ..).trans (congrArg (PMF.map (Clean L)) ((law_aside ..).trans (law_aside ..)))))
  simp only [mean_map] at this
  exact this
theorem star_mean (x : Prog (F.setting C C').Both (Both.Ans _) Prop) :
    starPr X x = (mean (func X.profile X.matching).start fun f => mean (lawWith (passed X) x f) fun r => ind r.1).toReal := by
  rw [starPr, Env.Pr, ← mean_ind_true, Env.law, mean_bind]
  simp only [mean_map, lawWith_via]
  rfl

theorem stepPool_of (kept : StepKept) : StepPool := fun p F panel C C' K X L N ν Y show' B RB opens Z w P => by
  have e : (closedMid panel X L opens Z w ν N show' P).Same (sample (unif (F.Dg → F.Pool)) >>= fun π =>
      aside (fun z : Pad p F.Dg => unif (z.Val F.rings)) (Clean L <$> playBy panel X L opens Z w ν N (fixed panel X L Z w π) show' P)) := by
    have out {U : Type} {V : U → Type} (ν : (y : U) → PMF (V y)) {Q γ δ : Type} {A : Q → Type} (l : PMF γ) (f : γ → Prog (Q ⊕ U) (Two A V) δ) :
        aside ν (sample l >>= f) = sample l >>= fun w => aside ν (f w) := rfl
    refine (Run.Swap.same_aside _ (Streams.aside_eager _)).trans (.of_eq ((out ..).trans ?_))
    refine congrArg _ (funext fun π => congrArg _ ?_)
    rw [via_map, ← middle_via, playBy, playBy, ← inner_via]
    simp only [aside_via]
  rw [star_mean, star_mean, mean_start]
  simp only [e _ (passed X), mean_lawWith_sample_seq, closedLow, closed_mean]
  rw [mean_comm]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _))
    (mean_mono _ fun f hf => mean_mono _ fun π _ => ?_)
  simpa using inner_couple (π := π) kept show' P hf (fun r => ind (Clean L r.1)) (fun r => ind (Clean L r.1)) (fun _ => ind_le_one _) fun _ _ h => by rw [h]

end MoulinCores.Run.First.Keyed
