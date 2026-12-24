import Potluck.Threshold.Dom
import Potluck.Threshold.MaskNet
/-!
# Hop 3: Round 1 against the middle layer of the simulator

Requests are numbered by `ix` as they are first touched. Request `j` has hidden masks `ω j`, true values `x j`, the
simulator's values `w j`, and exposed parties `e j`.
-/
namespace Faest.Thr
open Prog hiding pure bind
open Group
namespace Masks
open Hid (Dom put_same put_ne put_put put_self)
variable {G : Group} (H : Query → G.C.Ans) (k : G.C.Key) (pk : PK G.C.P)

structure Inv (n : Nat) (ix : Request G → Option Nat) (x w : Nat → Vs G) (e : Nat → List G.Party) (b : Base G)
    (votes : List (Vote G)) (rel : List (Sid G × Bits × G.C.Mu)) : Prop where
  lt : ∀ r j, ix r = some j → j < n
  inj : ∀ r r' j, ix r = some j → ix r' = some j → r = r'
  ok : ∀ v ∈ votes, VoteOk H pk b v ∧ ix v.req ≠ none
  bad : ∀ j, ∀ i ∈ e j, i ∈ b.corrupt
  vals : ∀ r j, ix r = some j → (∀ i, G.voted votes r i = true → x j i = truth b r i) ∧ Known b r votes (e j) (w j)
  rel : ∀ o ∈ rel, RelOk b votes o

def Tab (ix : Request G → Option Nat) (tb : (Nat → Ms G) → Edges G) : Prop :=
  ∀ ω r p, (tb ω).lookup (r, p) = (ix r).map (ω · p)

def netsOf (ix : Request G → Option Nat) (w : Nat → Vs G) (e : Nat → List G.Party) (ω : Nat → Ms G) (r : Request G) :
    Option (Net G) := (ix r).map fun j => ⟨ω j, w j, e j⟩

def view (ix : Request G → Option Nat) (votes : List (Vote G)) (e : Nat → List G.Party) : Hid.View (Vs G) (Ms G) :=
  fun j a c a' c' => ∀ r, ix r = some j → Same r votes (e j) a c a' c'

def Below (V₁ : Mid G → Rat) (V₂ : Middle G → Core G → Rat) : Prop :=
  ∀ ⦃n ix x w e b votes rel tb⦄, Inv H pk n ix x w e b votes rel → Tab ix tb →
    Dom n (view ix votes e) x w (fun ω => V₁ ⟨b, votes, tb ω⟩) fun ω => V₂ ⟨votes, netsOf ix w e ω⟩ ⟨b, rel⟩

variable {H k pk} {n j : Nat} {ix : Request G → Option Nat} {x w : Nat → Vs G} {e : Nat → List G.Party} {b b' : Base G}
  {votes new : List (Vote G)} {rel : List (Sid G × Bits × G.C.Mu)} {r : Request G} {tb : (Nat → Ms G) → Edges G}
  {extra : List G.Party} {vf : Vs G → Vs G}

theorem dom_avg {R : Hid.View (Vs G) (Ms G)} {E : Type} [Enum E] [Nonempty E] {V₁ V₂ : E → (Nat → Ms G) → Rat}
    (h : ∀ a, Dom n R x w (V₁ a) (V₂ a)) : Dom n R x w (fun ω => avg fun a => V₁ a ω) fun ω => avg fun a => V₂ a ω :=
  (Dom.avg (ε := 0) (V₂ := V₂) fun a => (h a).eq (fun _ => rfl) fun _ => Rat.add_zero _).eq (fun _ => rfl)
    fun _ => (Rat.add_zero _).symm

theorem dom_ex {R : Hid.View (Vs G) (Ms G)} {α : Type} {p : Prog G.C.O α} {P : α → Prop} (hp : All P p)
    {V₁ V₂ : α → (Nat → Ms G) → Rat} (h : ∀ a, P a → Dom n R x w (V₁ a) (V₂ a)) :
    Dom n R x w (fun ω => ex H p fun a => V₁ a ω) fun ω => ex H p fun a => V₂ a ω := by
  induction p with
  | pure a => exact h a hp
  | unif k f ih => simp only [ex_unif]; exact dom_avg fun i => ih i (hp i)
  | query q f ih => exact ih (H q) (hp _)

theorem netsOf_put (h : ∀ r', ix r' = some j → r' = r) (ω a l c) :
    netsOf (put ix r (some j)) (put w j a) (put e j l) (put ω j c) = put (netsOf ix w e ω) r (some ⟨c, a, l⟩) := by
  funext r'
  by_cases hr : r' = r
  · simp only [hr, netsOf, put_same, Option.map_some]
  · simp only [netsOf, put_ne _ _ hr]
    cases hi : ix r' with
    | none => rfl
    | some i => simp only [Option.map_some, put_ne _ _ (show i ≠ j from fun e => hr (h _ (e ▸ hi)))]

theorem RelOk.mono {o} (h : RelOk b votes o) (h1 : ∀ i ∈ b.corrupt, i ∈ b'.corrupt) (h2 : ∀ v ∈ votes, v ∈ new) :
    RelOk b' new o :=
  h.imp fun v h => ⟨h2 v h.1, h.2.1, fun i hi => (h.2.2 i hi).imp (h1 i) (voted_mono h2)⟩

theorem Inv.view (g : Inv H pk n ix x w e b votes rel) (hj : ix r = some j) {a c a' c'}
    (h : Same r votes (e j) a c a' c') : view ix votes e j a c a' c' := fun r' hr => g.inj r r' j hj hr ▸ h

theorem Inv.const (g : Inv H pk n ix x w e b votes rel) (a : Rat) :
    Dom n (Masks.view ix votes e) x w (fun _ => a) fun _ => a := by
  refine Dom.const (fun j _ => ?_) a
  by_cases h : ∃ r, ix r = some j
  · obtain ⟨r, hj⟩ := h
    have ⟨h1, h2⟩ := g.vals r j hj
    cases hs : G.silent votes (e j) r with
    | none => exact ⟨id, fun _ _ => id, fun c => g.view hj
        (same_id (fun i hi => (h2 i hi (.inr (silent_none.1 hs))).trans (h1 i hi).symm) c)⟩
    | some h => exact ⟨G.remask votes r h (w j) (x j), remask_inj h, fun c => g.view hj
        (same_remask hs (fun i m hi => (h2 i hi (.inl m)).trans (h1 i hi).symm) c)⟩
  · exact ⟨id, fun _ _ => id, fun _ r hr => (h ⟨r, hr⟩).elim⟩

theorem Inv.grow (g : Inv H pk n ix x w e b votes rel) (h : Grows b b') : Inv H pk n ix x w e b' votes rel := by
  have tr {r i} (hv : G.voted votes r i = true) : truth b r i = truth b' r i := by
    obtain ⟨v, m, rfl, -⟩ := voted_iff.1 hv
    unfold truth; rw [h.sessions _ (g.ok v m).1.1]
  exact ⟨g.lt, g.inj, fun v m => have o := g.ok v m; ⟨⟨by rw [h.sessions _ o.1.1]; exact o.1.1, o.1.2⟩, o.2⟩,
    fun j i m => h.corrupt i (g.bad j i m), fun r j hj => have v := g.vals r j hj;
      ⟨fun i hi => (v.1 i hi).trans (tr hi), fun i hi d => (v.2 i hi d).trans (tr hi)⟩,
    fun o m => (g.rel o m).mono h.corrupt fun _ => id⟩

theorem Inv.touch (g : Inv H pk n ix x w e b votes rel) (h : ix r = none) (a) :
    Inv H pk (n + 1) (put ix r (some n)) (put x n a) (put w n a) (put e n []) b votes rel := by
  have cs {r' j} (hj : put ix r (some n) r' = some j) : (r' = r ∧ j = n) ∨ (ix r' = some j ∧ j < n) := by
    unfold put at hj; split at hj
    · exact .inl ⟨‹_›, (Option.some.inj hj).symm⟩
    · exact .inr ⟨hj, g.lt _ _ hj⟩
  refine ⟨fun r' j hj => by rcases cs hj with h | h <;> omega, fun r1 r2 j h1 h2 => ?_,
    fun v m => ⟨(g.ok v m).1, ?_⟩, fun j => ?_, fun r' j hj => ?_, g.rel⟩
  · rcases cs h1 with h1 | h1 <;> rcases cs h2 with h2 | h2
    · exact h1.1.trans h2.1.symm
    · omega
    · omega
    · exact g.inj _ _ _ h1.1 h2.1
  · unfold put; split
    · nofun
    · exact (g.ok v m).2
  · unfold put; split
    · nofun
    · exact g.bad j
  · rcases cs hj with ⟨rfl, -⟩ | hj
    · have no {i} (hv : G.voted votes r' i = true) : False := by
        obtain ⟨v, m, rfl, -⟩ := voted_iff.1 hv
        exact (g.ok v m).2 h
      exact ⟨fun _ hv => (no hv).elim, fun _ hv => (no hv).elim⟩
    · simpa only [put_ne _ _ (Nat.ne_of_lt hj.2)] using g.vals _ _ hj.1

variable {ρ : Type} {V₁ : ρ → Mid G → Rat} {V₂ : ρ → Middle G → Core G → Rat} {ans : Vs G → Ms G → ρ}

/-- A step in a request that has been touched. -/
theorem step_old (ih : ∀ a, Below H pk (V₁ a) (V₂ a)) (g : Inv H pk n ix x w e b votes rel) (t : Tab ix tb)
    (mv : Move H pk b r votes new extra vf) (hj : ix r = some j)
    (ha : ∀ e a c a' c', Same r new (extra ++ e) a c a' c' → ans a c = ans a' c') :
    Dom n (view ix votes e) x w (fun ω => V₁ (ans (truth b r) (ω j)) ⟨b, new, tb ω⟩) fun ω =>
      ex H ((G.settle r votes new ⟨ω j, w j, e j⟩ (extra ++ e j) (vf (w j))).simulate (core G k pk) ⟨b, rel⟩)
        fun o => V₂ (ans o.1.value o.1.masks) ⟨new, put (netsOf ix w e ω) r (some o.1)⟩ o.2 := by
  have ok : ∀ v ∈ new, VoteOk H pk b v ∧ ix v.req ≠ none := fun v m =>
    (mv.fresh v m).elim (g.ok v) fun h => ⟨h.2.1, by rw [h.1, hj]; nofun⟩
  obtain ⟨w', Ψ, rel', h1, h2, h3, h4, h5⟩ :=
    settle_spec H k pk mv (fun v m => (ok v m).1) (g.bad j) (g.vals r j hj).2 rel
  have lt := g.lt r j hj
  have g' : Inv H pk n ix (put x j (truth b r)) (put w j w') (put e j (extra ++ e j)) b new rel' := by
    refine ⟨g.lt, g.inj, ok, fun j' => ?_, fun r' j' hj' => ?_,
      fun o m => (h5 o m).elim (fun m => (g.rel o m).mono (fun _ => id) mv.sub) id⟩
    · unfold put; split
      · exact fun i m => (List.mem_append.1 m).elim (mv.bad i) (g.bad j i)
      · exact g.bad j'
    by_cases c : j' = j
    · rw [c, g.inj r' r j (c ▸ hj') hj, put_same, put_same, put_same]; exact ⟨fun _ _ => rfl, h4⟩
    have old {i} (h : G.voted new r' i = true) : G.voted votes r' i = true :=
      (mv.voted h).resolve_right fun h => c (Option.some.inj (by rw [← hj', h.1, hj]))
    have v := g.vals r' j' hj'
    simp only [put_ne _ _ c]
    exact ⟨fun i hi => v.1 i (old hi), fun i hi d => v.2 i (old hi) (d.imp id fun d o m => (d o m).imp id old)⟩
  have d1 := Dom.answer (R := view ix new (put e j (extra ++ e j))) lt ans
    (fun a c a' c' h => ha (e j) _ _ _ _ (by simpa only [put_same] using h r hj)) fun a => ih a g' t
  have d2 := d1.coarser (R := view ix votes e) fun j' _ a c a' c' h r' hr =>
    ⟨fun i hi => (h r' hr).y i (voted_mono mv.sub hi), fun i hi => (h r' hr).out i (by
      unfold put; split
      · rename_i c; exact List.mem_append_right _ (c ▸ hi)
      · exact hi)⟩
  have d3 := Dom.shift lt Ψ h2 (fun c => g.view hj (h3 c)) d2
  have d0 (V : (Nat → Ms G) → Rat) : Dom n (view ix votes e) x (put x j (truth b r)) V V := fun u _ hu =>
    Hid.tape_mono _ fun ω => by
      rw [hu.put (x := x) (ω := ω) (g.view hj (same_id (g.vals r j hj).1 (ω j))), put_self]; exact Rat.le_refl
  refine ((d0 _).trans d3).eq (fun ω => by rw [put_same]) fun ω => ?_
  rw [h1, ex_pure, put_same, put_same]
  dsimp only
  rw [← netsOf_put (fun r' h => g.inj r' r j h hj), ← hj, put_self]

theorem avg_matrix (f : Ms G → Rat) : (avg fun m : Vector (Vector G.Word G.n) G.n => f fun p => m[p.1][p.2]) = avg f :=
  avg_bij (fun (m : Vector (Vector G.Word G.n) G.n) (p : G.Party × G.Party) => m[p.1][p.2])
    (fun _ _ h => Vector.ext fun i hi => Vector.ext fun j hj => congrFun h (⟨i, hi⟩, ⟨j, hj⟩))
    (fun c => ⟨.ofFn fun i => .ofFn fun j => c (i, j), by funext p; simp⟩) f

theorem step (ih : ∀ a, Below H pk (V₁ a) (V₂ a)) (g : Inv H pk n ix x w e b votes rel) (t : Tab ix tb)
    (mv : Move H pk b r votes new extra vf) (ans : Vs G → Ms G → ρ)
    (ha : ∀ e a c a' c', Same r new (extra ++ e) a c a' c' → ans a c = ans a' c') {f : Edges G → Rat} (lz : Lazy f)
    (hf : ∀ tb (c : Ms G), (∀ p, tb.lookup (r, p) = some (c p)) → f tb = V₁ (ans (truth b r) c) ⟨b, new, tb⟩) :
    Dom n (view ix votes e) x w (fun ω => f (tb ω)) fun ω =>
      ex H ((G.getNet (S := G.CoreApi) ⟨votes, netsOf ix w e ω⟩ r).simulate (core G k pk) ⟨b, rel⟩) fun a =>
      ex H ((G.settle r votes new a.1 (extra ++ a.1.exposed) (vf a.1.value)).simulate (core G k pk) a.2)
        fun o => V₂ (ans o.1.value o.1.masks) ⟨new, put (netsOf ix w e ω) r (some o.1)⟩ o.2 := by
  cases hj : ix r with
  | some j =>
    refine (step_old (k := k) ih g t mv hj ha).eq (fun ω => hf _ _ fun p => by rw [t, hj]; rfl) fun ω => ?_
    have : netsOf ix w e ω r = some ⟨ω j, w j, e j⟩ := by rw [netsOf, hj]; rfl
    simp only [getNet, this, pure_eq, simulate_pure, ex_pure]
  | none =>
    have mem (p : G.Party × G.Party) : p ∈ (Enum.elems : List _) := by
      obtain ⟨i, e⟩ := exists_index p; exact e ▸ List.getElem_mem _
    have t' : Tab (put ix r (some n)) fun ω => block r Enum.elems (ω n) (tb ω) := fun ω r' p => by
      simp only [lookup_block, mem, and_true, put, t ω]; split <;> rfl
    have d := step_old (k := k) ih (g.touch hj fun _ => G.zeros) t' mv (put_same _ _ _) ha
    refine (Dom.new (R := view ix votes e) d fun j lt => ?_).eq (fun ω => ?_) fun ω => ?_
    · have this (r') : put ix r (some n) r' = some j ↔ ix r' = some j := by
        unfold put; split
        · rename_i c; rw [c, hj]; simp only [Option.some.injEq, reduceCtorEq, iff_false]; omega
        · rfl
      unfold view
      simp only [this, put_ne _ _ (Nat.ne_of_lt lt)]
    · rw [lz.fill (r := r) (tb := tb ω) (fun p => by rw [t, hj]; rfl) Enum.elems]
      refine avg_congr fun c => ?_
      rw [put_same, ← hf _ c fun p => by rw [lookup_block, ite_eq_left ⟨rfl, mem p⟩]]
      refine lz.ext _ _ fun ⟨r', p⟩ => ?_
      rw [lookup_block, lookup_block, t, t]
      cases h : ix r' with
      | none => rfl
      | some j => simp only [Option.map_some, put_ne _ _ (Nat.ne_of_lt (g.lt _ _ h))]
    · have : netsOf ix w e ω r = none := by rw [netsOf, hj]; rfl
      have S := (((samples_random G.C.P.lam).vec (7 + G.n)).vec G.n).vec G.n
      simp only [getNet, this, bind_eq, pure_eq, simulate_bind, simulate_pure, ex_bind, ex_pure, S.simulate, S.ex, put_same,
        netsOf_put (r := r) fun r' h => (Nat.lt_irrefl n (g.lt r' n h)).elim, put_put]
      rw [← avg_matrix]

variable (H k pk)

def Step (q : MidQ G) : Prop :=
  ∀ (V₁ : G.MidApi.R q → Mid G → Rat) (V₂ : G.MidApi.R q → Middle G → Core G → Rat),
    (∀ a, Below H pk (V₁ a) (V₂ a)) → (∀ a b v, Lazy fun tb => V₁ a ⟨b, v, tb⟩) →
    Below H pk (fun s => ex H (mid G k pk q s) fun o => V₁ o.1 o.2)
      fun m s => ex H ((G.middle pk q m).simulate (core G k pk) s) fun o => V₂ o.1.1 o.1.2 o.2

theorem step_base (q) : Step H k pk (.base q) := by
  intro V₁ V₂ ih _ n ix x w e b votes rel tb g t
  simp only [mid, middle, simulate_query, core, bind_eq, pure_eq, ex_bind, ex_pure, simulate_pure]
  exact dom_ex (base_grows k pk q b) fun a h => ih a.1 (g.grow h) t

theorem step_mask (r i j) : Step H k pk (.mask r i j) := by
  intro V₁ V₂ ih lz n ix x w e b votes rel tb g t
  simp only [mid, middle, simulate_query, core, base, bind_eq, pure_eq, ex_bind, ex_pure]
  by_cases c : i ∈ b.corrupt
  · simp only [c, not_true_eq_false, ite_true, ite_false, ex_bind, ex_pure, simulate_bind, simulate_pure]
    have mv : Move H pk b r votes votes [i] fun x => put x i (truth b r i) :=
      ⟨fun _ => id, fun _ => .inl, by simpa using c, fun x o => by
        simp only [put, List.mem_singleton]; split <;> simp only [*]⟩
    exact step (k := k) ih g t mv (fun _ c => c (G.pair i j)) (fun _ _ _ _ _ s => s.out i List.mem_cons_self j)
      (Lazy.lazily H (ex_word H) (r, G.pair i j) (f := fun o => V₁ o.1 ⟨b, votes, o.2⟩) fun a => lz a b votes)
      fun tb c h => ex_hit H (h _) _
  · simp only [c, not_false_eq_true, ite_true, ite_false]; exact ih _ g t

theorem step_round1 (sid i Q msg) : Step H k pk (.round1 sid i Q msg) := by
  intro V₁ V₂ ih lz n ix x w e b votes rel tb g t
  simp only [mid, middle, simulate_query, core, bind_eq, pure_eq, ex_bind, ex_pure]
  cases hs : b.sessions.lookup sid with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, not_false_eq_true, true_or, ite_true]
    exact ih _ g t
  | some s =>
    simp only [Option.isSome_some, Bool.true_and, decide_eq_true_eq, Classical.not_not]
    by_cases c : i ∈ b.corrupt ∨ ¬ Q[i] ∨ ¬ G.isQuorum sid Q
    · simp only [ite_eq_left c]; exact ih _ g t
    have dg (f) : ex H (((G.C.digest pk msg).lift fun q => ask (S := G.CoreApi) (.base (.ro q))).simulate (core G k pk) ⟨b, rel⟩) f =
      f (val H (G.C.digest pk msg), ⟨b, rel⟩) := rfl
    simp only [ite_eq_right c, simulate_bind, ex_bind, dg, ex_val H (noCoin_digest _ _ _)]
    clear dg
    generalize hm : val H (G.C.digest pk msg) = mu
    by_cases c' : (G.records && votes.any fun v => v.req.sid = sid ∧ v.party = i ∧ v.req.mu ≠ mu) = true
    · simp only [ite_eq_left c']; exact ih _ g t
    simp only [ite_eq_right c', simulate_bind, simulate_pure, ex_bind, ex_pure]
    have mv : Move H pk b ⟨sid, Q, mu⟩ votes (⟨⟨sid, Q, mu⟩, i, msg⟩ :: votes) [] id :=
      ⟨fun _ => List.mem_cons_of_mem _, List.forall_mem_cons.2 ⟨.inr ⟨rfl, ⟨Option.isSome_iff_exists.2 ⟨s, hs⟩, hm⟩,
        List.mem_filter.2 ⟨List.mem_finRange _, Classical.byContradiction fun h => c (.inr (.inl h))⟩, fun h => c (.inl h)⟩,
        fun _ => .inl⟩, nofun, fun _ _ => rfl⟩
    refine step (k := k) ih g t mv (fun x c => some (answerOf ⟨sid, Q, mu⟩ i x c))
      (fun _ _ _ _ _ s => congrArg _ (s.y i (voted_iff.2 ⟨_, List.mem_cons_self, rfl, rfl⟩)))
      (lazy_edges H ⟨sid, Q, mu⟩ i ((G.members Q).filter (· ≠ i))
        (f := fun o => V₁ (some (G.round1 s.2[i] i Q mu o.1)) ⟨b, ⟨⟨sid, Q, mu⟩, i, msg⟩ :: votes, o.2⟩) fun _ => by dsimp only; exact lz _ _ _)
      fun tb c h => ?_
    rw [ex_edges H h]
    simp only [answerOf, truth, hs]
    rfl

variable {H pk} in
theorem Inv.wins (g : Inv H pk n ix x w e b votes rel) {W} (h : WinsMid pk H b votes W) : WinsCore pk H ⟨b, rel⟩ W := by
  have key {sid mu} : (∃ msg, (sid, msg, mu) ∈ rel) → ∃ r ∈ G.complete b.corrupt votes, r.sid = sid ∧ r.mu = mu := by
    rintro ⟨msg, m⟩
    obtain ⟨v, hv, e, d⟩ := g.rel _ m
    cases e
    exact ⟨v.req, List.mem_filter.2 ⟨List.mem_map_of_mem hv, List.all_eq_true.2 fun i hi =>
      Bool.or_eq_true_iff.2 ((d i hi).imp decide_eq_true id)⟩, rfl, rfl⟩
  refine ⟨fun o m => ?_, fun _ _ _ a b => h.1 _ _ _ (key a) (key b), fun L hL => h.2 L fun y hy =>
    (hL y hy).imp id fun ⟨sid, s, h1, h2, h3⟩ => ⟨sid, s, h1, key h2, h3⟩⟩
  obtain ⟨v, hv, rfl, -⟩ := g.rel o m
  exact (g.ok v hv).1.2

theorem below {α : Type} (W : α → G.C.Signed → Prop) (B : Prog G.MidApi α) :
    Below H pk (fun s => ex H (B.simulate (mid G k pk) s) fun r => ind (WinsMid pk H r.2.base r.2.votes (W r.1)))
      fun m s => ex H ((B.simulate (G.middle pk) m).simulate (core G k pk) s) fun r => ind (WinsCore pk H r.2 (W r.1.1)) := by
  induction B with
  | pure a =>
    intro n ix x w e b votes rel tb g t
    exact (g.const (ind (WinsCore pk H ⟨b, rel⟩ (W a)))).le (fun _ => ind_mono g.wins) fun _ => Rat.le_refl
  | unif m f ih =>
    intro n ix x w e b votes rel tb g t
    simp only [simulate_unif, ex_unif]
    exact dom_avg fun i => ih i g t
  | query q f ih =>
    have s : Step H k pk q := by
      cases q
      · exact step_base H k pk _
      · exact step_mask H k pk _ _ _
      · exact step_round1 H k pk _ _ _ _
    have := s _ _ ih fun a => lazy_run H k pk (fun a b v => ind (WinsMid pk H b v (W a))) (f a)
    simp only [simulate_query, simulate_bind, ex_bind]
    exact this

end Masks

theorem maskHop (G : Group) [GF.IsField G.C.P.lam] (_ : G.f < G.t) : MaskHop G := by
  intro α H k pk B W
  have g : Masks.Inv H pk 0 (fun _ => none) (fun _ _ => G.zeros) (fun _ _ => G.zeros) (fun _ => []) {} [] [] :=
    ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  exact (Masks.below H k pk W B g (tb := fun _ => []) fun _ _ _ => rfl).start

end Faest.Thr
