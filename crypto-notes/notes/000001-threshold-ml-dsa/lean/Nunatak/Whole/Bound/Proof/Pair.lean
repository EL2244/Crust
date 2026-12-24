import Nunatak.Whole.Bound.Statement
import Nunatak.Whole.Bound.Proof.Others
import Nunatak.Whole.Bytes.Proof.Split
/-! # One pair is one run of the whole over bytes

The adversary of key generation's byte game for one pair, run on all that lies outside key generation, is the game of the whole
over bytes with the forger for that pair. -/
noncomputable section
namespace Nunatak.Whole.Bound
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Engine.Keygen.Bind (wireOn draws)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

section General
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {p : Prog Q R α}
theorem serve_clear {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, o x = false → (h x s).Calls o' 0)
    (hp : p.Calls o 0) (s : σ) : (p.serve h s).Calls o' 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact bind0 (hh x s (by simpa using hp.1)) fun r => ih r.1 ((hp.2 r.1).mono (Nat.sub_le _ _)) r.2
theorem serve_idle {h : (x : Q) → σ → Prog Q R (R x × σ)} {s : σ} (hh : ∀ x, o x = false → h x s = (·, s) <$> call x)
    (hp : p.Calls o 0) : p.serve h s = (·, s) <$> p := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind]; exact congrArg _ (funext fun b => ih b (hp b))
  | hc x k ih =>
    simp only [serve_seq, serve_call, hh x (by simpa using hp.1), bind_map_left, map_bind]
    exact congrArg _ (funext fun b => ih b ((hp.2 b).mono (Nat.sub_le _ _)))
theorem via_idle {g : (x : Q) → Prog Q R (R x)} (hg : ∀ x, o x = false → g x = call x) (hp : p.Calls o 0) : p.via g = p := by
  have := serve_idle (h := fun x (s : Unit) => (·, s) <$> g x) (s := ()) (fun x hx => by rw [hg x hx]) hp
  rw [serve_still] at this
  simpa only [Functor.map_map, id_map'] using congrArg (Prod.fst <$> ·) this
theorem serve_congr_inv {Inv : σ → Prop} {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s, Inv s → h x s = h' x s)
    (hh : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : Inv s) : p.serve h s = p.serve h' s := by
  simpa only [id_eq, Prod.mk.eta, id_map'] using serve_abs_inv id (h' := h')
    (fun x s i => by simpa only [id_eq, Prod.mk.eta, id_map'] using e x s i) hh p hs
end General

variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Bind.Digest G κ) (k : ℕ)
theorem guard_cases (x : BindCall G κ L) : isRead x = false ∧ guard x = call x ∨ ∃ r, guard x = pure r := by
  rcases x with x | ρ | _ | _ | _ | _ | _
  case inr.share => exact .inr ⟨_, rfl⟩
  case inr.batch => exact .inr ⟨_, rfl⟩
  all_goals exact .inl ⟨rfl, rfl⟩
theorem guard_unread (x : BindCall G κ L) : (guard x).Calls isRead 0 := by
  rcases guard_cases x with ⟨h, e⟩ | ⟨r, e⟩ <;> rw [e]
  exacts [.call_zero h 0, trivial]
/-- The calls that the guard of the whole over bytes may refuse. -/
def isGuarded : Bytes.RunCall G κ L → Bool | .inl y => isReadBelow y | .inr _ => true
theorem guard_idle (shut) (x : Bytes.RunCall G κ L) (h : isGuarded x = false) : Bytes.guard (L' := L') shut x = call x := by
  rcases x with (x | _ | _ | _ | _ | _) | _ <;> first | rfl | cases h
theorem front_clear (x s) (hx : isRead x = false) : (front c D nm Mac prf expandA dg k x s).Calls isGuarded 0 :=
  (others_reads c D nm Mac prf expandA dg _ x s hx).via (k := 1) fun y => by
    rw [one_mul]; exact Prog.Calls.call (o := isGuarded) _
theorem front_length (x s) : Leaves (fun y => y.2.1.length = s.1.length + (Keygen.Bind.isStart x).toNat)
    (front c D nm Mac prf expandA dg k x s) := leaves_via (Keygen.Bind.others_length c D nm Mac prf expandA dg _ x s.1 s.2) _
theorem lift_serve (p : Bytes.ByteProg G κ L α) (u) :
    (p.via fun y => call (R := Bytes.RunReply G κ L L') (.inl y)).serve (Bytes.realRuns c D nm Mac prf expandA) u =
      p.serve (wireOn c D nm Mac prf expandA fun _ => draws) u := by
  rw [serve_via]
  congr 1
  funext y u
  rw [serve_call, Bytes.realRuns, Keygen.Bind.wire_host_eq]
  exact Keygen.Bind.via_oracle _ fun _ => rfl
theorem front_serve (p : Prog (BindCall G κ L) (BindReply G κ L) α) (s u) :
    (p.serve (front c D nm Mac prf expandA dg k) s).serve (Bytes.realRuns c D nm Mac prf expandA) u =
      (p.serve (Keygen.Bind.others c D nm Mac prf expandA dg (pairAt c k)) s).serve (wireOn c D nm Mac prf expandA fun _ => draws) u := by
  rw [← lift_serve, via_serve]
  rfl

/-- The front that passes each read of the pair on, whether or not its run has started. -/
def through : (x : BindCall G κ L) → Kept G κ L L' → Bytes.RunProg G κ L L' (BindReply G κ L x × Kept G κ L L')
  | .inr (.share j i), s => if j = pairAt c k i then (·, s) <$> Bytes.askRun (.share 0 i)
      else front c D nm Mac prf expandA dg k (.inr (.share j i)) s
  | .inr (.batch j i p x), s => if j = pairAt c k i then (·, s) <$> Bytes.askRun (.batch 0 i p x)
      else front c D nm Mac prf expandA dg k (.inr (.batch j i p x)) s
  | .inr (.link j i), s => if j = pairAt c k i then (·, s) <$> Bytes.askRun (.link 0 i)
      else front c D nm Mac prf expandA dg k (.inr (.link j i)) s
  | x, s => front c D nm Mac prf expandA dg k x s
theorem through_passes : Passes (paired G κ L c) (wired G κ L L') (through c D nm Mac prf expandA dg k) k 0 :=
  ⟨fun i s => by simp only [ask, serve_call, through, if_true], fun i p x s => by simp only [ask, serve_call, through, if_true],
    fun i s => by simp only [ask, serve_map, serve_call, through, if_true, Functor.map_map]⟩
theorem front_through (x) (s : Kept G κ L L') (h : ∀ i, pairAt c k i < s.1.length) :
    front c D nm Mac prf expandA dg k x s = through c D nm Mac prf expandA dg k x s := by
  obtain ⟨s, z⟩ := s
  rcases x with x | ρ | _ | ⟨j, i⟩ | ⟨j, i, p, x⟩ | ⟨j, i⟩ | _
  case inr.share | inr.batch | inr.link =>
    simp only [through]
    split
    · next e => simp only [front, Keygen.Bind.others, if_pos (And.intro e (e ▸ h i))]; rfl
    · rfl
  all_goals rfl

variable (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out) (C : Wire.Code F M L)
  (strong : Bool) [EarlyRule]
/-- What follows the first stage, under the front or above it. -/
theorem after_front (p : Nunatak.Key → Bool → BothProg (paired G κ L c) F M (.plain H expandA) (Bytes × Sig)) (s u)
    (h : Unkept c (pairAt c k) (s, u)) :
    Prod.fst <$> (Prod.fst <$> (after c e e' Fw H expandA C strong k p).serve (front c D nm Mac prf expandA dg k) s).serve
        (Bytes.realRuns c D nm Mac prf expandA) u =
      Prod.fst <$> (after (X := wired G κ L L') c e e' Fw H expandA C strong 0 fun pk b =>
        Prod.fst <$> (p pk b).serve (beside (front c D nm Mac prf expandA dg k)) s).serve (Bytes.realRuns c D nm Mac prf expandA) u := by
  by_cases both : pairAt c k (c + 1) < s.1.length ∧ pairAt c k (c + 2) < s.1.length
  · have all : ∀ i, pairAt c k i < s.1.length := fun i => by
      by_cases x : i = c + 1
      · exact x ▸ both.1
      · have := both.2
        simp only [pairAt, Keygen.Bind.pair, if_neg x, if_neg ((by decide : ∀ c : Party, c + 2 ≠ c + 1) c)] at this ⊢
        exact this
    have keep (x) (s : Kept G κ L L') (hs : ∀ i, pairAt c k i < s.1.length) :
        Leaves (fun r => ∀ i, pairAt c k i < r.2.1.length) (front c D nm Mac prf expandA dg k x s) :=
      leaves_mono (front_length c D nm Mac prf expandA dg k x s) fun r hr i => by have := hs i; omega
    rw [serve_congr_inv (front_through c D nm Mac prf expandA dg k) keep _ all, (through_passes c D nm Mac prf expandA dg k).after]
    congr 3
    funext pk b
    congr 1
    refine (serve_congr_inv (Inv := fun s : Kept G κ L L' => ∀ i, pairAt c k i < s.1.length) ?_ ?_ _ all).symm
    · rintro (x | x) s hs
      · simp only [beside, front_through c D nm Mac prf expandA dg k x s hs]
      · rfl
    · rintro (x | x) s hs
      exacts [leaves_via (keep x s hs) _, fun _ => hs]
  obtain ⟨s, z⟩ := s
  have none (i) (l : ¬ pairAt c k i < s.length) : Keygen.Bind.shareOf c u 0 i = none := by
    unfold Keygen.Bind.shareOf
    split
    · rfl
    rcases x : u[0]? with _ | r
    exacts [rfl, h.2 i (not_lt.1 l) r x]
  have e₂ (i) : ((wired G κ L L').share 0 i).serve (Bytes.realRuns c D nm Mac prf expandA) u = pure (Keygen.Bind.shareOf c u 0 i, u) := by
    simp only [Bytes.askRun, serve_call]; rfl
  have e₁ (i) : (((paired G κ L c).share k i).serve (front c D nm Mac prf expandA dg k) (s, z)).serve
      (Bytes.realRuns c D nm Mac prf expandA) u = pure ((Keygen.Bind.shareOf c u 0 i, s, z), u) := by
    rw [front_serve]
    simp only [ask, serve_call, Keygen.Bind.others, true_and]
    split
    · rfl
    next l =>
    rw [none i l, Keygen.Bind.host_eq]
    simp only [Keygen.Bind.hostOn, Keygen.Bind.shareOf, List.getElem?_eq_none (show (s.map _).length ≤ _ by simpa using l), Option.bind_none,
      ite_self, via_pure, map_pure, serve_pure]
  have lone (v : Keygen.Share) : Prod.fst <$> ((fun r => verdict H (.of v.key.1 v.key.2) r.1 r.2) <$>
      alone H expandA (p v.key false)).serve (front c D nm Mac prf expandA dg k) (s, z) =
      (fun r => verdict H (.of v.key.1 v.key.2) r.1 r.2) <$>
        alone H expandA (Prod.fst <$> (p v.key false).serve (beside (front c D nm Mac prf expandA dg k)) (s, z)) := by
    rw [serve_map, alone_serve]
    simp only [alone, via_map, aside_map, Functor.map_map]
  simp only [after_eq, serve_seq, map_bind, e₁, e₂, pure_bind]
  rcases x₁ : Keygen.Bind.shareOf c u 0 (c + 1) with _ | v₁ <;> rcases x₂ : Keygen.Bind.shareOf c u 0 (c + 2) with _ | v₂
  · rfl
  · dsimp only; rw [lone]
  · dsimp only; rw [lone]
  · exact absurd ⟨by_contra fun l => by simp [none _ l] at x₁, by_contra fun l => by simp [none _ l] at x₂⟩ both

variable (B : Forger (paired G κ L c) F M (.plain H expandA))
omit [EarlyRule] in
theorem onPair_one : (onPair c D nm Mac prf expandA dg k B).one =
    (fun r => ((if r.1.1.1 = k then 0 else 1, r.1.1, r.2), [])) <$>
      B.one.serve (front c D nm Mac prf expandA dg k) ([], fun _ => none) := by
  have h : B.one.Calls isRead 0 :=
    Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun x _ => (guard_unread x).map) (.none _ _) _
  refine (serve_idle (o := isGuarded) ?_ (serve_clear (front_clear c D nm Mac prf expandA dg k) h _).map).trans
    (Functor.map_map ..)
  rintro (x | x) hx
  · exact congrArg _ (guard_idle _ _ hx)
  · cases hx
omit [EarlyRule] in
theorem onPair_rest {W : World} (B : Forger (paired G κ L c) F M W) (y pk b) : (onPair c D nm Mac prf expandA dg k B).rest y pk b =
    Prod.fst <$> (B.two y.1.1 y.1.2 pk b).serve (beside (front c D nm Mac prf expandA dg k)) y.2 := by
  simp only [onPair]
  congr 2
  funext x s
  rcases x with x | x <;> rfl
omit [EarlyRule] in
theorem onPair_two (j y pk b) : (onPair c D nm Mac prf expandA dg k B).two j y pk b =
    Prod.fst <$> (B.two y.1.1 y.1.2 pk b).serve (beside (front c D nm Mac prf expandA dg k)) y.2 := by
  have h : (B.two y.1.1 y.1.2 pk b).Calls (Sum.elim isRead fun _ => false) 0 :=
    two_calls B _ _ pk b (o := fun _ => false) guard_unread (Prog.Calls.of_le (by rintro (_ | _) h <;> exact h) (.none _ _))
  rw [Forger.two, onPair_rest]
  refine via_idle (o := Sum.elim isGuarded fun _ => false) ?_ (serve_clear ?_ h _).map
  · rintro (x | x) hx
    · exact (congrArg (Prog.via _) (guard_idle _ _ hx)).trans (via_call ..)
    · rfl
  · rintro (x | x) s hx
    exacts [calls_inl (front_clear c D nm Mac prf expandA dg k x s hx), (Prog.Calls.call_zero rfl 0).map]
theorem pair_le : Keygen.Wire.realPr D nm Mac prf c expandA (Keygen.Bind.onePair c D nm Mac prf expandA dg (pairAt c k)
      ((fun y => y.1 = k ∧ y.2) <$> outside c e e' Fw expandA H C strong B)) ≤
    Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0} (onPair c D nm Mac prf expandA dg k B) := by
  have rhs : Prod.fst <$> (outer c e e' Fw H expandA C strong {0} (onPair c D nm Mac prf expandA dg k B)).serve
      (Bytes.realRuns c D nm Mac prf expandA) [] = (B.one.serve (Keygen.Bind.others c D nm Mac prf expandA dg (pairAt c k))
        ([], fun _ => none)).serve (wireOn c D nm Mac prf expandA fun _ => draws) [] >>= fun r => Prod.fst <$>
          (restOf c e e' Fw H expandA C strong (onPair c D nm Mac prf expandA dg k B) {0}
            ((if r.1.1.1.1 = k then 0 else 1, r.1.1.1, r.1.2), [])).serve (Bytes.realRuns c D nm Mac prf expandA) r.2 := by
    have one := (congrArg (Prog.serve (Bytes.realRuns c D nm Mac prf expandA) · []) (onPair_one c D nm Mac prf expandA dg k H B)).trans
      ((serve_map ..).trans (congrArg _ (front_serve c D nm Mac prf expandA dg k ..)))
    exact (outer_serve c e e' Fw H expandA C strong (onPair c D nm Mac prf expandA dg k B) {0}
      (Bytes.realRuns c D nm Mac prf expandA) []).trans ((congrArg (· >>= _) one).trans (bind_map_left ..))
  rw [Keygen.Bind.wire_realPr_eq, Bytes.chance, Bytes.realPr, rhs]
  refine Prog.Below.pr ?_ _
  rw [Keygen.Bind.onePair, serve_map, Functor.map_map]
  refine (Prog.Below.map _ (B := fun r => r.1.1) fun _ h => h.1).trans ?_
  have o : outside c e e' Fw expandA H C strong B = B.one >>= fun r =>
      (r.1.1, ·) <$> after c e e' Fw H expandA C strong r.1.1 (B.two r.1.1 r.1.2) := rfl
  rw [o, map_bind, serve_seq, serve_seq, map_bind]
  have inv : Leaves (fun r => Unkept c (pairAt c k) (r.1.2, r.2)) ((B.one.serve (Keygen.Bind.others c D nm Mac prf expandA dg (pairAt c k))
      ([], fun _ => none)).serve (wireOn c D nm Mac prf expandA fun _ => draws) []) := by
    rw [serve_serve_pair]
    exact leaves_map _ (leaves_serve (others_unkept c D nm Mac prf expandA dg _) _ ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩)
  refine below_leaves inv fun r hr => ?_
  by_cases x : r.1.1.1.1 = k
  · rw [restOf, if_pos ⟨if_pos x, nofun⟩, if_pos x]
    have two := funext₂ (onPair_two c D nm Mac prf expandA dg k H B 0 (r.1.1.1, r.1.2))
    dsimp only at two ⊢
    rw [two, ← after_front c D nm Mac prf expandA dg k e e' Fw H C strong _ _ _ hr, ← front_serve, x]
    simp only [serve_map, Functor.map_map]
    exact Prog.Below.map _ fun _ h => h.2
  · refine (below_of_leaves.2 ?_).trans (false_below _)
    simp only [serve_map, Functor.map_map]
    exact leaves_map _ (leaves_all (fun _ h => x h.1) _)
end Nunatak.Whole.Bound
