import QuorumLock.Proof.Hiding.Programming
/-! # The real game as a tree over one table -/
open Finset
open scoped BigOperators ENNReal
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params}

structure TreeState (P : Params) where
  ψ : P.Slot → Option P.Known := fun _ => none
  voted : P.Slot → P.Honest → Option (P.Msg × P.Payload × P.Salt × (P.Kind → Bool)) := fun _ _ => none
  mz : P.Slot → P.Honest → P.Kind → Bool := fun _ _ _ => false

def TreeState.votes (ts : TreeState P) (s : P.Slot) : P.Honest → Option P.Msg := fun i => (ts.voted s i).map (·.1)

abbrev TableRead (P : Params) := Read P.Input P.Label (P.Salt × P.Payload)
abbrev TableTree (P : Params) := Alg (TableRead P) (P.Salt × P.Payload) Bool

def shiftP (p : P.Payload) : Equiv.Perm (P.Salt × P.Payload) := Equiv.prodCongr (Equiv.refl _) (Equiv.subRight p)

def permK (p : P.Payload) : P.Kind → Equiv.Perm (P.Salt × P.Payload)
  | .inr (.inr ()) => shiftP p
  | _ => 1

def cellOf (φ : P.Slot → P.Free) (H : P.Slot × P.Msg → Fin P.K → P.F) (ψ : P.Known) (s : P.Slot) (g : P.Msg)
    (sa : P.Salt) (i : P.Honest) (k : P.Kind) : P.LockInput :=
  (s, g, sa, i.1, k, P.val ψ (φ s) (H (s, g)) i.1 k)

def rdK (c : P.LockInput) (l : P.Label) (π : Equiv.Perm (P.Salt × P.Payload)) (planted : Bool) : TableRead P :=
  if planted then .inr (l, .inr c, π) else .inl (.inr c)

theorem readAt_rdK (c : P.LockInput) (l : P.Label) (π : Equiv.Perm (P.Salt × P.Payload)) (b : Bool) :
    readAt (rdK c l π b) = .inr c := by
  unfold rdK; split_ifs <;> rfl

noncomputable def drawn (H : P.Slot × P.Msg → Fin P.K → P.F) (votes : P.Honest → Option P.Msg) (s : P.Slot) (i : P.Honest)
    (g : P.Msg) : P.Kind → Bool := by
  classical exact fun k => decide (¬ Determined H (Function.update votes i (some g)) s g k)

def mzVote : P.Kind → Bool
  | .inl _ => false
  | .inr _ => true

def TreeState.mark (ts : TreeState P) (s : P.Slot) (i : P.Honest) (k : P.Kind) : TreeState P :=
  { ts with mz := Function.update ts.mz s (Function.update (ts.mz s) i (Function.update (ts.mz s i) k true)) }

noncomputable def hlRead (φ : P.Slot → P.Free) (H : P.Slot × P.Msg → Fin P.K → P.F) (ts : TreeState P) (c : P.LockInput) :
    Option (P.Label × Equiv.Perm (P.Salt × P.Payload)) := by
  classical exact
  match c with
  | (s, g, sa, i, kk, y) =>
    if hi : i ∉ P.Corrupt then
      match ts.ψ s, ts.voted s ⟨i, hi⟩ with
      | some ψ, some (g', p, sa', u) =>
        if g' = g ∧ sa' = sa ∧ u kk = true ∧ y = P.val ψ (φ s) (H (s, g)) i kk ∧ ts.mz s ⟨i, hi⟩ kk = false then
          some ((s, ⟨i, hi⟩, some kk), permK p kk)
        else none
      | _, _ => none
    else none

noncomputable def realTree (φ : P.Slot → P.Free) (H : P.Slot × P.Msg → Fin P.K → P.F) (seed : P.Honest → P.Seed) :
    Alg (Query P) (Answer P) Bool → TreeState P → TableTree P
  | .ret b, _ => .ret b
  | .ask (.saltHash c) k, ts => .ask (.inl (.inl c)) fun o => realTree φ H seed (k { salt := o.1 }) ts
  | .ask (.lockHash c) k, ts =>
    match hlRead φ H ts c with
    | some (l, π) => .ask (.inr (l, .inr c, π)) fun o => realTree φ H seed (k { out := o.2 }) (ts.mark l.1 l.2.1 c.2.2.2.2.1)
    | none => .ask (.inl (.inr c)) fun o => realTree φ H seed (k { out := o.2 }) ts
  | .ask (.multHash s g) k, ts => realTree φ H seed (k { mults := H (s, g) }) ts
  | .ask (.deal s ψ) k, ts =>
    if ts.ψ s = none then realTree φ H seed (k {}) { ts with ψ := Function.update ts.ψ s (some ψ) } else realTree φ H seed (k {}) ts
  | .ask (.lock s i g p) k, ts =>
    match ts.ψ s, ts.voted s i with
    | some ψ, none =>
      .ask (.inr ((s, i, none), .inl (s, seed i, i.1, g, p), 1)) fun os =>
        .ask (rdK (cellOf φ H ψ s g os.1 i (.inr (.inl ()))) (s, i, some (.inr (.inl ()))) 1
            (drawn H (ts.votes s) s i g (.inr (.inl ())))) fun oc =>
          .ask (rdK (cellOf φ H ψ s g os.1 i (.inr (.inr ()))) (s, i, some (.inr (.inr ()))) (shiftP p)
              (drawn H (ts.votes s) s i g (.inr (.inr ())))) fun op =>
            realTree φ H seed (k { vote := some ⟨os.1, fun b => P.combined ψ (φ s) (H (s, g)) (P.x i.1) b, oc.2, p + op.2⟩ })
              { ts with voted := Function.update ts.voted s (Function.update (ts.voted s) i (some (g, p, os.1, drawn H (ts.votes s) s i g))),
                        mz := Function.update ts.mz s (Function.update (ts.mz s) i mzVote) }
    | _, _ => realTree φ H seed (k {}) ts
  | .ask (.tag s i j) k, ts =>
    match ts.ψ s, ts.voted s i with
    | some ψ, some (g, _, sa, u) =>
      .ask (rdK (cellOf φ H ψ s g sa i (.inl j)) (s, i, some (.inl j)) 1 (u (.inl j) && !ts.mz s i (.inl j))) fun o =>
        realTree φ H seed (k { out := o.2 }) (ts.mark s i (.inl j))
    | _, _ => realTree φ H seed (k {}) ts

def Tracks (T : P.Input → P.Salt × P.Payload) (seed : P.Honest → P.Seed) (ts : TreeState P) (st : State P) : Prop :=
  ts.ψ = st.ψ ∧ ∀ s i, (ts.voted s i).map (fun x => (x.1, x.2.1)) = st.voted s i ∧
    ∀ g p sa u, ts.voted s i = some (g, p, sa, u) → sa = (T (.inl (s, seed i, i.1, g, p))).1

theorem Tracks.mark {T : P.Input → P.Salt × P.Payload} {seed : P.Honest → P.Seed} {ts : TreeState P} {st : State P} (h : Tracks T seed ts st)
    (s : P.Slot) (i : P.Honest) (k : P.Kind) : Tracks T seed (ts.mark s i k) st := h

theorem realTree_run (φ : P.Slot → P.Free) (H : P.Slot × P.Msg → Fin P.K → P.F) (seed : P.Honest → P.Seed)
    (T : P.Input → P.Salt × P.Payload) :
    ∀ (B : Alg (Query P) (Answer P) Bool) (ts : TreeState P) (st : State P), Tracks T seed ts st →
      (realTree φ H seed B ts).run (fun q => T (readAt q)) = runWith (World.step ⟨φ, H, T, seed⟩) B st
  | .ret _, _, _, _ => rfl
  | .ask (.saltHash c) k, ts, st, h => by
    simp only [realTree, Alg.run_ask, runWith, World.step]
    exact realTree_run φ H seed T _ ts st h
  | .ask (.lockHash c) k, ts, st, h => by
    simp only [realTree, runWith, World.step]
    cases hr : hlRead φ H ts c with
    | none => exact realTree_run φ H seed T _ ts st h
    | some lp =>
      obtain ⟨l, π⟩ := lp
      exact realTree_run φ H seed T _ _ st (h.mark _ _ _)
  | .ask (.multHash s g) k, ts, st, h => by
    simp only [realTree, runWith, World.step]
    exact realTree_run φ H seed T _ ts st h
  | .ask (.deal s ψ) k, ts, st, h => by
    simp only [realTree, runWith, World.step]
    rw [h.1]
    split_ifs with h0
    · refine realTree_run φ H seed T _ _ _ ⟨?_, h.2⟩
      simp
    · exact realTree_run φ H seed T _ ts st h
  | .ask (.lock s i g p) k, ts, st, h => by
    obtain ⟨hψ, hv⟩ := h
    have hvi := (hv s i).1
    simp only [realTree, runWith, World.step]
    rw [← hψ]
    cases hp : ts.ψ s with
    | none => exact realTree_run φ H seed T _ ts st ⟨hψ, hv⟩
    | some ψ =>
      cases ht : ts.voted s i with
      | some x =>
        rw [ht] at hvi
        have hv' : st.voted s i = some (x.1, x.2.1) := hvi.symm
        rw [hv']
        exact realTree_run φ H seed T _ ts st ⟨hψ, hv⟩
      | none =>
        rw [ht] at hvi
        have hv' : st.voted s i = none := hvi.symm
        rw [hv']
        simp only [Alg.run_ask, readAt_rdK]
        refine realTree_run φ H seed T _ _ _ ⟨rfl, fun s' i' => ?_⟩
        by_cases hs : s' = s
        · subst hs
          by_cases hi : i' = i
          · subst hi
            simp only [Function.update_self, Option.map_some, true_and]
            intro g1 p1 sa u h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl, rfl, -⟩ := h1
            rfl
          · simp only [Function.update_self, Function.update_of_ne hi]
            exact hv s' i'
        · simp only [Function.update_of_ne hs]
          exact hv s' i'
  | .ask (.tag s i j) k, ts, st, h => by
    obtain ⟨hψ, hv⟩ := h
    have hvi := (hv s i).1
    have hsa := (hv s i).2
    simp only [realTree, runWith, World.step]
    rw [← hψ]
    cases hp : ts.ψ s with
    | none => exact realTree_run φ H seed T _ ts st ⟨hψ, hv⟩
    | some ψ =>
      cases ht : ts.voted s i with
      | none =>
        rw [ht] at hvi
        have hv' : st.voted s i = none := hvi.symm
        rw [hv']
        exact realTree_run φ H seed T _ ts st ⟨hψ, hv⟩
      | some x =>
        obtain ⟨g, p, sa, u⟩ := x
        rw [ht] at hvi
        have hv' : st.voted s i = some (g, p) := hvi.symm
        rw [hv']
        simp only [Alg.run_ask, readAt_rdK]
        have e : sa = (T (.inl (s, seed i, i.1, g, p))).1 := hsa g p sa u ht
        subst e
        exact realTree_run φ H seed T _ _ st ⟨hψ, hv⟩

end QuorumLock
