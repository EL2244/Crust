import Nunatak.Engine.Witness.Reaches.Calm
import Nunatak.Engine.Proof.Prf
/-! # From fixed seeds to random seeds

With no corrupt party, random seeds can take the values that a function gives under three pair keys. So a path of the engine
over the real hook is a path over the hook with random seeds. That hook also notes the keys of the seeds that are read. If
all requests get one name and the keys of the three seeds at that name differ, no slip on keys comes. -/
noncomputable section
namespace Nunatak.Engine.Reaches
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Delivery
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- Signing's state, the seeds read at their own name, and the keys that the honest parties use of them. -/
abbrev Noted (M : EtaMac) := Protocol.State M × List (Party × Sid) × List B32
/-- Notes the read of the seed `v` of the key that `p` lacks. -/
def note (p : Party) (rq : Option Request) (sd : Sid) (v : Seed F M) (t : Noted M) : Noted M :=
  match rq with
  | some rq => if (p, sd) ∈ t.2.1 then t else (t.1, t.2.1 ++ [(p, sd)], t.2.2 ++ keysOf (pieceLackedBy rq.plan.roles p) v)
  | none => t
/-- All keys of a seed under which honest parties call the digest or the MAC. -/
def allKeys (v : Seed F M) : List B32 := [v.linkMac, v.salt, v.exchangeMac]
theorem keysOf_sublist (K : Piece) (v : Seed F M) : (keysOf K v).Sublist (allKeys v) := by
  unfold keysOf allKeys
  split_ifs <;> simp
/-- The keys of three seeds differ. -/
def Apart (v : Party → Seed F M) : Prop :=
  (∀ p, (allKeys (v p)).Nodup) ∧ ∀ p p', p ≠ p' → ∀ k ∈ allKeys (v p), k ∉ allKeys (v p')
/-- The keys noted so far differ, and each is a key of a seed that was read at the name `sd`. -/
def Owned (sd : Sid) (v : Party → Seed F M) (t : Noted M) : Prop :=
  t.2.2.Nodup ∧ ∀ k ∈ t.2.2, ∃ p, (p, sd) ∈ t.2.1 ∧ k ∈ allKeys (v p)
theorem Owned.note {sd : Sid} {v : Party → Seed F M} (hv : Apart v) {t : Noted M} (h : Owned sd v t) (p : Party) (rq : Request) :
    Owned sd v (note p (some rq) sd (v p) t) := by
  unfold Reaches.note
  dsimp only
  split
  · exact h
  next hp =>
    refine ⟨List.nodup_append.2 ⟨h.1, (hv.1 p).sublist (keysOf_sublist ..), ?_⟩, fun k hk => ?_⟩
    · rintro k hk _ hk' rfl
      obtain ⟨p', h1, h2⟩ := h.2 k hk
      exact hv.2 p' p (by rintro rfl; exact hp h1) k h2 ((keysOf_sublist ..).subset hk')
    · rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨p', h1, h2⟩ := h.2 k hk
        exact ⟨p', List.mem_append_left _ h1, h2⟩
      · exact ⟨p, by simp, (keysOf_sublist ..).subset hk⟩

variable [EarlyRule] (W : World) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
/-- The real hook with no corrupt party, with the seeds left as calls and their keys noted. -/
def noting : Hook F M W ((W.Q ⊕ Call F M) ⊕ Party × Sid) (Two (Two W.R (Call.Reply F M)) fun _ => Seed F M) (Noted M) where
  ora y t := (·, t) <$> call (Sum.inl y)
  hiddenKeys t := t.2.2
  src q rq sd t := (fun v => (v, note q rq sd v t)) <$>
    call (R := Two (Two W.R (Call.Reply F M)) fun _ => Seed F M) (Sum.inr (q, sd))
  sign x t := (fun r => (r.1, r.2, t.2)) <$>
    (Protocol.parties W ⟨p, false⟩ a s piece (.inr x) t.1).via fun y => call (Sum.inl (Sum.inl y))
  settle seedP rq sd z t := pure (let r := records ⟨p, false⟩ a piece seedP rq sd z t.1; ((r.1, t.2), r.2))
omit [EarlyRule] in
theorem hidden (q : Party) : hiddenKey ⟨p, false⟩ q := fun h => Bool.noConfusion h
omit [EarlyRule] in
theorem note_fst (q rq sd) (v : Seed F M) (t : Noted M) : (note q rq sd v t).1 = t.1 := by
  unfold note
  repeat' split
  all_goals rfl

variable (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)
theorem follows_opened : Follows (Hook.opened W ⟨p, false⟩ a s piece Fpr keys) (noting W p a s piece).noKeys
    (fun x (u : Unit) => (·, u) <$> call x) (fun t => (t.1, ())) where
  ora y t := by simp only [Hook.opened, Hook.noKeys, noting, serve_map, serve_call, Functor.map_map, up]
  hiddenKeys _ := rfl
  src q rq sd t := by
    simp only [Hook.opened, Hook.noKeys, noting, if_pos (hidden p q), serve_map, serve_call, Functor.map_map, up, note_fst]
  sign x t := by simp only [Hook.opened, Hook.noKeys, noting, serve_still, via_self, Functor.map_map, up]
  settle _ _ _ _ _ := rfl
theorem follows_random : Follows (noting W p a s piece) (Hook.random W ⟨p, false⟩ a s piece Fpr keys)
    (keeps fun _ => unif (Seed F M)) (fun t => ((t.proto, t.readSeeds, t.hiddenKeys), t.seeds)) where
  ora y t := by simp only [Hook.random, noting, serve_map, serve_call, keeps, Functor.map_map, up]
  hiddenKeys _ := rfl
  src q rq sd t := by
    simp only [Hook.random, noting, if_pos (hidden p q), serve_map, serve_call, keeps]
    rcases hs : t.seeds (q, sd) with _ | v <;> rcases rq with _ | rq <;>
      simp only [Functor.map_map, map_pure, up, note, bind_pure_comp]
    · congr; funext v; congr; exact Subsingleton.elim _ _
    · congr; funext v; split_ifs <;> congr <;> exact Subsingleton.elim _ _
    · split_ifs <;> rfl
  sign x t := by
    simp only [Hook.random, noting, serve_map, serve_via, serve_call, keeps, serve_still, Functor.map_map, up]
  settle _ _ _ _ _ := rfl

variable {W} {g : (y : W.Q) → W.R y} {o : (y : Call F M) → Call.Reply F M y} {sd : Sid} (ho : ∀ rq, o (.sid rq) = sd)
  {v : Party × Sid → Seed F M} (hv : Apart fun q => v (q, sd))
include ho hv in
theorem steady : Steady (noting W p a s piece) (both (both g o) v) sd (Owned sd fun q => v (q, sd)) := by
  have fetch (q rq t) (ht : Owned sd (fun q => v (q, sd)) t) :
      All (both (both g o) v) (fun r => Owned sd (fun q => v (q, sd)) r.2) ((noting W p a s piece).fetch q rq sd t) := by
    have fold (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M)) (t : Noted M) :
        All (both (both g o) v) (fun r => r.2 = t) (l.foldlM (fun (acc : List (Sid × Seed F M) × Noted M) x => do
          let (v, s) ← (noting W p a s piece).src q none x.1 acc.2
          pure (acc.1 ++ [(x.1, v)], s)) (acc, t)) := by
      induction l generalizing acc with
      | nil => rfl
      | cons x l ih => rw [List.foldlM_cons]; exact ih _
    refine (fold _ _ _).seq fun r e => ?_
    show Owned _ _ r.2
    rw [e]
    exact ht.note hv q rq
  refine ⟨fun rq t => congrArg (·, t) (ho rq), fun q t => ?_, fun rq t ht => ?_, fun x t ht => ?_, fun _ _ _ _ ht => ht,
    fun _ ht => ht.1⟩
  · rw [show (noting W p a s piece).run q t = _ from serve_still _ q t]
    exact (all_map _).2 ((all_true _ _).mono fun _ _ => rfl)
  · exact (fetch _ _ _ ht).seq fun _ h => (fetch _ _ _ h).seq fun _ h => (fetch _ _ _ h).seq fun _ h => h
  · exact (all_map _).2 ((all_true _ _).mono fun _ _ => ht)

include ho in
/-- **Random seeds can take the values of a function.** A path with no slip over the real hook, for a network that only
carries messages, is a path with no slip over the hook with random seeds. -/
theorem path_random {α : Type} {N : Net W F M α} (hN : Only N) (f : PairKey → Sid → Seed F M) (u : Party → PairKey)
    (hv : Apart fun q => f (u q) sd) {P : α → Protocol.State M → Prop}
    (h : Path (both g o) (fun r => P r.1 r.2.2 ∧ r.2.1.slips = [])
      (N.serve (engine (Hook.real W ⟨p, false⟩ a s piece f u) a.2 ⟨p, false⟩ piece) (RState.init F M, ⟨[], [], [], []⟩))) :
    Path (both g o) (fun r => P r.1 r.2.2.proto ∧ r.2.1.slips = [])
      (N.serve (engine (Hook.random W ⟨p, false⟩ a s piece Fpr keys) a.2 ⟨p, false⟩ piece) (RState.init F M, RandState.init)) := by
  have e₁ := (follows_real W ⟨p, false⟩ a s piece f keys u).serve a.2 ⟨p, false⟩ piece N (RState.init F M) ⟨[], [], [], []⟩
  have e₂ := (follows_opened W p a s piece f keys).serve a.2 ⟨p, false⟩ piece N (RState.init F M) (⟨[], [], [], []⟩, [], [])
  have e₃ := serve_abs (h := engine (noting W p a s piece) a.2 ⟨p, false⟩ piece)
    (h' := engine (noting W p a s piece).noKeys a.2 ⟨p, false⟩ piece) (fun u => (u.1.keyless, u.2))
    (fun q u => keyless_step (h := noting W p a s piece) (S' := (noting W p a s piece).settle)
      (fun _ _ _ _ _ => rfl) a.2 ⟨p, false⟩ piece q u.1 u.2) N (RState.init F M, ⟨[], [], [], []⟩, [], [])
  have e₄ := (follows_random W p a s piece Fpr keys).serve a.2 ⟨p, false⟩ piece N (RState.init F M) RandState.init
  rw [serve_still, show realKey ⟨p, false⟩ keys u = u from if_neg Bool.false_ne_true] at e₁
  rw [serve_still, via_self] at e₂
  have calm := (steady p a s piece ho (g := g) (v := fun y => f (u y.1) y.2) hv).serve a.2 p piece
    (z := RState.init F M) (s := (⟨[], [], [], []⟩, [], [])) ⟨by simp [RState.init], rfl, by simp [RState.init]⟩
    ⟨List.nodup_nil, by simp⟩ hN
  replace e₃ : _ = N.serve _ (RState.init F M, _) := e₃
  dsimp only [RandState.init] at e₄
  rw [← e₃] at e₂
  dsimp only at e₁ e₂
  generalize N.serve (engine (noting W p a s piece) a.2 ⟨p, false⟩ piece) _ = noted at e₂ e₄ calm
  generalize N.serve (engine (Hook.opened W ⟨p, false⟩ a s piece f keys) a.2 ⟨p, false⟩ piece) _ = opened at e₁ e₂
  let P₁ : (α × RState F M × Protocol.State M) × Unit → Prop := fun r => P r.1.1 r.1.2.2 ∧ r.1.2.1.slips = []
  have h₁ := (path_map _ (P := P₁) (f := up2 fun st => (st, ()))).2 h
  rw [← e₁] at h₁
  have h₂ := (path_via (o := both (both g o) fun y : Party × Sid => f (u y.1) y.2) fun x _ => by cases x <;> rfl).1
    ((path_map _).1 h₁)
  have h₃ := (path_map _ (P := P₁) (f := (·, ()))).2 h₂
  rw [e₂] at h₃
  have h₄ := (((path_map _).1 ((path_map _).1 h₃)).and calm).mono (P' := fun r => P r.1 r.2.2.1 ∧ r.2.1.slips = [])
    fun r ⟨⟨x, y⟩, z, _⟩ => ⟨x, List.eq_nil_iff_forall_not_mem.2 fun k hk => by
      have : k ∈ r.2.1.keyless.slips := List.mem_filter.2 ⟨hk, by simpa using fun e : k = .key => z.slips (e ▸ hk)⟩
      exact absurd (y ▸ this) List.not_mem_nil⟩
  have h₅ := path_keeps (ν := fun _ => unif (Seed F M)) (fun _ => PMF.mem_support_uniformOfFintype _) h₄ (fun _ => none)
    fun _ _ e => nomatch e
  rw [e₄] at h₅
  exact (path_map _).1 h₅
end Nunatak.Engine.Reaches
