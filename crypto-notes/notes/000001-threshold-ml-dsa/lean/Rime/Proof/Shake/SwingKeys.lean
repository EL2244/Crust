import Rime.Proof.Shake.TurnHeld
import Rime.Proof.Shake.TurnString
noncomputable section
namespace Rime.Shake.Swing
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell
variable {G : Setting} {T : Signer G} {Z α β : Type} {V : Z → Type} (τ : Equiv.Perm G.W.identity.VK)
abbrev Reading (T : Signer G) (V : Z → Type) :=
  (c : Sg G ⊕ Ora T ⊕ Cell G) → Prog Z V (Two (Signing G.W.identity (HonestParty G)) (Keygen.Below T) c)
def moveState (s : Rime.State T) : Rime.State T :=
  { s with vk := fun i => (s.vk i).map τ, description := s.description.map (turn τ), away := s.away.map (turn τ) }
def moveNow (s : Now T) : Now T := (moveState τ s.1, s.2)
variable (K K' : Reading T V)
def plain (z : Ora T) : Prog Z V z.Ans := K (.inr (.inl z))
def own (i : Party G) (z : Ora T) : Prog Z V z.Ans := (Shell.low (priv i z)).via K
structure Pair : Prop where
  sign : ∀ c, K (.inl c) = K' (.inl c)
  cell : ∀ c, K (.inr (.inr c)) = K' (.inr (.inr c))
  agree : Agree (plain K) (plain K')
  params : ∀ p, plain K (.h (.description p)) = plain K' (.h (.description (turn τ p)))
  blind : ∀ v v', G.W.identity.verify v = G.W.identity.verify v'
theorem low_base (u : X T α) : (Shell.low (u.via base)).via K = u.via (plain K) := by
  rw [Shell.low, via_via, via_via]; congr 1; funext z; exact (via_call ..).trans (via_call ..)
theorem low_priv (i : Party G) (u : X T α) : (Shell.low (u.via (priv i))).via K = u.via (own K i) := by
  rw [Shell.low, via_via, via_via]; congr 1; funext z; rw [own, Shell.low, via_via]
theorem own_base (i : Party G) (z : Ora T) (e : priv i z = base z) : own K i z = plain K z := by
  rw [own, e]; exact (congrArg _ (via_call ..)).trans (via_call ..)
variable {τ K K'} (h : Pair τ K K')
include h
theorem Pair.twins (p : Description G) : Twins (plain K) (plain K') p (turn τ p) := ⟨h.agree, h.params p, fun _ => h.blind ..⟩
theorem Pair.agreeOwn (i : Party G) : Agree (own K i) (own K' i) := by
  refine ⟨fun x e => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · cases x <;> first
      | exact e.elim
      | (rw [own_base K i _ rfl, own_base K' i _ rfl]; exact h.agree.h _ trivial)
      | exact congrArg (Prog.bind · .ret) (h.cell _)
  · rw [own_base K i _ rfl, own_base K' i _ rfl]; exact h.agree.a _
  · rw [own_base K i _ rfl, own_base K' i _ rfl]; exact h.agree.s _
  · rw [own_base K i _ rfl, own_base K' i _ rfl]; exact h.agree.f _
theorem Pair.twinsOwn (i : Party G) (p : Description G) : Twins (own K i) (own K' i) p (turn τ p) :=
  ⟨h.agreeOwn i, by rw [own_base K i _ rfl, own_base K' i _ rfl]; exact h.params p, fun _ => h.blind ..⟩
theorem Pair.some (o : Option G.W.identity.VK) (c m s) : (∃ v ∈ o.map τ, G.W.identity.verify v c m s) ↔ ∃ v ∈ o, G.W.identity.verify v c m s := by
  cases o with
  | none => simp
  | some v => simp [h.blind (τ v) v]
theorem Pair.spot (s : Now T) (l) : Shell.spot (moveNow τ s) l = Shell.spot s l := by
  simp only [Shell.spot, moveNow, moveState, h.some]
theorem Pair.job (vk : Option G.W.identity.VK) (i : Party G) (j : Option (Job G.W.identity β)) :
    (Job.run (T := T) (vk.map τ) i j).via K' = (Job.run vk i j).via K := by
  rcases j with _ | _ | ⟨c, m, rnd, k⟩
  · rfl
  · rfl
  · simp only [Job.run, h.some]
    split_ifs
    · rw [via_map, via_map, via_call, via_call, h.sign]
    · rfl
def Other : Call T → Prop | .ora _ | .name _ => False | .away _ x => ∃ gid rnd, x = .ack gid rnd | _ => True
omit h in
theorem as_via (i : Party G) (u : Y T α) : (Shell.as i u).via K = u.run.via (own K i) := low_priv K i _
theorem Pair.brought (s : Rime.State T) (x : Call T) (o : Other x) :
    (Shell.brought (moveState τ s) x).run.via (plain K') = (Shell.brought s x).run.via (plain K) := by
  symm
  cases x with
  | step m r =>
    cases r with
    | two e =>
      simp only [Shell.brought, moveState]
      split
      · exact Tw.mapM fun _ => (h.agree.H _ trivial).bind fun _ => (h.agree.H _ trivial).bind fun _ => .pure _
      · rfl
    | _ => rfl
  | recover i r =>
    simp only [Shell.brought, moveState]
    cases s.description with
    | none => rfl
    | some p => exact (h.twins p).seals r
  | away i x => obtain ⟨_, _, rfl⟩ := o; rfl
  | _ => rfl
theorem Pair.answer (s : Rime.State T) (i : Party G) (x : Call T) (o : (∃ j, x = .start j) ∨ (∃ j r, x = .recover j r) ∨ ∃ n l y, x = .request n l y) :
    (Rime.answer x (moveState τ s)).via (own K' i) = (fun r => (r.1, moveState τ r.2)) <$> (Rime.answer x s).via (own K i) := by
  obtain ⟨a, b, c, d, e, f, g, k⟩ := s
  rcases o with ⟨j, rfl⟩ | ⟨j, r, rfl⟩ | ⟨n, l, y, rfl⟩
  · cases c with
    | none => rfl
    | some p =>
      rw [show moveState τ ⟨a, b, .some p, d, e, f, g, k⟩ = ⟨a, fun i => (b i).map τ, .some (turn τ p), d.map (turn τ), e, f, g, k⟩ from rfl]
      simp only [Rime.answer]
      split_ifs
      · rw [via_map, via_map, ← show _ = _ from (h.twinsOwn i p).start (a j) j, Functor.map_map]; rfl
      · rfl
  · cases c with
    | none => rfl
    | some p =>
      rw [show moveState τ ⟨a, b, .some p, d, e, f, g, k⟩ = ⟨a, fun i => (b i).map τ, .some (turn τ p), d.map (turn τ), e, f, g, k⟩ from rfl]
      simp only [Rime.answer]
      split_ifs
      · rw [via_bind, via_bind, ← show _ = _ from (h.twinsOwn i p).recover (a j) j r, _root_.map_bind]
        refine congrArg _ (funext fun o => ?_)
        rw [via_map, via_map, Functor.map_map]
        cases o with
        | none => exact congrArg _ ((h.twinsOwn i p).unboxed (a j) j r).symm
        | some _ => rfl
      · rfl
  · rw [show moveState τ ⟨a, b, c, d, e, f, g, k⟩ = ⟨a, fun i => (b i).map τ, c.map (turn τ), d.map (turn τ), e, f, g, k⟩ from rfl]
    simp only [Rime.answer]
    cases f[n]? with
    | none => rfl
    | some u => simp only []; rw [via_map, via_map, (h.agreeOwn i).under, Functor.map_map]; rfl
theorem Pair.work (s : Now T) (x : Call T) (o : Other x) :
    (work' x (moveNow τ s)).via K' = (fun r => (r.1, moveNow τ r.2)) <$> (work' x s).via K := by
  cases x with
  | ora _ => exact o.elim
  | name _ => exact o.elim
  | start i =>
    simp only [work', answer₁, Call.isOra, Bool.false_eq_true, if_false, partyOf, via_map, low_priv, moveNow]
    rw [h.answer s.1 i _ (.inl ⟨i, rfl⟩), Functor.map_map, Functor.map_map]; rfl
  | recover i r =>
    simp only [work', answer₁, Call.isOra, Bool.false_eq_true, if_false, partyOf, via_map, low_priv, moveNow]
    rw [h.answer s.1 i _ (.inr (.inl ⟨i, r, rfl⟩)), Functor.map_map, Functor.map_map]
  | request n l y =>
    simp only [work', answer₁, Call.isOra, Bool.false_eq_true, if_false, partyOf, via_map, low_priv, moveNow]
    rw [h.answer s.1 _ _ (.inr (.inr ⟨n, l, y, rfl⟩)), Functor.map_map, Functor.map_map]
  | step m r =>
    obtain ⟨⟨a, b, c, d, e, f, g, k⟩, u⟩ := s
    rw [show moveNow τ (⟨a, b, c, d, e, f, g, k⟩, u) = (⟨a, fun i => (b i).map τ, c.map (turn τ), d.map (turn τ), e, f, g, k⟩, u) from rfl]
    simp only [work']
    rcases c with _ | p
    · rfl
    rcases e[m]? with _ | ⟨i, _ | a'⟩
    · rfl
    · rfl
    simp only [Option.map_some, via_bind, as_via, _root_.map_bind, h.job]
    rw [← show _ = _ from (h.twinsOwn i p).plan i a' r]
    refine congrArg _ (funext fun j => congrArg _ (funext fun o => ?_))
    rcases o with ⟨_ | o, l⟩
    · simp only [Option.elim, as_via]; rw [← show _ = _ from (h.agreeOwn i).spill i a' r]; rfl
    · rfl
  | away i x =>
    obtain ⟨gid, rnd, rfl⟩ := o
    have e (q : Option (Description G)) : (Honest i ∧ ∀ p ∈ q, (Away.ack (G := G) gid rnd).root ≠ .some (.inl p)) ↔ Honest i :=
      and_iff_left fun _ _ => nofun
    simp only [work', e]
    split_ifs
    · simp only [via_bind, as_via, _root_.map_bind, moveNow, moveState, h.job]; rfl
    · rfl
theorem Pair.serve (s : Now T) (x : Call T) (o : Other x) :
    (Shell.serve x (moveNow τ s)).via K' = (fun r => (r.1, moveNow τ r.2)) <$> (Shell.serve x s).via K := by
  have r : (refused x).via K' = (refused x).via K := by cases x <;> first | exact o.elim | rfl
  unfold Shell.serve
  rw [show (moveNow τ s).2 = s.2 from rfl]
  split_ifs
  · rw [via_map, via_map, r, Functor.map_map]
  · rw [via_bind, via_bind, low_base, low_base, show (moveNow τ s).1 = moveState τ s.1 from rfl, h.brought _ _ o, _root_.map_bind]
    refine congrArg _ (funext fun l => ?_)
    rw [h.spot]
    cases Shell.spot s l with
    | none => exact h.work s x o
    | some f => simp only []; rw [via_map, via_map, r, Functor.map_map]; rfl
omit h in
theorem name_eq (s : Now T) (p : Description G) : Shell.serve (.name p) s = pure ((), (if s.2.forged.isSome then s.1 else
    if s.1.description = none ∧ p ∉ s.1.away ∧ Injective p.keys ∧ ∀ i, Honest i → s.1.vk i = .some (p.keys i) then { s.1 with description := p } else s.1), s.2) := by
  unfold Shell.serve
  by_cases c : s.2.forged.isSome
  · rw [if_pos (.inr c), if_pos c]; rfl
  · rw [if_neg (fun d => d.elim nofun c), if_neg c]; rfl
omit h in
theorem serve_name (s : Now T) (p : Description G) :
    (Shell.serve (.name (turn τ p)) (moveNow τ s)).via K' = (fun r => (r.1, moveNow τ r.2)) <$> (Shell.serve (.name p) s).via K := by
  have e : ((moveState τ s.1).description = none ∧ turn τ p ∉ (moveState τ s.1).away ∧ Injective (turn τ p).keys ∧
      ∀ i, Honest i → (moveState τ s.1).vk i = .some ((turn τ p).keys i)) ↔
      (s.1.description = none ∧ p ∉ s.1.away ∧ Injective p.keys ∧ ∀ i, Honest i → s.1.vk i = .some (p.keys i)) := by
    refine and_congr (by simp [moveState]) (and_congr (by simp [moveState, List.mem_map_of_injective turn_inj]) (and_congr
      (τ.injective.of_comp_iff _) (forall₂_congr fun i _ => ?_)))
    show (s.1.vk i).map τ = (Option.some (p.keys i)).map τ ↔ _
    exact (Option.map_injective τ.injective).eq_iff
  rw [name_eq, name_eq, show (moveNow τ s).2 = s.2 from rfl, show (moveNow τ s).1 = moveState τ s.1 from rfl]
  simp only [e]
  split_ifs <;> rfl
theorem Pair.found (s : Now T) (f : Forgery G) : (Shell.low (Shell.found f (moveNow τ s))).via K' = (Shell.low (Shell.found f s)).via K := by
  unfold Shell.found
  rw [show (moveNow τ s).2 = s.2 from rfl]
  cases s.2.forged with
  | some _ => rfl
  | none =>
    have e (L : Reading T V) (t : Now T) (u : X T (Option (List (Forged G)))) :
        (Shell.low (Shell.spot t <$> u.via base)).via L = Shell.spot t <$> u.via (plain L) := by
      rw [← low_base, Shell.low, Shell.low, via_map, via_map]
    simp only [Option.elim, e, funext (h.spot s)]
    congr 1
    rw [show (moveNow τ s).1.description = s.1.description.map (turn τ) from rfl]
    cases s.1.description with
    | none => rfl
    | some p => exact ((h.twins p).seals f.recoveryData).symm
end Rime.Shake.Swing
