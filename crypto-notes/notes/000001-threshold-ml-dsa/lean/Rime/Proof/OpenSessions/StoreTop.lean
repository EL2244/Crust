import Common.Hops.Proof.On
import Rime.Proof.OpenSessions.StoreSign
open Common Common.Hop
noncomputable section
namespace Rime.Sess.Store
open Classical Finset Function Common Rime.Open
open Shared.Games Shared.GamesRime
variable {ℓ : Line} {W : World ℓ.n}
attribute [local irreducible] keyCheck gaussianSample
instance (z : Dealt.Ora (Sig ℓ W)) : Countable z.Ans := by
  rcases z with x | y | ⟨i, u⟩ | ⟨i, j, u⟩
  · cases x <;> infer_instance
  · infer_instance
  · cases u <;> infer_instance
  · cases u <;> infer_instance
variable (g : Tab' ℓ W) (C' : PieceSet (setting ℓ W))
structure Rel (s : Dealt.State (Sig ℓ W)) (t : State ℓ W) : Prop where
  rho : t.rho = s.rho
  A : t.A = s.A
  ks : t.ks = s.ks
  vs : t.vs = fun i => (W.identity.gen (s.ks i)).1
  star : t.star = s.star
  img : t.img = s.img
  shares : t.shares = fun i => (s.shares i).map (·.1)
  lost : t.lost = s.lost
  group : t.group = s.group
  log : t.log = s.log
  key : ∀ img, s.img = some img → ∃ x, s.star = some (some x) ∧ img C' = Common.image s.A x.2
  links : ∀ G, s.group = none ∨ s.group = some G → ∀ l, LinkRel g G.gid G.A l.1 C' t.kept (s.links l) (t.links l)
variable {g C'}
theorem share_eq {i : Parties ℓ} {S : Set ℓ W} (h : Hidden C' i S) (E : PieceSet (setting ℓ W) → Pair) :
    shareOf E i S = scaled (E C' + restOf C' E i S) := by
  let φ : Pair →+ Pair := ⟨⟨scaled, by ext <;> simp [scaled]⟩, fun x y => by ext <;> simp [scaled, mul_add]⟩
  have w : (setting ℓ W).weight i S.1 C'.1 = 1 := if_pos h
  show ∑ C, _ • φ (E C) = φ _
  rw [restOf, map_add, map_sum, ← add_sum_erase _ _ (mem_univ C'), w, one_smul]
  simp only [map_nsmul]
theorem Hidden.mem {i : Parties ℓ} {S : Set ℓ W} (h : Hidden C' i S) : i ∈ S.1 ∧ i ∉ C'.1 := mem_sdiff.1 (mem_of_min h)
theorem mapM_pure {Z ι β : Type} {V : Z → Type} (l : List ι) (f : ι → β) : (l.mapM fun i => (pure (f i) : Prog Z V β)) = pure (l.map f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.mapM_cons, ih]; rfl
theorem under_answer {s t} (r : Rel g C' s t) (x : Dealt.Call (Sig ℓ W)) : Under (fixed g (Dealt.answer C' x s))
    (fixed g (answer real C' x t)) fun a b => b.1 = a.1 ∧ Rel g C' a.2 b.2 := by
  obtain ⟨rho, A, ks, star, img, shares, lost, group, links, log⟩ := s
  obtain ⟨rho', A', ks', vs', star', img', shares', lost', group', links', log', kept⟩ := t
  obtain rfl : rho = _ := r.rho.symm; obtain rfl : A = _ := r.A.symm; obtain rfl : ks = _ := r.ks.symm
  obtain rfl : vs' = _ := r.vs; obtain rfl : star = _ := r.star.symm; obtain rfl : img = _ := r.img.symm
  obtain rfl : shares' = _ := r.shares; obtain rfl : lost = _ := r.lost.symm; obtain rfl : group = _ := r.group.symm
  obtain rfl : log = _ := r.log.symm
  cases x with
  | s x => exact Under.pure ⟨rfl, r⟩
  | f y => exact Under.pure ⟨rfl, r⟩
  | tries =>
    simp only [Dealt.answer, answer]
    split_ifs with c
    · rw [fx_map, fx_map]
      refine (Under.same _).bind ?_
      rintro y _ rfl
      refine Under.pure ⟨rfl, { r with star := rfl, key := fun img e => ?_ }⟩
      obtain ⟨x, e', -⟩ := r.key img e
      exact absurd (c.symm.trans e') nofun
    · exact Under.pure ⟨rfl, r⟩
  | deal im =>
    rcases star with _ | _ | x <;> rcases img with _ | im' <;> try exact Under.pure ⟨rfl, r⟩
    exact Under.pure ⟨rfl, { r with img := rfl, key := by rintro _ ⟨⟩; exact ⟨x, rfl, update_self ..⟩ }⟩
  | load i E k =>
    rcases star with _ | _ | x <;> rcases img with _ | im <;> try exact Under.pure ⟨rfl, r⟩
    simp only [Dealt.answer, answer, Option.map_eq_none_iff]
    by_cases c : Honest (G := setting ℓ W) i ∧ shares i = none
    swap
    · rw [if_neg c, if_neg c]; exact Under.pure ⟨rfl, r⟩
    rw [if_pos c, if_pos c]
    generalize hE : (if i ∈ C'.1 then E else update E C' x.2) = E'
    have star (h : i ∉ C'.1) : E' C' = x.2 := by rw [← hE, if_neg h, update_self]
    obtain ⟨_, ⟨⟩, key⟩ := r.key im rfl
    have ce (S : Set ℓ W) (N) : (setting ℓ W).check i S.1 N = checkAt ℓ (ℓ.place #(S.1.filter (· < i))) N := rfl
    have test : ((∀ C ∈ held (G := setting ℓ W) i, Common.image A (E' C) = im C) ∧
        ∀ S : Set ℓ W, i ∈ S.1 → (setting ℓ W).check i S.1 (shareOf E' i S)) ↔
        ((∀ C ∈ held (G := setting ℓ W) i, C ≠ C' → Common.image A (E' C) = im C) ∧
          ∀ S : Set ℓ W, i ∈ S.1 → ¬ Hidden C' i S → (setting ℓ W).check i S.1 (shareOf E' i S)) ∧
        ∀ S, Hidden C' i S → checkAt ℓ (ℓ.place #(S.1.filter (· < i))) (scaled (x.2 + restOf C' E' i S)) := by
      refine ⟨fun h => ⟨⟨fun C m _ => h.1 C m, fun S m _ => h.2 S m⟩, fun S y => ?_⟩, fun h => ⟨fun C m => ?_, fun S m => ?_⟩⟩
      · rw [← star (Hidden.mem y).2, ← share_eq y, ← ce]; exact h.2 S (Hidden.mem y).1
      · by_cases y : C = C'
        · subst y; rw [star (by simpa using (List.mem_filter.1 m).2)]; exact key.symm
        · exact h.1.1 C m y
      · by_cases y : Hidden C' i S
        · rw [share_eq y, star (Hidden.mem y).2, ce]; exact h.2 S y
        · exact h.1.2 S m y
    by_cases c₁ : (∀ C ∈ held (G := setting ℓ W) i, C ≠ C' → Common.image A (E' C) = im C) ∧
      ∀ S : Set ℓ W, i ∈ S.1 → ¬ Hidden C' i S → (setting ℓ W).check i S.1 (shareOf E' i S)
    swap
    · rw [if_neg c₁, if_neg fun h => c₁ (test.1 h).1]; exact Under.pure ⟨rfl, { r with lost := rfl }⟩
    have e := mapM_pure (V := Dealt.Ora.Ans (T := Sig ℓ W)) (hiddenSets C' i) fun S =>
      (S, checkAt ℓ (ℓ.place #(S.1.filter (· < i))) (scaled (x.2 + restOf C' E' i S)))
    rw [if_pos c₁, fx_bind]
    erw [e]
    rw [fx_pure, fx_pure, PMF.pure_bind, fx_pure]
    have all : ((hiddenSets C' i).map fun S => (S, checkAt ℓ (ℓ.place #(S.1.filter (· < i)))
        (scaled (x.2 + restOf C' E' i S)))).all Prod.snd ↔
        ∀ S, Hidden C' i S → checkAt ℓ (ℓ.place #(S.1.filter (· < i))) (scaled (x.2 + restOf C' E' i S)) := by
      simp only [List.all_map, List.all_eq_true, hiddenSets, Finset.mem_toList, mem_filter, mem_univ, true_and, comp]
    by_cases c₂ : ∀ S, Hidden C' i S → checkAt ℓ (ℓ.place #(S.1.filter (· < i))) (scaled (x.2 + restOf C' E' i S))
    · rw [if_pos (all.2 c₂), if_pos (test.2 ⟨c₁, c₂⟩)]
      refine Under.pure ⟨rfl, { r with shares := funext fun j => ?_, links := fun G h l => (r.links G h l).grow ⟨le_rfl, fun _ _ => rfl⟩ }⟩
      by_cases y : j = i <;> simp [update_apply, y]
    · rw [if_neg fun h => c₂ (all.1 h), if_neg fun h => c₂ (test.1 h).2]
      exact Under.pure ⟨rfl, { r with lost := rfl, links := fun G h l => (r.links G h l).grow ⟨le_rfl, fun _ _ => rfl⟩ }⟩
  | name gid vs =>
    refine Under.pure ⟨rfl, ?_⟩
    rcases img with _ | im
    · exact r
    simp only [Option.isSome_map]
    split_ifs with c
    · refine { r with group := by simp, links := fun G _ l => r.links G (.inl c.1) l }
    · exact r
  | request i l free x =>
    rcases group with _ | G
    · exact Under.pure ⟨rfl, r⟩
    simp only [Dealt.answer, answer]
    rcases e : shares i with _ | ⟨E, k⟩
    · exact Under.pure ⟨rfl, r⟩
    simp only [Option.map_some]
    rw [fx_map, fx_map, fx_serves]
    refine (under_step (a := ⟨i, ks i, E⟩) k _ (r.links G (.inr rfl) (i, l)) x).bind ?_
    rintro ⟨y, s', n⟩ ⟨⟨⟨y', t', n'⟩, b⟩, K⟩ ⟨rfl, rfl, rfl, h, w⟩
    refine Under.pure ⟨rfl, { r with lost := Bool.or_false _, log := rfl, links := ?_ }⟩
    rintro G' (⟨⟨⟩⟩ | ⟨⟨⟩⟩) l'
    by_cases z : l' = (i, l)
    · subst z; simpa only [update_self] using h
    · simpa only [update_of_ne z] using (r.links G (.inr rfl) l').grow w
theorem _root_.Rime.Sess.stores : Stores := fun ℓ W C' c B _ _ => by
  beta_reduce
  rw [chance_eq (dealtGame ..), Game.play]
  erw [← chance_on]
  refine on_le _ (Rel · C') (fun g F F' h => ?_) (fun g x s t F F' r h => ?_) (fun g o s t r => ?_) B
  · have e₁ : fixed g (raise ((dealtGame (Sig ℓ W) c C').first ())) = (unif Key).bind fun rho => (unif Mat).bind fun A =>
        (unif (Parties ℓ → Key)).bind fun ks => .pure ((rho, A, fun i => (W.identity.gen (ks i)).1),
          ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩) := rfl
    have e₂ : fixed g (first (ℓ := ℓ) (W := W)) = (unif Key).bind fun rho => (unif Mat).bind fun A =>
        (unif (Parties ℓ → Key)).bind fun ks => .pure ((rho, A, fun i => (W.identity.gen (ks i)).1),
          .start rho A ks fun i => (W.identity.gen (ks i)).1) := rfl
    erw [e₁, e₂]
    refine ((Under.same (unif Key)).bind fun rho _ e => (Under.same (unif Mat)).bind fun A _ e' =>
      (Under.same (unif (Parties ℓ → Key))).bind fun ks _ e'' => Under.pure (Rel := fun (a : Input ℓ W × _) (b : Input ℓ W × _) => b.1 = a.1 ∧ Rel g C' a.2 b.2) ?_)
      F F' fun a b r => ?_
    · subst e e' e''
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nofun, fun _ _ _ => ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩⟩
    · obtain ⟨i, s⟩ := a; obtain ⟨_, t⟩ := b; obtain ⟨rfl, r⟩ := r; exact h _ _ _ r
  · erw [show raise ((dealtGame (Sig ℓ W) c C').host x s) = Dealt.answer C' x s from raise_lower _]
    refine under_answer r x F F' fun a b r => ?_
    obtain ⟨i, s⟩ := a; obtain ⟨_, t⟩ := b; obtain ⟨rfl, r⟩ := r; exact h _ _ _ r
  · erw [raise_lower]
    rw [ending, r.group, r.log, r.lost]
    split_ifs with l
    · simp [fx_pure]
    rcases s.group with _ | G
    · simp [fx_pure]
    simp only [Option.elim_some, fx_bind, run_muOf, fx_pure, show ∀ y, fixed g (real.f y) = .pure (g (.f y)) from fun _ => rfl,
      PMF.pure_bind, Bool.eq_false_iff.2 l, Bool.not_false, Bool.and_true, Bool.decide_eq_true, PMF.bind_pure]
    exact le_rfl
end Rime.Sess.Store
