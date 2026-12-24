import Ogive.Proof.Three.NamesScore
import Ogive.Proof.Three.TidyClosed
/-! # Release in both games -/
noncomputable section
namespace Ogive.Three.Proof.Naming
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α : Type} {a : Rho × Mat} {g : Table Γ} {w : Written Γ} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ}
  {st : Γ.Party × Hash → List (Scored Γ)} {cl : Hash → List (Closed Γ)} {k : (Γ.Party → Pair) × Vec 6 Fq} {i : Γ.Party} {d : Hash}
  {l : Listed (Ask .three Γ)} {P : Pool Γ}

theorem sim_map {A} {p p' : C Γ (Both Γ α)} (h : onG .late A g w p' = (onG .late A g w p).map fun y => (both st cl y.1, y.2))
    (r : ∀ y ∈ (onG .late A g w p).support, y.1.2.2.Fine → Tidy tabled y.1.2.1 y.1.2.2 → (∀ z, Settled β z → seen .late A g y.2 z = seen .late A g w z) → Good A g x₀ y st cl) :
    Sim A g w x₀ β p p' := sim_of _ id _ (PMF.map_id _).symm h fun c hc f t s => ⟨st, cl, rfl, r c hc f t s⟩
/-- In case II the last Release reads no label. -/
theorem lastRelease_label {A v pid r x c pb lb lb' noted y} (h : Γ.u ∈ univ.image P.S → lb' = lb) :
    lastRelease v A β i P pid r x₀ d x c pb lb' noted y = lastRelease v A β i P pid r x₀ d x c pb lb noted y := by
  by_cases hu : Γ.u ∈ univ.image P.S
  · rw [h hu]
  · have ne (q) : P.S q ≠ Γ.u := fun c => hu (mem_image.2 ⟨q, mem_univ _, c⟩)
    simp only [lastRelease, lastKeys, seals, trueHalves, if_neg (ne _), hu, and_false, if_false]
theorem lastRelease_lift {A pid r x c pb lb} {noted noted' : Resp → (Fin 3 → Key) → Books Γ} {y} (h : ∀ z k, noted' z k = lift st cl (noted z k)) :
    lastRelease named A (lift st cl β) i P pid r x₀ d x c pb lb noted' y =
      (fun y => (y.1, lift st cl y.2)) <$> lastRelease tabled A β i P pid r x₀ d x c pb lb noted y := by
  simp only [lastRelease, _root_.map_bind, LawfulApplicative.map_pure, h, lift, unsealed, unmasked, lastKeys, seals, Books.keysFor, nonceOf,
    show named.direct = false from rfl, show tabled.direct = false from rfl]
variable (T : Tidy tabled β e) (V : Valued (seen .late a.2 g w) a.2 x₀ β e st) (W : Shut (seen .late a.2 g w) a.2 x₀ β e cl fun _ _ => False)
  (hk : β.key = some k) (h : β.at i d = some (l, P))
include T V W hk h
theorem sim_release {n told} (pre : Pre β e (.release i d n told)) (fine : e.Fine) :
    Sim a.2 g w x₀ β (release tabled a.2 β e i P k.1 x₀ d l n told) (release named a.2 (lift st cl β) (strip e) i P k.1 x₀ d l n told) := by
  have D := T.digests (by decide)
  obtain ⟨S, seat, hon, -, -⟩ := at_facts T h
  have inj : Injective P.S := StrictMono.injective S
  set G := seen .late a.2 g w with hG
  obtain ⟨-, no, y, hy, n1, n2, -⟩ := id pre
  rw [Option.mem_def] at hy
  obtain ⟨t, ln, ht⟩ := last_index hy
  obtain ⟨z, hz⟩ := dig_of_stage D ht
  rw [← last_get ((D.length _).trans ln)] at hz
  obtain ⟨ys, -, -⟩ := ownStage V T D hk h hy hz
  obtain ⟨x, hx⟩ : ∃ x, y.st.places[n - 1]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  set pb : Hash := G (pt (.asked y.pb (.release n told))) with hpb
  set c := claimOf G a.2 P l.pid k.1 x₀ z.kit z.places P.p told (claimed n) n with hc
  set lb : Hash := G (pt (.call (G (pt (.claim z.d c.1 n (claimed n) c.2))) n)) with hlb
  have tc : Hop.eval G (toldOf P l.pid y.st told (claimed n) n) = c := by rw [ys]; rfl
  let e₀ : Extra Γ := { e with gives := e.gives + 1 }
  let e₁ : Extra Γ := { e₀ with lbs := update e.lbs (i, d) (some (c, n, lb)) }
  let noted (z : Resp) (keys : Fin 3 → Key) : Books Γ := noteGave β i d ⟨n, told, pb, z, keys⟩
  have left : onG .late a.2 g w (release tabled a.2 β e i P k.1 x₀ d l n told) = onG .late a.2 g w (if SameCall β e i d pb (c, n, lb) then
      (fun y => (y.1, y.2, e₁)) <$> onLabel tabled a.2 β i P l.pid k.1 x₀ d x.2.1 x.2.2.c pb lb noted (LastOn e d P lb) else oddly β e₀ 0) := by
    unfold release; rw [hy, onG_bind, onG_run _ _ _ _ (noDraw_H _), PMF.pure_bind]
    simp only [show tabled.named = false from rfl, Bool.false_eq_true, if_false, releaseByDigest, hy, hz, Option.bind_some, hx, Option.map_some, Option.elim_some]
    rw [onG_bind, onG_run _ _ _ _ nd_toldOf, ← hG, tc, PMF.pure_bind, onG_bind, onG_run, PMF.pure_bind]
    exacts [rfl, noDraw_bind (noDraw_H _) fun _ => noDraw_H _]
  by_cases sc : SameCall β e i d pb (c, n, lb)
  swap
  · exact sim_dead (y := ((0, β, { e₀ with odd := True }), w)) (by rw [left, if_neg sc]; rfl) fun c => c.1 trivial
  rw [if_pos sc] at left
  have c1 : c.1 = update y.st.o (P.p + 1) told := by rw [← tc]; simp only [toldOf, eval_bind, eval_pure]
  have ne {q} (c : q ≠ P.p) : (P.S q, d) ≠ (i, d) := fun e => c (inj ((Prod.mk.inj e).1.trans seat.symm))
  have good {β₁ : Books Γ} {z' keys} (s : β₁.key = β.key ∧ β₁.pools = β.pools ∧ β₁.lists = β.lists ∧ β₁.stages = β.stages ∧ e₁.digs = e.digs) (lv : β₁.live = β.live)
      (hg : β₁.gave = (noted z' keys).gave) : Valued G a.2 x₀ β₁ e₁ st ∧ Shut G a.2 x₀ β₁ e₁ cl fun _ _ => False :=
    ⟨V.release D hk h s hg rfl hz ⟨rfl, rfl⟩, W.same s lv⟩
  obtain ⟨β₁, T₁, s, lv, hg⟩ : ∃ β₁, Tidy tabled β₁ e₁ ∧ (β₁.key = β.key ∧ β₁.pools = β.pools ∧ β₁.lists = β.lists ∧ β₁.stages = β.stages ∧ e₁.digs = e.digs) ∧
      β₁.live = β.live ∧ β₁.gave = (noted 0 0).gave := by
    by_cases la : LastOn e d P lb
    · exact ⟨_, T.next pre (Next.releaseLast (a := a) (x₀ := x₀) pb 0 0 c lb y 0 (by decide) h hy c1 sc la) fine, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨_, T.next pre (Next.releaseDigest (a := a) (x₀ := x₀) pb 0 0 c lb y (by decide) h hy c1 sc la) fine, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨V₁, W₁⟩ := good s lv hg
  have h₁ : β₁.at i d = some (l, P) := by simp only [Books.at, Books.seat, s.2.1, s.2.2.1]; exact h
  have g₁ : β₁.gave (i, d) = some ⟨n, told, pb, 0, 0⟩ := by rw [hg]; exact update_self ..
  have l₁ : e₁.lbs (i, d) = some (c, n, lb) := update_self ..
  have s₃ (z' keys x) : ((lift st cl (noted z' keys)).gave x).map (fun y => (y.n, y.told)) = (β₁.gave x).map fun y => (y.n, y.told) := by
    rw [hg]; by_cases o : x = (i, d)
    · subst o; simp only [lift, noted, noteGave, update_self, Option.map_some]
    · simp only [lift, noted, noteGave, update_of_ne o]
  have la : LastOn e d P lb ↔ ∀ q, P.S q ≠ Γ.u → (e₁.lbs (P.S q, d)).map (·.2.2) = some lb := by
    refine ⟨fun c q hq => ?_, fun c q a hq => by simpa only [e₁, update_of_ne (ne a)] using c q hq⟩
    by_cases a : q = P.p
    · rw [a, seat, l₁]; rfl
    · simpa only [e₁, update_of_ne (ne a)] using c q a hq
  refine sim_map (st := st) (cl := cl) ?_ fun r hr f t same => ?_
  · have pbs : (st (i, d)).getLast?.elim 0 (·.pb) = y.pb := by obtain ⟨f, hf⟩ := last_lift T V hk (i, d); rw [hf, hy]; rfl
    have right : onG .late a.2 g w (release named a.2 (lift st cl β) (strip e) i P k.1 x₀ d l n told) =
        onG .late a.2 g w (releaseByName named a.2 (lift st cl β) (strip e₀) i P l.pid k.1 x₀ d n pb fun z keys => lift st cl (noted z keys)) := by
      unfold release; rw [show (lift st cl β).stages = st from rfl, pbs, onG_bind, onG_run _ _ _ _ (noDraw_H _), PMF.pure_bind]; rfl
    rw [left, right]
    simp only [onG_bind, if_true, releaseByName, onG_map, onLabel, show tabled.keys = true from rfl, onG_sample, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun Y => ?_)
    simp only [comp_apply]
    by_cases b : LastOn e d P lb
    · obtain ⟨c', R⟩ := releases_of_last T₁ (T₁.digests (by decide)) V₁ (s.1.trans hk) h₁ W₁ g₁ hz l₁ (β' := lift st cl (noted Y.1 (update Y.2 P.p 0))) rfl rfl (s₃ _ _) (la.1 b)
      obtain ⟨-, pl, lbl⟩ := last_of_releases T₁ (T₁.digests (by decide)) V₁ (s.1.trans hk) h₁ W₁ g₁ hz l₁ (β' := lift st cl (noted Y.1 (update Y.2 P.p 0))) rfl rfl (s₃ _ _) R
      have hx' : c'.st.places[n - 1]? = some x := by rw [pl, ← hx, ys]
      rw [if_pos b, show ((lift st cl β).closed d).getLast? = some c' from R.1, Option.bind_some, hx', Option.map_some, Option.filter_some, if_pos (by exact decide_eq_true R)]
      rw [Option.elim_some, onG_bind, onG_run, PMF.pure_bind, onG_map,
        lastRelease_label (lb := lb), lastRelease_lift (noted := noted) fun _ _ => rfl, onG_map, PMF.map_comp, PMF.map_comp]
      exacts [rfl, fun hu => lbl hu, noDraw_bind (noDraw_H _) fun _ => noDraw_H _]
    · rw [if_neg b, Option.filter_eq_none_iff.2 fun c' _ R => b (la.2 (last_of_releases T₁ (T₁.digests (by decide)) V₁ (s.1.trans hk) h₁ W₁ g₁ hz l₁
        (β' := lift st cl (noted Y.1 (update Y.2 P.p 0))) rfl rfl (s₃ _ _) (of_decide_eq_true R)).1)]
      simp only [Option.elim, onG_pure, PMF.pure_map]; rfl
  · rw [left, onG_map, PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    have D' := t.digests (by decide)
    rcases leaves_onG _ _ _ _ lv_onLabel r' hr' with ⟨-, sealed, o⟩ | ⟨-, o⟩ <;> simp only [o] at t D' ⊢
    · obtain ⟨V', W'⟩ := good (β₁ := unsealed (noted r'.1.1.1 r'.1.1.2) P d sealed) (z' := r'.1.1.1) (keys := r'.1.1.2) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      exact ⟨V'.table t D' same, W'.table t D' same⟩
    · obtain ⟨V', W'⟩ := good (β₁ := noted r'.1.1.1 r'.1.1.2) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      exact ⟨V'.table t D' same, W'.table t D' same⟩
end Ogive.Three.Proof.Naming
