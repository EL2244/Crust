import Sylvanite.Proof.Math.Tokens.ManyKeys
/-! The keeper and the MAC layer commute. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Wh
open Sylvanite.Tok Sylvanite.Tok.Gate Sylvanite.Tok.Whole Final Final.Model machine
variable {Q : Type} {R : Q → Type} {Leak α ι : Type} {M : Model Q R}
  (mac : Tok.Bytes → Tok.Bytes → Comp Q R Tok.Bytes) (own : ℕ → ι) (keys : Keys ι) (l : Limits)

def Sync (s : Keeper) (v : View ι) : Prop := v.1.map Prod.snd = s.objs.map Seen.last

def Same {β} (o : (β × View ι) × Keeper) (o' : (β × Keeper) × View ι) : Prop :=
  o'.1.1 = o.1.1 ∧ o'.1.2 = o.2 ∧ o'.2 = o.1.2 ∧ Sync o.2 o.1.2

theorem answer_objs {s o ev f a ev' s'} (h : answer l false s o ev f a = some (ev', s')) : s'.objs = s.objs := by
  cases a <;> simp only [answer] at h <;> first | (cases h; rfl) | skip
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

theorem sync_step {s s' : Keeper} {v : View ι} (h : Sync s v) (e : s'.objs = s.objs) (n ev f j t d)
    (r : List Leak × Option Action) :
    Sync (if r.2.isSome then { s' with objs := s'.objs.set n ⟨j, t, r.2, d⟩ } else s) (v.note own (.step n ev f) r) := by
  obtain ⟨x, _ | a⟩ := r
  · exact h
  · simp only [Sync, View.note, Shown.note, Option.elim, Option.isSome_some, if_true, List.map_set, e] at h ⊢
    rw [← h]
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map, List.getElem?_modify, List.getElem?_set, List.length_map]
    split
    · subst i; by_cases q : n < v.1.length <;> simp [q]
    · simp

theorem swap_call (q : UQ) {s v} (h : Sync s v) : Bis Same
    (wrap (keeper (M := M) (Leak := Leak) l false) (sealings mac own keys q v) s)
    (wrap (sealings mac own keys) (keeper l false q s) v) := by
  cases q with
  | new cfg j =>
    simp only [sealings, Shown.fill, UQ.put, pure_bind, wrap_bind, wrap_call, keeper]
    split
    · simp only [wrap_map, wrap_call, sealings, Shown.fill, UQ.put, pure_bind, bind_map_left, map_bind]
      refine .same _ fun b => .pure ⟨rfl, rfl, rfl, ?_⟩
      cases b
      · exact h
      · simpa [Sync, View.note, Shown.note] using h
    · exact .pure ⟨rfl, rfl, rfl, h⟩
  | start n op f og now =>
    simp only [sealings, Shown.fill, UQ.put, pure_bind, wrap_bind, wrap_call, keeper]
    split
    · simp only [wrap_map, wrap_call, sealings, Shown.fill, UQ.put, pure_bind, bind_map_left, map_bind]
      refine .same _ fun b => .pure ⟨rfl, rfl, rfl, ?_⟩
      cases b
      · exact h
      · simp only [Sync, View.note, Shown.note, Option.elim, Option.isSome_some, if_true] at h ⊢
        refine List.ext_getElem? fun i => ?_
        have := congrArg (·[i]?) h
        simp only [List.getElem?_map, List.getElem?_modify] at this ⊢
        cases a : v.1[i]? <;> cases b : s.objs[i]? <;> simp_all
        split <;> simp_all
    · exact .pure ⟨rfl, rfl, rfl, h⟩
  | reveal j =>
    simp only [sealings, Shown.fill, UQ.put, pure_bind, wrap_bind, wrap_call, keeper, wrap_map, bind_map_left, map_bind]
    exact .same _ fun b => .pure ⟨rfl, rfl, rfl, h⟩
  | pair j j' =>
    simp only [sealings, Shown.fill, UQ.put, pure_bind, wrap_bind, wrap_call, keeper, wrap_map, bind_map_left, map_bind]
    exact .same _ fun b => .pure ⟨rfl, rfl, rfl, h⟩
  | step n ev f =>
    have hn := congrArg (·[n]?) h
    simp only [List.getElem?_map] at hn
    have plain : (∀ e, v.1.fill (keyed (M := M) (G := UQ) (RG := UQ.Ans Leak) mac (List.ofFn (keys (v.name own (.step n ev f))))) (.step n e f) = pure e) →
        Bis Same (wrap (keeper (M := M) (Leak := Leak) l false) (sealings mac own keys (.step n ev f) v) s)
          (wrap (sealings mac own keys) (keeper l false (.step n ev f) s) v) := fun p => by
      have p' : ∀ e, v.1.fill (keyed (M := M) (G := UQ) (RG := UQ.Ans Leak) mac (List.ofFn (keys (v.name own (.step n e f))))) (.step n e f) = pure e := p
      simp only [sealings, p, UQ.put, pure_bind, wrap_bind, wrap_call, keeper]
      split
      · split
        · rename_i e
          simp only [wrap_map, wrap_call, sealings, p', UQ.put, pure_bind, bind_map_left, map_bind]
          exact .same _ fun r => .pure ⟨rfl, rfl, rfl, sync_step own h (answer_objs l e) ..⟩
        · exact .pure ⟨rfl, rfl, rfl, h⟩
      · exact .pure ⟨rfl, rfl, rfl, h⟩
    have macd : ∀ z a (c : M.Prog Event) (u : Keeper), v.1[n]? = some (z, some a) → u.objs = s.objs →
        (∀ e, v.1.fill (keyed (M := M) (G := UQ) (RG := UQ.Ans Leak) mac (List.ofFn (keys (v.name own (.step n ev f))))) (.step n e f) = alone c) →
        (∀ o e, answer l false s o e f a = some (e, u)) →
        Bis Same (wrap (keeper (M := M) (Leak := Leak) l false) (sealings mac own keys (.step n ev f) v) s)
          (wrap (sealings mac own keys) (keeper l false (.step n ev f) s) v) := fun z a c u e eu p an => by
      rw [e] at hn
      obtain ⟨⟨j, t, _, d⟩, es, rfl⟩ := Option.map_eq_some_iff.1 hn.symm
      simp only [sealings, p, UQ.put, wrap_bind, wrap_call, keeper, es, an, wrap_alone, wrap_map, bind_map_left,
        map_bind, wrap_pure]
      exact .same _ fun _ => .same _ fun r => .pure ⟨rfl, rfl, rfl, sync_step own h eu ..⟩
    rcases e : v.1[n]? with _ | ⟨_ | _, _ | a⟩
    iterate 4 exact plain fun _ => by simp only [Shown.fill, e]
    cases a
    case Seal t =>
      exact macd _ _ ((ofBytes <| some ·) <$> hon (mac _ (bytesV t.val))) { s with sealed := bytesV t.val :: s.sealed } e rfl
        (fun _ => by simp only [Shown.fill, e, keyed, alone_map]; rfl) fun _ _ => rfl
    case Check t u =>
      exact macd _ _ ((fun x => .Flag (decide (x = bytesV u.val))) <$> hon (mac _ (bytesV t.val))) s e rfl
        (fun _ => by simp only [Shown.fill, e, keyed, alone_map, Functor.map_map]; rfl) fun _ _ => by simp [answer]
    all_goals exact plain fun _ => by simp only [Shown.fill, e]

theorem swap_all (A : M.Adv UQ (UQ.Ans Leak) α) {s v} (h : Sync s v) : Bis Same
    (wrap (keeper l false) (wrap (sealings mac own keys) A v) s)
    (wrap (sealings mac own keys) (wrap (keeper l false) A s) v) := by
  induction A generalizing s v with
  | pure a => exact .pure ⟨rfl, rfl, rfl, h⟩
  | sample p f ih => exact .sample p fun r => ih r h
  | query q f ih =>
    rcases q with q | q
    · exact .query _ fun r => ih r h
    · rw [show Comp.query (.inr q) f = call (RG := UQ.Ans Leak) q >>= f from rfl]
      simp only [wrap_bind, wrap_call]
      refine (swap_call mac own keys l q h).bind ?_
      rintro ⟨⟨a, v⟩, s⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, h⟩
      exact ih _ h

theorem kept_sealings (A : M.Adv UQ (UQ.Ans Leak) α) :
    kept l false (Prod.fst <$> wrap (sealings mac own keys) A ([], [])) =
      Prod.fst <$> wrap (sealings mac own keys) (kept l false A) ([], []) := by
  simp only [kept, wrap_map, Functor.map_map]
  exact ((swap_all mac own keys l A (s := {}) (v := ([], [])) rfl).map fun _ _ e => e.1.symm).eq

end Sylvanite.Impl.Tok.Wh
