import Sylvanite.Proof.Math.Quantum.ClientLate
import Sylvanite.Proof.Math.Protocol.Client.GameMain
/-! Two kinds of session that agree unless a test fires, and the claim that the test yields. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M : Model Q R} (S : Scheme Q R Leak)
  (test : S.CK → Bytes → List Bytes → Comp Q R Bool)

/-- A public key, a tag and inputs. -/
abbrev Raw := Bytes × Bytes × List Bytes

/-- The clients, the public keys offered so far, and a session start on which `test` fired. -/
def track : ∀ q : Cli (List Bytes), S.Clients × List Bytes × Option Raw →
    Comp Q R (q.Ans Leak × (S.Clients × List Bytes × Option Raw))
  | .load l, s => (fun o => (o.1, o.2,
      s.2.1 ++ [match l with | .full pk _ => pk | _ => []], s.2.2)) <$> S.fullOnly (.load l) s.1
  | .start k t xs, s => ((s.1.keys[k]?.bind id).elim (.pure false) fun ck => test ck t xs) >>=
      fun b => (fun o => (o.1, o.2, s.2.1, if b then some (s.2.1.getD k [], t, xs) else s.2.2)) <$>
        S.fullOnly (.start k t xs) s.1
  | .finish j r, s => (fun o => (o.1, o.2, s.2)) <$> S.fullOnly (.finish j r) s.1

/-- The program that runs `A` and names such a start. -/
def claimant (A : Env M Leak α) : M.Prog (Option Raw) :=
  (·.2.2.2) <$> serve (S.track test) A ({}, [], none)

variable {H : ∀ q, R q} {judge : Option Raw → Comp Q R Bool}

theorem fullOnly_keys (q s) : ∀ o ∈ ((S.fullOnly q s).eval H).support,
    match q with
    | .load (.full pk ref) => ∃ l k, May H (S.validate pk ref) (l, k) ∧ o.2.keys = s.keys ++ [k]
    | .load _ => o.2.keys = s.keys ++ [none]
    | _ => o.2.keys = s.keys := by
  rcases q with (⟨pk, ref⟩ | _) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [fullOnly, clients]
  · simp only [eval_bind, PMF.mem_support_bind_iff]
    rintro o ⟨a, ha, ho⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    exact ⟨a.1, a.2, ha, rfl⟩
  · intro o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; rfl
  all_goals
    split
    · try split_ifs with hl
      try simp at hl
      simp only [eval_bind, PMF.mem_support_bind_iff]
      rintro o ⟨a, -, ho⟩
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
      rfl
    · intro o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; rfl

theorem claimant_holds (det : ∀ k t xs, ∃ v, Gives H (test k t xs) v)
    (hj : ∀ pk ref l ck t xs, May H (S.validate pk ref) (l, some ck) →
      Gives H (test ck t xs) true → Gives H (judge (some (pk, t, xs))) true)
    {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ) (A : Env M Leak α) :
    Pr ((M.at H e t₀).run (serve (S.track test) A ({}, [], none))) (fun o => o.2.2.2.isSome) ≤
      Pr ((M.at H e t₀).run (S.claimant test A >>= fun c => (hon (judge c) : M.Prog _)))
        (· = true) := by
  have inv := serve_inv (H := H) e t₀ (h := S.track test) (fun s => s.2.1.length = s.1.keys.length ∧
      (∀ k ck, s.1.keys[k]? = some (some ck) →
        ∃ ref l, May H (S.validate (s.2.1.getD k []) ref) (l, some ck)) ∧
      (s.2.2.isSome → Gives H (judge s.2.2) true)) ?_ A (s := ({}, [], none)) (by simp)
  · rw [at_run_bind_hon, claimant]
    erw [run_map' (M := M.at H e t₀)]
    rw [PMF.bind_map, pr_bind_ex, pr_eq_ex]
    refine ex_mono _ fun o ho => ?_
    split_ifs with h
    · have : (judge o.2.2.2).eval H = _ := (inv o ho).2.2 h
      simp [this, Pr_pure]
    · exact zero_le
  rintro (l | ⟨k, t, xs⟩ | ⟨j, r⟩) ⟨s, pks, cl⟩ ⟨h1, h2, h3⟩ o <;>
    simp only [track, eval_map, eval_bind, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  · rintro ⟨o, ho, rfl⟩
    have hk := S.fullOnly_keys _ _ o ho
    have old : ∀ k ck pk, s.keys[k]? = some (some ck) →
        ∃ ref l, May H (S.validate ((pks ++ [pk]).getD k []) ref) (l, some ck) := fun k ck pk h => by
      have : k < pks.length := h1 ▸ (List.getElem?_eq_some_iff.1 h).1
      rw [List.getD_append _ _ _ _ this]; exact h2 k ck h
    have split : ∀ {x k ck}, (s.keys ++ [x])[k]? = some (some ck) →
        s.keys[k]? = some (some ck) ∨ (k = pks.length ∧ x = some ck) := fun {x k ck} h => by
      rw [List.getElem?_append] at h
      split_ifs at h with c
      · exact .inl h
      · rw [List.getElem?_singleton] at h
        split_ifs at h with c'
        exact .inr ⟨by simp only at h1; omega, Option.some.inj h⟩
    cases l with
    | full pk ref =>
      obtain ⟨l, k, hv, hk⟩ := hk
      refine ⟨by simp [hk, h1], fun i ck h => ?_, h3⟩
      rcases split (hk ▸ h) with h | ⟨rfl, rfl⟩
      exacts [old _ _ _ h, ⟨ref, l, by simpa using hv⟩]
    | short =>
      refine ⟨by simp [hk, h1], fun i ck h => ?_, h3⟩
      rcases split (hk ▸ h) with h | ⟨-, h⟩
      exacts [old _ _ _ h, nomatch h]
  · rintro ⟨b, hb, o, ho, rfl⟩
    have hk : o.2.keys = s.keys := S.fullOnly_keys _ _ o ho
    refine ⟨hk ▸ h1, hk ▸ h2, ?_⟩
    cases b
    · exact h3
    rcases e : s.keys[k]? with _ | _ | ck <;> simp [e] at hb
    obtain ⟨ref, l, hv⟩ := h2 k ck e
    obtain ⟨v, hv'⟩ := det ck t xs
    obtain rfl : true = v := by simpa [show (test ck t xs).eval H = _ from hv'] using hb
    exact fun _ => hj _ _ _ _ _ _ hv hv'
  · rintro ⟨o, ho, rfl⟩
    have hk : o.2.keys = s.keys := S.fullOnly_keys _ _ o ho
    exact ⟨hk ▸ h1, hk ▸ h2, h3⟩

variable {St St' : Type} {b b' f f'} (rel : St → St' → Prop)

/-- The same clients, with related sessions. -/
def Alike (s : Final.Clients S.CK St) (s' : Final.Clients S.CK St') : Prop :=
  s' = s.withSessions s'.sessions ∧
    List.Forall₂ (Option.Rel fun x y => x.1 = y.1 ∧ rel x.2 y.2) s.sessions s'.sessions

theorem alike_step
    (hf : ∀ x y r, rel x y →
      Lift (fun o o' => o.1 = o'.1 ∧ rel o.2 o'.2) 0 ((f x r).eval H) ((f' y r).eval H))
    (q : Cli (List Bytes)) {s s'} (h : S.Alike rel s s')
    (hb : ∀ k t xs ck, q = .start k t xs → s.keys[k]? = some (some ck) →
      Lift (Both fun x y => x.1 = y.1 ∧ rel x.2 y.2) 0 ((b ck t xs).eval H) ((b' ck t xs).eval H)) :
    Lift (fun o o' => o.1 = o'.1 ∧ S.Alike rel o.2 o'.2) 0
      (((S.sessions (St := St) b f).fullOnly q s).eval H)
      (((S.sessions (St := St') b' f').fullOnly q s').eval H) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨l', rfl⟩ : ∃ l', s' = s.withSessions l' := ⟨_, h1⟩
  change List.Forall₂ _ _ l' at h2
  have hr : ∀ n : ℕ, ¬ (⊤ : ℕ∞) ≤ n := by simp
  rcases q with (⟨pk, ref⟩ | _) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;>
    simp only [fullOnly, clients, Clients.withSessions, hr, if_false]
  · simp only [eval_bind]
    exact Lift.bind_same _ fun a _ => .pure ⟨rfl, rfl, h2⟩
  · exact .pure ⟨rfl, rfl, h2⟩
  · rcases e : s.keys[k]? with _ | _ | ck
    iterate 2 exact .pure ⟨rfl, rfl, List.rel_append h2 (.cons .none .nil)⟩
    simp only [eval_bind]
    refine ((hb k t xs ck rfl e).bind (δ := 0) ?_).mono (fun _ _ x => x) (by simp)
    rintro ⟨l, o⟩ - ⟨l', o'⟩ - ⟨rfl, c⟩
    cases c with
    | none => exact .pure ⟨rfl, rfl, List.rel_append h2 (.cons .none .nil)⟩
    | some c =>
      exact .pure ⟨by simp [c.1], rfl, List.rel_append h2 (.cons (.some ⟨rfl, c.2⟩) .nil)⟩
  · rcases Client.forall₂_get h2 j with ⟨e, e'⟩ | ⟨x, y, e, e', c⟩ <;> simp only [e, e']
    · exact .pure ⟨rfl, rfl, h2⟩
    cases c with
    | none => exact .pure ⟨rfl, rfl, h2⟩
    | @some x y c =>
      obtain ⟨a, x⟩ := x
      obtain ⟨_, y⟩ := y
      obtain ⟨rfl, c⟩ := c
      simp only [eval_bind]
      refine ((hf x y r c).bind (δ := 0) ?_).mono (fun _ _ x => x) (by simp)
      rintro ⟨o, x'⟩ - ⟨_, y'⟩ - ⟨rfl, c'⟩
      exact .pure ⟨rfl, rfl, Client.forall₂_set h2 j (.some ⟨rfl, c'⟩)⟩

omit rel in
theorem track_fst {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ) (A : Env M Leak α) :
    (M.at H e t₀).run (Prod.fst <$> serve (S.track test) A ({}, [], none)) =
      (M.at H e t₀).run (Prod.fst <$> serve S.fullOnly A {}) := by
  refine serve_fst_eq e t₀ (fun s s' => s.1 = s') ?_ A rfl
  rintro (l | ⟨k, t, xs⟩ | ⟨j, r⟩) s _ rfl <;> simp only [track, eval_map, eval_bind]
  · exact Lift.map_left (.refl _ fun _ _ => ⟨rfl, rfl⟩)
  · exact Lift.bind_left fun _ _ => Lift.map_left (.refl _ fun _ _ => ⟨rfl, rfl⟩)
  · exact Lift.map_left (.refl _ fun _ _ => ⟨rfl, rfl⟩)

theorem until_test (det : ∀ k t xs, ∃ v, Gives H (test k t xs) v)
    (hb : ∀ k t xs, Gives H (test k t xs) false →
      Lift (Both fun x y => x.1 = y.1 ∧ rel x.2 y.2) 0 ((b k t xs).eval H) ((b' k t xs).eval H))
    (hf : ∀ x y r, rel x y →
      Lift (fun o o' => o.1 = o'.1 ∧ rel o.2 o'.2) 0 ((f x r).eval H) ((f' y r).eval H))
    {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ) (A : Env M Leak α) :
    Close (Pr ((M.at H e t₀).run (serve ((S.sessions (St := St) b f).track test) A ({}, [], none)))
        fun o => o.2.2.2.isSome)
      ((M.at H e t₀).run (Prod.fst <$> serve (S.sessions (St := St) b f).fullOnly A {}))
      ((M.at H e t₀).run (Prod.fst <$> serve (S.sessions (St := St') b' f').fullOnly A {})) := by
  rw [← track_fst (S.sessions (St := St) b f) test e t₀ A]
  have := serve_until_bad (H := H) e t₀ (h := (S.sessions (St := St) b f).track test)
    (h' := (S.sessions (St := St') b' f').fullOnly) (fun s s' => S.Alike rel s.1 s')
    (fun s => s.2.2.isSome) (fun _ => False) ?_ (by simp) ?_ A (s := ({}, [], none)) (s' := {})
    ⟨rfl, .nil⟩
  · erw [run_map' (M := M.at H e t₀), run_map' (M := M.at H e t₀)]
    simpa using this.close_bad_left (bad := fun o => o.2.2.2.isSome) fun _ _ x =>
      x.imp_right fun x => (x.resolve_left id).1
  · rintro (l | ⟨k, t, xs⟩ | ⟨j, r⟩) s h o <;>
      simp only [track, eval_map, eval_bind, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    · rintro ⟨o, -, rfl⟩; exact h
    · rintro ⟨b, -, o, -, rfl⟩; cases b <;> simp [h]
    · rintro ⟨o, -, rfl⟩; exact h
  rintro (l | ⟨k, t, xs⟩ | ⟨j, r⟩) s s' h - - <;> simp only [track, eval_map, eval_bind]
  · exact Lift.map_left ((S.alike_step rel hf _ h (by simp)).mono (fun _ _ x => .inr (.inr x)) le_rfl)
  · refine Lift.bind_left fun v hv => Lift.map_left ?_
    cases v
    · refine (S.alike_step rel hf _ h ?_).mono (fun _ _ x => .inr (.inr x)) le_rfl
      rintro _ _ _ ck ⟨⟩ e
      obtain ⟨v, hv'⟩ := det ck t xs
      obtain rfl : false = v := by simpa [e, show (test ck t xs).eval H = _ from hv'] using hv
      exact hb _ _ _ hv'
    · exact .of_forall fun _ _ _ _ => .inl rfl
  · exact Lift.map_left ((S.alike_step rel hf _ h (by simp)).mono (fun _ _ x => .inr (.inr x)) le_rfl)

end Sylvanite.Final.Scheme
