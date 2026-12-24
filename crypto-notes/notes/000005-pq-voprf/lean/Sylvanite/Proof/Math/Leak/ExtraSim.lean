import Sylvanite.Spec.Leak.ExtraClaims
import Sylvanite.Proof.Math.Leak.ExtraClientGames
import Sylvanite.Proof.Math.Leak.ExtraPw
/-! Simulated clients and the laws for `S.addLeak E`. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Tell Extra
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak Leak' : Type} {M : Model Q R} {H : ∀ q, R q}
  {E : View → Comp Q R (Leak → Leak')} {e : View → Leak → Leak'} {α : Type} {S : Scheme Q R Leak}
  {X : S.ClientSim} {L : S.Last}

/-- The scheme with other clients. -/
@[reducible] def Scheme.withOtherClients (S : Scheme Q R Leak) (St : Type)
    (b : S.CK → Bytes → List Bytes → Comp Q R (Leak × Option (Bytes × St)))
    (f : St → Bytes → Comp Q R ((Leak × Option (List Bytes)) × St)) : Scheme Q R Leak :=
  { S with St := St, blind := b, finalize := f }

def Clients.renamed {K A B : Type} (φ : A → B) (s : Clients K A) : Clients K B :=
  { s with sessions := s.sessions.map (Option.map (Prod.map id φ)) }

theorem others_step {St b f} (φ : S.St → St)
    (hb : ∀ k t xs, (b k t xs).eval H = ((S.blind k t xs).eval H).map (Prod.map id (Option.map (Prod.map id φ))))
    (hf : ∀ st r, (f (φ st) r).eval H = ((S.finalize st r).eval H).map (Prod.map id φ)) (lim q) (s : S.Clients) :
    Lift (fun o o' => o.1 = o'.1 ∧ o.2 = o'.2.renamed φ) 0
      (((S.withOtherClients St b f).clients lim q (s.renamed φ)).eval H) ((S.clients lim q s).eval H) := by
  obtain ⟨keys, ses, v, sh, p, a, n⟩ := s
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [clients, Clients.renamed]
  · simp only [eval_bind]; exact Lift.bind_same _ fun o _ => Lift.pure ⟨rfl, rfl⟩
  · by_cases c : r ∉ v.map Prod.fst
    · erw [if_pos c, if_pos c]; exact Lift.pure ⟨rfl, by simp⟩
    · erw [if_neg c, if_neg c]; simp only [eval_bind]; exact Lift.bind_same _ fun o _ => Lift.pure ⟨rfl, rfl⟩
  · rcases keys[k]? with _ | _ | ck
    · exact Lift.pure ⟨rfl, by simp⟩
    · exact Lift.pure ⟨rfl, by simp⟩
    · simp only [eval_bind, hb, PMF.bind_map]
      refine Lift.bind_same _ fun ⟨l, o⟩ _ => Lift.pure ?_
      cases o <;> simp
  · rw [List.getElem?_map]
    rcases ses[j]? with _ | _ | ⟨c, st⟩
    · exact Lift.pure ⟨rfl, rfl⟩
    · exact Lift.pure ⟨rfl, rfl⟩
    · simp only [Option.map, Prod.map, id]
      by_cases c : lim ≤ n
      · erw [if_pos c, if_pos c]; exact Lift.pure ⟨rfl, rfl⟩
      · erw [if_neg c, if_neg c]; simp only [eval_bind, hf, PMF.bind_map]
        exact Lift.bind_same _ fun o _ => Lift.pure ⟨rfl, by simp [List.map_set]⟩

theorem simulated_told {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok)
    (hE : ∀ H, ok H → ∃ e : View → Leak → Leak', ∀ v, Gives H (E v) (e v)) (exact lim) (A : Env M Leak' α) :
    ((S.addLeak E).simulated (X.addLeak E) exact).withClients lim A =
      (S.simulated X exact).withClients lim (env.told E A) := by
  rw [← withClients_told hM hE]
  refine hM.run_eq fun H h _ x t => (hE H h).elim fun _ hE => ?_
  rw [at_serve (H := H) x t, at_serve (H := H) x t]
  let φ : ((S.simulated X exact).addLeak E).St → _ := fun s => (s.1.1, s.1.2, s.2)
  refine serve_fst_eq x t (fun s' s => s' = Clients.renamed φ s) (fun q _ s h => h ▸
    others_step (S := (S.simulated X exact).addLeak E)
      (b := ((S.addLeak E).simulated (X.addLeak E) exact).blind)
      (f := ((S.addLeak E).simulated (X.addLeak E) exact).finalize) φ ?_ ?_ lim q s) A rfl
  · intro k t xs
    simp only [simulated, eval_map, eval_completed hE, PMF.map_comp]
    congr 1; funext ⟨l, o⟩; cases o <;> rfl
  · rintro ⟨⟨a, st⟩, m⟩ r
    simp only [simulated, φ, eval_bind, eval_map, eval_completed hE, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    congr 1; funext ⟨⟨l, d⟩, st⟩
    cases d
    · exact eval_pure_map rfl
    · simp only [Function.comp, eval_bind, PMF.map_bind]
      congr 1; funext o; exact eval_pure_map rfl

section laws
variable (hE : ∀ v, Gives H (E v) (e v))
include hE

theorem snd_completed {β} (v) (c : Comp Q R (Leak × β)) :
    ((completed E v c).eval H).map Prod.snd = (c.eval H).map Prod.snd := by
  rw [eval_completed hE, PMF.map_comp]; rfl

theorem mem_completed {β v} {c : Comp Q R (Leak × β)} {l a}
    (h : (l, a) ∈ ((completed E v c).eval H).support) : ∃ l', (l', a) ∈ (c.eval H).support := by
  rw [eval_completed hE] at h
  obtain ⟨⟨l', a'⟩, m, h⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  cases h; exact ⟨l', m⟩

theorem Scheme.Consistent.addLeak (h : S.Consistent H) : (S.addLeak E).Consistent H := by
  intro s hs l sk pk m t x
  rw [eval_map] at m
  obtain ⟨⟨l', _ | k⟩, m', c⟩ := (PMF.mem_support_map_iff _ _ _).1 m <;> cases c
  obtain ⟨l, m⟩ := mem_completed hE m'
  exact (h s hs l _ _ m t x).trans (snd_completed hE _ _).symm

theorem Scheme.Verifies.addLeak (h : S.Verifies H) : (S.addLeak E).Verifies H := fun sk t x y => by
  refine (snd_completed hE _ _).trans ((h sk.1 t x y).trans ?_)
  rw [eval_completed hE, PMF.map_comp]; rfl

theorem Scheme.ClientSim.Names.addLeak (h : X.Names H) : (X.addLeak E).Names H :=
  ⟨h.det, fun pk r _ ck m => (mem_completed hE m).elim fun l m => h.full pk r l ck m⟩

theorem Scheme.ClientSim.NamesShort.addLeak (h : X.NamesShort H) : (X.addLeak E).NamesShort H :=
  fun pk r _ ck sh _ ck' a b c => (mem_completed hE a).elim fun l a => (mem_completed hE c).elim fun l' c =>
    h pk r l ck sh l' ck' a b c
end laws

end Sylvanite.Final
