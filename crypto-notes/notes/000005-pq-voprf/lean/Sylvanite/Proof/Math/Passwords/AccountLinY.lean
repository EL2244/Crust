import Sylvanite.Proof.Math.Passwords.AccountMild
import Sylvanite.Proof.Math.Passwords.WebLin
import Sylvanite.Proof.Math.Passwords.AccountMoreLin
/-! The simulator uses each session once and no server's key. -/
namespace Sylvanite.Pw
open Final Harden Ind Web
open Sylvanite.Comp hiding pure
variable {K St SK α β G : Type} {RG : G → Type}

theorem Lin.lands {Φ : α → β → Tab K St SK → Prop} {T c c'} (h : Lin Φ T c c') {P P'} (p : Lands P c) (p' : Lands P' c') :
    Lin (fun a b T => Φ a b T ∧ P a ∧ P' b) T c c' := by
  induction h with
  | pure h => exact .pure ⟨h, p, p'⟩
  | sample q _ ih => exact .sample q fun r => ih r (p r) (p' r)
  | block s _ ih => exact .block s fun r => ih r (p r).2 (p' r).2
  | rand n _ ih => exact .rand n fun r => ih r (p r).2 (p' r).2
  | hard a b c _ ih => exact .hard a b c fun r => ih r (p r).2 (p' r).2
  | gen _ ih => exact .gen fun r => ih r (p r).2 (p' _).2
  | corrupt x _ ih => exact .corrupt x fun r => ih r (p r).2 (p' r).2
  | evaluate a b x _ ih => exact .evaluate a b x fun r => ih r (p r).2 (p' r).2
  | validate a b _ ih => exact .validate a b fun r => ih r (p r).2 (p' _).2
  | blind a b x _ ih => exact .blind a b x fun r => ih r (p r).2 (p' _).2
  | finalize a x _ ih => exact .finalize a x fun r => ih r (p r).2 (p' r).2

/-- A program over the steps of a linear game. -/
theorem Lin.over {σ σ'} {g : ∀ q, σ → Hon K St SK (RG q × σ)} {g' : ∀ q, σ' → Hon ℕ ℕ ℕ (RG q × σ')}
    {R : σ → σ' → Tab K St SK → Prop}
    (h : ∀ q s s' T, R s s' T → Lin (fun o o' T' => o.1 = o'.1 ∧ R o.2 o'.2 T') T (g q s) (g' q s'))
    (c : Comp G RG α) {s s' T} (r : R s s' T) : Lin (fun o o' T' => o.1 = o'.1 ∧ R o.2 o'.2 T') T (c.sim g s) (c.sim g' s') := by
  induction c generalizing s s' T with
  | pure => exact .pure ⟨rfl, r⟩
  | sample p _ ih => exact .sample p fun x => ih x r
  | query q _ ih => exact (h q _ _ _ r).bind fun ⟨_, _⟩ ⟨_, _⟩ _ ⟨e, r⟩ => by cases e; exact ih _ r

theorem client_over {σ} {g : ∀ q, σ → Hon ℕ ℕ ℕ (RG q × σ)} (h : ∀ q s, (g q s).Client) (c : Comp G RG α) (s) :
    Hon.Client (c.sim g s) := by
  induction c generalizing s with
  | pure => exact cl_pure _
  | sample p _ ih => exact .sample _ _ _ fun x => ih x s
  | query q _ ih => exact cl_bind (h q s) fun o => ih _ _

namespace Account
variable (shape : Bytes → Option Shape) (b : Bool)

theorem mild_linear : (mild shape b).Linear := fun K St SK => by
  obtain ⟨R, i, st, tk, jd⟩ := more_linear shape b K St SK
  refine ⟨fun s s' T => R s s' T ∧ s.sided = s'.sided ∧ s.Hush ∧ s'.Hush, ?_, ?_, fun _ _ _ _ r => r,
    fun a s s' T r => jd a s s' T r.1⟩
  · cases i with | pure r => exact .pure ⟨r, rfl, ⟨nofun, nofun⟩, nofun, nofun⟩
  · rintro q s s' T ⟨r, e, u, u'⟩
    have e₁ : s.back.stored.map (·.2) = s'.back.stored.map (·.2) := congrArg Sided.stored e
    have e₂ : s.back.unknown = s'.back.unknown := congrArg Sided.unknown e
    have e₃ : q.fix (s'.back.stored.map (·.2)) s'.back.unknown = q.fix (s.back.stored.map (·.2)) s.back.unknown := by
      rw [e₁, e₂]
    have key (p p' : (p : More) ×' p.Ans = q.Ans) (z : p' = p) :
        Lin (fun o o' T' => o.1 = o'.1 ∧ R o.2 o'.2 T' ∧ Rear.sided o.2 = Rear.sided o'.2 ∧ Rear.Hush o.2 ∧ Rear.Hush o'.2) T
          ((fun o => ((p.2 ▸ o.1 : q.Ans), o.2)) <$> (more shape b).step p.1 s)
          ((fun o => ((p'.2 ▸ o.1 : q.Ans), o.2)) <$> (more shape b).step p'.1 s') := by
      subst z
      refine ((st _ s s' T r).lands (more_sided shape b _ s u) (more_sided shape b _ s' u')).bind ?_
      rintro ⟨a, t⟩ ⟨_, t'⟩ T' ⟨⟨rfl, r⟩, x, y⟩
      exact .pure ⟨rfl, r, x.1.trans (e ▸ y.1.symm), x.2, y.2⟩
    exact key _ _ e₃

theorem actor_linear : (actor shape).game.Linear := fun K St SK => by
  obtain ⟨R, i, st, -, -⟩ := mild_linear shape true K St SK
  refine ⟨fun s s' T => s.1 = s'.1 ∧ s.2.1 = s'.2.1 ∧ R s.2.2 s'.2.2 T, ?_, ?_, fun _ _ _ _ r => r, fun _ _ _ _ _ => rfl⟩
  · cases i with | pure r => exact .pure ⟨rfl, rfl, r⟩
  · rintro (⟨n, m, x⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) ⟨a, t, s⟩ ⟨_, _, s'⟩ T ⟨rfl, rfl, r⟩ <;> simp only [Actor.game, actor]
    · split
      · rw [Functor.map_map, Functor.map_map]
        exact (Lin.over st _ r).bind fun ⟨_, _⟩ ⟨_, _⟩ _ ⟨e, r⟩ => by cases e; exact .pure ⟨rfl, rfl, rfl, r⟩
      · exact .pure ⟨rfl, rfl, rfl, r⟩
    · exact .pure ⟨trivial, rfl, rfl, r⟩
    · rw [Functor.map_map, Functor.map_map]
      exact (Lin.over st _ r).bind fun ⟨_, _⟩ ⟨_, _⟩ _ ⟨e, r⟩ => by cases e; exact .pure ⟨rfl, rfl, rfl, r⟩
    · exact .pure ⟨rfl, rfl, rfl, r⟩

private theorem cl_map {p : Hon ℕ ℕ ℕ α} {f : α → β} (h : p.Client) : (f <$> p).Client := Comp.Cost.map h _

private theorem shop_client (q) (s : Shop ℕ ℕ) : Hon.Client (s.step shape q) := by
  have web (c : Cfg) : ClP (c.web s.keys) := ClP.bind (.check ..) fun _ => (ClP.need ..).bind fun _ => .pure' _
  cases q <;> simp only [Shop.step, Shop.begin]
  · exact cl_map (cl_ask rfl)
  · exact cl_map ((web _).bind fun _ => (ClP.check ..).bind fun _ => (ClP.enrol ..).bind fun _ => .pure' _)
  · exact cl_map ((web _).bind fun _ => (ClP.verify ..).bind fun _ => .pure' _)
  · exact cl_map ((web _).bind fun _ => (ClP.need ..).bind fun _ => (ClP.rekey ..).bind fun _ => .pure' _)
  · split
    exacts [cl_pure _, cl_map (ClP.enrolled ..), cl_map (ClP.verified ..)]

theorem more_client (q) (s : Rear ℕ ℕ) : Hon.Client ((more shape b).step q s) := by
  refine cl_bind (by unfold Rear.draw; split; exacts [cl_pure _, cl_map (cl_ask rfl)]) fun t => ?_
  have s (q x) := shop_client shape q x
  rcases q with _ | (_ | _ | ⟨c, i | a, pw⟩ | _ | ⟨j, r⟩) | ⟨c, i, a, pw⟩ | ⟨c, i, pw⟩ | ⟨c, i⟩ <;>
    simp only [Rear.act, Back.step, Back.begin]
  · exact cl_pure _
  · exact cl_map (cl_map (s ..))
  · refine cl_map ?_; split; exacts [cl_pure _, cl_map (s ..)]
  · refine cl_map ?_; split
    · split; exacts [cl_pure _, cl_map (s ..)]
    · exact cl_pure _
  · refine cl_map ?_; split; exacts [cl_pure _, cl_map (s ..)]
  · exact cl_pure _
  · exact cl_map (cl_map (s ..))
  · cases t.back.stored[i]?; exacts [cl_pure _, cl_map (cl_map (s ..))]
  · cases t.back.stored[i]?; exacts [cl_pure _, cl_map (cl_map (s ..))]
  · rcases t.got.lookup i with _ | k
    · exact cl_pure _
    · refine cl_map ?_; cases t.back.opened[k]?; exacts [cl_pure _, cl_map (s ..)]

theorem actor_client (m i l s) : ((actor shape).step m i l s).Client :=
  cl_map (client_over (fun _ _ => cl_map (more_client ..)) ..)
theorem actor_ask_client (x s) : ((actor shape).ask x s).Client :=
  cl_map (client_over (fun _ _ => cl_map (more_client ..)) ..)

end Account
end Sylvanite.Pw
