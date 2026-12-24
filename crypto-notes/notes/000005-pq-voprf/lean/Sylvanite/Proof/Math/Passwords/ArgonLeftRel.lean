import Sylvanite.Proof.Math.Passwords.ArgonLeftKit
/-! The game on cells does not depend on what the changed simulator reads at the functionality's points. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Uc Final.Model Sylvanite.Comp
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard hard' : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate} {π : Par}
  {F F' : ∀ q : MQ ef blank, MR ef blank q}

section
variable {X : Uc.Simulator M (ef.world ob blank) Leak} (ρ : X.σ → X.σ → Prop)
  (hH : ∀ s, F (.inl (.inr (.inl s))) = F' (.inl (.inr (.inl s)))) (hE : ∀ q, F (.inr q) = F' (.inr q))
  (hS : ∀ q t t' s, ρ t t' → LE F F' (fun o o' => o.1 = o'.1 ∧ ρ o.2.1 o'.2.1 ∧ o.2.2 = o'.2.2)
    (simA ef ob blank X π true q t s) (simA ef ob blank X π true q t' s))
def TRel (s s' : TS ef ob blank X) : Prop := s.1 = s'.1 ∧ ρ s.2.1 s'.2.1 ∧ s.2.2 = s'.2.2
include hH hE hS

theorem tcall_rel (q : Pw.Call ℕ St' ℕ) (s s') (hq : Price.of { hard := 1 } q = 0) (h : TRel ρ s s') :
    LE F F' (fun o o' => o.1 = o'.1 ∧ q.fit o.1 ∧ TRel ρ o.2 o'.2) (tcall ef ob blank hard S X ver π true q s)
      (tcall ef ob blank hard' S X ver π true q s') := by
  obtain ⟨l, t, f, a⟩ := s
  obtain ⟨_, t', _⟩ := s'
  obtain ⟨rfl, h, rfl⟩ := h
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | ⟨j | ⟨nm, z⟩ | _ | _ | _, r⟩ <;> simp only [tcall]
  · exact (LE.of_eq rfl rfl (hH _)).map fun _ _ e => ⟨e, trivial, rfl, h, by rw [e]⟩
  · split_ifs with c
    · exact (LE.of_eq rfl rfl (hE _)).map fun _ _ e => ⟨by rw [e], first_length c.2 _, rfl, h, rfl⟩
    · exact (LE.coin _).map fun _ _ e => ⟨e.1, length_bytes e.2, rfl, h, rfl⟩
  · cases hq
  · refine (hS _ _ _ _ h).bind ?_
    rintro ⟨⟨_, _⟩, _, _, _⟩ ⟨_, _, _⟩ ⟨rfl, e, rfl⟩
    exact .pure ⟨rfl, trivial, rfl, e, rfl⟩
  · split_ifs
    · exact .pure ⟨rfl, trivial, rfl, h, rfl⟩
    · exact (hS _ _ _ _ h).map fun _ _ e => ⟨by rw [e.1], trivial, rfl, e.2⟩
  · split_ifs
    · exact .pure ⟨rfl, trivial, rfl, h, rfl⟩
    refine (hS _ _ _ _ h).bind ?_
    rintro ⟨⟨_, ok⟩, _, _, _⟩ ⟨_, _, _⟩ ⟨rfl, e, rfl⟩
    cases ok
    · exact .pure ⟨rfl, trivial, rfl, e, rfl⟩
    refine (hS _ _ _ _ e).bind ?_
    rintro ⟨_, _, _, _⟩ ⟨_, _, _⟩ ⟨rfl, e, rfl⟩
    exact .pure ⟨rfl, trivial, rfl, e, rfl⟩
  · refine (hS _ _ _ _ h).bind ?_
    rintro ⟨⟨_, _⟩, _, _, _⟩ ⟨_, _, _⟩ ⟨rfl, e, rfl⟩
    exact .pure ⟨rfl, trivial, rfl, e, rfl⟩
  · split
    · exact .pure ⟨rfl, trivial, rfl, h, rfl⟩
    refine (hS _ _ _ _ h).bind ?_
    rintro ⟨⟨_, _⟩, _, _, _⟩ ⟨_, _, _⟩ ⟨rfl, e, rfl⟩
    exact .pure ⟨rfl, trivial, rfl, e, rfl⟩
  · split
    · exact .pure ⟨rfl, trivial, rfl, h, rfl⟩
    refine (hS _ _ _ _ h).bind ?_
    rintro ⟨⟨_, _⟩, _, _, _⟩ ⟨_, _, _⟩ ⟨rfl, e, rfl⟩
    dsimp only
    split <;> exact .pure ⟨rfl, trivial, rfl, e, rfl⟩
  · split
    · split_ifs
      · exact .pure ⟨rfl, trivial, rfl, h, rfl⟩
      · exact (LE.of_eq rfl rfl (hE _)).map fun _ _ e => ⟨by rw [e], trivial, rfl, h, rfl⟩
    · exact .pure ⟨rfl, trivial, rfl, h, rfl⟩
  · exact .pure ⟨rfl, trivial, rfl, h, rfl⟩
  · exact .pure ⟨rfl, trivial, rfl, h, rfl⟩
  · split
    · split_ifs
      · exact (LE.of_eq rfl rfl (hE _)).map fun _ _ e => ⟨by rw [e], trivial, rfl, h, rfl⟩
      · exact .pure ⟨rfl, trivial, rfl, h, rfl⟩
    · exact .pure ⟨rfl, trivial, rfl, h, rfl⟩

theorem top_rel (h₀ : ρ X.init X.init) (b) (A : Adv M Leak Op Op.Ans α) :
    LE F F' (fun o o' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ o.2.aux = o'.2.aux)
      (top ef ob blank hard S X ver shape rates π true b A) (top ef ob blank hard' S X ver shape rates π true b A) := by
  refine (LE.sim' A (fun s s' : GS ef ob blank X => s.1 = s'.1 ∧ s.1.Short ∧ TRel ρ s.2 s'.2) ?_
    ⟨rfl, ⟨by simp, by simp, by simp⟩, rfl, h₀, rfl⟩).mono fun _ _ e => ⟨e.1, e.2.1, congrArg Prod.snd e.2.2.2.2.2⟩
  rintro (q | q | q) ⟨s, l, t, f, a⟩ ⟨_, _, t', _⟩ ⟨rfl, k, rfl, h, rfl⟩
  · exact (hS _ _ _ _ h).map fun _ _ e => ⟨e.1, rfl, k, rfl, e.2⟩
  · simp only [tstep, if_true]
    refine (LE.sim (stepS_noHard shape rates b q s k) (TRel ρ) (tcall_rel ρ hH hE hS) (s := (l, t, f, before shape π true q s f a))
      (t := (l, t', f, before shape π true q s f a)) ⟨rfl, h, rfl⟩).bind ?_
    rintro ⟨⟨r, z⟩, l, t, f, a⟩ ⟨_, _, t', _⟩ ⟨rfl, k, rfl, h, rfl⟩
    refine LE.map (Φ := fun s s' : GS ef ob blank X => s.1 = s'.1 ∧ s.1.Short ∧ TRel ρ s.2 s'.2) ?_ fun _ _ e => ⟨rfl, e⟩
    obtain ⟨a', e₁, e₂⟩ : ∃ a', after ef ob blank X π true q s z (l, t, f, a) = (l, t, f, a') ∧
        after ef ob blank X π true q s z (l, t', f, a) = (l, t', f, a') := by
      unfold after; split
      iterate 2
        split
        · split_ifs <;> exact ⟨_, rfl, rfl⟩
        · exact ⟨_, rfl, rfl⟩
      exact ⟨_, rfl, rfl⟩
    dsimp only
    rw [e₁, e₂]
    unfold drawn
    dsimp only
    split
    · exact (LE.of_eq rfl rfl (hH _)).map fun _ _ e => ⟨rfl, k, rfl, h, by rw [e]⟩
    · exact .pure ⟨rfl, k, rfl, h, rfl⟩
  · exact .pure ⟨rfl, rfl, k, rfl, h, rfl⟩
end

variable [AddCommGroup O] {X : Uc.Simulator M (ef.world ob blank) Leak} {φA : Arg → O} {φF : Triple → O}
  (he : IsEmpty ef.E) (hH : ∀ s, F (.inl (.inr (.inl s))) = F' (.inl (.inr (.inl s))))
  (hP : ∀ r l t, F (.inl (.inr (.inr (.other r l, t)))) = F' (.inl (.inr (.inr (.other r l, t)))))

/-- The same points and values were seen. -/
def SameSeen (l l' : Seen O) : Prop := List.Forall₂ (fun e e' => e.1 = e'.1 ∧ e.2.1 = e'.2.1) l l'

omit [AddCommGroup O] in
theorem readOwn_rel (t f a) : LE F F' (fun o o' => o.2 = o'.2) (readOwn ef blank π true t f a)
    (readOwn ef blank π true t f a) := by
  unfold readOwn; dsimp only; split_ifs
  · exact .pure rfl
  · exact (LE.of_eq (Φ := fun _ _ => True) rfl rfl trivial).map fun _ _ _ => rfl

include he hH hP in
theorem fixed_rel (q t t' s) (h : t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ SameSeen t.2.2 t'.2.2) :
    LE F F' (fun o o' => o.1 = o'.1 ∧ (o.2.1.1 = o'.2.1.1 ∧ o.2.1.2.1 = o'.2.1.2.1 ∧ SameSeen o.2.1.2.2 o'.2.1.2.2) ∧ o.2.2 = o'.2.2)
      (simA ef ob blank (fixedSim ef ob blank X φA φF false) π true q t s)
      (simA ef ob blank (fixedSim ef ob blank X φA φF false) π true q t' s) := by
  obtain ⟨t, c, l⟩ := t
  obtain ⟨_, _, l'⟩ := t'
  obtain ⟨rfl, rfl, h⟩ := h
  have app : ∀ {l l' : Seen O} {p y m m'}, SameSeen l l' → SameSeen (l ++ [(p, y, m)]) (l' ++ [(p, y, m')]) :=
    fun h => List.rel_append h (.cons ⟨rfl, rfl⟩ .nil)
  have ps : ∀ q, LE F F' (fun o o' => o.1.1 = o'.1.1 ∧ (o.1.2.1 = o'.1.2.1 ∧ o.1.2.2.1 = o'.1.2.2.1 ∧
      SameSeen o.1.2.2.2 o'.1.2.2.2) ∧ o.2 = o'.2)
      ((pass ef ob blank X (fun t => Pure.pure (φF t)) (rd ef ob blank) q (t, c, l)).sim (acc ef ob blank π true) s)
      ((pass ef ob blank X (fun t => Pure.pure (φF t)) (rd ef ob blank) q (t, c, l')).sim (acc ef ob blank π true) s) := fun q => by
    simp only [pass, sim_map, sim_sim]
    refine LE.map (LE.map (LE.sim' _ (fun u u' : Seen O × Uc.Fn × Aux => SameSeen u.1 u'.1 ∧ u.2 = u'.2) ?_ ⟨h, rfl⟩)
      (Ψ := fun o o' => o.1.1 = o'.1.1 ∧ SameSeen o.1.2 o'.1.2 ∧ o.2 = o'.2) fun _ _ e => ⟨e.1, e.2⟩)
      fun _ _ e => ⟨by rw [e.1], ⟨by rw [e.1], rfl, e.2.1⟩, e.2.2⟩
    rintro ((e | x | ⟨i | _, p⟩) | p) ⟨u, s⟩ ⟨u', _⟩ ⟨k, rfl⟩ <;> simp only [inner]
    · exact he.elim e.1
    · exact LE.of_eq rfl rfl ⟨hH _, k, rfl⟩
    · split_ifs
      · exact .pure ⟨rfl, app k, rfl⟩
      · exact .pure ⟨rfl, k, rfl⟩
    · exact LE.of_eq rfl rfl ⟨hP .., k, rfl⟩
    · split_ifs
      · exact .pure ⟨rfl, app k, rfl⟩
      simp only [sim_bind, Model.call, sim_ask, acc, map_bind]
      split
      · simp only [bind_map_left]
        exact (readOwn_rel _ _ _).bind fun _ _ e => .pure ⟨rfl, app k, e⟩
      · exact .pure ⟨rfl, k, rfl⟩
  rcases q with ((q | a) | q) | q
  · exact (ps _).map fun _ _ e => e
  · suffices k : LE F F' (fun o o' => o.1 = o'.1 ∧ o.2 = o'.2)
        ((argCall ef ob blank (fun a _ m => Pure.pure (ob (if false then m + φA a else φA a))) c l a).sim (acc ef ob blank π true) s)
        ((argCall ef ob blank (fun a _ m => Pure.pure (ob (if false then m + φA a else φA a))) c l' a).sim (acc ef ob blank π true) s) by
      have := k.map (k := fun o => (o.1, (t, c, l), o.2)) (k' := fun o => (o.1, (t, c, l'), o.2))
        (Ψ := fun o o' => o.1 = o'.1 ∧ (o.2.1.1 = o'.2.1.1 ∧ o.2.1.2.1 = o'.2.1.2.1 ∧ SameSeen o.2.1.2.2 o'.2.1.2.2) ∧
          o.2.2 = o'.2.2) fun _ _ e => ⟨e.1, ⟨rfl, rfl, h⟩, e.2⟩
      simp only [simA, fixedSim, mk]
      erw [sim_map, sim_map, Functor.map_map, Functor.map_map]
      exact this
    have : Option.Rel (fun e e' => e.1 = e'.1) (l.find? (ob ·.2.1 = a.2.2)) (l'.find? (ob ·.2.1 = a.2.2)) := by
      clear ps; dsimp only at h; induction h with
      | nil => exact .none
      | cons e _ ih => simp only [List.find?_cons, e.2]; split; exacts [.some e.1, ih]
    unfold argCall
    generalize l.find? _ = x, l'.find? _ = y at this
    cases this with
    | none => exact .pure ⟨rfl, rfl⟩
    | some e =>
      simp only [e, Bool.false_eq_true, if_false]
      split_ifs
      · change LE F F' _ (acc ef ob blank π true (.inl (.inr (.inr _))) s >>= _) (acc ef ob blank π true (.inl (.inr (.inr _))) s >>= _)
        refine LE.bind (Φ := fun o o' => o.2 = o'.2) ?_ fun _ _ e => .pure ⟨rfl, e⟩
        simp only [acc]; split_ifs
        exacts [.pure rfl, readOwn_rel _ _ _]
      · exact .pure ⟨rfl, rfl⟩
  · exact (ps _).map fun _ _ e => e
  · exact (ps _).map fun _ _ e => e

end Sylvanite.Pw.Raid.Argon
