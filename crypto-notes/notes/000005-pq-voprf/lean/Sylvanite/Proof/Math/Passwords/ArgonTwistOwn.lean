import Sylvanite.Proof.Math.Passwords.ArgonTwistInv
import Sylvanite.Proof.Math.Passwords.ArgonBase
/-! What the changed simulator adds to Argon2id. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
namespace Comp
variable {Q : Type} {R : Q → Type} {α σ τ κ : Type} {h : ∀ q, σ → PMF (R q × σ)} {h' : ∀ q, τ → PMF (R q × τ)}

/-- Equal until both sides are bad for the same reason. -/
theorem run_until_same (Φ : σ → τ → Prop) (bad : κ → σ → Prop) (bad' : κ → τ → Prop)
    (hb : ∀ k q s, bad k s → ∀ o ∈ (h q s).support, bad k o.2)
    (hb' : ∀ k q t, bad' k t → ∀ o ∈ (h' q t).support, bad' k o.2)
    (step : ∀ q s t, Φ s t →
      Lift (fun o o' => (∃ k, bad k o.2 ∧ bad' k o'.2) ∨ (o.1 = o'.1 ∧ Φ o.2 o'.2)) 0 (h q s) (h' q t))
    (c : Comp Q R α) {s t} (e : Φ s t) :
    Lift (fun o o' => (∃ k, bad k o.2 ∧ bad' k o'.2) ∨ (o.1 = o'.1 ∧ Φ o.2 o'.2)) 0 (c.run h s) (c.run h' t) := by
  induction c generalizing s t with
  | pure a => exact .pure (.inr ⟨rfl, e⟩)
  | sample p k ih => exact .bind_same p fun b _ => ih b e
  | query q k ih =>
    refine zero_add (0 : ℝ≥0∞) ▸ (step q s t e).bind ?_
    rintro ⟨a, s⟩ - ⟨b, t⟩ - (⟨j, x, y⟩ | ⟨rfl, x⟩)
    · exact .of_forall fun o ho o' ho' =>
        .inl ⟨j, run_inv _ (bad j) (hb j) _ _ x o ho, run_inv _ (bad' j) (hb' j) _ _ y o' ho'⟩
    · exact ih _ x
end Comp

namespace Pw.Raid.Argon
open Harden Final Final.Uc Final.Model Sylvanite.Comp Raid.Sync
open Harden.Sync (settle_fn grant_fn spend_fn)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] [AddCommGroup O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α β : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par}

/-! ### Unless the budget is spent, a tied call adds the value of its point -/

def Entry.mask (G : Triple → O) : Entry O → O := Sum.elim (·.2.2) fun u => G u.1
def Proper (G : Triple → O) (l : List (Entry O)) : Prop := ∀ e ∈ l, e.mask G = e.tie.elim 0 G

variable (ef blank) in
def Own (G : Triple → O) (q : MQ ef blank) (l : List (Entry O)) (r : MR ef blank q) (l' : List (Entry O)) : Prop :=
  l' = noteC ef blank q l ∧ match q, r with
    | .inl (.inr (.inr (.own i, t))), r => r = G (i, t)
    | _, _ => True

def Bought (G : Triple → O) (c : List ℕ) (s : Seen O) : Prop := ∀ e ∈ s, e.1.1 ∈ c ∨ e.2.2 = G e.1

variable {G : Triple → O}

theorem readOwn_own (t f a l) : Along (Own ef blank G) (fun o l' => l' = l ∧ o.2.1 = f ∧ (a.spent → o.2.2.spent) ∧
    (o.2.2.spent ∨ o.1 = G t)) (readOwn ef blank π true t f a) l := by
  unfold readOwn; dsimp only; split_ifs
  · exact ⟨rfl, rfl, fun _ => rfl, .inl rfl⟩
  · exact fun r l' e => ⟨by simpa [noteC, dec_own] using e.1, rfl,
      fun k => by simp [Aux.recount, Aux.test, show a.spent = true from k], .inr e.2⟩

theorem rd_enc (r : Res O) (s : Uc.Fn × Aux) : (rd ef ob blank (enc r)).sim (acc ef ob blank π true) s =
    (·, s) <$> rdP ef blank (enc r) := by
  simp [rd, alone, Uc.read, hon, acc, enc, Fn.locked]

theorem enc_own (r : Res O) (l) : Along (Own ef blank G) (fun _ l' => l' = noteC ef blank (.inl (.inr (.inr (enc r)))) l)
    (rdP ef blank (enc r)) l := fun _ _ e => e.1

/-- The invariant inside one step of the simulator. -/
def In (G : Triple → O) (c : List ℕ) (s : Seen O × Uc.Fn × Aux) (l : List (Entry O)) : Prop :=
  s.2.1.corrupt = c ∧ (s.2.2.spent ∨ (Proper G l ∧ Bought G c s.1))

theorem Bought.add {c s} (h : Bought G c s) {e} (k : e.1.1 ∈ c ∨ e.2.2 = G e.1) : Bought G c (s ++ [e]) :=
  fun x m => (List.mem_append.1 m).elim (h x) fun m => by cases List.mem_singleton.1 m; exact k

theorem inner_own (he : IsEmpty ef.E) (c q) (s : Seen O × Uc.Fn × Aux) (l) (h : In G c s l) :
    Along (Own ef blank G) (fun o l => In G c (o.1.2, o.2) l)
      ((inner ef ob blank (fun t => rd ef ob blank (enc (O := O) (.inl t)))
        (fun p => rd ef ob blank (enc (O := O) (.inr (.inr p)))) c q s.1).sim (acc ef ob blank π true) s.2) l := by
  obtain ⟨sn, f, a⟩ := s
  have hF : ∀ {γ} (g : O → γ × Seen O) t (s : Uc.Fn × Aux) l, (∀ y, In G c ((g y).2, s) l) →
      Along (Own ef blank G) (fun o l => In G c (o.1.2, o.2) l)
        ((g <$> rd ef ob blank (enc (O := O) (.inl t))).sim (acc ef ob blank π true) s) l := fun g t s l k => by
    rw [sim_map, rd_enc]
    exact ((enc_own _ l).map (Ψ := fun o l' => o.2 = s ∧ l' = l) fun _ _ e => ⟨rfl, by simpa only [noteC, dec_enc] using e⟩).map
      (by rintro ⟨y, _⟩ _ ⟨rfl, rfl⟩; exact k y)
  rcases q with (e | b | ⟨_ | _, t⟩) | t
  · exact he.elim e.1
  · exact fun _ _ e => e.1 ▸ h
  · simp only [inner]; split_ifs with k
    · exact hF _ _ _ _ fun y => ⟨h.1, h.2.imp_right fun e => ⟨e.1, e.2.add (.inl k)⟩⟩
    · exact h
  · simp only [inner, sim_map, rd_enc]
    exact ((enc_own _ l).map (Ψ := fun o l' => o.2 = (f, a) ∧ l' = l) fun _ _ e => ⟨rfl, by simpa only [noteC, dec_enc] using e⟩).map
      (by rintro ⟨y, _⟩ _ ⟨rfl, rfl⟩; exact h)
  · simp only [inner]; split_ifs with k
    · exact hF _ _ _ _ fun y => ⟨h.1, h.2.imp_right fun e => ⟨e.1, e.2.add (.inl k)⟩⟩
    · simp only [Model.call, sim_bind, sim_ask, acc]
      split
      · rename_i g e
        refine ((readOwn_own (π := π) t g a l).map (Ψ := fun o l' => ∃ y, o.1 = some y ∧ l' = l ∧ o.2.1 = g ∧
          (a.spent → o.2.2.spent) ∧ (o.2.2.spent ∨ y = G t)) fun o _ e => ⟨o.1, rfl, e⟩).bind ?_
        rintro ⟨_, _, a'⟩ _ ⟨y, rfl, rfl, rfl, k₁, k₂⟩
        refine hF _ _ _ _ fun _ => ⟨by rw [spend_fn e]; exact h.1, ?_⟩
        exact h.2.elim (fun e => .inl (k₁ e)) fun e => k₂.imp_right fun k => ⟨e.1, e.2.add (.inr k)⟩
      · exact h

def Inv (G : Triple → O) (t : (codedSim ef ob blank X).σ) (c : List ℕ) (p : Bool) (l : List (Entry O)) : Prop :=
  t.2.1 = c ∧ (p ∨ (Proper G l ∧ Bought G c t.2.2))

theorem kept (he : IsEmpty ef.E) : Kept π (Own ef blank G) (Inv (X := X) G) where
  spent _ _ _ h := ⟨h.1, .inl rfl⟩
  blk _ _ _ _ _ _ _ k h := k.1 ▸ h
  env := by
    rintro (q | e) t c p s r _ ⟨rfl, -⟩ h
    exacts [⟨h.1, h.2.imp_right fun e => ⟨List.forall_mem_cons.2 ⟨rfl, e.1⟩, e.2⟩⟩, h]
  sim := by
    rintro q ⟨t, c, sn⟩ _ f a l ⟨rfl, h⟩ k
    dsimp only at h k
    have go : ∀ q', corAfter q' c = f.corrupt → Along (Own ef blank G) (fun o l => Inv (X := X) G o.1.2 f.corrupt o.2.2.spent l)
        ((pass ef ob blank X (fun t => rd ef ob blank (enc (O := O) (.inl t)))
          (fun p => rd ef ob blank (enc (O := O) (.inr (.inr p)))) q' (t, c, sn)).sim (acc ef ob blank π true) (f, a)) l :=
      fun q' k => by
        simp only [pass, sim_map, sim_sim, k, Functor.map_map]
        refine (Along.simI (In G f.corrupt) (fun q s l e => (inner_own he _ q s l e).map fun _ _ e => e) _
          (t := (sn, f, a)) ⟨rfl, h.imp_right fun e => ⟨e.1, fun x m => (e.2 x m).imp_left fun z => ?_⟩⟩).map
          fun _ _ e => ⟨rfl, e.2⟩
        rw [← k]; unfold corAfter; split
        exacts [.tail _ z, z]
    rcases q with ((q | n) | q) | q
    · exact Along.map (go (.inl q) k) fun _ _ e => e
    · have k : c = f.corrupt := k
      subst k
      have fin : ∀ lab m (s : Uc.Fn × Aux), (s.2.spent ∨ (Proper G l ∧ Bought G f.corrupt sn) ∧ m = lab.elim 0 G) →
          Along (Own ef blank G) (fun o l => o.2.2.spent ∨ (Proper G l ∧ Bought G f.corrupt sn))
          ((ob <$> rd ef ob blank (enc (O := O) (.inr (.inl (n, lab, m))))).sim (acc ef ob blank π true) s) l :=
        fun lab m s e => by
          simp only [sim_map, rd_enc, Functor.map_map]
          refine (enc_own _ l).map ?_
          rintro _ _ rfl
          simp only [noteC, dec_enc]
          exact e.imp_right fun e => ⟨List.forall_mem_cons.2 ⟨e.2, e.1.1⟩, e.1.2⟩
      refine Along.map (Φ := fun o l => Inv (X := X) G o.1.2 f.corrupt o.2.2.spent l) ?_ fun _ _ e => e
      simp only [codedSim, mk]
      erw [sim_map]
      refine Along.map (Φ := fun o l => o.2.2.spent ∨ (Proper G l ∧ Bought G f.corrupt sn)) ?_ fun _ _ e => ⟨rfl, e⟩
      unfold argCall; split
      · exact fin _ _ _ (h.imp_right fun e => ⟨e, rfl⟩)
      · rename_i e m
        split_ifs with k
        · have : (rd ef ob blank (.own e.1.1, e.1.2)).sim (acc ef ob blank π true) (f, a) = readOwn ef blank π true e.1 f a := by
            simp [rd, alone, Uc.read, hon, acc, Fn.locked, k]
          dsimp only
          erw [sim_bind, this]
          refine (readOwn_own e.1 f a l).bind ?_
          rintro ⟨y, _, a'⟩ _ ⟨rfl, rfl, k₁, k₂⟩
          exact fin _ _ _ (h.elim (fun e => .inl (k₁ e)) fun e => k₂.imp_right fun k => ⟨e, k⟩)
        · dsimp only
          erw [pure_bind]
          exact fin _ _ _ (h.imp_right fun z => ⟨z, (z.2 e (List.mem_of_find?_eq_some m)).resolve_left k⟩)
    · exact Along.map (go (.inl (.inr q)) k) fun _ _ e => e
    · exact Along.map (go (.inr q) (by cases q <;> exact k)) fun _ _ e => e

theorem top_proper (he : IsEmpty ef.E) (b) (A : Adv (argM M) Leak Op Op.Ans α) :
    Along (Own ef blank G) (fun o l => ¬ o.2.aux.spent → Proper G l)
      (top ef ob blank hard S (codedSim ef ob blank X) ver shape rates π true b A) [] :=
  ((kept he).top ⟨rfl, .inr ⟨fun _ m => absurd m List.not_mem_nil, fun _ m => absurd m List.not_mem_nil⟩⟩ b A).mono fun _ _ e k => (e.2.resolve_left k).1

end Pw.Raid.Argon
end Sylvanite
