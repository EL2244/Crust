import Ml87.Glaze.Game.Proof.Generated.RunsTools
-- A copy of `Glaze.Game.Proof.Generated.RunsWorld` at the constants of ML-DSA-87.
/-! # Honest key generation: the resources, and one step of all parties -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {test : ℕ → Pair → Prop} {binds : Prop} {u α : Type}

abbrev Below (Γ : Setting) := Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ
abbrev Table (Γ : Setting) := Tab (Ora₅.Ans (ρ := Γ.ρ))
/-- The resources and the oracles. -/
abbrev Around (Γ : Setting) (u : Type) := Board Γ × u × Table Γ
/-- How the calls of party `i` are answered. -/
def lo (H : (x : Below Γ) → u → PMF (Hashes₃ Γ x × u)) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) :
    (x : (Below Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ) → Around Γ u → PMF (Two (Hashes₅ Γ) Ask₅.Ans x × Around Γ u) :=
  Common.under (base Ora₅.law H) ((scheme₅ Γ (fun _ _ => True)).link bad i)
variable {H : (x : Below Γ) → u → PMF (Hashes₃ Γ x × u)} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {w : Around Γ u}

theorem sat_ora {z : Ora₅ Γ.ρ} {P} (a : ∀ r ∈ (ro Ora₅.law z w.2.2).support, P r.1 (w.1, w.2.1, r.2)) : Sat (lo H bad i) (ora₅ z) w P :=
  sat_under.2 (sat_map.2 (sat_under.2 (sat_map.2 (sat_call.2 a))))
theorem gives_ora {z : Ora₅ Γ.ρ} {v} (e : w.2.2 z = some v) : Gives (lo H bad i) (ora₅ z) w v := sat_ora fun r hr => by
  rw [ro_some _ e, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, rfl⟩
theorem sat_ask {x : Ask₅ Γ} {P} (a : Sat (base Ora₅.law H) (board bad (some i) x w.1) w.2 fun r t => P r.1 (r.2, t)) :
    Sat (lo H bad i) (ask₅ x) w P := sat_under.2 a
theorem sat_sign {x P} (a : P () ({ w.1 with signed := update w.1.signed i (insert x (w.1.signed i)) }, w.2)) :
    Sat (lo H bad i) (ask₅ (.sign x)) w P := sat_ask (sat_pure.2 a)
theorem gives_check {l x} : Gives (lo H bad i) (ask₅ (.check l x)) w (x ∈ w.1.signed l) := sat_ask (sat_pure.2 ⟨rfl, rfl⟩)
theorem gives_read {v U} : Gives (lo H bad i) (ask₅ (.read v U)) w (w.1.mail (v, U, i)) := sat_ask (sat_pure.2 ⟨rfl, rfl⟩)
theorem sat_send {v U l s P} (d : Deals i U) (a : P () ({ w.1 with mail := update w.1.mail (v, U, l) (some s) }, w.2)) :
    Sat (lo H bad i) (ask₅ (.send v U l s)) w P := sat_ask (sat_pure.2 (by rwa [if_pos ⟨i, rfl, d⟩]))
theorem sat_mask {v l P} (a : ∀ m t, t (v, min i l, max i l) = some m → (∀ p y, w.1.masks p = some y → t p = some y) →
    P m ({ w.1 with masks := t }, w.2)) : Sat (lo H bad i) (ask₅ (.mask v l)) w P := by
  refine sat_ask (sat_map.2 ?_)
  unfold cell
  rcases e : w.1.masks (v, min i l, max i l) with _ | m
  · refine sat_map.2 (sat_sample fun m => a m _ (by simp) fun p y c => ?_)
    have n : p ≠ (v, min i l, max i l) := fun n => by simp [n, e] at c
    simpa [n] using c
  · exact sat_pure.2 (a m _ e fun _ _ => id)

/-- The points that are read once the coins are open. -/
def Salted : Ora₅ Γ.ρ → Prop | .salt .. | .matrix _ | .pairKey .. | .piece .. | .noise .. => True | _ => False
def Fresh (T : Table Γ) : Prop := ∀ z, Salted z → T z = none
/-- The calls of three kinds need the step that makes them: seeds, draws and certificates. -/
def Fine (k : ℕ → Prop) : (Below Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ → Prop
  | .inl (.inr z) => Salted z → k 3 ∨ k 6 | .inr (.send ..) => k 0 | .inr (.sign (.inr _)) => k 6 | _ => True
/-- What each call keeps. -/
structure Ext (w w' : Around Γ u) : Prop where
  table : Keeps w.2.2 w'.2.2
  signed : ∀ l, w.1.signed l ⊆ w'.1.signed l
  masks : ∀ p m, w.1.masks p = some m → w'.1.masks p = some m
structure Grows (k : ℕ → Prop) (w w' : Around Γ u) : Prop extends Ext w w' where
  mail : ¬ k 0 → w'.1.mail = w.1.mail
  fresh : ¬ (k 3 ∨ k 6) → Fresh w.2.2 → Fresh w'.2.2
  unsigned : ¬ k 6 → ∀ l x, .inr x ∈ w'.1.signed l → .inr x ∈ w.1.signed l
structure By (k : ℕ → Prop) (i : Party Γ.ρ) (w w' : Around Γ u) : Prop extends Grows k w w' where
  others : ∀ l ≠ i, w'.1.signed l = w.1.signed l
  dealt : ∀ v U l, ¬ Deals i U → w'.1.mail (v, U, l) = w.1.mail (v, U, l)
variable {k : ℕ → Prop} {w' w'' : Around Γ u}
theorem Ext.refl (w : Around Γ u) : Ext w w := ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id⟩
theorem Ext.trans (a : Ext w w') (b : Ext w' w'') : Ext w w'' :=
  ⟨fun z v e => b.table z v (a.table z v e), fun l => (a.signed l).trans (b.signed l), fun p m e => b.masks p m (a.masks p m e)⟩
theorem Grows.refl (w : Around Γ u) : Grows k w w := ⟨.refl w, fun _ => rfl, fun _ => id, fun _ _ _ => id⟩
theorem Grows.trans (a : Grows k w w') (b : Grows k w' w'') : Grows k w w'' := ⟨a.toExt.trans b.toExt, fun c => (b.mail c).trans (a.mail c),
  fun c e => b.fresh c (a.fresh c e), fun c l x e => a.unsigned c l x (b.unsigned c l x e)⟩
theorem By.refl (w : Around Γ u) : By k i w w := ⟨.refl w, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem by_call (x) (ok : Fine k x) : Sat (lo H bad i) (call x) w fun _ w' => By k i w w' := by
  have same {w' : Around Γ u} (a : w'.1.signed = w.1.signed) (b : w'.1.mail = w.1.mail) (c : ∀ p m, w.1.masks p = some m → w'.1.masks p = some m)
      (d : w'.2.2 = w.2.2) : By k i w w' :=
    ⟨⟨⟨d ▸ fun _ _ => id, fun _ => a ▸ Set.Subset.rfl, c⟩, fun _ => b, fun _ => d ▸ id, fun _ _ _ => a ▸ id⟩, fun _ _ => by rw [a], fun _ _ _ _ => by rw [b]⟩
  rcases x with (x | z) | x
  · exact sat_under.2 (sat_map.2 (sat_under.2 (sat_sample fun _ => same rfl rfl (fun _ _ => id) rfl)))
  · refine sat_ora fun r hr => ⟨⟨⟨(ro_keeps hr).1, fun _ _ => id, fun _ _ => id⟩, fun _ => rfl, fun c f y d => ?_, fun _ _ _ => id⟩,
      fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    exact ((ro_keeps hr).2.2 y fun e => c (ok (e ▸ d))).trans (f y d)
  cases x with
  | sign x =>
    have mem (l y) : y ∈ update w.1.signed i (insert x (w.1.signed i)) l ↔ l = i ∧ y = x ∨ y ∈ w.1.signed l := by
      by_cases e : l = i
      · subst e; simp
      · simp [e]
    refine sat_sign ⟨⟨⟨fun _ _ => id, fun l y e => (mem l y).2 (.inr e), fun _ _ => id⟩, fun _ => rfl, fun _ => id, fun c l y e => ?_⟩,
      fun l e => update_of_ne e .., fun _ _ _ _ => rfl⟩
    exact ((mem l _).1 e).resolve_left fun e => c (by rw [← e.2] at ok; exact ok)
  | check l x => exact gives_check.sat (.refl w)
  | send v U l s =>
    refine sat_ask (sat_pure.2 ?_)
    split
    · next d =>
      obtain ⟨_, ⟨⟩, d⟩ := d
      exact ⟨⟨⟨fun _ _ => id, fun _ _ => id, fun _ _ => id⟩, fun c => (c ok).elim, fun _ => id, fun _ _ _ => id⟩, fun _ _ => rfl,
        fun _ _ _ n => update_of_ne (fun e => n (by cases e; exact d)) ..⟩
    · exact .refl w
  | read v U => exact gives_read.sat (.refl w)
  | mask v l => exact sat_mask fun m t _ c => same rfl rfl c rfl
  | coins x y =>
    refine sat_ask ?_
    simp only [board]; split <;> exact sat_map.2 (sat_sample fun _ => same rfl rfl (fun _ _ => id) rfl)
theorem sat_by {p : Calls₅ Γ α} (hp : Only (Fine k) p) : Sat (lo H bad i) p w fun _ w' => By k i w w' :=
  sat_only By.refl (fun _ _ _ a b => ⟨a.toGrows.trans b.toGrows, fun l e => (b.others l e).trans (a.others l e),
    fun v U l e => (b.dealt v U l e).trans (a.dealt v U l e)⟩) (fun x _ ok => sat_call.1 (by_call x ok)) hp
theorem sat_ext (p : Calls₅ Γ α) : Sat (lo H bad i) p w fun _ w' => Ext w w' :=
  sat_only Ext.refl (fun _ _ _ => Ext.trans) (fun x _ _ r hr => (sat_call.1 (by_call (k := fun _ => True) x
    (by rcases x with (x | x) | (⟨x | x⟩ | _) <;> simp [Fine])) r hr).toExt) (only_all p)

/-! ## The game -/
abbrev Outer (Γ : Setting) (test : ℕ → Pair → Prop) (binds : Prop) (u : Type) := Config (scheme₅ Γ test binds) × u × Table Γ
/-- How the moves of a network are answered. -/
def net (H : (x : Below Γ) → u → PMF (Hashes₃ Γ x × u)) (M : Model (scheme₅ Γ test binds)) :
    (x : Move (scheme₅ Γ test binds)) → Outer Γ test binds u → PMF (x.Reply × Outer Γ test binds u) := Common.under (base Ora₅.law H) M.answer
abbrev Outer.around (z : Outer Γ test binds u) : Around Γ u := (z.1.shared, z.2)
variable {M : Model (scheme₅ Γ test binds)} {z : Outer Γ test binds u}
theorem sat_ideal {x : Ask₅ Γ} {P} (c : z.1.log.Corrupt i) (a : Sat (lo H z.1.log.Corrupt i) (ask₅ x) z.around P) :
    Sat (net H M) (call (.ideal (some i) x)) z fun o y => ∃ a, o = some a ∧ y.1.log = z.1.log ∧ y.1.state = z.1.state ∧ P a y.around := by
  refine sat_under.2 ?_
  rw [Model.answer, if_pos (by simpa using c)]
  exact sat_map.2 ((sat_under.1 a).mono fun r t e => ⟨_, rfl, rfl, rfl, e⟩)
theorem mean_obey (p : Calls₅ Γ α) (c : z.1.log.Corrupt i) (φ) : mean (lawWith (net H M) (Rounds.obey i p) z) φ =
    mean (lawWith (lo H z.1.log.Corrupt i) p z.around) fun r => φ (some r.1, { z.1 with shared := r.2.1 }, r.2.2) := by
  induction p generalizing z with
  | ret a => simp only [Rounds.obey, lawWith, mean_pure, mean_lawWith_pure]
  | draw l k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b c)).trans (mean_bind ..).symm)
  | ask x k ih =>
    rcases x with x | x
    · simp only [Rounds.obey, lawWith, mean_bind, net, lo, Common.under, Model.answer, Scheme.link, mean_map, mean_lawWith_map]
      exact congrArg _ (funext fun r => ih r.1 (z := (z.1, r.2)) c)
    · rw [Rounds.obey]
      simp only [lawWith, mean_bind, net, lo, Common.under, Model.answer, Scheme.link, mean_map]
      rw [if_pos (by simpa using c), mean_lawWith_map]
      exact congrArg _ (funext fun r => ih r.1.1 (z := ({ z.1 with shared := r.1.2 }, r.2)) c)
variable {γ : Type} {L : PMF γ}
theorem via_obey {p : Calls₅ Γ α} {P} (c : z.1.log.Corrupt i) (a : Via (lo H z.1.log.Corrupt i) p z.around L P) :
    Via (net H M) (Rounds.obey i p) z L fun b o y => ∃ a, o = some a ∧ y.1.log = z.1.log ∧ y.1.state = z.1.state ∧ P b a y.around :=
  fun φ g e => (mean_obey p c φ).trans_le (a _ g fun b r h => e b _ ⟨r.1, rfl, rfl, rfl, h⟩)
/-- The model lets party `i` take the input `x` in the run 0. -/
def Lets (M : Model (scheme₅ Γ test binds)) (x : Command (types₅ Γ) ⊕ In₅ Γ) (i : Party Γ.ρ) (w : Log (scheme₅ Γ test binds)) : Prop :=
  M.allows w i 0 x ∧ (x.isLeft → ∀ t, ¬ w.Started i 0 t)
theorem via_step {x P} (c : ¬ z.1.log.Corrupt i) (l : Lets M x i z.1.log)
    (a : Via (lo H z.1.log.Corrupt i) ((scheme₅ Γ test binds).step i 0 x () (z.1.state i)) z.around L P) :
    Via (net H M) (call (.step i 0 x)) z L fun b o y => ∃ a, o = some a.1 ∧ y.1.log = z.1.log.add (.step i 0 x a.1.1 a.1.2) ∧
      (∀ j, y.1.state j = update z.1.state i a.2 j) ∧ P b a y.around := fun φ g h => by
  have e : (scheme₅ Γ test binds).link z.1.log.Corrupt i = (scheme₅ Γ fun _ _ => True).link z.1.log.Corrupt i := by
    funext x _; cases x <;> rfl
  rw [lawWith_call, net, Common.under, mean_map, Model.answer, if_pos ⟨c, l⟩, mean_lawWith_sample_seq, mean_pure', mean_lawWith_seq,
    mean_lawWith_serve, e]
  exact a _ g fun b r p => (mean_pure ..).trans_le (h b _ ⟨r.1, rfl, rfl, fun j => by simp [update_apply], p⟩)
/-- The network holds the states of the corrupt parties. -/
def Tied (st : Held₅ Γ test binds) (g : Config (scheme₅ Γ test binds)) : Prop := ∀ i, st i = none ↔ ¬ g.log.Corrupt i
abbrev full (st : Held₅ Γ test binds) (g : Config (scheme₅ Γ test binds)) (i : Party Γ.ρ) : (scheme₅ Γ test binds).State := (st i).getD (g.state i)
abbrev Turn (Γ : Setting) (test : ℕ → Pair → Prop) (binds : Prop) := (Party Γ.ρ → Said₅ Γ) × Held₅ Γ test binds
/-- The step of party `i` inside `everyone`. -/
def one (x : Command (types₅ Γ) ⊕ In₅ Γ) (a : Turn Γ test binds) (i : Party Γ.ρ) : Net Γ test binds (Turn Γ test binds) := (a.2 i).elim
  ((fun r => (update a.1 i (r.elim .quiet (·.1)), a.2)) <$> call (Q := Move (scheme₅ Γ test binds)) (.step i 0 x)) fun s =>
  (·.elim a fun r => (update a.1 i r.1.1, update a.2 i (some r.2))) <$> Rounds.obey i ((scheme₅ Γ test binds).step i 0 x () s)
/-- What one step of all parties on the input `x` keeps. -/
structure Stepped (k : ℕ → Prop) (x : Command (types₅ Γ) ⊕ In₅ Γ) (z : Outer Γ test binds u) (r : Turn Γ test binds) (y : Outer Γ test binds u) : Prop where
  tied : Tied r.2 y.1
  corrupt : y.1.log.Corrupt = z.1.log.Corrupt
  grows : Grows k z.around y.around
  events : ∀ e ∈ y.1.log.events, e ∈ z.1.log.events ∨ ∃ i n, e = .step i 0 x (r.1 i) n
/-- **One step of all parties.** The step of `i` draws from `L` and gives `P i`, and the steps of the others keep it. -/
theorem round_via {x st} (k : ℕ → Prop) (P : Party Γ.ρ → γ → Said₅ Γ → (scheme₅ Γ test binds).State → Around Γ u → Prop) (tied : Tied st z.1)
    (lets : ∀ i, Lets M x i z.1.log) (still : ∀ i j w o n, j ≠ i → Lets M x i w → Lets M x i (w.add (.step j 0 x o n)))
    (only : ∀ i, Only (Fine k) ((scheme₅ Γ test binds).step i 0 x () (full st z.1 i)))
    (keep : ∀ i j a y s w w', j ≠ i → By k j w w' → P i a y s w → P i a y s w')
    (step : ∀ i bad w, Grows k z.around w → w.1.signed i = z.1.shared.signed i →
      Via (lo H bad i) ((scheme₅ Γ test binds).step i 0 x () (full st z.1 i)) w L fun a r w' => P i a r.1.1 r.2 w') :
    Via (net H M) (everyone x st) z (each Γ.ρ.N fun _ => L) fun a r y => Stepped k x z r y ∧ ∀ i, P i (a i) (r.1 i) (full r.2 y.1 i) y.around := by
  suffices ∀ (l : List (Party Γ.ρ)) (b : Party Γ.ρ → γ) (a : Turn Γ test binds) (y : Outer Γ test binds u), l.Nodup → Tied a.2 y.1 →
      y.1.log.Corrupt = z.1.log.Corrupt → Grows k z.around y.around →
      (∀ e ∈ y.1.log.events, e ∈ z.1.log.events ∨ ∃ i ∉ l, ∃ n, e = .step i 0 x (a.1 i) n) → (∀ i ∉ l, P i (b i) (a.1 i) (full a.2 y.1 i) y.around) →
      (∀ i ∈ l, Lets M x i y.1.log ∧ full a.2 y.1 i = full st z.1 i ∧ y.1.shared.signed i = z.1.shared.signed i) →
      Via (net H M) (l.foldlM (one x) a) y (turns L l b) fun a r y => Stepped k x z r y ∧ ∀ i, P i (a i) (r.1 i) (full r.2 y.1 i) y.around by
    intro φ g e
    obtain ⟨b, -⟩ := L.support_nonempty
    refine (this _ (fun _ => b) _ z (List.nodup_finRange _) tied rfl (.refl _) (fun _ => .inl) (fun i n => (n (List.mem_finRange i)).elim)
      (fun i _ => ⟨lets i, rfl, rfl⟩) φ g e).trans_eq ?_
    simp [mean_turns L (List.nodup_finRange _)]
  intro l
  induction l with
  | nil => exact fun b a y _ t c g v p _ φ f e => (mean_pure ..).trans_le ((e b (a, y)
      ⟨⟨t, c, g, fun e m => (v e m).imp_right fun ⟨i, _, h⟩ => ⟨i, h⟩⟩, fun i => p i List.not_mem_nil⟩).trans_eq (mean_pure ..).symm)
  | cons i l ih =>
    rintro b ⟨o, h⟩ y nd t c g v p q
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨li, fi, si⟩ := q i List.mem_cons_self
    have run := (step i y.1.log.Corrupt y.around g si).and (sat_by (only i))
    rw [← fi] at run
    have next {h' y'} (a : γ) (r : (Said₅ Γ × List (Note (types₅ Γ))) × (scheme₅ Γ test binds).State) (t' : Tied h' y'.1)
        (c' : y'.1.log.Corrupt = y.1.log.Corrupt) (f : ∀ j, full h' y'.1 j = update (full h y.1) i r.2 j)
        (v' : ∀ e ∈ y'.1.log.events, e = .step i 0 x r.1.1 r.1.2 ∨ e ∈ y.1.log.events)
        (lt : ∀ j ≠ i, Lets M x j y.1.log → Lets M x j y'.1.log) (d : P i a r.1.1 r.2 y'.around ∧ By k i y.around y'.around) :=
      ih (update b i a) (update o i r.1.1, h') y' nd t' (c'.trans c) (g.trans d.2.toGrows) (fun e m => by
        rcases v' e m with rfl | m
        · exact .inr ⟨i, ni, r.1.2, by simp⟩
        · refine (v e m).imp_right fun ⟨j, n, s, e⟩ => ⟨j, fun m => n (List.mem_cons_of_mem _ m), s, ?_⟩
          simpa [show j ≠ i from fun e => n (e ▸ List.mem_cons_self)] using e) (fun j n => by
        by_cases e : j = i
        · subst e; simpa [f] using d.1
        · simpa [f, e] using keep j i _ _ _ _ _ (Ne.symm e) d.2 (p j (by simp [e, n]))) fun j m => by
        have e : j ≠ i := fun e => ni (e ▸ m)
        obtain ⟨lj, fj, sj⟩ := q j (List.mem_cons_of_mem _ m)
        exact ⟨lt j e lj, by simpa [f, e] using fj, (d.2.others j e).trans sj⟩
    intro φ f hf
    rw [List.foldlM_cons, mean_lawWith_seq, turns, mean_bind, one]
    rcases e : h i with _ | s
    · simp only [e, Option.elim_none, full, Option.getD_none] at run ⊢
      rw [mean_lawWith_map]
      refine via_step ((t i).1 e) li run _ _ ?_
      rintro a ⟨_, y'⟩ ⟨r, rfl, a', b', d⟩
      dsimp only at a' b' d
      have c' : y'.1.log.Corrupt = y.1.log.Corrupt := by rw [a']; funext j; simp [Log.Corrupt, Log.add]
      refine next a r (fun j => c' ▸ t j) c' (fun j => ?_) (fun e m => List.mem_cons.1 (by rwa [a'] at m))
        (fun j n => a' ▸ still j i _ _ _ n.symm) d φ f hf
      by_cases n : j = i
      · subst n; simp [full, b', e]
      · simp [full, b', n]
    · have cor : y.1.log.Corrupt i := not_not.1 fun n => by simpa [e] using (t i).2 n
      simp only [e, Option.elim_some, full, Option.getD_some] at run ⊢
      rw [mean_lawWith_map]
      refine via_obey cor run _ _ ?_
      rintro a ⟨_, y'⟩ ⟨r, rfl, a', b', d⟩
      dsimp only at a' b' d
      refine next a r (fun j => ?_) (by rw [a']) (fun j => ?_) (fun e m => .inr (a' ▸ m)) (fun j _ => a' ▸ id) d φ f hf
      · by_cases n : j = i
        · subst n; simpa [a'] using cor
        · simpa [a', n] using t j
      · by_cases n : j = i
        · subst n; simp [full]
        · simp [full, b', n]
theorem round {x st} (k : ℕ → Prop) (P : Party Γ.ρ → Said₅ Γ → (scheme₅ Γ test binds).State → Around Γ u → Prop) (tied : Tied st z.1)
    (lets : ∀ i, Lets M x i z.1.log) (still : ∀ i j w o n, j ≠ i → Lets M x i w → Lets M x i (w.add (.step j 0 x o n)))
    (only : ∀ i, Only (Fine k) ((scheme₅ Γ test binds).step i 0 x () (full st z.1 i)))
    (keep : ∀ i j y s w w', j ≠ i → By k j w w' → P i y s w → P i y s w')
    (step : ∀ i bad w, Grows k z.around w → w.1.signed i = z.1.shared.signed i →
      Sat (lo H bad i) ((scheme₅ Γ test binds).step i 0 x () (full st z.1 i)) w fun r w' => P i r.1.1 r.2 w') :
    Sat (net H M) (everyone x st) z fun r y => Stepped k x z r y ∧ ∀ i, P i (r.1 i) (full r.2 y.1 i) y.around :=
  (round_via (L := .pure ()) k (fun i _ => P i) tied lets still only (fun i j _ => keep i j) fun i bad w g e => (step i bad w g e).via).sat.mono
    fun _ _ ⟨_, h⟩ => h

end Glaze.Game.Generated.Runs
