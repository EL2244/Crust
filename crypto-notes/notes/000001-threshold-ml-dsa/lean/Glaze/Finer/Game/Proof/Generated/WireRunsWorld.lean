import Glaze.Finer.Game.Proof.Generated.RunsSteps
import Glaze.Finer.Game.Statement.WiredRuns
-- A copy of `Glaze.Game.Proof.Generated.WireRunsWorld` for cells of 11 bits and more signers.
/-! # Honest key generation on signatures and a KEM: the hosts, and one step of all parties -/
noncomputable section
namespace Glaze.Game.Generated.WireRuns
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical Runs
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal

section Tools
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} {L : PMF γ} {n : ℕ}
/-- A loop whose steps each lie beside one draw from `L`. -/
theorem via_each {f : Fin n → Prog Q R β} (I : σ → Prop) (Pre : Fin n → σ → Prop) (P : Fin n → γ → β → σ → Prop)
    (step : ∀ k s, I s → Pre k s → Via h (f k) s L fun a b t => I t ∧ P k a b t ∧ ∀ j ≠ k, (Pre j s → Pre j t) ∧ ∀ a c, P j a c s → P j a c t)
    (hs : I s) (pre : ∀ k, Pre k s) : Via h (each n f) s (each n fun _ => L) fun a v t => I t ∧ ∀ k, P k (a k) (v k) t := by
  induction n generalizing I s with
  | zero => exact fun φ g e => (mean_pure ..).trans_le ((e _ (_, s) ⟨hs, fun k => k.elim0⟩).trans_eq (mean_pure ..).symm)
  | succ n ih =>
    intro φ g e
    rw [each_succ, each_succ, mean_lawWith_seq, mean_bind']
    refine step 0 s hs (pre 0) _ _ fun a r ⟨i, p, keep⟩ => ?_
    rw [mean_lawWith_seq, mean_bind']
    simp only [mean_lawWith_pure, mean_pure']
    exact ih (fun t => I t ∧ P 0 a r.1 t) (fun k => Pre k.succ) (fun k => P k.succ) (fun k s i p => (step k.succ s i.1 p).mono fun _ _ _ c =>
      ⟨⟨c.1, (c.2.2 0 (Fin.succ_ne_zero k).symm).2 _ _ i.2⟩, c.2.1, fun j ne => c.2.2 _ fun c => ne (Fin.succ_injective _ c)⟩) ⟨i, p⟩
      (fun k => (keep _ (Fin.succ_ne_zero k)).1 (pre _)) _ _ fun b y c => e _ (_, _) ⟨c.1.1, fun k => Fin.cases c.1.2 c.2 k⟩
theorem lawWith_closed (p : Prog Empty Nil α) : lawWith h (closed p) s = (Env.closed.law p).map (·, s) := by
  rw [Env.closed, Env.law_fixed]
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l k ih =>
    show l.bind (fun b => lawWith h (closed (k b)) s) = (l.bind fun b => fixed _ (k b)).map _
    rw [PMF.map_bind]; exact congrArg _ (funext ih)
  | ask x k ih => exact x.elim
theorem sat_closed {p : Prog Empty Nil α} {P} (a : ∀ x ∈ (Env.closed.law p).support, P x s) : Sat h (closed p) s P := fun r hr => by
  rw [lawWith_closed, PMF.mem_support_map_iff] at hr
  obtain ⟨x, m, rfl⟩ := hr
  exact a x m
theorem via_closed (p : Prog Empty Nil α) (g : (x : Q) → Prog Q' R' (R x)) : (closed p : Prog Q R α).via g = closed p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact x.elim
end Tools
variable {Γ : Setting} {π : Suite Γ.ρ} {test : Pair → Prop} {α γ : Type} {L : PMF γ}

abbrev Whole (Γ : Setting) := Tab (Hashes₆ Γ)
/-- The part of the table for the oracles of key generation. -/
def five (T : Whole Γ) : Table Γ := fun z => T (.inl (.inr z))
theorem five_keeps {T T' : Whole Γ} (k : Runs.Keeps T T') : Runs.Keeps (five T) (five T') := fun z => k (.inl (.inr z))
abbrev Secret (π : Suite Γ.ρ) := π.sig.SK × π.kem.DK
abbrev Listed (π : Suite Γ.ρ) := Party Γ.ρ → π.sig.PK × π.kem.EK
/-- The register and the oracles. -/
abbrev Desk (π : Suite Γ.ρ) := Register π × Whole Γ
def reach (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) : (x : Hash₆ Γ ⊕ Ask₆ π) → Register π →
    Prog (Hash₆ Γ) (Hashes₆ Γ) (Two (Hashes₆ Γ) Ask₆.Ans x × Register π)
  | .inl x, z => (·, z) <$> call x
  | .inr x, z => register bad (some i) x z
def route (i : Party Γ.ρ) (k : Secret π) : (y : (Hash₆ Γ ⊕ Ask₆ π) ⊕ Crypt π) →
    Prog (Hash₆ Γ ⊕ Ask₆ π) (Two (Hashes₆ Γ) Ask₆.Ans) (Two (Two (Hashes₆ Γ) Ask₆.Ans) Crypt.Ans y)
  | .inl (.inl z) => onOracles (call z) | .inl (.inr y) => call (R := Two (Hashes₆ Γ) Ask₆.Ans) (.inr y) | .inr y => onOracles (byKeys i k y)
/-- How the calls in the code of party `i` with the secret keys `k` are answered. -/
def code (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (k : Secret π) (y : (Hash₆ Γ ⊕ Ask₆ π) ⊕ Crypt π) (w : Desk π) :
    PMF (Two (Two (Hashes₆ Γ) Ask₆.Ans) Crypt.Ans y × Desk π) := lawWith (Common.under (ro laws₆) (reach bad i)) (route i k y) w
variable {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {k : Secret π} {w w' w'' : Desk π}
theorem sat_code {y P} (a : Sat (Common.under (ro laws₆) (reach bad i)) (route i k y) w P) : Sat (code bad i k) (call y) w P := sat_call.2 a
theorem sat_hash {z P} (a : ∀ r ∈ (ro laws₆ z w.2).support, P r.1 (w.1, r.2)) : Sat (code bad i k) (ora₆ z) w P :=
  sat_code (sat_under.2 (sat_map.2 (sat_call.2 a)))
theorem sat_ask₆ {x : Ask₆ π} {P} (a : Sat (ro laws₆) (register bad (some i) x w.1) w.2 fun r t => P r.1 (r.2, t)) :
    Sat (code bad i k) (ask₆ x) w P := sat_code (sat_under.2 a)
theorem sat_signs {m P} (a : ∀ s ∈ (Env.closed.law (π.sig.sign k.1 m)).support, P s w) : Sat (code bad i k) (crypt (.sign m)) w P :=
  sat_code (by rw [route, byKeys, onOracles, via_closed]; exact sat_closed a)
theorem sat_encaps {n l ek P} (a : ∀ s ∈ (Env.closed.law (π.kem.encaps ek)).support, P s w) : Sat (code bad i k) (crypt (.encaps n l ek)) w P :=
  sat_code (by rw [route, byKeys, onOracles, via_closed]; exact sat_closed a)
theorem gives_verify {l vk m s} : Gives (code bad i k) (crypt (.verify l vk m s)) w (π.checks vk m s) := sat_code (sat_pure.2 ⟨rfl, rfl⟩)
theorem gives_decaps {c} : Gives (code bad i k) (crypt (.decaps c)) w (π.opens k.2 c) := sat_code (sat_pure.2 ⟨rfl, rfl⟩)

/-- What the steps before the last delivery keep. -/
structure Adds (n : ℕ → Prop) (w w' : Desk π) : Prop where
  table : Runs.Keeps w.2 w'.2
  keys : w'.1.keys = w.1.keys
  live : w'.1.live = w.1.live
  fresh : ¬ (n 3 ∨ n 6) → Fresh (five w.2) → Fresh (five w'.2)
variable {n : ℕ → Prop}
theorem Adds.refl (w : Desk π) : Adds n w w := ⟨fun _ _ => id, rfl, rfl, fun _ => id⟩
theorem Adds.trans (a : Adds n w w') (b : Adds n w' w'') : Adds n w w'' :=
  ⟨fun z v e => b.table z v (a.table z v e), b.keys.trans a.keys, b.live.trans a.live, fun c e => b.fresh c (a.fresh c e)⟩
theorem adds_hash {z : Hash₆ Γ} (ok : ∀ y, z = .inl (.inr y) → Salted y → n 3 ∨ n 6) :
    Sat (code bad i k) (ora₆ z) w fun v w' => Adds n w w' ∧ w'.2 z = some v := sat_hash fun _ hr =>
  ⟨⟨(ro_keeps hr).1, rfl, rfl, fun c f y d => ((ro_keeps hr).2.2 _ fun e => c (ok y e.symm d)).trans (f y d)⟩, (ro_keeps hr).2.1⟩
theorem adds_six {z : Ora₆ Γ.ρ} : Sat (code bad i k) (ora₆ (.inr z)) w fun v w' => Adds n w w' ∧ w'.2 (.inr z) = some v :=
  adds_hash fun _ e => by cases e
theorem sat_describe : Sat (code bad i k) (ask₆ .describe) w fun v w' => v = w.1.keys ∧ Adds n w w' :=
  sat_ask₆ (sat_pure.2 ⟨rfl, fun _ _ => id, rfl, rfl, fun _ => id⟩)

/-! ## The calls of the inner code -/
/-- A party with its keys, the listed keys, and the messages and signatures that it got. -/
structure Seat (π : Suite Γ.ρ) where
  (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (k : Secret π) (keys : Listed π) (es : Entries Γ.ρ) (sigs : Party Γ.ρ → Option π.sig.Sig)
abbrev Near (π : Suite Γ.ρ) := Wire π × Desk π
def low (c : Seat π) : (y : (Below Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ) → Near π → PMF (Two (Hashes₅ Γ) Ask₅.Ans y × Near π) :=
  Common.under (code c.bad c.i c.k) (answering c.i c.keys c.es c.sigs)
/-- The key of the pair `i`, `l`. -/
def keyOf (i : Party Γ.ρ) (v : Entries Γ.ρ) (l : Party Γ.ρ) (w : Wire π) : Code₆ π B32 :=
  if i < l then ora₆ (.inr (.link v i l (w.sent l) (w.got l))) else ora₆ (.inr (.link v l i (w.got l) (w.sent l)))
theorem adds_key {v l} {x : Wire π} : Sat (code bad i k) (keyOf i v l x) w fun _ w' => Adds n w w' := by
  unfold keyOf; split <;> exact (adds_six).mono fun _ _ c => c.1
/-- What each call of the inner code keeps. -/
structure Stays (n : ℕ → Prop) (u u' : Near π) : Prop extends Adds n u.2 u'.2 where
  sent : u'.1.sent = u.1.sent
  got : u'.1.got = u.1.got
variable {c : Seat π} {u : Near π}
theorem stays_call (x) (ok : Fine n x) : Sat (low c) (call x) u fun _ u' => Stays n u u' := by
  refine sat_under.2 ?_
  rcases x with z | x
  · exact sat_map.2 ((adds_hash fun y e => by cases e; exact ok).mono fun _ _ a => ⟨a.1, rfl, rfl⟩)
  cases x with
  | sign x => exact sat_map.2 (sat_signs fun _ _ => ⟨.refl _, rfl, rfl⟩)
  | check l x =>
    refine sat_map.2 ?_
    cases c.sigs l
    exacts [sat_pure.2 ⟨.refl _, rfl, rfl⟩, gives_verify.sat ⟨.refl _, rfl, rfl⟩]
  | send v U l s =>
    change Sat _ (ite _ _ _) _ _
    split
    · exact sat_pure.2 ⟨.refl _, rfl, rfl⟩
    · exact adds_key.bind fun _ _ a => (adds_six).bind fun _ _ b => sat_pure.2 ⟨a.trans b.1, rfl, rfl⟩
  | read v U =>
    change Sat _ (Option.elim _ _ _) _ _
    cases anyOf (Deals · U)
    · exact sat_pure.2 ⟨.refl _, rfl, rfl⟩
    change Sat _ (ite _ _ _) _ _
    split
    · exact sat_pure.2 ⟨.refl _, rfl, rfl⟩
    · exact adds_key.bind fun _ _ a => (adds_six).bind fun _ _ b => sat_pure.2 ⟨a.trans b.1, rfl, rfl⟩
  | mask v l => exact adds_key.bind fun _ _ a => sat_map.2 ((adds_six).mono fun _ _ b => ⟨a.trans b.1, rfl, rfl⟩)
  | coins x y =>
    refine sat_map.2 (sat_ask₆ ?_)
    simp only [register]
    split <;> exact sat_map.2 (sat_sample fun _ => ⟨⟨fun _ _ => id, rfl, rfl, fun _ => id⟩, rfl, rfl⟩)
theorem sat_stays {p : Calls₅ Γ α} (hp : Only (Fine n) p) : Sat (low c) p u fun _ u' => Stays n u u' :=
  sat_only (fun u => ⟨.refl u.2, rfl, rfl⟩) (fun _ _ _ a b => ⟨a.toAdds.trans b.toAdds, b.sent.trans a.sent, b.got.trans a.got⟩)
    (fun x _ ok => sat_call.1 (stays_call x ok)) hp
theorem only_fine (p : Calls₅ Γ α) : Only (Fine fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by rcases x with (x | x) | (⟨x | x⟩ | _) <;> simp [Fine], ih⟩

/-! ## The game -/
abbrev Outer (π : Suite Γ.ρ) (test : Pair → Prop) := Config (scheme₆ π test) × Whole Γ
/-- How the moves of a network are answered. -/
def net (M : Model (scheme₆ π test)) : (x : Move (scheme₆ π test)) → Outer π test → PMF (x.Reply × Outer π test) :=
  Common.under (ro laws₆) M.answer
abbrev Outer.desk (z : Outer π test) : Desk π := (z.1.shared, z.2)
variable {M : Model (scheme₆ π test)} {z : Outer π test}
/-- The model lets party `i` take the input `x` in the run 0. -/
def Lets (M : Model (scheme₆ π test)) (x : Command (types₅ Γ) ⊕ In₆ π) (i : Party Γ.ρ) (w : Log (scheme₆ π test)) : Prop :=
  M.allows w i 0 x ∧ (x.isLeft → ∀ t, ¬ w.Started i 0 t)
theorem via_step {x P} (c : ¬ z.1.log.Corrupt i) (l : Lets M x i z.1.log)
    (a : Via (code z.1.log.Corrupt i (z.1.state i).1) (wired test i 0 x (z.1.state i).2) z.desk L P) :
    Via (net M) (call (.step i 0 x)) z L fun b o y => ∃ a, o = some a.1 ∧ y.1.log = z.1.log.add (.step i 0 x a.1.1 a.1.2) ∧
      (∀ j, y.1.state j = update z.1.state i ((z.1.state i).1, a.2) j) ∧ P b a y.desk := fun φ g h => by
  have e : (scheme₆ π test).link z.1.log.Corrupt i = reach z.1.log.Corrupt i := by
    funext x _; cases x <;> rfl
  have e' (s : (scheme₆ π test).State) : (scheme₆ π test).step i 0 x () s = (fun r => (r.1, s.1, r.2)) <$> (wired test i 0 x s.2).via (route i s.1) :=
    congrArg (fun f => (fun r => (r.1, s.1, r.2)) <$> (wired test i 0 x s.2).via f) (funext fun y => by rcases y with (y | y) | y <;> rfl)
  rw [lawWith_call, net, Common.under, mean_map, Model.answer, if_pos ⟨c, l⟩, mean_lawWith_sample_seq, mean_pure', mean_lawWith_seq,
    mean_lawWith_serve, e, e', mean_lawWith_map, lawWith_via]
  exact a _ g fun b r p => (mean_pure ..).trans_le (h b _ ⟨r.1, rfl, rfl, fun j => by simp [update_apply], p⟩)
/-- **One step of all parties.** The step of `i` draws from `L` and gives `P i`, and all steps keep to `G`. -/
theorem round_via {x} (G : Desk π → Desk π → Prop) (rf : ∀ w, G w w) (tr : ∀ a b c, G a b → G b c → G a c)
    (P : Party Γ.ρ → γ → Said₅ Γ × Option π.sig.Sig → Inner₆ π test → Desk π → Prop) (calm : ∀ i, ¬ z.1.log.Corrupt i)
    (lets : ∀ i, Lets M x i z.1.log) (still : ∀ i j w o n, j ≠ i → Lets M x i w → Lets M x i (w.add (.step j 0 x o n)))
    (keep : ∀ i a y s w w', G w w' → P i a y s w → P i a y s w')
    (step : ∀ i bad w, ¬ bad i → G z.desk w →
      Via (code bad i (z.1.state i).1) (wired test i 0 x (z.1.state i).2) w L fun a r w' => G w w' ∧ P i a r.1.1 r.2 w') :
    Via (net M) (everyone₆ x) z (each Γ.ρ.N fun _ => L) fun a r y => ((∀ i, ¬ y.1.log.Corrupt i) ∧ G z.desk y.desk ∧
      ∀ i, (y.1.state i).1 = (z.1.state i).1) ∧ ∀ i, P i (a i) (r i) (y.1.state i).2 y.desk := by
  refine via_each (fun y : Outer π test => (∀ i, ¬ y.1.log.Corrupt i) ∧ G z.desk y.desk ∧ ∀ i, (y.1.state i).1 = (z.1.state i).1)
    (fun j y => Lets M x j y.1.log ∧ y.1.state j = z.1.state j) (fun i a o y => P i a o (y.1.state i).2 y.desk)
    (fun i y ⟨c, g, k⟩ ⟨l, e⟩ => via_fmap ((via_step (c i) l (e ▸ step i _ _ (c i) g)).mono ?_)) ⟨calm, rf _, fun _ => rfl⟩ fun i => ⟨lets i, rfl⟩
  rintro a _ y' ⟨r, rfl, log, st, g', p⟩
  refine ⟨⟨fun j => ?_, tr _ _ _ g g', fun j => ?_⟩, by simpa [st] using p, fun j ne => ⟨fun q => ⟨log ▸ still j i _ _ _ ne.symm q.1, ?_⟩, fun a o q => ?_⟩⟩
  · simpa [log, Log.Corrupt, Log.add] using c j
  · by_cases e : j = i
    · subst e; simp [st, k]
    · simp [st, k, e]
  · simp [st, ne, q.2]
  · simpa [st, ne] using keep j a o _ _ _ g' q
theorem round {x} (G : Desk π → Desk π → Prop) (rf : ∀ w, G w w) (tr : ∀ a b c, G a b → G b c → G a c)
    (P : Party Γ.ρ → Said₅ Γ × Option π.sig.Sig → Inner₆ π test → Desk π → Prop) (calm : ∀ i, ¬ z.1.log.Corrupt i)
    (lets : ∀ i, Lets M x i z.1.log) (still : ∀ i j w o n, j ≠ i → Lets M x i w → Lets M x i (w.add (.step j 0 x o n)))
    (keep : ∀ i y s w w', G w w' → P i y s w → P i y s w')
    (step : ∀ i bad w, ¬ bad i → G z.desk w →
      Sat (code bad i (z.1.state i).1) (wired test i 0 x (z.1.state i).2) w fun r w' => G w w' ∧ P i r.1.1 r.2 w') :
    Sat (net M) (everyone₆ x) z fun r y => ((∀ i, ¬ y.1.log.Corrupt i) ∧ G z.desk y.desk ∧
      ∀ i, (y.1.state i).1 = (z.1.state i).1) ∧ ∀ i, P i (r i) (y.1.state i).2 y.desk :=
  (round_via (L := .pure ()) G rf tr (fun i _ => P i) calm lets still (fun i _ => keep i) fun i bad w c g => (step i bad w c g).via).sat.mono
    fun _ _ ⟨_, h⟩ => h

end Glaze.Game.Generated.WireRuns
