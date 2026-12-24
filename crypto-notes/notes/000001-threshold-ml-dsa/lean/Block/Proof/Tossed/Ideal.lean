import Block.Proof.Tossed.Toss
import Block.Proof.Tossed.Plain
import Block.Proof.Tossed.Plan
import MoulinUnaided.Proof.First.Logs
import Common.Tools.Coupled
/-! # From ideal tosses to the trusted coin -/
noncomputable section
namespace Block.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
open MoulinUnaided.EngineWire
set_option linter.unusedSectionVars false
open MoulinUnaided (Agree)

theorem joint {α β γ : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (μ : PMF γ) (f : γ → α) (g : γ → β) (e : p = μ.map f)
    (e' : p' = μ.map g) (h : ∀ x ∈ μ.support, Rel (f x) (g x)) : Coupled Rel 1 0 p p' := fun F F' _ hF => by
  rw [e, e', mean_map, mean_map, one_mul, add_zero]
  exact mean_mono μ fun x hx => hF _ _ (h x hx)
theorem game_eq {τ : Types} {O α β : Type} {R : O → Type} {S : Scheme τ O R} (M : Model S) (C : Finset τ.Id) (win : Goal S α)
    (A : Adversary S α) (d : PMF β) (pub st) (sh : β → S.Shared) (e : S.setup = (fun s => (pub, st, sh s)) <$> sample d)
    (inp : τ.Id → Option S.State) (h : ∀ i, inp i = if i ∈ C then some (st i) else none) : M.game C win A = sample d >>= fun s =>
      (A (pub, inp)).serve M.answer ⟨⟨pub, C.toList.map .corrupt⟩, st, sh s⟩ >>= fun r => win r.1 r.2 := by
  obtain rfl : inp = _ := funext h
  rw [Model.game, Model.play, e]; rfl
variable [kit : Kit]

/-! ## The two states -/
variable {Q : Caps} {C : Finset ℕ}
def conf (w : Log (tossed Q C)) (σ : Sim C) (c : Config (scheme Q)) : Config (tossed Q C) :=
  ⟨w, fun i => (c.state i, σ.stage i), up σ.kept.2 c.shared, σ.kept.1⟩
structure Holds (w : Log (tossed Q C)) (σ : Sim C) (c : Config (scheme Q)) : Prop where
  log : Agree w c.log
  corrupt : c.log.Corrupt = (· ∈ C)
  cap : (attempts fun x => ∃ i n, c.log.Started i n x).encard ≤ Q.attempts
  facts : Facts C σ.stage σ.kept σ.z c.shared.1.1.joined c.shared.1.1.coins
def Rel (a : Config (tossed Q C) × Tab Oracle.Answer × Tosses.State (plan C)) (b : Sim C × Config (scheme Q) × Tab Oracle.Answer) : Prop :=
  ∃ w, a = (conf w b.1 b.2.1, b.2.2, b.1.z) ∧ Holds w b.1 b.2.1
variable (Q C) in
abbrev left := under (both C) (capped (tossed Q C) Q).answer
variable (Q C) in
abbrev right := under (under ro (model Q).answer) (simulate Q C)
variable {w : Log (tossed Q C)} {σ : Sim C} {c : Config (scheme Q)} {T : Tab Oracle.Answer}
variable (w σ c T) in
/-- The move has one answer in the two games, and the link lasts. -/
def Moves (x : Move (tossed Q C)) : Prop :=
  Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (left Q C x (conf w σ c, T, σ.z)) (right Q C x (σ, c, T))
theorem right_call (y : Move (scheme Q)) {x : Move (tossed Q C)} (f : y.Reply → x.Reply × Sim C) (e : simulate Q C x σ = f <$> call y) :
    right Q C x (σ, c, T) = (under ro (model Q).answer y (c, T)).map fun r => ((f r.1).1, (f r.1).2, r.2) := by
  rw [right, under, e, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem moves_pure {x : Move (tossed Q C)} {y : x.Reply} {w' σ' c'} (H : Holds w' σ' c')
    (e : left Q C x (conf w σ c, T, σ.z) = .pure (y, conf w' σ' c', T, σ'.z)) (e' : right Q C x (σ, c, T) = .pure (y, σ', c', T)) :
    Moves w σ c T x := by
  rw [Moves, e, e']; exact .pure ⟨rfl, w', rfl, H⟩
/-- The calls that run the code of an honest party's toss. -/
abbrev barred (x : Move (tossed Q C)) : Bool := x matches .oracle (.inl _) && !(x matches .oracle (.inl (.G _)))
variable (H : Holds w σ c)
include H

theorem moves_plain (i n : ℕ) (x : Command τ ⊕ In) (x' : Command τ ⊕ In ⊕ Toss) (same : ∀ t, x' = .inl t ↔ x = .inl t) (lf : x'.isLeft = x.isLeft)
    {f} (f₁ : ∀ z, f (.inl z) = .ask (.inl (.inr z)) .ret) (f₂ : ∀ y, f (.inr y) = .ask (.inr (.inl y)) .ret)
    (e : ∀ s, (tossed Q C).step i n x' () s = (fun r => ((.inl r.1.1, r.1.2), r.2, joins x r.1.2 s.2)) <$> ((scheme Q).step i n x () s.1).via f)
    (e' : simulate Q C (.step i n x') σ = (fun r => (r.map (Prod.map .inl id), { σ with
      stage := update σ.stage i (joins x (r.elim [] (·.2)) (σ.stage i)) })) <$> call (Move.step (S := scheme Q) i n x)) :
    Moves w σ c T (.step i n x') := by
  have iff : (¬ w.Corrupt i ∧ (capped (tossed Q C) Q).allows w i n x' ∧ (x'.isLeft → ∀ t, ¬ w.Started i n t)) ↔
      (¬ c.log.Corrupt i ∧ (model Q).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)) := by
    simp only [model, capped, H.log.started, H.log.corrupt, same, lf]
  have nil : joins x [] (σ.stage i) = σ.stage i := by unfold joins; split; exacts [if_neg (by simp), rfl]
  by_cases ok : ¬ c.log.Corrupt i ∧ (model Q).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)
  swap
  · refine moves_pure H (answer_refused _ _ _ _ (mt iff.1 ok)) ?_
    rw [right_call _ _ e', answer_refused _ _ _ _ ok, PMF.pure_map]
    simp only [Option.elim_none, nil, update_eq_self]; rfl
  let μ := lawWith ro (((scheme Q).step i n x () (c.state i)).serve ((scheme Q).link c.log.Corrupt i) c.shared) T
  have even := avoids_of_calls (step_even i n (c.state i) x)
  refine joint μ (fun r => (some (.inl r.1.1.1.1, r.1.1.1.2), ⟨w.add (.step i n x' (.inl r.1.1.1.1) r.1.1.1.2),
      update (fun j => (c.state j, σ.stage j)) i (r.1.1.2, joins x r.1.1.1.2 (σ.stage i)), up σ.kept.2 r.1.2, σ.kept.1⟩, r.2, σ.z))
    (fun r => (some (.inl r.1.1.1.1, r.1.1.1.2), { σ with stage := update σ.stage i (joins x r.1.1.1.2 (σ.stage i)) },
      ⟨c.log.add (.step i n x r.1.1.1.1 r.1.1.1.2), update c.state i r.1.1.2, r.1.2⟩, r.2)) ?_ ?_
    fun r hr => ⟨rfl, w.add (.step i n x' (.inl r.1.1.1.1) r.1.1.1.2), ?_, ?_⟩
  · refine (answer_step _ _ (conf w σ c) _ () rfl (iff.2 ok)).trans ?_
    rw [e, serve_map, lawWith_map, show (conf w σ c).log.Corrupt = c.log.Corrupt from H.log.corrupt]
    refine (congrArg (fun p => PMF.map _ (PMF.map _ p)) (step_law f₁ f₂ even c.shared T σ.z)).trans ?_
    rw [PMF.map_comp, PMF.map_comp]; rfl
  · rw [right_call _ _ e', answer_step _ _ c _ () rfl ok, PMF.map_comp]; rfl
  · refine congrArg (fun s => ((⟨_, s, _⟩ : Config (tossed Q C)), r.2, σ.z)) (funext fun j => ?_)
    by_cases q : j = i
    · subst q; simp only [update_self]
    · simp only [update_of_ne q]
  · have stays := lawWith_leaves (step_stays (bad := c.log.Corrupt) (i := i) even c.shared) T r hr
    refine ⟨⟨rfl, rfl, corrupt_add.trans (H.log.corrupt.trans corrupt_add.symm), ?_, ?_⟩, corrupt_add.trans H.corrupt, ?_, ?_⟩
    · funext j m t; exact propext (by rw [started_add, started_add, same, H.log.started])
    · funext j m t; exact propext (by rw [noted_add, noted_add, H.log.noted])
    · refine le_trans (Set.encard_le_encard ?_) ok.2.1
      rintro y ⟨h, S, msg, j, m, q⟩
      exact ⟨h, S, msg, ((started_add ..).1 q).imp (·.2.2) fun q => ⟨j, m, q⟩⟩
    · have F := (stays.1 ▸ H.facts).mono stays.2
      show Facts C (update σ.stage i (joins x _ _)) _ _ _ _
      unfold joins
      split
      · split_ifs with q
        · exact F.join q.2 (lawWith_leaves (step_joins ok.1 n (c.state i) _ _ c.shared) T r hr q.1)
        · rwa [update_eq_self]
      · rwa [update_eq_self]

theorem moves_toss (i n : ℕ) (t : Toss) : Moves w σ c T (.step i n (.inr (.inr t))) := by
  have bad : w.Corrupt = (· ∈ C) := H.log.corrupt.trans H.corrupt
  by_cases hi : i ∈ C
  · refine moves_pure H (answer_refused _ _ _ _ fun q => q.1 (show w.Corrupt i from bad ▸ hi)) ?_
    rw [right, under, show simulate Q C (.step i n (.inr (.inr t))) σ = _ from if_pos hi]; exact PMF.pure_map ..
  have hon : ¬ w.Corrupt i := bad ▸ hi
  obtain ⟨run, post⟩ := runs (Q := Q) (b := c.shared.1.1) H.facts hi t
  refine joint (lawWith (trusting Q C i) (toss C i t (σ.stage i)) ((σ.kept, σ.z), c.shared.1.1))
    (fun r => (some (.inr r.1.1, []), ⟨w.add (.step i n (.inr (.inr t)) (.inr r.1.1) []),
      update (fun j => (c.state j, σ.stage j)) i (c.state i, r.1.2), up r.2.1.1.2 c.shared, r.2.1.1.1⟩, T, r.2.1.2))
    (fun r => (some (.inr r.1.1, []), ⟨update σ.stage i r.1.2, r.2.1.1, r.2.1.2⟩, setPrep c r.2.2, T)) ?_ ?_
    fun r hr => ⟨rfl, w.add (.step i n (.inr (.inr t)) (.inr r.1.1) []), ?_, ?_⟩
  · refine (answer_step _ _ (conf w σ c) _ () rfl ⟨hon, ?_, fun h => Bool.noConfusion h⟩).trans ?_
    · refine le_trans (Set.encard_le_encard ?_) H.cap
      rintro y ⟨h, S, msg, q⟩
      exact ⟨h, S, msg, H.log.started ▸ q.resolve_left nofun⟩
    · refine (congrArg (fun p => PMF.map _ (lawWith _ p _)) (serve_map ..)).trans ?_
      rw [lawWith_map]
      refine (congrArg (fun p => PMF.map _ (PMF.map _ p)) (toss_law (fun _ => rfl) (fun _ => rfl) hon _ c.shared T σ.kept σ.z)).trans ?_
      refine (congrArg (fun p => PMF.map _ (PMF.map _ (PMF.map _ p))) run.symm).trans ?_
      rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  · rw [right, under, show simulate Q C (.step i n (.inr (.inr t))) σ = _ from if_neg hi, lawWith_map, trusting_law, PMF.map_comp,
      PMF.map_comp]; rfl
  · obtain ⟨e, -⟩ := post r hr
    refine congrArg₂ (fun s sh => ((⟨_, s, sh, _⟩ : Config (tossed Q C)), T, r.2.1.2)) (funext fun j => ?_) ?_
    · by_cases q : j = i
      · subst q; simp only [update_self]; rfl
      · simp only [update_of_ne q]; rfl
    · simp only [up, setPrep]; rw [e]
  · obtain ⟨e, F⟩ := post r hr
    refine ⟨⟨rfl, rfl, corrupt_add.trans H.log.corrupt, ?_, ?_⟩, H.corrupt, H.cap, ?_⟩
    · funext j m t; exact propext (by rw [started_add, H.log.started]; simp [setPrep])
    · funext j m t; exact propext (by rw [noted_add, H.log.noted]; simp [setPrep])
    · show Facts C _ _ _ r.2.2.joined r.2.2.coins
      rw [show r.2.2.joined = c.shared.1.1.joined by rw [e]]; exact F

theorem moves_even (k) (y : (scheme Q).Ask) (h : Even y) : Moves w σ c T (.ideal k (.inl y)) := by
  have e' : simulate Q C (.ideal k (.inl y)) σ = (·, σ) <$> call (Move.ideal (S := scheme Q) k y) := by
    rcases y with (_ | _ | _ | _) | y | y <;> first | rfl | exact h.elim
  by_cases ok : ∀ i ∈ k, c.log.Corrupt i
  swap
  · refine moves_pure (y := none) H ((answer_ideal ..).trans (if_neg (H.log.corrupt ▸ ok))) ?_
    rw [right_call _ _ e', answer_ideal, if_neg ok, PMF.pure_map]
  refine joint (lawWith ro ((scheme Q).ideal c.log.Corrupt k y c.shared) T)
    (fun r => (some r.1.1, conf w σ { c with shared := r.1.2 }, r.2, σ.z)) (fun r => (some r.1.1, σ, { c with shared := r.1.2 }, r.2)) ?_ ?_
    fun r hr => ⟨rfl, w, rfl, ?_⟩
  · refine (answer_ideal ..).trans ((if_pos (H.log.corrupt ▸ ok)).trans ?_)
    rw [show (conf w σ c).log.Corrupt = c.log.Corrupt from H.log.corrupt]
    refine (congrArg (PMF.map _) (ideal_law h c.shared T σ.z)).trans ?_
    rw [PMF.map_comp]; rfl
  · rw [right_call _ _ e', answer_ideal, if_pos ok, PMF.map_comp]; rfl
  · have stays := lawWith_leaves (ideal_stays (bad := c.log.Corrupt) (c := k) h c.shared) T r hr
    exact ⟨H.log, H.corrupt, H.cap, (stays.1 ▸ H.facts).mono stays.2⟩
/-- A call that both games answer from the ledger. -/
theorem moves_still (k y) (a : (tossed Q C).Ans y) (e : (∀ i ∈ k, w.Corrupt i) → (tossed Q C).ideal w.Corrupt k y (conf w σ c).shared = pure (a, (conf w σ c).shared))
    (e' : simulate Q C (.ideal k y) σ = pure (if ∀ i ∈ k, i ∈ C then some a else none, σ)) : Moves w σ c T (.ideal k y) := by
  have bad : w.Corrupt = (· ∈ C) := H.log.corrupt.trans H.corrupt
  refine moves_pure (y := if ∀ i ∈ k, i ∈ C then some a else none) H ((answer_ideal ..).trans ?_) (by rw [right, under, e']; exact PMF.pure_map ..)
  by_cases ok : ∀ i ∈ k, i ∈ C
  · rw [if_pos ok, if_pos (show ∀ i ∈ k, (conf w σ c).log.Corrupt i from bad ▸ ok)]
    exact (congrArg (fun p => PMF.map _ (lawWith _ p _)) (e (bad ▸ ok))).trans (PMF.pure_map ..)
  · rw [if_neg ok, if_neg (show ¬ ∀ i ∈ k, (conf w σ c).log.Corrupt i from bad ▸ ok)]
theorem moves_name (k sid t N) : Moves w σ c T (.ideal k (.inl (.inl (.name sid t N)))) := by
  obtain ⟨lg, st, ⟨b, s⟩, B⟩ := c
  have run (bad) (b : Prep) : (scheme Q).ideal bad k (.inl (.name sid t N)) ((b, s), B) = pure ((), (b.name Q bad sid t N, s), B) := by
    cases k <;> rfl
  have run' (bad) (b : Prep) (L) : (tossed Q C).ideal bad k (.inl (.inl (.name sid t N))) (((b, s), B), L) =
      pure ((), ((b.name Q bad sid t N, s), B), L) := by cases k <;> rfl
  have same : Prep.Tossed { Prep.empty with coins := σ.kept.2 } sid t ↔ Prep.Tossed { b with coins := σ.kept.2 } sid t := by
    cases t <;> rfl
  by_cases held : Prep.Tossed { Prep.empty with coins := σ.kept.2 } sid t
  swap
  · refine moves_still H k _ () (fun _ => (run' ..).trans ?_) (if_neg held)
    have : Prep.name { b with coins := σ.kept.2 } Q w.Corrupt sid t N = { b with coins := σ.kept.2 } := if_neg fun q => held (same.2 q.2.2.2)
    exact congrArg (fun b' => pure ((), ((b', s), B), σ.kept.1)) this
  have e' : simulate Q C (.ideal k (.inl (.inl (.name sid t N)))) σ = _ := if_pos held
  by_cases ok : ∀ i ∈ k, lg.Corrupt i
  swap
  · refine moves_pure (y := none) H ((answer_ideal ..).trans (if_neg (H.log.corrupt ▸ ok))) ?_
    rw [right_call _ _ e', answer_ideal, if_neg ok, PMF.pure_map]
  have tr : b.Tossed sid t := by
    cases t with
    | batch => exact H.facts.added _ _ held
    | _ => trivial
  have comm : Prep.name { b with coins := σ.kept.2 } Q lg.Corrupt sid t N = { b.name Q lg.Corrupt sid t N with coins := σ.kept.2 } := by
    simp only [Prep.name, tr, same.1 held, and_true]; split_ifs <;> rfl
  have keeps : (b.name Q lg.Corrupt sid t N).joined = b.joined ∧ (b.name Q lg.Corrupt sid t N).coins = b.coins := by
    simp only [Prep.name]; split_ifs <;> exact ⟨rfl, rfl⟩
  refine moves_pure (y := some ()) (w' := w) (σ' := σ) (c' := ⟨lg, st, (b.name Q lg.Corrupt sid t N, s), B⟩)
    ⟨H.log, H.corrupt, H.cap, by have := H.facts; rwa [← keeps.1, ← keeps.2] at this⟩ ?_ ?_
  · refine (answer_ideal ..).trans ((if_pos (H.log.corrupt ▸ ok)).trans ?_)
    rw [show (conf w σ ⟨lg, st, (b, s), B⟩).log.Corrupt = lg.Corrupt from H.log.corrupt]
    refine (congrArg (fun p => PMF.map _ (lawWith _ p _)) (run' ..)).trans ((PMF.pure_map ..).trans ?_)
    rw [comm]; rfl
  · rw [right_call _ _ e', answer_ideal, if_pos ok]
    exact (congrArg (fun p => PMF.map _ (PMF.map _ (lawWith _ p _))) (run ..)).trans ((congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..))

theorem moves (x : Move (tossed Q C)) (hx : barred x = false) : Moves w σ c T x := by
  rcases x with ((x | z) | ⟨i, n, x | x | t⟩ | i | ⟨k, ((⟨sid, t, N⟩ | _ | _ | sid) | y) | y⟩)
  · cases x <;> cases hx
    rename_i x
    refine joint (Tosses.hash x σ.z) (fun r => (r.1, conf w σ c, T, r.2)) (fun r => (r.1, { σ with z := r.2 }, c, T)) ?_ ?_
      fun r hr => ⟨rfl, w, rfl, H.log, H.corrupt, H.cap, H.facts.same (hash_keeps hr)⟩
    · rw [left, under, show (capped (tossed Q C) Q).answer (.oracle (.inl (.G x))) _ = (·, _) <$> call _ from rfl, lawWith_map, lawWith_call,
        both, PMF.map_comp, PMF.map_comp]; rfl
    · rw [right, under, simulate, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
  · refine joint (ro z T) (fun r => (r.1, conf w σ c, r.2, σ.z)) (fun r => (r.1, σ, c, r.2)) ?_ ?_ fun r _ => ⟨rfl, w, rfl, H⟩
    · rw [left, under, show (capped (tossed Q C) Q).answer (.oracle (.inr z)) _ = (·, _) <$> call _ from rfl, lawWith_map, lawWith_call,
        both, PMF.map_comp, PMF.map_comp]; rfl
    · rw [right_call (.oracle z) _ rfl, under, show (model Q).answer (.oracle z) _ = (·, _) <$> call _ from rfl, lawWith_map, lawWith_call,
        PMF.map_comp, PMF.map_comp]; rfl
  · exact moves_plain H i n (.inl x) _ (by simp) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
  · refine moves_plain H i n (.inr x) _ (by simp) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
    simp only [joins, update_eq_self]; rfl
  · exact moves_toss H i n t
  · refine moves_pure (y := none) H ?_ (PMF.pure_map ..)
    exact (congrArg (fun r => PMF.map _ (PMF.pure (r, _))) (if_neg fun h => h.1)).trans (PMF.pure_map ..)
  · exact moves_name H k sid t N
  · exact moves_even H k _ trivial
  · exact moves_even H k _ trivial
  · exact moves_still H k _ (σ.kept.2.lookup sid) (fun _ => rfl) rfl
  · exact moves_even H k _ trivial
  · exact moves_still H k _ False (fun q => congrArg pure (if_pos q)) rfl
theorem ends (f : Forgery τ) :
    mean (lawWith (both C) ((capped (tossed Q C) Q).unanswered 4 f (conf w σ c)) (T, σ.z)) (fun r => ind r.1) ≤
      mean (lawWith ro ((model Q).unanswered 4 f c) T) fun r => ind r.1 := by
  simp only [Model.unanswered, Model.forged, Model.valid, mean_lawWith_seq, mean_lawWith_pure]
  rw [lift_law, mean_map, mean_lawWith_seq]
  refine mean_mono _ fun _ _ => mean_mono _ fun r _ => ind_mono fun h => ?_
  exact ⟨⟨h.1.1, H.log.protects ⟨rfl, rfl⟩ h.1.2⟩, H.log.new ⟨rfl, rfl⟩ h.2⟩
omit H

theorem under_keeps : under (Tosses.host (P := plan C) false) (keeps Oracle.law) = both C := by
  funext x u
  rcases x with x | z
  · rw [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · simp only [under, keeps, both, ro, Env.random]
    cases u.1 z with
    | some v => simp only [lawWith_pure, PMF.pure_map]
    | none => simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
omit kit in
theorem ideal : Ideal := fun Q C A q n M plays => by
  intro m
  let σ₀ : Sim C := ⟨fun _ _ => .idle, (⟨fun _ => none, 0, fun _ _ => none⟩, []), .init _⟩
  let c₀ (s : Pair) : Config (scheme Q) := ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
  let w₀ : Log (tossed Q C) := ⟨(), C.toList.map .corrupt⟩
  let inp (i : ℕ) : Option Machine := if i ∈ C then some .init else none
  let p := A ((), fun i => (inp i).map (·, fun _ => .idle))
  have H (s) : Holds w₀ σ₀ (c₀ s) := by
    refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, ?_, ?_, ⟨fun _ _ h => absurd rfl h, fun _ _ _ _ => rfl, nofun, nofun, nofun, le_rfl, nofun, nofun⟩⟩
    · funext i; simp [Log.Corrupt, w₀, c₀]
    · funext i n t; simp [Log.Started, w₀, c₀]
    · funext i n t; simp [Log.Noted, w₀, c₀]
    · funext i; simp [Log.Corrupt, c₀]
    · simp [attempts, Log.Started, c₀]
  have eL : m.game C (m.unanswered 4) A = sample Stock.key >>= fun s => p.serve m.answer (conf w₀ σ₀ (c₀ s)) >>= fun r => m.unanswered 4 r.1 r.2 :=
    game_eq m C _ A _ () (fun _ => (.init, fun _ => .idle)) (fun s => (conf w₀ σ₀ (c₀ s)).shared) rfl _
      fun i => by by_cases h : i ∈ C <;> simp [inp, h]
  have eR : (model Q).game C ((model Q).unanswered 4) (toTrusted Q C A) = sample Stock.key >>= fun s =>
      (Prod.fst <$> p.serve (simulate Q C) σ₀).serve (model Q).answer (c₀ s) >>= fun r => (model Q).unanswered 4 r.1 r.2 :=
    game_eq (model Q) C _ _ _ () (fun _ => .init) (fun s => (c₀ s).shared) rfl inp fun i => by by_cases h : i ∈ C <;> simp [inp, h]
  rw [wins, ← mean_ind_true, mean_map, aside, mean_lawWith_map, mean_lawWith_serve, under_keeps, eL, Env.law_true, eR]
  refine le_trans ?_ (mean_pure (fun _ => none : Tab Oracle.Answer) _).ge
  change _ ≤ mean (lawWith ro _ fun _ => none) fun r => ind r.1
  simp only [mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_serve, mean_lawWith_map]
  refine mean_mono _ fun s _ => ?_
  have run := Coupled.run (h := left Q C) (h' := right Q C) (Inv := fun k a b => k = 0 ∧ Rel a b) (κ := 1) (δ := 0) le_rfl
    (c := fun x => (barred x).toNat)
    (fun x a b k le ⟨e, w, ea, H⟩ => by
      subst e ea
      have hx : barred x = false := Bool.toNat_eq_zero.1 (Nat.le_zero.1 le)
      exact (moves H x hx).mono (fun _ _ r => ⟨r.1, Nat.zero_sub _, r.2⟩) (one_pow _).ge zero_le)
    (Prog.Spent.of_calls (plays _).2.2.2) (s := (conf w₀ σ₀ (c₀ s), fun _ => none, .init _)) (t := (σ₀, c₀ s, fun _ => none)) (p := p)
    ⟨rfl, w₀, rfl, H s⟩
  refine (run _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans (by rw [one_pow, one_mul, mul_zero, add_zero])
  rintro ⟨f, a⟩ ⟨f', b⟩ ⟨e, k, -, w, ea, H⟩
  dsimp only at e ea H
  subst e ea
  exact ends H f
end Block.Tossed
