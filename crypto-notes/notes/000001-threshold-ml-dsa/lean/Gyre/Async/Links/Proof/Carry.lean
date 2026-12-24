import Gyre.Async.Links.Statement
import Adaptive.Records.Proof.Top
import Common.OracleGames.Proof.DenseTop
/-! # From ideal frames to the game of an arena -/
open Gyre.Async.Game Common Adaptive.Records Adaptive.Records.Net
noncomputable section
namespace Gyre.Async.Links
open Gyre.Async.Arith Gyre.Async.Base Classical
open scoped ENNReal
variable {L : Type} {G : Arena L} {κ : Code G} {last : Last G}

abbrev parties (σ : State ℕ (V L)) : List ℕ := σ.procs.map (·.party)
/-- What the proofs use of an arena. -/
structure Sound (G : Arena L) : Prop where
  act : ∀ t a σ, acts G t a σ = (none, σ) ∨ ∃ v σ', acts G t a σ = (some v, σ') ∧ G.sent v = σ'.net.map G.view ∧
    σ.net <+: σ'.net ∧ parties σ' = parties σ ++ born (G.base a)
  query : ∀ t x σ, G.refusal x = none → (G.answer t x σ).2 = σ
  named : ∀ x, G.refusal x ≠ none ↔ ∃ a, x = G.name a
  inj : Function.Injective G.name
  ends : ∀ y, (G.view y).p = y.p ∧ (G.view y).x.1 = y.x.1
  arrive : ∀ t σ pid i y, σ.net[i]? = some y → whose G (parties σ) pid = some y.x.1 →
    acts G t (G.lift (.arrive pid i)) σ = G.hear t pid y.p y.x.2 σ
  absent : ∀ t σ pid i, ¬ (pid < σ.procs.length ∧ i < σ.net.length) → (acts G t (G.lift (.arrive pid i)) σ).2 = σ
  finite : ∀ a σ, {σ' | ∃ S, ∃ t ∈ (G.tables S).support, (acts G t a σ).2 = σ'}.Finite
theorem Sound.grows (s : Sound G) (t x σ) : σ.net <+: (G.answer t x σ).2.net := by
  by_cases h : G.refusal x = none
  · rw [s.query t x σ h]
  · obtain ⟨a, rfl⟩ := (s.named x).1 h
    rcases s.act t a σ with e | ⟨v, σ', e, -, g, -⟩ <;> rw [show (G.answer t _ σ).2 = (acts G t a σ).2 from rfl, e]
    exact g
theorem grow_eq {β : Type} {σ : State ℕ (V L)} {r : β × State ℕ (V L)} (h : σ.net <+: r.2.net) : grow σ r = r := by
  obtain ⟨l, e⟩ := h
  simp only [grow, ← e, List.drop_left]
  rw [e]
theorem grows : Grows G := fun κ => by
  have later {σ σ' : State ℕ (V L)} (h : σ.net <+: σ'.net) : (net κ).Later σ σ' := ⟨h.map _, fun _ => id⟩
  refine ⟨fun a σ => ?_, fun pid q m σ => ?_⟩
  · simp only []; split
    exacts [later List.prefix_rfl, fun _ => later (List.prefix_append ..)]
  · simp only []
    rcases κ.dec m.1 m.2 with _ | m'
    · exact later List.prefix_rfl
    · simp only [Option.elim]; split
      exacts [later List.prefix_rfl, fun _ => later (List.prefix_append ..)]
/-- The game at fixed tables, as a host. -/
abbrev host (G : Arena L) (t : G.Tb) (x : G.Q) (σ : State ℕ (V L)) : PMF (G.R x × State ℕ (V L)) := .pure (G.answer t x σ)
/-- The translation holds the shown messages and the parties. -/
def Holds (G : Arena L) (k : Kept L) (σ : State ℕ (V L)) : Prop := k = (σ.net.map G.view, parties σ)
variable {t : G.Tb} {k : Kept L} {σ : State ℕ (V L)}
theorem law_move (s : Sound G) (h : Holds G k σ) (a : G.A) : ∃ k', Holds G k' (acts G t a σ).2 ∧
    lawWith (host G t) (move a k) σ = .pure (((acts G t a σ).1, k'), (acts G t a σ).2) := by
  refine ⟨keep a k (acts G t a σ).1, ?_, (PMF.pure_bind ..).trans rfl⟩
  rcases s.act t a σ with e | ⟨v, σ', e, n, -, b⟩ <;> rw [e]
  · exact h
  · subst h
    exact Prod.ext n b.symm
/-- The steps at fixed tables. -/
abbrev steps (last : Last G) (c : Step G) (t : G.Tb) : PMF (c.Reply × G.Tb) := .pure (run G last t c, t)
def done {β : Type} (last : Last G) (t : G.Tb) (q : Prog (Step G) (Step.Reply G) β) : Prog (Step G) (Step.Reply G) β :=
  q.via fun c => pure (run G last t c)
theorem law_done {β : Type} (q : Prog (Step G) (Step.Reply G) β) :
    lawWith (steps last) q t = lawWith (steps last) (done last t q) t := by
  induction q with
  | ret a => rfl
  | draw l f ih => exact congrArg (PMF.bind _) (funext ih)
  | ask c f ih => exact (PMF.pure_bind ..).trans (ih _)
/-- One call gives one reply on both sides. -/
def Agree (κ : Code G) (last : Last G) (t : G.Tb) (x : (net κ).Ideal) (k : Kept L) (σ : State ℕ (V L)) : Prop :=
  ∃ r σ' k', done last t ((net κ).frames x σ) = pure (r, σ') ∧ lawWith (host G t) (relay x k) σ = .pure ((r, k'), σ') ∧ Holds G k' σ'
theorem grow_acts (s : Sound G) (a) : grow σ (acts G t a σ) = acts G t a σ := grow_eq (s.grows t (G.name a) σ)
theorem law_inject (s : Sound G) (h : Holds G k σ) (pid q : ℕ) (c : G.cor q) (m : (h : κ.Hd) × κ.Body h) : ∃ r σ' k',
    done last t (Prod.map some id <$> (net κ).take pid q m σ) = pure (r, σ') ∧
      lawWith (host G t) (inject pid q m k) σ = .pure ((r, k'), σ') ∧ Holds G k' σ' := by
  simp only [inject]
  rcases κ.dec m.1 m.2 with _ | m'
  · exact ⟨_, _, _, rfl, rfl, h⟩
  · simp only [Option.elim]
    by_cases a : κ.admits (G.lift (.inject pid q m'))
    · obtain ⟨k', h', e⟩ := law_move (t := t) s h (G.lift (.inject pid q m'))
      refine ⟨some (acts G t (G.lift (.inject pid q m')) σ).1, _, k', ?_, ?_, h'⟩
      · rw [if_neg fun n => n.2 a]
        change Prog.ret (Prod.map some id (grow σ (takes G t pid q m' σ))) = _
        rw [takes, if_pos c, grow_acts s]; rfl
      · rw [if_pos a, lawWith_map, e, PMF.pure_map]; rfl
    · rw [if_pos ⟨c, a⟩, if_neg a]; exact ⟨_, _, _, rfl, rfl, h⟩
theorem agree (s : Sound G) (h : Holds G k σ) (fit : ¬ ∃ y ∈ σ.net, ¬ G.cor y.p ∧ ¬ G.cor y.x.1 ∧ κ.dec _ (κ.write (G.view y) y.x.2).2 ≠ some y.x.2)
    (x : (net κ).Ideal) (hx : ∀ i j, x ≠ .same i j) : Agree κ last t x k σ := by
  have own (pid) (b) (e : whose G (parties σ) pid = some b) : ¬ G.cor b := by simpa using (Option.filter_eq_some_iff.1 e).2
  rcases x with (x | a | ⟨pid, q, m⟩ | _) | ⟨pid, i⟩ | ⟨i, j⟩
  · simp only [Agree, frames, pub, relay]
    rcases e : G.refusal x with _ | r
    · refine ⟨(G.answer t x σ).1, σ, k, rfl, (PMF.pure_bind ..).trans ?_, h⟩
      rw [s.query t x σ e]; rfl
    · exact ⟨r, σ, k, rfl, rfl, h⟩
  · obtain ⟨k', h', e⟩ := law_move (t := t) s h a
    simp only [Agree, frames, pub, relay]
    split
    · exact ⟨_, _, _, rfl, rfl, h⟩
    · exact ⟨_, _, k', congrArg Prog.ret (grow_acts s a), e, h'⟩
  · simp only [Agree, frames, pub, relay]
    by_cases c : (whose G k.2 pid).isSome ∧ G.cor q
    · obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 c.1
      rw [if_pos c, if_pos ⟨b, by subst h; exact e, .inl c.2⟩]; exact law_inject s h pid q c.2 m
    · rw [if_neg c, if_neg]
      · exact ⟨_, _, _, rfl, rfl, h⟩
      · rintro ⟨b, e, f⟩
        exact c ⟨by subst h; exact Option.isSome_iff_exists.2 ⟨b, e⟩, f.resolve_right (own pid b e)⟩
  · refine ⟨(net κ).shown σ, σ, k, rfl, ?_, h⟩
    subst h
    refine congrArg (fun v => PMF.pure ((v, _), σ)) ?_
    simp only [Net.shown, net, List.map_map, List.getElem?_map]
    congr 1
    · refine List.map_congr_left fun y _ => ?_
      simp only [Function.comp, Code.write, (s.ends y).1, (s.ends y).2]
    · funext i
      rcases σ.net[i]? with _ | y
      · rfl
      · simp only [Option.map_some, Option.bind_some, (s.ends y).1, (s.ends y).2]
        split
        · rfl
        · rfl
  · subst h
    simp only [Agree, frames, relay, List.getElem?_map]
    rcases hy : σ.net[i]? with _ | y
    · exact ⟨_, _, _, rfl, rfl, rfl⟩
    · simp only [Option.map_some, (s.ends y).1, (s.ends y).2]
      by_cases o : whose G (parties σ) pid = some y.x.1
      · rw [if_pos o, if_pos (show (net κ).owner σ pid = _ from o)]
        by_cases c : G.cor y.p
        · rw [if_pos c, if_pos (.inl c)]; exact law_inject s rfl pid y.p c _
        · rw [if_neg c, if_neg (not_or.2 ⟨c, own _ _ o⟩)]
          have d : κ.dec _ (κ.write (G.view y) y.x.2).2 = some y.x.2 :=
            by_contra fun n => fit ⟨y, List.mem_of_getElem? hy, c, own _ _ o, n⟩
          obtain ⟨k', h', e⟩ := law_move (t := t) (σ := σ) s rfl (G.lift (.arrive pid i))
          refine ⟨some (acts G t (G.lift (.arrive pid i)) σ).1, _, k', ?_, ?_, h'⟩
          · simp only [d, Option.elim, if_neg fun n : G.cor y.p ∧ _ => c n.1]
            change Prog.ret (Prod.map some id (grow σ (takes G t pid y.p y.x.2 σ))) = _
            rw [takes, if_neg c, ← s.arrive t σ pid i y hy o, grow_acts s]; rfl
          · rw [lawWith_map, e, PMF.pure_map]; rfl
      · rw [if_neg o, if_neg (show ¬ (net κ).owner σ pid = _ from o)]; exact ⟨_, _, _, rfl, rfl, rfl⟩
  · exact absurd rfl (hx i j)

theorem run_le (s : Sound G) (B : Prog (net κ).Ideal (Ideal.Reply _) Forgery) (hB : Law.Calls sames B 0) (h : Holds G k σ) :
    mean (lawWith (under (steps last) (net κ).frames) B (σ, t)) (fun r => ind (last r.2.2 r.2.1 r.1)) ≤
      mean (lawWith (host G t) (B.serve relay k) σ) fun r =>
        ind (last t r.2 r.1.1 ∨ Misfit κ t r.2 r.1.1) := by
  induction B generalizing k σ with
  | ret a => simp only [Prog.serve, lawWith, mean_pure]; exact ind_mono .inl
  | draw l f ih => simp only [Prog.serve, lawWith, mean_bind]; exact mean_mono _ fun b hb => ih b (hB b hb) h
  | ask x f ih =>
    by_cases fit : ∃ y ∈ σ.net, ¬ G.cor y.p ∧ ¬ G.cor y.x.1 ∧ κ.dec _ (κ.write (G.view y) y.x.2).2 ≠ some y.x.2
    · refine (mean_ind_le_one ..).trans (le_mean _ fun r hr => (ind_pos (.inr ?_)).ge)
      obtain ⟨y, m, w⟩ := fit
      exact ⟨y, (lawWith_inv (Inv := fun u : State ℕ (V L) => σ.net <+: u.net) (fun x u i r hr => by
        rw [(PMF.mem_support_pure_iff ..).1 hr]; exact i.trans (s.grows ..)) _ List.prefix_rfl r hr).subset m, w⟩
    · have hx : ∀ i j, x ≠ .same i j := by rintro i j rfl; exact absurd hB.1 (by simp [sames])
      obtain ⟨r, σ', k', e₁, e₂, h'⟩ := agree (last := last) (t := t) s h fit x hx
      have l : under (steps last) (net κ).frames x (σ, t) = .pure (r, σ', t) := by
        rw [under, law_done, e₁]; exact PMF.pure_map ..
      rw [Prog.serve, ← Prog.bind_eq, mean_lawWith_seq, e₂, mean_pure, lawWith, l, PMF.pure_bind]
      exact ih r (by simpa using hB.2 r) h'

theorem chance_eq (S) (𝒜 : Adversary G) : chance G last S 𝒜 = (mean (G.tables S) fun t =>
    mean (lawWith (host G t) (ofCoins (𝒜 (G.input t))) .init) fun r => ind (last t r.2 r.1)).toReal := by
  rw [chance, ← mean_ind_eq, mean_bind]; simp only [mean_map, eq_iff_iff, iff_true]
theorem carries (s : Sound G) : Carries G := by
  intro κ last S B 𝒜 η hB pl
  obtain ⟨t₀, -⟩ := (G.tables S).support_nonempty
  have η0 : 0 ≤ η := (abs_nonneg _).trans (pl (G.input t₀) _ (host G t₀) .init ∅)
  have fin {l : Last G} : (mean (G.tables S) fun t => mean (lawWith (host G t) (ofCoins (𝒜 (G.input t))) .init)
      fun r => ind (l t r.2 r.1)) ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one ..
  rw [chance_eq, chance_eq, ← ENNReal.toReal_add fin fin, Env.Pr]
  refine toReal_le_add_ofReal (ENNReal.add_ne_top.2 ⟨fin, fin⟩) η0 ?_
  rw [← mean_add, ← mean_add_const, Env.law_true]
  refine mean_mono _ fun y _ => ?_
  simp only [ideal, mean_lawWith_seq]
  rw [mean_lawWith_map, lawWith_call, mean_pure, mean_lawWith_serve]
  refine le_trans (le_of_eq (mean_congr _ fun r _ => by rw [lawWith_call, mean_pure]; rfl))
    ((run_le (last := last) (t := y) s _ (hB _) (k := ([], [])) (σ := .init) rfl).trans ?_)
  rw [← mean_add]
  have := pl (G.input y) _ (host G y) .init {r | last y r.2 r.1 ∨ Misfit κ y r.2 r.1}
  rw [← mean_ind, ← mean_ind, translate, mean_lawWith_map] at this
  refine le_trans ?_ (add_le_add_left (mean_mono _ fun r _ => ind_or_le _ _) _)
  have close {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : |a.toReal - b.toReal| ≤ η) : a ≤ b + .ofReal η := by
    rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add ENNReal.toReal_nonneg η0]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 h).2])
  exact close (mean_ind_ne_top _ _) (mean_ind_ne_top _ _) this
end Gyre.Async.Links
