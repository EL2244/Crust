import Refine.GlazeLevers.Proof.History.Late
import Refine.GlazeLevers.Proof.Signer.Rounds
import Refine.GlazeLevers.Proof.Rules.Marks
/-! # The rules over a history of the code -/
noncomputable section
namespace Refine.GlazeLevers.Sign.Rules
open Aeneas Aeneas.Std Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open glaze_lasting.error (Abort)
open GlazeLasting.Sign (Taken Run Premises Trace named readCall keep after orElse)
open GlazeLasting.Sign.Rules (sure_ok draw_ok pure_ok throw_ok need_ok orElse_ok test_ok keep_ok keep_error after_cases padded ran_some some_ran)
open Common (Bytes)
open Fips204 (R)
open Glaze (F cshake digest pack)
open Glaze.Steering (challenge Admits)
open GlazeJoined (Setting Key Drawn Bound setting keyOf context cut zeros packF unpackF padCommit cellPad)
open Aeneas.Std.WP
open Glaze (Runs)
set_option linter.unusedSectionVars false

variable {C : Check.Fns} {O : GlazeSamples.Prover.Fns}
/-- Each block, and the verdict that waits, has its history. -/
def Kept (C : Check.Fns) (O : GlazeSamples.Prover.Fns) (Γ : Setting) (κ : Key) (h : List Event) (p : Pool) : Prop := (∀ b, Holds C Γ κ p.run b h p.state[b]!) ∧
  ∀ w t, p.waiting = some (.answer w t) → ∃ b m l σ, Earned Γ κ p.run b h w.called ∧ ∃ k, w.Ran C Γ p.run b k h ∧ Answered C O Γ p.run b w k t m l σ h
theorem Kept.went {Γ κ h e} {p q : Pool} (k : Kept C O Γ κ h p) (w : Went C Γ κ (h ++ [e]) p q) (he : p.waiting = none ∨ ∃ y, e.2.1 = .error y) :
    Kept C O Γ κ (h ++ [e]) q := ⟨fun b => w.1.holds (w.2.2 b), fun x t a => by
  obtain ⟨b, m, l, σ, a1, c, a2, v, l', y, s, h₁, h₂, rfl, a3, a4⟩ := k.2 x t (w.2.1 ▸ a)
  refine ⟨b, m, l, σ, w.1.earned (a1.more e), c, w.1.ran (ran_more a2 e), w.1.answered ⟨v, l', y, s, h₁, h₂ ++ [e], by simp, fun z hz => ?_, a4⟩⟩
  rcases List.mem_append.1 hz with hz | hz
  · exact a3 z hz
  · rw [List.mem_singleton.1 hz]; exact he.resolve_left (by rw [← w.2.1, a]; nofun)⟩
theorem same_out {r y y'} (a : Alike OutIs r y) (b : Alike OutIs r y') : y = y' := by
  rcases r with (_ | x) | e <;> cases y <;> cases y' <;> simp only [Alike] at a b
  · rename_i u v; cases u <;> cases v <;> first | rfl | exact a.elim | exact b.elim
  · rename_i u v
    cases x <;> cases u <;> cases v <;> first | rfl | exact a.elim | exact b.elim | skip
    · exact congrArg (Except.ok <| Out.send ·) (a.symm.trans b)
    · rename_i u v; cases u; cases v
      obtain ⟨rfl, rfl⟩ := a; obtain ⟨rfl, rfl⟩ := b; rfl
  · exact congrArg _ (a.symm.trans b)

section
variable [Ext] {S : Pool.Fns} [Pool.Laws S] {g A Φ K} {s : sign.Signer} {σ σ' : Signer} {L : glaze_lasting_samples.store.Loaded} {l l' : Loaded} {h : List Event}
/-- A step of the session leaves the histories of the blocks as they are. -/
theorem Kept.moved {p} {P : Pool} (G : PoolIs (setting g A Φ) (keyOf g A K) p P) (k : Kept C O (setting g A Φ) (keyOf g A K) h P)
    {ρ} (m : P.run.Keeps ρ) {W} (hW : ∀ w t, W ≠ some (.answer w t)) (e) :
    Kept C O (setting g A Φ) (keyOf g A K) (h ++ [e]) { P with run := ρ, waiting := W } := by
  refine ⟨fun b => ?_, fun _ _ a => absurd a (hW _ _)⟩
  by_cases lt : b < P.state.length
  · have mem : P.state[b]! ∈ P.state := by rw [getElem!_pos P.state b lt]; exact List.getElem_mem lt
    by_cases t : P.run.toss = none
    · show Holds _ _ _ _ _ _ P.state[b]!
      rw [G.seeded t _ mem]; trivial
    · have := Prod.mk.inj (m.2.2.2.2.1 t)
      exact ((k.1 b).more e).near ⟨m.1, m.2.2.1, this.1, (Prod.mk.inj this.2).1⟩ fun x => m.2.2.2.2.2 b (G.ready b x)
  · show Holds _ _ _ _ _ _ P.state[b]!
    rw [getElem!_neg P.state b lt]; trivial

theorem kept_step (P : Premises g A Φ K) (I : SignerIs g A Φ K s σ) (hL : IsLoaded L l) (on : σ.On (keyOf g A K) l) {c r}
    (k : ∀ p ∈ σ.pool, Kept C O (setting g A Φ) (keyOf g A K) h p) (st : σ.step cshake S C O (setting g A Φ) (keyOf g A K) l c = some (r, σ', l'))
    (n : ¬ Event.Starts (c, r, l, s.pool)) (rd : ∀ y, c = .round y → ∃ x : Slice U8, bytes x.val = y ∧ x.length < 2 ^ 31) : ∀ p ∈ σ'.pool, Kept C O (setting g A Φ) (keyOf g A K) (h ++ [(c, r, l, s.pool)]) p := by
  have cells : ∀ z f i, ∀ x ∈ (keyOf g A K).nonce z f i, x.1.cells.length = (setting g A Φ).cells := fun z f i x hx => by
    have hx : Glaze.Nonce.build (Glaze.Nonce.restOf K.tested) A 4092 z f i = some x := hx
    unfold Glaze.Nonce.build at hx
    obtain ⟨-, j, e⟩ := Glaze.retry_mem hx
    simp only [Glaze.Nonce.attempt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, -, y, -, rfl⟩ := e
    simp only [Glaze.Nonce.image, List.length_map, List.length_flatMap, Vector.length_toList, List.map_const', List.sum_replicate, smul_eq_mul]
    rfl
  have ended {e} (x : σ'.pool = none) : ∀ p ∈ σ'.pool, Kept C O (setting g A Φ) (keyOf g A K) (h ++ [e]) p := by intro p hp; rw [x] at hp; cases hp
  have refused (x : (∃ y, r = .error y) ∧ (σ' = σ ∨ σ'.pool = none)) : ∀ p ∈ σ'.pool, Kept C O (setting g A Φ) (keyOf g A K) (h ++ [(c, r, l, s.pool)]) p := by
    rcases x with ⟨y, rfl | x⟩
    · exact fun p hp => (k p hp).went (stay (k p hp).1) (.inr y)
    · exact ended x
  have held {p} (hp : p ∈ σ.pool) (a : l.admits p.run.load p.run.ask.set = .ok ()) :
      ∃ x, s.pool = some x ∧ PoolIs (setting g A Φ) (keyOf g A K) x p ∧ p.run.On l := by
    have := I.pool
    rw [show σ.pool = some p from hp] at this
    generalize s.pool = z at this
    cases this with
    | some G =>
      have same : l.load = p.run.load := by
        simp only [GlazeSamples.Loaded.admits, test_ok, need_ok, exists_const] at a
        exact a.1.symm
      exact ⟨_, rfl, G, same, fun n => by rw [on p hp same n, Pool.Run.party, getElem!_def, G.key.2.2.1]⟩
  have block {x f} (st : σ.onBlock l x f = some (r, σ', l')) (w : ∀ p y q xp, x = .ok () → (∀ b, Holds C (setting g A Φ) (keyOf g A K) p.run b h p.state[b]!) →
      Pool.Reads xp.run p.run → f p = some (y, q) → Went C (setting g A Φ) (keyOf g A K) (h ++ [(c, y.map .send, l, some xp)]) p q) :
      ∀ p ∈ σ'.pool, Kept C O (setting g A Φ) (keyOf g A K) (h ++ [(c, r, l, s.pool)]) p := by
    rcases onBlock_cases st with x | ⟨p, hp, ad, idle, e, y, q, a, rfl, hq⟩
    · exact refused x
    · intro p' hp'; rw [hq] at hp'; cases hp'
      obtain ⟨xp, ex, G, -⟩ := held hp ad
      rw [ex]
      exact (k p hp).went (w p y q xp e (k p hp).1 G.run.1 a) (.inl idle)
  cases c <;> simp only [Signer.step] at st
  case start =>
    split at st <;> cases st
    · exact absurd trivial n
    · exact refused ⟨⟨_, rfl⟩, .inl rfl⟩
  case round y =>
    rcases admitted_cases st with x | ⟨p, hp, a, w, st⟩
    · exact refused x
    split at st
    · cases st; exact refused ⟨⟨_, rfl⟩, .inl rfl⟩
    rename_i rc
    obtain ⟨x, hx, st⟩ := Option.map_eq_some_iff.1 st
    rcases x with e | ⟨next, ρ, l₁⟩
    · cases st; exact ended rfl
    obtain ⟨x, -, G, o⟩ := held hp a
    have tn := G.turn
    rw [w, if_neg nofun] at tn
    obtain ⟨y, rfl, ly⟩ := rd y rfl
    have := Pool.Laws.take K (keyOf g A K).nonce s.last y ly G.run (tn rc) hL o fun v hv => ((P.2.2 G.key.1).kappa v hv).trans (by norm_num)
    rw [I.last, show GlazeJoined.keyWith K (keyOf g A K).nonce = keyOf g A K from rfl, hx] at this
    obtain ⟨z, hz, -⟩ := some_ran this
    rcases z with ⟨_ | _, _⟩ <;> simp only [Alike] at hz
    cases next <;> cases st <;> rintro _ ⟨⟩ <;> exact (k p hp).moved G hz.2.2.2.1 (fun _ _ x => by cases x) _
  case resume =>
    rcases stored_cases st with x | ⟨p, hp, a, st⟩
    · exact refused x
    obtain ⟨x, -, G, o⟩ := held hp a
    have tn := G.turn
    dsimp only at st
    split at st
    · cases st; exact refused ⟨⟨_, rfl⟩, .inl rfl⟩
    · rename_i e
      rw [e, if_pos rfl] at tn
      obtain ⟨y, hy, st⟩ := Option.map_eq_some_iff.1 st
      rcases y with y | ⟨m, ρ⟩ <;> cases st
      · exact ended rfl
      obtain ⟨z, hz⟩ := some_ran (hy ▸ Pool.Laws.multiply G.run tn hL)
      rcases z with ⟨_ | _, _⟩ <;> simp only [Alike] at hz
      rintro _ ⟨⟩
      exact (k p hp).moved G hz.2.2.1 (fun _ _ x => by cases x) _
    · split at st
      · cases st
        rintro _ ⟨⟩
        exact ⟨fun b => ((k p hp).1 b).more _, nofun⟩
      · cases st; exact ended rfl
  case «end» => cases st; exact ended rfl
  case retire b =>
    split at st
    · rename_i p hp
      split at st <;> cases st
      · rename_i a
        rintro _ ⟨⟩
        exact (k p hp).went ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put (k p hp).1 rfl trivial⟩ (.inl (Option.isNone_iff_eq_none.1 a.2.2))
      · exact refused ⟨⟨_, rfl⟩, .inl rfl⟩
    · cases st; exact refused ⟨⟨_, rfl⟩, .inl rfl⟩
  case commit => exact block st fun _ _ _ _ _ ph _ => commit_went ph cells
  case reveal => exact block st fun _ _ _ _ e ph _ a => by obtain ⟨rfl, rfl⟩ := need_ok.1 e; exact reveal_went ph a
  case score => exact block st fun _ _ _ _ _ ph _ => score_went ph
  case prove => exact block st fun _ _ _ _ _ ph rd => prove_went ph rd
  case weigh => exact block st fun _ _ _ _ _ ph rd => weigh_went ph rd
  case answer m =>
    rcases admitted_cases st with x | ⟨p, hp, ad, -, st⟩
    · exact refused x
    split at st
    · cases st; exact refused ⟨⟨_, rfl⟩, .inl rfl⟩
    rename_i b hb
    obtain ⟨b', hb', ht⟩ := test_ok.1 hb
    obtain rfl : b' = b := by split at ht <;> cases ht; rfl
    obtain ⟨xp, ex, G, -⟩ := held hp ad
    obtain ⟨⟨y, q, l₁⟩, e, st⟩ := Option.map_eq_some_iff.1 st
    rcases y with x | x <;> cases st
    · exact ended rfl
    have ts : p.run.toss ≠ none := G.tossed (block_lt hb') fun z => by rw [z] at ht; cases ht
    obtain ⟨-, -, -, -, v, hv, -, sit⟩ := G.run.2.shapes ts
    obtain ⟨a1, a2, w, t, a3, a4, c, v', a5, a6⟩ := test_went (k p hp).1 G.run.1 hb' (fun u hu => by cases hv.symm.trans hu; exact ⟨sit.1, sit.2.1⟩) e
    rw [ex]
    rintro _ ⟨⟩
    refine ⟨fun b => a1.holds (a2 b), fun _ _ a => ?_⟩
    rw [a3] at a; cases a
    exact ⟨_, _, _, _, a1.earned a4, c, a1.ran a5, a1.answered a6⟩

end

theorem histories : Histories := by
  intro _ S C O _ signs g A Φ K P Γ κ h s ran
  suffices ∃ σ, SignerIs g A Φ K s σ ∧ Behind Γ h σ ∧ ∀ p ∈ σ.pool, Kept C O Γ κ h p from
    let ⟨σ, I, B, k⟩ := this
    ⟨B.1, σ, I, fun p hp w t wait => let ⟨b, m, l₀, σ₀, a, n, ran, ans⟩ := (k p hp).2 w t wait; ⟨b, m, l₀, σ₀, a, ⟨n, ran, ans⟩, fun L l z s' hL on e => by
      obtain ⟨⟨r, σ', l'⟩, st, h1, -⟩ := ran_some (((signs g A Φ K P).2 s σ I).2.2 L l hL on .resume trivial) (a := (.Ok (some (.Send z)), s', L))
        (by simp only [Ask.run, e, bind_tc_ok]; rfl)
      rcases r with _ | x <;> simp only [Alike] at h1
      obtain ⟨⟨v, hv, acc⟩, -, rfl⟩ := (gated cshake S C O Γ κ σ l _ _ _ _ st).2.2.1 p hp w t x rfl wait rfl
      refine ⟨⟨v, hv, acc⟩, ?_, h1⟩
      rintro rfl
      obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, ps⟩ := ans
      have := I.pool
      rw [show σ.pool = some p from hp] at this
      generalize s.pool = q at this
      cases this with
      | some G => exact cleared _ _ _ _ _ _ _ _ _ _ _ _ v l G.run.2.place (by
          show g.row.core.t.val ≤ p.run.ask.set.length
          rw [G.key.2.1, G.key.1.2.2.2.2.1]; exact P.1.sizes.signers.2.1) ps acc⟩⟩
  obtain ⟨new, step⟩ := signs g A Φ K P
  induction ran with
  | new e =>
    rw [e, spec_ok] at new
    exact ⟨_, new, ⟨⟨fun _ => .nil, .nil, List.isChain_singleton _⟩, fun _ x => nomatch x⟩, fun _ x => nomatch x⟩
  | @step h s L l a r s' L' y _ hL named ok e out ih =>
    obtain ⟨σ, I, B, k⟩ := ih
    have on : σ.On κ l := by
      intro p hp same n
      have := I.pool
      rw [show σ.pool = some p from hp] at this
      generalize z : s.pool = q at this
      cases this with
      | @some x _ G =>
        have a : L.load = x.run.load := by
          have := hL.load.trans (same.trans G.run.1.numbers.1.symm)
          cases e : L.load; cases e' : x.run.load; simp_all
        have b : x.run.session ≠ none := fun c => by have := G.run.1.session; rw [c] at this; generalize p.run.session = v at this n; cases this; exact n rfl
        rw [← hL.store.numbers.1, named x z a b]; rfl
    obtain ⟨⟨y', σ', l'⟩, st, h1, h2, -⟩ := ran_some ((step s σ I).2.2 L l hL on a ok) e
    obtain rfl : y = y' := same_out out h1
    refine ⟨σ', h2, ?_⟩
    split
    · rename_i t
      cases a <;> cases y <;> first | exact t.elim | skip
      simp only [Ask.call', Signer.step] at st
      split at st <;> cases st
      refine ⟨⟨⟨fun _ => .nil, .nil, List.isChain_singleton _⟩, by rintro _ ⟨⟩; exact ⟨nofun, nofun, by simp⟩⟩, ?_⟩
      rintro _ ⟨⟩
      refine ⟨fun b => ?_, fun _ _ x => by cases x⟩
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
      split <;> trivial
    · rename_i t
      refine ⟨B.step st t ?_, kept_step P I hL on k st t fun y e => by cases a <;> cases e; exact ⟨_, rfl, ok⟩⟩
      have := I.pool
      dsimp only
      generalize s.pool = x at this; generalize σ.pool = q at this
      cases this with
      | none => simp
      | @some x p G =>
        have := G.waiting
        simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
        generalize x.waiting = W at this; generalize p.waiting = V at this
        cases this with
        | none => simp
        | @some W V a => cases W <;> cases V <;> first | exact a.elim | simp
theorem readied : Readied := by
  intro _ S C O _ signs g A Φ K P h s ran
  induction ran with
  | new e => intro _ _ _ _ _ hx; cases hx
  | @step h s L l a r s' L' y prev hL nm ok e out ih =>
    obtain ⟨-, σ, I, -⟩ := histories S C O signs g A Φ K P h s prev
    have on : σ.On (keyOf g A K) l := by
      intro p hp same n
      have := I.pool
      rw [show σ.pool = some p from hp] at this
      generalize z : s.pool = q at this
      cases this with
      | @some x _ G =>
        have a : L.load = x.run.load := by
          have := hL.load.trans (same.trans G.run.1.numbers.1.symm)
          cases e : L.load; cases e' : x.run.load; simp_all
        have b : x.run.session ≠ none := fun c => by have := G.run.1.session; rw [c] at this; generalize p.run.session = v at this n; cases this; exact n rfl
        rw [← hL.store.numbers.1, nm x z a b]; rfl
    obtain ⟨⟨y', σ', l'⟩, st, h1, -⟩ := ran_some (((signs g A Φ K P).2 s σ I).2.2 L l hL on a ok) e
    obtain rfl : y = y' := same_out out h1
    intro m u y₀ l₀ x hx
    split at hx
    · cases hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih _ _ _ _ _ hx
    obtain ⟨e1, e2, -, e4⟩ : Call.prove m u = a.call' ∧ Except.ok y₀ = y ∧ l₀ = l ∧ some x = s.pool := by simpa using hx
    obtain ⟨p, hp, b, hb, rd⟩ := ready _ _ _ _ _ _ _ _ _ _ _ _ st m u y₀ e1.symm e2.symm
    have := I.pool
    rw [show σ.pool = some p from hp, ← e4] at this
    cases this with
    | some G => exact ⟨p, G, by rw [block_named hb]; exact rd⟩

end Refine.GlazeLevers.Sign.Rules
