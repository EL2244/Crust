import Refine.GlazeLasting.Proof.History.Late
import Refine.GlazeLasting.Proof.Signer.Rounds
/-! # The rules over a history of the code -/
noncomputable section
namespace Refine.GlazeLasting.Sign.Rules
open Aeneas Aeneas.Std Rust glaze_lasting Classical
open glaze_lasting.error (Abort)
open Common (Bytes)
open Fips204 (R)
open Glaze (F cshake digest pack)
open Glaze.Steering (challenge Admits)
open GlazeJoined (Setting Key Drawn Bound setting keyOf context cut zeros packF unpackF padCommit cellPad)
open Aeneas.Std.WP
open Glaze (Runs)
set_option linter.unusedSectionVars false

variable {C : Check.Fns} {O : Relation.Fns}
/-- Each block, and the verdict that waits, has its history. -/
def Kept (C : Check.Fns) (Γ : Setting) (κ : Key) (h : List Event) (p : Pool O.Part) : Prop := (∀ b, Holds C Γ κ p.run b h p.state[b]!) ∧
  ∀ b w t y, p.waiting = some (.answer b w t y) → Earned Γ κ p.run b w.tossed.isSome h w.called ∧
    ∃ k, w.Ran C Γ p.run b k h ∧ Answered C p.run b k t y h
theorem Kept.went {Γ κ h e} {p q : Pool O.Part} (k : Kept C Γ κ h p) (w : Went C Γ κ (h ++ [e]) p q) : Kept C Γ κ (h ++ [e]) q :=
  ⟨fun b => w.1.holds (w.2.2 b), fun b x t y a => 
    let ⟨a1, c, a2, m, v, l, σ, l', σ', a3, a4⟩ := k.2 b x t y (w.2.1 ▸ a)
    ⟨w.1.earned (a1.more e), c, w.1.ran (ran_more a2 e), w.1.answered ⟨m, v, l, σ, l', σ', passed_more a3 e, a4⟩⟩⟩
theorem same_out {r y y'} (a : Alike OutIs r y) (b : Alike OutIs r y') : y = y' := by
  rcases r with (_ | x) | e <;> cases y <;> cases y' <;> simp only [Alike] at a b
  · rename_i u v; cases u <;> cases v <;> first | rfl | exact a.elim | exact b.elim
  · rename_i u v
    cases x <;> cases u <;> cases v <;> first | rfl | exact a.elim | exact b.elim | skip
    · exact congrArg (Except.ok <| Out.send ·) (a.symm.trans b)
    · rename_i u v; cases u; cases v
      obtain ⟨rfl, rfl⟩ := a; obtain ⟨rfl, rfl⟩ := b; rfl
  · exact congrArg _ (a.symm.trans b)
theorem ran_some {α β : Type} {x : Result α} {t : Option β} {R} (h : Runs x t R) {a} (e : x = .ok a) : ∃ y, t = some y ∧ R a y := by
  have := h.dspec
  rwa [e, dspec_ok] at this
theorem some_ran {α β : Type} {x : Result α} {y : β} {R} (h : Runs x (some y) R) : ∃ a, R a y := by
  unfold Glaze.Runs at h
  exact let ⟨a, _, q⟩ := spec_imp_exists h; ⟨a, q⟩

section
variable [Ext] {S : Pool.Fns} [Pool.Laws S] {g A Φ K} {s : sign.Signer} {σ σ' : Signer O.Part} {L : store.Loaded} {l l' : Loaded} {h : List Event}
/-- A step of the session leaves the histories of the blocks as they are. -/
theorem Kept.moved {p} {P : Pool O.Part} (G : PoolIs O (setting g A Φ) (keyOf g A K) p P) (k : Kept C (setting g A Φ) (keyOf g A K) h P)
    (n : P.run.record = none) {ρ} (m : P.run.Keeps ρ) {W} (hW : ∀ b w t y, W ≠ some (.answer b w t y)) (e) :
    Kept C (setting g A Φ) (keyOf g A K) (h ++ [e]) { P with run := ρ, waiting := W } := by
  refine ⟨fun b => ?_, fun _ _ _ _ a => absurd a (hW _ _ _ _)⟩
  by_cases lt : b < P.state.length
  · have mem : P.state[b]! ∈ P.state := by rw [getElem!_pos P.state b lt]; exact List.getElem_mem lt
    by_cases t : P.run.toss = none
    · show Holds _ _ _ _ _ _ P.state[b]!
      rw [G.seeded t _ mem]; trivial
    · have := Prod.mk.inj (m.2.2.2.2 t)
      exact ((k.1 b).more e).early (G.ready n _ mem) ⟨m.1, this.1, (Prod.mk.inj this.2).1⟩
  · show Holds _ _ _ _ _ _ P.state[b]!
    rw [getElem!_neg P.state b lt]; trivial

theorem kept_step (P : Premises g A Φ K) (I : SignerIs O g A Φ K s σ) (hL : IsLoaded L l) (on : σ.On (keyOf g A K) l) {c r}
    (k : ∀ p ∈ σ.pool, Kept C (setting g A Φ) (keyOf g A K) h p) (st : σ.step cshake S C (setting g A Φ) (keyOf g A K) l c = some (r, σ', l'))
    (n : ¬ Event.Starts (c, r, l, s.pool)) (rd : ∀ y, c = .round y → ∃ x : Slice U8, bytes x.val = y) : ∀ p ∈ σ'.pool, Kept C (setting g A Φ) (keyOf g A K) (h ++ [(c, r, l, s.pool)]) p := by
  have cells : ∀ z f i, ∀ x ∈ (keyOf g A K).nonce z f i, x.1.cells.length = (setting g A Φ).cells := fun z f i x hx => by
    have hx : Glaze.Nonce.build (Glaze.Nonce.restOf K.tested) A 4092 z f i = some x := hx
    unfold Glaze.Nonce.build at hx
    obtain ⟨-, j, e⟩ := Glaze.retry_mem hx
    simp only [Glaze.Nonce.attempt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, -, y, -, rfl⟩ := e
    simp only [Glaze.Nonce.image, List.length_map, List.length_flatMap, Vector.length_toList, List.map_const', List.sum_replicate, smul_eq_mul]
    rfl
  have refused {e} (x : σ' = σ ∨ σ'.pool = none) : ∀ p ∈ σ'.pool, Kept C (setting g A Φ) (keyOf g A K) (h ++ [e]) p := by
    rcases x with rfl | x
    · exact fun p hp => (k p hp).went (stay (k p hp).1)
    · intro p hp; rw [x] at hp; cases hp
  have held {p} (hp : p ∈ σ.pool) (a : l.admits p.run.load p.run.ask.set = .ok ()) :
      ∃ x, s.pool = some x ∧ PoolIs O (setting g A Φ) (keyOf g A K) x p ∧ p.run.On l := by
    have := I.pool
    rw [show σ.pool = some p from hp] at this
    generalize s.pool = z at this
    cases this with
    | some G =>
      have same : l.load = p.run.load := by
        simp only [Loaded.admits, test_ok, need_ok, exists_const] at a
        exact a.1.symm
      exact ⟨_, rfl, G, same, fun n => by rw [on p hp same n, Pool.Run.party, getElem!_def, G.key.2.2.1]⟩
  have block {x f} (st : σ.onBlock l x f = some (r, σ', l')) (w : ∀ p y q xp, x = .ok () → (∀ b, Holds C (setting g A Φ) (keyOf g A K) p.run b h p.state[b]!) →
      Pool.Reads xp.run p.run → f p = some (y, q) → Went C (setting g A Φ) (keyOf g A K) (h ++ [(c, y.map .send, l, some xp)]) p q) :
      ∀ p ∈ σ'.pool, Kept C (setting g A Φ) (keyOf g A K) (h ++ [(c, r, l, s.pool)]) p := by
    rcases onBlock_cases st with ⟨-, x⟩ | ⟨p, hp, ad, -, e, y, q, a, rfl, hq⟩
    · exact refused x
    · intro p' hp'; rw [hq] at hp'; cases hp'
      obtain ⟨xp, ex, G, -⟩ := held hp ad
      rw [ex]
      exact (k p hp).went (w p y q xp e (k p hp).1 G.run.1 a)
  cases c <;> simp only [Signer.step] at st
  case start =>
    split at st <;> cases st
    · exact absurd trivial n
    · exact refused (.inl rfl)
  case round y =>
    rcases admitted_cases st with ⟨-, x⟩ | ⟨p, hp, a, w, st⟩
    · exact refused x
    split at st
    · cases st; exact refused (.inl rfl)
    rename_i rc
    have rc : p.run.record = none := by simpa using rc
    obtain ⟨x, hx, st⟩ := Option.map_eq_some_iff.1 st
    rcases x with e | ⟨next, ρ, l₁⟩
    · cases st; exact refused (.inr rfl)
    obtain ⟨x, -, G, o⟩ := held hp a
    have tn := G.turn
    rw [w] at tn
    obtain ⟨y, rfl⟩ := rd y rfl
    have := Pool.Laws.take K (keyOf g A K).nonce s.last y G.run (tn rc) hL o fun v hv => ((P.2.2 G.key.1).kappa v hv).trans (by norm_num)
    rw [I.last, show GlazeJoined.keyWith K (keyOf g A K).nonce = keyOf g A K from rfl, hx] at this
    obtain ⟨z, hz, -⟩ := some_ran this
    rcases z with ⟨_ | _, _⟩ <;> simp only [Alike] at hz
    cases next <;> cases st <;> rintro _ ⟨⟩ <;> exact (k p hp).moved G rc hz.2.2.2.1 (fun _ _ _ _ x => by cases x) _
  case resume =>
    rcases stored_cases st with ⟨-, x⟩ | ⟨p, hp, a, st⟩
    · exact refused x
    obtain ⟨x, -, G, o⟩ := held hp a
    have tn := G.turn
    dsimp only at st
    split at st
    · cases st; exact refused (.inl rfl)
    · rename_i e
      rw [e] at tn
      obtain ⟨y, hy, st⟩ := Option.map_eq_some_iff.1 st
      rcases y with y | ⟨m, ρ⟩ <;> cases st
      · exact refused (.inr rfl)
      obtain ⟨z, hz⟩ := some_ran (hy ▸ Pool.Laws.multiply G.run tn hL)
      rcases z with ⟨_ | _, _⟩ <;> simp only [Alike] at hz
      rintro _ ⟨⟩
      exact (k p hp).moved G (owes_none G.run tn) hz.2.2.1 (fun _ _ _ _ x => by cases x) _
    · split at st
      · obtain ⟨z, -, st⟩ := Option.map_eq_some_iff.1 st
        cases st
        rintro _ ⟨⟩
        exact ⟨fun b => ((k p hp).1 b).more _, nofun⟩
      · cases st; exact refused (.inr rfl)
  case «end» => cases st; exact refused (.inr rfl)
  case retire b =>
    split at st
    · rename_i p hp
      split at st <;> cases st
      · rintro _ ⟨⟩
        exact (k p hp).went ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put (k p hp).1 rfl trivial⟩
      · exact refused (.inl rfl)
    · cases st; exact refused (.inl rfl)
  case commit => exact block st fun _ _ _ _ _ ph _ => commit_went ph cells
  case reveal => exact block st fun _ _ _ _ e ph _ a => by obtain ⟨rfl, rfl⟩ := need_ok.1 e; exact reveal_went ph a
  case score => exact block st fun _ _ _ _ _ ph _ => score_went ph
  case prove => exact block st fun _ _ _ _ e ph rd => prove_went ph rd (need_ok.1 e)
  case weigh => exact block st fun _ _ _ _ _ ph rd => weigh_went ph rd
  case fix => exact block st fun _ _ _ _ e ph rd => fix_went ph rd (need_ok.1 e)
  case call => exact block st fun _ _ _ _ _ ph _ => call_went ph
  case «open» => exact block st fun _ _ _ _ _ ph rd => open_went ph rd
  case answer m =>
    rcases admitted_cases st with ⟨-, x⟩ | ⟨p, hp, ad, -, st⟩
    · exact refused x
    split at st
    · cases st; exact refused (.inl rfl)
    rename_i b hb
    obtain ⟨b', hb', ht⟩ := test_ok.1 hb
    obtain rfl : b' = b := by split at ht <;> cases ht; rfl
    obtain ⟨xp, ex, G, -⟩ := held hp ad
    obtain ⟨⟨y, q, l₁⟩, e, st⟩ := Option.map_eq_some_iff.1 st
    rcases y with x | x <;> cases st
    · exact refused (.inr rfl)
    obtain ⟨a1, a2, w, t, y, a3, a4, c, a5, a6⟩ := test_went (k p hp).1 G.run.1 hb' e
    rw [ex]
    rintro _ ⟨⟩
    refine ⟨fun b => a1.holds (a2 b), fun _ _ _ _ a => ?_⟩
    rw [a3] at a; cases a
    exact ⟨a1.earned a4, c, a1.ran a5, a1.answered a6⟩

end

theorem histories : Histories := by
  intro _ S C O _ signs g A Φ K P Γ κ h s ran
  suffices ∃ σ, SignerIs O g A Φ K s σ ∧ Behind Γ h σ ∧ ∀ p ∈ σ.pool, Kept C Γ κ h p from
    let ⟨σ, I, B, k⟩ := this
    ⟨B.1, σ, I, fun p hp b w t y wait => ⟨((k p hp).2 b w t y wait).1, ((k p hp).2 b w t y wait).2, fun L l z s' hL on e => by
      obtain ⟨⟨r, σ', l'⟩, st, h1, -⟩ := ran_some (((signs g A Φ K P).2 s σ I).2.2 L l hL on .resume trivial) (a := (.Ok (some (.Send z)), s', L))
        (by simp only [Ask.run, e, bind_tc_ok]; rfl)
      rcases r with _ | x <;> simp only [Alike] at h1
      obtain ⟨a1, -, a2, rfl⟩ := (gated cshake S C O Γ κ σ l _ _ _ _ st).2.2.2 p hp b w t y x rfl wait rfl
      exact ⟨a1, a2, h1⟩⟩⟩
  obtain ⟨new, step⟩ := signs g A Φ K P
  induction ran with
  | new e =>
    rw [e, spec_ok] at new
    exact ⟨_, new, ⟨⟨fun _ => .nil, .nil⟩, fun _ x => nomatch x⟩, fun _ x => nomatch x⟩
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
      refine ⟨⟨⟨fun _ => .nil, .nil⟩, by rintro _ ⟨⟩; exact ⟨nofun, nofun, fun _ _ _ _ x => by cases x⟩⟩, ?_⟩
      rintro _ ⟨⟩
      refine ⟨fun b => ?_, fun _ _ _ _ x => by cases x⟩
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
      split <;> trivial
    · rename_i t
      refine ⟨B.step st t fun x hx b w u v wait => ?_, kept_step P I hL on k st t fun y e => by cases a <;> cases e; exact ⟨_, rfl⟩⟩
      have := I.pool
      rw [show s.pool = some x from hx] at this
      generalize σ.pool = q at this
      cases this with
      | @some _ p G =>
        have := G.waiting
        rw [wait] at this
        generalize e : p.waiting = W at this
        cases this with
        | @some _ W a => cases W <;> first | exact a.elim | exact ⟨p, rfl, _, _, _, a.1 ▸ e⟩

end Refine.GlazeLasting.Sign.Rules
