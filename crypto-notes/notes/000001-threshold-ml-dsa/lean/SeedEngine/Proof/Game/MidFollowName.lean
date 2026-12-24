import SeedEngine.Proof.Game.MidFollowMove
import SeedEngine.Proof.Game.MidStruct
/-! A preparer takes a view: the facts on its name. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

/-- The data after the simulator has followed the view `v` and named its round, before a spoil. -/
structure Followed (m : Mid G) (Γ Γ' : Ghost G) (i : G.H) (n : ℕ) (rid : G.Dg) (B : G.Record) (T : G.Track) (v mv : G.View)
    (d : Prop) (rc : (y : G.Spot) → Option (Spot.V G y)) (lg : (y : G.Spot) → Option (G.Seen × (ℕ → G.K.Λ) × Spot.V G y))
    (e : G.Replies) (k : ℕ) : Prop where
  hrc : ∀ y b, T.record y = some b → rc y = some b
  hlg : ∀ y l, m.2.1.log rid y = some l → lg y = some l
  stays : T.doomed → d
  mine : min v.len B.req.prog.span ≤ k ∧ (¬ d → v = mv.upto v.len ∧ v.len ≤ mv.len)
  others : ∀ j n' h', Γ.hist j n' = some h' → h'.rid = rid → j ∈ h'.P.preparers →
    min h'.v.len h'.P.span ≤ k ∧ (¬ d → h'.v = mv.upto h'.v.len ∧ h'.v.len ≤ mv.len)
  stage : k ≤ B.req.prog.span ∧
    (∀ p, k < B.req.prog.round p ∨ B.req.prog.round p = 0 ∨ (B.req.prog.target p).isSome → e p = 0) ∧ (k = B.stage ∨ k ≤ v.len)
  main : mv = T.main ∨ mv = v
  calm : ¬ d → k = min mv.len B.req.prog.span ∧ (∀ p, B.req.prog.round p ≤ k → e p = B.req.prog.replies mv.seen p) ∧
    (∀ p, (lg (.prog p)).isSome → B.req.prog.Loose p ∨ B.req.prog.Opens p .covered → m.2.1.asked rid p) ∧
    (¬ B.req.prog.Sealed → ∀ p, B.req.prog.Formed p → B.req.prog.round p ≤ mv.len →
      rc (.prog p) = some (B.req.prog.replies mv.seen p))
  doom : d → (∃ j n h r, Γ'.hist j n = some h ∧ h.rid = rid ∧ j ∈ h.P.preparers ∧ r ≤ h.v.len ∧ r ≤ mv.len ∧
      h.v.upto r ≠ mv.upto r) ∨
    ∃ p, B.req.prog.Formed p ∧ B.req.prog.round p ≤ mv.len ∧ ∀ x, B.req.prog.replies mv.seen p ≠
      B.req.prog.truth (m.2.1.world rid B).toHand (B.privs x) (B.req.prog.replies mv.seen) p
  recorded : ∀ y b, rc y = some b → B.req.prog.Recorded y ∧ (Closed m Γ rid y ∨
    ∃ p, y = .prog p ∧ ¬ B.req.prog.Sealed ∧ B.req.prog.Formed p ∧ B.req.prog.round p ≤ mv.len)
  truths : T.spoil = none → ¬ B.req.prog.Sealed → ∀ p b x, rc (.prog p) = some b → ¬ B.req.prog.Loose p →
    B.req.prog.round p ≤ mv.len + 1 ∧
      b = B.req.prog.truth (m.2.1.world rid B).toHand (B.privs x) (B.req.prog.replies mv.seen) p
  settled : T.spoil = none → ¬ B.req.prog.Sealed → ∀ p b p', rc (.prog p) = some b → ¬ B.req.prog.Loose p → B.req.prog.Formed p' →
    B.req.prog.round p' < B.req.prog.round p → rc (.prog p') = some (B.req.prog.replies mv.seen p')
  logged : ∀ y l, lg y = some l → Hidden B.req.prog y ∧ (rc y).isSome
  matched : T.spoil = none → ∀ p b, B.req.prog.Matched p → rc (.prog p) = some b →
    ∃ v z, lg (.prog p) = some (v, z, b) ∧ (¬ d ∨ ¬ B.req.prog.Sealed →
      B.req.prog.before (B.req.prog.round p) (B.req.prog.replies v) =
        B.req.prog.before (B.req.prog.round p) (B.req.prog.replies mv.seen))

variable {v mv : G.View} {y : G.Entry} {d sp : Prop} {rc lg op sw} {e : G.Replies} {k : ℕ} {c : G.Copy} {T₀ : G.Track}

theorem NameOk.followed (w : NameOk X M m Γ h.rid B T) (hh : Γ.hist i n = some h) (hp : i ∈ h.P.preparers) (t : Took h v)
    (sent : h.sent = h.v.len + 1) (nf : B.first = none)
    (f : Followed m Γ (Γ.set i n (h.took v y)) i n h.rid B T v mv d rc lg e k) (hsw : sw = none → T.spoil = none)
    (spoil : match (generalizing := false) sw with
      | none => ¬ sp ∧ op = none ∧ (d → B.req.prog.Sealed)
      | some W => sp ∧ d ∧ ¬ B.req.prog.Sealed ∧ B.Joined ∧ (∃ x, W.2 = B.privs x) ∧
        ∃ a, op = some a ∧ W.1 = { handAt m.2.1 h.rid B a with las := 0 } ∧
          (M B.req.prog).rest (handAt m.2.1 h.rid B a).t = (M B.req.prog).rest (m.2.1.F.streams B.req.prog h.rid) ∧
          ∀ p, B.req.prog.Matched p → ¬ B.req.prog.Loose p →
            (M B.req.prog).piece (handAt m.2.1 h.rid B a).t p = (M B.req.prog).piece (m.2.1.F.streams B.req.prog h.rid) p) :
    NameOk X M (pending m.1 i n c T₀, m.2.1.shift h.rid (renamed B e k sp) lg op, m.2.2) (Γ.set i n (h.took v y)) h.rid
      (renamed B e k sp) (retracked T mv d k e rc sw) := by
  have lg0 : (m.2.1.shift h.rid (renamed B e k sp) lg op).log h.rid = lg := by simp [Vault.shift]
  have op0 : (m.2.1.shift h.rid (renamed B e k sp) lg op).opened h.rid = op := by simp [Vault.shift]
  have rec0 : (m.2.1.shift h.rid (renamed B e k sp) lg op).F.records h.rid = some (renamed B e k sp) := by
    simp [Vault.shift, Func.note]
  have self : ∃ j n' h', (Γ.set i n (h.took v y)).hist j n' = some h' ∧ h'.rid = h.rid ∧ j ∈ h'.P.preparers ∧ h'.v = v :=
    ⟨i, n, _, set_self .., t.rid, hp, rfl⟩
  refine { w with
    started := fun j => ⟨(w.started j).1.trans (started_took hh t).symm, (w.started j).2⟩
    stage := ⟨rfl, rfl, f.stage.1, f.stage.2.1, ?_⟩, main := ?_, calm := ?_, doom := f.doom, spoil := ?_, recorded := ?_
    truths := fun a => f.truths (hsw a), logged := ?_, matched := ?_
    first := fun g ys q => by rw [show (renamed B e k sp).first = B.first from rfl, nf] at q; cases q
    peak := fun g ys q => by rw [show (renamed B e k sp).first = B.first from rfl, nf] at q; cases q }
  · rcases f.stage.2.2 with a | a
    · refine w.stage.2.2.2.2.imp (fun b => a.trans b) fun ⟨j, n', h', q1, q2, q3, q4⟩ => ?_
      obtain ⟨h'', r1, r2, r3, -, r5, -⟩ := took_forward (y := y) hh t q1
      exact ⟨j, n', h'', r1, r2.trans q2, by rw [Past.P, r3]; exact q3, a.le.trans (q4.trans r5)⟩
    · obtain ⟨j, n', h', a1, a2, a3, a4⟩ := self
      exact .inr ⟨j, n', h', a1, a2, a3, by rw [a4]; exact a⟩
  · rcases f.main with rfl | rfl
    · refine w.main.imp_right fun ⟨j, n', h', q1, q2, q3, q4, q5⟩ => ?_
      obtain ⟨h'', r1, r2, r3, -, r5, r6⟩ := took_forward (y := y) hh t q1
      exact ⟨j, n', h'', r1, r2.trans q2, by rw [Past.P, r3]; exact q3, by rw [r6 _ q5]; exact q4, q5.trans r5⟩
    · obtain ⟨j, n', h', a1, a2, a3, a4⟩ := self
      exact .inr ⟨j, n', h', a1, a2, a3, by rw [a4]; exact (upto_len _).symm, by rw [a4]⟩
  · intro a
    have := f.calm a
    dsimp only
    rw [lg0]; exact this
  · dsimp only
    rw [op0]
    cases sw with
    | none => exact spoil
    | some W =>
      obtain ⟨a1, a2, a3, a4, a5, a, a6, a7, a8⟩ := spoil
      refine ⟨a1, a2, a3, a4, a5, a, a6, a7, ?_⟩
      simp only [worlds, if_true]
      intro B' q
      obtain rfl := Option.some.inj (rec0.symm.trans q)
      exact a8
  · exact fun z b q => (f.recorded z b q).imp_right (Or.imp_left (Closed.took hh t sent rfl))
  · dsimp only; rw [lg0]; exact f.logged
  · dsimp only; rw [lg0]; exact fun a => f.matched (hsw a)

end SeedEngine.Proof.Game
