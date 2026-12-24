import Sylvanite.Proof.Impl.Pw.PorterRules
import Sylvanite.Proof.Impl.Pw.LiveKit
/-! Every password is set under the current key and the current costs. -/
namespace Sylvanite.Pw.Rules
open Final Final.Model Harden Web Account Probe
open Sylvanite.Comp hiding pure
variable {K St SK : Type} (shape : Bytes → Option Shape)

def Blank (w : Web K) : Next St → Prop
  | .send _ (.set p ..) => p.record.kref = w.key.1 ∧ p.record.stretch = w.stretch
  | _ => True

variable {R : Bytes → Option Bytes} (w : Web K)
theorem set_blank (a pw k old) : Reads R (Account.set (St := St) (SK := SK) shape w a pw k old) (Blank w) :=
  .map (.party ((Gives.any _).bind fun _ _ => (Gives.any _).bind fun _ _ => (Gives.any _).bind fun _ _ => (Gives.any _).bind fun _ _ =>
    (Gives.start ..).bind fun _ y => .pure' (by simp [Blank, y.2.1, Web.blank])))

theorem begin_blank (v) : Reads R (Account.begin (St := St) (SK := SK) shape w v) (Blank w) := by
  cases v
  · unfold Account.begin
    dsimp only
    split_ifs
    · exact .throw' _
    refine Reads.ready.bind fun _ _ => (Reads.lookup _).bind fun _ _ => ?_
    split_ifs
    exacts [.throw' _, set_blank ..]
  all_goals
    refine (begin_reads shape w _).mono ?_
    rintro _ ⟨_, -, _, _ | _, rfl, -, -, f⟩
    exacts [trivial, f.elim]

theorem renew_blank (n) : Reads R (Account.renew (St := St) (SK := SK) shape w n) (Blank w) := Reads.ready.bind fun _ _ => by
  cases n.handle
  exacts [set_blank .., .map (.party ((Gives.any _).bind fun _ _ => (Gives.any _).bind fun _ _ =>
    (Gives.start ..).bind fun _ y => .pure' (by simp [Blank, y.2.1, Web.blank])))]

theorem run_current (s s₀ : Box K St) (c d e) {p : Web K → Act K St SK (Next St)} (k : s.keys = s₀.keys) (j : s.jobs.length = s₀.jobs.length)
    (h : ∀ w, Comp.All (fun o => ∀ a, o.1 = .ok a → Blank w a) ((p w).run { d with records := s.records, written := [], stored := false })) :
    (s.run c d p).All fun o => behind (.step c d e) s₀ o.2 = false := by
  have z : Gives (({ c with decoy := s.decoy }).web s.keys : Party K St SK _) fun w => s₀.ref c.key = some w.key.1 ∧ w.stretch = c.stretch :=
    (Gives.any _).bind fun _ _ => Gives.bind (P := fun x => s.keys[c.key]? = some x)
      (by dsimp only; cases s.keys[c.key]?; exacts [⟨.pure _ nofun⟩, .pure' rfl]) fun _ y => .pure' ⟨by rw [Box.ref, ← k, y]; rfl, rfl⟩
  refine z.run.bind ?_
  rintro (_ | w) x
  · exact .pure _ (by simp [behind, ← j])
  refine .map ((h w).mono ?_)
  rintro ⟨_ | ⟨m, _ | _⟩ | _ | _, _⟩ y <;> simp [behind, Box.after, ← j]
  have := y _ rfl
  simp [this.1, this.2, x w rfl]

theorem serve_current (s : Box K St) (c d e) :
    (serve (SK := SK) shape shipped c d e s).All fun o => behind (.step c d e) s o.2 = false := by
  rcases e with v | i | ⟨j, r⟩ | a | ⟨pk, kref⟩
  · exact run_current s s c d _ rfl rfl fun w => ((begin_blank shape w v).run _ rfl).mono fun _ => And.right
  · simp only [serve]
    cases s.renewals[i]?.join
    exacts [.pure _ (by simp [behind]), run_current _ s c d _ rfl rfl fun w => ((renew_blank shape w _).run _ rfl).mono fun _ => And.right]
  · simp only [serve]
    rcases s.jobs[j]?.join with _ | ⟨p, record, new, moves⟩ | ⟨p, k, old⟩
    · exact .pure _ (by simp [behind])
    · refine run_current _ s c d _ rfl (by simp) fun w => ((?_ : Reads _ _ (Blank w)).run _ rfl).mono fun _ => And.right
      refine (Reads.heard _).bind fun _ _ => (Reads.guarded (.any _)).bind fun _ _ => ?_
      cases record
      · exact .throw' _
      refine (Reads.lookup _).bind fun _ _ => ?_
      dsimp only
      split
      · exact .throw' _
      · exact .pure' (by cases new <;> trivial)
    · exact run_current _ s c d _ rfl (by simp) fun w => (set_runs p k old r _).mono fun _ x a e => x.1 a e ▸ trivial
  · exact .pure _ (by simp [behind])
  · exact .map (.ask fun _ => by simp [behind])

theorem current_holds {Leak} (S : Scheme Bytes H Leak) (hard) {M : Model Bytes H} {good} (hM : M.Pointwise good)
    (A : Adv M Leak Op Op.Ans Unit) : (current shape shipped).play S hard A true = 0 := by
  refine Game.never S hard hM (g := current ..) (fun _ => True) (fun _ s => (s.1.1.broken = false ∧ Inv s.1.1 s.1.2) ∧ s.2 = false)
    (fun f => under (.map (.map (.of_forall _ fun _ => ⟨⟨rfl, by simp, by simp⟩, rfl⟩)))) ?_ (fun _ _ _ h => h)
    (fun _ _ _ h => Bool.or_eq_false_iff.2 ⟨h.1.1, h.2⟩) ((Cost.zero A).mono_weight (by rintro (_ | _ | _) <;> simp))
  rintro f (⟨c, d, e⟩ | ⟨a, y⟩) ⟨⟨n, s⟩, _⟩ - ⟨⟨b, h⟩, rfl⟩
  · exact under (.map (.map (((serve_keeps shape h c d e).and (serve_current shape s c d e)).mono fun o z =>
      ⟨⟨by simp [z.1.1, show n.broken = false from b], z.1.2⟩, z.2⟩)))
  · exact ⟨⟨b, h⟩, rfl⟩

end Sylvanite.Pw.Rules

namespace Sylvanite.Impl.Pw.RulesPlay
open Sylvanite.Pw Sylvanite.Pw.Rules Final Final.Model Code
variable (X : Setting) {M : Model Final.Bytes Pw.H} (N : M.Slices)

/-- For every hash function, porter.rs sets passwords under the current key and costs only. -/
theorem current_code (hM : ∀ O, (N.slice O).Pointwise (· = O)) (A) : Never N (onCurrent X) A := fun O r hr => by
  have := ((@game_follows _ _ _ _ O (X.hs O) _ (X.spec O)).watch (w₀ := false) (alarm := id)
    (n := fun q _ s s' x => x || behind q s.2.view s'.2.view) (note := fun q _ s s' x => x || behind q s.2 s'.2)
    fun _ _ _ _ _ _ _ a b => by rw [a.2.1, b.2.1]).play (X.coins O) X.hard (N.fixed O) A
  rw [show (onCurrent X O).play (M := N.slice O) A = _ from this, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨_ | _, m, rfl⟩
  exacts [hr rfl, m (current_holds _ _ _ (hM O) _)]

/-- Neither game is ever won, so they end alike. -/
theorem current_same {good} (h : M.Pointwise good) (hM : ∀ O, (N.slice O).Pointwise (· = O)) :
    X.Same N (onCurrent X) (Rules.current X.shapes Rules.shipped) := fun A => by
  have no {q : PMF Bool} (z : q true = 0) : q = .pure false := PMF.ext fun b => by
    have := q.tsum_coe
    cases b <;> simp_all [tsum_fintype]
  have c O : (onCurrent X O).play (M := N.slice O) A = .pure (some false) := PMF.ext fun r => by
    have := ((onCurrent X O).play (M := N.slice O) A).tsum_coe
    have z := current_code X N hM A O
    rw [tsum_eq_single (some false) z] at this
    by_cases e : r = some false
    · simp [e, this]
    · simp [e, z r e]
  refine ⟨fun O b => ?_, fun O => by rw [c, no (current_holds _ _ _ (hM O) _), PMF.pure_map]⟩
  simp only [c, no (current_holds _ _ _ h _)]
  cases b <;> simp [mean]

end Sylvanite.Impl.Pw.RulesPlay
