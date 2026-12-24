import Sylvanite.Spec.Passwords.WebCode
import Sylvanite.Proof.Impl.Pw.Faults
import Sylvanite.Proof.Impl.Pw.HardenPlays
import Sylvanite.Proof.Math.Passwords.BridgeCost
/-! The parties of hardening on a host whose generator and Argon2id may fail. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.WebPlay
open Sylvanite.Pw Sylvanite.Pw.Web
open Sylvanite.Comp hiding pure ask
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

variable {η K St SK α β ρ : Type}

theorem faulty_bind (c : Hon K St SK α) (k : α → Hon K St SK β) (f) :
    faulty (c >>= k) f = faulty c f >>= fun o => o.1.elim (pure (none, o.2)) fun a => faulty (k a) o.2 := by
  induction c generalizing f with
  | pure a => rfl
  | sample p g ih => exact congrArg (Comp.sample p) (funext fun x => ih x f)
  | query q g ih =>
    cases q
    case rand | hard =>
      show (if _ then _ else _) = (if _ then _ else _) >>= _
      split
      · rfl
      · exact congrArg (Comp.query _) (funext fun x => ih x _)
    all_goals exact congrArg (Comp.query _) (funext fun x => ih x f)

theorem faulty_quiet {c : Hon K St SK α} {z} (h : c.Cost (Price.of { rand := 1, hard := 1 }) z) (e : 0 = z) (f) :
    faulty c f = (some ·, f) <$> c := by
  induction h with
  | pure => rfl
  | sample p k m _ ih => exact congrArg (Comp.sample p) (funext fun x => ih x e)
  | query q k m _ ih =>
    cases q
    case rand | hard => simp [Price.of] at e
    all_goals exact congrArg (Comp.query _) (funext fun x => ih x (by omega))

/-- The party calls neither the generator nor Argon2id. -/
structure Quiet (p : Party K St SK α) : Prop where
  cost : p.run.Cost (Price.of { rand := 1, hard := 1 }) 0

namespace Quiet
theorem pure (a : α) : Quiet (pure a : Party K St SK α) := ⟨.pure ..⟩
theorem throw (e) : Quiet (throw e : Party K St SK α) := ⟨.pure ..⟩
theorem bind {p : Party K St SK α} {f : α → Party K St SK β} (h : Quiet p) (hf : ∀ a, Quiet (f a)) : Quiet (p >>= f) :=
  ⟨Cost.bind (n := 0) (m := 0) h.cost (by rintro (e | a); exacts [.pure .., (hf a).cost])⟩
theorem map (f : α → β) {p : Party K St SK α} (h : Quiet p) : Quiet (f <$> p) := bind_pure_comp f p ▸ h.bind fun _ => .pure _
theorem call {q : Call K St SK} (h : Price.of { rand := 1, hard := 1 } q = 0) : Quiet (Pw.call q) :=
  ⟨((Comp.Cost.ask q).mono h.le).map _⟩
theorem hash (n l f) : Quiet (Pw.hash n l f : Party K St SK _) := (call rfl).map _
theorem check (e p) : Quiet (Pw.check e p : Party K St SK _) := ⟨by cases p <;> exact .pure ..⟩
theorem need (e) (o : Option α) : Quiet (Pw.need e o : Party K St SK _) := ⟨by cases o <;> exact .pure ..⟩
theorem lift (x : Except Err α) : Quiet (Pw.lift x : Party K St SK _) := ⟨.pure ..⟩
theorem mapM {f : α → Party K St SK β} (l : List α) (h : ∀ a, Quiet (f a)) : Quiet (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure _
theorem mask (l f d) : Quiet (Pw.mask l f d : Party K St SK _) := (mapM _ fun _ => .hash ..).bind fun _ => .pure _
theorem finalize (ps b) : Quiet (Pw.finalize ps b : Party K St SK _) := by
  induction ps generalizing b with
  | nil => exact .pure _
  | cons p ps ih => unfold Pw.finalize; have := ih (b.drop p.2); repeat' first | with_reducible (first | exact .pure _ | exact .throw _ | exact .hash .. | exact .check .. | exact .need .. | exact .lift _ | exact .mask .. | refine .bind ?_ fun _ => ?_ | refine .mapM _ fun _ => ?_ | refine .map _ ?_) | ((with_reducible refine Quiet.call ?_); rfl) | assumption | split | dsimp only
theorem agree (ps b) : Quiet (Pw.agree ps b : Party K St SK _) := by
  have := finalize (K := K) (SK := SK) ps b; unfold Pw.agree; repeat' first | with_reducible (first | exact .pure _ | exact .throw _ | exact .hash .. | exact .check .. | exact .need .. | exact .lift _ | exact .mask .. | refine .bind ?_ fun _ => ?_ | refine .mapM _ fun _ => ?_ | refine .map _ ?_) | ((with_reducible refine Quiet.call ?_); rfl) | assumption | split | dsimp only
theorem start (sh w a x r n) : Quiet (Harden.start sh w a x r n : Party K St SK _) := by
  unfold Harden.start ask; repeat' first | with_reducible (first | exact .pure _ | exact .throw _ | exact .hash .. | exact .check .. | exact .need .. | exact .lift _ | exact .mask .. | refine .bind ?_ fun _ => ?_ | refine .mapM _ fun _ => ?_ | refine .map _ ?_) | ((with_reducible refine Quiet.call ?_); rfl) | assumption | split | dsimp only
theorem enrolment (sh k) : Quiet (Pw.enrolment sh k : Party K St SK _) := by unfold Pw.enrolment; repeat' first | with_reducible (first | exact .pure _ | exact .throw _ | exact .hash .. | exact .check .. | exact .need .. | exact .lift _ | exact .mask .. | refine .bind ?_ fun _ => ?_ | refine .mapM _ fun _ => ?_ | refine .map _ ?_) | ((with_reducible refine Quiet.call ?_); rfl) | assumption | split | dsimp only
theorem disclose (k c e) : Quiet (Pw.disclose k c e : Party K St SK _) := by unfold Pw.disclose; repeat' first | with_reducible (first | exact .pure _ | exact .throw _ | exact .hash .. | exact .check .. | exact .need .. | exact .lift _ | exact .mask .. | refine .bind ?_ fun _ => ?_ | refine .mapM _ fun _ => ?_ | refine .map _ ?_) | ((with_reducible refine Quiet.call ?_); rfl) | assumption | split | dsimp only
theorem verify (sh w a p r) : Quiet (Harden.verify sh w a p r : Party K St SK _) := by
  unfold Harden.verify input
  refine (hash ..).bind fun _ => .bind (by cases r; exacts [.pure _, .lift _]) fun _ => (hash ..).bind fun _ =>
    (start ..).bind fun _ => .pure _
theorem rekey (sh w o) : Quiet (Harden.rekey sh w o : Party K St SK _) :=
  (enrolment ..).bind fun _ => (need ..).bind fun _ => (start ..).bind fun _ => .pure _
end Quiet

section
variable (a : ∀ q : Call K St SK, η → q.Ans × η)

/-- The result of a party up to the first fault, with the host and the faults that remain. -/
def cut (p : Party K St SK α) (s : η × List Bool) : Option (Except Why α × η × List Bool) :=
  (exec a (faulty p.run s.2) s.1).map fun o => (o.1.1.elim (.error none) (·.mapError some), o.2, o.1.2)

@[simp] theorem cut_bind (p : Party K St SK α) (k : α → Party K St SK β) (s) : cut a (p >>= k) s =
    (cut a p s).bind fun o => match o.1 with | .ok x => cut a (k x) o.2 | .error e => some (.error e, o.2) := by
  have : (p >>= k).run = p.run >>= fun | .ok x => (k x).run | .error e => pure (.error e) := by
    exact congrArg (p.run >>= ·) (funext fun x => by cases x <;> rfl)
  simp only [cut, this, faulty_bind, exec_bind]
  rcases exec a (faulty p.run s.2) s.1 with _ | ⟨⟨_ | _ | _, _⟩, _⟩ <;> rfl

theorem cut_quiet {p : Party K St SK α} (h : Quiet p) (s) :
    cut a p s = (exec a p.run s.1).map fun o => (o.1.mapError some, o.2, s.2) := by
  rw [cut, faulty_quiet h.cost rfl, exec_map, Option.map_map]; rfl

theorem cut_rand (n s) : cut a (Pw.rand n) s = some (if s.2.headD false then (.error none, s.1, s.2.tail) else
    (.ok (a (.rand n) s.1).1, (a (.rand n) s.1).2, s.2.tail)) := by
  show Option.map _ (exec a (if _ then _ else _) _) = _
  split <;> rfl
theorem cut_hard (c x y s) : cut (α := Final.Bytes) a (call (.hard c x y)) s = some (if s.2.headD false then (.error none, s.1, s.2.tail) else
    (.ok (a (.hard c x y) s.1).1, (a (.hard c x y) s.1).2, s.2.tail)) := by
  show Option.map _ (exec a (if _ then _ else _) _) = _
  split <;> rfl
@[simp] theorem cut_pure (x : α) (s) : cut a (pure x) s = some (.ok x, s) := rfl

/-- The same answers, beside the list of faults. -/
def beside (q : Call K St SK) (s : η × List Bool) : q.Ans × η × List Bool := ((a q s.1).1, (a q s.1).2, s.2)
theorem exec_beside (p : Hon K St SK α) (s) : exec (beside a) p s = (exec a p s.1).map fun o => (o.1, o.2, s.2) := by
  induction p generalizing s with
  | pure => rfl
  | sample => rfl
  | query q k ih => exact ih _ _
end

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {I : host.Host η K St SK} (H : HostSpec I)

variable (I) in
/-- `flaky` without faults. -/
def steady : host.Host (η × List Bool) K St SK := { flaky I with
  rand h n := do let (r, h') ← I.rand h.1 n; .ok (r, h', h.2)
  hard h c s y := do let (r, h') ← I.hard h.1 c s y; .ok (r, h', h.2) }

def steady_spec : HostSpec (steady I) where
  ans := beside H.ans
  shape := H.shape
  block s h := by rw [beside, H.block]
  rand h n hn := WP.spec_bind (H.rand h.1 n hn) fun ⟨_, _⟩ ⟨v, a, b, c⟩ => (WP.spec_ok _).2 ⟨v, a, b, by rw [beside, ← c]⟩
  hard h c s y := WP.spec_bind (H.hard h.1 c s y) fun ⟨_, _⟩ ⟨v, a, b, c⟩ => (WP.spec_ok _).2 ⟨v, a, b, by rw [beside, ← c]⟩
  shapes h := H.shapes h.1
  blind h k t x := WP.spec_bind (H.blind h.1 k t x) fun ⟨_, _⟩ ⟨c, b⟩ => (WP.spec_ok _).2 ⟨by rw [beside, ← c], b⟩
  finalize h k t := WP.spec_bind (H.finalize h.1 k t) fun ⟨_, _⟩ ⟨c, b⟩ => (WP.spec_ok _).2 ⟨by rw [beside, ← c], b⟩
  evaluate h k t x := WP.spec_bind (H.evaluate h.1 k t x) fun ⟨_, _⟩ c => (WP.spec_ok _).2 (by
    simp only [WP.uncurry'_pair] at c ⊢; rw [beside, ← c])

/-- The call `x` does what `p` does up to the first fault. -/
def Cuts (x : Result (Res ρ × η × List Bool)) (s : η × List Bool) (p : Party K St SK α) (v : ρ → α)
    (ok : ρ → Prop := fun _ => True) : Prop :=
  x ⦃ r s' => cut H.ans p s = some (failV v r, s') ∧ ∀ a, r = .Ok a → ok a ⦄

theorem Cuts.quiet {x s} {p : Party K St SK α} {v : ρ → α} {ok} (q : Quiet p) (h : (steady_spec H).Does x s p v ok) :
    Cuts H x s p v ok := WP.spec_mono h fun ⟨r, s'⟩ ⟨⟨e, a, b⟩, c⟩ => by
  refine ⟨?_, c⟩
  change exec (beside H.ans) _ _ = _ at b
  rw [exec_beside] at b
  obtain ⟨o, g, ⟨⟩⟩ := Option.map_eq_some_iff.1 b
  rw [cut_quiet _ q, g, failV_of_resV a]; rfl

theorem cuts_bind {τ x s} {p : Party K St SK α} {v : ρ → α} {ok} (hx : Cuts H x s p v ok) {k : _ → Result τ} {Q : τ → Prop}
    (h₁ : ∀ a s', cut H.ans p s = some (.ok (v a), s') → ok a → k (.Ok a, s') ⦃ t => Q t ⦄)
    (h₂ : ∀ x s', cut H.ans p s = some (.error (errV x), s') → k (.Err x, s') ⦃ t => Q t ⦄) : (x >>= k) ⦃ t => Q t ⦄ := by
  refine WP.spec_bind hx ?_
  rintro ⟨_ | _, s'⟩ ⟨e, g⟩
  exacts [h₁ _ _ e (g _ rfl), h₂ _ _ e]

theorem rand_cuts (s) (n : Usize) (hn : n.val ≤ 256) :
    Cuts H ((flaky I).rand s n) s (Pw.rand n.val) bV (·.length = n.val) := by
  unfold Cuts flaky
  rw [cut_rand]
  dsimp only
  split
  · exact (WP.spec_ok _).2 ⟨rfl, nofun⟩
  · exact WP.spec_bind (H.rand s.1 n hn) fun ⟨_, _⟩ ⟨v, a, b, c⟩ => (WP.spec_ok _).2
      ⟨by rw [← c, a]; rfl, by rintro _ e; cases a.symm.trans e; exact b⟩

theorem hard_cuts (s c) (x y : Str) :
    Cuts H ((flaky I).hard s c x y) s (call (.hard (stretchV c) (sV x) (sV y))) bV (Small ·.val) := by
  unfold Cuts flaky
  rw [cut_hard]
  dsimp only
  split
  · exact (WP.spec_ok _).2 ⟨rfl, nofun⟩
  · exact WP.spec_bind (H.hard s.1 c x y) fun ⟨_, _⟩ ⟨v, a, b, c⟩ => (WP.spec_ok _).2
      ⟨by rw [← c, a]; rfl, by rintro _ e; cases a.symm.trans e; exact b⟩

@[simp] theorem cut_hash (n l fs s) : cut H.ans (Pw.hash n l fs) s = some (.ok (hashV n l fs), s) := by
  rw [cut_quiet _ (.hash ..), exec_hash]; rfl
@[simp] theorem cut_mask (l fs d s) : cut H.ans (Pw.mask l fs d) s = some (.ok (maskV l fs d), s) := by
  rw [cut_quiet _ (.mask ..), exec_mask]; rfl
omit [Hashing 𝒪] in
@[simp] theorem cut_lift (a : ∀ q : Call K St SK, η → q.Ans × η) (e : Except Err α) (s) :
    cut a (Pw.lift e) s = some (e.mapError some, s) := rfl

theorem verify_cuts {w : harden.Web K} {v} (hw : WebIs w v) (s) (account pw : Str) (record : Option Str)
    (ha : Small account.val) (hp : Small pw.val) :
    Cuts H (harden.verify (flaky I) s w account pw record) s (Harden.verify H.shape v (sV account) (sV pw) (record.map sV))
      (Prod.map bV (Prod.map waitingV id)) fun o => WaitingWf o.2.1 ∧ o.1.length < 2 ^ 23 :=
  .quiet H (.verify ..) (verify_spec (steady_spec H) hw s account pw record ha hp)

theorem rekey_cuts {w : harden.Web K} {v} (hw : WebIs w v) (s o) (ho : OpenedWf o) :
    Cuts H (harden.rekey (flaky I) s w o) s (Harden.rekey H.shape v (openedV o))
      (Prod.map bV (Prod.map waitingV bV)) fun o => WaitingWf o.2.1 ∧ o.2.2.length = 32 ∧ o.1.length < 2 ^ 23 :=
  .quiet H (.rekey ..) (rekey_spec (steady_spec H) hw s o ho)

theorem agree_cuts (s l) (b : Str) (hl : Fresh l.val) :
    Cuts H (session.agree (flaky I) s l b) s (agree (sessionsV l.val) (sV b)) bV (Small ·.val) :=
  .quiet H (.agree ..) (agree_spec (steady_spec H) s l b hl)

end Sylvanite.Impl.Pw.WebPlay
