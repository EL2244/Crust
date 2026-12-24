import Common.Hops.Proof.LawComp
import Rime.Estimates.Proof.Bound.SmallIdleKey
import Rime.Estimates.Repair.Proof.Statement.Small
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Bound.Idle
open Rime.Estimates.Bound Rime.Estimates.Bound.Idle
variable [Caps]
open Classical Function Shared.Games Common Rime.Estimates.Repair.Keygen
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (r : ℕ) (f : Forgery G)
export Rime.Estimates.Bound.Idle (None)
def Hosts (x : Still.Keygen.Op T) : Prop := ∃ i, x = .own i .host
export Rime.Estimates.Bound.Idle (only_ret)
theorem still_quiet (i) : Only (fun _ => False) Any ((Moves.toStill T).run (fun _ => .ret f) i) :=
  run_quiet (Moves.toStill T) Any i trivial (only_ret f) fun _ _ _ _ => trivial
theorem upper_only {B : Still.Attacker T} (b : ∀ j, Only (fun _ => False) Any (B j)) (i) :
    Only Hosts (· = none) ((Still.Keygen.upper C' ld T r).run B i) := by
  refine run_quiet (Still.Keygen.upper C' ld T r) (fun s : Still.Keygen.Up T => s.params = none) i ?_ b fun a s _ k => ?_
  · refine Only.via (S := Hosts) ((only_each fun j => ?_).bind fun _ _ => rfl) fun _ h => only_call h
    split_ifs
    · exact ⟨⟨j, rfl⟩, fun _ => trivial⟩
    · trivial
  · show Only _ _ (Still.Keygen.alone (OptionT.run (OptionT.mk (pure s.params) >>= _)))
    rw [k]; exact rfl
theorem bottom_only {B : Still.Keygen.Caller T} (b : ∀ i, Only Hosts (· = none) (B i)) (i) :
    Only None (· = ([], [], [], [])) ((Still.Keygen.bottom T C' ld).run B i) := by
  refine run_only _ Any i ((only_sample _).map fun _ _ => trivial) b ?_ fun a s e _ => by subst e; exact rfl
  rintro _ s ⟨j, rfl⟩ -
  exact (only_side _).map fun _ _ => trivial
theorem host_zero (i) : euf G.W.identity ((toSigner G.W.identity i).run ((Repair.Keygen.Shell.toEuf T).run fun _ => .ret f)) = 0 := by
  rw [Repair.Keygen.Shell.toEuf, composes]
  refine euf_zero fun vk => run_quiet (P := (· = none)) _ Any vk ((only_sample _).map fun _ _ => trivial) (fun j => ?_)
    fun a s e _ => by subst e; exact rfl
  refine run_quiet (Still.Keygen.Shell.toEuf T) (fun s : Still.Keygen.Shell.Now T => s.1.description = none ∧ s.2.forged = none) j
    ⟨rfl, rfl⟩ (still_quiet f) fun a s _ k => ?_
  show Only _ _ (Still.Keygen.Shell.low (Still.Keygen.Shell.found a s))
  unfold Still.Keygen.Shell.found; rw [k.1, k.2]; exact rfl
theorem kem_zero (c j i) : cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((Still.Keygen.toKem T c C' ld).run
    ((Repair.Keygen.upper C' ld T r).run fun _ => .ret f))) = 0 := by
  rw [Repair.Keygen.upper, composes]
  refine cca_zero fun y => run_quiet (P := Any) (toPair G.W.kem (G.n ^ 2) j i) (·.2.2.2.2 = false) y ((only_sample _).map fun _ _ => rfl) (fun u => ?_)
    fun a s _ k => by show (a && s.2.2.2.2) = false; rw [k, Bool.and_false]
  refine run_only _ Any u (only_side _) (upper_only C' ld r (still_quiet f)) ?_ fun _ _ _ _ => only_side _
  rintro _ s ⟨j, rfl⟩ -
  exact Only.via (S := Idle.Below None) (only_side _) fun
    | .inl _, h => h.elim
    | .inr _, _ => only_call trivial
theorem prf_zero' (c i) : prf G.W.prf ((toKey G.W.prf i).run ((Still.Keygen.toPrf T c C' ld).run
    ((Repair.Keygen.upper C' ld T r).run fun _ => .ret f)) ()) = 0 := by
  rw [Repair.Keygen.upper, composes]
  refine prf_zero (run_quiet (P := (· = false)) _ Any () ((only_sample _).map fun _ _ => trivial) (fun u => ?_) fun a s e _ => e)
  refine run_only (Still.Keygen.toPrf T c C' ld) (fun s : Still.Keygen.Box' T => s.won = false) u
    (Only.side (S₀ := Any) ((only_sample _).bind fun _ _ => rfl)) (upper_only C' ld r (still_quiet f)) ?_ fun a s e k => ?_
  · rintro _ s ⟨j, rfl⟩ k
    show Only _ _ ((Still.Keygen.refuse C' ld 10 s (.own j .host)).via Still.Keygen.toRandom)
    unfold Still.Keygen.refuse
    split_ifs
    · exact k
    · exact ⟨trivial, fun _ => k⟩
  · subst e
    refine Only.side (S₀ := Any) ?_
    unfold Still.Keygen.boxLast
    rw [if_neg (by simp [k])]
    split_ifs <;> exact rfl
theorem msis_zero' {B} (b : ∀ i, Only None (· = ([], [], [], [])) (B i)) : Strong.msis ((Sess.toMsis T C').run B) = 0 := by
  refine msis_zero fun A => run_quiet _ Any A ((only_sample _).bind fun _ _ => (only_sample _).bind fun _ _ => trivial)
    b fun a s e _ => ?_
  subst e
  show (_ - _, -s.A.app (_ - _)) = 0
  have z : s.A.app 0 = 0 := by
    funext p; simp [Mat.app, ringMul]
  rw [sub_self, z, neg_zero]; rfl
theorem lasting_quiet (c) (i) : Only (fun _ => False) Any ((Moves.toLasting T c).run (fun _ => .ret f) i) := by
  rw [Moves.toLasting, composes]
  refine run_quiet (Moves.openedL T c) Any i ?_ (fun j => run_quiet (Moves.lastMoves T) (P'' := Any) Any j trivial (only_ret f)
    fun _ _ _ _ => trivial) fun _ _ _ _ => ?_
  · exact (only_all _).via fun | .inl e, _ => e.elim | .inr _, _ => only_call trivial
  · exact (only_all _).via fun | .inl e, _ => e.elim | .inr _, _ => only_call trivial
theorem slip_zero {K : Kem} {S : Dig → Closed (List K.CT)}
    (hK : ∀ x m, K.dec (K.gen x).2 (K.enc (K.gen x).1 m).1 = (K.enc (K.gen x).1 m).2) (h : ∀ x, Only Any (· = []) (S x)) :
    slip K S = 0 :=
  odds_zero ((only_sample _).bind fun x _ => (h x).bind fun l e => (only_sample _).bind fun m _ => by
    show decide _ = false; subst e; simp [hK])
theorem last_zero (c) (i j : ℕ) :
    cca G.W.kem ((toLast G.W.kem _ _ Caps.keys Caps.perKey i j).run ((Moves.toLasting T c).run fun _ => .ret f)) = 0 :=
  cca_zero fun y => (run_quiet (toLast G.W.kem _ _ Caps.keys Caps.perKey i j) (·.2.2.1 = false) y rfl (lasting_quiet f c)
    fun a s _ k => by show (a && s.2.2.1 && !s.2.2.2) = false; rw [k, Bool.and_false, Bool.false_and]).mono
    (fun _ (e : False) => e.elim) fun _ e => e
theorem slip_none (hK : ∀ x m, G.W.kem.dec (G.W.kem.gen x).2 (G.W.kem.enc (G.W.kem.gen x).1 m).1 = (G.W.kem.enc (G.W.kem.gen x).1 m).2)
    (c) (i j : ℕ) : slip G.W.kem ((toSlip G.W.kem _ _ Caps.keys Caps.perKey i j).run ((Moves.toLasting T c).run fun _ => .ret f)) = 0 :=
  slip_zero hK fun x => (run_quiet (toSlip G.W.kem _ _ Caps.keys Caps.perKey i j) (P'' := (· = [])) (·.2.2 = []) x rfl (lasting_quiet f c)
    fun _ s _ k => k).mono (fun _ (e : False) => e.elim) fun _ e => e
structure Quiet (p : Route) : Prop where
  euf : ∀ G (T : Signer G), p.S.toEuf T = Repair.Keygen.Shell.toEuf T
  kem : ∀ G (T : Signer G) c C' ld, p.S.toKem T c C' ld = Still.Keygen.toKem T c C' ld
  prf : ∀ G (T : Signer G) c C' ld, p.S.toPrf T c C' ld = Still.Keygen.toPrf T c C' ld
  last : ∀ G (T : Signer G) c, p.S.toLasting T c = Moves.toLasting T c
  bottom : ∀ G (T : Signer G) C' ld (B : Still.Keygen.Caller T), (∀ i, Only Hosts (· = none) (B i)) →
    ∀ i, Only None (· = ([], [], [], [])) ((p.S.bottom T C' ld).run B i)
theorem quiet_tested : Quiet tested :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ C' ld _ b => bottom_only C' ld b⟩
theorem dealt_only {p : Route} (q : Quiet p) (i) :
    Only None (· = ([], [], [], [])) ((p.S.toDealt T C' ld r).run (fun _ => .ret f) i) := by
  rw [Repair.Keygen.Solvers.toDealt, composes, Still.Keygen.Solvers.toDealt, composes]
  exact q.bottom G T C' ld _ (upper_only C' ld r (still_quiet f)) i
theorem hardKey {p : Route} (q : Quiet p)
    (hK : ∀ x m, G.W.kem.dec (G.W.kem.gen x).2 (G.W.kem.enc (G.W.kem.gen x).1 m).1 = (G.W.kem.enc (G.W.kem.gen x).1 m).2) (c) :
    HardKey p T c C' ld (fun _ => .ret f) 0 0 :=
  ⟨fun i => by rw [q.euf]; exact (host_zero f i).le,
    fun i j => by rw [q.last]; exact ⟨(last_zero f c i j).le, (slip_none f hK c i j).le⟩,
    fun r _ => ⟨fun j i => by rw [q.kem]; exact (kem_zero C' ld r f c j i).le,
      fun i => by rw [q.prf]; exact (prf_zero' C' ld r f c i).le, fun _ => (msis_zero' C' (dealt_only C' ld r f q)).le⟩⟩
export Rime.Estimates.Bound.Idle (hardBox)
end Rime.Estimates.Repair.Bound.Idle
