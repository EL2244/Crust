import Rime.Estimates.Repair.Proof.KeyGeneration.ShellCalmUp
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellFourBytes
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvFacts
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainRequest
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunGo
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.On
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {r w m : ℕ}
  {S F : Kept T} {t : Right T} {p : Description G} {x : RecoveryData G}
theorem places_back (e : Ext S F) {r m} (h : mineOf r F.1 = some m) (l : m < S.1.2.past.length) : mineOf r S.1 = some m := by
  have le : S.1.2.past.length ≤ F.1.2.past.length := by
    by_contra k; obtain ⟨q, a, -⟩ := e.past F.1.2.past.length _ (List.getElem?_eq_getElem (by omega)); simp at a
  obtain ⟨n, k⟩ := Nat.exists_eq_add_of_le le
  unfold mineOf at h ⊢
  rw [k, List.range_add, List.filter_append, List.getElem?_append, List.filter_congr (q := fun m => (S.1.2.past[m]?.map (·.i)) = some G.W.h)
    fun m a => by
      obtain ⟨q, b, c, -⟩ := e.past m _ (List.getElem?_eq_getElem (List.mem_range.1 a))
      rw [b, List.getElem?_eq_getElem (List.mem_range.1 a)]; simp [c]] at h
  split_ifs at h
  · exact h
  · have := (List.mem_filter.1 (List.mem_of_getElem? h)).1; simp at this; omega
theorem nth_eq {q : Past G} (a : S.1.2.past[m]? = some q) (k) : nth S.1 m k = q.steps[k]? := by simp [nth, steps, a]
def Held' (g : (z : Ora T ⊕ Cell G) → Below T z) (S : Kept T) (p : Description G) (x : RecoveryData G) : Prop := ∀ j, Honest j →
  ∃ (m : ℕ) (q : Past G), S.1.2.past[m]? = some q ∧ q.i = j ∧ Sealed S.1 m (gidOf (plainly g) p x.view x.publicValues) x.view x.publicValues (x.certifications j).1
theorem same_one (hI : Inv g S) (hp : S.1.1.description = some p) (a : Apart mark S.2) {m m' gid V P b V' P' b'} {q q' : Past G}
    (s : Sealed S.1 m gid V P b) (s' : Sealed S.1 m' gid V' P' b') (e : S.1.2.past[m]? = some q) (e' : S.1.2.past[m']? = some q') :
    ∃ y l z, q.steps[0]? = some (y, .one l, .two z, 0) ∧ l q.i = q.one ∧ l q'.i = q'.one := by
  obtain ⟨_, k, -, _, _, _, _, _, _, _, _, _, u⟩ := hI.sealed hp s
  obtain ⟨_, k', -, _, _, _, _, _, _, _, _, _, u'⟩ := hI.sealed hp s'
  cases e.symm.trans k; cases e'.symm.trans k'
  obtain rfl := (u.same a u').1
  exact ⟨_, _, _, u.three.two.one.nth, u.three.two.one.test.1.1, u'.three.two.one.test.1.1⟩
theorem apart_sub {L L' : Seen (Below T)} (a : Apart mark L') (s : L ⊆ L') : Apart mark L := fun x h y h' => a x (s h) y (s h')
theorem all_sealed (hI : Inv g S) (hC : Corr g C' ld r S t) (hp : S.1.1.description = some p) (a : Apart mark S.2) (h : Held' g S p x) {R j₀ V P b}
    (hR : R ∈ t.1.run) (s : R.sealed j₀ = some (gidOf (plainly g) p x.view x.publicValues, V, P, b)) (j) (hj : Honest j) :
    R.sealed j = some (gidOf (plainly g) p x.view x.publicValues, x.view, x.publicValues, (x.certifications j).1) := by
  obtain ⟨_, _, _, y⟩ := hC.run R hR
  obtain ⟨h₀, s⟩ := sealed_of y s
  obtain ⟨m, q, e, rfl, s'⟩ := h j hj
  obtain ⟨q₀, e₀, k₀⟩ := Option.map_eq_some_iff.1 (y.seat j₀ h₀)
  obtain ⟨q₁, e₁, k₁⟩ := Option.map_eq_some_iff.1 (y.seat _ hj)
  obtain ⟨_, l, _, n, -, c⟩ := same_one hI hp a s s' e₀ e
  obtain rfl := (y.one j₀ _ _ _ _ h₀ ((nth_eq e₀ 0).trans n)).1
  obtain rfl := once hC.once e e₁ (by rw [← c, (Prod.mk.inj k₁).2])
  obtain ⟨_, k, -, _, _, _, _, _, _, _, _, _, u⟩ := hI.sealed hp s'
  exact (y.four _ _ _ _ _ _ _ hj ((nth_eq k 3).trans u.nth)).2.2.1
theorem run_hit (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) (hp : S.1.1.description = some p) (a : Apart mark S.2) (h : Held' g S p x)
    (hm : mineOf r S.1 = some m) {V P b} (s : Sealed S.1 m (gidOf (plainly g) p x.view x.publicValues) V P b) :
    ∃ R ∈ t.1.run, ∃ b, R.sealed G.W.h = some (gidOf (plainly g) p x.view x.publicValues, V, P, b) := by
  obtain ⟨q, k, -, _, _, _, _, _, _, _, _, _, u⟩ := hI.sealed hp s
  cases c : t.1.run with
  | none =>
    obtain ⟨j, hj, n, -⟩ := ((hC.plain c).2 m (hC.mine.1.trans hm)).2 _ _ _ ((nth_eq k 0).trans u.three.two.one.nth)
    obtain ⟨m', q', e, rfl, s'⟩ := h j hj
    obtain ⟨_, l, _, n', -, d⟩ := same_one hI hp a s s' k e
    cases n'.symm.trans u.three.two.one.nth
    exact (n (by rw [hC.firsts, d]; exact List.mem_map.2 ⟨q', List.mem_of_getElem? e, rfl⟩)).elim
  | some R =>
    obtain ⟨_, _, _, y⟩ := hC.run R c
    obtain rfl : m = R.ms G.W.h := Option.some.inj (hm.symm.trans (hC.mine.1.symm.trans y.mine))
    exact ⟨R, rfl, _, (y.four _ _ _ _ _ _ _ f.honest ((nth_eq k 3).trans u.nth)).2.2.1⟩
theorem not_cert (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) (hp : S.1.1.description = some p) (h : Held' g S p x)
    (n : ∀ R ∈ t.1.run, ∀ j V P b, R.sealed j ≠ some (gidOf (plainly g) p x.view x.publicValues, V, P, b)) :
    Later g r S fun _ _ gid => gidOf (plainly g) p x.view x.publicValues ≠ gid := by
  rintro F ms _ e hF c k d rfl
  obtain ⟨m, q, a, b, s⟩ := h _ f.honest
  obtain ⟨u, V, P, y, s'⟩ := d.2 _ f.honest
  obtain ⟨q', a', b', -, -, c', -⟩ := e.past m q a
  obtain ⟨q'', a'', b''⟩ := Option.map_eq_some_iff.1 u
  obtain ⟨_, l, _, -, v, v'⟩ := same_one hF (e.params p hp) c.1 (e.sealed s) s' a' a''
  obtain rfl := once (fine_cert c k).1 a' a'' (by rw [← v, ← v', b', b, b''])
  obtain ⟨R, hR, _, z⟩ := run_hit f hI hC hp (apart_sub c.1 e.log) h (places_back e d.1 (List.getElem?_eq_some_iff.1 a).1) s
  exact n R hR _ _ _ _ z
theorem ready_of (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) {R P y h c A} (hR : R ∈ t.1.run) (hi : Honest i)
    (hs : t.2.seen = some (c, P.rho, P.sid, A)) (e : Hop.eval (reads g i) (load (T := T) P i y).run = some h)
    (s : Shared g C' S R t.2 P.sid i h) :
    Hop.eval g (do
      let a ← got (t.2.shares i); discard (starOf t.2 i)
      let b ← up ((noise (T.tag P.sid) (T.label P.sid) i).via (serves C' 0 t.2 i a.2)); pure (T.ready i a.1 b) : Act T Bool).run =
      some true := by
  obtain ⟨k, hk, hk'⟩ := s.2.2.1
  have v := fixed_via g (noise (T.tag P.sid) (T.label P.sid) i) (serves_eq f hI hC hR hs s hk')
  rw [← via_via, noise_answer, fixed_eval g (calm_via (noise_noDraw _ _ _) (low_serves _ _ _ k)).noDraw,
    fixed_eval g (by exact fun _ => trivial)] at v
  have v := Set.singleton_injective ((PMF.support_pure _).symm.trans ((congrArg PMF.support v).trans (PMF.support_pure _)))
  have st : Hop.eval g (discard (starOf t.2 i)).run = some () :=
    (eval_optionMap g (fun _ => ()) _).trans (by rw [star_of hI hC hR hi]; rfl)
  simp only [eval_optionBind, eval_got, hk, Option.bind_some, st, eval_up, v, eval_optionPure]
  exact congrArg some (Four.loads' e).2
theorem run_claim (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) (hp : S.1.1.description = some p) (e : Ext S F) (hF : Inv g F)
    (c : Fine r F) (h : Held' g S p x) {R j₀ V P b} (hR : R ∈ t.1.run) (s : R.sealed j₀ = some (gidOf (plainly g) p x.view x.publicValues, V, P, b)) :
    run g C' ld (claim t.1 x (groupOf (plainly g) p x)).run t.2 =
      (some (some { R with named := true }), { t.2 with group := some (groupOf (plainly g) p x) }) ∧
    t.2.log = under S.1.1.log (gidOf (plainly g) p x.view x.publicValues) ∧ ∀ y ∈ t.2.group, y = groupOf (plainly g) p x := by
  have all := all_sealed hI hC hp (apart_sub c.1 e.log) h hR s
  obtain ⟨_, _, _, y⟩ := hC.run R hR
  have k := y.named
  have fl : (t.1.run.filter fun R => ∃ j, (R.sealed j).map (·.1) = some (groupOf (plainly g) p x).gid) = some R := by
    rw [Option.mem_def.1 hR, Option.filter_some_pos (by simpa using ⟨j₀, _, _, _, _, s⟩)]
  simp only [claim, fl]
  rw [run_then g C' ld (run_keep g C' ld (by exact all) _)]
  by_cases n : R.named
  · rw [if_pos n] at k
    obtain ⟨gid, V, P, k1, k2, k3⟩ := k
    obtain ⟨_, k1⟩ := k1 _ f.honest
    cases (all _ f.honest).symm.trans k1
    refine ⟨?_, k3, fun y a => Option.mem_unique a k2⟩
    rw [if_neg (not_not.2 n), show some (groupOf (plainly g) p x) = t.2.group from k2.symm]; rfl
  rw [if_neg n] at k
  have four (j) (hj : Honest j) :=
    (y.four _ _ _ _ _ _ _ hj (y.sealed _ _ _ _ _ (all j hj)).choose_spec.choose_spec.choose_spec).2
  refine ⟨?_, ?_, by simp [k.1]⟩
  · rw [if_pos n]
    refine run_then g C' ld (a := ()) ((run_call g C' ld (.name _ _) _).trans (refuse_some g C' ld hC.lost hC.won (x := .name _ _) ?_))
    obtain ⟨a1, -, -, ⟨cs, a2⟩, -⟩ := four _ f.honest
    have a3 : t.2.group = none ∧ (∀ i, Honest i → (t.2.shares i).isSome) := by
      refine ⟨k.1, fun j hj => ?_⟩
      obtain ⟨-, -, -, -, _, _, -, -, ⟨_, -, ⟨_, u, -⟩, -⟩⟩ := four j hj; rw [u]; rfl
    have a5 (j) : Hop.eval g (if Honest j then do
          let a ← got (t.2.shares j); discard (starOf t.2 j)
          let b ← up ((noise (T.tag x.publicValues.sid) (T.label x.publicValues.sid) j).via (serves C' 0 t.2 j a.2)); pure (T.ready j a.1 b)
        else pure true : Act T Bool).run = some true := by
      split_ifs with u
      · obtain ⟨-, -, -, -, h, _, -, v, v'⟩ := four j u
        exact ready_of f hI hC hR u a2 v v'
      · rfl
    have a6 : ((parties G).map fun _ => true).all id = true := by simp
    have st := settled_of hI hC hR (by rw [a2]; rfl)
    simp only [act, eval_optionMapM, a5]
    simp only [eval_optionBind, eval_got, a1, a2, Option.bind_some, eval_must, if_pos a3, st, eval_optionMapM, a5, mapM_some, a6,
      if_true, eval_optionPure]; rfl
  · rw [k.2.1]; symm
    refine List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 fun z a d => ?_)
    obtain ⟨v, a1, a2⟩ := hC.logs z a
    obtain ⟨m, a1⟩ := List.getElem?_of_mem a1
    have u := hC.signers.2 m v _ a1 (List.getElem?_eq_getElem (hC.signers.1 ▸ (List.getElem?_eq_some_iff.1 a1).1))
    generalize t.1.signers[m]'_ = z' at u
    rcases z' with _ | ⟨_, _⟩
    · obtain ⟨-, ms, gid, c'⟩ := fine_cert c (run_lt hI hC hR)
      exact u.2.2 F ms _ e hF c (run_lt hI hC hR) (cert_of y e hF c (run_lt hI hC hR) c' fun j hj => ⟨_, _, _, all j hj⟩)
        (a2.trans (of_decide_eq_true d))
    · obtain ⟨-, -, -, -, ⟨R', a, b, -, -⟩, -⟩ := u; cases Option.mem_unique a hR; exact n b
end Rime.Estimates.Repair.Still.Keygen.Shell.Pl
