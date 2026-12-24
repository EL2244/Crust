import Model.AS.LaW4
import Model.AL.PCorruption
/-! An adaptive corruption keeps the public facts. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel E2E.AL E2E.SKC E2E.SKC.W
open E2E.PC (Along Seeds Wr fixCall along_fail seeds_askOut seeds_coordinator seeds_keygenPost seeds_batchPost seeds_lastEcho seeds_liftV seeds_fail seeds_first)
open E2E.PA (AtRun tieC)
open MM.Share (groups)
variable {U : Setup} {cap : Caps} {E : Env} {s : World} {h : VH} {tab : TieTab} {fr : FR} {t n : Nat} {P : Proc} {ns : Id → Nat}
  {cs : List Common}
attribute [local irreducible] readLong

/-- A holder that is not corrupted has taken the Sum of round 24 only with all others that are not corrupted. -/
def Even (U : Setup) (s : World) : Prop := ∀ n i P cs, AtRun s n i P → P.hd.kind = .keygen → (U.par P.hd).C i = false → P.cs = some cs →
  23 ≤ cs.length → AL.P.Agree U s n fun c => 23 ≤ c.length ∧ (cs.getD 22 .nil).sum = (c.getD 22 .nil).sum
variable {D : Nat → Prop} {i : Fin 128} {pl : List (Nat × Id)}
theorem opens_less {F : Type} [Field F] {pt : Id → F} {f S H H' y v} (sub : ∀ j ∈ H', j ∈ H) (x : Opens pt f S H y v) : Opens pt f S H' y v :=
  let ⟨l, a, b⟩ := x; ⟨l, fun j m => a j (sub j m), b⟩
theorem late_less {r} (x : Late U s h tab n r cs) : Late (U.addOn D i) s (remark pl h) tab n r cs :=
  ⟨fun j m => x.1 j (AL.P.hon_sub _ _ j m), let ⟨e, a, b, c⟩ := x.2
    ⟨e, AL.P.all_less a, b, fun u hu => opens_less (AL.P.hon_sub _ _) (c u hu)⟩⟩
theorem good_sub (d : Nat) : ∀ j ∈ (U.addOn D i).good d, j ∈ U.good d := fun j m => by
  obtain ⟨a, b, rfl⟩ := List.mem_map.1 m
  obtain ⟨c, e⟩ := List.mem_filter.1 b
  refine List.mem_map.2 ⟨a, List.mem_filter.2 ⟨c, ?_⟩, rfl⟩
  cases z : (U.com d).cor a
  · rfl
  · rw [(cor_addOn (p := (d, a))).2 (.inl z)] at e; exact e
theorem wi_wide (I : AL.P.Inv U E s h cap) (W : WI U s h tab fr) (ev : Even U s) : WI (U.addOn D i) s (remark pl h) tab fr := by
  refine ⟨W.tags, fun t P a n ns cs b c => ?_, fun n j p k d a => ?_, fun p a => ?_, fun n r d a => ?_⟩
  · exact ⟨fun x y => late_less ((W.procs t P a n ns cs b c).1 x y), (W.procs t P a n ns cs b c).2⟩
  · obtain ⟨r, b, c⟩ := W.store n j p k d (remark_stored.1 a)
    refine ⟨r, b, fun x => ?_⟩
    obtain ⟨cs, e, b1, b2, b3, b4, b5, b6⟩ := c x
    exact ⟨cs, e, b1, b2, late_less b3, AL.P.all_less b4, fun l hl => let ⟨x, y, c1, c2, c3⟩ := b5 l hl
      ⟨x, y, opens_less (AL.P.hon_sub _ _) c1, opens_less (AL.P.hon_sub _ _) c2, c3⟩, b6⟩
  · exact let ⟨dk, b, c⟩ := W.mark p a; ⟨dk, b, fun j m => c j (good_sub _ j m)⟩
  · obtain ⟨r0, b, c, j, m, P, cs, e, f, l, z⟩ := W.fix n r d a
    have hd : P.hd = r0.hd := by
      obtain ⟨t, ns, y1, y2, _⟩ := e
      cases Option.some.inj (((I.1.procs _ _ y1).run _ _ y2).1.symm.trans b); rfl
    obtain ⟨r1, b', al⟩ := ev n j P cs e (hd ▸ c) (hd ▸ (PA.mem_hon.1 m).2) f l
    cases b.symm.trans b'
    obtain ⟨j', m'⟩ := PA.hon_exists (PA.par_ok (U := U.addOn D i) (I.1.heads r0 (List.mem_of_getElem? b)))
    obtain ⟨P', cs', e', f', l', z'⟩ := al j' (AL.P.hon_sub _ _ j' m')
    exact ⟨r0, b, c, j', m', P', cs', e', f', l', z'.symm.trans z⟩
theorem wi_corruption (I : AL.P.Inv U E s h cap) (W : WI U s h tab fr) (ev : Even U s) :
    WI (U.addOn D i) (killed U D i s) (remark pl h) tab fr := by
  have w := wi_wide (D := D) (i := i) (pl := pl) I W ev
  have g : G s (remark pl h) tab (killed U D i s) (remark pl h) tab := ⟨fun _ x => x, fun _ _ x => x, List.prefix_refl _, fun _ _ x => x,
    fun t P x => ⟨_, by rw [killed, List.getElem?_map, x]; rfl, by
      dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ x => x, fun c x => ⟨c, x, List.prefix_refl _⟩⟩⟩⟩
  refine w.step g (fun _ x => .inl x) (fun t Q x => .inr ?_) (fun _ _ _ _ _ x => .inl x) (fun _ x => .inl x) fun _ _ _ x => .inl x
  rw [killed, List.getElem?_map] at x
  obtain ⟨P, a, rfl⟩ := Option.map_eq_some_iff.1 x
  split <;> exact g.procW (w.procs t P a)

end E2E.AS
