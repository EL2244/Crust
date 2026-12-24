import Model.AS.LaW3
import Model.AL.PFinish
/-! Commands keep the public facts, and what they give. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel E2E.AL E2E.SKC E2E.SKC.W
open E2E.PC (Along Seeds Wr fixCall along_fail seeds_askOut seeds_coordinator seeds_keygenPost seeds_batchPost seeds_lastEcho seeds_liftV seeds_fail seeds_first)
open E2E.PA (AtRun tieC)
open MM.Share (groups)
variable {U : Setup} {cap : Caps} {E : Env} {s : World} {h : VH} {tab : TieTab} {fr : FR} {t n : Nat} {P : Proc} {ns : Id → Nat}
  {cs : List Common}
attribute [local irreducible] readLong

theorem reply_ok (I : AL.P.Inv U E s h cap) (W : WI U s h tab fr) (t : Nat) (x : Reply) (hf : fixCall s t x = none) :
    Along (ctrl U cap E false s (.reply t x)) h (KW U tab fr) ∧ Seeds (fun _ => False) (ctrl U cap E false s (.reply t x)) := by
  simp only [ctrl]; split
  · split
    · rename_i P hP _ _ _ n ns _ hr hc
      refine ⟨fun a ha => ?_, seeds_askOut (fun _ ⟨_, e⟩ => nomatch e) fun _ => seeds_coordinator⟩
      cases a with
      | out o =>
        cases o with
        | pass => exact along_passed I W hP hr hc ha
        | _ => exact W.call nostoreL
      | _ => exact along_fail
    · rename_i P hP _ _ _ n ns cs hd hr hc
      split
      · rename_i hk
        exact ⟨along_keygenPost I W hP hr hd hc hk x (.inl rfl),
          seeds_keygenPost fun l f => by rw [fixCall_of hP hd hr hc hk l f] at hf; cases hf⟩
      · exact ⟨along_batchPost W hP ‹_› hc, seeds_batchPost⟩
      · exact ⟨along_lastEcho I W hP hr hc (.inr ‹_›), seeds_lastEcho⟩
    · exact ⟨W, trivial⟩
  · exact ⟨W, trivial⟩

theorem plain_ok (I : AL.P.Inv U E s h cap) (W : WI U s h tab fr) (q : Cmd)
    (hq : ∀ t x, q = .reply t x → fixCall s t x = none) :
    Along (ctrl U cap E false s q) h (KW U tab fr) ∧ Seeds (fun _ => False) (ctrl U cap E false s q) := by
  have sd : ∀ {s' : World}, s'.procs = s.procs → s'.runs = s.runs → s'.disk = s.disk → s'.mark = s.mark → s'.tags = s.tags →
      WI U s' h tab fr := fun a b => W.side [] (by rw [a, List.append_nil]) nofun (b ▸ List.prefix_refl _)
  cases q with
  | hash x => exact ⟨(along_liftV W _).bind fun _ _ y => y, (seeds_liftV _).bind fun _ => trivial⟩
  | okRun p a => exact ⟨sd rfl rfl rfl rfl rfl, trivial⟩
  | approve p a => simp only [ctrl]; split <;> exact ⟨sd rfl rfl rfl rfl rfl, trivial⟩
  | withdraw p a => exact ⟨sd rfl rfl rfl rfl rfl, trivial⟩
  | holds r b => exact ⟨sd rfl rfl rfl rfl rfl, trivial⟩
  | peek hd name ns i link known =>
    have go : ∀ {s' : World} {h' n}, WI U s' h' tab fr →
        Along (askOut (.peek n i link known) fun o => (.ret (.out o, s') : CP)) h' (KW U tab fr) := fun W' a _ => by
      cases a with
      | out o => exact W'.call nostoreL
      | _ => exact along_fail
    simp only [ctrl, preview]; split
    · exact ⟨W, trivial⟩
    split
    · exact ⟨go W, seeds_askOut (fun _ ⟨_, e⟩ => nomatch e) fun _ => trivial⟩
    split
    · exact ⟨along_fail, seeds_fail⟩
    · exact ⟨fun _ _ => go ((W.call nostoreL).side [] (List.append_nil _).symm nofun (List.prefix_append _ _) rfl rfl rfl),
        fun _ ⟨_, e⟩ => (nomatch e), fun _ => seeds_askOut (fun _ ⟨_, e⟩ => nomatch e) fun _ => trivial⟩
  | task p hd name =>
    simp only [ctrl]; split
    · exact ⟨W, trivial⟩
    split
    · exact ⟨W.side [_] rfl (fun _ y => by cases List.mem_singleton.1 y; rfl) (List.prefix_refl _) rfl rfl rfl, trivial⟩
    split
    · exact ⟨W.side [_] rfl (fun _ y => by cases List.mem_singleton.1 y; rfl) (List.prefix_refl _) rfl rfl rfl, trivial⟩
    · exact ⟨W, trivial⟩
  | drop t =>
    simp only [ctrl]; split
    · exact ⟨wi_dead W ‹_›, trivial⟩
    · exact ⟨W, trivial⟩
  | first t ns intact known =>
    simp only [ctrl]; split
    · split
      · exact ⟨W, trivial⟩
      · rename_i P hP hx
        have hr : P.run = none := by cases e : P.run <;> simp_all
        exact ⟨along_first W hP hr ((I.1.procs t P hP).idle hr), seeds_first⟩
    · exact ⟨W, trivial⟩
  | fin t =>
    simp only [ctrl]; split
    · split
      · refine ⟨fun a ha => ?_, seeds_askOut (fun _ ⟨_, e⟩ => nomatch e) fun _ => seeds_coordinator⟩
        cases a with
        | out o =>
          cases o with
          | pass => exact ha.elim
          | _ => exact W.call nostoreL
        | _ => exact along_fail
      · exact ⟨W, trivial⟩
    · exact ⟨W, trivial⟩
  | reply t x => exact reply_ok I W t x (hq t x rfl)
  | say t x =>
    simp only [ctrl]; split
    · split
      · split
        · exact say_ok W
        · exact ⟨W, trivial⟩
      · exact ⟨W, trivial⟩
    · exact ⟨W, trivial⟩

theorem fix_ok (I : AL.P.Inv U E s h cap) (W : WI U s h tab fr) {t x n r d} (e : fixCall s t x = some (n, r, d)) (r₀ : Rid) :
    (∃ i cs, h.Passed n i cs) ∧ s.runs[n]? = some r ∧ r.hd.kind = .keygen ∧ Seeds (· = n) (ctrl U cap E false s (.reply t x)) ∧
      Along (ctrl U cap E false s (.reply t x)) h (KW U tab (if fr n = none then upd fr n (some (r₀, d)) else fr)) := by
  obtain ⟨P, n', ns, cs, hP, hd, hr, hc, hk, l, f, y⟩ := fixCall_some e
  cases y
  have R := (I.1.procs t P hP).run n ns hr
  obtain ⟨c0, p, _⟩ := (R.2.2.2 cs hc).pass
  have c : ctrl U cap E false s (.reply t x) = keygenPost U E s t P n ns cs x := by simp only [ctrl, hP, hd, hr, hc, hk]
  rw [c]
  refine ⟨⟨_, c0, p⟩, R.1, hk, seeds_keygenPost fun _ _ => rfl,
    along_keygenPost I W hP hr hd hc hk x (.inr ⟨l, f, fun m r d y => ?_⟩)⟩
  split at y
  · by_cases z : m = n
    · subst z; rw [PA.upd_self] at y; cases y; exact .inr ⟨rfl, rfl⟩
    · rw [PA.upd_ne _ _ z] at y; exact .inl y
  · exact .inl y

theorem sum_of_late (I : AL.P.Inv U E s h cap) {n r cs} (L : Late U s h tab n r cs) (hl : 24 ≤ cs.length) {j P c}
    (hj : j ∈ (U.par r.hd).hon (U.par r.hd).S) (a : AtRun s n j P) (b : P.cs = some c) : c.getD 22 .nil = cs.getD 22 .nil := by
  obtain ⟨P', c', a', b', p⟩ := L.1 j hj
  obtain ⟨t, ns, x, y, z⟩ := a
  have := I.1.atRun_unique x y (z ▸ a')
  subst this
  rw [b] at b'; cases b'
  rw [PA.getD_prefix p (by rw [List.length_take]; omega), PA.getD_prefix (List.take_prefix 23 cs) (by rw [List.length_take]; omega)]

theorem pubL (I : AL.P.Inv U E s h cap) (W : WI U s h tab fr) : PubL U s h fr := by
  have st : ∀ {n r i p k d}, s.runs[n]? = some r → r.hd.kind = .keygen → h.Stored n i p k d → ∃ cs e, 24 ≤ cs.length ∧
      d = (cs.getD 22 .nil).sum ∧ Late U s h tab n r cs ∧ h.All (U.par r.hd) n (.tee (tieC cs)) e ∧
      SKC.W.Rows (U.par r.hd) e (tieC cs) d ∧ ∃ i P cs', AtRun s n i P ∧ P.cs = some cs' ∧ cs.take 24 <+: cs' := fun a b c => by
    obtain ⟨r', a', f⟩ := W.store _ _ _ _ _ c
    cases a.symm.trans a'
    exact f b
  have hd : ∀ {n t : Nat} {r : Rid} {P : Proc} {ns}, s.runs[n]? = some r → s.procs[t]? = some P → P.run = some (n, ns) → P.hd = r.hd := fun a b c => by
    cases Option.some.inj (((I.1.procs _ _ b).run _ _ c).1.symm.trans a); rfl
  refine ⟨fun n r d x => ?_, fun n r i p k d a b c => ?_, W.mark⟩
  · obtain ⟨r₀, a, b, i, hi, P, c, y, z, l, e⟩ := W.fix n r d x
    refine ⟨let ⟨_, ns, y1, y2, _⟩ := y; ⟨P, List.mem_of_getElem? y1, ns, c, y2, hd a y1 y2 ▸ b, z, l⟩, fun i' p k d' w => ?_⟩
    obtain ⟨cs, _, l, e', L, _⟩ := st a b w
    rw [e', ← e, sum_of_late I L l hi y z]
  · obtain ⟨cs, e', l, _, ⟨_, e, a1, a2⟩, a5, a6, j, P, cs', ⟨t, ns, y1, y2, _⟩, z, pf⟩ := st a b c
    have lt : (cs.take 24).length = 24 := by rw [List.length_take]; omega
    have eq : cs'.getD 23 .nil = cs.getD 23 .nil := by
      rw [PA.getD_prefix pf (by omega), PA.getD_prefix (List.take_prefix 24 cs) (by omega)]
    have et : tieC cs' = tieC cs := by unfold tieC; rw [eq]
    refine ⟨e, e', P, ns, cs', List.mem_of_getElem? y1, y2, hd a y1 y2, z, lt ▸ pf.length_le, a1, ?_, et ▸ a5, et ▸ a6⟩
    unfold sdAt; rw [eq, hd a y1 y2]; exact a2

section
variable (I : AL.P.Core U E s h) (w : Wr s)
include I w
theorem wrote_of_stored {n i p k d} (st : h.Stored n i p k d) : .wrote n p k ∈ s.log := by
  obtain ⟨dk, r, cs, a1, a2, a3, a4, -⟩ := I.diskFact st
  obtain ⟨n', k', m⟩ := w p dk a1
  obtain ⟨i', d', st'⟩ : ∃ i d, h.Stored n' i p k' d := I.log _ m
  obtain ⟨dk', r', cs', b1, b2, b3, b4, -⟩ := I.diskFact st'
  cases Option.some.inj (a1.symm.trans b1)
  have en := a4.symm.trans b4
  injection en with n1 n2 n3 n4
  have : r' = r := by cases r'; cases r; simp_all
  subst this
  cases (List.getElem?_inj (List.getElem?_eq_some_iff.1 a3).1 I.nodup).1 (a3.trans b3.symm)
  rw [← a2, b2]; exact m

theorem rooted : Rooted s := by
  refine ⟨fun p d hd => ?_, I.nodup, fun n k k' ⟨⟨p, a⟩, r, hr, hk⟩ ⟨⟨p', b⟩, _⟩ => ?_⟩
  · obtain ⟨m, j, d0, st⟩ := I.disk p d hd
    obtain ⟨dk, rm, _, c1, -, c2, -, -, -, role, n, r, c5, c6, root, hk, -⟩ := I.diskFact st
    cases Option.some.inj (c1.symm.trans hd)
    refine ⟨n, r, c5, c6, ?_, r, c6, hk⟩
    rcases I.root_key root rm c2 with rfl | ⟨nk, k, kh, i, p', d', st'⟩
    · exact ⟨p, wrote_of_stored I w st⟩
    · rcases role with ⟨c, -⟩ | ⟨-, -, -, c⟩
      · exact absurd c nk
      · cases Option.some.inj (c.symm.trans kh)
        exact ⟨p', wrote_of_stored I w st'⟩
  · obtain ⟨i, d, st⟩ : ∃ i d, h.Stored n i p k d := I.log _ a
    obtain ⟨i', d', st'⟩ : ∃ i d, h.Stored n i p' k' d := I.log _ b
    exact I.key_unique hr hk st st'
end

end E2E.AS
