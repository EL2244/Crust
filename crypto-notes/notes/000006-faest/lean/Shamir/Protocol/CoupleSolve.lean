import Shamir.Protocol.CoupleBasic
import Rep3.Protocol.Paths
/-! The hidden values of the wires exist and are unique. -/
namespace Faest.Shamir.Cpl
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n : Nat} {G : Committee n} {R : Full G}

theorem name_of_out {p q : Product} (e : outWire p = outWire q) : p.name = q.name := by
  unfold outWire at e; split at e <;> split at e <;> first | (cases e; rfl) | exact Wire.mask.inj e | exact Wire.result.inj e | cases e

theorem eq_of_name {ps : List Product} (nd : (ps.map (·.name)).Nodup) {p q} (hp : p ∈ ps) (hq : q ∈ ps) (e : p.name = q.name) : p = q := by
  induction ps with
  | nil => cases hp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 hp with x | hp' <;> rcases List.mem_cons.1 hq with y | hq'
    · rw [x, y]
    · exact absurd (List.mem_map.2 ⟨q, hq', by rw [← e, x]⟩) nd.1
    · exact absurd (List.mem_map.2 ⟨p, hp', by rw [e, y]⟩) nd.1
    · exact ih nd.2 hp' hq'

section
variable {inputs coins branch} (wf : WellFormed inputs coins branch) {D : Product → (Wire → K) → K}
  (hD : ∀ p ∈ products branch, ∀ h h', (∀ w, p.Uses w → h w = h' w) → D p h = D p h')
include wf hD

theorem pure_unique {h h' : Wire → K} (made : ∀ p ∈ products branch, h (outWire p) + D p h = h' (outWire p) + D p h')
    (rest : ∀ w, (∀ p ∈ products branch, w ≠ outWire p) → h w = h' w) : h = h' := by
  have one (p) (hp : p ∈ products branch) (u : ∀ w, p.Uses w → h w = h' w) : h (outWire p) = h' (outWire p) := by
    have := made p hp
    rw [hD p hp h h' u] at this
    grind
  have uses := Three.Priv.mask_induction wf (fun w => h w = h' w)
    (fun i j => rest _ fun p _ e => by unfold outWire at e; split at e <;> cases e)
    (fun j => rest _ fun p _ e => by unfold outWire at e; split at e <;> cases e)
    (fun m no => rest _ fun p hp e => by
      unfold outWire at e; split at e
      · exact no ⟨p, hp, (Wire.mask.inj e).symm, ‹_›⟩
      · cases e)
    (fun p hp u => by
      have o := one p hp u
      cases m : p.masked with
      | false => simpa [outWire, m] using o
      | true =>
        refine ⟨rest _ fun q hq e => ?_, fun _ => by simpa [outWire, m] using o⟩
        unfold outWire at e; split at e
        · cases e
        · have := eq_of_name wf.names hp hq (Wire.result.inj e)
          subst this; simp_all)
  funext w
  by_cases e : ∃ p ∈ products branch, w = outWire p
  · obtain ⟨p, hp, rfl⟩ := e
    exact one p hp (uses p hp)
  · exact rest w fun p hp x => e ⟨p, hp, x⟩

theorem pure_exists (base : Wire → K) :
    ∃ h : Wire → K, (∀ p ∈ products branch, h (outWire p) = D p h) ∧ ∀ w, (∀ p ∈ products branch, w ≠ outWire p) → h w = base w := by
  classical
  let ps := products branch
  let ext (v : Fin ps.length → K) (w : Wire) : K := if e : ∃ k : Fin ps.length, w = outWire ps[k] then v e.choose else base w
  have at_ (v) (k : Fin ps.length) : ext v (outWire ps[k]) = v k := by
    have e : ∃ k' : Fin ps.length, outWire ps[k] = outWire ps[k'] := ⟨k, rfl⟩
    simp only [ext, dite_eq_left e]
    congr 1
    have nm := name_of_out e.choose_spec
    have nd : (ps.map (·.name)).Nodup := wf.names
    have pw := List.pairwise_iff_getElem.1 (List.pairwise_map.1 nd)
    generalize e.choose = j at nm
    rcases Nat.lt_trichotomy j k with l | l | l
    · exact absurd nm.symm (pw j k j.2 k.2 l)
    · exact Fin.ext l
    · exact absurd nm (pw k j k.2 j.2 l)
  have off (v w) (no : ∀ p ∈ ps, w ≠ outWire p) : ext v w = base w := dite_eq_right fun ⟨k, e⟩ => no _ (List.getElem_mem _) e
  let T (v : Fin ps.length → K) (k : Fin ps.length) : K := v k + D ps[k] (ext v)
  have inj : ∀ v v', T v = T v' → v = v' := fun v v' e => by
    have := pure_unique wf hD (h := ext v) (h' := ext v') (fun p hp => by
      obtain ⟨k, l, rfl⟩ := List.getElem_of_mem hp
      have a := at_ v ⟨k, l⟩
      have b := at_ v' ⟨k, l⟩
      have c := congrFun e ⟨k, l⟩
      simp only [T, Fin.getElem_fin] at a b c
      rw [a, b]; exact c) fun w no => (off v w no).trans (off v' w no).symm
    funext k
    rw [← at_ v k, this, at_]
  obtain ⟨v, hv⟩ := surj_of_inj inj fun _ => 0
  refine ⟨ext v, fun p hp => ?_, off v⟩
  obtain ⟨k, l, rfl⟩ := List.getElem_of_mem hp
  have a := at_ v ⟨k, l⟩
  have c := congrFun hv ⟨k, l⟩
  simp only [T, Fin.getElem_fin] at a c
  rw [a]; grind

end

theorem products_ops (S : Settings n) (inputs before i) : (S.ops inputs before i).flatMap Op.products = i.products := by
  have r (b) (o : Op n) (h : o.products = []) : (reveal b o).flatMap Op.products = [] := by
    unfold reveal; split <;> simp only [List.flatMap_cons, List.flatMap_nil, h, List.append_nil] <;> rfl
  have c (m fresh extra) : (S.certify before m fresh extra).flatMap Op.products = [] := rfl
  have t (fresh m) : (S.stage before fresh m).flatMap Op.products = [] := by
    simp only [Settings.stage, List.flatMap_append, List.flatMap_cons, List.append_eq_nil_iff]
    refine ⟨?_, rfl, ?_⟩
    · split
      · exact c ..
      · split
        · rfl
        · exact c ..
    · split
      · exact r _ _ rfl
      · rfl
  have e (fresh : Items) : (if fresh.isEmpty then [] else S.certify before 0 fresh []).flatMap Op.products = [] := by split <;> rfl
  cases i with
  | check =>
    simp only [Settings.ops, List.flatMap_append, List.flatMap_cons, List.flatMap_assoc, t, r _ (.verify ..) rfl]
    simp [Op.products, Instr.products]
  | opening x => simp only [Settings.ops, List.flatMap_append, e, r _ (.opening ..) rfl]; rfl
  | give x => simp only [Settings.ops, List.flatMap_append, e]; rfl
  | layer ps => simp [Settings.ops, Op.products, Instr.products]
  | _ => rfl

theorem products_path (S : Settings n) (inputs branch) : (S.path inputs branch).flatMap Op.products = products branch := by
  have all (before rest) : (S.opsFrom inputs before rest).flatMap Op.products = products rest := by
    induction rest generalizing before with
    | nil => rfl
    | cons i rest ih => simp [Settings.opsFrom, products_ops, ih, products]
  simp [Settings.path, all, Op.products]

theorem lt_of_product {path : List (Op n)} {r p} (h : p ∈ (opAt path r).products) : r < path.length := by
  refine Classical.byContradiction fun l => ?_
  simp [opAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt l), Op.products] at h

theorem opAt_eq {path : List (Op n)} {r} (l : r < path.length) : opAt path r = path[r] := by simp [opAt, l]

variable {C P D}

theorem wellFormed (g : R.Good C P D) : WellFormed P.inputs P.coins (Three.follow C.listing R.out.opened) :=
  g.valid.listing.wellFormed _ (Three.Paths.follow_branch ..)

theorem mem_products (g : R.Good C P D) {p} : p ∈ products (Three.follow C.listing R.out.opened) ↔ ∃ r, p ∈ (R.op r).products := by
  rw [← products_path C.settings P.inputs, ← Choice.path, ← g.path, List.mem_flatMap]
  refine ⟨fun ⟨op, m, hp⟩ => ?_, fun ⟨r, hp⟩ => ⟨_, ?_, hp⟩⟩
  · obtain ⟨r, l, rfl⟩ := List.getElem_of_mem m
    exact ⟨r, by rwa [Full.op, opAt_eq l]⟩
  · rw [Full.op, opAt_eq (lt_of_product hp)]; exact List.getElem_mem _

theorem site_unique (g : R.Good C P D) {p r s} (hr : p ∈ (R.op r).products) (hs : p ∈ (R.op s).products) : r = s := by
  have nd := (wellFormed g).names
  rw [← products_path C.settings P.inputs, ← Choice.path, ← g.path, List.map_flatMap, List.nodup_iff_pairwise_ne, List.pairwise_flatMap] at nd
  have pw := List.pairwise_iff_getElem.1 nd.2
  have lr := lt_of_product hr
  have ls := lt_of_product hs
  rw [Full.op, opAt_eq lr] at hr
  rw [Full.op, opAt_eq ls] at hs
  rcases Nat.lt_trichotomy r s with l | l | l
  · exact absurd rfl (pw r s lr ls l _ (List.mem_map_of_mem hr) _ (List.mem_map_of_mem hs))
  · exact l
  · exact absurd rfl (pw s r ls lr l _ (List.mem_map_of_mem hs) _ (List.mem_map_of_mem hr))

theorem solveStep : SolveStep := by
  classical
  intro n G R C P D x c g
  have wf := wellFormed g
  let site (p : Product) : Nat := if e : ∃ r, p ∈ (R.op r).products then e.choose else 0
  have hs {p r} (h : p ∈ (R.op r).products) : site p = r := by
    have e : ∃ r, p ∈ (R.op r).products := ⟨r, h⟩
    simp only [site, dite_eq_left e]; exact site_unique g e.choose_spec h
  have hD : ∀ p ∈ products (Three.follow C.listing R.out.opened), ∀ h h', (∀ w, p.Uses w → h w = h' w) →
      sum (diff R h (site p) p) = sum (diff R h' (site p) p) := fun p hp h h' u => by
    obtain ⟨a, av⟩ := Three.Priv.available wf hp
    exact congrArg _ (funext (diff_congr av u _))
  refine ⟨?_, fun h h' s s' => pure_unique wf hD (fun p hp => ?_) fun w no => ?_⟩
  · obtain ⟨h, a, b⟩ := pure_exists wf hD (base x c)
    exact ⟨h, fun r p hp => by rw [a p ((mem_products g).2 ⟨r, hp⟩), hs hp], fun w no => b w fun p hp =>
      let ⟨r, hp⟩ := (mem_products g).1 hp; no r p hp⟩
  · obtain ⟨r, hp⟩ := (mem_products g).1 hp
    rw [hs hp, s.made r p hp, s'.made r p hp, K.add_self, K.add_self]
  · have no' := fun r p hp => no p ((mem_products g).2 ⟨r, hp⟩)
    rw [s.rest w no', s'.rest w no']

end Faest.Shamir.Cpl
