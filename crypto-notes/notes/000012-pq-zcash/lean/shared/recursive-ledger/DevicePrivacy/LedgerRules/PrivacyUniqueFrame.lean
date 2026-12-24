import DevicePrivacy.LedgerRules.PrivacyRigidRuns
import LedgerRules.CountFromMatching
import DevicePrivacy.LedgerRules.PrivacyStaticHalf
import DevicePrivacy.LedgerRules.PrivacyOrderOblivious
import DevicePrivacy.LedgerRules.PlainRunForms
import DevicePrivacy.LedgerRules.PrivacyDistinctNames
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! On plain runs the requests and the look fix the frame. -/
namespace DevicePrivacy.LedgerRules.Criterion.RigidEntries
open LedgerRules.ChainCircuits List
/-- a run p without a stolen disk and a run q with the same acts and inputs, whose wire order agrees with p's on terms derivable from p's seen words, have the same view under q's wire order -/
theorem det {D : Design} (wi : ∀ lt, Wire (D Term (symOps lt))) (r : Rerun D) {accts roles} (p q : Play D accts roles) (nd : noDisk p.x = true)
    (a : p.act = q.act) (n : p.ms.map Move.input = q.ms.map Move.input)
    (e : ∀ x y, Der (· ∈ (p.seen 1).words) x → Der (· ∈ (p.seen 1).words) y → q.lt x y = p.lt x y) :
    q.w.view.map (·.wire q.lt) = p.w.view.map (·.wire q.lt) := by
  obtain ⟨⟨_, _, ms, w, ok⟩, rfl, b1, _, b3, _, _, b4⟩ := r accts roles p q.lt nd q.ord fun x y u v => e x y (der_of_known u) (der_of_known v)
  have b := b1.trans a
  obtain rfl : w = q.w := TwoOrders.run_det (wi _) ms.reverse q.ms.reverse (by rw [reverse_reverse]; exact ok) (by rw [reverse_reverse]; exact q.ok)
    (by have := congrArg (reverse ·.1) b; simpa [Play.act, Play.x] using this) (by rw [map_reverse, map_reverse]; exact congrArg (reverse ·.2) b)
    (by rw [map_reverse, map_reverse]; exact congrArg reverse (b3.trans n))
  exact b4 _ q.ord
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p r : KP P two R accts roles} {Q : Term → Term → Prop}
theorem prl {l l'} : PR Q (.list l) (.list l') ↔ LR (PR Q) l l' := by
  have := pr_dl (Q := Q) (f := id) (g := id) (l := l) (l' := l'); simpa [dl] using this
theorem inp_get {j} (l : j < p.ms.length) : (p.ms.map Move.input)[j]? = some (inp p j) := by
  rw [inp, getD_eq_getElem?_getD, getElem?_eq_getElem (by simpa using l)]; rfl
theorem ent_get {j} (l : j < p.ms.length) : p.w.view[p.ms.length - 1 - j]? = some (ent p j) := by
  have := (lens (p := p)).2
  rw [ent, getD_eq_getElem?_getD, getElem?_reverse (by omega), this, getElem?_eq_getElem (by omega)]; rfl
theorem seen_iff : PR Q (p.seen 0) (r.seen 0) ↔ p.ms.length = r.ms.length ∧
    ∀ j < p.ms.length, PR Q (inp p j) (inp r j) ∧ PR Q ((ent p j).wire p.lt) ((ent r j).wire r.lt) := by
  simp only [Play.seen, pr_cons, prl, append_nil, drop_zero]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨n, h⟩ => ⟨⟨by simpa using n, fun j x y u v => ?_⟩, by simp [lens.2, n], fun j x y u v => ?_⟩⟩
  · have n : p.ms.length = r.ms.length := by simpa using a.1
    exact ⟨n, fun j l => ⟨a.2 j _ _ (inp_get l) (inp_get (n ▸ l)), b.2 _ _ _ (get_map _ (ent_get l)) (get_map _ (n ▸ ent_get (n ▸ l)))⟩⟩
  · have l : j < p.ms.length := by simpa using (List.getElem?_eq_some_iff.1 u).1
    cases u.symm.trans (inp_get l); cases v.symm.trans (inp_get (n ▸ l)); exact (h j l).1
  · have l : j < p.ms.length := by simpa [lens.2] using (List.getElem?_eq_some_iff.1 u).1
    have l' : p.ms.length - 1 - j < p.ms.length := by omega
    have a := get_map (·.wire p.lt) (ent_get l'); have b := get_map (·.wire r.lt) (ent_get (p := r) (n ▸ l'))
    rw [← n] at b; rw [show p.ms.length - 1 - (p.ms.length - 1 - j) = j by omega] at a b
    cases u.symm.trans a; cases v.symm.trans b; exact (h _ l').2
theorem fix_eq {Z} (u : BiU Z) {d d'} (h : PR (C2 Z) d d') (f : d.Cl (Fix Z)) : PR Eq d d' :=
  h.mono fun a m _ _ z => (u _ _ _ _ (f a m) z).1 rfl
theorem fix_der {Z} {A : Term → Prop} (h : ∀ a, A a → Fix Z a) {x} (d : Der A x) : Fix Z x := Cl.mono (fun a _ ⟨m, e⟩ => e ▸ h a m) d
theorem take_x {k u m v e} (a : At p k u m v e) : v.ev.reverse = p.x.take (k + 1) := by
  rw [a.ev.2.1, reverse_cons, a.ev.2.2, take_add_one, a.ev.1]; rfl
theorem unique_K (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (ow : P.own = false) {mde}
    (p r : KP P two R accts roles) (g : p.good mde inPlain = true) (rg : rigid roles p.w.ev = true) (ac : r.act = p.act)
    (e : OEq p.lt r.lt (p.seen 0) (r.seen 0)) : r.seen 0 = p.seen 0 := by
  have G := (Bool.and_eq_true_iff.1 g).2
  obtain ⟨F, S, M⟩ := forms_K hP ow g
  have T := table_design G rg hP (by rw [hv]; rfl) hl F S M
  obtain ⟨_, u, od⟩ := oeq_iff.1 e
  generalize hz : Z (p.seen 0) (r.seen 0) = Z0 at u od
  obtain ⟨n, z⟩ := seen_iff.1 ((hz ▸ oeq_pr e).mono (R' := C2 Z0) fun _ _ _ _ => .base)
  have H : ∀ k ≤ p.ms.length, ∀ j < k, (inp p j).Cl (Fix Z0) ∧ PR (C2 Z0) ((ent p j).wire p.lt) ((ent p j).wire r.lt) ∧ (ent p j).Cl (Fix Z0) := by
    intro k; induction k with
    | zero => exact fun _ => nofun
    | succ k ih =>
      intro l
      have ih := ih (by omega)
      obtain ⟨x, m, v, ev, a⟩ := at_of (p := p) (k := k) l; obtain ⟨x', m', v', ev', a'⟩ := at_of (p := r) (k := k) (n ▸ l)
      have i : ∀ j ≤ k, (inp p j).Cl (Fix Z0) := fun j h => (Nat.lt_or_eq_of_le h).elim (fun h => (ih j h).1) fun h y my =>
        fix_der (fun b mb => let ⟨j, h, q⟩ := upto_K a.pre mb; (ih j h).2.2 b q) (der_of_known (input_known a.step y (inp_at a.mv ▸ h ▸ my)))
      have d := det (fun _ => designQ_wire _ P two R) (rerun_K hP hv hl R) ⟨p.lt, p.ord, _, v, a.post⟩ ⟨r.lt, r.ord, _, v', a'.post⟩
        (all_eq_true.2 fun y my => all_eq_true.1 (plain_disk G) y (mem_of_mem_take (take_x a ▸ (show y ∈ v.ev.reverse from my))))
        (by simp only [Play.act, Play.x, take_x a, take_x a', map_take]
            exact Prod.ext (congrArg (take (k + 1) ·.1) ac.symm) (congrArg (take (k + 1) ·.2) ac.symm))
        (by simp only [map_take]
            refine List.ext_getElem? fun j => ?_
            rw [getElem?_take, getElem?_take]; split
            · rw [inp_get (by omega), inp_get (by omega), (fix_eq u (z j (by omega)).1 (i j (by omega))).eq]
            · rfl)
        fun b c s t => by
          have : ∀ y ∈ (Play.seen (⟨p.lt, p.ord, _, v, a.post⟩ : KP P two R accts roles) 1).words, Fix Z0 y := fun y my => by
            rcases mem_append.1 my with my | my <;> obtain ⟨d, md, my⟩ := words_list.1 my
            · obtain ⟨j, q⟩ := mem_iff_getElem?.1 (append_nil _ ▸ md)
              rw [map_take, getElem?_take] at q; split at q
              · cases q.symm.trans (inp_get (p := p) (j := j) (by omega)); exact i j (by omega) y my
              · cases q
            · obtain ⟨d, q, rfl⟩ := mem_map.1 md
              rw [a.view.1] at q
              obtain ⟨j, q⟩ := mem_iff_getElem?.1 (a.view.2 ▸ mem_reverse.2 q)
              rw [getElem?_take] at q; split at q
              · exact (ih j ‹_›).2.2 y (by rw [ent, getD_eq_getElem?_getD, q]; exact mem_wire.1 my)
              · cases q
          exact (od _ _ _ _ (fix_der this s) (fix_der this t)).symm
      simp only [a.view.1, a'.view.1, map_cons, cons.injEq] at d
      have w : ∀ j ≤ k, PR (C2 Z0) ((ent p j).wire p.lt) ((ent p j).wire r.lt) := fun j h =>
        (Nat.lt_or_eq_of_le h).elim (fun h => (ih j h).2.1) fun h => h ▸ d.1 ▸ (z k l).2
      refine fun j h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim (ih j) fun h => h ▸ ⟨i k (Nat.le_refl _), w k (Nat.le_refl _),
        Sx.pin ⟨G, rg, ⟨hP, hl⟩, fun j h => (ih j h).2.2, F, T, M, u, i, w⟩ a.ev.1 ?_⟩
      rintro y (rfl | ⟨_, _, _, rfl⟩)
      · have s := a.did (pl_of G)
        generalize ent p k = dd at s; generalize sk v = ss at s
        cases s; cases noteAt x (.got y); trivial; exact flat_note _
      · rw [T.credit _ _ _ _ _ a.ev.1]; trivial
  exact (seen_iff.2 ⟨n, fun j l => let h := H _ (Nat.le_refl _) j l
    ⟨fix_eq u (z j l).1 h.1, fix_eq u (z j l).2 fun a m => h.2.2 a (mem_wire.1 m)⟩⟩).eq.symm
end DevicePrivacy.LedgerRules.Criterion.RigidEntries
#print axioms LedgerRules.Criterion.RigidEntries.unique_K
