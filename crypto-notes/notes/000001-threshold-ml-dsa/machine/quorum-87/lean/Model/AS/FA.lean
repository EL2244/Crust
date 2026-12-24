import Model.AS.FDefs
import Model.AB.Hist
import Model.PH.ShutA
/-! One phase number has one form v and one row. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel E2E.AL E2E.AD E2E.AD.UB E2E.AB
open E2E.PB (form_fit form_low low_of_legal form_len)
open E2E.PB.Tr (Func tab_len tab_getD ext_getD longP_true longQ_true last_mem reads_one kits_take wpub_take)
attribute [local irreducible] pickPts selOf bShare vShare phNo Par.cand wShift gPt tab

/-- Batch n with the common parts c0, the families O and K, and their secrets. -/
structure Bt (E : Env) (cap : Caps) (h : VH) (v : VSt) (n : Nat) (R : Par) (c0 : List Common) (O K : Id → Sec) (a ka : Sec) : Prop where
  hs : Hs E cap h
  fn : Func h
  par : h.pars[n]? = some R
  kb : R.kind = .batch
  fo : FitS R.f olds O a
  fk : FitS R.f olds K ka
  out : ∀ i cs, h.Passed n i cs → i ∈ R.S ∧ cs.take (R.k + 6) = c0 ∧ (∀ m, m < pv → (v.out n i).p m = (O i).p m) ∧
    (v.out n i).q = (O i).q ∧ (v.key n i).sec = K i
  form : ∀ i w u, h.Formed n i w u → u = form E (v.out n i) (v.key n i).sec w
theorem tbl_in {g : VH} {x y} (e : look g.tbl x = some y) : (.hash x, .y y) ∈ g := by
  induction g with
  | nil => cases e
  | cons z g ih =>
    obtain ⟨q, a⟩ := z
    by_cases c : ∃ x y, q = .hash x ∧ a = .y y
    · obtain ⟨x', y', rfl, rfl⟩ := c
      rw [PA.tbl_hash, look] at e
      split at e
      · rename_i z; cases e; subst z; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih e)
    · rw [PA.tbl_other c] at e; exact List.mem_cons_of_mem _ (ih e)
theorem in_olds {i : Id} (x : i.val < 128) : i ∈ olds := List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true x⟩

variable {E : Env} {cap : Caps} {h : VH} {v : VSt} {n : Nat} {R : Par} {c0 : List Common} {O K : Id → Sec} {a ka : Sec}
  (B : Bt E cap h v n R c0 O K a ka)
include B
theorem Bt.ok : R.Ok := B.hs.ok n R B.par
theorem Bt.was {i w u} (f : h.Formed n i w u) :
    ∃ g C cs, Le g h ∧ (withC R C).Ok ∧ h.Passed n i cs ∧ LegalForm E g (withC R C) n i cs w := by
  obtain ⟨g, R', R1, cs, l, e, s, ok, p, lf⟩ := B.hs.formed n i w u f
  cases e.symm.trans B.par
  obtain ⟨C, rfl⟩ := s.ex
  exact ⟨g, R'.C, cs, l, ok, p, lf⟩
theorem Bt.look {g : VH} (l : Le g h) {x y} (e : look g.tbl x = some y) : look h.tbl x = some y := B.fn _ _ (l.mem _ _ nofun (tbl_in e))
theorem Bt.entry {i w u} (f : h.Formed n i w u) (hw : w.flat) : i ∈ R.S ∧ u = E2E.form E (O i) (K i) w := by
  obtain ⟨g, C, cs, -, ok, p, lf⟩ := B.was f
  obtain ⟨m, -, o1, o2, o3⟩ := B.out i cs p
  exact ⟨m, by rw [B.form i w u f, o3]; exact form_low E _ o1 o2 w hw (low_of_legal ok lf)⟩
theorem Bt.fit {H : List Id} {w} {e : Id → Vec} (f : ∀ i ∈ H, h.Formed n i w (e i)) (hw : w.flat) (t : Nat) :
    Fit ptP R.f H (fun i => (e i).p.getD t 0) ((E2E.form E a ka w).p.getD t 0) ∧
    Fit ptQ R.f H (fun i => (e i).q.getD t 0) ((E2E.form E a ka w).q.getD t 0) :=
  have s : H ⊆ olds := fun i m => in_olds (B.ok.S_old i (B.entry (f i m) hw).1)
  have x := form_fit E B.fo B.fk w hw t
  ⟨(x.1.subset s).congr fun i m => by rw [(B.entry (f i m) hw).2], (x.2.subset s).congr fun i m => by rw [(B.entry (f i m) hw).2]⟩
theorem Bt.some {g : VH} (l : Le g h) {C ok o w} (x : Some g (withC R C) n ok o) (hw : What.flat w)
    (one : ∀ i w' u, ok w' → h.Formed n i w' u → w' = w) : o = tab o.length ((E2E.form E a ka w).p.getD · 0) := by
  obtain ⟨e, H, nd, -, len, al, ft⟩ := x
  have f : ∀ i ∈ H, h.Formed n i w (e i) := fun i m => let ⟨w', y, z⟩ := al i m; one i w' _ y (l.formed z) ▸ l.formed z
  refine ext_getD 0 (tab_len _ _).symm fun t ht => ?_
  rw [tab_getD, if_pos ht]
  exact Fit.unique (placePt_distinct (by decide) nd (.inl fun i m => B.ok.S_old i (B.entry (f i m) hw).1)) len (ft t ht) (B.fit f hw t).1
omit B in
theorem some_has {g : VH} (l : Le g h) {R' ok o} (x : Some g R' n ok o) : ∃ i w u, ok w ∧ h.Formed n i w u := by
  obtain ⟨e, H, -, -, len, al, -⟩ := x
  obtain ⟨i, m⟩ := List.exists_mem_of_length_pos (show 0 < H.length by omega)
  exact let ⟨w, y, z⟩ := al i m; ⟨i, w, _, y, l.formed z⟩

theorem Bt.vdata {i st I L u} (f : h.Formed n i (.v st I L) u) : st = (tab 3840 fun m => ka.p m - a.p m) ∧
    ∃ m k d M tr μ o j y, h.Parent n m k d ∧ h.Formed n j (.psi I M) y ∧ Skel.look h.tbl k.pk = Option.some tr ∧
      Skel.look h.tbl (bytesOf tr ++ M) = Option.some μ ∧ seedTab E h (E.xa k.ρ) μ (tab 10 ((E2E.form E a ka (.psi I M)).p.getD · 0))
        ((nonces I).map (wFull (E.xa k.ρ) R c0 (E2E.form E a ka (.load k.ρ R.K)).q)) o ∧ L = withKits I (R.kits c0 I) (flatP o) := by
  obtain ⟨g, C, cs, l, ok, p, -, ⟨ρ, e, a1, a2⟩, m, k, d, M, e0, wh, tr, μ, o, ψ, b1, b2, b3, ⟨b4, b5⟩, b6, b7, b8, b9⟩ := B.was f
  have c := (B.out i cs p).2.1
  obtain ⟨s1, s2⟩ := longP_true ok (fun t => (B.fit (fun j x => l.formed (a1 j x)) rfl t).1) a2
  obtain ⟨w1, w2⟩ := longQ_true ok (fun t => (B.fit (fun j x => l.formed (b2 j x)) rfl t).2) b3
  have ew : wh = (E2E.form E a ka (.load k.ρ R.K)).q :=
    ext_getD 0 (w1.trans (form_len E a ka (.load k.ρ R.K) nofun).2.symm) fun t ht => w2 t (w1 ▸ ht)
  have eψ := B.some l b5 (w := .psi I M) rfl fun _ _ _ x _ => x
  obtain ⟨j, _, y, rfl, fy⟩ := some_has l b5
  have e1 : wFull (E.xa k.ρ) (withC R C) cs wh = wFull (E.xa k.ρ) R c0 wh := by
    funext x z; unfold wFull; rw [← c, wpub_take]; rfl
  have e2 : (withC R C).kits cs I = R.kits c0 I := by rw [← c, kits_take]; unfold Par.kits Par.valid; rw [wc_cand]; rfl
  refine ⟨ext_getD 0 (s1.trans (tab_len _ _).symm) fun t ht => s2 t (s1 ▸ ht), m, k, d, M, tr, μ, o, j, y, l.parent b1, fy,
    B.look l b6, B.look l b7, ?_, e2 ▸ b9⟩
  rw [← b4, ← eψ, ← ew, ← e1]
  refine ⟨b8.1, fun t w c x z => ?_⟩
  obtain ⟨dd, ys, c1, c2, c3⟩ := b8.2 t w c x z
  refine ⟨dd, ys, B.look l c1, ?_, c3⟩
  rw [← c2]
  refine List.map_congr_left fun b hb => ?_
  have : Skel.look g.tbl b ∈ ys.map Option.some := c2 ▸ List.mem_map_of_mem hb
  obtain ⟨r, -, er⟩ := List.mem_map.1 this
  rw [← er, B.look l er.symm]
theorem Bt.one_v {i st I L u i' st' I' L' u'} (f : h.Formed n i (.v st I L) u) (f' : h.Formed n i' (.v st' I' L') u')
    (e : phNo I = phNo I') : st' = st ∧ I' = I ∧ L' = L := by
  obtain ⟨s1, m, k, d, M, tr, μ, o, j, y, a0, f1, a1, a2, a3, a4⟩ := B.vdata f
  obtain ⟨s2, m', k', d', M', tr', μ', o', j', y', b0, f2, b1, b2, b3, b4⟩ := B.vdata f'
  obtain ⟨_, _, _, -, -, -, -, sh, -⟩ := B.was f1
  obtain ⟨_, _, _, -, -, -, -, sh', -⟩ := B.was f2
  have lm := last_mem sh'
  rw [← e] at lm
  obtain ⟨rfl, rfl⟩ := ((B.hs.fresh n j I M y f1).1 _ _ _ _ f2).resolve_right fun c => c _ (last_mem sh) lm
  obtain ⟨-, rfl, -⟩ := B.hs.par1 _ _ _ _ _ _ _ a0 b0
  cases a1.symm.trans b1
  cases a2.symm.trans b2
  have : o = o' := List.ext_getElem (a3.1.trans b3.1.symm) fun t h1 h2 => by
    have hw := List.getElem?_eq_getElem (a3.1 ▸ h1)
    obtain ⟨x, ys, c1, c2, c3⟩ := a3.2 t _ _ hw (List.getElem?_eq_getElem h1)
    obtain ⟨x', ys', d1, d2, d3⟩ := b3.2 t _ _ hw (List.getElem?_eq_getElem h2)
    cases c1.symm.trans d1
    cases reads_one (fun _ _ _ p q => Option.some.inj (p.symm.trans q)) _ _ _ c2 d2
    exact Option.some.inj (c3.symm.trans d3)
  exact ⟨s2.trans s1.symm, rfl, by rw [b4, a4, this]⟩
theorem Bt.rdata {i G I L u} (f : h.Formed n i (.row G I L) u) : ∃ j st L0 y, h.Formed n j (.v st I L0) y ∧
    L = (sides (R.kits c0 I)).zip (tab (2 * (nonces I).length) ((E2E.form E a ka (.v st I L0)).p.getD · 0)) := by
  obtain ⟨g, C, cs, l, ok, p, -, -, vs, b1, b2, b3⟩ := B.was f
  obtain ⟨j, _, y, ⟨st, L0, rfl⟩, fy⟩ := some_has l b2
  have e := B.some l b2 (w := .v st I L0) rfl fun _ _ _ ⟨_, _, x⟩ z => by
    subst x; obtain ⟨rfl, -, rfl⟩ := B.one_v fy z rfl; rfl
  refine ⟨j, st, L0, y, fy, ?_⟩
  rw [← b1, ← e, b3, ← (B.out i cs p).2.1, kits_take]
  unfold Par.kits Par.valid; rw [wc_cand]; rfl
theorem Bt.one_row {i G I L u i' G' I' L' u'} (f : h.Formed n i (.row G I L) u) (f' : h.Formed n i' (.row G' I' L') u')
    (e : phNo I = phNo I') : I' = I ∧ L' = L := by
  obtain ⟨_, _, _, _, a1, a2⟩ := B.rdata f
  obtain ⟨_, _, _, _, b1, b2⟩ := B.rdata f'
  obtain ⟨rfl, rfl, rfl⟩ := B.one_v a1 b1 e
  exact ⟨rfl, b2.trans a2.symm⟩

end E2E.AS
