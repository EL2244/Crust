import Model.PA.Online1
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel
open MM.Share (groups)
attribute [local irreducible] Par.cand readLong valV syms picksOf Par.kits Par.valid Par.nph withKits locked sides flatP

variable {U : Setup} {E : Env} {cap : Caps} {s : World} {h : VH} {t n u : Nat} {P : Proc} {ns : Id → Nat} {cs : List Common}
  {k : Key} {φ : Phase}

namespace Ctx
variable (c : Ctx U E cap s h t n P ns cs k u φ)
include c
local notation "RR" => U.par P.hd
local notation "aa" th => (At.mk n P.i (Par.S (U.par P.hd)) (Par.f (U.par P.hd)) (Par.C (U.par P.hd)) P.link th)

theorem each {nm th} {e : Id → Vec} {Q : Id → Prop} (own : Q P.i)
    (tg : ∀ j ∈ (RR).S, j ≠ P.i → (RR).C j = false → (⟨n, nm, j, P.i, th, e j⟩ : PTag) ∈ s.tags)
    (of : ∀ j, EntFact U E s h n ⟨P.hd, P.name, ns⟩ j P.i th (e j) nm → Q j) : ∀ j ∈ (RR).hon (RR).S, Q j := fun j m => by
  by_cases q : j = P.i
  · exact q ▸ own
  · exact of j (c.tag (tg j (mem_hon.1 m).1 q (mem_hon.1 m).2))

theorem stage0 (h0 : φ.cs.length = 0) {x : Reply} {e}
    (H : (aa (cs, some (φ.I, φ.M, φ.cs))).echo s.tags .sign φ.sent (0, 0) (· = .none) x = .ok e) :
    Safe E cap (askVec (.form n P.i (.psi φ.I φ.M)) fun v => say (setPh s t P u { φ with cs := φ.cs ++ [x.com], sent := v }
      ((aa (cs, some (φ.I, φ.M, φ.cs ++ [x.com]))).mkTags .wListed fun _ => v)) { ent := v }) h (Keeps U E cap) := by
  have all : AllBegun U s n ⟨P.hd, P.name, ns⟩ cs φ.I φ.M :=
    c.each (Q := fun j => Ev.begun n j cs φ.I φ.M ∈ s.log) c.ph.begun (echo_ok H).2.2.2.2.2 fun j f => f _ _ _ rfl
  have sh := c.ph.shape
  have code := fun a (m : a ∈ φ.I.dropLast) => (c.ph.live a (List.dropLast_subset _ m)).1 (sh.2.2.2.2.2.1 a m)
  refine safe_askVec (c.legal fun c0 p l => ⟨c.kind, sh, ?_, fun a m => ?_, fun j I' M' v f => ?_, fun a m b => (code a m).2 b⟩)
    fun v hv hs => ?_
  · rw [← nph_prefix (R := RR) c.kind p l]; exact c.phase_lt
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 m
    exact (code b hb).1
  · obtain ⟨r, cs', a, _, b⟩ := (c.inv.1.calls _ f).2
    cases Option.some.inj (a.symm.trans c.run)
    obtain ⟨P', φ', a1, _, a2, rfl, rfl⟩ := c.inv.1.log _ (b P.i c.hon)
    rcases c.other a1 a2 with rfl | o
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr o
  · have fm : VH.Formed ((.form n P.i (.psi φ.I φ.M), .vec v) :: h) n P.i (.psi φ.I φ.M) v := List.mem_cons_self
    refine c.set1 rfl rfl (by simp) hv hs (fun f => f.elim) fun g => ⟨?_, c.tags g fun j => ?_, ?_⟩
    · have f := g.phaseFact c.ph
      have l : (φ.cs ++ [x.com]).length = 1 := by simp [h0]
      exact ⟨f.begun, f.shape, f.live, f.mu, by show (φ.cs ++ [x.com]).length ≤ 3; omega,
        fun _ => fm, fun e => absurd (l.symm.trans e) (by decide), fun e => absurd (l.symm.trans e) (by decide)⟩
    · intro I M ps e1
      cases e1; exact fm
    · exact ⟨_, cs, g.run c.run, c.kind, fun i m => g.log _ (all i m)⟩

theorem stage1 (h1 : φ.cs.length = 1) {x : Reply} {e}
    (H : (aa (cs, some (φ.I, φ.M, φ.cs))).echo s.tags .wListed φ.sent (10, 0) (· = .none) x = .ok e) :
    Safe E cap ((liftV (picksOf E (E.xa k.ρ) (RR) cs P.wh φ.μ (valV (RR).S e (10, 0)).p φ.I)).bind fun o => match o with
      | none => quiet (setPh s t P u { φ with over := true } [])
      | some L => askVec (.form n P.i (.v P.st φ.I (withKits φ.I ((RR).kits cs φ.I) L))) fun v =>
        say (setPh s t P u { φ with cs := φ.cs ++ [x.com], sent := v, picks := L }
          ((aa (cs, some (φ.I, φ.M, φ.cs ++ [x.com]))).mkTags (.gv L) fun _ => v)) { ent := v }) h (Keeps U E cap) := by
  obtain ⟨_, _, _, o, fit, tg⟩ := echo_ok H
  have all : h.All (RR) n (.psi φ.I φ.M) e :=
    c.each (Q := fun j => h.Formed n j (.psi φ.I φ.M) (e j)) (o ▸ c.ph.s1 h1) tg fun j f => f _ _ _ rfl
  refine (c.inv.liftV _).bind fun oL h1' ⟨I1, x1, tr⟩ => ?_
  have c1 := c.later I1
  cases oL with
  | none => exact c1.over
  | some L =>
  obtain ⟨os, p1, p2⟩ := traced_picksOf tr
  have ln : L.length = 2 * (nonces φ.I).length := by rw [p2, flatP_len, p1.1, List.length_map]
  obtain ⟨⟨b1, _⟩, ⟨e0, b2, b3, b4⟩, _⟩ := c1.post.b18 c.kind c.len
  have eld : ldW P.hd = .load k.ρ (RR).K := by unfold ldW; rw [c.kh]; rfl
  have b2 : h1'.All (RR) n (.load k.ρ (RR).K) e0 := eld ▸ b2
  refine safe_askVec (c1.legal fun c0 p l => ⟨c.kind, ⟨_, _, b2, b3⟩, ?_⟩) fun v hv hs => ?_
  · obtain ⟨m, d, a⟩ := c1.parent
    obtain ⟨tr', m1, m2⟩ := c1.ph.mu k c.kh
    exact ⟨m, k, d, φ.M, e0, e, P.wh, _, tr', φ.μ, os, a, b2, b4, x1.all all, shortP_all c.ok fit, m1, m2,
      wFull_prefix (R := RR) c.kind p l _ _ ▸ p1, by rw [p2, kits_prefix (R := RR) c.kind p l]⟩
  · have fm : VH.Formed ((.form n P.i (.v P.st φ.I (withKits φ.I ((RR).kits cs φ.I) L)), .vec v) :: h1') n P.i
        (vW (RR) cs φ.I L) v := by
      unfold vW; rw [show stC (RR) cs = P.st from b1.symm]; exact List.mem_cons_self
    refine c1.set1 rfl rfl (by simp) hv hs (fun f => f.elim) fun g => ⟨?_, c1.tags g fun j => ?_, trivial⟩
    · have f := g.phaseFact c1.ph
      have l : (φ.cs ++ [x.com]).length = 2 := by simp [h1]
      exact ⟨f.begun, f.shape, f.live, f.mu, by show (φ.cs ++ [x.com]).length ≤ 3; omega,
        fun e => absurd (l.symm.trans e) (by decide), fun _ => ⟨ln, fm⟩, fun e => absurd (l.symm.trans e) (by decide)⟩
    · intro I M ps e1
      cases e1; exact fm

theorem stage2 (h2 : φ.cs.length = 2) {x : Reply} {e}
    (H : (aa (cs, some (φ.I, φ.M, φ.cs))).echo s.tags (.gv φ.picks) φ.sent (φ.picks.length, 0) (· = .none) x = .ok e) :
    Safe E cap (askVec (.form n P.i (.gate φ.I (lag ptP (RR).S P.i 0) ((RR).S.idxOf P.i) (RR).S.length
        ((sides ((RR).kits cs φ.I)).zip (valV (RR).S e (φ.picks.length, 0)).p))) fun v =>
      (askEncResps n P.i φ.I (locked (RR).f ((RR).S.idxOf P.i) (RR).S.length φ.I φ.picks)).bind fun l =>
        say (setPh s t P u { φ with cs := φ.cs ++ [x.com], sent := .nil } []) { sum := v, encResps := l }) h (Keeps U E cap) := by
  obtain ⟨_, _, _, o, fit, tg⟩ := echo_ok H
  obtain ⟨ln, f0⟩ := c.ph.s2 h2
  have all : h.All (RR) n (vW (RR) cs φ.I φ.picks) e :=
    c.each (Q := fun j => h.Formed n j (vW (RR) cs φ.I φ.picks) (e j)) (o ▸ f0) tg fun j f => f _ _ _ rfl
  obtain ⟨w1, w2, w3⟩ := with_len (kits_len c.ph.shape c.phase_lt) ln
  refine safe_askVec (c.legal fun c0 p l => ⟨c.kind, rfl, rfl, rfl, _, _, e, _, all, by rw [w1]; exact shortP_all c.ok fit,
    by rw [w2]⟩) fun v hv hs => ?_
  have I1 := c.inv.formed hs hv (fun f => f.elim) trivial
  have e1 := ext_cons hs
  refine (safe_askEncResps _ I1 ⟨_, _, _, _, _, List.mem_cons_self⟩ fun y m => ?_).bind fun l h2' ⟨I2, e2⟩ => ?_
  · unfold locked at m
    obtain ⟨a, b, z⟩ := w3 y.2 y.1 (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 m).1)
    exact ⟨_, _, _, a, b, e1.formed f0, z⟩
  · have c2 := c.later I2
    refine c2.set0 rfl rfl (by simp) fun g => ⟨?_, fun _ m => nomatch m⟩
    have f := g.phaseFact c2.ph
    have l : (φ.cs ++ [x.com]).length = 3 := by simp [h2]
    exact ⟨f.begun, f.shape, f.live, f.mu, by show (φ.cs ++ [x.com]).length ≤ 3; omega,
      fun e => absurd (l.symm.trans e) (by decide), fun e => absurd (l.symm.trans e) (by decide),
      fun _ => ⟨ln, _, _, _, _, _, e2.formed List.mem_cons_self⟩⟩
end Ctx

theorem safe_online (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns)) (hc : P.cs = some cs)
    {k : Key} (hk : P.key = some k) {u : Nat} {φ : Phase} (hφ : P.phases[u]? = some φ) (x) :
    Safe E cap (online U E s t P n cs k u φ x) h (Keeps U E cap) := by
  have c : Ctx U E cap s h t n P ns cs k u φ := ⟨I, hP, hr, hc, hk, hφ⟩
  unfold online
  simp only [c.at_eq]
  split
  · exact I
  split
  · exact c.over
  split
  · exact safe_onOk I hP fun e H => c.stage0 ‹_› H
  split
  · exact safe_onOk I hP fun e H => c.stage1 ‹_› H
  exact safe_onOk I hP fun e H => c.stage2 (by omega) H

theorem safe_keyed (I : Inv U E s h cap) (t u j : Nat) (x : List FP) : Safe E cap (keyed s t u j x) h (Keeps U E cap) := by
  unfold keyed
  split
  case h_2 => exact I
  rename_i P hP
  split
  case h_2 => exact I
  rename_i n ns φ hr hφ
  split
  · exact I
  rename_i hx
  obtain ⟨h3, hj⟩ := Classical.not_not.1 hx
  have F := I.1.procs t P hP
  have mem := List.mem_of_getElem? hφ
  obtain ⟨cs, hc⟩ : ∃ cs, P.cs = some cs := Option.ne_none_iff_exists'.1 fun hc => by rw [F.nophase hc] at mem; cases mem
  have p := (F.run n ns hr).2.2.2 cs hc
  have kb : P.hd.kind = .batch := (p.ph φ mem).1
  obtain ⟨_, _, _, _, kp⟩ := p.pass
  obtain ⟨_, k, _, _, kh⟩ := I.1.parent_of hP hr (by rw [kb]; decide)
    (keeps_S (par_ok F.st.head) (by rw [show (U.par P.hd).kind = .batch from kb]; decide) F.st.place.1 kp)
  have c : Ctx U E cap s h t n P ns cs k u φ := ⟨I, hP, hr, hc, F.st.key.trans kh, hφ⟩
  obtain ⟨ln, g⟩ := c.ph.s3 h3
  refine safe_askVec (c.legal fun c0 _ _ => ⟨kb, ln ▸ hj, g⟩) fun v hv hs => ?_
  have I1 := I.formed hs hv (fun f => f.elim) trivial
  split
  · exact I1
  rename_i ne
  rcases id hs with z | z
  · cases z; exact absurd rfl ne
  · cases z; exact (c.later I1).returned List.mem_cons_self

end E2E.PA
