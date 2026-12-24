import Model.AL.PMono
namespace E2E.AL.P
open Lean.Grind MM Fields Classical Skel E2E.PA
attribute [local irreducible] Par.cand readLong syms picksOf Par.kits Par.valid Par.nph withKits sides flatP

variable {U : Setup} {E : Env} {cap : Caps} {s : World} {h : VH} {t n : Nat} {P : Proc} {ns : Id → Nat} {cs : List Common} {k : Key}

/-- Entries that fit, more than f of them said, give the values of Legal. -/
theorem some_of_seen (I : Core U E s h) {R : Par} (ok : R.Ok) {p e len} (x : Seen s R n p e len) :
    (valV R.S e (len, 0)).p.length = len ∧ Some h R n p (valV R.S e (len, 0)).p := by
  obtain ⟨-, fit, H, a, b, c, d⟩ := x
  have l : (valV R.S e (len, 0)).p.length = len := length_tab _ _
  refine ⟨l, e, H, a, b, c, fun j m => let ⟨w, y, z⟩ := d j m; ⟨w, y, I.said _ _ _ _ z⟩, fun u hu => ?_⟩
  rw [l] at hu
  obtain ⟨g, g1, g2, g3⟩ := fit_valAt (distP ok) (len_S ok) (fit.1 u (Nat.zero_le _) hu)
  exact ⟨g, g1, fun i m => g2 i (mem_hon.1 (b m)).1, g3.trans (getD_tab _ _ hu).symm⟩
theorem Core.tested (I : Core U E s h) {J} (x : Tested (s.Said n) J) : Tested (h.Formed n) J :=
  let ⟨j, st, L, v, y⟩ := x; ⟨j, st, L, v, I.said _ _ _ _ y⟩
theorem Core.fresh (I : Core U E s h) {J M} (x : Fresh (s.Said n) J M) : Fresh (h.Formed n) J M :=
  ⟨fun j I' M' _ f => let ⟨_, u, _, _, y⟩ := (I.calls _ f).2; x.1 j I' M' u y,
   fun c m b => let ⟨j, I', g, y, z, w⟩ := x.2 c m b; ⟨j, I', g, y, I.said _ _ _ _ z, w⟩⟩
theorem Core.shutOk (I : Core U E s h) {i J y} (x : ShutOk (s.Said n) i J y) : ShutOk (h.Formed n) i J y := by
  cases y with
  | encResp g c => exact let ⟨st, L, v, a, b, y, z⟩ := x; ⟨st, L, v, a, b, I.said _ _ _ _ y, z⟩
  | part G L j => exact let ⟨a, b, c, v, y⟩ := x; ⟨a, b, c, v, I.said _ _ _ _ y⟩

section
variable (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns)) (hc : P.cs = some cs)
  (hk : P.key = some k) (hb : P.hd.kind = .batch) (hl : cs.length = (U.par P.hd).k + 9)
include I hP hr hc hb in
theorem safe_go {c : Prop} {w : What} (sp : ¬ spread w) (H : c → ∀ c0, c0 <+: cs → 16 ≤ c0.length → LegalForm E h (U.par P.hd) n P.i c0 w)
    (hf : ∀ v, FormFact U { s with said := (n, P.i, w, v) :: s.said } n P.i w) :
    Safe E cap (if ¬ c then quiet s else askVec (.form n P.i w) fun v => say { s with said := (n, P.i, w, v) :: s.said } { ent := v })
      h (Keeps U E cap) := by
  split
  · exact I
  rename_i hx
  obtain ⟨run, -, -, post⟩ := (I.1.procs t P hP).run n ns hr
  obtain ⟨c0, a, b, d, d'⟩ := (post cs hc).pass
  have := k_batch (R := U.par P.hd) hb
  rw [stop_batch (R := U.par P.hd) hb d'] at d
  exact safe_askVec ⟨I.general.1, I.general.2.1, I.general.2.2, _, c0, I.1.par run, a, H (Classical.not_not.1 hx) c0 b (by omega)⟩
    fun v hv hs => I.said hs hv sp (hf v)
include I hP hr hc hk hb hl
theorem loaded : (∃ m d, h.Parent n m k d) ∧
    ∃ e, h.All (U.par P.hd) n (.load k.ρ (U.par P.hd).K) e ∧ LongP (U.par P.hd) e 3840 P.st ∧ LongQ (U.par P.hd) e (2048 * (U.par P.hd).K) P.wh := by
  have F := I.1.procs t P hP
  have p := (F.run n ns hr).2.2.2 cs hc
  have kh : P.hd.kh = some k := F.st.key ▸ hk
  obtain ⟨_, _, _, _, kp⟩ := p.pass
  obtain ⟨m, k', d, a, b⟩ := I.1.parent_of hP hr (by rw [hb]; decide)
    (keeps_S (par_ok F.st.head) (by rw [show (U.par P.hd).kind = .batch from hb]; decide) F.st.place.1 kp)
  cases Option.some.inj (b.symm.trans kh)
  obtain ⟨e0, b2, b3, b4⟩ := p.b18 hb hl
  have eld : ldW P.hd = .load k.ρ (U.par P.hd).K := by unfold ldW; rw [kh]; rfl
  exact ⟨⟨m, d, a⟩, e0, eld ▸ b2, b3, b4⟩

theorem safe_online (x) : Safe E cap (online U E s P n cs k x) h (Keeps U E cap) := by
  have F := I.1.procs t P hP
  have ok := par_ok F.st.head
  cases x with
  | psi J M =>
    obtain ⟨-, e0, b2, b3, -⟩ := loaded I hP hr hc hk hb hl
    exact safe_go I hP hr hc hb (fun f => f.elim) (fun y c0 p l => ⟨⟨hb, _, _, _, b2, b3⟩, y.1,
      nph_prefix (R := U.par P.hd) hb p l ▸ y.2.1, I.1.fresh y.2.2⟩) fun v => ⟨_, v, (F.run n ns hr).1, hb, List.mem_cons_self⟩
  | v J M e =>
    unfold online
    dsimp only
    split
    · exact I
    rename_i hx
    have sn := (Classical.not_not.1 hx).2
    refine (I.liftV _).bind fun oL h1 ⟨I1, _, tr⟩ => ?_
    cases oL with
    | none => exact I1
    | some L =>
      obtain ⟨μ, t1, t2⟩ := traced_bind tr
      obtain ⟨tr', m1, m2⟩ := traced_mu t1
      obtain ⟨os, p1, p2⟩ := traced_picksOf t2
      obtain ⟨⟨m, d, a⟩, e0, b2, b3, b4⟩ := loaded I1 hP hr hc hk hb hl
      exact safe_go (c := True) I1 hP hr hc hb (fun f => f.elim) (fun _ c0 p l => ⟨hb, ⟨_, _, b2, b3⟩,
        m, k, d, M, e0, P.wh, tr', μ, os, _, a, b2, b4, some_of_seen I1.1 ok sn, m1, m2,
        wFull_prefix (R := U.par P.hd) hb p l _ _ ▸ p1, by rw [p2, kits_prefix (R := U.par P.hd) hb p l]⟩) fun _ => trivial
  | row J e =>
    exact safe_go I hP hr hc hb (fun f => f.elim) (fun y c0 p l => ⟨hb, rfl, _, (some_of_seen I.1 ok y).1, (some_of_seen I.1 ok y).2,
      by unfold Par.opens; rw [kits_prefix (R := U.par P.hd) hb p l]⟩) fun _ => trivial
  | shut J y =>
    unfold online
    dsimp only
    split
    · exact I
    rename_i hx
    refine And.intro ⟨I.general.1, I.general.2.1, I.general.2.2, I.1.shutOk (Classical.not_not.1 hx)⟩ fun a ha => ?_
    cases a with
    | bytes b => exact ⟨I.1.call ha (fun _ => nofun) (fun _ _ _ => nofun) trivial,
        I.2.other I.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => nomatch e) rfl rfl rfl⟩
    | _ => exact safe_fail
  | key J g y => exact safe_go I hP hr hc hb (fun f => f.elim) (fun y _ _ _ => ⟨hb, y.1, I.1.tested y.2⟩) fun _ => trivial
  | chk J j ys => exact safe_go I hP hr hc hb (fun f => f.elim) (fun y _ _ _ => ⟨hb, rfl, y.1, I.1.tested y.2⟩) fun _ => trivial
end

end E2E.AL.P
