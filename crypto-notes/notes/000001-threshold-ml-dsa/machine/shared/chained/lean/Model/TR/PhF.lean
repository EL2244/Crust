import Model.TR.PhE
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {cs : List Common} {k : Key} {κ : Kap}
  {hd : Head} {nm μ : Y}

def Can (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (hd : Head) (nm : Y) (κ : Kap) (cs : List Common) (k : Key) (j : Id) : Prop :=
  ∃ Q m ρ P' cm, PPartySlot c s x σ z Q m ρ P' cm k ∧ ρ.rid = κ.1 ∧ Q.i = j ∧ Q.hd = hd ∧ Q.name = some nm ∧ cs = csOf Q ++ [cm] ∧
    Fits s Q.p nm κ.2.2.2 ∧ ∀ a ∈ κ.2.2.1, a ∈ P'.unused
def taken (P' : Proc) (κ : Kap) (μ : Y) : Proc :=
  { P' with unused := P'.unused.filter (· ∉ κ.2.2.1), phases := P'.phases ++ [{ I := κ.2.2.1, M := κ.2.2.2, μ := μ }] }
structure LI (c : Cx) (σ : Sh K) (W₀ : World) (κ : Kap) (μ : Y) (cs : List Common) (done : List Id) (W : World) : Prop where
  ideal : W = { W₀ with procs := W.procs, tags := W.tags, log := W.log, appr := W.appr, holds := W.holds }
  len : W.procs.length = W₀.procs.length
  other : ∀ h : Nat, (∀ j ∈ done, h ≠ σ.proc κ.1 j) → W.procs[h]? = W₀.procs[h]?
  mine : ∀ j ∈ done, ∀ P', W₀.procs[σ.proc κ.1 j]? = some P' → W.procs[σ.proc κ.1 j]? = some (taken P' κ μ) ∧ Admits W P' κ.2.2.2 ∧
    ∀ t ∈ (P'.at (wide c.U c.cap) (σ.num κ.1) (cs, some (κ.2.2.1, κ.2.2.2, []))).mkTags .sign fun _ => .nil, t ∈ W.tags
  tags : ∀ t ∈ W₀.tags, t ∈ W.tags
  ilog : ∀ e ∈ W₀.log, e ∈ W.log
  appr : (∀ a ∈ W₀.appr, a ∈ W.appr) ∧ ∀ a ∈ W₀.holds, a ∈ W.holds
  begun : ∀ n' i cs' J m, .begun n' i cs' J m ∈ W.log → .begun n' i cs' J m ∈ W₀.log ∨ (n' = σ.num κ.1 ∧ J = κ.2.2.1 ∧ m = κ.2.2.2)
theorem ph_admits {W W' : World} {P' : Proc} {M : Bytes} (h : Admits W P' M) (a : (∀ e ∈ W.appr, e ∈ W'.appr) ∧ ∀ e ∈ W.holds, e ∈ W'.holds)
    (d : W'.disk = W.disk ∧ W'.mark = W.mark) : Admits W' P' M :=
  h.imp (fun ⟨e, b, f⟩ => ⟨e, a.1 _ b, f⟩) fun ⟨b, e, f, g, u, v⟩ => ⟨d.2 ▸ b, e, f, d.1 ▸ g, a.2 _ u, v⟩

theorem launch_loop {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop} {T : BP K γ} {k' : List Ans → M K δ}
    (I : Inv c none s x σ z) (hJ : E2E.Shape κ.2.2.1) (hμ : Again (muProg k κ.2.2.2) μ x.1.τ)
    (l done : List Id) (W : World) (nd : (done ++ l).Nodup) (can : ∀ j ∈ done ++ l, Can c s x σ z hd nm κ cs k j)
    (L : LI c σ z.w.1 κ μ cs done W) (H : ∀ r W', LI c σ z.w.1 κ μ cs (done ++ l) W' → Tri c F T (k' r) x (z.pw W') S) :
    Tri c F T ((eachM (fun j => (grant c.cap σ hd k nm κ.1 j κ.2.2.2).bind fun _ =>
      idl (.request (σ.proc κ.1 j) κ.2.2.1 κ.2.2.2)) l).bind k') x (z.pw W) S := by
  induction l generalizing done W k' with
  | nil => exact H [] W (by rwa [List.append_nil])
  | cons j l ih =>
    obtain ⟨Q, m, ρ, P', cm, St, e1, e2, e3, e4, e5, e6, e7⟩ := can j (by simp)
    have dm : W.disk = z.w.1.disk ∧ W.mark = z.w.1.mark := by rw [L.ideal]; exact ⟨rfl, rfl⟩
    obtain ⟨G, g, gt⟩ := grant_tri I St e4 e6 dm
    have f1 : G.procs = W.procs := by rw [g.eq]
    have f2 : G.tags = W.tags := by rw [g.eq]
    have far : ∀ j' ∈ done, σ.proc κ.1 j ≠ σ.proc κ.1 j' := fun j' hj e => by
      obtain ⟨Q', m', ρ', P'', cm', St', a1, a2, -⟩ := can j' (by simp [hj])
      have := (St.own I St'.top (I.fin _ _ St'.fin).1 (by rw [a1, a2, e1, e2, e])).1
      exact (List.nodup_append.1 nd).2.2 j' hj j (by simp) (by rw [← a2, ← e2, this])
    have h0 : z.w.1.procs[σ.proc κ.1 j]? = some P' := by rw [← e1, ← e2]; exact St.up.here
    have h1 : W.procs[σ.proc κ.1 j]? = some P' := (L.other _ far).trans h0
    have lt : σ.proc κ.1 j < W.procs.length := (List.getElem?_eq_some_iff.1 h1).1
    simp only [eachM, Ph.bind_assoc]
    have hD : PDoes c z.w.2 G (.request (σ.proc κ.1 j) κ.2.2.1 κ.2.2.2) (.out (.msg {}))
        (preqW c G (σ.proc κ.1 j) (σ.num κ.1) P' cs κ.2.2.1 μ κ.2.2.2) :=
      pdoes_request (k := k) ⟨by rw [f1]; exact h1, St.up.dead, e1 ▸ St.up.run, e5 ▸ St.up.cs, St.up.key⟩
        ⟨St.kind, by rw [St.par]; simp [e5, St.hcs.2], g.adm, hJ, e7⟩ (hμ _ fun _ _ e => I.same.tau ▸ e)
    rw [← e3, ← e2, ← e1]
    refine gt (ph_does (z := z.pw G) (by rw [e1, e2]; exact hD) ?_)
    rw [e1, e3]
    have dG : G.disk = W.disk ∧ G.mark = W.mark := by rw [g.eq]; exact ⟨rfl, rfl⟩
    refine ih (k' := fun r => k' (Ans.out (.msg {}) :: r)) (done ++ [j]) (preqW c G (σ.proc κ.1 j) (σ.num κ.1) P' cs κ.2.2.1 μ κ.2.2.2)
      (by simpa using nd) (by simpa using can) ?_ fun r W' L' => H _ W' (by simpa using L')
    refine ⟨?_, ?_, fun h hh => ?_, fun j' hj P'' b1 => ?_, fun t e => List.mem_append_right _ (f2 ▸ L.tags t e),
      fun e he => List.mem_cons_of_mem _ (List.mem_append_right _ (g.log.1 _ (L.ilog e he))),
      ⟨fun a e => g.appr.1 _ (L.appr.1 a e), fun a e => g.appr.2 _ (L.appr.2 a e)⟩, fun n' i cs' J m' e => ?_⟩
    · unfold preqW World.put; rw [g.eq, L.ideal]
    · show (List.set _ _ _).length = _; rw [List.length_set, f1]; exact L.len
    · show (List.set _ _ _)[h]? = _
      rw [List.getElem?_set_ne (Ne.symm (hh j (by simp))), f1]; exact L.other h fun j' e => hh j' (by simp [e])
    · rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨d1, d2, d3⟩ := L.mine j' hj P'' b1
        refine ⟨?_, ph_admits d2 g.appr dG, fun t e => List.mem_append_right _ (f2 ▸ d3 t e)⟩
        show (List.set _ _ _)[_]? = _; rw [List.getElem?_set_ne (far j' hj), f1]; exact d1
      · cases List.mem_singleton.1 hj
        cases h0.symm.trans b1
        refine ⟨?_, g.adm, fun t e => List.mem_append_left _ e⟩
        show (List.set _ _ _)[_]? = _; rw [List.getElem?_set_self (f1 ▸ lt)]; rfl
    · rcases List.mem_cons.1 e with e | e
      · cases e; exact .inr ⟨rfl, rfl, rfl⟩
      · rcases List.mem_append.1 e with e | e
        · split at e
          · cases List.mem_singleton.1 e
          · cases e
        · exact L.begun _ _ _ _ _ (g.log.2 _ _ _ _ _ e)

end E2E.TR
