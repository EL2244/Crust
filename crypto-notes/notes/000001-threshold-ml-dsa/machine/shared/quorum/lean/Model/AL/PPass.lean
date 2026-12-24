import Model.AL.PWrite
namespace E2E.AL.P
open Lean.Grind MM Fields Classical Skel E2E.PA
open MM.Share (groups)

variable {U : Setup} {E : Env} {cap : Caps} {s : World} {h : VH} {t n : Nat} {P : Proc} {ns : Id → Nat} {cs : List Common}

theorem safe_passed (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns)) (hc : P.cs = none)
    {x o first} (hs : SaneStep h (.reply n P.i x) (.out (.pass o cs first))) :
    Safe E cap (passed U cap s t P n ns cs first) ((.reply n P.i x, .out (.pass o cs first)) :: h) (Keeps U E cap) := by
  have F := I.1.procs t P hP
  have R := F.run n ns hr
  have C := I.1.reply hs (List.getElem?_eq_some_iff.1 R.1).1
  have hR := I.1.par R.1
  have e := ext_cons hs
  obtain ⟨R', hR', len, keeps, _, J⟩ := hs
  have : R' = U.par P.hd := Option.some.inj (hR'.symm.trans hR)
  subst this
  have pass : VH.Passed ((.reply n P.i x, .out (.pass o cs first)) :: h) n P.i cs := ⟨x, o, first, List.mem_cons_self⟩
  have ip : IsPass (.reply n P.i x) (.out (.pass o cs first)) n := ⟨_, _, _, _, _, rfl, rfl⟩
  have f1 := firsts_pass ip hR .keygen
  have f2 := firsts_pass ip hR .batch
  have f3 := blocks_pass ip hR
  have kk : (U.par P.hd).kind = P.hd.kind := rfl
  have hle : ∀ c, P.cs = some c → c <+: cs := fun c y => by rw [hc] at y; cases y
  rw [kk] at f1 f2 f3
  generalize ((VQ.reply n P.i x, VA.out (.pass o cs first)) :: h : VH) = h1 at *
  unfold passed
  split
  · rename_i kg
    have l22 := len.trans (stop_keygen (R := U.par P.hd) kg _)
    split
    · exact safe_fail
    rename_i cp
    rw [kg] at f1 f2 f3
    refine ⟨C.post hP hr hle (Ext.refl _) rfl rfl rfl (fun _ y => y) (fun _ _ y => y) fun g A =>
      ⟨⟨⟨cs, pass, List.prefix_refl _, len, keeps⟩, fun _ z => by omega, fun _ z => by omega, fun _ z => by omega, fun _ z => by omega,
        fun y => Kind.noConfusion (kg.symm.trans y), fun y => Kind.noConfusion (kg.symm.trans y), fun y => Kind.noConfusion (kg.symm.trans y)⟩, fun _ y => Or.inl y, fun _ y => Or.inl y, fun _ _ _ _ _ y => Or.inl y,
        fun _ y => Or.inl y, fun _ _ y => Or.inl y⟩, ?_, ?_, ?_, ?_, I.2.blk_le⟩
    · show VH.firsts h1 .keygen = if n ∈ s.kgs then s.kgs else s.kgs ++ [n]
      rw [f1, I.2.kg]; by_cases y : n ∈ s.kgs <;> simp [y]
    · intro m; show m ∈ VH.firsts h1 .batch ↔ m ∈ s.bats; rw [f2]; simpa using I.2.bat m
    · show VH.blocks h1 = s.blocks; rw [f3]; simpa using I.2.blk
    · show (if n ∈ s.kgs then s.kgs else s.kgs ++ [n]).length ≤ cap.kg
      have := I.2.kg_le
      by_cases y : n ∈ s.kgs
      · simpa [y] using this
      · have : ¬ cap.kg ≤ s.kgs.length := fun z => cp ⟨y, z⟩
        simp only [y, if_false, List.length_append, List.length_singleton]; omega
  · rename_i kb
    have l16 := len.trans (stop_batch (R := U.par P.hd) kb keeps)
    split
    · exact safe_fail
    rename_i cp
    rw [kb] at f1 f2 f3
    have K : Cnt { s with bats := if n ∈ s.bats then s.bats else n :: s.bats
                          blocks := if n ∈ s.bats then s.blocks else s.blocks + P.hd.K / 4 } h1 cap := by
      have b := I.2.bat n
      refine ⟨by rw [f1]; simpa using I.2.kg, fun m => ?_, ?_, I.2.kg_le, ?_⟩
      · show m ∈ VH.firsts h1 .batch ↔ m ∈ if n ∈ s.bats then s.bats else n :: s.bats
        have := I.2.bat m
        rw [f2]; by_cases y : n ∈ s.bats <;> simp [y, b, this, or_comm]
      · show VH.blocks h1 = if n ∈ s.bats then s.blocks else s.blocks + P.hd.K / 4
        rw [f3, I.2.blk]; by_cases y : n ∈ s.bats <;> simp [y, b, Setup.par]
      · show (if n ∈ s.bats then s.blocks else s.blocks + P.hd.K / 4) ≤ cap.blk
        have := I.2.blk_le
        by_cases y : n ∈ s.bats
        · simpa [y] using this
        · have : ¬ cap.blk < s.blocks + P.hd.K / 4 := fun z => cp ⟨y, z⟩
          simp only [y, if_false]; omega
    have nf : ∀ y ∈ h1, ¬ y.1.final := fun y hy z => by
      have := C.calls y hy
      obtain ⟨q, a⟩ := y
      cases q <;> first | exact z | exact this
    obtain ⟨m0, k0, d0, par, kh⟩ := C.parent_of hP hr (by rw [kb]; decide)
      (keeps_S (par_ok F.st.head) (by rw [kk, kb]; decide) F.st.place.1 keeps)
    rw [show What.load (rhoAt P.key) P.hd.K = ldW P.hd by rw [F.st.key]; rfl]
    refine safe_askVec ⟨nf, K.blk ▸ K.blk_le, K.kg ▸ K.kg_le, _, cs, e.par hR, pass, kb, rfl, m0, k0, d0, par, by rw [kh]; rfl⟩
      fun v hv hs' => ⟨?_, ?_⟩
    · have e' := ext_cons hs'
      refine C.post hP hr hle e' rfl rfl (pars_other fun _ e => by cases e) (fun _ y => y) (fun _ _ y => y) fun g A =>
        ⟨⟨⟨cs, e'.passed pass, List.prefix_refl _, len, keeps⟩, fun y => Kind.noConfusion (kb.symm.trans y), fun y => Kind.noConfusion (kb.symm.trans y),
          fun y => Kind.noConfusion (kb.symm.trans y), fun y => Kind.noConfusion (kb.symm.trans y), fun _ _ => List.mem_cons_self,
          fun _ z => by dsimp only at z; omega, fun _ z => by dsimp only at z; omega⟩,
          fun y hy => ?_, fun y hy => ?_,
          fun m i w u sp y => ?_, fun _ y => Or.inl y, fun _ _ y => Or.inl y⟩
      · rcases List.mem_append.1 hy with z | z
        · obtain ⟨j, rfl⟩ := mem_mkTags z
          exact Or.inr ⟨_, g.run R.1, v, List.mem_cons_self, rfl⟩
        · exact Or.inl z
      · rcases List.mem_cons.1 hy with z | z
        · subst z; exact Or.inr ⟨hv, _, cs, A, rfl⟩
        · exact Or.inl z
      · rcases formed_cons y with ⟨z1, z2⟩ | z
        · cases z1; cases z2
          refine Or.inr fun v' y' => ?_
          rcases formed_cons y' with ⟨_, z2⟩ | z
          · cases z2; rfl
          · obtain ⟨_, P', c, A', hc'⟩ := C.calls _ z
            rw [C.atRun_unique hP hr A', hc] at hc'; cases hc'
        · exact Or.inl z
    · exact K.other C.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => by cases e) rfl rfl rfl
  · rename_i kr
    rw [kr] at f1 f2 f3
    split
    · rename_i k hk
      have I1 : Inv U E s h1 cap := ⟨C, by rw [f1]; simpa using I.2.kg, fun m => by rw [f2]; simpa using I.2.bat m,
        by rw [f3]; simpa using I.2.blk, I.2.kg_le, I.2.blk_le⟩
      have d : (cs.getD 2 .nil).sum = dC P.hd.kind cs := by simp [dC, kr]
      rw [d]
      exact safe_write I1 hP hr pass (List.prefix_refl _) ⟨len, keeps⟩ hle (Or.inr ⟨kr, rfl, F.st.key ▸ hk,
        keeps.1.resolve_left fun y => y kr, fun j hj => let ⟨src, y⟩ := J j hj; ⟨src, e.joined y⟩⟩)
    · exact safe_fail

theorem safe_lastEcho (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (x) :
    Safe E cap (lastEcho U s t P n cs x) h (Keeps U E cap) := by
  unfold lastEcho
  refine safe_onOk I hP fun _ _ => ?_
  split
  · exact (I.dead hP).eqv rfl rfl rfl rfl rfl rfl rfl rfl
  · exact safe_fail

end E2E.AL.P
