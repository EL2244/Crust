import RobustTools.Proof.BatchAcrossMark
/-! A step on the shadow keeps the marks on file, the empty store and the good views. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
open ToIdeal Count
variable {X : G.Profile} {M : G.Program → G.Matching} {y₀ : G.Entry} {m : Mid G} {Γ : Ghost G} {a : Aux G} {F F' : G.Func}

def stores : Ext G → Bool
  | .inl (.inl (.store ..)) => true
  | _ => false

theorem Bare.same (h : Bare F) (a : F'.store = F.store) (b : F'.records = F.records) : Bare F' := ⟨a.trans h.1, b ▸ h.2⟩
theorem Bare.noted (h : Bare F) {rid : G.Dg} {B : G.Record} (a : F'.store = F.store) (b : F'.records = update F.records rid (some B))
    (c : B.las = 0) : Bare F' := ⟨a.trans h.1, fun n B' e => by
  rw [b] at e
  by_cases k : n = rid
  · subst k; rw [update_self] at e; cases e; exact c
  · rw [update_of_ne k] at e; exact h.2 n B' e⟩

theorem user_bare (h : Bare F) (c : G.User) (hc : ∀ k l v y, c ≠ .store k l v y) : Common.Leaves (fun r => Bare r.2) (user X c F) := by
  cases c with
  | store k l v y => exact absurd rfl (hc k l v y)
  | draw i =>
    rw [user]; split
    · exact fun _ => h.same rfl rfl
    · exact h
  | start i x priv =>
    rw [user]; split
    · exact h
    · split
      · intro rid
        show Bare (Prod.snd (ite _ _ _))
        split
        · refine h.noted rfl rfl ?_
          cases e : F.records rid with
          | none => funext s l; simp [h.1, Store.at]
          | some B => exact h.2 rid B e
        · exact h.same rfl rfl
      · exact h
  | _ => exact h.same rfl rfl

theorem adversary_bare (h : Bare F) (c : G.Adv) : Common.Leaves (fun r => Bare r.2) (adversary M c F) := by
  cases c with
  | hash z => exact fun _ => h
  | go i n =>
    show Bare _
    dsimp only
    repeat' split
    all_goals exact h.same rfl rfl
  | name rid e =>
    show Bare _
    dsimp only
    split
    · rename_i B hB
      split
      · exact h.noted rfl rfl (h.2 _ B hB)
      · exact h
    · exact h
  | spoil rid =>
    show Bare (Prod.snd _)
    split
    · rename_i B hB
      split
      · exact h.noted rfl rfl (h.2 _ B hB)
      · exact h
    · exact h
  | enter i n e o =>
    rw [adversary]
    split
    · split
      · rename_i B hB
        split
        · split
          · exact fun _ => h.noted rfl rfl (h.2 _ B hB)
          · exact h
        · exact h
      · exact h
    · exact h
  | judge i n o =>
    show Bare _
    dsimp only
    split
    · split
      · rename_i B hB
        split
        · split
          · exact h.noted rfl rfl (h.2 _ B hB)
          · exact h.same rfl rfl
        · exact h.same rfl rfl
      · exact h.same rfl rfl
    all_goals exact h.same rfl rfl
  | _ => exact h.same rfl rfl

theorem inner_bare (c : Ext G) (hc : stores c = false) (s : Vault G × Tape G) (h : Bare s.1.F) :
    ∀ r ∈ (inner X M true c s).support, Bare r.2.1.F := by
  obtain ⟨V, T⟩ := s
  rcases c with (c | c) | c
  · by_cases hd : ∃ i, c = .draw i
    · obtain ⟨i, rfl⟩ := hd
      rw [← law_usr, run_draw]
      split
      · intro r hr
        obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact h.same rfl rfl
      · intro r hr
        rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
    · rw [← law_usr, run_usr fun i e => hd ⟨i, e⟩]
      intro r hr
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact mem_lift_leaves (user_bare h c fun _ _ _ _ e => by subst e; cases hc) T w hw
  · rw [← SeedEngine.Proof.Game.law_adv, run_adv']
    intro r hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact mem_lift_leaves (adversary_bare h c) T w hw
  · cases c with
    | sides k =>
      rw [inner_eq, vault₀, lawWith_map, lawWith_call, PMF.map_comp]
      intro r hr
      obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact h
    | reveal rid S v z ask =>
      rw [← law_help, run_reveal']
      intro r hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]
      exact h
    | world rid test =>
      rw [inner_eq, vault₀, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]
      intro r hr
      obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact h

theorem no_store (s : G.Sim) (c : Plus G) : (plusMid y₀ X M c (s, a)).Calls stores 0 := by
  by_cases hc : ∀ i n, c ≠ .finish i n
  · refine quiet_plusMid (fun _ _ => rfl) (fun c h => ?_) (fun _ => rfl) (fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ => rfl⟩) s c hc
    cases c with
    | store k l v y => exact absurd rfl (h k l v y)
    | _ => rfl
  · push Not at hc
    obtain ⟨i, n, rfl⟩ := hc
    rw [finish_eq]
    split
    · split
      · exact (calls_via_zero (fun _ => Prog.Calls.call_zero rfl _) _).map
      · trivial
    · trivial

theorem GoodAt.stays {m' : Mid G} {v : G.View} (h : GoodAt X m v) (k : Stays X m.2 m'.2)
    (t : ∀ g j, (m.1.told g j).isSome → (m'.1.told g j).isSome) : GoodAt X m' v := by
  obtain ⟨k₁, k₂, B, hB, len, told, zero⟩ := h
  obtain ⟨B', hB', e₁, e₂, e₃⟩ := k.F.records _ B hB
  have e : m'.2.1.world v.rid B' = m.2.1.world v.rid B := by
    have := k.streams k₁ k₂
    simp only [Vault.world, Record.hand, e₁, e₂, e₃, this,
      show m'.2.1.F.streams = m.2.1.F.streams from funext fun P => congrArg Prod.fst (congrFun this P)]
  exact ⟨k.F.known k₁ ▸ k₁, k.kside k₂ ▸ k₂, B', hB', e₁ ▸ len, fun j hj => t _ _ (told j (e₁ ▸ hj)), by rw [e, e₁]; exact zero⟩

/-- A copy of a run is the copy of its history. -/
theorem copied_past (hs : Inv X M m Γ none) {j : G.H} {n : ℕ} {c : G.Copy} (hc : copied (m.1.runs j n) = some c) :
    ∃ h, Γ.hist j n = some h ∧ c = copy h.L := by
  obtain ⟨h, hh⟩ := Plain.hist_of hs (i := j) (n := n) fun e => by rw [e] at hc; cases hc
  obtain ⟨B, T, -, -, k⟩ := hs.run j n h hh
  have st := k.state
  refine ⟨h, hh, ?_⟩
  rcases e : m.1.runs j n with _ | L | L | _ <;> rw [e] at hc st <;> cases hc <;> exact st.1

/-- The program under which all run on a name is that of each run on it. -/
theorem AllIn.prog (hs : Inv X M m Γ none) {P : G.Program} {i : G.H} {n : ℕ} {h : Past G} (hh : Γ.hist i n = some h)
    (all : AllIn m.1.runs P h.rid) : P = h.P := by
  obtain ⟨⟨j, hj⟩, all⟩ := all
  obtain ⟨k, c, hc, e₁, e₂⟩ := all j hj
  obtain ⟨h', hh', rfl⟩ := copied_past hs hc
  exact e₁.symm.trans (congrArg (·.prog) (hs.same_req hh' hh e₂).2)

theorem good_of_probe (sure : Sure X M) (hs : Inv X M m Γ none) {i : G.H} {P : G.Program} {v : G.View} (all : AllIn m.1.runs P v.rid)
    (live : ∃ n c, m.1.runs i n = .live c ∧ c.view = v) (len : v.len = P.last) (others : Others P.preparers i (m.1.told v.now))
    (sound : ∃ T ∈ m.1.tracks v.rid, T.Sound (M P) P (m.1.table P) v (m.1.sums P T v)) : GoodAt X m v := by
  obtain ⟨n, c, hc, rfl⟩ := live
  obtain ⟨h, B, T, hh, hB, hT, hc', sent⟩ := Reply.live hs hc
  obtain rfl : c = copy h.L := by rw [hc] at hc'; cases hc'; rfl
  obtain rfl := AllIn.prog hs hh all
  obtain ⟨T', hT', sound⟩ := sound
  obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
  have k := hs.runAt hh hB hT
  have known := hs.base.known
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 k.honest.2.1
  have req : B.req.prog = h.P := congrArg (·.prog) k.record.2.1
  refine ⟨by rw [known.1, ht]; rfl, by rw [known.2, ht]; rfl, B, hB, req ▸ len, fun j hj => ?_, fun c _ t => ?_⟩
  · rw [req] at hj
    by_cases e : j = i
    · subst e
      exact (hs.told _ _).2 ⟨n, h, hh, (mem_sdiff.1 hj).1, sent.trans (congrArg (· + 1) len), rfl⟩
    · exact others j (mem_erase.2 ⟨e, hj⟩)
  · rw [req]
    exact tested_zero sure.ok (hs.goodHere sure.profile hh) (hs.whole sure.ok sure.profile hh ⟨len, others⟩ hB hT) sound c t

theorem kept_step (sure : Sure X M) (hs : Inv X M m Γ none) (hk : Kept X m a) (c : Plus G) :
    ∀ r ∈ (shadow y₀ X M c m a).support, Kept X r.2 r.1.2 := by
  intro r hr
  by_cases hc : ∀ P rid, c ≠ .spoil P rid
  · rw [shadow_open hc] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have st := plays_stay _ _ w hw
    obtain ⟨⟨told, sp⟩, same⟩ := lawWith_leaves (holds_plusMid m.1 c hc) m.2 w hw
    refine ⟨fun rid h => filed_stays st hk.filed rid (sp ▸ h), inv_of_calls inner_bare (no_store m.1 c) hk.bare w hw, fun v hv => ?_⟩
    by_cases hp : ∀ i P v, c ≠ .probe i P v
    · exact (hk.good v (same hp ▸ hv)).stays st told
    · push Not at hp
      obtain ⟨i, P, v', rfl⟩ := hp
      obtain rfl := mem_lawWith_pure.1 hw
      rcases hv with hv | ⟨ok, rfl⟩
      · exact hk.good v hv
      · exact good_of_probe sure hs ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2
  · push Not at hc
    obtain ⟨P, rid, rfl⟩ := hc
    rw [shadow, PMF.mem_support_pure_iff] at hr
    subst hr
    split
    · next h =>
      refine ⟨fun n q => q.elim (hk.filed n) ?_, hk.bare, hk.good⟩
      rintro rfl
      obtain ⟨j, hj⟩ := h.2.1
      obtain ⟨k, c, hc, -, e⟩ := h.2.2 j hj
      obtain ⟨w, hw⟩ := Plain.hist_of hs (i := j) (n := k) fun z => by rw [z] at hc; cases hc
      obtain ⟨B, T, hB, -, r⟩ := hs.run j k w hw
      have st := r.state
      have : c = copy w.L := by
        cases q : m.1.runs j k <;> rw [q] at hc st <;> cases hc <;> exact st.1
      rw [← e, this, show (copy w.L).view.rid = w.rid from rfl, hB]; rfl
    · exact hk

end RobustTools.Proof.Batch
