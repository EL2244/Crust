import Aggregate.Outer.Proof.Oracle.End
import Aggregate.Unregistered.Proof.KeyTable.DefineStep
open Compressed

open Classical Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Oracle.Flow

namespace Aggregate.Circuit.Unregistered.KDefine

variable {T : Sorts}

namespace GameK

variable {K : GameK T} {D D' : DB (Cell T) T.Val}

theorem Accepted.mono {r : RunK T} (h : K.Accepted D r) (hW : D.Within D') : K.Accepted D' r := by
  obtain ⟨⟨hl, hr, hn, hc, ho⟩, hN, u, hu, ha⟩ := h
  refine ⟨⟨hl.mono_acc hW, hr, ⟨hn.1, fun i ρ h => Game.msgLists_mono hW _ _ (hn.2 i ρ h)⟩, hc, ?_⟩,
    ⟨hN.1, fun i L h => lists_mono hW _ _ (hN.2 i L h)⟩, u, hW _ _ hu, ?_⟩
  · intro p ws hws
    obtain ⟨dg, hres, hm⟩ := ho p ws hws
    exact ⟨dg, hres.mono_acc hW, hm⟩
  · have := Game.Linked.vals_eq_acc (G := K.frame) (ch := r.chain) hl hW
    rwa [this]

theorem Ready.of_put_last {ch : Chain T} {u : T.Val} (h : K.Ready (D.put ch.last u) ch)
    (hn : (ch.prefixes.map Chain.last).Nodup) : K.Ready D ch := by
  have hD : ∀ s l w, D.put ch.last u (.hash s l w) = D (.hash s l w) := fun s l w =>
    D.put_of_ne_acc (ch.last_ne_hash_acc s l w) u
  refine ⟨h.1.of_put_last_acc hn, fun i hi => ?_⟩
  obtain ⟨L, ⟨hf, v, hv, hd⟩, hx⟩ := h.2 i hi
  refine ⟨L, ⟨hf, v, hD _ _ _ ▸ hv, hd⟩, fun x hm => ?_⟩
  obtain ⟨hk, w, hw, he⟩ := hx x hm
  exact ⟨hk, w, hD _ _ _ ▸ hw, he⟩

variable [Fintype T.Val] {N : Nums} {W : ℕ}

theorem comIs_of (hR : RulesK K N W) {r : RunK T} (ht : K.frame.Tied D r.pairs) :
    K.frame.ComIs D r.chain.start r.com := by
  intro hleaf
  obtain ⟨hder, hop⟩ := ht.2.2.2.1 hleaf
  refine ⟨hder, fun p hp => ?_⟩
  obtain ⟨dg, hpts, hres⟩ := Game.opened_mem_words_acc ht p _ (hop p hp)
  exact ⟨dg, Game.points_first_acc hpts (hR.comFirst _ _ hp), hres⟩

theorem ready_of (hR : RulesK K N W) {r : RunK T} (ha : K.Accepted D r) {pre : Chain T}
    (hpre : pre ∈ r.chain.prefixes) : K.Ready D pre := by
  have hs := Chain.start_of_mem_prefixes hpre
  have hl : ∀ i < (K.frame.msgPtrs r.chain.start).length, (K.lists D r.chain.start i).Nonempty := fun i hi =>
    have hi' : i < r.named.length := ha.2.1.1 ▸ hi
    ⟨r.named[i], ha.2.1.2 i _ (List.getElem?_eq_getElem hi')⟩
  refine ⟨⟨Game.Linked.of_mem_prefixes (G := K.frame) (ch := r.chain) ha.1.1 hpre,
    (hR.rounds r.chain ha.1.2.1).2 _ hpre, ?_, r.com, ?_⟩, ?_⟩
  · rw [hs]
    intro i hi
    obtain ⟨L, hL⟩ := hl i hi
    exact ⟨_, hL.1⟩
  · rw [hs]
    exact comIs_of hR ha.1
  · rw [hs]
    exact hl

theorem before_along (hR : RulesK K N W) (hst : ¬ K.system.ST D) (hnb : ∀ ch, ¬ K.bad D ch) (ch : Chain T)
    (hext : ¬ K.ext (K.view D (.first ch.start))) (hr : ∀ pre ∈ ch.prefixes, K.Ready D pre) :
    K.before (K.view D ch) := by
  induction ch with
  | first st => exact hR.doomFirst D st hst (hr _ (Chain.mem_prefixes_self _)) hext
  | next c k m ih =>
    have hc := ih hext fun pre h => hr pre (List.mem_cons_of_mem _ h)
    have hn := hr _ (Chain.mem_prefixes_self _)
    obtain ⟨-, u, hu, -⟩ := hn.1.1
    refine hR.doomKeeps D c k m u hst hn hu (Classical.byContradiction fun hna => ?_)
    exact hnb c ⟨hr c (List.mem_cons_of_mem _ c.mem_prefixes_self), hc, hext, u, hu, hna⟩

theorem ext_of (hR : RulesK K N W) (hpp : ¬ K.system.PP D) {r : RunK T} (ha : K.Accepted D r) :
    K.ext (K.view D (.first r.chain.start)) := by
  have hst : ¬ K.system.ST D := fun h => hpp (Or.inl h)
  have hnb : ∀ ch, ¬ K.bad D ch := fun ch h => hpp (Or.inr ⟨hst, ch, h⟩)
  by_contra hext
  have hready := ready_of hR ha r.chain.mem_prefixes_self
  have hb := before_along hR hst hnb r.chain hext fun pre h => ready_of hR ha h
  obtain ⟨u, hu, hacc⟩ := ha.2.2
  refine hR.doomRefuses D r u hst hready ha.2.1 (Game.opened_mem_words_acc ha.1)
    (Classical.byContradiction fun hna => ?_) hacc
  exact hnb r.chain ⟨hready, hb, hext, u, hu, hna⟩

theorem pp_of_miss (hR : RulesK K N W) (h : K.Miss D) (hW : D.Within D') : K.system.PP D' := by
  rcases h with hst | ⟨r, ha, hnh⟩
  · exact Or.inl (hst.mono hW)
  · by_contra hpp
    have ha' := ha.mono hW
    exact hnh (hR.extGives D' _ r.com r.named (fun h => hpp (Or.inl h))
      (ready_of hR ha' r.chain.first_mem_prefixes) (comIs_of hR ha'.1) ha'.2.1 (ext_of hR hpp ha'))

theorem lastChance_le {luck : DB (Cell T) T.Val → Cell T → ℚ} (hR : RulesK K N W) (hCh : Charges K luck)
    (D D' : DB (Cell T) T.Val) (j : Cell T) (hW : D.Within D') (hj : D' j = none) :
    K.system.lastChance D' j ≤ luck D j := by
  by_cases hex : ∃ u ch, K.system.Edge D' j u ch ∧ K.system.last ch = j
  · obtain ⟨u, ch, ⟨hst, hbad, -⟩, hlast⟩ := hex
    obtain rfl : Chain.last ch = j := hlast
    have hready : K.Ready D' ch := Ready.of_put_last hbad.1 (Game.cells_nodup (G := K.frame) hst hbad.1.1.1)
    refine (last_line hR hj hready.1.1).trans ?_
    split_ifs with hext
    · exact hCh.1 _ _
    · exact hCh.2 D D' ch hW (fun h => hst (h.mono (DB.within_put_acc hj u))) hj hready hext
  · have he : {u | ∃ ch, K.system.Edge D' j u ch ∧ K.system.last ch = j} = ∅ :=
      Set.eq_empty_of_forall_notMem fun u hu => hex ⟨u, hu⟩
    have h0 : K.system.lastChance D' j = 0 := by
      rw [System.lastChance, he]
      simp [chance]
    exact h0 ▸ hCh.1 D j

def Chargeable (K : GameK T) (D : DB (Cell T) T.Val) (j : Cell T) : Prop :=
  ∃ (D' : DB (Cell T) T.Val) (ch : Chain T), D.Within D' ∧ ¬ K.system.ST D' ∧ K.Ready D' ch ∧
    ¬ K.ext (K.view D' (.first ch.start)) ∧ ch.last = j

noncomputable def leastLuck (K : GameK T) (D : DB (Cell T) T.Val) (κ : ℚ) (j : Cell T) : ℚ :=
  if K.Chargeable D j then
    if h : ∃ ch, K.frame.Linked D ch ∧ ch.last = j then K.frame.line h.choose else κ
  else 0

theorem view_eq (hR : RulesK K N W) {st : Start T} (h : K.frame.Recorded D st)
    (hl : ∀ i < (K.frame.msgPtrs st).length, (K.lists D st i).Nonempty) (hW : D.Within D')
    (hst : ¬ K.system.ST D') : K.view D' (.first st) = K.view D (.first st) := by
  have h' : (loud K.frame).Recorded D st :=
    ⟨h.1, fun p dg hp hs => (words_loud (G := K.frame) (.first st)).symm ▸ h.2 p dg (points_loud.1 hp) hs⟩
  have hv := h'.view_eq (rules_loud hR) hW hst
  simp only [Game.view, View.mk.injEq, true_and, words_loud] at hv
  have hlists : K.lists D' st = K.lists D st := funext fun i => by
    refine Set.Subset.antisymm (fun L hL => ?_) (lists_mono hW st i)
    obtain ⟨L₀, h₀⟩ := hl i (Game.index_lt hL.1)
    rwa [lists_unique hR hst st i hL (lists_mono hW st i h₀)]
  show ViewK.mk _ [] _ (K.lists D' st) = ViewK.mk _ [] _ (K.lists D st)
  rw [hv.2.1, hlists]

end GameK

theorem accept_stmt : AcceptStmt := fun _ _ _ _ _ _ _ hR ha =>
  ⟨fun hst i L h => (GameK.lists_unique hR hst _ i).eq_singleton_of_mem (ha.2.1.2 i L h),
    fun hpp => GameK.ext_of hR hpp ha⟩

theorem luck_stmt : LuckStmt := by
  intro T _ K N W hR hOk
  have key : ∀ (D D' : DB (Cell T) T.Val) (ch : Chain T), D.Within D' → ¬ K.system.ST D' →
      K.Ready D' ch → ¬ K.ext (K.view D' (.first ch.start)) →
      K.frame.line ch ≤ K.leastLuck D N.κ ch.last ∧ K.leastLuck D N.κ ch.last ≤ N.κ := by
    intro D D' ch hW hst hr he
    have hκ := (hR.lines ch).2 hr.1.2.1
    rw [GameK.leastLuck, if_pos ⟨D', ch, hW, hst, hr, he, rfl⟩]
    split_ifs with h
    · rw [Game.chain_unique (G := K.frame) hst (h.choose_spec.1.mono hW) hr.1.1 h.choose_spec.2]
      exact ⟨le_rfl, hκ⟩
    · exact ⟨hκ, le_rfl⟩
  have zero : ∀ (D : DB (Cell T) T.Val) j, ¬ K.Chargeable D j → K.leastLuck D N.κ j = 0 :=
    fun D j h => if_neg h
  refine ⟨fun D j => K.leastLuck D N.κ j, ⟨fun D j => ?_, fun D D' ch hW hst _ hr he =>
    (key D D' ch hW hst hr he).1⟩, fun D => ⟨fun s l w => zero D _ ?_, fun j => ?_,
    fun ch hl => ⟨?_, fun hrec hlists hext => zero D _ ?_⟩⟩⟩
  · by_cases hc : K.Chargeable D j
    · obtain ⟨D', ch, hW, hst, hr, he, rfl⟩ := hc
      exact (hR.lines ch).1.trans (key D D' ch hW hst hr he).1
    · exact (zero D j hc).ge
  · rintro ⟨D', ch, -, -, -, -, h⟩
    cases ch <;> cases h
  · by_cases hc : K.Chargeable D j
    · obtain ⟨D', ch, hW, hst, hr, he, rfl⟩ := hc
      exact (key D D' ch hW hst hr he).2
    · exact (zero D j hc).trans_le hOk.1.1
  · by_cases hc : K.Chargeable D ch.last
    · have h : ∃ c, K.frame.Linked D c ∧ c.last = ch.last := ⟨ch, hl, rfl⟩
      show K.leastLuck D N.κ ch.last ≤ _
      rw [GameK.leastLuck, if_pos hc, dif_pos h]
      obtain ⟨D', -, hW, hst, -⟩ := hc
      rw [Game.chain_unique (G := K.frame) hst (h.choose_spec.1.mono hW) (hl.mono hW) h.choose_spec.2]
    · exact (zero D _ hc).trans_le (hR.lines ch).1
  · rintro ⟨D', ch', hW, hst, hr, he, h⟩
    obtain rfl := Game.chain_unique (G := K.frame) hst hr.1.1 (hl.mono hW) h
    exact he (GameK.view_eq hR hrec hlists hW hst ▸ hext)

theorem bound_stmt : BoundStmt := by
  intro T Mem _ _ _ _ slots K N W luck P ψ q d n hR hOk hC hP hψ
  have : Nonempty T.Val := ⟨0⟩
  have hM := GameK.meets hR hOk.1
  have hl := GameK.lastChance_le hR hC
  refine ⟨fun a e ha he => ?_, fun hq => ?_⟩
  · have hc := lift_counts hM hOk luck hl q n a e ha he
    refine ⟨(core_prob hc _ (fun _ _ hW h => GameK.pp_of_miss hR h hW) P ψ hP hψ).trans (core_le hOk q d n ha he _), ?_⟩
    have hpp : ∀ (R D : DB (Cell T) T.Val), K.ExtFails D → K.system.PP D := by
      rintro R D (hst | ⟨r, hacc, hext⟩)
      · exact Or.inl hst
      · by_contra hpp
        exact hext (GameK.ext_of hR hpp hacc)
    refine (OracleEnd.measured_mono (fun R D h => hpp R D h) P ψ).trans ?_
    exact (core_measured hc P ψ hP hψ).trans (core_le hOk q d n ha he _)
  · subst hq
    have hN : Nums.Ok { N with n0 := N.n0 + W + 1 } := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hOk.1
      exact ⟨h1, h2, h3, h4, by show 3 ≤ N.n0 + W + 1; omega⟩
    have hz := define_zero _ _ Mem slots _ _ luck P ψ d n (hM.flat hOk) hN
      (fun D j => hl D D j D.within_refl_acc) hP hψ
    exact (P.prob_mono_event_acc ψ fun D h => GameK.pp_of_miss hR h D.within_refl_acc).trans hz

theorem define_k : DefineKStmt := ⟨key_stmt, accept_stmt, luck_stmt, bound_stmt⟩

end Aggregate.Circuit.Unregistered.KDefine
