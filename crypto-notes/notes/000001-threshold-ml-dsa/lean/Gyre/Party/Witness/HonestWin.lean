import Gyre.Party.Witness.HonestGame
import Gyre.Party.Witness.Wide
import Gyre.Party.Proof.SeedTop
import Gyre.Engine.Witness.Winnable
import Gyre.Online.Witness.Play
import Common.Threshold.Proof.Simulate
/-! # Control: the game on bytes can be won in the world that stores a key, which meets the premises of the claim -/
noncomputable section
namespace Gyre.Party.Witness
open Common Classical
variable (H : Bytes → Out) (E : Rho → Mat) {Ends : Rho → Prop} {w : Bool}

open Common.Threshold in
theorem leaves_law {Q α σ : Type} {R : Q → Type} {P : α → Prop} (h : (x : Q) → σ → PMF (R x × σ)) (c : Prog Q R α) :
    ∀ s, Leaves P c → ∀ r ∈ (lawWith h c s).support, P r.1 := by
  induction c with
  | ret a => intro s hc r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact hc
  | draw l k ih => intro s hc r hr; obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih a s (hc a) r hr
  | ask x k ih => intro s hc r hr; obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih a.1 a.2 (hc a.1) r hr
theorem leaves_closed {α : Type} {P : α → Prop} {c : Prog Empty (fun _ => Unit) α} (hc : Leaves P c) {y} (hy : y ∈ (Env.closed.law c).support) : P y := by
  obtain ⟨s, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact leaves_law _ c s hc r hr
def Single {M : Machine} (p : Engine.Setup) (s : State M) : Prop :=
  (∀ x ∈ s.procs, Honest p x.1) ∧ (∀ d ∈ s.disk, Honest p d.1) ∧ (s.disk.map (·.1)).Nodup
open Common.Threshold in
theorem single_stay (p κ g O ids links) (x : Move) (s : State (machine O H E Ends w)) (hs : Single p s) :
    Leaves (fun r => Single p r.2) (answer p κ g _ ids links x s) := by
  have set {n y x} (hx : s.procs[n]? = some x) (e : y.1 = x.1) : ∀ z ∈ s.procs.set n y, Honest p z.1 := fun z hz =>
    (List.mem_or_eq_of_mem_set hz).elim (hs.1 z) fun e' => e' ▸ e ▸ hs.1 x (List.mem_of_getElem? hx)
  cases x with
  | hash x => exact hs
  | link i u =>
    simp only [answer]; split
    · exact Leaves.map _ (Leaves.of_forall (fun _ => hs) _)
    · exact hs
  | record c => simp only [answer]; split <;> exact hs
  | join i job =>
    simp only [answer]; split
    · split
      · rename_i hi
        refine Leaves.map _ (Leaves.of_forall (fun v => ?_) _)
        generalize Machine.join _ _ _ _ _ _ _ _ = o
        cases o with
        | none => exact hs
        | some y => exact ⟨fun z hz => (List.mem_append.1 hz).elim (hs.1 z) fun e => by cases List.mem_singleton.1 e; exact hi.1, hs.2⟩
      · exact hs
    · exact hs
  | deliver n b =>
    simp only [answer]; split
    · exact hs
    cases h : s.procs[n]? with
    | none => exact hs
    | some x =>
      have hx := hs.1 x (List.mem_of_getElem? h)
      have key (o : Option ((machine O H E Ends w).Held × Bytes)) (ho : o.isSome → s.disk.find? (·.1 = x.1) = none) :
          (∀ d ∈ s.disk ++ o.toList.map (fun a => (x.1, a.1)), Honest p d.1) ∧ ((s.disk ++ o.toList.map (fun a => (x.1, a.1))).map (·.1)).Nodup := by
        cases o with
        | none => simpa only [Option.toList_none, List.map_nil, List.append_nil] using hs.2
        | some a =>
          refine ⟨fun d hd => (List.mem_append.1 hd).elim (hs.2.1 d) fun e => ?_, ?_⟩
          · cases List.mem_singleton.1 e; exact hx
          · have := List.find?_eq_none.1 (ho rfl)
            rw [List.map_append]
            refine List.nodup_append.2 ⟨hs.2.2, List.nodup_singleton _, fun a ha b hb => ?_⟩
            obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
            cases List.mem_singleton.1 hb
            simpa using this d hd
      refine ⟨set h rfl, key _ fun ho => ?_⟩
      cases hf : s.disk.find? (·.1 = x.1) with
      | none => rfl
      | some d => rw [hf] at ho; cases ho
  | approve n c m =>
    simp only [answer]
    show Single p _
    split
    · exact hs
    split
    · rename_i i name B w x h
      cases s.stored i name with
      | none => exact hs
      | some y => exact ⟨set h rfl, hs.2⟩
    · exact hs
  | endorse i name m =>
    simp only [answer]; split
    · exact hs
    cases s.stored i name with
    | none => exact hs
    | some y => exact Leaves.map _ (Leaves.of_forall (fun _ => hs) _)
theorem single {p κ g O ids links s} (h : Reach p κ g (machine O H E Ends w) ids links s) : Single p s := by
  induction h with
  | start => exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩
  | move x y _ hy ih => exact leaves_closed (single_stay H E p κ g O ids links x _ ih) hy
def Few (K : Prog Move Move.Reply (Bytes × Bytes × Sig)) : Prop := ∃ Q a F G, Bridge.Bounded (fun _ => K) Q a F G
theorem few_ask (x : Move) {K} (h : Few K) : Few (.ask x fun _ => K) := by
  obtain ⟨Q, a, F, G, h⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := h []
  have more (o : Move → Bool) (n) (h : K.Calls o n) : (Prog.ask x fun _ => K).Calls o (n + (o x).toNat) :=
    ⟨Nat.le_add_left .., fun _ => by rw [Nat.add_sub_cancel]; exact h⟩
  have both (w : Bytes → ℕ) (n) (h : Bridge.Frames w K n) :
      Bridge.Frames w (.ask x fun _ => K) (n + match x with | .deliver _ b => w b | _ => 0) := by
    cases x <;> first | exact fun _ => h | exact ⟨Nat.le_add_left .., fun _ => by rw [Nat.add_sub_cancel]; exact h⟩
  exact ⟨_, _, _, _, fun _ => ⟨more _ _ h1, more _ _ h2, both _ _ h3, both _ _ h4⟩⟩
theorem led {p κ g M ids links s} (hs : Reach p κ g M ids links s) : ∀ K r, Few K →
    r ∈ (lawWith (fun x u => Env.closed.law (answer p κ g M ids links x u)) K s).support →
    ∃ P, Few P ∧ r ∈ (lawWith (fun x u => Env.closed.law (answer p κ g M ids links x u)) P ⟨[], none, [], [], []⟩).support := by
  induction hs with
  | start => exact fun K r f h => ⟨K, f, h⟩
  | move x y _ hy ih => exact fun K r f h => ih (.ask x fun _ => K) r (few_ask x f) ((PMF.mem_support_bind_iff ..).2 ⟨y, hy, h⟩)
/-- A forger that searches for a signature wins with positive chance. -/
theorem winnable (hE : ∀ rho, Ends rho) (w : Bool := false) : ∃ (p : Engine.Setup) (κ : Fixed) (𝒜 : Adversary) (NG N Q a F G : ℕ),
    (p.Ok ∧ Bridge.CodedFor w p ∧ 2 ≤ p.T ∧ p.rows ≤ 2 ^ 24 ∧ Bridge.Sizes κ) ∧ Bridge.Bounded 𝒜 Q a F G ∧
    0 < game p κ (fun g => machine (oracles κ g) H E Ends w) H E NG N 𝒜 := by
  obtain ⟨p, κ, g, ids, links, pre, ⟨hN, hC⟩, s, hs, k, ⟨d, e1, e2⟩, held⟩ := game_stores H E hE w
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (s.approved.map (·.2.2)).toFinset
  have sh : Online.Short d.key := Circuit.size_key d
  obtain ⟨x, σ, h⟩ := Online.zero_accepted H (E d.2.2) sh 0 (Online.muOf H (.of (d.2.2, E d.2.2) (image (E d.2.2) d.key)) m)
  have acc := Online.passOut_valid (a := (d.2.2, E d.2.2)) sh (Online.forward sh Online.inRange_zero h).1
  obtain ⟨P, ⟨Q, a, F, G, b⟩, hP⟩ := led hs (.ret (k.name, m, σ)) ((k.name, m, σ), s) ⟨0, 0, 0, 0, fun _ => ⟨trivial, trivial, trivial, trivial⟩⟩
    ((PMF.mem_support_pure_iff ..).2 rfl)
  refine ⟨p, κ, fun _ => P, s.born.length, (s.opened.map (·.2.2.2)).sum, Q, a, F, G, pre, b, ?_⟩
  rw [Seeds.real_eq]
  refine ENNReal.toReal_pos ?_ (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)
  refine Engine.Witness.mean_ne_zero (a := g) (PMF.mem_support_uniformOfFintype _) <| Engine.Witness.mean_ne_zero (a := ids) (PMF.mem_support_uniformOfFintype _) <|
    Engine.Witness.mean_ne_zero (a := links) (PMF.mem_support_uniformOfFintype _) <| Engine.Witness.mean_ne_zero hP ?_
  rw [ind_pos]; · exact one_ne_zero
  obtain ⟨-, hon, nd⟩ := single H E hs
  obtain ⟨h1, m1, k1, -⟩ := held 1 (by simp)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := s.disk) (p := fun x => decide (((machine (oracles κ g) H E Ends w).sharing x.2).name = k.name))).2
    ⟨_, m1, by simp [machine, k1]⟩)
  have my := List.mem_of_find?_eq_some hy
  obtain ⟨j, -, ej⟩ := hon y my
  obtain ⟨h2, m2, k2, -⟩ := held y.1 (by have := j.2; simp; omega)
  have : y = (y.1, h2) := List.inj_on_of_nodup_map nd my m2 rfl
  have ky : (machine (oracles κ g) H E Ends w).sharing y.2 = k := by rw [this]; exact k2
  refine ⟨y, hy, ?_⟩
  simp only [ky]
  refine ⟨?_, ?_, le_rfl, le_rfl⟩
  · rw [e1, e2]; erw [acc]; exact Env.law_pure _ _
  · have : Finset.univ.filter (fun j : Fin p.N => (j.val + 1, (k.rho, k.t), m) ∈ s.approved) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ hj => hm (List.mem_toFinset.2 (List.mem_map.2 ⟨_, hj, rfl⟩))
    rw [this, hC]; have := pre.2.2.1; simp; omega
/-- The same world meets all premises, for each adversary within these counts. -/
theorem premises (𝒜 : Adversary) (h : Bridge.Bounded 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44)) :
    ∃ enc₀, Bridge.Premises setup toy enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) 6 := by
  obtain ⟨e, he⟩ := Bridge.encodes setup toy
  refine ⟨e, he, ok false, coded, by decide, by decide, sizes, h, by norm_num, ?_, ?_, le_rfl⟩
  · show 2 ^ 128 + 256 * (4 + 2) ^ 2 * (2 ^ 60 + 2 ^ 40) ≤ 2 ^ 250; norm_num
  · show (4 + 140) * (2 ^ 44 + 2 ^ 40) ≤ 2 ^ 250; norm_num
/-- The same with wide masks: the world meets all premises of the claim on bytes with wide masks. -/
theorem widePremises (𝒜 : Adversary) (h : Bridge.Bounded 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44)) :
    ∃ enc₀, Bridge.WidePremises (setupW true) toy enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) 6 := by
  obtain ⟨e, he⟩ := Bridge.encodes (setupW true) toy
  refine ⟨e, he, ok true, coded true, by decide, by decide, sizes, h, by norm_num, ?_, ?_, le_rfl⟩
  · show 2 ^ 128 + 256 * (4 + 2) ^ 2 * (2 ^ 60 + 2 ^ 40) ≤ 2 ^ 250; norm_num
  · show (4 + 140) * (2 ^ 44 + 2 ^ 40) ≤ 2 ^ 250; norm_num
/-- At 17 of 25 with eight corrupt parties, the same functions, whose identity keys differ, meet the premises for both widths. -/
theorem largePremises (𝒜 : Adversary) (h : Bridge.Bounded 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 60)) :
    (∃ enc₀, Bridge.Premises Bridge.Witness.large toy enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 60) 6) ∧
    ∃ enc₀, Bridge.WidePremises (Bridge.Witness.wideSetup 25 17 8 (2 ^ 21)) toy enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 60) 6 := by
  obtain ⟨e, he⟩ := Bridge.encodes Bridge.Witness.large toy
  obtain ⟨e', he'⟩ := Bridge.encodes (Bridge.Witness.wideSetup 25 17 8 (2 ^ 21)) toy
  have c : 2 ^ 128 + 256 * (25 + 2) ^ 2 * (2 ^ 60 + 2 ^ 40) ≤ 2 ^ 250 := by norm_num
  have m : (25 + 140) * (2 ^ 60 + 2 ^ 40) ≤ 2 ^ 250 := by norm_num
  exact ⟨⟨e, he, ⟨by decide, by decide, by decide, by decide⟩, Bridge.Witness.coded, by decide, by decide, sizes, h, by norm_num, c, m, le_rfl⟩,
    e', he', ⟨by decide, by decide, by decide, by decide⟩, Bridge.Witness.codedFor (by norm_num) (by norm_num), by decide, by decide, sizes, h, by norm_num, c, m, le_rfl⟩
end Gyre.Party.Witness
