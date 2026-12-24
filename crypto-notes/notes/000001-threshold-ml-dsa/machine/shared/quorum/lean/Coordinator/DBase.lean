import Coordinator.DBase1
import Honest.FPh1
/-! Open calls, steps of think and true slots of parties under growth. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {j k : Nat} {K K' : Nat → Prop} {a : Bytes}

theorem db_stage : (3 ≤ stage h → h.sum ≠ none) ∧ (4 ≤ stage h → h.ent 1 ≠ none) ∧ (5 ≤ stage h → h.ent 2 ≠ none) := by
  unfold stage
  refine ⟨fun l c => ?_, fun l c => ?_, fun l c => ?_⟩ <;> rw [if_pos c] at l <;> repeat' split at l
  all_goals omega
theorem db_echo (w : PartySlotWf s D i (D.partySlot i)) (g : Grow D D') (e : (D'.partySlot i).gave = (D.partySlot i).gave) (c : D.C k ≠ none)
    (t : ∀ u, (D.partySlot i).gave u = true → (D.partySlot u).ent k ≠ none) (x : Bytes) : echo s D' k i x = echo s D k i x := by
  rw [echo_eq, echo_eq, g.val c, e]
  refine congrArg (echoB s _ k · x i) (funext fun u => ?_)
  split
  · next z => exact g.etag (t u z)
  · rfl
/-- The open call reads only what stays. -/
theorem text_grow (w : Wf o s D) (w' : Wf o s D') (g : Grow D D') (hi : i ∈ s.S)
    (e : (D'.partySlot i).gave = (D.partySlot i).gave ∧ (D'.partySlot i).lk = (D.partySlot i).lk ∧ (D'.partySlot i).chk = (D.partySlot i).chk) :
    callOf s D' i (D.partySlot i).opn = callOf s D i (D.partySlot i).opn := by
  have v := w.partySlot i hi
  obtain ⟨a1, -, -, a4, -, -, a7⟩ := v.opn
  obtain ⟨-, b2, -, b4, b5, b6⟩ := v.last
  generalize (D.partySlot i).opn = n at a1 a4 a7
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  · rfl
  · rfl
  · simp only [callOf, e.1]
    refine congrArg (fun f => 8 :: phNo s.I :: 0 :: (s.peers i).flatMap f) (funext fun u => ?_)
    split
    · next z => exact g.vtag ((v.gave u z).2.2.1 (a4 (by omega) (by omega)))
    · rfl
  · have l := a4 (by omega) (by omega)
    simp only [callOf]
    rw [db_echo v g e.1 (b4 l) fun u z => (v.gave u z).2.2.2.1 l, (g.partySlot i).sum (db_stage.1 (l ▸ b2))]
  · have l := a4 (by omega) (by omega)
    simp only [callOf]
    rw [db_echo v g e.1 (b5 l).1 fun u z => (v.gave u z).2.2.2.2.1 l, e.2.1]
  · have l := a4 (by omega) (by omega)
    simp only [callOf, e.1, e.2.2, g.val (b6 l).2]
    refine congrArg (fun f => 8 :: phNo s.I :: 3 :: (D.partySlot i).chk :: encP ((s.peers i).flatMap f)) (funext fun u => ?_)
    split
    · next z => rw [g.term ((v.gave u z).2.2.2.2.2 l).1]
    · rfl
  · have c := (a7 rfl).1
    simp only [callOf, PartySlot.key, (w'.keyed_stays g hi c).2, g.chalIx.1 (Nat.lt_trans c.1 (by decide))]
theorem Thinks.refl (w : Wf o s D) : Thinks o s D D K := ⟨w, .refl _, ⟨⟨rfl, rfl⟩, fun _ => rfl⟩, fun _ _ _ => rfl⟩
theorem Thinks.trans (a : Thinks o s D D' K) (b : Thinks o s D' D'' K) : Thinks o s D D'' K :=
  ⟨b.wf, a.grow.trans b.grow, ⟨⟨b.ctl.1.1.trans a.ctl.1.1, b.ctl.1.2.trans a.ctl.1.2⟩, fun i => (b.ctl.2 i).trans (a.ctl.2 i)⟩,
    fun i k c => (b.ent i k c).trans (a.ent i k c)⟩
theorem Thinks.mono (a : Thinks o s D D' K) (b : ∀ k, K k → K' k) : Thinks o s D D' K' :=
  ⟨a.wf, a.grow, a.ctl, fun i k c => a.ent i k fun z => c (b k z)⟩
theorem CalmV.mono (c : CalmV o s V D') (g : Grow D D') : CalmV o s V D := fun i t =>
  ⟨fun x h e => (c i t).1 x h (((g.partySlot i).sum (by rw [e]; nofun)).trans e), fun x m => (c i t).2.1 x ((g.partySlot i).keys.subset m),
    fun j l u m a b => by rw [← g.val a, ← g.term b]; exact (c i t).2.2 j l u m (g.ne a) ((g.partySlot u).ent_ne b)⟩
theorem PartySlotTrue.mono (t : PartySlotTrue s V D i h) (w : PartySlotWf s D i h) (g : Grow D D') : PartySlotTrue s V D' i h :=
  ⟨t.named, t.m1, t.sum, t.ent, t.keys, t.z, fun j u c => by rw [g.term (w.marks j u (.inl c)).2.2.1]; exact t.pass j u c,
    fun j u c => by rw [g.term (w.marks j u (.inr c)).2.2.1]; exact t.tick j u c,
    fun u c => by rw [g.vtag ((w.said u).1 c).2]; exact t.deny u c⟩
theorem True'.put (t : True' o s hon V D) (F : Face o U s hon P V) (w : Wf o s D) (h1 : PartySlotWf s D i h) (h2 : PartySlotGrow (D.partySlot i) h)
    (h3 : V.act i → PartySlotTrue s V D i h) (h4 : hon i → ¬ V.act i → h.named = false ∧ h.m1 = none)
    (h5 : IsBytes (h.m1.getD []) ∧ ∀ k, IsBytes (h.tags k)) : True' o s hon V (D.put i h) := by
  have g := (w.put h1 h2).2
  refine ⟨fun u c => ?_, fun u m c d => ?_, fun u => ?_, t.C, t.chalIx, fun a b c => t.sig a b fun z => c ((congrFun (db_asm rfl rfl rfl) _).trans z)⟩
  all_goals by_cases e : u = i
  · subst e; rw [put_self]; exact (h3 c).mono h1 g
  · rw [put_ne e]; exact (t.partySlot u c).mono (w.partySlot u (F.a.act u c).1) g
  · subst e; rw [put_self]; exact h4 c d
  · rw [put_ne e]; exact t.idle u m c d
  · subst e; rw [put_self]; exact h5
  · rw [put_ne e]; exact t.bytes u
theorem true_init : True' o s hon V {} :=
  ⟨fun _ _ => ⟨rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ => ⟨nofun, nofun⟩, nofun,
    ⟨rfl, fun c => absurd (show 8 < 8 from c) (by decide)⟩, nofun⟩
theorem PartySlotWf.first (v : PartySlotWf s D i h) (c : h.ent k ≠ none ∨ 0 < h.keys.length) : h.m1 ≠ none := by
  have e1 : h.ent 1 ≠ none → h.m1 ≠ none := fun c => v.chain.1 (v.chain.2.2.2.1 c).1
  have e2 : h.ent 2 ≠ none → h.m1 ≠ none := fun c => e1 (v.chain.2.2.2.2 c).1
  have e3 : 0 < h.keys.length → h.m1 ≠ none := fun c => e2 (v.keys 0 c).1
  rcases c with c | c
  · match k, c with
    | 0, c => exact v.chain.1 (v.chain.2.1 c)
    | 1, c => exact e1 c
    | 2, c => exact e2 c
    | k + 3, c => exact e3 (Nat.lt_of_le_of_lt (Nat.zero_le _) (v.deep k (Nat.add_comm k 3 ▸ c)).1)
  · exact e3 c
/-- An honest holder with a first message is active. -/
theorem True'.act (t : True' o s hon V D) (w : Wf o s D) (hi : i ∈ s.S) (hh : hon i)
    (c : (D.partySlot i).m1 ≠ none ∨ (∃ k, (D.partySlot i).ent k ≠ none) ∨ keyed D (D.partySlot i)) : V.act i := Classical.byContradiction fun n => by
  have e := (t.idle i hi hh n).2
  rcases c with c | ⟨k, c⟩ | c
  · exact c e
  · exact (w.partySlot i hi).first (.inl c) e
  · exact (w.partySlot i hi).first (k := 0) (.inr (by rw [c.2]; omega)) e
theorem True'.val (t : True' o s hon V D) (c : D.C (2 + j) ≠ none) (y : FP) : val D (2 + j) y = [V.g (2 + j) 0 y] := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 c
  have l : s.len (2 + j) = 1 := by unfold Sheet.len; rw [if_neg (by omega), if_neg (by omega)]
  unfold Out.val
  rw [e, (t.C _ x e).1]
  show tab (s.len (2 + j)) _ = _
  rw [l]; rfl
theorem True'.key (t : True' o s hon V D) (F : Face o U s hon P V) (c : V.act i) (e : keyed D (D.partySlot i)) :
    D.chalIx = V.chalIx ∧ V.chalIx < 6 ∧ (D.partySlot i).key = V.key i (V.chalIx / 2) := by
  have g := t.chalIx.2 (Nat.lt_trans e.1 (by decide))
  refine ⟨g, g ▸ e.1, ?_⟩
  have l : D.chalIx / 2 < (D.partySlot i).keys.length := by rw [e.2]; omega
  have z := (t.partySlot i c).keys _ _ (List.getElem?_eq_getElem l)
  unfold PartySlot.key
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, e.2, Nat.add_sub_cancel, List.getElem?_eq_getElem l, z, g]
  exact (eq_tab (F.b.ten _ _)).symm
theorem mem_peers : u ∈ s.peers i ↔ u ∈ s.S ∧ u ≠ i := by unfold Sheet.peers; rw [List.mem_filter, decide_eq_true_iff]
theorem Sheet.Wide.mono {p q : Place → Prop} (w : s.Wide i p) (e : ∀ u ∈ s.peers i, p u → q u) : s.Wide i q := by
  have sub : (s.S.filter fun j => j = i ∨ p j).Sublist (s.S.filter fun j => j = i ∨ q j) := Hon.p1_mono fun j m c => by
    rw [decide_eq_true_iff] at c ⊢
    by_cases z : j = i
    · exact .inl z
    · exact .inr (e j (mem_peers.2 ⟨m, z⟩) (c.resolve_left z))
  exact ⟨Nat.le_trans w.1 sub.length_le, Nat.le_trans w.2 (sub.filter _).length_le⟩
end Threshold.Moulin.Out
