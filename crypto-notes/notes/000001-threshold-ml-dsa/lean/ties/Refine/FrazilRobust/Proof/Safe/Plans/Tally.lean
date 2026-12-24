import Refine.FrazilRobust.Proof.Safe.Plans.Rounds
/-! # What a check adds to a program -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
open Refine.SeedEngineFirm.Builder (rings inSlot bySlot linesOf groups singles eights Single fewest counts stands standing openRound commitRound taking
  tallied onFirm)
open Refine.SeedEngine.Batch.Build (upto cuts Binary Makes)
open Refine.SeedEngine.Batch.Full (least)
variable {b c c' : Program} {Q : Ring → Prop} {T D m : ℕ}

/-- A wire and a place of a check, in a ring with Q and between the rounds T and D. -/
def NewNode (Q : Ring → Prop) (D : ℕ) (x : Node) : Prop := Q x.ring ∧ x.ready.val < D ∧ x.count.val ≤ 14 ∧ x.op ≠ .Given ∧ ∀ U, x.op ≠ .OfSet U
def NewStep (b : Program) (Q : Ring → Prop) (T D : ℕ) (s : Step) : Prop := Q s.ring ∧ (T < s.round.val ∧ s.round.val < D) ∧ s.count.val ≤ 14 ∧
  (s.form = none ∧ s.packed = none ∧ s.dot = none ∧ s.also.val = []) ∧
  (s.kind = .Kept ∧ s.senders = b.plan.parties.wide ∨ s.kind = .Open ∧ s.senders = b.plan.parties.narrow)
/-- c is b with m parts of a check at most. -/
structure Chk (b : Program) (Q : Ring → Prop) (T D m : ℕ) (c : Program) : Prop where
  ok : c.refused = false ∧ Zoned c ∧ c.plan.regions.val.length ≤ b.plan.regions.val.length + m
  same : shell c = shell b ∧ c.plan.lines.val = b.plan.lines.val
  lists : ∃ ns us ss, c.plan.nodes.val = b.plan.nodes.val ++ ns ∧ c.plan.publics.val = b.plan.publics.val ++ us ∧ c.plan.steps.val = b.plan.steps.val ++ ss ∧
    (ns.length ≤ 2 * m ∧ us.length ≤ m ∧ ss.length ≤ m) ∧ (∀ x ∈ ns, NewNode Q D x) ∧ (∀ u ∈ us, u.ready.val < D) ∧ (∀ s ∈ ss, NewStep b Q T D s) ∧
    ∀ i < us.length, ∃ s ∈ ss, s.public.map (·.val) = some (b.plan.publics.val.length + i)
/-- There is room for a check, and its panels may send. -/
structure Open (b : Program) : Prop where
  room : b.plan.nodes.val.length < 2 ^ 30 ∧ b.plan.publics.val.length < 2 ^ 30 ∧ b.plan.steps.val.length < 2 ^ 30 ∧ b.plan.lines.val.length < 2 ^ 30 ∧
    b.plan.regions.val.length < 2 ^ 30 ∧ b.plan.terms.slots.val ≤ 11
  panels : ∀ V ∈ [b.plan.parties.wide, b.plan.parties.narrow], V.val ≠ 0 ∧ Build.Within V b.plan.parties.preparers
theorem Chk.mono {m'} (h : Chk b Q T D m c) (e : m ≤ m') : Chk b Q T D m' c :=
  ⟨⟨h.ok.1, h.ok.2.1, by have := h.ok.2.2; omega⟩, h.same, let ⟨ns, us, ss, a, d, f, g, r⟩ := h.lists; ⟨ns, us, ss, a, d, f, by omega, r⟩⟩
theorem Chk.short (h : Chk b Q T D m c) (o : Open b) (hm : m ≤ 1000) : Short c := by
  obtain ⟨ns, us, ss, a, d, f, g, -⟩ := h.lists
  have := o.room; have := h.ok.2.2
  simp only [Short, a, d, f, h.same.2, List.length_append]; omega
theorem Chk.next {ns us ss} (h : Chk b Q T D m c) (A : Adds c c' ns us ss []) (fine : c'.refused = false) (len : ns.length ≤ 2 ∧ us.length ≤ 1 ∧ ss.length ≤ 1)
    (hn : ∀ x ∈ ns, NewNode Q D x) (hu : ∀ u ∈ us, u.ready.val < D) (hs : ∀ s ∈ ss, NewStep b Q T D s)
    (hr : us ≠ [] → ∃ s ∈ ss, s.public.map (·.val) = some c.plan.publics.val.length) : Chk b Q T D (m + 1) c' := by
  obtain ⟨ns', us', ss', a, d, f, g, p, q, r, t⟩ := h.lists
  refine ⟨⟨fine, A.units.2 h.ok.2.1, by have := A.units.1.1; have := h.ok.2.2; omega⟩, ⟨A.same.1.trans h.same.1, by rw [A.lines, List.append_nil, h.same.2]⟩,
    ns' ++ ns, us' ++ us, ss' ++ ss, by rw [A.nodes, a, List.append_assoc], by rw [A.publics, d, List.append_assoc], by rw [A.steps, f, List.append_assoc],
    by simp only [List.length_append]; omega, List.forall_mem_append.2 ⟨p, hn⟩, List.forall_mem_append.2 ⟨q, hu⟩, List.forall_mem_append.2 ⟨r, hs⟩, fun i hi => ?_⟩
  by_cases z : i < us'.length
  · exact (t i z).imp fun _ y => ⟨List.mem_append_left _ y.1, y.2⟩
  · rw [List.length_append] at hi
    refine (hr (List.ne_nil_of_length_pos (by omega))).imp fun _ y => ⟨List.mem_append_right _ y.1, y.2.trans ?_⟩
    rw [d, List.length_append, show i = us'.length by omega]
theorem need_true (c : Program) : Build.need c True = c := by simp [Build.need]
theorem mapM_chk {ι α : Type} (k : ℕ) (f : ι → Makes α) : ∀ (l : List ι) {m c}, (∀ i ∈ l, ∀ c m, m + k ≤ 1000 → Chk b Q T D m c → Chk b Q T D (m + k) (f i c).2) →
    m + l.length * k ≤ 1000 → Chk b Q T D m c → Chk b Q T D (m + l.length * k) (l.mapM (m := Makes) f c).2 ∧ (l.mapM (m := Makes) f c).1.length = l.length
  | [], _, _, _, _, h => ⟨h.mono (Nat.le_add_right ..), rfl⟩
  | i :: l, m, c, hf, hm, h => by
    rw [List.length_cons, Nat.succ_mul, show m + (l.length * k + k) = m + k + l.length * k by omega] at *
    obtain ⟨x, y⟩ := mapM_chk k f l (fun j hj => hf j (by simp [hj])) hm (hf i (by simp) c m (by omega) h)
    rw [List.mapM_cons]
    exact ⟨x, congrArg (· + 1) y⟩

variable (o : Open b) (hD : 0 < D ∧ D < 1000) {ring : Ring} (hQ : Q ring)
include o hD hQ
theorem Chk.apart (h : Chk b Q T D m c) (hm : m ≤ 1000) {u} (hu : u = .Mask ∨ u = .Blind) (slot copy) :
    Chk b Q T D (m + 1) (Full.apart u ring 1#usize slot copy c).2 := by
  obtain ⟨l1, -, -, -, l5⟩ := h.short o hm
  have e : (Full.apart u ring 1#usize slot copy c).2.plan.regions.val = c.plan.regions.val ++ [_] := snoc_val (v := c.plan.regions) (by omega)
  refine h.next (ns := [_]) (us := []) (ss := []) ⟨snoc_val (v := c.plan.nodes) (by omega), by simp; rfl, by simp; rfl, by simp; rfl, ⟨rfl, rfl⟩,
    ⟨by simp [e], fun r hr => ⟨by simp [e]; omega, by simp [region, e, List.getElem?_append_left hr]⟩⟩, fun Z G m => ?_⟩
    (need_ok.2 ⟨h.ok.1, by simp⟩) (by simp) (by simpa [NewNode, hQ] using hD.1) (by simp) (by simp) (by simp)
  rw [e] at m
  exact (List.mem_append.1 m).elim (Z G) fun m => by rw [List.mem_singleton.1 m]; exact ⟨rfl, rfl, rfl, hu.imp_right .inl⟩
theorem Chk.level (h : Chk b Q T D m c) (hm : m ≤ 1000) {k r : ℕ} (hk : 2 ≤ k ∧ k ≤ 8) (hr : T < r ∧ r < D) :
    Chk b Q T D (m + 1) (Full.level ring b.plan.parties.wide k r c).2 := by
  have sh := h.short o hm
  obtain ⟨-, fine, x, i, A, -⟩ := masked_adds sh (Build.bare (word r) .Kept ring (word (2 * k - 2)) b.plan.parties.wide) True
  rw [need_true] at fine A
  have v : (word r).val = r := wval (by omega)
  have v' : (word (2 * k - 2)).val = 2 * k - 2 := wval (by omega)
  have pa : c.plan.parties = b.plan.parties := congrArg (·.plan.parties) h.same.1
  have w := o.panels b.plan.parties.wide (by simp)
  exact h.next A (fine h.ok.1 trivial (by show 0 < (word _).val; omega) (by show 0 < (word _).val; omega) w.1 (pa ▸ w.2)) (by simp)
    (by simp [NewNode, Build.bare, hQ, v, v']; omega) (by simp [Build.bare, v, hr]) (by simp [NewStep, Build.bare, hQ, v, v', hr]; omega)
    fun _ => ⟨_, List.mem_singleton_self _, congrArg some (wval (by have := sh.2.1; omega))⟩
theorem Chk.last (h : Chk b Q T D m c) (hm : m + 3 ≤ 1000) {r : ℕ} (hr : T < r ∧ r < D) (s) :
    Chk b Q T D (m + 3) (SeedEngineFirm.Builder.last ring r s c).2 := by
  have h1 := h.apart o hD hQ (by omega) (.inl rfl) (word s) none
  have pa : c.plan.parties = b.plan.parties := congrArg (·.plan.parties) h.same.1
  unfold SeedEngineFirm.Builder.last
  rw [pa]
  generalize Full.apart .Mask ring 1#usize (word s) none c = d at h1 ⊢
  have sh := h1.short o (by omega)
  have A := told_adds sh { Build.bare (word r) .Open ring 1#usize b.plan.parties.narrow with slot := word s } True
  rw [need_true] at A
  have v : (word r).val = r := wval (by omega)
  have w := o.panels b.plan.parties.narrow (by simp)
  have pd : d.2.plan.parties = b.plan.parties := congrArg (·.plan.parties) h1.same.1
  exact (h1.next A (need_ok.2 ⟨h1.ok.1, by show 0 < (word _).val; omega, by simp [Build.bare], w.1, pd ▸ w.2⟩) (by simp) (by simp)
    (by simp [Build.bare, v, hr]) (by simp [NewStep, Build.bare, hQ, v, hr])
    fun _ => ⟨_, List.mem_singleton_self _, congrArg some (wval (by have := sh.2.1; omega))⟩).apart o hD hQ (by omega) (.inr rfl) (word s) none
theorem Chk.blinds (h : Chk b Q T D m c) (hm : m + 11 ≤ 1000) (Part) : Chk b Q T D (m + 11) (SeedEngineFirm.Builder.blinds ring Part c).2 := by
  have s : c.plan.terms.slots.val ≤ 11 := (congrArg (·.plan.terms.slots.val) h.same.1).trans_le o.room.2.2.2.2.2
  have len : (List.range (if ∃ s, Part s then c.plan.terms.slots.val else 0)).length * 1 ≤ 11 := by simp; split <;> omega
  refine (mapM_chk 1 _ _ (fun s _ d k hk g => ?_) (by omega) h).1.mono (by omega)
  split
  exacts [g.apart o hD hQ (by omega) (.inr rfl) _ _, g.mono (by omega)]
omit hQ hD in
theorem Chk.test {P : Plan} {lines after R} (h : Chk b Q T (commitRound P lines after (rings c')) m c) (hm : m + 88 ≤ 1000)
    (hD : commitRound P lines after (rings c') < 1000) (hQ : Q R.2.1) (hR : R ∈ taking P lines (rings c')) (hT : T ≤ after)
    (hs : ∀ R ∈ rings c', groups P lines R + singles P lines R < 2 ^ 33) (e : P.parties = b.plan.parties ∧ P.terms = b.plan.terms) :
    Chk b Q T (commitRound P lines after (rings c')) (m + 88) (SeedEngineFirm.Builder.test P lines after (rings c') R c).2 := by
  obtain ⟨t1, t2, t3⟩ := in_time (after := after) hR
  obtain ⟨s1, s2⟩ : (counts P lines after (rings c') R).length ≤ 33 ∧ ∀ b ∈ counts P lines after (rings c') R, 2 ≤ b ∧ b ≤ 8 :=
    either_small hs (taking_sub.subset hR) _
  have op := open_lt (P := P) (lines := lines) (after := after) (all := rings c')
  have D' : 0 < commitRound P lines after (rings c') ∧ _ := ⟨by omega, hD⟩
  have sl := o.room.2.2.2.2.2
  unfold SeedEngineFirm.Builder.test
  extract_lets l opn w places lasts rows gap
  have h1 : Chk b Q T _ (m + 33) places.2 := (mapM_chk 1 _ l.zipIdx (fun x hx d k hk g => e.1 ▸ g.level o D' hQ (by omega)
    (s2 _ (List.fst_mem_of_mem_zipIdx hx)) (by have := List.snd_lt_of_mem_zipIdx hx; change after ≤ w at t3; change w + l.length < _ at t2; omega))
    (by change l.length ≤ 33 at s1; simp; omega) h).1.mono (by simpa using s1)
  have len (p : ℕ → Bool) : ((List.range P.terms.slots.val).filter p).length * 3 ≤ 33 := by
    have := List.length_filter_le p (List.range P.terms.slots.val)
    rw [List.length_range] at this
    rw [← e.2] at sl; omega
  have h2 : Chk b Q T _ (m + 33 + 33) lasts.2 := (mapM_chk 3 _ _ (fun x hx d k hk g => g.last o D' hQ hk
    ⟨hT.trans_lt (t1 (of_decide_eq_true (List.mem_filter.1 hx).2).1), op⟩ x) ((Nat.add_le_add_left (len _) _).trans (by omega)) h1).1.mono (Nat.add_le_add_left (len _) _)
  exact (h2.blinds o D' hQ (by omega) _).blinds o D' hQ (by omega) _
omit hD hQ o in
/-- **A first check** is taken, and adds these parts. -/
theorem tallied_chk {lines after S} (o : Open c) (ok : c.refused = false ∧ Zoned c) (none : SeedEngineFirm.tallies c.plan = [])
    (some : taking c.plan lines (rings c) ≠ []) (hQ : ∀ R ∈ taking c.plan lines (rings c), Q R.2.1) (hT : T ≤ after)
    (hs : ∀ R ∈ rings c, groups c.plan lines R + singles c.plan lines R < 2 ^ 33) (hS : after ≤ S ∧ ∀ i ∈ lines, standing c.plan i ≤ S) (S9 : S < 900) :
    ∃ D d tests x y z, after < D ∧ D ≤ S + 35 ∧ Chk c Q T D ((taking c.plan lines (rings c)).length * 88) d ∧
      tests.length = (taking c.plan lines (rings c)).length ∧ tallied lines after c = (word 0,
        onFirm (fun F => { F with tallies := snoc F.tallies ⟨c.«name».1, vec tests, word D, x, y, z⟩ }) { d with slot := c.slot }) := by
  have D := commit_le hs hS
  have l4 : (taking c.plan lines (rings c)).length ≤ 4 := taking_sub.length_le
  obtain ⟨R, hR⟩ := List.exists_mem_of_ne_nil _ some
  obtain ⟨-, t2, t3⟩ := in_time (after := after) hR
  obtain ⟨x, y⟩ := mapM_chk (b := c) (Q := Q) (T := T) (D := commitRound c.plan lines after (rings c)) 88
    (SeedEngineFirm.Builder.test c.plan lines after (rings c)) _ (m := 0) (c := { c with slot := 0#usize })
    (fun R hR d k hk g => g.test o hk (by omega) (hQ R hR) hR hT hs ⟨rfl, rfl⟩) (by omega)
    ⟨⟨ok.1, ok.2, le_rfl⟩, ⟨rfl, rfl⟩, [], [], [], by simp⟩
  unfold tallied
  simp only [none, eq_true some, List.not_mem_nil, false_imp_iff, implies_true, and_self, need_true, List.length_nil]
  exact ⟨_, _, _, _, _, _, by omega, D, by simpa using x, y, rfl⟩

end Refine.RobustPlans
